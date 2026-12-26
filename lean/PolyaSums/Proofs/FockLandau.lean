-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Fock-Space Displacement Moments and Landau-Level Pair Splitting

Proves from first principles (zero extra hypotheses):
1. Orthonormality `∑' m, fockDisp n m x * fockDisp n' m x = if n = n' then 1 else 0`,
   and the exact zeroth, first, and second moments of `landauTransW B n m K`:
   - `landauTransW_sum_one`: `∑' m, w_{nm}(K) = 1`
   - `landauTransW_mean`: `∑' m, m * w_{nm}(K) = n + ‖K‖² / (2B)`
   - `landauTransW_variance`: `∑' m, (m - (n + ‖K‖²/(2B)))² * w_{nm}(K) = (2n + 1) * (‖K‖² / (2B))`
2. From `MagneticLandauData O B` (real `L²(O)` eigenfunctions `efunc` + orthonormal Landau basis
   `landauBasis`):
   - `magnetic_projNormSq_sum_one`: the Landau-level projection weights of `efunc k` sum to `1`
   - `magnetic_landau_splitting`: the Hilbert–Schmidt pair splitting (eq. (6.2))
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Part 1: Fock-space displacement matrix elements and exact moments -/

private def fockSum (n m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (min n m + 1),
    x ^ (m - j) * (-x) ^ (n - j) /
      ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ))

private lemma fockDisp_eq (n m : ℕ) (x : ℝ) :
    fockDisp n m x =
      Real.exp (-(x ^ 2) / 2) * Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) *
        fockSum n m x := rfl

private lemma fockSum_symm (n m : ℕ) (x : ℝ) :
    fockSum n m x = fockSum m n (-x) := by
  unfold fockSum
  rw [Nat.min_comm n m]
  apply Finset.sum_congr rfl
  intro j _
  simp only [neg_neg]
  ring

private lemma fockDisp_symm (n m : ℕ) (x : ℝ) :
    fockDisp n m x = fockDisp m n (-x) := by
  rw [fockDisp_eq, fockDisp_eq, neg_sq, mul_comm (Nat.factorial n : ℝ), fockSum_symm]

private lemma fockSum_zero_left (m : ℕ) (x : ℝ) :
    fockSum 0 m x = x ^ m / (Nat.factorial m : ℝ) := by
  unfold fockSum
  rw [Nat.zero_min]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, one_mul]

private lemma fockDisp_zero_left (m : ℕ) (x : ℝ) :
    fockDisp 0 m x = Real.exp (-(x ^ 2) / 2) * x ^ m / Real.sqrt (Nat.factorial m : ℝ) := by
  rw [fockDisp_eq, fockSum_zero_left]
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hsq : Real.sqrt (Nat.factorial m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  field_simp [hsq]
  rw [Real.sq_sqrt (le_of_lt hm_pos)]
  ring

private lemma fockSum_succ_left (n m : ℕ) (x : ℝ) :
    ((n + 1 : ℕ) : ℝ) * fockSum (n + 1) m x =
      (match m with | 0 => 0 | m' + 1 => fockSum n m' x) - x * fockSum n m x := by
  have hsplit :
      ((n + 1 : ℕ) : ℝ) * fockSum (n + 1) m x =
      (∑ j ∈ Finset.range (min (n + 1) m + 1),
        (j : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ)))) +
      (∑ j ∈ Finset.range (min (n + 1) m + 1),
        ((n + 1 - j : ℕ) : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ)))) := by
    unfold fockSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n + 1 := by have := Finset.mem_range.mp hj; omega
    have hnat : ((n + 1 : ℕ) : ℝ) = (j : ℝ) + ((n + 1 - j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_of_le hj_le).symm
    rw [hnat, add_mul]
  have hsum1 :
      (∑ j ∈ Finset.range (min (n + 1) m + 1),
        (j : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ)))) =
      match m with | 0 => 0 | m' + 1 => fockSum n m' x := by
    cases m with
    | zero => simp
    | succ m' =>
      unfold fockSum
      have hmin : min (n + 1) (m' + 1) = min n m' + 1 := Nat.succ_min_succ n m'
      rw [hmin, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 : m' + 1 - (k + 1) = m' - k := by omega
      have h2 : n + 1 - (k + 1) = n - k := by omega
      rw [h1, h2, hfac]
      field_simp [hk_ne]
  have hsum2 :
      (∑ j ∈ Finset.range (min (n + 1) m + 1),
        ((n + 1 - j : ℕ) : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ)))) =
      -(x * fockSum n m x) := by
    have hreduce :
        (∑ j ∈ Finset.range (min (n + 1) m + 1),
          ((n + 1 - j : ℕ) : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ)))) =
        ∑ j ∈ Finset.range (min n m + 1),
          ((n + 1 - j : ℕ) : ℝ) * (x ^ (m - j) * (-x) ^ (n + 1 - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n + 1 - j) : ℝ) * (Nat.factorial (m - j) : ℝ))) := by
      by_cases hnm : m ≤ n
      · rw [min_eq_right (by omega : m ≤ n + 1), min_eq_right hnm]
      · rw [min_eq_left (by omega : n + 1 ≤ m), min_eq_left (by omega : n ≤ m), Finset.sum_range_succ]
        simp
    rw [hreduce]
    unfold fockSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have hsub : n + 1 - j = (n - j) + 1 := by omega
    rw [hsub, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hne : (((n - j) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden_ne : (Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ) ≠ 0 := by
      positivity
    field_simp [hne, hden_ne]
  rw [hsplit, hsum1, hsum2]
  cases m <;> ring

private lemma fockDisp_ladder_left (n m : ℕ) (x : ℝ) :
    Real.sqrt ((n + 1 : ℕ) : ℝ) * fockDisp (n + 1) m x =
      (match m with | 0 => 0 | m' + 1 => Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp n m' x) -
        x * fockDisp n m x := by
  have h1 := fockSum_succ_left n m x
  have hfac_n : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hsqrt_n :
      Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial m : ℝ)) =
      ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) := by
    rw [hfac_n, mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
        ← mul_assoc, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
  rw [fockDisp_eq (n + 1) m x]
  have hstep :
      Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (Real.exp (-(x ^ 2) / 2) * Real.sqrt ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial m : ℝ)) *
          fockSum (n + 1) m x) =
      Real.exp (-(x ^ 2) / 2) * Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * fockSum (n + 1) m x) := by
    calc Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (Real.exp (-(x ^ 2) / 2) * Real.sqrt ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial m : ℝ)) *
            fockSum (n + 1) m x)
        = Real.exp (-(x ^ 2) / 2) *
            (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial m : ℝ))) *
            fockSum (n + 1) m x := by ring
      _ = Real.exp (-(x ^ 2) / 2) * Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * fockSum (n + 1) m x) := by rw [hsqrt_n]; ring
  rw [hstep, h1]
  cases m with
  | zero =>
    simp only [fockDisp_eq]
    ring
  | succ m' =>
    simp only [fockDisp_eq]
    have hfac_m : (Nat.factorial (m' + 1) : ℝ) = ((m' + 1 : ℕ) : ℝ) * (Nat.factorial m' : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hsqrt_m :
        Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial (m' + 1) : ℝ)) =
        Real.sqrt ((m' + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m' : ℝ)) := by
      rw [hfac_m, show (Nat.factorial n : ℝ) * (((m' + 1 : ℕ) : ℝ) * (Nat.factorial m' : ℝ)) =
          ((m' + 1 : ℕ) : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial m' : ℝ)) by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ))]
    rw [mul_sub, ← mul_assoc]
    conv_lhs => arg 1; rw [hsqrt_m]
    ring

private lemma fockDisp_ladder_right (n m : ℕ) (x : ℝ) :
    Real.sqrt ((m + 1 : ℕ) : ℝ) * fockDisp n (m + 1) x =
      (match n with | 0 => 0 | n' + 1 => Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' m x) +
        x * fockDisp n m x := by
  have h := fockDisp_ladder_left m n (-x)
  rw [← fockDisp_symm n (m + 1) x, ← fockDisp_symm n m x] at h
  cases n with
  | zero =>
    simp only at h ⊢
    linarith
  | succ n' =>
    simp only at h ⊢
    rw [← fockDisp_symm n' m x] at h
    linarith

private lemma nat_factorial_le_pow_mul_sub (m j : ℕ) (hj : j ≤ m) :
    Nat.factorial m ≤ (m + 1) ^ j * Nat.factorial (m - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjm : j ≤ m := by omega
    have hsub : m - j = (m - (j + 1)) + 1 := by omega
    have h1 := ih hjm
    rw [hsub, Nat.factorial_succ] at h1
    have hle : m - (j + 1) + 1 ≤ m + 1 := by omega
    calc Nat.factorial m ≤ (m + 1) ^ j * ((m - (j + 1) + 1) * Nat.factorial (m - (j + 1))) := h1
      _ ≤ (m + 1) ^ j * ((m + 1) * Nat.factorial (m - (j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
      _ = (m + 1) ^ (j + 1) * Nat.factorial (m - (j + 1)) := by rw [pow_succ]; ring

private lemma fockDisp_bound (n : ℕ) (x : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |fockDisp n m x| ≤ C * ((m + 1 : ℝ) ^ n * (|x| + 1) ^ m / Real.sqrt (Nat.factorial m : ℝ)) := by
  set R : ℝ := |x| + 1
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  have hR_pos : 0 < R := by linarith
  set C : ℝ := Real.exp (-(x ^ 2) / 2) * Real.sqrt (Nat.factorial n : ℝ) * ((n + 1 : ℝ) * R ^ n)
  refine ⟨C, by positivity, fun m => ?_⟩
  rw [fockDisp_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (Nat.factorial n : ℝ))]
  have hsum_bd :
      |fockSum n m x| ≤
        ((n + 1 : ℝ) * R ^ n) * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) := by
    unfold fockSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (min n m + 1),
        |x ^ (m - j) * (-x) ^ (n - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ))| ≤
          R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) := by
      intro j hj
      have hj_le_n : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have hj_le_m : j ≤ m := by have := Finset.mem_range.mp hj; omega
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial j : ℝ) *
            (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ))]
      have hx1 : |x| ^ (m - j) ≤ R ^ m := by
        calc |x| ^ (m - j) ≤ R ^ (m - j) := pow_le_pow_left₀ (abs_nonneg x) (by linarith) _
          _ ≤ R ^ m := pow_le_pow_right₀ hR_ge (Nat.sub_le m j)
      have hx2 : |x| ^ (n - j) ≤ R ^ n := by
        calc |x| ^ (n - j) ≤ R ^ (n - j) := pow_le_pow_left₀ (abs_nonneg x) (by linarith) _
          _ ≤ R ^ n := pow_le_pow_right₀ hR_ge (Nat.sub_le n j)
      have hfac_m : (Nat.factorial m : ℝ) ≤ (m + 1 : ℝ) ^ n * (Nat.factorial (m - j) : ℝ) := by
        have hreal : (Nat.factorial m : ℝ) ≤ (m + 1 : ℝ) ^ j * (Nat.factorial (m - j) : ℝ) := by
          exact_mod_cast nat_factorial_le_pow_mul_sub m j hj_le_m
        have hpow : (m + 1 : ℝ) ^ j ≤ (m + 1 : ℝ) ^ n :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hj_le_n
        exact hreal.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
      have hden_ge : (Nat.factorial (m - j) : ℝ) ≤
          (Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
        have h2 : (1 : ℝ) ≤ (Nat.factorial (n - j) : ℝ) := by exact_mod_cast Nat.factorial_pos (n - j)
        have h12 : (1 : ℝ) ≤ (Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) := by nlinarith
        calc (Nat.factorial (m - j) : ℝ) = 1 * (Nat.factorial (m - j) : ℝ) := (one_mul _).symm
          _ ≤ ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ)) * (Nat.factorial (m - j) : ℝ) :=
              mul_le_mul_of_nonneg_right h12 (by positivity)
      calc |x| ^ (m - j) * |x| ^ (n - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ))
          ≤ R ^ m * R ^ n / (Nat.factorial (m - j) : ℝ) := by
            apply div_le_div₀ (by positivity) (mul_le_mul hx1 hx2 (by positivity) (by positivity))
              (by positivity) hden_ge
        _ ≤ R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial (m - j) : ℝ))]
            have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
            rw [show R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) * (Nat.factorial (m - j) : ℝ) =
                R ^ m * R ^ n * (((m + 1 : ℝ) ^ n * (Nat.factorial (m - j) : ℝ)) / (Nat.factorial m : ℝ)) by ring]
            have hge1 : 1 ≤ ((m + 1 : ℝ) ^ n * (Nat.factorial (m - j) : ℝ)) / (Nat.factorial m : ℝ) :=
              (one_le_div hm_pos).mpr hfac_m
            nlinarith [mul_nonneg (pow_nonneg (le_of_lt hR_pos) m) (pow_nonneg (le_of_lt hR_pos) n)]
    calc ∑ j ∈ Finset.range (min n m + 1),
          |x ^ (m - j) * (-x) ^ (n - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) * (Nat.factorial (m - j) : ℝ))|
        ≤ ∑ _j ∈ Finset.range (min n m + 1),
            R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((min n m + 1 : ℕ) : ℝ) * (R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ))) := by
          simp
      _ ≤ (n + 1 : ℝ) * (R ^ n * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : min n m + 1 ≤ n + 1 := Nat.add_le_add_right (min_le_left n m) 1
          exact_mod_cast this
      _ = ((n + 1 : ℝ) * R ^ n) * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ)) := by ring
  have hsqrt_m_pos : 0 < Real.sqrt (Nat.factorial m : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hmul :
      Real.exp (-(x ^ 2) / 2) * (Real.sqrt (Nat.factorial n : ℝ) * Real.sqrt (Nat.factorial m : ℝ)) *
        |fockSum n m x| ≤
      Real.exp (-(x ^ 2) / 2) * (Real.sqrt (Nat.factorial n : ℝ) * Real.sqrt (Nat.factorial m : ℝ)) *
        (((n + 1 : ℝ) * R ^ n) * ((m + 1 : ℝ) ^ n * R ^ m / (Nat.factorial m : ℝ))) :=
    mul_le_mul_of_nonneg_left hsum_bd (by positivity)
  refine hmul.trans_eq ?_
  have hsq : Real.sqrt (Nat.factorial m : ℝ) ^ 2 = (Nat.factorial m : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := by positivity
  dsimp [C]
  field_simp [ne_of_gt hsqrt_m_pos, hm_ne]
  rw [hsq]

private lemma summable_poly_pow_div_factorial (k : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => (m + 1 : ℝ) ^ k * R ^ m / (Nat.factorial m : ℝ)) := by
  have hdom : Summable (fun m : ℕ => ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k * R) ^ m / (Nat.factorial m : ℝ))) :=
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ k * R)).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  have hm1 : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
    have : m + 1 ≤ 2 ^ (m + 1) := le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hpow : (m + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ m := by
    calc (m + 1 : ℝ) ^ k ≤ ((2 : ℝ) ^ (m + 1)) ^ k := pow_le_pow_left₀ (by positivity) hm1 k
      _ = (2 : ℝ) ^ ((m + 1) * k) := (pow_mul 2 (m + 1) k).symm
      _ = (2 : ℝ) ^ (k + k * m) := by congr 1; ring
      _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m := by rw [pow_add, pow_mul]
  calc (m + 1 : ℝ) ^ k * R ^ m / (Nat.factorial m : ℝ)
      ≤ ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ m) * R ^ m / (Nat.factorial m : ℝ) := by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hR m))
          (by positivity)
    _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ k * R) ^ m / (Nat.factorial m : ℝ)) := by
        rw [mul_pow]; ring

private lemma summable_fockDisp_mul (n₁ n₂ k : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => (m + 1 : ℝ) ^ k * (fockDisp n₁ m x * fockDisp n₂ m x)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := fockDisp_bound n₁ x
  obtain ⟨C₂, hC₂, hb₂⟩ := fockDisp_bound n₂ x
  have hdom := (summable_poly_pow_div_factorial (k + n₁ + n₂) ((|x| + 1) ^ 2) (by positivity)).mul_left (C₁ * C₂)
  refine Summable.of_norm_bounded hdom fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℝ) ^ k)]
  have h1 := hb₁ m
  have h2 := hb₂ m
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  have hsq : Real.sqrt (Nat.factorial m : ℝ) ^ 2 = (Nat.factorial m : ℝ) :=
    Real.sq_sqrt (le_of_lt hm_pos)
  calc (m + 1 : ℝ) ^ k * (|fockDisp n₁ m x| * |fockDisp n₂ m x|)
      ≤ (m + 1 : ℝ) ^ k *
          ((C₁ * ((m + 1 : ℝ) ^ n₁ * (|x| + 1) ^ m / Real.sqrt (Nat.factorial m : ℝ))) *
           (C₂ * ((m + 1 : ℝ) ^ n₂ * (|x| + 1) ^ m / Real.sqrt (Nat.factorial m : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (by positivity)
    _ = C₁ * C₂ * ((m + 1 : ℝ) ^ (k + n₁ + n₂) * ((|x| + 1) ^ 2) ^ m / (Nat.factorial m : ℝ)) := by
        have hp1 : (m + 1 : ℝ) ^ (k + n₁ + n₂) = (m + 1 : ℝ) ^ k * (m + 1 : ℝ) ^ n₁ * (m + 1 : ℝ) ^ n₂ := by
          rw [pow_add, pow_add]
        have hp2 : ((|x| + 1) ^ 2) ^ m = (|x| + 1) ^ m * (|x| + 1) ^ m := by
          rw [← pow_mul, mul_comm 2 m, pow_mul, sq]
        rw [hp1, hp2]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hm_pos), ne_of_gt hm_pos]
        rw [hsq]
        ring

private lemma summable_fockDisp_mul_shift (n₁ n₂ : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => Real.sqrt ((m + 1 : ℕ) : ℝ) * (fockDisp n₁ m x * fockDisp n₂ (m + 1) x)) := by
  have hrew : (fun m : ℕ => Real.sqrt ((m + 1 : ℕ) : ℝ) * (fockDisp n₁ m x * fockDisp n₂ (m + 1) x)) =
      fun m => fockDisp n₁ m x * (Real.sqrt ((m + 1 : ℕ) : ℝ) * fockDisp n₂ (m + 1) x) := by
    ext m; ring
  rw [hrew]
  cases n₂ with
  | zero =>
    have hpt : (fun m : ℕ => fockDisp n₁ m x * (Real.sqrt ((m + 1 : ℕ) : ℝ) * fockDisp 0 (m + 1) x)) =
        fun m => x * (fockDisp n₁ m x * fockDisp 0 m x) := by
      ext m; rw [fockDisp_ladder_right]; simp; ring
    rw [hpt]
    exact (summable_fockDisp_mul n₁ 0 0 x).congr (fun m => by simp) |>.mul_left x
  | succ n₂' =>
    have hpt : (fun m : ℕ => fockDisp n₁ m x * (Real.sqrt ((m + 1 : ℕ) : ℝ) * fockDisp (n₂' + 1) (m + 1) x)) =
        fun m => Real.sqrt ((n₂' + 1 : ℕ) : ℝ) * (fockDisp n₁ m x * fockDisp n₂' m x) +
          x * (fockDisp n₁ m x * fockDisp (n₂' + 1) m x) := by
      ext m; rw [fockDisp_ladder_right]; simp; ring
    rw [hpt]
    exact ((summable_fockDisp_mul n₁ n₂' 0 x).congr (fun m => by simp) |>.mul_left _).add
      ((summable_fockDisp_mul n₁ (n₂' + 1) 0 x).congr (fun m => by simp) |>.mul_left x)

/-- Orthonormality of the rows of `fockDisp`: `∑' m, fockDisp n m x * fockDisp n' m x = δ_{n,n'}`. -/
theorem fockDisp_orthonormal (n n' : ℕ) (x : ℝ) :
    HasSum (fun m : ℕ => fockDisp n m x * fockDisp n' m x) (if n = n' then 1 else 0) := by
  induction n generalizing n' with
  | zero =>
    cases n' with
    | zero =>
      simp only [↓reduceIte]
      have hexp : HasSum (fun m : ℕ => (x ^ 2) ^ m / (Nat.factorial m : ℝ)) (Real.exp (x ^ 2)) := by
        have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x ^ 2)
        simpa [Real.exp_eq_exp_ℝ] using h
      have hmul := hexp.mul_left (Real.exp (-(x ^ 2)))
      have hprod : Real.exp (-(x ^ 2)) * Real.exp (x ^ 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hprod] at hmul
      refine hmul.congr_fun fun m => ?_
      rw [fockDisp_zero_left]
      have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      have hsq : Real.sqrt (Nat.factorial m : ℝ) * Real.sqrt (Nat.factorial m : ℝ) = (Nat.factorial m : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hm_pos)
      have hexp2 : Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2) = Real.exp (-(x ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hxpow : x ^ m * x ^ m = (x ^ 2) ^ m := by rw [← mul_pow, sq]
      symm
      calc Real.exp (-(x ^ 2)) * ((x ^ 2) ^ m / (Nat.factorial m : ℝ))
          = (Real.exp (-(x ^ 2) / 2) * Real.exp (-(x ^ 2) / 2)) *
              ((x ^ m * x ^ m) / (Real.sqrt (Nat.factorial m : ℝ) * Real.sqrt (Nat.factorial m : ℝ))) := by
            rw [hexp2, hxpow, hsq]
        _ = (Real.exp (-(x ^ 2) / 2) * x ^ m / Real.sqrt (Nat.factorial m : ℝ)) *
              (Real.exp (-(x ^ 2) / 2) * x ^ m / Real.sqrt (Nat.factorial m : ℝ)) := by ring
    | succ k =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte]
      have hsumm : Summable (fun m : ℕ => fockDisp 0 m x * fockDisp (k + 1) m x) := by
        simpa using summable_fockDisp_mul 0 (k + 1) 0 x
      have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      suffices hzero : (∑' m : ℕ, Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp 0 m x * fockDisp (k + 1) m x)) = 0 by
        rw [tsum_mul_left] at hzero
        have hts : (∑' m : ℕ, fockDisp 0 m x * fockDisp (k + 1) m x) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hsqrt_pos)
        rw [← hts]
        exact hsumm.hasSum
      have hpt : (fun m : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp 0 m x * fockDisp (k + 1) m x)) =
          fun m => (match m with | 0 => 0 | m' + 1 => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)) -
            x * (fockDisp k m x * fockDisp 0 m x) := by
        ext m
        have hl := fockDisp_ladder_left k m x
        cases m with
        | zero =>
          simp only at hl ⊢
          calc Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp 0 0 x * fockDisp (k + 1) 0 x)
              = fockDisp 0 0 x * (Real.sqrt ((k + 1 : ℕ) : ℝ) * fockDisp (k + 1) 0 x) := by ring
            _ = fockDisp 0 0 x * (0 - x * fockDisp k 0 x) := by rw [hl]
            _ = 0 - x * (fockDisp k 0 x * fockDisp 0 0 x) := by ring
        | succ m' =>
          simp only at hl ⊢
          calc Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp 0 (m' + 1) x * fockDisp (k + 1) (m' + 1) x)
              = fockDisp 0 (m' + 1) x * (Real.sqrt ((k + 1 : ℕ) : ℝ) * fockDisp (k + 1) (m' + 1) x) := by ring
            _ = fockDisp 0 (m' + 1) x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp k m' x - x * fockDisp k (m' + 1) x) := by
                rw [hl]
            _ = Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x) -
                  x * (fockDisp k (m' + 1) x * fockDisp 0 (m' + 1) x) := by ring
      rw [hpt]
      have hs1 : Summable (fun m : ℕ => match m with
          | 0 => 0
          | m' + 1 => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)) := by
        rw [← summable_nat_add_iff 1]
        exact summable_fockDisp_mul_shift k 0 x
      have hs2 : Summable (fun m : ℕ => x * (fockDisp k m x * fockDisp 0 m x)) :=
        ((summable_fockDisp_mul k 0 0 x).congr (fun m => by simp)).mul_left x
      rw [hs1.tsum_sub hs2, hs1.tsum_eq_zero_add]
      simp only [zero_add]
      have hshift_eq : (fun m' : ℕ => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)) =
          fun m' => x * (fockDisp k m' x * fockDisp 0 m' x) := by
        ext m'
        have hr := fockDisp_ladder_right 0 m' x
        simp only [zero_add] at hr
        calc Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)
            = fockDisp k m' x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp 0 (m' + 1) x) := by ring
          _ = fockDisp k m' x * (x * fockDisp 0 m' x) := by rw [hr]
          _ = x * (fockDisp k m' x * fockDisp 0 m' x) := by ring
      rw [hshift_eq, sub_self]
  | succ k ih =>
    have hsumm : Summable (fun m : ℕ => fockDisp (k + 1) m x * fockDisp n' m x) := by
      simpa using summable_fockDisp_mul (k + 1) n' 0 x
    have hsqrt_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    suffices hval : (∑' m : ℕ, Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp (k + 1) m x * fockDisp n' m x)) =
        Real.sqrt ((k + 1 : ℕ) : ℝ) * (if k + 1 = n' then 1 else 0) by
      rw [tsum_mul_left] at hval
      have hts : (∑' m : ℕ, fockDisp (k + 1) m x * fockDisp n' m x) = (if k + 1 = n' then 1 else 0) :=
        mul_left_cancel₀ (ne_of_gt hsqrt_pos) hval
      rw [← hts]
      exact hsumm.hasSum
    have hpt : (fun m : ℕ => Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp (k + 1) m x * fockDisp n' m x)) =
        fun m => (match m with | 0 => 0 | m' + 1 => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp n' (m' + 1) x)) -
          x * (fockDisp k m x * fockDisp n' m x) := by
      ext m
      have hl := fockDisp_ladder_left k m x
      cases m with
      | zero =>
        simp only at hl ⊢
        calc Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp (k + 1) 0 x * fockDisp n' 0 x)
            = (Real.sqrt ((k + 1 : ℕ) : ℝ) * fockDisp (k + 1) 0 x) * fockDisp n' 0 x := by ring
          _ = (0 - x * fockDisp k 0 x) * fockDisp n' 0 x := by rw [hl]
          _ = 0 - x * (fockDisp k 0 x * fockDisp n' 0 x) := by ring
      | succ m' =>
        simp only at hl ⊢
        calc Real.sqrt ((k + 1 : ℕ) : ℝ) * (fockDisp (k + 1) (m' + 1) x * fockDisp n' (m' + 1) x)
            = (Real.sqrt ((k + 1 : ℕ) : ℝ) * fockDisp (k + 1) (m' + 1) x) * fockDisp n' (m' + 1) x := by ring
          _ = (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp k m' x - x * fockDisp k (m' + 1) x) * fockDisp n' (m' + 1) x := by
              rw [hl]
          _ = Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp n' (m' + 1) x) -
                x * (fockDisp k (m' + 1) x * fockDisp n' (m' + 1) x) := by ring
    rw [hpt]
    have hs1 : Summable (fun m : ℕ => match m with
        | 0 => 0
        | m' + 1 => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp n' (m' + 1) x)) := by
      rw [← summable_nat_add_iff 1]
      exact summable_fockDisp_mul_shift k n' x
    have hs2 : Summable (fun m : ℕ => x * (fockDisp k m x * fockDisp n' m x)) :=
      ((summable_fockDisp_mul k n' 0 x).congr (fun m => by simp)).mul_left x
    rw [hs1.tsum_sub hs2, hs1.tsum_eq_zero_add]
    simp only [zero_add]
    cases n' with
    | zero =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_zero]
      have hshift_eq : (fun m' : ℕ => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)) =
          fun m' => x * (fockDisp k m' x * fockDisp 0 m' x) := by
        ext m'
        have hr := fockDisp_ladder_right 0 m' x
        simp only [zero_add] at hr
        calc Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp 0 (m' + 1) x)
            = fockDisp k m' x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp 0 (m' + 1) x) := by ring
          _ = fockDisp k m' x * (x * fockDisp 0 m' x) := by rw [hr]
          _ = x * (fockDisp k m' x * fockDisp 0 m' x) := by ring
      rw [hshift_eq, sub_self]
    | succ j =>
      have hshift_eq : (fun m' : ℕ => Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp (j + 1) (m' + 1) x)) =
          fun m' => Real.sqrt ((j + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp j m' x) +
            x * (fockDisp k m' x * fockDisp (j + 1) m' x) := by
        ext m'
        have hr := fockDisp_ladder_right (j + 1) m' x
        simp only at hr
        calc Real.sqrt ((m' + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp (j + 1) (m' + 1) x)
            = fockDisp k m' x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp (j + 1) (m' + 1) x) := by ring
          _ = fockDisp k m' x * (Real.sqrt ((j + 1 : ℕ) : ℝ) * fockDisp j m' x + x * fockDisp (j + 1) m' x) := by
              rw [hr]
          _ = Real.sqrt ((j + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp j m' x) +
                x * (fockDisp k m' x * fockDisp (j + 1) m' x) := by ring
      rw [hshift_eq]
      have hsj : Summable (fun m' : ℕ => Real.sqrt ((j + 1 : ℕ) : ℝ) * (fockDisp k m' x * fockDisp j m' x)) :=
        ((summable_fockDisp_mul k j 0 x).congr (fun m => by simp)).mul_left _
      rw [hsj.tsum_add hs2, add_sub_cancel_right, tsum_mul_left, (ih j).tsum_eq]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]

private lemma fockDisp_mul_m (n m : ℕ) (x : ℝ) :
    (m : ℝ) * fockDisp n m x =
      ((n : ℝ) + x ^ 2) * fockDisp n m x +
      x * (match n with | 0 => 0 | n' + 1 => Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' m x) +
      x * (Real.sqrt ((n + 1 : ℕ) : ℝ) * fockDisp (n + 1) m x) := by
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    have hl1 := fockDisp_ladder_left n 0 x
    simp only [zero_sub] at hl1
    cases n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, add_zero]
      rw [hl1]; ring
    | succ n' =>
      have hl0 := fockDisp_ladder_left n' 0 x
      simp only [zero_sub] at hl0
      have hsq : Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 1 : ℕ) : ℝ) = ((n' + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      rw [hl1]
      have hmul_s : ((n' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) 0 x =
          -(x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' 0 x)) := by
        calc ((n' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) 0 x
            = Real.sqrt ((n' + 1 : ℕ) : ℝ) * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) 0 x) := by
              rw [← mul_assoc, hsq]
          _ = Real.sqrt ((n' + 1 : ℕ) : ℝ) * (-(x * fockDisp n' 0 x)) := by rw [hl0]
          _ = -(x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' 0 x)) := by ring
      linarith
  | succ m' =>
    have hr := fockDisp_ladder_right n m' x
    have hl_n := fockDisp_ladder_left n (m' + 1) x
    simp only at hl_n
    have hm_sq : Real.sqrt ((m' + 1 : ℕ) : ℝ) * Real.sqrt ((m' + 1 : ℕ) : ℝ) = ((m' + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hstep1 : ((m' + 1 : ℕ) : ℝ) * fockDisp n (m' + 1) x =
        Real.sqrt ((m' + 1 : ℕ) : ℝ) * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp n (m' + 1) x) := by
      rw [← mul_assoc, hm_sq]
    rw [hstep1, hr]
    cases n with
    | zero =>
      simp only [zero_add, Nat.cast_zero, mul_zero, add_zero]
      have hl0 := fockDisp_ladder_left 0 (m' + 1) x
      simp only at hl0
      calc Real.sqrt ((m' + 1 : ℕ) : ℝ) * (x * fockDisp 0 m' x)
          = x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp 0 m' x) := by ring
        _ = x * (Real.sqrt ((0 + 1 : ℕ) : ℝ) * fockDisp 1 (m' + 1) x + x * fockDisp 0 (m' + 1) x) := by
            congr 1; linarith
        _ = x ^ 2 * fockDisp 0 (m' + 1) x + x * (Real.sqrt ((0 + 1 : ℕ) : ℝ) * fockDisp 1 (m' + 1) x) := by
            ring
    | succ n' =>
      have hl_prev := fockDisp_ladder_left n' (m' + 1) x
      simp only at hl_prev
      have hsq_n : Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 1 : ℕ) : ℝ) = ((n' + 1 : ℕ) : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hA : Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp n' m' x =
          Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) (m' + 1) x + x * fockDisp n' (m' + 1) x := by
        linarith
      have hB : Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) m' x =
          Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) * fockDisp (n' + 2) (m' + 1) x + x * fockDisp (n' + 1) (m' + 1) x := by
        linarith
      calc Real.sqrt ((m' + 1 : ℕ) : ℝ) *
            (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' m' x + x * fockDisp (n' + 1) m' x)
          = Real.sqrt ((n' + 1 : ℕ) : ℝ) * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp n' m' x) +
            x * (Real.sqrt ((m' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) m' x) := by ring
        _ = Real.sqrt ((n' + 1 : ℕ) : ℝ) *
              (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp (n' + 1) (m' + 1) x + x * fockDisp n' (m' + 1) x) +
            x * (Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) * fockDisp (n' + 2) (m' + 1) x + x * fockDisp (n' + 1) (m' + 1) x) := by
            rw [hA, hB]
        _ = (Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 1 : ℕ) : ℝ)) * fockDisp (n' + 1) (m' + 1) x +
            x ^ 2 * fockDisp (n' + 1) (m' + 1) x +
            x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' (m' + 1) x) +
            x * (Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) * fockDisp (n' + 2) (m' + 1) x) := by ring
        _ = (((n' + 1 : ℕ) : ℝ) + x ^ 2) * fockDisp (n' + 1) (m' + 1) x +
            x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' (m' + 1) x) +
            x * (Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) * fockDisp (n' + 2) (m' + 1) x) := by
            rw [hsq_n]; ring

theorem landauTransW_nonneg (B : ℝ) (n m : ℕ) (K : Euc 2) :
    0 ≤ landauTransW B n m K := sq_nonneg _

theorem landauTransW_sum_one (B : ℝ) (n : ℕ) (K : Euc 2) :
    HasSum (fun m : ℕ => landauTransW B n m K) 1 := by
  have h := fockDisp_orthonormal n n (‖K‖ / Real.sqrt (2 * B))
  simp only [↓reduceIte] at h
  exact h.congr_fun fun m => by simp [landauTransW, sq]

theorem landauTransW_mean (B : ℝ) (hB : 0 < B) (n : ℕ) (K : Euc 2) :
    HasSum (fun m : ℕ => (m : ℝ) * landauTransW B n m K) ((n : ℝ) + ‖K‖ ^ 2 / (2 * B)) := by
  set x : ℝ := ‖K‖ / Real.sqrt (2 * B)
  have hx2 : x ^ 2 = ‖K‖ ^ 2 / (2 * B) := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * B)]
  rw [← hx2]
  have h1 : HasSum (fun m : ℕ => ((n : ℝ) + x ^ 2) * (fockDisp n m x * fockDisp n m x)) ((n : ℝ) + x ^ 2) := by
    simpa using (fockDisp_orthonormal n n x).mul_left ((n : ℝ) + x ^ 2)
  have h3 : HasSum (fun m : ℕ => x * (Real.sqrt ((n + 1 : ℕ) : ℝ) * (fockDisp (n + 1) m x * fockDisp n m x))) 0 := by
    have hne : n + 1 ≠ n := by omega
    have ho := fockDisp_orthonormal (n + 1) n x
    simp only [hne, ↓reduceIte] at ho
    simpa using (ho.mul_left (Real.sqrt ((n + 1 : ℕ) : ℝ))).mul_left x
  cases n with
  | zero =>
    have hsum := h1.add h3
    rw [add_zero] at hsum
    refine hsum.congr_fun fun m => ?_
    have hmul := fockDisp_mul_m 0 m x
    change (m : ℝ) * (fockDisp 0 m x) ^ 2 = _
    rw [sq, ← mul_assoc, hmul]
    simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, Nat.cast_one, Real.sqrt_one, one_mul]
    ring
  | succ n' =>
    have h2 : HasSum (fun m : ℕ => x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * (fockDisp n' m x * fockDisp (n' + 1) m x))) 0 := by
      have hne : n' ≠ n' + 1 := by omega
      have ho := fockDisp_orthonormal n' (n' + 1) x
      simp only [hne, ↓reduceIte] at ho
      simpa using (ho.mul_left (Real.sqrt ((n' + 1 : ℕ) : ℝ))).mul_left x
    have hsum := (h1.add h2).add h3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr_fun fun m => ?_
    have hmul := fockDisp_mul_m (n' + 1) m x
    change (m : ℝ) * (fockDisp (n' + 1) m x) ^ 2 = _
    rw [sq, ← mul_assoc, hmul]
    ring

theorem landauTransW_variance (B : ℝ) (hB : 0 < B) (n : ℕ) (K : Euc 2) :
    HasSum (fun m : ℕ => ((m : ℝ) - ((n : ℝ) + ‖K‖ ^ 2 / (2 * B))) ^ 2 * landauTransW B n m K)
      ((2 * (n : ℝ) + 1) * (‖K‖ ^ 2 / (2 * B))) := by
  set x : ℝ := ‖K‖ / Real.sqrt (2 * B)
  have hx2 : x ^ 2 = ‖K‖ ^ 2 / (2 * B) := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * B)]
  rw [← hx2]
  have hdiff : ∀ m : ℕ, ((m : ℝ) - ((n : ℝ) + x ^ 2)) * fockDisp n m x =
      x * (match n with | 0 => 0 | n' + 1 => Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' m x) +
      x * (Real.sqrt ((n + 1 : ℕ) : ℝ) * fockDisp (n + 1) m x) := by
    intro m
    have hmul := fockDisp_mul_m n m x
    linarith
  cases n with
  | zero =>
    have hsum := (fockDisp_orthonormal 1 1 x).mul_left (x ^ 2)
    simp only [↓reduceIte, mul_one] at hsum
    have htarget : (2 * ((0 : ℕ) : ℝ) + 1) * x ^ 2 = x ^ 2 := by ring
    rw [htarget]
    refine hsum.congr_fun fun m => ?_
    change ((m : ℝ) - (((0 : ℕ) : ℝ) + x ^ 2)) ^ 2 * (fockDisp 0 m x) ^ 2 =
      x ^ 2 * (fockDisp 1 m x * fockDisp 1 m x)
    rw [← mul_pow, hdiff m]
    simp only [mul_zero, zero_add, Nat.cast_one, Real.sqrt_one, one_mul]
    ring
  | succ n' =>
    have hA : HasSum (fun m : ℕ => (x ^ 2 * ((n' + 1 : ℕ) : ℝ)) * (fockDisp n' m x * fockDisp n' m x))
        (x ^ 2 * ((n' + 1 : ℕ) : ℝ)) := by
      simpa using (fockDisp_orthonormal n' n' x).mul_left (x ^ 2 * ((n' + 1 : ℕ) : ℝ))
    have hB' : HasSum (fun m : ℕ => (x ^ 2 * ((n' + 2 : ℕ) : ℝ)) * (fockDisp (n' + 2) m x * fockDisp (n' + 2) m x))
        (x ^ 2 * ((n' + 2 : ℕ) : ℝ)) := by
      simpa using (fockDisp_orthonormal (n' + 2) (n' + 2) x).mul_left (x ^ 2 * ((n' + 2 : ℕ) : ℝ))
    have hC : HasSum (fun m : ℕ => (2 * x ^ 2 * Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 2 : ℕ) : ℝ)) *
          (fockDisp n' m x * fockDisp (n' + 2) m x)) 0 := by
      have hne : n' ≠ n' + 2 := by omega
      have ho := fockDisp_orthonormal n' (n' + 2) x
      simp only [hne, ↓reduceIte] at ho
      simpa using ho.mul_left _
    have htot := (hA.add hB').add hC
    have hval : x ^ 2 * ((n' + 1 : ℕ) : ℝ) + x ^ 2 * ((n' + 2 : ℕ) : ℝ) + 0 =
        (2 * ((n' + 1 : ℕ) : ℝ) + 1) * x ^ 2 := by push_cast; ring
    rw [hval] at htot
    refine htot.congr_fun fun m => ?_
    change ((m : ℝ) - (((n' + 1 : ℕ) : ℝ) + x ^ 2)) ^ 2 * (fockDisp (n' + 1) m x) ^ 2 = _
    rw [← mul_pow, hdiff m]
    have hs1 : Real.sqrt ((n' + 1 : ℕ) : ℝ) ^ 2 = ((n' + 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hs2 : Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) ^ 2 = ((n' + 2 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    symm
    calc (x ^ 2 * ((n' + 1 : ℕ) : ℝ)) * (fockDisp n' m x * fockDisp n' m x) +
          (x ^ 2 * ((n' + 2 : ℕ) : ℝ)) * (fockDisp (n' + 2) m x * fockDisp (n' + 2) m x) +
          (2 * x ^ 2 * Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 2 : ℕ) : ℝ)) *
            (fockDisp n' m x * fockDisp (n' + 2) m x)
        = (x ^ 2 * Real.sqrt ((n' + 1 : ℕ) : ℝ) ^ 2) * (fockDisp n' m x * fockDisp n' m x) +
          (x ^ 2 * Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) ^ 2) * (fockDisp (n' + 2) m x * fockDisp (n' + 2) m x) +
          (2 * x ^ 2 * Real.sqrt ((n' + 1 : ℕ) : ℝ) * Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ)) *
            (fockDisp n' m x * fockDisp (n' + 2) m x) := by rw [hs1, hs2]
      _ = (x * (Real.sqrt ((n' + 1 : ℕ) : ℝ) * fockDisp n' m x) +
          x * (Real.sqrt ((n' + 1 + 1 : ℕ) : ℝ) * fockDisp (n' + 2) m x)) ^ 2 := by ring

/-! ### Part 2: Landau-level projection norms and Hilbert–Schmidt pair splitting (eq. (6.2)) -/

/-- Squared norm of the projection of `efunc k` onto Landau level `n`. -/
def magProjNormSq {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B) (k n : ℕ) : ℝ :=
  ∑' j : ℕ, ‖∫ x : Euc 2, star (M.landauBasis n j x) * M.efunc k x‖ ^ 2

/-- Squared Hilbert–Schmidt norm `‖Π_n 1_O Π_m‖_HS²`. -/
def magHsSq {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B) (n m : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, ‖∫ x in O, star (M.landauBasis n p.1 x) * M.landauBasis m p.2 x‖ ^ 2

private lemma memLp_star_complex {f : Euc 2 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun x : Euc 2 => star (f x)) 2 volume :=
  hf.norm.mono' (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => (norm_star (f x)).le)

private lemma integrable_star_mul_of_memLp {f g : Euc 2 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x : Euc 2 => star (f x) * g x) volume :=
  (memLp_star_complex hf).integrable_mul hg

private lemma norm_sq_integral_eq_re_star_mul {f : Euc 2 → ℂ} (hf : MemLp f 2 volume) :
    (∫ x : Euc 2, ‖f x‖ ^ 2) = (∫ x : Euc 2, star (f x) * f x).re := by
  have hint := integrable_star_mul_of_memLp hf hf
  have hre : (∫ x : Euc 2, star (f x) * f x).re = ∫ x : Euc 2, (star (f x) * f x).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  congr 1
  ext x
  have h1 : star (f x) * f x = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  rw [h1, Complex.ofReal_re]

private lemma inner_conj_symm {f g : Euc 2 → ℂ} :
    star (∫ x : Euc 2, star (f x) * g x) = ∫ x : Euc 2, star (g x) * f x := by
  change starRingEnd ℂ (∫ x : Euc 2, star (f x) * g x) = _
  rw [← integral_conj]
  congr 1
  ext x
  simp [mul_comm]

private lemma prod_mk_inj_left {α β : Type*} (a : α) : Function.Injective (fun b : β => (a, b)) :=
  fun _ _ h => (Prod.mk.inj h).2

theorem magnetic_projNormSq_nonneg {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (k n : ℕ) : 0 ≤ magProjNormSq M k n :=
  tsum_nonneg fun _ => sq_nonneg _

theorem magnetic_projNormSq_sum_one {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (k : ℕ) : HasSum (fun n : ℕ => magProjNormSq M k n) 1 := by
  have hcomp := M.landauBasis_complete (M.efunc k) (M.efunc_memLp k)
  have hnorm1 : (∫ x : Euc 2, ‖M.efunc k x‖ ^ 2) = 1 := by
    rw [norm_sq_integral_eq_re_star_mul (M.efunc_memLp k), M.efunc_orthonormal k k]
    simp
  rw [hnorm1] at hcomp
  exact hcomp.prod_fiberwise fun n => (hcomp.summable.comp_injective (prod_mk_inj_left n)).hasSum

private def gammaProj {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (m r : ℕ) (x : Euc 2) : ℂ :=
  ∑ k ∈ I, (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y) * M.efunc k x

private lemma gammaProj_memLp {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (m r : ℕ) : MemLp (gammaProj M I m r) 2 volume := by
  have h : MemLp (fun x : Euc 2 => ∑ k ∈ I,
      (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y) * M.efunc k x) 2 volume := by
    have h1 := memLp_finsetSum I (f := fun k (x : Euc 2) =>
      (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y) * M.efunc k x)
      (fun k _ => (M.efunc_memLp k).const_mul _)
    simpa [Finset.sum_apply] using h1
  exact h

private lemma gammaProj_inner {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (n j m r : ℕ) :
    (∫ x : Euc 2, star (M.landauBasis n j x) * gammaProj M I m r x) =
      ∑ k ∈ I, (∫ x : Euc 2, star (M.landauBasis n j x) * M.efunc k x) *
        (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y) := by
  have hmul : (fun x : Euc 2 => star (M.landauBasis n j x) * gammaProj M I m r x) =
      fun x => ∑ k ∈ I, (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y) *
        (star (M.landauBasis n j x) * M.efunc k x) := by
    ext x; dsimp [gammaProj]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  rw [hmul, integral_finsetSum I (fun k _ =>
    (integrable_star_mul_of_memLp (M.landauBasis_memLp n j) (M.efunc_memLp k)).const_mul _)]
  apply Finset.sum_congr rfl; intro k _
  rw [integral_const_mul, mul_comm]

private lemma gammaProj_star_mul_self {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (m r : ℕ) :
    (∫ x : Euc 2, star (gammaProj M I m r x) * gammaProj M I m r x) =
      ∑ k ∈ I, (((‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2 : ℝ)) : ℂ) := by
  set coeff : ℕ → ℂ := fun k => ∫ y : Euc 2, star (M.efunc k y) * M.landauBasis m r y
  have hexp : (fun x : Euc 2 => star (gammaProj M I m r x) * gammaProj M I m r x) =
      fun x => ∑ k ∈ I, ∑ l ∈ I, (star (coeff k) * coeff l) * (star (M.efunc k x) * M.efunc l x) := by
    ext x
    change starRingEnd ℂ (∑ k ∈ I, coeff k * M.efunc k x) * (∑ l ∈ I, coeff l * M.efunc l x) = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [map_mul]
    change (starRingEnd ℂ (coeff k) * starRingEnd ℂ (M.efunc k x)) * (coeff l * M.efunc l x) =
      (starRingEnd ℂ (coeff k) * coeff l) * (starRingEnd ℂ (M.efunc k x) * M.efunc l x)
    ring
  rw [hexp, integral_finsetSum I (fun k _ =>
    integrable_finsetSum I (fun l _ =>
      (integrable_star_mul_of_memLp (M.efunc_memLp k) (M.efunc_memLp l)).const_mul _))]
  apply Finset.sum_congr rfl; intro k hk
  rw [integral_finsetSum I (fun l _ =>
    (integrable_star_mul_of_memLp (M.efunc_memLp k) (M.efunc_memLp l)).const_mul _)]
  have hterm : ∀ l ∈ I,
      (∫ x : Euc 2, (star (coeff k) * coeff l) * (star (M.efunc k x) * M.efunc l x)) =
      if k = l then star (coeff k) * coeff k else 0 := by
    intro l _; rw [integral_const_mul, M.efunc_orthonormal k l]
    split_ifs with hkl
    · subst hkl; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq I k]
  simp only [hk, ↓reduceIte]
  have hsym : star (coeff k) = ∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y := inner_conj_symm
  have hnorm_eq : ‖coeff k‖ = ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ := by
    rw [← hsym, norm_star]
  rw [show star (coeff k) * coeff k = ((‖coeff k‖ ^ 2 : ℝ) : ℂ) by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl, hnorm_eq]

private lemma gammaProj_norm_sq {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (m r : ℕ) :
    (∫ x : Euc 2, ‖gammaProj M I m r x‖ ^ 2) =
      ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2 := by
  rw [norm_sq_integral_eq_re_star_mul (gammaProj_memLp M I m r), gammaProj_star_mul_self,
      Complex.re_sum]
  apply Finset.sum_congr rfl; intro k _
  exact Complex.ofReal_re _

private lemma residProj_norm_sq {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {B : ℝ} (M : MagneticLandauData O B) (I : Finset ℕ) (n j : ℕ) :
    (∫ x : Euc 2, ‖O.indicator (M.landauBasis n j) x - gammaProj M I n j x‖ ^ 2) =
      (∫ x in O, ‖M.landauBasis n j x‖ ^ 2) -
        ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2 := by
  set f₁ : Euc 2 → ℂ := O.indicator (M.landauBasis n j)
  set f₂ : Euc 2 → ℂ := gammaProj M I n j
  have hf₁ : MemLp f₁ 2 volume := (M.landauBasis_memLp n j).indicator hO.1.measurableSet.nullMeasurableSet
  have hf₂ : MemLp f₂ 2 volume := gammaProj_memLp M I n j
  change (∫ x : Euc 2, ‖(f₁ - f₂) x‖ ^ 2) = _
  rw [norm_sq_integral_eq_re_star_mul (hf₁.sub hf₂)]
  have h11 := integrable_star_mul_of_memLp hf₁ hf₁
  have h12 := integrable_star_mul_of_memLp hf₁ hf₂
  have h21 := integrable_star_mul_of_memLp hf₂ hf₁
  have h22 := integrable_star_mul_of_memLp hf₂ hf₂
  have hsubA : Integrable (fun x : Euc 2 => star (f₁ x) * f₁ x - star (f₁ x) * f₂ x) volume :=
    h11.sub h12
  have hsubB : Integrable (fun x : Euc 2 => star (f₂ x) * f₁ x - star (f₂ x) * f₂ x) volume :=
    h21.sub h22
  have hexp : (fun x : Euc 2 => star ((f₁ - f₂) x) * (f₁ - f₂) x) =
      fun x => (star (f₁ x) * f₁ x - star (f₁ x) * f₂ x) - (star (f₂ x) * f₁ x - star (f₂ x) * f₂ x) := by
    ext x; simp only [Pi.sub_apply, star_sub]; ring
  rw [hexp, integral_sub hsubA hsubB, integral_sub h11 h12, integral_sub h21 h22]
  have hf₁f₂ : (fun x : Euc 2 => star (f₁ x) * f₂ x) =
      fun x => star (M.landauBasis n j x) * f₂ x := by
    ext x
    by_cases hx : x ∈ O
    · simp [f₁, Set.indicator_of_mem hx]
    · have hf₂0 : f₂ x = 0 := Finset.sum_eq_zero fun k _ => by simp [M.efunc_support k x hx]
      simp [f₁, Set.indicator_of_notMem hx, hf₂0]
  have hint12 : (∫ x : Euc 2, star (f₁ x) * f₂ x) = ∫ x : Euc 2, star (f₂ x) * f₂ x := by
    rw [hf₁f₂, gammaProj_inner M I n j n j, gammaProj_star_mul_self]
    apply Finset.sum_congr rfl; intro k _
    rw [← inner_conj_symm (f := M.landauBasis n j) (g := M.efunc k), mul_comm]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  have hint21 : (∫ x : Euc 2, star (f₂ x) * f₁ x) = star (∫ x : Euc 2, star (f₁ x) * f₂ x) :=
    inner_conj_symm.symm
  have hnorm1 : (∫ x : Euc 2, star (f₁ x) * f₁ x).re = ∫ x in O, ‖M.landauBasis n j x‖ ^ 2 := by
    rw [← norm_sq_integral_eq_re_star_mul hf₁]
    have hind : (fun x : Euc 2 => ‖f₁ x‖ ^ 2) = O.indicator (fun x => ‖M.landauBasis n j x‖ ^ 2) := by
      ext x; by_cases hx : x ∈ O <;> simp [f₁, Set.indicator, hx]
    rw [hind, integral_indicator hO.1.measurableSet]
  have hnorm2 : (∫ x : Euc 2, star (f₂ x) * f₂ x).re =
      ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2 := by
    rw [← norm_sq_integral_eq_re_star_mul hf₂]
    exact gammaProj_norm_sq M I n j
  rw [hint21, hint12]
  simp only [Complex.sub_re]
  have hsub_cancel :
      ((∫ x : Euc 2, star (f₁ x) * f₁ x).re - (∫ x : Euc 2, star (f₂ x) * f₂ x).re) -
        ((∫ x : Euc 2, star (f₂ x) * f₂ x).re - (∫ x : Euc 2, star (f₂ x) * f₂ x).re) =
      (∫ x : Euc 2, star (f₁ x) * f₁ x).re - (∫ x : Euc 2, star (f₂ x) * f₂ x).re := by ring
  change ((∫ x : Euc 2, star (f₁ x) * f₁ x).re - (∫ x : Euc 2, star (f₂ x) * f₂ x).re) -
    ((∫ x : Euc 2, star (f₂ x) * f₂ x).re - (∫ x : Euc 2, star (f₂ x) * f₂ x).re) = _
  rw [hsub_cancel, hnorm1, hnorm2]

private def magEntryA {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (n m : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∫ x in O, star (M.landauBasis n p.1 x) * M.landauBasis m p.2 x

private def magEntryB {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (n m : ℕ) (p : ℕ × ℕ) : ℂ :=
  ∑ k ∈ I, (∫ x : Euc 2, star (M.landauBasis n p.1 x) * M.efunc k x) *
    (∫ x : Euc 2, star (M.efunc k x) * M.landauBasis m p.2 x)

private def magEntryC {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (n m : ℕ) (p : ℕ × ℕ) : ℂ :=
  magEntryA M n m p - magEntryB M I n m p

private lemma summable_of_ennreal_tsum_ne_top {α : Type*} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (htop : (∑' x, ENNReal.ofReal (f x)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hf (c := (∑' x, ENNReal.ofReal (f x)).toReal) fun s => ?_
  have h1 : ENNReal.ofReal (∑ x ∈ s, f x) ≤ ∑' x, ENNReal.ofReal (f x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x)]
    exact ENNReal.sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h1

private lemma ennreal_tsum_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∑' a : α, f i a) = ∑' a : α, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← ENNReal.tsum_add]
    congr 1; ext a; rw [Finset.sum_insert hi]

private lemma magEntryB_summable {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    (I : Finset ℕ) (n m : ℕ) :
    Summable (fun p : ℕ × ℕ => ‖magEntryB M I n m p‖ ^ 2) := by
  have hrow : ∀ r : ℕ, Summable (fun j : ℕ => ‖magEntryB M I n m (j, r)‖ ^ 2) ∧
      (∑' j : ℕ, ‖magEntryB M I n m (j, r)‖ ^ 2) ≤
        ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2 := by
    intro r
    have hcomp := M.landauBasis_complete (gammaProj M I m r) (gammaProj_memLp M I m r)
    rw [gammaProj_norm_sq] at hcomp
    have hfib_pt : ∀ j : ℕ,
        ((fun p : ℕ × ℕ => ‖∫ x : Euc 2, star (M.landauBasis p.1 p.2 x) * gammaProj M I m r x‖ ^ 2) ∘
          fun j : ℕ => (n, j)) j =
        ‖magEntryB M I n m (j, r)‖ ^ 2 := fun j => by
      change ‖∫ x : Euc 2, star (M.landauBasis n j x) * gammaProj M I m r x‖ ^ 2 = _
      rw [gammaProj_inner M I n j m r]; rfl
    have hfiber : Summable (fun j : ℕ => ‖magEntryB M I n m (j, r)‖ ^ 2) :=
      (hcomp.summable.comp_injective (prod_mk_inj_left n)).congr hfib_pt
    refine ⟨hfiber, ?_⟩
    refine hfiber.tsum_le_of_sum_le fun s => ?_
    have hmap : (∑ j ∈ s, ‖magEntryB M I n m (j, r)‖ ^ 2) =
        ∑ p ∈ s.image (fun j => (n, j)),
          ‖∫ x : Euc 2, star (M.landauBasis p.1 p.2 x) * gammaProj M I m r x‖ ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      apply Finset.sum_congr rfl
      intro j _
      exact (hfib_pt j).symm
    rw [hmap, ← hcomp.tsum_eq]
    exact hcomp.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hdom_r : Summable (fun r : ℕ =>
      ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2) :=
    summable_sum fun k _ => by
      have hs := (M.landauBasis_complete (M.efunc k) (M.efunc_memLp k)).summable.comp_injective
        (prod_mk_inj_left m)
      exact hs.congr fun _ => rfl
  have hsum_r : Summable (fun r : ℕ => ∑' j : ℕ, ‖magEntryB M I n m (j, r)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun r => tsum_nonneg fun _ => sq_nonneg _)
      (fun r => (hrow r).2) hdom_r
  have hfin : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖magEntryB M I n m p‖ ^ 2)) ≠ ⊤ := by
    have hprod : (∑' p : ℕ × ℕ, ENNReal.ofReal (‖magEntryB M I n m p‖ ^ 2)) =
        ∑' j : ℕ, ∑' r : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2) :=
      ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (‖magEntryB M I n m p‖ ^ 2))
    rw [hprod, ENNReal.tsum_comm]
    have hbd : (∑' r : ℕ, ∑' j : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2)) ≤
        ∑' r : ℕ, ENNReal.ofReal (∑' j : ℕ, ‖magEntryB M I n m (j, r)‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum; intro r
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => sq_nonneg _) (hrow r).1]
    have htop : (∑' r : ℕ, ENNReal.ofReal (∑' j : ℕ, ‖magEntryB M I n m (j, r)‖ ^ 2)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => tsum_nonneg fun _ => sq_nonneg _) hsum_r]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htop hbd
  exact summable_of_ennreal_tsum_ne_top (fun _ => sq_nonneg _) hfin

private lemma magEntryC_inner {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {B : ℝ} (M : MagneticLandauData O B) (I : Finset ℕ) (n j m r : ℕ) :
    (∫ x : Euc 2, star (M.landauBasis m r x) *
      (O.indicator (M.landauBasis n j) x - gammaProj M I n j x)) =
    star (magEntryC M I n m (j, r)) := by
  have hmul_sub : (fun x : Euc 2 => star (M.landauBasis m r x) *
      (O.indicator (M.landauBasis n j) x - gammaProj M I n j x)) =
    fun x => star (M.landauBasis m r x) * O.indicator (M.landauBasis n j) x -
      star (M.landauBasis m r x) * gammaProj M I n j x := by
    ext x; ring
  rw [hmul_sub, integral_sub
    (integrable_star_mul_of_memLp (M.landauBasis_memLp m r)
      ((M.landauBasis_memLp n j).indicator hO.1.measurableSet.nullMeasurableSet))
    (integrable_star_mul_of_memLp (M.landauBasis_memLp m r) (gammaProj_memLp M I n j)),
    gammaProj_inner M I m r n j]
  have h1 : (∫ x : Euc 2, star (M.landauBasis m r x) * O.indicator (M.landauBasis n j) x) =
      star (magEntryA M n m (j, r)) := by
    have hind : (fun x : Euc 2 => star (M.landauBasis m r x) * O.indicator (M.landauBasis n j) x) =
        O.indicator (fun x => star (M.landauBasis m r x) * M.landauBasis n j x) := by
      ext x; by_cases hx : x ∈ O <;> simp [Set.indicator, hx]
    rw [hind, integral_indicator hO.1.measurableSet]
    dsimp [magEntryA]
    change _ = starRingEnd ℂ _
    rw [← integral_conj]
    congr 1; ext x; simp [mul_comm]
  have h2 : (∑ k ∈ I, (∫ x : Euc 2, star (M.landauBasis m r x) * M.efunc k x) *
        (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis n j y)) = star (magEntryB M I n m (j, r)) := by
    dsimp [magEntryB]
    change _ = starRingEnd ℂ _
    rw [map_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [map_mul]
    have ha' : star (∫ x : Euc 2, star (M.landauBasis n j x) * M.efunc k x) =
        ∫ y : Euc 2, star (M.efunc k y) * M.landauBasis n j y := inner_conj_symm
    have hb' : star (∫ x : Euc 2, star (M.efunc k x) * M.landauBasis m r x) =
        ∫ x : Euc 2, star (M.landauBasis m r x) * M.efunc k x := inner_conj_symm
    change (∫ x : Euc 2, star (M.landauBasis m r x) * M.efunc k x) *
        (∫ y : Euc 2, star (M.efunc k y) * M.landauBasis n j y) =
      star (∫ x : Euc 2, star (M.landauBasis n j x) * M.efunc k x) *
        star (∫ x : Euc 2, star (M.efunc k x) * M.landauBasis m r x)
    rw [ha', hb', mul_comm]
  rw [h1, h2]
  dsimp [magEntryC]
  exact (map_sub (starRingEnd ℂ) _ _).symm

/-- Continuity of the complex Fock displacement matrix element `fockDispC B n m`. -/
lemma fockDispC_continuous (B : ℝ) (n m : ℕ) : Continuous (fockDispC B n m) := by
  unfold fockDispC
  have hα : Continuous (fun K : Euc 2 =>
      ((K 0 : ℂ) + Complex.I * (K 1 : ℂ)) / (Real.sqrt (2 * B) : ℂ)) :=
    ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
      (continuous_const.mul
        (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)))).div_const _
  refine Continuous.mul ?_ (continuous_finsetSum _ fun j _ => ?_)
  · exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        ((((continuous_norm : Continuous fun K : Euc 2 => ‖K‖).pow 2).neg).div_const (4 * B)))).mul
      continuous_const
  · exact ((hα.pow (m - j)).mul (((continuous_star.comp hα).neg).pow (n - j))).div_const _

/-- Exact squared modulus `‖fockDispC B n m K‖² = landauTransW B n m K` for `B > 0`. -/
lemma fockDispC_norm_sq {B : ℝ} (hB : 0 < B) (n m : ℕ) (K : Euc 2) :
    ‖fockDispC B n m K‖ ^ 2 = landauTransW B n m K := by
  set sB : ℝ := Real.sqrt (2 * B)
  have hsB_pos : 0 < sB := Real.sqrt_pos.mpr (by linarith)
  set r : ℝ := ‖K‖ / sB
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg K) hsB_pos.le
  set z : ℂ := (K 0 : ℂ) + Complex.I * (K 1 : ℂ)
  set α : ℂ := z / (sB : ℂ)
  have hz_norm : ‖z‖ = ‖K‖ := by
    have hsq : ‖z‖ ^ 2 = ‖K‖ ^ 2 := by
      have hz2 : ‖z‖ ^ 2 = (K 0) ^ 2 + (K 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z, sq]
      have hK2 : ‖K‖ ^ 2 = (K 0) ^ 2 + (K 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      linarith
    have := sq_eq_sq₀ (norm_nonneg z) (norm_nonneg K)
    exact this.mp hsq
  have hα_norm : ‖α‖ = r := by
    dsimp [α, r]
    rw [norm_div, hz_norm, Complex.norm_real, Real.norm_of_nonneg hsB_pos.le]
  have hunit : ∃ u : ℂ, ‖u‖ = 1 ∧ u * star u = 1 ∧ α = (r : ℂ) * u ∧ star α = (r : ℂ) * star u := by
    by_cases hr0 : r = 0
    · refine ⟨1, by simp, by simp, ?_, ?_⟩
      · have hα0 : α = 0 := norm_eq_zero.mp (hα_norm.trans hr0)
        simp [hα0, hr0]
      · have hα0 : α = 0 := norm_eq_zero.mp (hα_norm.trans hr0)
        simp [hα0, hr0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
      refine ⟨α / (r : ℂ), ?_, ?_, ?_, ?_⟩
      · rw [norm_div, hα_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr0]
      · have hnorm1 : ‖α / (r : ℂ)‖ = 1 := by
          rw [norm_div, hα_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr0]
        rw [Complex.star_def, Complex.mul_conj', hnorm1]; norm_num
      · field_simp [hrC]
      · simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
        field_simp [hrC]
  obtain ⟨u, hu_norm, hu_mul, hα_eq, hα_star⟩ := hunit
  set phase : ℂ := if n ≤ m then u ^ (m - n) else (star u) ^ (n - m)
  have hphase_norm : ‖phase‖ = 1 := by
    dsimp [phase]
    split_ifs <;> simp [hu_norm]
  have hterm : ∀ j ∈ Finset.range (min n m + 1),
      α ^ (m - j) * (-star α) ^ (n - j) =
        phase * ((r ^ (m - j) * (-r) ^ (n - j) : ℝ) : ℂ) := by
    intro j hj
    have hj_le : j ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjn : j ≤ n := le_trans hj_le (min_le_left n m)
    have hjm : j ≤ m := le_trans hj_le (min_le_right n m)
    have h1 : α ^ (m - j) * (-star α) ^ (n - j) =
        (u ^ (m - j) * (star u) ^ (n - j)) * (((r : ℂ) ^ (m - j) * (-(r : ℂ)) ^ (n - j))) := by
      rw [hα_star, hα_eq, mul_pow, show -((r : ℂ) * star u) = (-(r : ℂ)) * star u by ring, mul_pow]
      ring
    rw [h1]
    have hcast : ((r : ℂ) ^ (m - j) * (-(r : ℂ)) ^ (n - j)) =
        ((r ^ (m - j) * (-r) ^ (n - j) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    congr 1
    dsimp [phase]
    by_cases hnm : n ≤ m
    · simp only [hnm, ↓reduceIte]
      have hsub : m - j = (m - n) + (n - j) := by omega
      have hu_mul' : u * (starRingEnd ℂ) u = 1 := by simpa only [Complex.star_def] using hu_mul
      rw [hsub, pow_add, mul_assoc, ← mul_pow, hu_mul', one_pow, mul_one]
    · simp only [hnm, ↓reduceIte]
      have hsub : n - j = (n - m) + (m - j) := by omega
      have hu_mul' : u * (starRingEnd ℂ) u = 1 := by simpa only [Complex.star_def] using hu_mul
      rw [hsub, pow_add, mul_comm ((starRingEnd ℂ) u ^ (n - m)), ← mul_assoc, ← mul_pow, hu_mul',
          one_pow, one_mul]
  have hexp : -(‖K‖ ^ 2) / (4 * B) = -(r ^ 2) / 2 := by
    dsimp [r, sB]
    rw [div_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * B)]
    field_simp [ne_of_gt hB]
    ring
  have hfock_eq : fockDispC B n m K = phase * (fockDisp n m r : ℂ) := by
    unfold fockDispC fockDisp
    change (Real.exp (-(‖K‖ ^ 2) / (4 * B)) *
        Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) : ℂ) *
        (∑ j ∈ Finset.range (min n m + 1),
          α ^ (m - j) * (-star α) ^ (n - j) /
            (((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) *
              (Nat.factorial (m - j) : ℝ) : ℝ) : ℂ)) =
      phase * ((Real.exp (-(r ^ 2) / 2) *
        Real.sqrt ((Nat.factorial n : ℝ) * (Nat.factorial m : ℝ)) *
        ∑ j ∈ Finset.range (min n m + 1),
          r ^ (m - j) * (-r) ^ (n - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) *
              (Nat.factorial (m - j) : ℝ)) : ℝ) : ℂ)
    rw [hexp]
    have hsum : (∑ j ∈ Finset.range (min n m + 1),
          α ^ (m - j) * (-star α) ^ (n - j) /
            (((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) *
              (Nat.factorial (m - j) : ℝ) : ℝ) : ℂ)) =
        phase * ((∑ j ∈ Finset.range (min n m + 1),
          r ^ (m - j) * (-r) ^ (n - j) /
            ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ) *
              (Nat.factorial (m - j) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hterm j hj, mul_div_assoc]
      push_cast; rfl
    rw [hsum]
    push_cast; ring
  rw [hfock_eq, norm_mul, hphase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- Bound `landauTransW B n m K ≤ 1` (from `landauTransW_sum_one`). -/
lemma landauTransW_le_one (B : ℝ) (n m : ℕ) (K : Euc 2) :
    landauTransW B n m K ≤ 1 := by
  have hsum := landauTransW_sum_one B n K
  have hle := hsum.summable.le_tsum m (fun k _ => landauTransW_nonneg B n k K)
  rwa [hsum.tsum_eq] at hle

/-- Two-level Weyl–Plancherel identity with scalar normalization `M.weylNormConst`, derived from
Folland's Theorem 1.30 (`guidingWeyl_plancherel`), `fourier_plancherel_L2`, and
`landau_fourier_factorization`. -/
private lemma landau_weyl_plancherel_with_const {O : Set (Euc 2)} {B : ℝ} (hB : 0 < B)
    (M : MagneticLandauData O B) (u : Euc 2 → ℂ) (hu_int : Integrable u volume)
    (hu_L2 : MemLp u 2 volume) (n m : ℕ) :
    Integrable (fun K : Euc 2 =>
      ‖∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x‖ ^ 2 *
        landauTransW B n m K) ∧
    HasSum (fun p : ℕ × ℕ =>
      ‖∫ x : Euc 2, star (M.landauBasis n p.1 x) * u x * M.landauBasis m p.2 x‖ ^ 2)
      (M.weylNormConst * (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ K : Euc 2,
          ‖∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x‖ ^ 2 *
            landauTransW B n m K) := by
  let hatU : Euc 2 → ℂ := fun K => ∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x
  have hhatU_L2 : MemLp hatU 2 volume := (M.fourier_plancherel_L2 u hu_int hu_L2).1
  let f : Euc 2 → ℂ := fun K => hatU K * fockDispC B n m K
  have hfc_le : ∀ K : Euc 2, ‖fockDispC B n m K‖ ≤ 1 := fun K => by
    have hsq : ‖fockDispC B n m K‖ ^ 2 ≤ 1 ^ 2 := by
      rw [fockDispC_norm_sq hB, one_pow]; exact landauTransW_le_one B n m K
    exact le_of_sq_le_sq hsq zero_le_one
  have hf_L2 : MemLp f 2 volume :=
    hhatU_L2.norm.mono'
      (hhatU_L2.aestronglyMeasurable.mul (fockDispC_continuous B n m).aestronglyMeasurable)
      (Eventually.of_forall fun K => by
        calc ‖f K‖ = ‖hatU K‖ * ‖fockDispC B n m K‖ := norm_mul _ _
          _ ≤ ‖hatU K‖ * 1 := mul_le_mul_of_nonneg_left (hfc_le K) (norm_nonneg _)
          _ = ‖hatU K‖ := mul_one _)
  have hf_norm_sq : ∀ K : Euc 2, ‖f K‖ ^ 2 = ‖hatU K‖ ^ 2 * landauTransW B n m K := fun K => by
    dsimp [f]; rw [norm_mul, mul_pow, fockDispC_norm_sq hB]
  have hf_sq_int : Integrable (fun K : Euc 2 => ‖f K‖ ^ 2) volume := hf_L2.norm.integrable_sq
  have hInt : Integrable (fun K : Euc 2 => ‖hatU K‖ ^ 2 * landauTransW B n m K) volume := by
    simpa only [hf_norm_sq] using hf_sq_int
  have hSum := M.guidingWeyl_plancherel f hf_L2
  simp_rw [hf_norm_sq] at hSum
  have hentry : ∀ p : ℕ × ℕ,
      ((((2 * Real.pi) ^ (-(2 : ℝ)) : ℝ) : ℂ)) * ∫ K : Euc 2, f K * M.guidingWeyl p.1 p.2 K =
        ∫ x : Euc 2, star (M.landauBasis n p.1 x) * u x * M.landauBasis m p.2 x := fun p =>
    (M.landau_fourier_factorization u hu_int hu_L2 n m p.1 p.2).symm
  simp_rw [hentry] at hSum
  exact ⟨hInt, hSum⟩

/-- Derivation of the normalization constant `M.weylNormConst = B / (2π)` (Section 6,
`polya_sums.tex` after eq. (6.3)) by summing over `m` for `u = 1_O` and using
`landauTransW_sum_one`, `landauBasis_complete`, `landau_local_density`, and
`fourier_plancherel_L2`. -/
theorem MagneticLandauData.weylNormConst_eq {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {B : ℝ} (hB : 0 < B) (M : MagneticLandauData O B) :
    M.weylNormConst = B / (2 * Real.pi) := by
  let u : Euc 2 → ℂ := O.indicator (fun _ => (1 : ℂ))
  have hu_int : Integrable u volume :=
    (integrableOn_const (hs := hO.2.2.ne) (C := (1 : ℂ))).integrable_indicator hO.1.measurableSet
  have hu_L2 : MemLp u 2 volume :=
    memLp_indicator_const 2 hO.1.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr hO.2.2.ne)
  have hhat : ∀ K : Euc 2,
      (∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x) = hatInd O K := fun K => by
    have heq : (fun x : Euc 2 => Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x) =
        O.indicator (fun x => Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) := by
      ext x; by_cases hx : x ∈ O <;> simp [u, hx]
    rw [heq, integral_indicator hO.1.measurableSet]; rfl
  have hentry : ∀ m : ℕ, ∀ p : ℕ × ℕ,
      (∫ x : Euc 2, star (M.landauBasis 0 p.1 x) * u x * M.landauBasis m p.2 x) =
        ∫ x in O, star (M.landauBasis 0 p.1 x) * M.landauBasis m p.2 x := fun m p => by
    have heq : (fun x : Euc 2 => star (M.landauBasis 0 p.1 x) * u x * M.landauBasis m p.2 x) =
        O.indicator (fun x => star (M.landauBasis 0 p.1 x) * M.landauBasis m p.2 x) := by
      ext x; by_cases hx : x ∈ O <;> simp [u, hx]
    rw [heq, integral_indicator hO.1.measurableSet]
  -- Fourier Plancherel for `u = 1_O`
  obtain ⟨hhat_L2, hplanch_u⟩ := M.fourier_plancherel_L2 u hu_int hu_L2
  have hhat_sq_int : Integrable (fun K : Euc 2 => ‖hatInd O K‖ ^ 2) volume := by
    simpa only [hhat] using hhat_L2.norm.integrable_sq
  have hu_norm_int : (∫ x : Euc 2, ‖u x‖ ^ 2) = vol O := by
    have heq : (fun x : Euc 2 => ‖u x‖ ^ 2) = O.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ O <;> simp [u, hx]
    rw [heq, integral_indicator hO.1.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hplanch : (2 * Real.pi) ^ (-(2 : ℝ)) * ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 = vol O := by
    simpa only [hhat, hu_norm_int] using hplanch_u
  -- Per-`m` identity with `M.weylNormConst`
  let g : ℕ → ℕ → ℕ → ℝ := fun m j₁ j₂ =>
    ‖∫ x in O, star (M.landauBasis 0 j₁ x) * M.landauBasis m j₂ x‖ ^ 2
  let a : ℕ → ℝ := fun m => ∑' p : ℕ × ℕ, g m p.1 p.2
  have ha_hasSum : ∀ m : ℕ, HasSum (fun p : ℕ × ℕ => g m p.1 p.2)
      (M.weylNormConst * (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K) := by
    intro m
    have h := (landau_weyl_plancherel_with_const hB M u hu_int hu_L2 0 m).2
    simpa only [hhat, hentry m] using h
  have ha_eq : ∀ m : ℕ, a m = M.weylNormConst * (2 * Real.pi) ^ (-(2 : ℝ)) *
      ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K := fun m => (ha_hasSum m).tsum_eq
  -- LHS sum over `m`: `∑' m, a m = B * vol O / (2π)` via `landauBasis_complete` + `landau_local_density`
  have hLHS_enn : (∑' m : ℕ, ENNReal.ofReal (a m)) = ENNReal.ofReal (B * vol O / (2 * Real.pi)) := by
    have ha_enn : ∀ m : ℕ, ENNReal.ofReal (a m) =
        ∑' j₁ : ℕ, ∑' j₂ : ℕ, ENNReal.ofReal (g m j₁ j₂) := by
      intro m
      dsimp [a]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (ha_hasSum m).summable,
          ENNReal.tsum_prod']
    simp_rw [ha_enn]
    rw [ENNReal.tsum_comm]
    have hinner_j1 : ∀ j₁ : ℕ,
        (∑' m : ℕ, ∑' j₂ : ℕ, ENNReal.ofReal (g m j₁ j₂)) =
          ENNReal.ofReal (∫ x in O, ‖M.landauBasis 0 j₁ x‖ ^ 2) := by
      intro j₁
      let v : Euc 2 → ℂ := O.indicator (M.landauBasis 0 j₁)
      have hv_L2 : MemLp v 2 volume :=
        (M.landauBasis_memLp 0 j₁).indicator hO.1.measurableSet.nullMeasurableSet
      have hcomp := M.landauBasis_complete v hv_L2
      have hterm_eq : ∀ q : ℕ × ℕ,
          ‖∫ x : Euc 2, star (M.landauBasis q.1 q.2 x) * v x‖ ^ 2 = g q.1 j₁ q.2 := by
        intro q
        have h1 : (fun x : Euc 2 => star (M.landauBasis q.1 q.2 x) * v x) =
            O.indicator (fun x => star (M.landauBasis q.1 q.2 x) * M.landauBasis 0 j₁ x) := by
          ext x; by_cases hx : x ∈ O <;> simp [v, hx]
        rw [h1, integral_indicator hO.1.measurableSet]
        have hconj : (∫ x in O, star (M.landauBasis q.1 q.2 x) * M.landauBasis 0 j₁ x) =
            starRingEnd ℂ (∫ x in O, star (M.landauBasis 0 j₁ x) * M.landauBasis q.1 q.2 x) := by
          rw [← integral_conj]
          congr 1; ext x; simp [mul_comm]
        rw [hconj, Complex.norm_conj]
      have hv_norm : (∫ x : Euc 2, ‖v x‖ ^ 2) = ∫ x in O, ‖M.landauBasis 0 j₁ x‖ ^ 2 := by
        have h1 : (fun x : Euc 2 => ‖v x‖ ^ 2) =
            O.indicator (fun x => ‖M.landauBasis 0 j₁ x‖ ^ 2) := by
          ext x; by_cases hx : x ∈ O <;> simp [v, hx]
        rw [h1, integral_indicator hO.1.measurableSet]
      simp_rw [hterm_eq, hv_norm] at hcomp
      rw [show (∑' m : ℕ, ∑' j₂ : ℕ, ENNReal.ofReal (g m j₁ j₂)) =
            ∑' q : ℕ × ℕ, ENNReal.ofReal (g q.1 j₁ q.2) from
          (ENNReal.tsum_prod' (f := fun q : ℕ × ℕ => ENNReal.ofReal (g q.1 j₁ q.2))).symm,
          ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hcomp.summable, hcomp.tsum_eq]
    simp_rw [hinner_j1]
    have hdens := M.landau_local_density 0
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _)
        hdens.summable, hdens.tsum_eq]
  -- RHS sum over `m`: `HasSum a (M.weylNormConst * vol O)` via dominated convergence
  let I : ℕ → ℝ := fun m => ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K
  have hI_hasSum : HasSum I (∫ K : Euc 2, ‖hatInd O K‖ ^ 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => integral_nonneg fun K =>
      mul_nonneg (sq_nonneg _) (landauTransW_nonneg B 0 m K))]
    have hpart : ∀ N : ℕ, (∑ m ∈ Finset.range N, I m) =
        ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * ∑ m ∈ Finset.range N, landauTransW B 0 m K := by
      intro N
      have hInt_m : ∀ m : ℕ, Integrable (fun K : Euc 2 => ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K) :=
        fun m => by
          have h := (landau_weyl_plancherel_with_const hB M u hu_int hu_L2 0 m).1
          simpa only [hhat] using h
      rw [← integral_finsetSum (Finset.range N) (fun m _ => hInt_m m)]
      congr 1; ext K; rw [Finset.mul_sum]
    have hfun_eq : (fun N : ℕ => ∑ m ∈ Finset.range N, I m) =
        (fun N : ℕ => ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * ∑ m ∈ Finset.range N, landauTransW B 0 m K) :=
      funext hpart
    rw [hfun_eq]
    refine tendsto_integral_of_dominated_convergence (fun K => ‖hatInd O K‖ ^ 2) ?_ hhat_sq_int ?_ ?_
    · intro N
      have hInt_m : ∀ m : ℕ, Integrable (fun K : Euc 2 => ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K) :=
        fun m => by
          have h := (landau_weyl_plancherel_with_const hB M u hu_int hu_L2 0 m).1
          simpa only [hhat] using h
      have hsum_int : Integrable (fun K : Euc 2 =>
          ∑ m ∈ Finset.range N, ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K) :=
        integrable_finsetSum (Finset.range N) (fun m _ => hInt_m m)
      have hfun : (fun K : Euc 2 => ‖hatInd O K‖ ^ 2 * ∑ m ∈ Finset.range N, landauTransW B 0 m K) =
          (fun K : Euc 2 => ∑ m ∈ Finset.range N, ‖hatInd O K‖ ^ 2 * landauTransW B 0 m K) := by
        ext K; rw [Finset.mul_sum]
      rw [hfun]; exact hsum_int.aestronglyMeasurable
    · intro N
      refine Eventually.of_forall fun K => ?_
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, landauTransW B 0 m K :=
        Finset.sum_nonneg fun m _ => landauTransW_nonneg B 0 m K
      have hsum_le1 : (∑ m ∈ Finset.range N, landauTransW B 0 m K) ≤ 1 := by
        have h1 := landauTransW_sum_one B 0 K
        have hle := h1.summable.sum_le_tsum (Finset.range N) (fun m _ => landauTransW_nonneg B 0 m K)
        rwa [h1.tsum_eq] at hle
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hsum_nn)]
      calc ‖hatInd O K‖ ^ 2 * ∑ m ∈ Finset.range N, landauTransW B 0 m K
          ≤ ‖hatInd O K‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsum_le1 (sq_nonneg _)
        _ = ‖hatInd O K‖ ^ 2 := mul_one _
    · refine Eventually.of_forall fun K => ?_
      have h1 := (landauTransW_sum_one B 0 K).tendsto_sum_nat
      simpa only [mul_one] using h1.const_mul (‖hatInd O K‖ ^ 2)
  have ha_hasSum_rhs : HasSum a (M.weylNormConst * vol O) := by
    have hmul := hI_hasSum.mul_left (M.weylNormConst * (2 * Real.pi) ^ (-(2 : ℝ)))
    have hrhs : M.weylNormConst * (2 * Real.pi) ^ (-(2 : ℝ)) * ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 =
        M.weylNormConst * vol O := by
      rw [mul_assoc, hplanch]
    rw [hrhs] at hmul
    convert hmul using 1; ext m; exact ha_eq m
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m => tsum_nonneg fun _ => sq_nonneg _
  have hRHS_enn : (∑' m : ℕ, ENNReal.ofReal (a m)) = ENNReal.ofReal (M.weylNormConst * vol O) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_hasSum_rhs.summable, ha_hasSum_rhs.tsum_eq]
  have hvol_pos : 0 < vol O := ENNReal.toReal_pos hO.2.1.ne' hO.2.2.ne
  have hBvol_nn : 0 ≤ B * vol O / (2 * Real.pi) := by positivity
  have heq_enn : ENNReal.ofReal (M.weylNormConst * vol O) =
      ENNReal.ofReal (B * vol O / (2 * Real.pi)) := hRHS_enn.symm.trans hLHS_enn
  have hMvol_nn : 0 ≤ M.weylNormConst * vol O := by
    rw [← ha_hasSum_rhs.tsum_eq]; exact tsum_nonneg ha_nn
  have heq : M.weylNormConst * vol O = B * vol O / (2 * Real.pi) :=
    (ENNReal.ofReal_eq_ofReal_iff hMvol_nn hBvol_nn).mp heq_enn
  have heq' : M.weylNormConst * vol O = (B / (2 * Real.pi)) * vol O := by
    rw [heq]; ring
  exact mul_right_cancel₀ (ne_of_gt hvol_pos) heq'

/-- **Equation (6.3)** proved for every `u ∈ L¹ ∩ L²(ℝ²)` from Folland's Theorem 1.30
(`guidingWeyl_plancherel`), `fourier_plancherel_L2`, `landau_fourier_factorization`,
`landauTransW_sum_one`, `landauBasis_complete`, and `landau_local_density`. -/
theorem MagneticLandauData.landau_weyl_plancherel {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {B : ℝ} (hB : 0 < B) (M : MagneticLandauData O B) (u : Euc 2 → ℂ)
    (hu_int : Integrable u volume) (hu_L2 : MemLp u 2 volume) (n m : ℕ) :
    Integrable (fun K : Euc 2 =>
      ‖∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x‖ ^ 2 *
        landauTransW B n m K) ∧
    HasSum (fun p : ℕ × ℕ =>
      ‖∫ x : Euc 2, star (M.landauBasis n p.1 x) * u x * M.landauBasis m p.2 x‖ ^ 2)
      ((B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ K : Euc 2,
          ‖∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x‖ ^ 2 *
            landauTransW B n m K) := by
  have h := landau_weyl_plancherel_with_const hB M u hu_int hu_L2 n m
  rwa [M.weylNormConst_eq hO hB] at h

/-- Specialization of `MagneticLandauData.landau_weyl_plancherel` (eq. (6.3)) to
`u = O.indicator 1`. -/
theorem MagneticLandauData.landau_weyl_plancherel_indicator {O : Set (Euc 2)}
    (hO : IsFiniteVolOpen O) {B : ℝ} (hB : 0 < B) (M : MagneticLandauData O B) (n m : ℕ) :
    Integrable (fun K : Euc 2 => ‖hatInd O K‖ ^ 2 * landauTransW B n m K) ∧
    HasSum (fun p : ℕ × ℕ =>
      ‖∫ x in O, star (M.landauBasis n p.1 x) * M.landauBasis m p.2 x‖ ^ 2)
      ((B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
        ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * landauTransW B n m K) := by
  let u : Euc 2 → ℂ := O.indicator (fun _ => (1 : ℂ))
  have hu_int : Integrable u volume :=
    (integrableOn_const (hs := hO.2.2.ne) (C := (1 : ℂ))).integrable_indicator hO.1.measurableSet
  have hu_L2 : MemLp u 2 volume :=
    memLp_indicator_const 2 hO.1.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr hO.2.2.ne)
  obtain ⟨hInt, hSum⟩ := M.landau_weyl_plancherel hO hB u hu_int hu_L2 n m
  have hhat : ∀ K : Euc 2,
      (∫ x : Euc 2, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x) = hatInd O K := fun K => by
    have heq : (fun x : Euc 2 => Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) * u x) =
        O.indicator (fun x => Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) := by
      ext x; by_cases hx : x ∈ O <;> simp [u, hx]
    rw [heq, integral_indicator hO.1.measurableSet]; rfl
  have hentry : ∀ p : ℕ × ℕ,
      (∫ x : Euc 2, star (M.landauBasis n p.1 x) * u x * M.landauBasis m p.2 x) =
        ∫ x in O, star (M.landauBasis n p.1 x) * M.landauBasis m p.2 x := fun p => by
    have heq : (fun x : Euc 2 => star (M.landauBasis n p.1 x) * u x * M.landauBasis m p.2 x) =
        O.indicator (fun x => star (M.landauBasis n p.1 x) * M.landauBasis m p.2 x) := by
      ext x; by_cases hx : x ∈ O <;> simp [u, hx]
    rw [heq, integral_indicator hO.1.measurableSet]
  simp_rw [hhat, hentry] at hInt hSum
  exact ⟨hInt, hSum⟩

/-- **Hilbert–Schmidt pair splitting (eq. (6.2))** proved directly from the orthonormal
`L²(O)` eigenfunctions `M.efunc` and the complete orthonormal Landau basis `M.landauBasis`. -/
theorem magnetic_landau_splitting {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {B : ℝ} (hB : 0 < B) (M : MagneticLandauData O B) (N : ℕ) (I : Finset ℕ) :
    ∃ (inPart outPart : ℕ → ℕ → ℝ),
      (∀ n m : ℕ, 0 ≤ inPart n m ∧ 0 ≤ outPart n m) ∧
      (∀ n m : ℕ, Real.sqrt (magHsSq M n m) ≤ inPart n m + outPart n m) ∧
      (∀ n : ℕ, n < N →
        Summable (fun m : ℕ => if N ≤ m then (inPart n m) ^ 2 else 0) ∧
        (∑' m : ℕ, if N ≤ m then (inPart n m) ^ 2 else 0) ≤
          B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n) ∧
      (∀ m : ℕ, N ≤ m →
        (∑ n ∈ Finset.range N, (outPart n m) ^ 2) ≤ ∑ k ∈ I, magProjNormSq M k m) := by
  let inPart : ℕ → ℕ → ℝ := fun n m => Real.sqrt (∑' p : ℕ × ℕ, ‖magEntryC M I n m p‖ ^ 2)
  let outPart : ℕ → ℕ → ℝ := fun n m => Real.sqrt (∑' p : ℕ × ℕ, ‖magEntryB M I n m p‖ ^ 2)
  have ha_summ : ∀ (n m : ℕ), Summable (fun p : ℕ × ℕ => ‖magEntryA M n m p‖ ^ 2) := fun n m =>
    (M.landau_weyl_plancherel_indicator hO hB n m).2.summable
  have hb_summ : ∀ (n m : ℕ), Summable (fun p : ℕ × ℕ => ‖magEntryB M I n m p‖ ^ 2) :=
    magEntryB_summable M I
  have hc_summ : ∀ (n m : ℕ), Summable (fun p : ℕ × ℕ => ‖magEntryC M I n m p‖ ^ 2) := by
    intro n m
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
      (((ha_summ n m).mul_left 2).add ((hb_summ n m).mul_left 2))
    have htri : ‖magEntryC M I n m p‖ ≤ ‖magEntryA M n m p‖ + ‖magEntryB M I n m p‖ :=
      norm_sub_le _ _
    have hsq := mul_self_le_mul_self (norm_nonneg _) htri
    rw [← sq, ← sq] at hsq
    nlinarith [sq_nonneg (‖magEntryA M n m p‖ - ‖magEntryB M I n m p‖)]
  refine ⟨inPart, outPart, fun n m => ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩, ?_, ?_, ?_⟩
  · intro n m
    have hC_nn : 0 ≤ ∑' p : ℕ × ℕ, ‖magEntryC M I n m p‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have hB_nn : 0 ≤ ∑' p : ℕ × ℕ, ‖magEntryB M I n m p‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    suffices hsq : magHsSq M n m ≤ (inPart n m + outPart n m) ^ 2 by
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
    have hfin : ∀ S : Finset (ℕ × ℕ),
        (∑ p ∈ S, ‖magEntryA M n m p‖ ^ 2) ≤ (inPart n m + outPart n m) ^ 2 := by
      intro S
      have hpt : ∀ p ∈ S, ‖magEntryA M n m p‖ ^ 2 ≤
          ‖magEntryC M I n m p‖ ^ 2 + 2 * (‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) +
            ‖magEntryB M I n m p‖ ^ 2 := by
        intro p _
        have heq : magEntryA M n m p = magEntryC M I n m p + magEntryB M I n m p := by
          dsimp [magEntryC]; ring
        have htri : ‖magEntryA M n m p‖ ≤ ‖magEntryC M I n m p‖ + ‖magEntryB M I n m p‖ := by
          rw [heq]; exact norm_add_le _ _
        have hsq' := mul_self_le_mul_self (norm_nonneg _) htri
        rw [← sq, ← sq] at hsq'; linarith
      have hCS : (∑ p ∈ S, ‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) ^ 2 ≤
          (∑ p ∈ S, ‖magEntryC M I n m p‖ ^ 2) * (∑ p ∈ S, ‖magEntryB M I n m p‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun p => ‖magEntryC M I n m p‖) (fun p => ‖magEntryB M I n m p‖)
      have hCS_rt : (∑ p ∈ S, ‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) ≤
          Real.sqrt (∑ p ∈ S, ‖magEntryC M I n m p‖ ^ 2) * Real.sqrt (∑ p ∈ S, ‖magEntryB M I n m p‖ ^ 2) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le hCS
      have hSc : (∑ p ∈ S, ‖magEntryC M I n m p‖ ^ 2) ≤ ∑' p : ℕ × ℕ, ‖magEntryC M I n m p‖ ^ 2 :=
        (hc_summ n m).sum_le_tsum S (fun _ _ => sq_nonneg _)
      have hSb : (∑ p ∈ S, ‖magEntryB M I n m p‖ ^ 2) ≤ ∑' p : ℕ × ℕ, ‖magEntryB M I n m p‖ ^ 2 :=
        (hb_summ n m).sum_le_tsum S (fun _ _ => sq_nonneg _)
      have hCS_tot : (∑ p ∈ S, ‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) ≤ inPart n m * outPart n m :=
        hCS_rt.trans (mul_le_mul (Real.sqrt_le_sqrt hSc) (Real.sqrt_le_sqrt hSb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      calc (∑ p ∈ S, ‖magEntryA M n m p‖ ^ 2)
          ≤ ∑ p ∈ S, (‖magEntryC M I n m p‖ ^ 2 + 2 * (‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) +
              ‖magEntryB M I n m p‖ ^ 2) := Finset.sum_le_sum hpt
        _ = (∑ p ∈ S, ‖magEntryC M I n m p‖ ^ 2) +
              2 * (∑ p ∈ S, ‖magEntryC M I n m p‖ * ‖magEntryB M I n m p‖) +
              (∑ p ∈ S, ‖magEntryB M I n m p‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (∑' p : ℕ × ℕ, ‖magEntryC M I n m p‖ ^ 2) + 2 * (inPart n m * outPart n m) +
              (∑' p : ℕ × ℕ, ‖magEntryB M I n m p‖ ^ 2) := by linarith
        _ = (inPart n m + outPart n m) ^ 2 := by
            dsimp [inPart, outPart]
            rw [add_sq, Real.sq_sqrt hC_nn, Real.sq_sqrt hB_nn]
            ring
    exact (ha_summ n m).tsum_le_of_sum_le hfin
  · intro n _
    have hbd_enn : (∑' m : ℕ, ENNReal.ofReal (if N ≤ m then (inPart n m) ^ 2 else 0)) ≤
        ENNReal.ofReal (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n) := by
      have hterm_eq : ∀ m : ℕ,
          ENNReal.ofReal (if N ≤ m then (inPart n m) ^ 2 else 0) =
          if N ≤ m then ∑' j : ℕ, ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) else 0 := by
        intro m
        split_ifs with hm
        · dsimp [inPart]
          rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
              ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hc_summ n m),
              ENNReal.tsum_prod']
        · simp
      simp_rw [hterm_eq]
      have hpull : (∑' m : ℕ, if N ≤ m then ∑' j : ℕ, ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) else 0) =
          ∑' j : ℕ, ∑' m : ℕ, if N ≤ m then ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) else 0 := by
        rw [← ENNReal.tsum_comm]
        congr 1; ext m; split_ifs <;> simp
      rw [hpull]
      have hper_j : ∀ j : ℕ,
          (∑' m : ℕ, if N ≤ m then ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) else 0) ≤
          ENNReal.ofReal ((∫ x in O, ‖M.landauBasis n j x‖ ^ 2) -
            ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2) := by
        intro j
        have hcomp := M.landauBasis_complete
          (fun x => O.indicator (M.landauBasis n j) x - gammaProj M I n j x)
          (((M.landauBasis_memLp n j).indicator hO.1.measurableSet.nullMeasurableSet).sub
            (gammaProj_memLp M I n j))
        rw [residProj_norm_sq hO M I n j] at hcomp
        have hle_all : (∑' m : ℕ, if N ≤ m then ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) else 0) ≤
            ∑' m : ℕ, ∑' r : ℕ, ENNReal.ofReal (‖magEntryC M I n m (j, r)‖ ^ 2) := by
          apply ENNReal.tsum_le_tsum; intro m; split_ifs <;> [exact le_refl _; exact zero_le]
        refine hle_all.trans ?_
        rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (‖magEntryC M I n p.1 (j, p.2)‖ ^ 2))]
        have heq_norm : (fun p : ℕ × ℕ => ENNReal.ofReal (‖magEntryC M I n p.1 (j, p.2)‖ ^ 2)) =
            fun p => ENNReal.ofReal (‖∫ x : Euc 2, star (M.landauBasis p.1 p.2 x) *
              (O.indicator (M.landauBasis n j) x - gammaProj M I n j x)‖ ^ 2) := by
          ext p; rw [magEntryC_inner hO M I n j p.1 p.2, norm_star]
        rw [heq_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hcomp.summable, hcomp.tsum_eq]
      have hsum_j :
          HasSum (fun j : ℕ => (∫ x in O, ‖M.landauBasis n j x‖ ^ 2) -
              ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2)
            (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n) :=
        (M.landau_local_density n).sub (hasSum_sum fun k _ =>
          ((M.landauBasis_complete (M.efunc k) (M.efunc_memLp k)).summable.comp_injective
            (prod_mk_inj_left n)).hasSum)
      have hterm_j_nn : ∀ j : ℕ,
          0 ≤ (∫ x in O, ‖M.landauBasis n j x‖ ^ 2) -
            ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2 := by
        intro j; rw [← residProj_norm_sq hO M I n j]; exact integral_nonneg fun _ => sq_nonneg _
      refine (ENNReal.tsum_le_tsum hper_j).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_j_nn hsum_j.summable, hsum_j.tsum_eq]
    have hnn_term : ∀ m : ℕ, 0 ≤ if N ≤ m then (inPart n m) ^ 2 else 0 := fun m => by
      split_ifs <;> positivity
    have hsumm : Summable (fun m : ℕ => if N ≤ m then (inPart n m) ^ 2 else 0) :=
      summable_of_ennreal_tsum_ne_top hnn_term (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd_enn)
    refine ⟨hsumm, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term hsumm] at hbd_enn
    have hrhs_nn : 0 ≤ B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n := by
      have hsum_j : HasSum (fun j : ℕ => (∫ x in O, ‖M.landauBasis n j x‖ ^ 2) -
            ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis n j y) * M.efunc k y‖ ^ 2)
          (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n) :=
        (M.landau_local_density n).sub (hasSum_sum fun k _ =>
          ((M.landauBasis_complete (M.efunc k) (M.efunc_memLp k)).summable.comp_injective
            (prod_mk_inj_left n)).hasSum)
      exact hsum_j.nonneg fun j => by rw [← residProj_norm_sq hO M I n j]; exact integral_nonneg fun _ => sq_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hbd_enn
  · intro m _
    have hbd_enn : (∑ n ∈ Finset.range N, ENNReal.ofReal ((outPart n m) ^ 2)) ≤
        ENNReal.ofReal (∑ k ∈ I, magProjNormSq M k m) := by
      have hterm_eq : ∀ n : ℕ,
          ENNReal.ofReal ((outPart n m) ^ 2) =
          ∑' r : ℕ, ∑' j : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2) := by
        intro n
        dsimp [outPart]
        rw [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
            ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hb_summ n m),
            ENNReal.tsum_prod', ENNReal.tsum_comm]
      simp_rw [hterm_eq]
      rw [ennreal_tsum_finset_sum]
      have hper_r : ∀ r : ℕ,
          (∑ n ∈ Finset.range N, ∑' j : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2)) ≤
          ENNReal.ofReal (∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2) := by
        intro r
        have hcomp := M.landauBasis_complete (gammaProj M I m r) (gammaProj_memLp M I m r)
        rw [gammaProj_norm_sq] at hcomp
        have hle_all : (∑ n ∈ Finset.range N, ∑' j : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2)) ≤
            ∑' n : ℕ, ∑' j : ℕ, ENNReal.ofReal (‖magEntryB M I n m (j, r)‖ ^ 2) :=
          ENNReal.sum_le_tsum (Finset.range N)
        refine hle_all.trans ?_
        rw [← ENNReal.tsum_prod' (f := fun p : ℕ × ℕ => ENNReal.ofReal (‖magEntryB M I p.1 m (p.2, r)‖ ^ 2))]
        have heq_norm : (fun p : ℕ × ℕ => ENNReal.ofReal (‖magEntryB M I p.1 m (p.2, r)‖ ^ 2)) =
            fun p => ENNReal.ofReal (‖∫ x : Euc 2, star (M.landauBasis p.1 p.2 x) * gammaProj M I m r x‖ ^ 2) := by
          ext p; rw [gammaProj_inner M I p.1 p.2 m r]; rfl
        rw [heq_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hcomp.summable, hcomp.tsum_eq]
      have hsum_r : HasSum (fun r : ℕ => ∑ k ∈ I, ‖∫ y : Euc 2, star (M.landauBasis m r y) * M.efunc k y‖ ^ 2)
          (∑ k ∈ I, magProjNormSq M k m) :=
        hasSum_sum fun k _ =>
          ((M.landauBasis_complete (M.efunc k) (M.efunc_memLp k)).summable.comp_injective
            (prod_mk_inj_left m)).hasSum
      refine (ENNReal.tsum_le_tsum hper_r).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_r.summable,
          hsum_r.tsum_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hbd_enn
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ => magnetic_projNormSq_nonneg M k m)).mp hbd_enn

end PolyaSums

end
