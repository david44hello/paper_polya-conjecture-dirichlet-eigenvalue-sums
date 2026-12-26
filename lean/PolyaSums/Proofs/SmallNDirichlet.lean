-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.DirichletPair
public import PolyaSums.Proofs.Exhaustion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 5.2: Lemmas 5.3, 5.4, 5.5 and Theorem 1.4 (Dirichlet Pólya Sums)

Proves:
- **Lemma 5.3**: `∑_{k=1}^n λ_k ≥ ∑_{k=1}^n P_k` for `d=2, n≥13`; `d=3, n≥6`; `d=4, n≥5`; `d≥5, n≥d`
- **Lemma 5.4**: `λ_k ≥ P_k` for every `k ≤ d` (`d ≥ 2`) via Faber–Krahn, Krahn–Szegő, Watson's
  inverse-fourth-power zero sum (§15.51) and §15.3, Stirling (`d ≥ 24`), and exact arithmetic
  (`2 ≤ d ≤ 23`)
- **Lemma 5.5**: `∑_{k=1}^n λ_k ≥ ∑_{k=1}^n P_k` for `d=3, n=4,5` and `d=2, 3 ≤ n ≤ 12`
  (deriving Li–Yau for the unit disc from Theorem 1.1, convexity + geometric heat-trace tail,
  and verified rational Taylor certificates for the 10-row table)
- **Theorem 1.4**: full Dirichlet Pólya sum bound for all `d ≥ 2, n ≥ 1`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Private helpers for Lemma 5.3 -/

private lemma polyaNum_pos {d : ℕ} (_hd : 1 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {s : ℝ} (hs : 0 < s) : 0 < polyaNum O s := by
  unfold polyaNum
  have hvol : 0 < vol O := vol_pos hO
  have hball : 0 < unitBallVol d := unitBallVol_pos d
  positivity

/-- Legendre lower bound: `∑_{k < n} λ_k ≥ n Λ - ∑'_k (Λ - λ_k)_+`. -/
private lemma sum_eig_ge_legendre {d : ℕ} {O : Set (Euc d)} (D : DirichletSpectrumData d O)
    (n : ℕ) (Λ : ℝ) :
    (n : ℝ) * Λ - (∑' k : ℕ, posPart (Λ - D.eig k)) ≤ ∑ k ∈ Finset.range n, D.eig k := by
  have hs : Summable (fun k : ℕ => posPart (Λ - D.eig k)) := by
    simpa [Real.rpow_one] using dirichlet_riesz_summable D (σ := 1) (Λ := Λ) zero_lt_one
  have h1 : (∑ k ∈ Finset.range n, (Λ - D.eig k)) ≤
      ∑ k ∈ Finset.range n, posPart (Λ - D.eig k) :=
    Finset.sum_le_sum fun k _ => le_max_left _ _
  have h2 : (∑ k ∈ Finset.range n, posPart (Λ - D.eig k)) ≤
      ∑' k : ℕ, posPart (Λ - D.eig k) :=
    hs.sum_le_tsum (Finset.range n) fun k _ => le_max_right _ _
  have hsub : (∑ k ∈ Finset.range n, (Λ - D.eig k)) =
      (n : ℝ) * Λ - ∑ k ∈ Finset.range n, D.eig k := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- Induction bound: `d^2 ≤ (1.904 : ℝ)^d` for all `d ≥ 5`, giving `d^(2/d) ≤ 1.904`. -/
private lemma sq_le_pow_1904 (d : ℕ) (hd : 5 ≤ d) :
    ((d : ℝ) ^ 2) ≤ (1.904 : ℝ) ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hstep : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (1.904 : ℝ) * ((k : ℝ) ^ 2) := by
      push_cast
      nlinarith
    calc ((k + 1 : ℕ) : ℝ) ^ 2
        ≤ (1.904 : ℝ) * ((k : ℝ) ^ 2) := hstep
      _ ≤ (1.904 : ℝ) * ((1.904 : ℝ) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1.904 : ℝ) ^ (k + 1) := (pow_succ' _ _).symm

private lemma rpow_two_div_le_1904 (d : ℕ) (hd : 5 ≤ d) :
    ((d : ℝ) ^ (2 / (d : ℝ))) ≤ (1.904 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have h1 : ((d : ℝ) ^ (2 / (d : ℝ))) ^ d = (d : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
    have : 2 / (d : ℝ) * (d : ℝ) = 2 := div_mul_cancel₀ 2 hd_ne
    rw [this, Real.rpow_two]
  have h2 : ((d : ℝ) ^ (2 / (d : ℝ))) ^ d ≤ (1.904 : ℝ) ^ d := by
    rw [h1]; exact sq_le_pow_1904 d hd
  exact le_of_pow_le_pow_left₀ (by omega) (by norm_num) h2

/-- Sufficient condition eq. (5.3) for Lemma 5.3, monotone in `n`. -/
private lemma eq_5_3_mono {d n₀ n : ℕ} (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n)
    (h0 : (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (n₀ : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 ≤
      16 * (n₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) :
    (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (n : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
  have hn_ge : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hn₀_pos hn_ge
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hp0 : (0 : ℝ) < (n₀ : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_pos_of_pos hn₀_pos _
  have hp1 : (0 : ℝ) < (n : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hdiv0 : (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) +
      ((d : ℝ) + 1) ^ 2 / (n₀ : ℝ) ^ (2 / (d : ℝ)) ≤
      (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n₀ : ℝ) ^ (2 - 2 / (d : ℝ)) := by
    have hpow : (n₀ : ℝ) ^ (2 - 2 / (d : ℝ)) * (n₀ : ℝ) ^ (2 / (d : ℝ)) = (n₀ : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn₀_pos, sub_add_cancel, Real.rpow_two]
    rw [← mul_le_mul_iff_left₀ hp0]
    have hl : ((192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) +
        ((d : ℝ) + 1) ^ 2 / (n₀ : ℝ) ^ (2 / (d : ℝ))) * (n₀ : ℝ) ^ (2 / (d : ℝ)) =
        (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
          (n₀ : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hp0]
    have hr : (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n₀ : ℝ) ^ (2 - 2 / (d : ℝ)) *
        (n₀ : ℝ) ^ (2 / (d : ℝ)) =
        16 * (n₀ : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
      rw [mul_assoc, hpow]; ring
    linarith
  have hexp_nn : 0 ≤ 2 - 2 / (d : ℝ) := by
    have : 2 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hd_ge2
    linarith
  have hmono_r : (n₀ : ℝ) ^ (2 - 2 / (d : ℝ)) ≤ (n : ℝ) ^ (2 - 2 / (d : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hn₀_pos) hn_ge hexp_nn
  have hmono_l : (n₀ : ℝ) ^ (2 / (d : ℝ)) ≤ (n : ℝ) ^ (2 / (d : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hn₀_pos) hn_ge (by positivity)
  have hdiv1 : (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) +
      ((d : ℝ) + 1) ^ 2 / (n : ℝ) ^ (2 / (d : ℝ)) ≤
      (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n : ℝ) ^ (2 - 2 / (d : ℝ)) := by
    have h1 : ((d : ℝ) + 1) ^ 2 / (n : ℝ) ^ (2 / (d : ℝ)) ≤
        ((d : ℝ) + 1) ^ 2 / (n₀ : ℝ) ^ (2 / (d : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hp0 hmono_l
    have h2 : (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n₀ : ℝ) ^ (2 - 2 / (d : ℝ)) ≤
        (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n : ℝ) ^ (2 - 2 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hmono_r (by positivity)
    linarith
  have hpow1 : (n : ℝ) ^ (2 - 2 / (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ)) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_two]
  have hmul := mul_le_mul_of_nonneg_right hdiv1 (le_of_lt hp1)
  have hl : ((192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) +
      ((d : ℝ) + 1) ^ 2 / (n : ℝ) ^ (2 / (d : ℝ))) * (n : ℝ) ^ (2 / (d : ℝ)) =
      (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (n : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 := by
    field_simp [ne_of_gt hp1]
  have hr : (16 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2) * (n : ℝ) ^ (2 - 2 / (d : ℝ)) *
      (n : ℝ) ^ (2 / (d : ℝ)) =
      16 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
    rw [mul_assoc, hpow1]; ring
  linarith

private lemma gamma_five_halves :
    Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
  have h1 : ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) + 1 := rfl
  rw [h1, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h2, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

private lemma eq_5_3_holds {d n : ℕ}
    (hn : (d = 2 ∧ 13 ≤ n) ∨ (d = 3 ∧ 6 ≤ n) ∨ (d = 4 ∧ 5 ≤ n) ∨ (5 ≤ d ∧ d ≤ n)) :
    (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (n : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 ≤
      16 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
  rcases hn with ⟨rfl, hn13⟩ | ⟨rfl, hn6⟩ | ⟨rfl, hn5⟩ | ⟨hd5, hnd⟩
  · refine eq_5_3_mono (by omega) (by omega) hn13 ?_
    have hg : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      norm_num [Real.Gamma_two]
    norm_num [hg]
  · refine eq_5_3_mono (by omega) (by omega) hn6 ?_
    have hg : Real.Gamma ((3 : ℝ) / 2 + 1) ^ (4 / (3 : ℝ)) ≤ (1.462 : ℝ) := by
      rw [gamma_five_halves]
      have hbase_nn : 0 ≤ (3 / 4 : ℝ) * Real.sqrt Real.pi := by positivity
      have hcube : (((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ (4 / (3 : ℝ))) ^ (3 : ℕ) ≤
          (1.462 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
        have hexp : (4 / (3 : ℝ)) * (3 : ℕ) = (4 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        have hsq : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4 = (81 / 256 : ℝ) * Real.pi ^ 2 := by
          have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
          calc ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4
              = (3 / 4 : ℝ) ^ 4 * ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
            _ = (81 / 256 : ℝ) * Real.pi ^ 2 := by rw [hpi]; norm_num
        rw [hsq]
        have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
        have hpi_sq : Real.pi ^ 2 < 3.1416 ^ 2 := by nlinarith [Real.pi_pos]
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hcube
    have h6 : ((6 : ℝ) ^ (2 / (3 : ℝ))) ≤ (3.302 : ℝ) := by
      have hcube : ((6 : ℝ) ^ (2 / (3 : ℝ))) ^ (3 : ℕ) ≤ (3.302 : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hcube
    have hnn1 : 0 ≤ Real.Gamma ((3 : ℝ) / 2 + 1) ^ (4 / (3 : ℝ)) :=
      Real.rpow_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by norm_num))) _
    have hnn2 : 0 ≤ (6 : ℝ) ^ (2 / (3 : ℝ)) := by positivity
    have hprod : Real.Gamma ((3 : ℝ) / 2 + 1) ^ (4 / (3 : ℝ)) * (6 : ℝ) ^ (2 / (3 : ℝ)) ≤
        (1.462 : ℝ) * (3.302 : ℝ) :=
      mul_le_mul hg h6 hnn2 (by norm_num)
    norm_num at hprod ⊢
    linarith
  · refine eq_5_3_mono (by omega) (by omega) hn5 ?_
    have hg : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
      have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_nat_eq_factorial]
      norm_num
    have h5 : ((5 : ℝ) ^ (2 / (4 : ℝ))) ≤ (2.237 : ℝ) := by
      have hsq : ((5 : ℝ) ^ (2 / (4 : ℝ))) ^ (2 : ℕ) ≤ (2.237 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
    have h44 : (2 : ℝ) ^ (4 / (4 : ℝ)) = 2 := by norm_num
    push_cast
    rw [hg, h44]
    norm_num at h5 ⊢
    linarith
  · refine eq_5_3_mono (by omega) (by omega) hnd ?_
    have hgam := gamma_rpow_le_half_add_one d (by omega)
    have hdd := rpow_two_div_le_1904 d hd5
    have hd_r : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5
    have hgam_nn : 0 ≤ Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) :=
      Real.rpow_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by positivity))) _
    have hdd_nn : 0 ≤ (d : ℝ) ^ (2 / (d : ℝ)) := by positivity
    have hprod : Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * (d : ℝ) ^ (2 / (d : ℝ)) ≤
        (((d : ℝ) + 2) ^ 2 / 16) * (1.904 : ℝ) :=
      mul_le_mul hgam hdd hdd_nn (by positivity)
    have hrhs_bound : (192 / ((d : ℝ) + 2)) *
        Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * (d : ℝ) ^ (2 / (d : ℝ)) ≤
        (12 * 1.904 : ℝ) * ((d : ℝ) + 2) := by
      have h1 := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 192 / ((d : ℝ) + 2))
      have heq : (192 / ((d : ℝ) + 2)) * ((((d : ℝ) + 2) ^ 2 / 16) * (1.904 : ℝ)) =
          (12 * 1.904 : ℝ) * ((d : ℝ) + 2) := by
        field_simp [show (d : ℝ) + 2 ≠ 0 by linarith]
        ring
      rw [mul_assoc]
      linarith
    have hlhs_bound : (16 * 25 / 49 : ℝ) * (d : ℝ) ^ 2 ≤
        16 * (d : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < ((d : ℝ) + 2) ^ 2)]
      have h57 : 25 * ((d : ℝ) + 2) ^ 2 ≤ 49 * (d : ℝ) ^ 2 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h57 (by positivity : 0 ≤ (16 / 49 : ℝ) * (d : ℝ) ^ 2)
      linarith
    have hquad : (12 * 1.904 : ℝ) * ((d : ℝ) + 2) + ((d : ℝ) + 1) ^ 2 ≤
        (16 * 25 / 49 : ℝ) * (d : ℝ) ^ 2 := by
      nlinarith
    have hfin : (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (d : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 ≤
        (16 * 25 / 49 : ℝ) * (d : ℝ) ^ 2 := by
      linarith
    exact le_trans hfin hlhs_bound

/-- **Lemma 5.3**: Large-`n` Dirichlet Pólya sum bound from Theorem 1.1 (`σ = 1`). -/
theorem lem_5_3_large_n
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    (n : ℕ)
    (hn : (d = 2 ∧ 13 ≤ n) ∨ (d = 3 ∧ 6 ≤ n) ∨ (d = 4 ∧ 5 ≤ n) ∨ (5 ≤ d ∧ d ≤ n)) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range n, D.eig k) := by
  have hn_pos : 1 ≤ n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set Λ : ℝ := polyaNum O (n : ℝ)
  have hΛ : 0 < Λ := polyaNum_pos (by omega) hO hn_rpos
  have hleg := sum_eig_ge_legendre D n Λ
  obtain ⟨_, h1, h2⟩ := thm_1_1_dirichlet_proof d hd O hO D hRiesz B 1 Λ le_rfl hΛ
  have h12 : (∑' k : ℕ, posPart (Λ - D.eig k)) ≤
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) *
        (1 - (d : ℝ) / Real.sqrt (((d : ℝ) + 1) ^ 2 +
          (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2)) := by
    simpa [Real.rpow_one] using h1.trans h2
  have hweyl := L_const_one_mul_vol_mul_polyaNum_rpow hd hO hn_rpos
  rw [hweyl] at h12
  have hrad := equivRadius_sq_mul_polyaNum hd hO (le_of_lt hn_rpos)
  set S_rad : ℝ := Real.sqrt (((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2)
  have hrad_eq : ((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2 =
      (192 / ((d : ℝ) + 2)) * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
        (n : ℝ) ^ (2 / (d : ℝ)) + ((d : ℝ) + 1) ^ 2 := by
    have hmul : Λ * (equivRadius O) ^ 2 =
        4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ)) := by
      rw [mul_comm]; exact hrad
    rw [mul_assoc, hmul]; ring
  have h53 := eq_5_3_holds hn
  have hS_pos : 0 < S_rad := Real.sqrt_pos.mpr (by
    have h1 : 0 < ((d : ℝ) + 1) ^ 2 := by positivity
    have h2 : 0 ≤ (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2 := by positivity
    linarith)
  have hgain : (1 / 2 : ℝ) ≤ (2 * (n : ℝ) / ((d : ℝ) + 2)) * ((d : ℝ) / S_rad) := by
    have hS_le : S_rad ≤ 4 * (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [hrad_eq]
      have hsq : (4 * (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2)) ^ 2 =
          16 * (n : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((d : ℝ) + 2) ^ 2 := by
        rw [div_pow]; ring
      rw [hsq]
      exact h53
    have h1' : (2 * (n : ℝ) / ((d : ℝ) + 2)) * ((d : ℝ) / S_rad) =
        (2 * (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2)) / S_rad := by ring
    rw [h1', le_div_iff₀ hS_pos]
    have hhalf : (1 / 2 : ℝ) * (4 * (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2)) =
        2 * (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) := by ring
    linarith
  have htrap := trapezoidal_polya_sum hd hO n hn_pos
  have hcomb : Λ * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) + 1 / 2) ≤
      (n : ℝ) * Λ - (2 * (n : ℝ) / ((d : ℝ) + 2)) * Λ * (1 - (d : ℝ) / S_rad) := by
    have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
    have hrew : (n : ℝ) * Λ - (2 * (n : ℝ) / ((d : ℝ) + 2)) * Λ * (1 - (d : ℝ) / S_rad) =
        Λ * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) + (2 * (n : ℝ) / ((d : ℝ) + 2)) * ((d : ℝ) / S_rad)) := by
      field_simp [hd2_ne]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hΛ)
  have h12' : (∑' k : ℕ, posPart (Λ - D.eig k)) ≤
      (2 * (n : ℝ) / ((d : ℝ) + 2)) * Λ * (1 - (d : ℝ) / S_rad) := h12
  have htrap' : (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      Λ * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) + 1 / 2) := htrap
  linarith

/-! ### Private helpers for Lemma 5.4 -/

/-- Deduction of `j_{ν-1, 1}² > 4 ν √(ν + 1)` from Watson's inverse-fourth-power zero sum (§15.51). -/
private lemma watson_15_51_of_sum (L : LowEigenvalueClassicalData) (d : ℕ) (hd : 2 ≤ d) :
    4 * ((d : ℝ) / 2) * Real.sqrt ((d : ℝ) / 2 + 1) < (L.besselJFirstZero d) ^ 2 := by
  set ν : ℝ := (d : ℝ) / 2
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hsum := L.watson_15_51_sum d hd
  have hj0_pos : 0 < L.besselJZeros d 0 := L.besselJZeros_pos d 0 hd
  have hj1_pos : 0 < L.besselJZeros d 1 := L.besselJZeros_pos d 1 hd
  have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun k _ =>
    Real.rpow_nonneg (le_of_lt (L.besselJZeros_pos d k hd)) _)
  rw [hsum.tsum_eq, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
  have hlt : (L.besselJZeros d 0) ^ (-4 : ℝ) < 1 / (16 * ν ^ 2 * (ν + 1)) := by
    have h1_pos : 0 < (L.besselJZeros d 1) ^ (-4 : ℝ) := Real.rpow_pos_of_pos hj1_pos _
    linarith
  rw [L.besselJZeros_zero d hd] at hlt
  have hpow4 : (L.besselJFirstZero d) ^ (-4 : ℝ) = ((L.besselJFirstZero d) ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (le_of_lt (L.besselJFirstZero_pos d hd)), Real.rpow_natCast]
  rw [hpow4, one_div] at hlt
  have hj4 : 16 * ν ^ 2 * (ν + 1) < (L.besselJFirstZero d) ^ 4 :=
    (inv_lt_inv₀ (pow_pos (L.besselJFirstZero_pos d hd) 4) (by positivity)).mp hlt
  have hsq_eq : (4 * ν * Real.sqrt (ν + 1)) ^ 2 = 16 * ν ^ 2 * (ν + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq_lt : (4 * ν * Real.sqrt (ν + 1)) ^ 2 < ((L.besselJFirstZero d) ^ 2) ^ 2 := by
    rw [hsq_eq]
    have : ((L.besselJFirstZero d) ^ 2) ^ 2 = (L.besselJFirstZero d) ^ 4 := by ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (sq_nonneg _) hsq_lt

private lemma gamma_half_add_one_odd (m : ℕ) :
    Real.Gamma (((2 * m + 1 : ℕ) : ℝ) / 2 + 1) =
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) * Real.sqrt Real.pi := by
  induction m with
  | zero =>
    have h1 : (((2 * 0 + 1 : ℕ) : ℝ) / 2 + 1) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    norm_num [Nat.doubleFactorial]
  | succ k ih =>
    have h1 : (((2 * (k + 1) + 1 : ℕ) : ℝ) / 2 + 1) =
        ((((2 * k + 1 : ℕ) : ℝ) / 2 + 1) + 1) := by push_cast; ring
    rw [h1, Real.Gamma_add_one (by positivity), ih]
    have hcoeff : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = (((2 * k + 3 : ℕ) : ℝ) / 2) := by
      push_cast; ring
    rw [hcoeff]
    have hdf : Nat.doubleFactorial (2 * (k + 1) + 1) =
        (2 * k + 3) * Nat.doubleFactorial (2 * k + 1) := by
      change Nat.doubleFactorial ((2 * k + 1) + 2) = (2 * k + 3) * Nat.doubleFactorial (2 * k + 1)
      rw [Nat.doubleFactorial_add_two]
    rw [hdf]
    push_cast
    rw [pow_succ]
    ring

private lemma gamma_half_add_one_even (m : ℕ) :
    Real.Gamma (((2 * m : ℕ) : ℝ) / 2 + 1) = (Nat.factorial m : ℝ) := by
  have h1 : (((2 * m : ℕ) : ℝ) / 2 + 1) = (m : ℝ) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_nat_eq_factorial]

private lemma lemma_5_4_even_check (m : ℕ) (hm : 1 ≤ m)
    (hcheck : (Nat.factorial m) ^ 4 * m ^ 2 ≤ m ^ (2 * m) * (m + 1) ^ m) :
    let d : ℕ := 2 * m
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  intro d ν
  have hν_eq : ν = (m : ℝ) := by dsimp [ν, d]; push_cast; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hgam : Real.Gamma (ν + 1) = (Nat.factorial m : ℝ) := by
    dsimp [ν, d]; exact gamma_half_add_one_even m
  have hrhs_nn : 0 ≤ ν * Real.sqrt (ν + 1) := by positivity
  suffices h : Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ ν * Real.sqrt (ν + 1) by linarith
  refine le_of_pow_le_pow_left₀ (by omega : 2 * m ≠ 0) hrhs_nn ?_
  rw [mul_pow, ← Real.rpow_natCast (Real.Gamma (ν + 1) ^ (2 / ν)),
      ← Real.rpow_natCast (ν ^ (1 / ν)),
      ← Real.rpow_mul (by rw [hgam]; positivity),
      ← Real.rpow_mul (by rw [hν_eq]; positivity)]
  have hexp1 : (2 / ν) * ((2 * m : ℕ) : ℝ) = (4 : ℕ) := by
    rw [hν_eq]; push_cast; field_simp [ne_of_gt hm_pos]; ring
  have hexp2 : (1 / ν) * ((2 * m : ℕ) : ℝ) = (2 : ℕ) := by
    rw [hν_eq]; push_cast; field_simp [ne_of_gt hm_pos]
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast, hgam, hν_eq]
  rw [mul_pow]
  have hsq : (Real.sqrt ((m : ℝ) + 1)) ^ (2 * m) = ((m : ℝ) + 1) ^ m := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [hsq]
  exact_mod_cast hcheck

private lemma lemma_5_4_odd_check (m : ℕ) (hm : 1 ≤ m)
    (hcheck : ((Nat.doubleFactorial (2 * m + 1) : ℚ) / (2 : ℚ) ^ (m + 1)) ^ 8 *
        (987 / 100 : ℚ) ^ 2 * (((2 * m + 1 : ℕ) : ℚ) / 2) ^ 4 ≤
      (((2 * m + 1 : ℕ) : ℚ) / 2) ^ (2 * (2 * m + 1)) *
        ((((2 * m + 1 : ℕ) : ℚ) / 2) + 1) ^ (2 * m + 1)) :
    let d : ℕ := 2 * m + 1
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  intro d ν
  have hν_pos : 0 < ν := by dsimp [ν, d]; positivity
  have hgam : Real.Gamma (ν + 1) =
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) * Real.sqrt Real.pi := by
    dsimp [ν, d]; exact gamma_half_add_one_odd m
  have hrhs_nn : 0 ≤ ν * Real.sqrt (ν + 1) := by positivity
  suffices h : Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ ν * Real.sqrt (ν + 1) by linarith
  refine le_of_pow_le_pow_left₀ (by omega : 2 * d ≠ 0) hrhs_nn ?_
  rw [mul_pow, ← Real.rpow_natCast (Real.Gamma (ν + 1) ^ (2 / ν)),
      ← Real.rpow_natCast (ν ^ (1 / ν)),
      ← Real.rpow_mul (by rw [hgam]; positivity),
      ← Real.rpow_mul (le_of_lt hν_pos)]
  have hexp1 : (2 / ν) * ((2 * d : ℕ) : ℝ) = (8 : ℕ) := by
    dsimp [ν]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
  have hexp2 : (1 / ν) * ((2 * d : ℕ) : ℝ) = (4 : ℕ) := by
    dsimp [ν]; push_cast; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
  rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  have hsq : (Real.sqrt (ν + 1)) ^ (2 * d) = (ν + 1) ^ d := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  rw [hsq]
  have hgam8 : Real.Gamma (ν + 1) ^ 8 ≤
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) ^ 8 *
        (987 / 100 : ℝ) ^ 2 := by
    rw [hgam, mul_pow]
    have hpi8 : (Real.sqrt Real.pi) ^ 8 = (Real.pi ^ 2) ^ 2 := by
      have hsqpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
      calc (Real.sqrt Real.pi) ^ 8 = ((Real.sqrt Real.pi) ^ 2) ^ 4 := by ring
        _ = Real.pi ^ 4 := by rw [hsqpi]
        _ = (Real.pi ^ 2) ^ 2 := by ring
    rw [hpi8]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpi_ub : Real.pi < 3.1416 := Real.pi_lt_d4
    have hpi2 : Real.pi ^ 2 ≤ 987 / 100 := by nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg Real.pi]
  have hcast :
      (((Nat.doubleFactorial (2 * m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) ^ 8 *
          (987 / 100 : ℝ) ^ 2 * ν ^ 4 ≤
        ν ^ (2 * d) * (ν + 1) ^ d := by
    have hq := (Rat.cast_le (K := ℝ)).mpr hcheck
    dsimp [ν, d]
    push_cast at hq ⊢
    exact hq
  exact le_trans (mul_le_mul_of_nonneg_right hgam8 (by positivity)) hcast

private lemma G_nu_le_watson (d : ℕ) (hd2 : 2 ≤ d) (hd23 : d ≤ 23) :
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ 4 * ν * Real.sqrt (ν + 1) := by
  interval_cases d
  · exact lemma_5_4_even_check 1 (by omega) (by decide)
  · exact lemma_5_4_odd_check 1 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 2 (by omega) (by decide)
  · exact lemma_5_4_odd_check 2 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 3 (by omega) (by decide)
  · exact lemma_5_4_odd_check 3 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 4 (by omega) (by decide)
  · exact lemma_5_4_odd_check 4 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 5 (by omega) (by decide)
  · exact lemma_5_4_odd_check 5 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 6 (by omega) (by decide)
  · exact lemma_5_4_odd_check 6 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 7 (by omega) (by decide)
  · exact lemma_5_4_odd_check 7 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 8 (by omega) (by decide)
  · exact lemma_5_4_odd_check 8 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 9 (by omega) (by decide)
  · exact lemma_5_4_odd_check 9 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 10 (by omega) (by decide)
  · exact lemma_5_4_odd_check 10 (by omega) (by norm_num [Nat.doubleFactorial])
  · exact lemma_5_4_even_check 11 (by omega) (by decide)
  · exact lemma_5_4_odd_check 11 (by omega) (by norm_num [Nat.doubleFactorial])

/-- **Lemma 5.4**: `λ_k ≥ P_k` for all `1 ≤ k ≤ d` (0-indexed: `k < d`). -/
theorem lem_5_4_first_d
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (L : LowEigenvalueClassicalData)
    (k : ℕ) (hk : k < d) :
    polyaNum O ((k + 1 : ℕ) : ℝ) ≤ D.eig k := by
  set ν : ℝ := (d : ℝ) / 2
  set Gν : ℝ := 4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν)
  have hν_ge1 : 1 ≤ ν := by
    dsimp [ν]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hν_pos : 0 < ν := by linarith
  have hG_le_j2 : Gν ≤ (L.besselJFirstZero d) ^ 2 := by
    by_cases hd24 : 24 ≤ d
    · exact le_trans (stirling_gamma_upper_d24 d hd24) (le_of_lt (L.watson_15_3 d hd))
    · exact le_trans (G_nu_le_watson d hd (by omega)) (le_of_lt (watson_15_51_of_sum L d hd))
  have hR_pos : 0 < equivRadius O := equivRadius_pos (by omega) hO
  have hR2_pos : 0 < (equivRadius O) ^ 2 := sq_pos_of_pos hR_pos
  have hgam_eq : Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) = Real.Gamma (ν + 1) ^ (2 / ν) := by
    congr 1; dsimp [ν]; ring
  rcases eq_or_ne k 0 with rfl | hk_ne
  · have hfk := faber_krahn_general L d hd O hO D
    have hrad := equivRadius_sq_mul_polyaNum hd hO (by norm_num : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ))
    have hP1 : (equivRadius O) ^ 2 * polyaNum O ((0 + 1 : ℕ) : ℝ) ≤ Gν := by
      rw [hrad, hgam_eq]
      simp only [Nat.zero_add, Nat.cast_one, Real.one_rpow, mul_one]
      have hν_pow : 1 ≤ ν ^ (1 / ν) := Real.one_le_rpow hν_ge1 (by positivity)
      have hgam_nn : 0 ≤ 4 * Real.Gamma (ν + 1) ^ (2 / ν) := by positivity
      calc 4 * Real.Gamma (ν + 1) ^ (2 / ν)
          = 4 * Real.Gamma (ν + 1) ^ (2 / ν) * 1 := (mul_one _).symm
        _ ≤ 4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) :=
            mul_le_mul_of_nonneg_left hν_pow hgam_nn
    have h1 : polyaNum O ((0 + 1 : ℕ) : ℝ) ≤ (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 := by
      rw [le_div_iff₀ hR2_pos, mul_comm]
      exact le_trans hP1 hG_le_j2
    exact le_trans h1 hfk
  · have hk_ge1 : 1 ≤ k := Nat.pos_of_ne_zero hk_ne
    have hks := krahn_szego_general L d hd O hO D
    have hmono : D.eig 1 ≤ D.eig k := D.eig_mono hk_ge1
    have hrad := equivRadius_sq_mul_polyaNum hd hO (Nat.cast_nonneg (k + 1))
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (2 / (d : ℝ)) ≤ (d : ℝ) ^ (2 / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hk1_le (by positivity)
    have hd_pow : (d : ℝ) ^ (2 / (d : ℝ)) = (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * ν ^ (1 / ν) := by
      have hd_eq : (d : ℝ) = 2 * ν := by dsimp [ν]; ring
      rw [hd_eq, Real.mul_rpow (by norm_num) (le_of_lt hν_pos)]
      congr 1; congr 1
      dsimp [ν]; field_simp [show (d : ℝ) ≠ 0 by positivity]
    have hPk : (equivRadius O) ^ 2 * polyaNum O ((k + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * Gν := by
      rw [hrad, hgam_eq]
      calc 4 * Real.Gamma (ν + 1) ^ (2 / ν) * ((k + 1 : ℕ) : ℝ) ^ (2 / (d : ℝ))
          ≤ 4 * Real.Gamma (ν + 1) ^ (2 / ν) * (d : ℝ) ^ (2 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * Gν := by rw [hd_pow]; dsimp [Gν]; ring
    have h1 : polyaNum O ((k + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 := by
      rw [le_div_iff₀ hR2_pos, mul_comm]
      exact le_trans hPk (mul_le_mul_of_nonneg_left hG_le_j2 (by positivity))
    exact le_trans (le_trans h1 hks) hmono

/-! ### Private helpers for Lemma 5.5 -/

/-- The 22 distinct rounded-down squared Bessel zeros of the unit disc below `180`. -/
private def eigs22Q : Fin 22 → ℚ :=
  ![578/100, 1468/100, 2637/100, 3047/100, 4070/100, 4921/100, 5758/100, 7084/100,
    7488/100, 7693/100, 9527/100, 9872/100, 10349/100, 12242/100, 12290/100, 13502/100,
    13904/100, 14945/100, 15224/100, 16939/100, 17752/100, 17833/100]

/-- Multiplicities (`1` for `J_0` zeros, `2` for `J_m` zeros with `m ≥ 1`). -/
private def mult22 : Fin 22 → ℕ :=
  ![1, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2]

private lemma sum_40_eq_sum_22 (f : ℝ → ℝ) :
    (∑ k : Fin 40, f (unitDiscEigLower40 k)) =
      ∑ j : Fin 22, (mult22 j : ℝ) * f (eigs22Q j : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, unitDiscEigLower40, eigs22Q, mult22,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num
  ring

/-- Polynomial lower bound for `exp (x / 4)^4`: `exp (-x) ≤ q` whenever `1 ≤ q * p(x/4)^4`. -/
private lemma exp_neg_le_of_poly4 {x q : ℚ} (hx : 0 ≤ x)
    (h : 1 ≤ q * (1 + x / 4 + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6) ^ 4) :
    Real.exp (-(x : ℝ)) ≤ (q : ℝ) := by
  have hx_r : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set u : ℝ := (x : ℝ) / 4
  have hu : 0 ≤ u := by positivity
  have hsum : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have h4 := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h4
    linarith
  have hp_pos : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  have hpow : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4 ≤ Real.exp (x : ℝ) := by
    calc (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4
        ≤ (Real.exp u) ^ 4 := pow_le_pow_left₀ (le_of_lt hp_pos) hsum 4
      _ = Real.exp ((4 : ℕ) * u) := (Real.exp_nat_mul u 4).symm
      _ = Real.exp (x : ℝ) := by congr 1; dsimp [u]; ring
  have hq_r : (1 : ℝ) ≤ (q : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr h
    dsimp [u]
    push_cast at hcast ⊢
    exact hcast
  have h1 : 1 / (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ^ 4 ≤ (q : ℝ) := by
    rw [div_le_iff₀ (pow_pos hp_pos 4)]
    exact hq_r
  rw [Real.exp_neg, ← one_div]
  exact le_trans (one_div_le_one_div_of_le (pow_pos hp_pos 4) hpow) h1

/-- Rational degree-3 Taylor lower bound for `exp (-y)`: `(1 - u + u²/2 - u³/6)^4` (`u = y/4`). -/
private def expNegLBQ (y : ℚ) : ℚ :=
  let u := y / 4
  (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ^ 4

private lemma expNegLBQ_le_exp_neg {y : ℚ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) :
    (expNegLBQ y : ℝ) ≤ Real.exp (-(y : ℝ)) := by
  have hy0_r : (0 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy0
  have hy4_r : (y : ℝ) ≤ 4 := by exact_mod_cast hy4
  set u : ℝ := (y : ℝ) / 4
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have hbase : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
    let g : ℝ → ℝ := fun s => Real.exp s * (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
    have hderiv : ∀ s : ℝ, HasDerivAt g (Real.exp s * (-(s ^ 3 / 6))) s := by
      intro s
      have hpoly : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
          (-1 + s - s ^ 2 / 2) s := by
        have d1 : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) s :=
          (hasDerivAt_id s).const_sub (1 : ℝ)
        have d2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
          have := (hasDerivAt_pow 2 s).div_const 2
          convert this using 1; ring
        have d3 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (s ^ 2 / 2) s := by
          have := (hasDerivAt_pow 3 s).div_const 6
          convert this using 1; ring
        exact (d1.add d2).sub d3
      have hmul := (Real.hasDerivAt_exp s).mul hpoly
      convert hmul using 1; ring
    have hanti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ => (hderiv s).hasDerivWithinAt)
        (fun s hs => by
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          have h1 : 0 ≤ Real.exp s := le_of_lt (Real.exp_pos s)
          have h2 : -(s ^ 3 / 6) ≤ 0 := neg_nonpos.mpr (by positivity)
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2)
    have hgu : g u ≤ g 0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_refl 0) hu0 hu0
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0] at hgu
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos u), mul_comm]
    exact hgu
  have hpoly_nn : 0 ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 := by nlinarith
  have hcast : (expNegLBQ y : ℝ) = (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ^ 4 := by
    unfold expNegLBQ; dsimp [u]; push_cast; rfl
  rw [hcast]
  calc (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ^ 4
      ≤ (Real.exp (-u)) ^ 4 := pow_le_pow_left₀ hpoly_nn hbase 4
    _ = Real.exp ((4 : ℕ) * (-u)) := (Real.exp_nat_mul (-u) 4).symm
    _ = Real.exp (-(y : ℝ)) := by congr 1; dsimp [u]; ring

/-- Li–Yau lower bound for the unit disc in `ℝ²` (`λ_k(B_1) ≥ 2 (k + 1)`), proved from Theorem 1.1. -/
private lemma unitDisc_li_yau
    (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData)
    (k : ℕ) :
    2 * ((k + 1 : ℕ) : ℝ) ≤ L.unitDiscEigs.eig k := by
  set ball1 : Set (Euc 2) := Metric.ball (0 : Euc 2) 1
  have hball_open : IsFiniteVolOpen ball1 := by
    refine ⟨Metric.isOpen_ball, Metric.measure_ball_pos volume (0 : Euc 2) zero_lt_one, ?_⟩
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (ProperSpace.isCompact_closedBall (0 : Euc 2) 1).measure_lt_top
  have hvol_ball : vol ball1 = Real.pi := by
    change unitBallVol 2 = Real.pi
    rw [unitBallVol_eq 2]
    push_cast
    have hg : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
    rw [hg, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hL12 : L_const 1 2 = 1 / (8 * Real.pi) := by
    rw [L_const_one_eq 2]
    have hvol2 : unitBallVol 2 = Real.pi := by
      rw [unitBallVol_eq 2]
      push_cast
      have hg : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
      rw [hg, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
    rw [hvol2]
    push_cast
    have hpi : (2 * Real.pi) ^ (-(2 : ℝ)) = ((2 * Real.pi) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast]
    rw [hpi]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  set Λ : ℝ := 2 * L.unitDiscEigs.eig k
  have heig_pos : 0 < L.unitDiscEigs.eig k := L.unitDiscEigs.eig_pos k
  have hΛ : 0 < Λ := by positivity
  obtain ⟨hs, h1, h2⟩ := thm_1_1_dirichlet_proof 2 (le_refl 2) ball1 hball_open
    L.unitDiscEigs hRiesz B 1 Λ le_rfl hΛ
  have hbly : (∑' j : ℕ, posPart (Λ - L.unitDiscEigs.eig j)) ≤ (1 / 8 : ℝ) * Λ ^ 2 := by
    have h12 : (∑' j : ℕ, posPart (Λ - L.unitDiscEigs.eig j)) ≤
        L_const 1 2 * vol ball1 * Λ ^ (1 + (2 : ℝ) / 2) *
          (1 - (2 : ℝ) / Real.sqrt (((2 : ℝ) + 1) ^ 2 +
            (48 / ((2 : ℝ) + 2)) * Λ * (equivRadius ball1) ^ 2)) := by
      simpa [Real.rpow_one] using h1.trans h2
    have hfrac_le : 1 - (2 : ℝ) / Real.sqrt (((2 : ℝ) + 1) ^ 2 +
        (48 / ((2 : ℝ) + 2)) * Λ * (equivRadius ball1) ^ 2) ≤ 1 := by
      have : 0 ≤ (2 : ℝ) / Real.sqrt (((2 : ℝ) + 1) ^ 2 +
          (48 / ((2 : ℝ) + 2)) * Λ * (equivRadius ball1) ^ 2) := by positivity
      linarith
    have hpref : L_const 1 2 * vol ball1 * Λ ^ (1 + (2 : ℝ) / 2) = (1 / 8 : ℝ) * Λ ^ 2 := by
      rw [hL12, hvol_ball]
      have hexp : (1 + (2 : ℝ) / 2) = (2 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      field_simp [ne_of_gt Real.pi_pos]
    have hpref_nn : 0 ≤ L_const 1 2 * vol ball1 * Λ ^ (1 + (2 : ℝ) / 2) := by
      rw [hpref]; positivity
    have hstep := mul_le_mul_of_nonneg_left hfrac_le hpref_nn
    linarith
  have hs1 : Summable (fun j : ℕ => posPart (Λ - L.unitDiscEigs.eig j)) := by
    simpa [Real.rpow_one] using hs
  have hlow : ((k + 1 : ℕ) : ℝ) * L.unitDiscEigs.eig k ≤
      ∑' j : ℕ, posPart (Λ - L.unitDiscEigs.eig j) := by
    calc ((k + 1 : ℕ) : ℝ) * L.unitDiscEigs.eig k
        = ∑ j ∈ Finset.range (k + 1), L.unitDiscEigs.eig k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (k + 1), posPart (Λ - L.unitDiscEigs.eig j) := by
            apply Finset.sum_le_sum; intro j hj
            have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
            have hle := L.unitDiscEigs.eig_mono hjk
            exact le_trans (by dsimp [Λ]; linarith) (le_max_left _ _)
      _ ≤ ∑' j : ℕ, posPart (Λ - L.unitDiscEigs.eig j) :=
            hs1.sum_le_tsum (Finset.range (k + 1)) fun j _ => le_max_right _ _
  have hfin : ((k + 1 : ℕ) : ℝ) * L.unitDiscEigs.eig k ≤ (1 / 2 : ℝ) * (L.unitDiscEigs.eig k) ^ 2 := by
    dsimp [Λ] at hbly; linarith
  nlinarith

/-- Proof of one `d = 2` row `(n, t)` from Luttinger + convexity + 22-entry rational certificate. -/
private lemma lem_5_5_d2_row
    (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O)
    (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData)
    (n : ℕ) (hn : 1 ≤ n) (t : ℚ) (ht : 0 < t)
    (qs : Fin 22 → ℚ) (q180 q182 q2 : ℚ)
    (h4 : 2 * t * ((n + 1 : ℕ) : ℚ) ≤ 4)
    (hq2_lt1 : q2 < 1) (hq182_nn : 0 ≤ q182)
    (hqs : ∀ j : Fin 22,
      1 ≤ qs j * (1 + (t * eigs22Q j) / 4 + ((t * eigs22Q j) / 4) ^ 2 / 2 +
        ((t * eigs22Q j) / 4) ^ 3 / 6) ^ 4)
    (hq180 : 1 ≤ q180 * (1 + (180 * t) / 4 + ((180 * t) / 4) ^ 2 / 2 +
      ((180 * t) / 4) ^ 3 / 6) ^ 4)
    (hq182 : 1 ≤ q182 * (1 + (182 * t) / 4 + ((182 * t) / 4) ^ 2 / 2 +
      ((182 * t) / 4) ^ 3 / 6) ^ 4)
    (hq2 : 1 ≤ q2 * (1 + (2 * t) / 4 + ((2 * t) / 4) ^ 2 / 2 +
      ((2 * t) / 4) ^ 3 / 6) ^ 4)
    (htot : (∑ j : Fin 22, (mult22 j : ℚ) * qs j) + 50 * q180 + q182 / (1 - q2) ≤
      (n : ℚ) * expNegLBQ (2 * t * ((n + 1 : ℕ) : ℚ))) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range n, D.eig k) := by
  have hvol_pos : 0 < vol O := vol_pos hO
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hvol2 : unitBallVol 2 = Real.pi := by
    rw [unitBallVol_eq 2]
    push_cast
    have hg : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
    rw [hg, div_one, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hP_sum : (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) =
      2 * (n : ℝ) * ((n : ℝ) + 1) * (Real.pi / vol O) := by
    have hterm : ∀ k : ℕ, polyaNum O ((k + 1 : ℕ) : ℝ) =
        4 * ((k + 1 : ℕ) : ℝ) * (Real.pi / vol O) := by
      intro k
      unfold polyaNum
      rw [hvol2]
      push_cast
      have hexp : (2 / (2 : ℝ)) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hvol_pos]
    simp_rw [hterm]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hnat : (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have h1 : ∀ m : ℕ, 2 * (∑ k ∈ Finset.range m, (k + 1)) = m * (m + 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          ring
      have h2 : (2 : ℝ) * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) := by
        exact_mod_cast h1 n
      linarith
    rw [hnat]; ring
  set μ : ℕ → ℝ := fun k => (vol O / Real.pi) * D.eig k
  suffices hμ_sum : 2 * (n : ℝ) * ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, μ k by
    rw [hP_sum]
    have hrew : ∑ k ∈ Finset.range n, μ k = (vol O / Real.pi) * ∑ k ∈ Finset.range n, D.eig k := by
      dsimp [μ]; rw [← Finset.mul_sum]
    rw [hrew] at hμ_sum
    have h1 := mul_le_mul_of_nonneg_right hμ_sum (by positivity : 0 ≤ Real.pi / vol O)
    have hcancel : (vol O / Real.pi) * (∑ k ∈ Finset.range n, D.eig k) * (Real.pi / vol O) =
        ∑ k ∈ Finset.range n, D.eig k := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hvol_pos]
    linarith
  have hs_D : Summable (fun k : ℕ => Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) := by
    have hr_pos : 0 < Real.exp (-(2 * (t : ℝ))) := Real.exp_pos _
    have hr_lt1 : Real.exp (-(2 * (t : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
      ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (Real.exp (-(2 * (t : ℝ)))))
    have hly := unitDisc_li_yau hRiesz B L k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by push_cast at hly ⊢; nlinarith)
  have hlutt_enn := luttinger_heat_trace_general L O hO D (t : ℝ) ht_r
  have hpart_le_D : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, Real.exp (-(t : ℝ) * (vol O / Real.pi) * D.eig k)) ≤
        ∑' k : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k) := by
    intro N
    have h1 : ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-(t : ℝ) * (vol O / Real.pi) * D.eig k)) ≤
        ENNReal.ofReal (∑' k : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs_D]
      exact (ENNReal.sum_le_tsum (Finset.range N)).trans hlutt_enn
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => (Real.exp_pos _).le)).mp h1
  have hs_O : Summable (fun k : ℕ => Real.exp (-(t : ℝ) * (vol O / Real.pi) * D.eig k)) :=
    summable_of_sum_range_le (fun _ => (Real.exp_pos _).le) hpart_le_D
  have hlutt : (∑' k : ℕ, Real.exp (-(t : ℝ) * (vol O / Real.pi) * D.eig k)) ≤
      ∑' k : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k) :=
    hs_O.tsum_le_of_sum_range_le hpart_le_D
  have heigs_nn : ∀ j : Fin 22, 0 ≤ eigs22Q j := by
    intro j; fin_cases j <;> norm_num [eigs22Q]
  have hZ_ub : (∑' k : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) ≤
      (∑ j : Fin 22, (mult22 j : ℝ) * (qs j : ℝ)) +
        50 * (q180 : ℝ) + (q182 : ℝ) / (1 - (q2 : ℝ)) := by
    have hsplit90 := hs_D.sum_add_tsum_nat_add 90
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 40 ≤ 90)] at hsplit90
    have hpart1 : (∑ k ∈ Finset.range 40, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) ≤
        ∑ j : Fin 22, (mult22 j : ℝ) * (qs j : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) 40]
      calc (∑ k : Fin 40, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k.1))
          ≤ ∑ k : Fin 40, Real.exp (-(t : ℝ) * unitDiscEigLower40 k) := by
              apply Finset.sum_le_sum; intro k _
              exact Real.exp_le_exp.mpr (by nlinarith [L.unitDisc_first40 k])
        _ = ∑ j : Fin 22, (mult22 j : ℝ) * Real.exp (-(t : ℝ) * (eigs22Q j : ℝ)) :=
              sum_40_eq_sum_22 (fun x => Real.exp (-(t : ℝ) * x))
        _ ≤ ∑ j : Fin 22, (mult22 j : ℝ) * (qs j : ℝ) := by
              apply Finset.sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              have h := exp_neg_le_of_poly4 (mul_nonneg (le_of_lt ht) (heigs_nn j)) (hqs j)
              simpa [Rat.cast_mul, neg_mul] using h
    have h180_le : Real.exp (-(180 * (t : ℝ))) ≤ (q180 : ℝ) := by
      have h := exp_neg_le_of_poly4 (x := 180 * t) (by positivity) hq180
      simpa using h
    have hpart2 : (∑ k ∈ Finset.Ico 40 90, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k)) ≤
        50 * (q180 : ℝ) := by
      have hterm : ∀ k ∈ Finset.Ico 40 90,
          Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k) ≤ (q180 : ℝ) := by
        intro k hk
        have hk40 : 40 ≤ k := (Finset.mem_Ico.mp hk).1
        have hge : (180 : ℝ) ≤ L.unitDiscEigs.eig k :=
          le_trans L.unitDisc_eig40_ge (L.unitDiscEigs.eig_mono hk40)
        exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) h180_le
      calc (∑ k ∈ Finset.Ico 40 90, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k))
          ≤ ∑ _ ∈ Finset.Ico 40 90, (q180 : ℝ) := Finset.sum_le_sum hterm
        _ = 50 * (q180 : ℝ) := by simp
    have hr_pos : 0 < Real.exp (-(2 * (t : ℝ))) := Real.exp_pos _
    have hr_lt1 : Real.exp (-(2 * (t : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpart3 : (∑' j : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig (j + 90))) ≤
        (q182 : ℝ) / (1 - (q2 : ℝ)) := by
      have hgeom : HasSum (fun j : ℕ =>
            Real.exp (-(182 * (t : ℝ))) * (Real.exp (-(2 * (t : ℝ)))) ^ j)
          (Real.exp (-(182 * (t : ℝ))) * (1 - Real.exp (-(2 * (t : ℝ))))⁻¹) :=
        (hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1).mul_left _
      have hle_j : ∀ j : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig (j + 90)) ≤
          Real.exp (-(182 * (t : ℝ))) * (Real.exp (-(2 * (t : ℝ)))) ^ j := by
        intro j
        have hly := unitDisc_li_yau hRiesz B L (j + 90)
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast at hly ⊢
        nlinarith
      have hhs_tail : Summable (fun j : ℕ => Real.exp (-(t : ℝ) * L.unitDiscEigs.eig (j + 90))) :=
        (summable_nat_add_iff 90).mpr hs_D
      have hsum_le : (∑' j : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig (j + 90))) ≤
          Real.exp (-(182 * (t : ℝ))) / (1 - Real.exp (-(2 * (t : ℝ)))) := by
        rw [div_eq_mul_inv, ← hgeom.tsum_eq]
        exact hhs_tail.tsum_le_tsum hle_j hgeom.summable
      have hub182 : Real.exp (-(182 * (t : ℝ))) ≤ (q182 : ℝ) := by
        have h := exp_neg_le_of_poly4 (x := 182 * t) (by positivity) hq182
        simpa using h
      have hub2 : Real.exp (-(2 * (t : ℝ))) ≤ (q2 : ℝ) := by
        have h := exp_neg_le_of_poly4 (x := 2 * t) (by positivity) hq2
        simpa using h
      have hden_pos : 0 < 1 - (q2 : ℝ) := by
        have : (q2 : ℝ) < 1 := by exact_mod_cast hq2_lt1
        linarith
      have hq182_r : 0 ≤ (q182 : ℝ) := by exact_mod_cast hq182_nn
      exact le_trans hsum_le (div_le_div₀ hq182_r hub182 hden_pos (by linarith))
    linarith
  have hjensen : (n : ℝ) * Real.exp (-(t : ℝ) * (∑ k ∈ Finset.range n, μ k) / (n : ℝ)) ≤
      ∑ k ∈ Finset.range n, Real.exp (-(t : ℝ) * μ k) := by
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hconv := convexOn_exp.map_sum_le (t := Finset.range n)
      (w := fun _ => (1 : ℝ) / (n : ℝ)) (p := fun k => -(t : ℝ) * μ k)
      (fun _ _ => by positivity)
      (by simp [ne_of_gt hn_rpos])
      (fun _ _ => trivial)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (le_of_lt hn_rpos)
    have hcancel : (n : ℝ) * (1 / (n : ℝ) * ∑ k ∈ Finset.range n, Real.exp (-(t : ℝ) * μ k)) =
        ∑ k ∈ Finset.range n, Real.exp (-(t : ℝ) * μ k) := by
      field_simp [ne_of_gt hn_rpos]
    have harg : 1 / (n : ℝ) * (-(t : ℝ) * ∑ k ∈ Finset.range n, μ k) =
        -(t : ℝ) * (∑ k ∈ Finset.range n, μ k) / (n : ℝ) := by ring
    rw [harg, hcancel] at hmul
    exact hmul
  have hpart_le_tsum : (∑ k ∈ Finset.range n, Real.exp (-(t : ℝ) * μ k)) ≤
      ∑' k : ℕ, Real.exp (-(t : ℝ) * μ k) := by
    have hs_O' : Summable (fun k : ℕ => Real.exp (-(t : ℝ) * μ k)) := by
      convert hs_O using 1; ext k; dsimp [μ]; ring_nf
    exact hs_O'.sum_le_tsum (Finset.range n) fun k _ => le_of_lt (Real.exp_pos _)
  have hlutt' : (∑' k : ℕ, Real.exp (-(t : ℝ) * μ k)) ≤
      ∑' k : ℕ, Real.exp (-(t : ℝ) * L.unitDiscEigs.eig k) := by
    convert hlutt using 1; congr 1; ext k; dsimp [μ]; ring_nf
  have hcert_r : (∑ j : Fin 22, (mult22 j : ℝ) * (qs j : ℝ)) +
      50 * (q180 : ℝ) + (q182 : ℝ) / (1 - (q2 : ℝ)) ≤
      (n : ℝ) * Real.exp (-(2 * (t : ℝ) * ((n : ℝ) + 1))) := by
    have h1 : (∑ j : Fin 22, (mult22 j : ℝ) * (qs j : ℝ)) +
        50 * (q180 : ℝ) + (q182 : ℝ) / (1 - (q2 : ℝ)) ≤
        (n : ℝ) * (expNegLBQ (2 * t * ((n + 1 : ℕ) : ℚ)) : ℝ) := by
      have hq := (Rat.cast_le (K := ℝ)).mpr htot
      simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
        Rat.cast_div, Rat.cast_sub, Rat.cast_one] using hq
    have h2 : (expNegLBQ (2 * t * ((n + 1 : ℕ) : ℚ)) : ℝ) ≤
        Real.exp (-(2 * (t : ℝ) * ((n : ℝ) + 1))) := by
      have h := expNegLBQ_le_exp_neg (y := 2 * t * ((n + 1 : ℕ) : ℚ)) (by positivity) h4
      have harg_eq : -((2 * t * ((n + 1 : ℕ) : ℚ) : ℚ) : ℝ) = -(2 * (t : ℝ) * ((n : ℝ) + 1)) := by
        push_cast; ring
      rwa [harg_eq] at h
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))
  have hexp_chain : (n : ℝ) * Real.exp (-(t : ℝ) * (∑ k ∈ Finset.range n, μ k) / (n : ℝ)) ≤
      (n : ℝ) * Real.exp (-(2 * (t : ℝ) * ((n : ℝ) + 1))) :=
    le_trans (le_trans (le_trans hjensen hpart_le_tsum) hlutt') (le_trans hZ_ub hcert_r)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp_le : Real.exp (-(t : ℝ) * (∑ k ∈ Finset.range n, μ k) / (n : ℝ)) ≤
      Real.exp (-(2 * (t : ℝ) * ((n : ℝ) + 1))) :=
    le_of_mul_le_mul_left hexp_chain hn_rpos
  have harg_le : -(t : ℝ) * (∑ k ∈ Finset.range n, μ k) / (n : ℝ) ≤
      -(2 * (t : ℝ) * ((n : ℝ) + 1)) :=
    Real.exp_le_exp.mp hexp_le
  have hmul_n := (div_le_iff₀ hn_rpos).mp harg_le
  nlinarith

private lemma lem_5_5_d2_3 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 3, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 3, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 3 (by omega) (4/25) (by norm_num)
    ![248/625, 967/10000, 81/5000, 89/10000, 21/10000, 7/10000, 3/10000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (1/100000) (1/100000) (3631/5000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_4 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 4, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 4, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 4 (by omega) (13/100) (by norm_num)
    ![2359/5000, 373/2500, 17/500, 103/5000, 61/10000, 3/1250, 1/1000, 3/10000,
      1/5000, 1/5000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (1/100000) (1/100000) (7711/10000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_5 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 5, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 5, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 5 (by omega) (1/10) (by norm_num)
    ![5611/10000, 231/1000, 73/1000, 49/1000, 93/5000, 17/2000, 41/10000, 7/5000,
      1/1000, 1/1250, 1/5000, 1/5000, 1/5000, 1/10000, 1/10000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (1/100000) (1/100000) (2047/2500)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_6 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 6, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 6, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 6 (by omega) (9/100) (by norm_num)
    ![1189/2000, 2673/10000, 59/625, 659/10000, 17/625, 133/10000, 67/10000, 3/1250,
      9/5000, 3/2000, 1/2500, 1/2500, 3/10000, 1/10000, 1/10000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (1/100000) (1/100000) (8353/10000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_7 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 7, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 7, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 7 (by omega) (2/25) (by norm_num)
    ![3149/5000, 1547/5000, 153/1250, 887/10000, 401/10000, 21/1000, 113/10000, 11/2500,
      33/10000, 29/10000, 9/10000, 7/10000, 1/2000, 1/5000, 1/5000, 1/10000,
      1/10000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (1/100000) (1/100000) (4261/5000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_8 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 8, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 8, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 8 (by omega) (7/100) (by norm_num)
    ![6673/10000, 3581/10000, 397/2500, 299/2500, 297/5000, 67/2000, 193/10000, 41/5000,
      4/625, 7/1250, 19/10000, 1/625, 3/2500, 1/2500, 1/2500, 3/10000,
      1/5000, 1/10000, 1/10000, 1/10000, 1/10000, 1/10000]
    (3/100000) (3/100000) (4347/5000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_9 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 9, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 9, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 9 (by omega) (3/50) (by norm_num)
    ![707/1000, 2073/5000, 1031/5000, 101/625, 883/10000, 537/10000, 83/2500, 157/10000,
      63/5000, 7/625, 21/5000, 7/2000, 7/2500, 11/10000, 11/10000, 3/5000,
      1/2000, 3/10000, 3/10000, 1/5000, 1/10000, 1/10000]
    (1/12500) (1/12500) (887/1000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_10 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 10, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 10, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 10 (by omega) (11/200) (by norm_num)
    ![7277/10000, 2231/5000, 47/200, 1879/10000, 539/5000, 341/5000, 437/10000, 219/10000,
      89/5000, 2/125, 4/625, 27/5000, 43/10000, 9/5000, 9/5000, 1/1000,
      9/10000, 3/5000, 1/2000, 3/10000, 1/5000, 1/5000]
    (3/20000) (7/50000) (8959/10000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_11 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 11, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 11, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 11 (by omega) (1/20) (by norm_num)
    ![7491/10000, 4801/10000, 67/250, 1093/5000, 1317/10000, 867/10000, 577/10000, 61/2000,
      63/2500, 229/10000, 49/5000, 21/2500, 17/2500, 3/1000, 29/10000, 9/5000,
      3/2000, 1/1000, 9/10000, 1/2000, 1/2500, 1/2500]
    (29/100000) (27/100000) (9049/10000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

private lemma lem_5_5_d2_12 (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData 2 O) (hRiesz : RieszResolventRearrangement 2)
    (B : ModifiedBesselData) (L : LowEigenvalueClassicalData) :
    (∑ k ∈ Finset.range 12, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range 12, D.eig k) :=
  lem_5_5_d2_row O hO D hRiesz B L 12 (by omega) (47/1000) (by norm_num)
    ![3811/5000, 5017/10000, 29/100, 1197/5000, 743/5000, 501/5000, 341/5000, 187/5000,
      39/1250, 57/2000, 127/10000, 11/1000, 9/1000, 41/10000, 1/250, 1/400,
      21/10000, 7/5000, 13/10000, 7/10000, 1/2000, 1/2000]
    (11/25000) (41/100000) (9103/10000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun j => by fin_cases j <;> norm_num [eigs22Q])
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_succ, mult22, expNegLBQ])

/-- **Lemma 5.5**: Remaining small-`n` cases (`d = 3, n ∈ {4, 5}` and `d = 2, 3 ≤ n ≤ 12`). -/
theorem lem_5_5_small_n
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData)
    (n : ℕ)
    (hn : (d = 3 ∧ (n = 4 ∨ n = 5)) ∨ (d = 2 ∧ 3 ≤ n ∧ n ≤ 12)) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range n, D.eig k) := by
  rcases hn with ⟨rfl, hn45⟩ | ⟨rfl, hn3, hn12⟩
  · -- `d = 3, n ∈ {4, 5}`
    have hR_pos : 0 < equivRadius O := equivRadius_pos (by omega) hO
    have hR2_pos : 0 < (equivRadius O) ^ 2 := sq_pos_of_pos hR_pos
    have hP1_pos : 0 < polyaNum O 1 := polyaNum_pos (by omega) hO zero_lt_one
    have hj3 : L.besselJFirstZero 3 = Real.pi := L.besselJFirstZero_d3
    have hratio : (1.68 : ℝ) * polyaNum O 1 ≤ Real.pi ^ 2 / (equivRadius O) ^ 2 := by
      rw [le_div_iff₀ hR2_pos, mul_comm ((1.68 : ℝ) * _), ← mul_assoc,
          mul_comm ((equivRadius O) ^ 2) (1.68 : ℝ), mul_assoc]
      have hrad := equivRadius_sq_mul_polyaNum (d := 3) (by omega) hO (by norm_num : (0 : ℝ) ≤ 1)
      rw [hrad, Real.one_rpow, mul_one]
      push_cast
      rw [gamma_five_halves]
      have hcube : ((1.68 : ℝ) * (4 * ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ (4 / (3 : ℝ)))) ^ (3 : ℕ) ≤
          (Real.pi ^ 2) ^ (3 : ℕ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ (4 / (3 : ℝ))),
            ← Real.rpow_mul (by positivity)]
        have hexp : (4 / (3 : ℝ)) * (3 : ℕ) = (4 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        have hsq : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4 = (81 / 256 : ℝ) * Real.pi ^ 2 := by
          have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
          calc ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 4
              = (3 / 4 : ℝ) ^ 4 * ((Real.sqrt Real.pi) ^ 2) ^ 2 := by ring
            _ = (81 / 256 : ℝ) * Real.pi ^ 2 := by rw [hpi]; norm_num
        rw [hsq]
        have hpi_lb : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
        have hpi4 : (97.3 : ℝ) ≤ Real.pi ^ 4 := by
          have hpi2 : (9.869 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
          nlinarith
        have hpi2_nn : 0 ≤ Real.pi ^ 2 := sq_nonneg _
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (sq_nonneg _) hcube
    have hfk : (1.68 : ℝ) * polyaNum O 1 ≤ D.eig 0 := by
      have h := faber_krahn_general L 3 (by omega) O hO D
      rw [hj3] at h; exact le_trans hratio h
    have hks : ∀ k : ℕ, 1 ≤ k → (1.68 : ℝ) * (2 : ℝ) ^ (2 / (3 : ℝ)) * polyaNum O 1 ≤ D.eig k := by
      intro k hk
      have h := le_trans (krahn_szego_general L 3 (by omega) O hO D) (D.eig_mono hk)
      rw [hj3] at h
      have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (2 : ℝ) ^ (2 / (3 : ℝ)))
      have hrew : (2 : ℝ) ^ (2 / (3 : ℝ)) * (Real.pi ^ 2 / (equivRadius O) ^ 2) =
          (2 : ℝ) ^ (2 / (3 : ℝ)) * Real.pi ^ 2 / (equivRadius O) ^ 2 := by ring
      linarith
    have hP_scale : ∀ k : ℕ, polyaNum O ((k + 1 : ℕ) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ (2 / (3 : ℝ)) * polyaNum O 1 := by
      intro k
      unfold polyaNum
      have hpos : 0 < unitBallVol 3 * vol O := mul_pos (unitBallVol_pos 3) (vol_pos hO)
      rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          one_div, mul_comm (4 * Real.pi ^ 2), ← mul_assoc]
      ring_nf
    have h2_lb : (1.587 : ℝ) ≤ (2 : ℝ) ^ (2 / (3 : ℝ)) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 / (3 : ℝ))),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2_ub : (2 : ℝ) ^ (2 / (3 : ℝ)) ≤ (1.588 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h3_ub : (3 : ℝ) ^ (2 / (3 : ℝ)) ≤ (2.081 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have h4_ub : (4 : ℝ) ^ (2 / (3 : ℝ)) ≤ (2.520 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
    have h5_ub : (5 : ℝ) ^ (2 / (3 : ℝ)) ≤ (2.925 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num) ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    rcases hn45 with rfl | rfl
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hP_scale 0, hP_scale 1, hP_scale 2, hP_scale 3]
      norm_num
      have hks1 := hks 1 (by omega)
      have hks2 := hks 2 (by omega)
      have hks3 := hks 3 (by omega)
      nlinarith
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [hP_scale 0, hP_scale 1, hP_scale 2, hP_scale 3, hP_scale 4]
      norm_num
      have hks1 := hks 1 (by omega)
      have hks2 := hks 2 (by omega)
      have hks3 := hks 3 (by omega)
      have hks4 := hks 4 (by omega)
      nlinarith
  · -- `d = 2, 3 ≤ n ≤ 12`
    interval_cases n
    · exact lem_5_5_d2_3 O hO D hRiesz B L
    · exact lem_5_5_d2_4 O hO D hRiesz B L
    · exact lem_5_5_d2_5 O hO D hRiesz B L
    · exact lem_5_5_d2_6 O hO D hRiesz B L
    · exact lem_5_5_d2_7 O hO D hRiesz B L
    · exact lem_5_5_d2_8 O hO D hRiesz B L
    · exact lem_5_5_d2_9 O hO D hRiesz B L
    · exact lem_5_5_d2_10 O hO D hRiesz B L
    · exact lem_5_5_d2_11 O hO D hRiesz B L
    · exact lem_5_5_d2_12 O hO D hRiesz B L

/-- **Theorem 1.4 (`ac:thm:mean`)**: Pólya's conjecture for sums of Dirichlet eigenvalues. -/
theorem thm_1_4_dirichlet_sums_proof
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData)
    (n : ℕ) (_hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range n, D.eig k) := by
  by_cases hnd : n ≤ d
  · exact Finset.sum_le_sum fun k hk =>
      lem_5_4_first_d d hd O hO D L k (lt_of_lt_of_le (Finset.mem_range.mp hk) hnd)
  · push Not at hnd
    by_cases hd2 : d = 2
    · subst hd2
      by_cases hn13 : 13 ≤ n
      · exact lem_5_3_large_n 2 (le_refl 2) O hO D hRiesz B n (Or.inl ⟨rfl, hn13⟩)
      · exact lem_5_5_small_n 2 (le_refl 2) O hO D hRiesz B L n (Or.inr ⟨rfl, by omega, by omega⟩)
    · by_cases hd3 : d = 3
      · subst hd3
        by_cases hn6 : 6 ≤ n
        · exact lem_5_3_large_n 3 (by omega) O hO D hRiesz B n (Or.inr (Or.inl ⟨rfl, hn6⟩))
        · exact lem_5_5_small_n 3 (by omega) O hO D hRiesz B L n (Or.inl ⟨rfl, by omega⟩)
      · by_cases hd4 : d = 4
        · subst hd4
          exact lem_5_3_large_n 4 (by omega) O hO D hRiesz B n (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
        · exact lem_5_3_large_n d hd O hO D hRiesz B n (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

end PolyaSums

end