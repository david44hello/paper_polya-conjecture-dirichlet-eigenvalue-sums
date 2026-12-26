-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.NeumannAndTail
public import PolyaSums.Proofs.FockLandau
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 6: Theorem 6.1 (Constant Magnetic Field in `ℝ²`)

Proves Theorem 6.1:
- Eq. (6.2) Landau-level pair inequality from `magnetic_landau_splitting` + Cauchy (2.3)
- Large-momentum Chebyshev bound: `∑_{n<N≤m} (a_n b_m / (a_n + b_m)) w_{nm}(K) ≥ (7/16) S`
  for `‖K‖² ≥ 32 N B`
- Application of Lemma 4.1 (`d = 2, R = √(32 Λ)`) and Aizenman–Lieb lift to all `σ ≥ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Private helpers for Theorem 6.1 -/

private lemma magnetic_eig_summable {O : Set (Euc 2)} {B : ℝ} (M : MagneticLandauData O B)
    {σ Λ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => posPart (Λ - M.eig k) ^ σ) := by
  have hev : ∀ᶠ k in atTop, Λ ≤ M.eig k :=
    M.eig_tendsto.eventually (Filter.eventually_ge_atTop Λ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine summable_of_ne_finset_zero (s := Finset.range K) (fun k hk => ?_)
  have hk_ge : K ≤ k := by
    rw [Finset.mem_range] at hk
    omega
  have hle : Λ - M.eig k ≤ 0 := sub_nonpos.mpr (hK k hk_ge)
  simp [posPart, max_eq_right hle, Real.zero_rpow (ne_of_gt hσ)]

private lemma landau_level_summable {B σ Λ : ℝ} (hB : 0 < B) (hσ : 0 < σ) :
    Summable (fun n : ℕ => posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) := by
  set K : ℕ := Nat.ceil (max (Λ / B) 0) + 1
  refine summable_of_ne_finset_zero (s := Finset.range K) (fun n hn => ?_)
  have hn_ge : K ≤ n := by
    rw [Finset.mem_range] at hn
    omega
  have hn_real : Λ / B ≤ (n : ℝ) := by
    have h1 : Λ / B ≤ max (Λ / B) 0 := le_max_left _ _
    have h2 : max (Λ / B) 0 ≤ (Nat.ceil (max (Λ / B) 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max (Λ / B) 0) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max (Λ / B) 0) ≤ n)
    linarith
  have hle : Λ ≤ (2 * (n : ℝ) + 1) * B := by
    have h1 : Λ ≤ (n : ℝ) * B := (div_le_iff₀ hB).mp hn_real
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hsub : Λ - (2 * (n : ℝ) + 1) * B ≤ 0 := sub_nonpos.mpr hle
  simp [posPart, max_eq_right hsub, Real.zero_rpow (ne_of_gt hσ)]

private lemma magnetic_eig_ge_B {O : Set (Euc 2)} {B : ℝ} (hB : 0 < B)
    (M : MagneticLandauData O B) (k : ℕ) :
    B ≤ M.eig k := by
  have h1 : HasSum (fun n : ℕ => B * magProjNormSq M k n) (B * 1) :=
    (magnetic_projNormSq_sum_one M k).mul_left B
  have h2 : HasSum (fun n : ℕ => ((2 * (n : ℝ) + 1) * B) * magProjNormSq M k n) (M.eig k) :=
    M.landau_kinetic k
  have hle : ∀ n : ℕ, B * magProjNormSq M k n ≤ ((2 * (n : ℝ) + 1) * B) * magProjNormSq M k n := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_right (by nlinarith) (magnetic_projNormSq_nonneg M k n)
  have hsum := hasSum_le hle h1 h2
  linarith

private lemma cauchy_real_weighted {a b x y : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a * b / (a + b)) * (x + y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have hab : 0 < a + b := by linarith
  have hdiff : (a * x ^ 2 + b * y ^ 2) - (a * b / (a + b)) * (x + y) ^ 2 =
      (a * x - b * y) ^ 2 / (a + b) := by
    field_simp [ne_of_gt hab]
    ring
  have hnn : 0 ≤ (a * x - b * y) ^ 2 / (a + b) := div_nonneg (sq_nonneg _) (le_of_lt hab)
  linarith

private lemma ofReal_setIntegral_le_setLIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {g : α → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x in s, g x ∂μ) ≤ ∫⁻ x in s, ENNReal.ofReal (g x) ∂μ := by
  by_cases hi : IntegrableOn g s μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact zero_le

/-- Chebyshev lower bound for large momenta (`‖K‖² > 32 Λ`): for every `n < N`,
`∑_{m ≥ N} (a_n b_m / (a_n + b_m)) w_{nm}(K) ≥ (7/16) a_n`. -/
private lemma magnetic_chebyshev_bound {B Λ : ℝ}
    (hB : 0 < B)
    (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_lo : (2 * (N : ℝ) - 1) * B < Λ) (hN_hi : Λ ≤ (2 * (N : ℝ) + 1) * B)
    (K : Euc 2) (hK : Real.sqrt (32 * Λ) < ‖K‖)
    (n : ℕ) (hn : n < N) :
    let a : ℝ := Λ - (2 * (n : ℝ) + 1) * B
    let b : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * B - Λ
    Summable (fun m : ℕ => if N ≤ m then (a * b m / (a + b m)) * landauTransW B n m K else 0) ∧
    (7 / 16 : ℝ) * a ≤
      ∑' m : ℕ, if N ≤ m then (a * b m / (a + b m)) * landauTransW B n m K else 0 := by
  intro a b
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hNB_lt : (N : ℝ) * B < Λ := by nlinarith
  have hΛ_pos : 0 < Λ := lt_trans (by positivity) hNB_lt
  set z : ℝ := ‖K‖ ^ 2 / (2 * B)
  have hK_sq : 32 * Λ < ‖K‖ ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (32 * Λ) := Real.sqrt_nonneg _
    have hsq := sq_lt_sq' (by linarith) hK
    rwa [Real.sq_sqrt (by linarith)] at hsq
  have hz_gt : 16 * (N : ℝ) < z := by
    show 16 * (N : ℝ) < ‖K‖ ^ 2 / (2 * B)
    rw [lt_div_iff₀ (by positivity : 0 < 2 * B)]
    nlinarith
  have hz_pos : 0 < z := by linarith
  have hn_le : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have ha_pos : 0 < a := by
    show 0 < Λ - (2 * (n : ℝ) + 1) * B
    nlinarith
  have ha_le : a ≤ 2 * (N : ℝ) * B := by
    show Λ - (2 * (n : ℝ) + 1) * B ≤ 2 * (N : ℝ) * B
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hb_nonneg : ∀ m : ℕ, N ≤ m → 0 ≤ b m := by
    intro m hm
    show 0 ≤ (2 * (m : ℝ) + 1) * B - Λ
    have hm_r : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hw_sum := landauTransW_sum_one B n K
  have hw_var := landauTransW_variance B hB n K
  -- Summability of the target series by domination by `a * landauTransW B n m K`
  have htarget_sum : Summable (fun m : ℕ =>
      if N ≤ m then (a * b m / (a + b m)) * landauTransW B n m K else 0) := by
    refine Summable.of_nonneg_of_le (f := fun m => a * landauTransW B n m K) ?_ ?_ (hw_sum.summable.mul_left a)
    · intro m
      split_ifs with hm
      · have hbm := hb_nonneg m hm
        have hab : 0 < a + b m := by linarith
        exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt ha_pos) hbm) (le_of_lt hab))
          (landauTransW_nonneg B n m K)
      · exact le_refl 0
    · intro m
      split_ifs with hm
      · have hbm := hb_nonneg m hm
        have hab : 0 < a + b m := by linarith
        have hfrac : a * b m / (a + b m) ≤ a := by
          rw [div_le_iff₀ hab]
          nlinarith
        exact mul_le_mul_of_nonneg_right hfrac (landauTransW_nonneg B n m K)
      · exact mul_nonneg (le_of_lt ha_pos) (landauTransW_nonneg B n m K)
  refine ⟨htarget_sum, ?_⟩
  -- Chebyshev bound on `m < z / 2`
  have hlow_sum : Summable (fun m : ℕ => if (m : ℝ) < z / 2 then landauTransW B n m K else 0) := by
    refine Summable.of_nonneg_of_le (f := fun m => landauTransW B n m K) ?_ ?_ hw_sum.summable
    · intro m; split_ifs <;> [exact landauTransW_nonneg B n m K; exact le_refl 0]
    · intro m; split_ifs <;> [exact le_refl _; exact landauTransW_nonneg B n m K]
  have hhigh_sum : Summable (fun m : ℕ => if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0) := by
    refine Summable.of_nonneg_of_le (f := fun m => landauTransW B n m K) ?_ ?_ hw_sum.summable
    · intro m; split_ifs <;> [exact landauTransW_nonneg B n m K; exact le_refl 0]
    · intro m; split_ifs <;> [exact le_refl _; exact landauTransW_nonneg B n m K]
  have hsplit_one :
      (∑' m : ℕ, if (m : ℝ) < z / 2 then landauTransW B n m K else 0) +
      (∑' m : ℕ, if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0) = 1 := by
    rw [← hlow_sum.tsum_add hhigh_sum]
    have hpt : (fun m : ℕ => (if (m : ℝ) < z / 2 then landauTransW B n m K else 0) +
        (if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0)) = (fun m : ℕ => landauTransW B n m K) := by
      ext m
      by_cases h : (m : ℝ) < z / 2
      · simp [h, not_le.mpr h]
      · simp [h, le_of_not_gt h]
    rw [hpt, hw_sum.tsum_eq]
  have hcheb_le : ((n : ℝ) + z / 2) ^ 2 *
      (∑' m : ℕ, if (m : ℝ) < z / 2 then landauTransW B n m K else 0) ≤
      (2 * (n : ℝ) + 1) * z := by
    rw [← tsum_mul_left, ← hw_var.tsum_eq]
    refine Summable.tsum_le_tsum ?_ (hlow_sum.mul_left _) hw_var.summable
    intro m
    split_ifs with hm
    · have hgap : (n : ℝ) + z / 2 ≤ ((n : ℝ) + z) - (m : ℝ) := by linarith
      have hsq : ((n : ℝ) + z / 2) ^ 2 ≤ ((m : ℝ) - ((n : ℝ) + z)) ^ 2 := by
        have hnn : 0 ≤ (n : ℝ) + z / 2 := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right hsq (landauTransW_nonneg B n m K)
    · rw [mul_zero]
      exact mul_nonneg (sq_nonneg _) (landauTransW_nonneg B n m K)
  have hlow_half : (∑' m : ℕ, if (m : ℝ) < z / 2 then landauTransW B n m K else 0) ≤ 1 / 2 := by
    have hden_pos : 0 < ((n : ℝ) + z / 2) ^ 2 := by positivity
    have h1 : (∑' m : ℕ, if (m : ℝ) < z / 2 then landauTransW B n m K else 0) ≤
        ((2 * (n : ℝ) + 1) * z) / ((n : ℝ) + z / 2) ^ 2 :=
      (le_div_iff₀' hden_pos).mpr hcheb_le
    have h2 : ((2 * (n : ℝ) + 1) * z) / ((n : ℝ) + z / 2) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact le_trans h1 h2
  have hhigh_half : (1 / 2 : ℝ) ≤ ∑' m : ℕ, if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0 := by
    linarith
  -- Pointwise comparison on `m ≥ z / 2`: `m ≥ N` and `a b_m / (a + b_m) ≥ (7/8) a`
  have hpt_le : ∀ m : ℕ,
      (7 / 8 : ℝ) * a * (if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0) ≤
        (if N ≤ m then (a * b m / (a + b m)) * landauTransW B n m K else 0) := by
    intro m
    by_cases hm_hi : z / 2 ≤ (m : ℝ)
    · have hm_ge_8N : 8 * (N : ℝ) ≤ (m : ℝ) := by linarith
      have hm_ge_N : N ≤ m := by
        have : (N : ℝ) ≤ (m : ℝ) := by linarith
        exact_mod_cast this
      simp only [hm_hi, hm_ge_N, ↓reduceIte]
      have hbm_ge : 14 * (N : ℝ) * B ≤ b m := by
        show 14 * (N : ℝ) * B ≤ (2 * (m : ℝ) + 1) * B - Λ
        nlinarith
      have hbm_7a : 7 * a ≤ b m := by nlinarith
      have hab_pos : 0 < a + b m := by linarith
      have hfrac : (7 / 8 : ℝ) * a ≤ a * b m / (a + b m) := by
        rw [le_div_iff₀ hab_pos]
        nlinarith
      exact mul_le_mul_of_nonneg_right hfrac (landauTransW_nonneg B n m K)
    · simp only [hm_hi, ↓reduceIte, mul_zero]
      split_ifs with hm_N
      · have hbm := hb_nonneg m hm_N
        have hab : 0 < a + b m := by linarith
        exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt ha_pos) hbm) (le_of_lt hab))
          (landauTransW_nonneg B n m K)
      · exact le_refl 0
  have hsum_le := Summable.tsum_le_tsum hpt_le (hhigh_sum.mul_left ((7 / 8 : ℝ) * a)) htarget_sum
  rw [tsum_mul_left] at hsum_le
  have hmul : (7 / 16 : ℝ) * a ≤ (7 / 8 : ℝ) * a *
      (∑' m : ℕ, if z / 2 ≤ (m : ℝ) then landauTransW B n m K else 0) := by
    have : (7 / 16 : ℝ) * a = (7 / 8 : ℝ) * a * (1 / 2 : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hhigh_half (by positivity)
  exact le_trans hmul hsum_le

/-- The `σ = 1` case of Theorem 6.1 with explicit constant from Lemma 4.1 (`d = 2`). -/
private lemma magnetic_sigma_one {c₂ : ℝ} (hc₂ : 0 < c₂)
    (htail : ∀ (O : Set (Euc 2)), MeasurableSet O → 0 < volume O → volume O < ⊤ →
      ∀ (R : ℝ), 0 < R →
        c₂ * min (vol O) ((vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / R) ≤
          ∫ K in {K : Euc 2 | R < ‖K‖}, ‖hatInd O K‖ ^ 2)
    (O : Set (Euc 2)) (hO : IsFiniteVolOpen O)
    (B Λ : ℝ) (hB : 0 < B) (hΛ : 0 < Λ)
    (M : MagneticLandauData O B) :
    let c₁ : ℝ := 7 * c₂ / (16 * (2 * Real.pi) ^ 2 * Real.sqrt 32)
    (∑' k : ℕ, posPart (Λ - M.eig k)) ≤
      (B * vol O / (2 * Real.pi)) *
        (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B)) *
        (1 - c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) := by
  intro c₁
  have hvol_pos : 0 < vol O := ENNReal.toReal_pos (ne_of_gt hO.2.1) (ne_of_lt hO.2.2)
  by_cases hΛB : Λ ≤ B
  · -- Both sides are zero when `Λ ≤ B`
    have hL : (∑' k : ℕ, posPart (Λ - M.eig k)) = 0 := by
      have h0 : (fun k : ℕ => posPart (Λ - M.eig k)) = fun _ => 0 := by
        ext k
        have hk : B ≤ M.eig k := magnetic_eig_ge_B hB M k
        simp [posPart, max_eq_right (by linarith : Λ - M.eig k ≤ 0)]
      rw [h0, tsum_zero]
    have hR : (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B)) = 0 := by
      have h0 : (fun n : ℕ => posPart (Λ - (2 * (n : ℝ) + 1) * B)) = fun _ => 0 := by
        ext n
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        simp [posPart, max_eq_right (by nlinarith : Λ - (2 * (n : ℝ) + 1) * B ≤ 0)]
      rw [h0, tsum_zero]
    rw [hL, hR]
    simp
  · push Not at hΛB
    -- `B < Λ`: let `N = ⌈(Λ / B - 1) / 2⌉₊ ≥ 1`
    set N : ℕ := Nat.ceil ((Λ / B - 1) / 2)
    have hratio_pos : 0 < (Λ / B - 1) / 2 := by
      have : 1 < Λ / B := (one_lt_div hB).mpr hΛB
      linarith
    have hN_pos : 1 ≤ N := by
      have h0 : (0 : ℕ) < N := Nat.ceil_pos.mpr hratio_pos
      omega
    have hN_iff : ∀ n : ℕ, n < N ↔ (2 * (n : ℝ) + 1) * B < Λ := by
      intro n
      rw [Nat.lt_ceil]
      constructor
      · intro h
        have h1 : 2 * (n : ℝ) + 1 < Λ / B := by linarith
        exact (lt_div_iff₀ hB).mp h1
      · intro h
        have h1 : 2 * (n : ℝ) + 1 < Λ / B := (lt_div_iff₀ hB).mpr h
        linarith
    have hN_lo : (2 * (N : ℝ) - 1) * B < Λ := by
      have hpred : N - 1 < N := by omega
      have h1 := (hN_iff (N - 1)).mp hpred
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_pos, Nat.cast_one]
      rw [hcast] at h1
      linarith
    have hN_hi : Λ ≤ (2 * (N : ℝ) + 1) * B := by
      by_contra hlt
      push Not at hlt
      have := (hN_iff N).mpr hlt
      omega
    set a : ℕ → ℝ := fun n => Λ - (2 * (n : ℝ) + 1) * B
    set b : ℕ → ℝ := fun m => (2 * (m : ℝ) + 1) * B - Λ
    set S : ℝ := ∑ n ∈ Finset.range N, a n
    have ha_pos : ∀ n : ℕ, n < N → 0 < a n := fun n hn =>
      sub_pos.mpr ((hN_iff n).mp hn)
    have hb_nn : ∀ m : ℕ, N ≤ m → 0 ≤ b m := by
      intro m hm
      have hnot : ¬ (m < N) := not_lt.mpr hm
      have hge : Λ ≤ (2 * (m : ℝ) + 1) * B := le_of_not_gt ((not_iff_not.mpr (hN_iff m)).mp hnot)
      exact sub_nonneg.mpr hge
    have hS_eq : (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B)) = S := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · apply Finset.sum_congr rfl
        intro n hn
        have hn' : n < N := Finset.mem_range.mp hn
        simp [posPart, a, max_eq_left (le_of_lt (ha_pos n hn'))]
      · intro n hn
        have hge : N ≤ n := by rw [Finset.mem_range] at hn; omega
        have hbm : 0 ≤ b n := hb_nn n hge
        simp [posPart, max_eq_right (by dsimp [b] at hbm; linarith : Λ - (2 * (n : ℝ) + 1) * B ≤ 0)]
    have hS_pos : 0 < S := by
      have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      exact Finset.sum_pos (fun n hn => ha_pos n (Finset.mem_range.mp hn)) ⟨0, h0⟩
    -- Build finite set `I = {k | M.eig k < Λ}`
    have hevK : ∀ᶠ k in atTop, Λ ≤ M.eig k :=
      M.eig_tendsto.eventually (Filter.eventually_ge_atTop Λ)
    rw [Filter.eventually_atTop] at hevK
    obtain ⟨K0, hK0⟩ := hevK
    set I : Finset ℕ := (Finset.range K0).filter (fun k => M.eig k < Λ)
    have hI : ∀ k : ℕ, k ∈ I ↔ M.eig k < Λ := by
      intro k
      simp only [I, Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro hlt
        refine ⟨?_, hlt⟩
        by_contra hge
        have : K0 ≤ k := Nat.le_of_not_lt hge
        linarith [hK0 k this]
    have hLHS_eq : (∑' k : ℕ, posPart (Λ - M.eig k)) = ∑ k ∈ I, (Λ - M.eig k) := by
      rw [tsum_eq_sum (s := I)]
      · apply Finset.sum_congr rfl
        intro k hk
        have hlt : M.eig k < Λ := (hI k).mp hk
        simp [posPart, max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]
      · intro k hk
        have hge : Λ ≤ M.eig k := le_of_not_gt ((not_iff_not.mpr (hI k)).mp hk)
        simp [posPart, max_eq_right (sub_nonpos.mpr hge)]
    set Δ_lhs : ℝ := (B * vol O / (2 * Real.pi)) * S - ∑ k ∈ I, (Λ - M.eig k)
    obtain ⟨inPart, outPart, hparts_nn, hparts_tri, hin_bd, hout_bd⟩ :=
      magnetic_landau_splitting hO hB M N I
    -- Step 1: For every cutoff `M_cut ≥ N`, bound `Δ_lhs` from below by the finite double sum
    have hΔ_cutoff : ∀ M_cut : ℕ, N ≤ M_cut →
        (B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
          (∫ K : Euc 2, ‖hatInd O K‖ ^ 2 *
            (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
              (a n * b m / (a n + b m)) * landauTransW B n m K)) ≤ Δ_lhs := by
      intro M_cut hM_cut
      -- First: for each `k ∈ I`, `Λ - M.eig k ≤ ∑_{n<N} a_n p_{k,n} - ∑_{N≤m<M_cut} b_m p_{k,m}`
      have hterm_k : ∀ k ∈ I,
          Λ - M.eig k ≤
            (∑ n ∈ Finset.range N, a n * magProjNormSq M k n) -
            (∑ m ∈ Finset.Ico N M_cut, b m * magProjNormSq M k m) := by
        intro k _
        have hsum_diff : HasSum (fun n : ℕ => (Λ - (2 * (n : ℝ) + 1) * B) * magProjNormSq M k n)
            (Λ - M.eig k) := by
          have h1 := (magnetic_projNormSq_sum_one M k).mul_left Λ
          rw [mul_one] at h1
          have hkin : HasSum (fun n : ℕ => ((2 * (n : ℝ) + 1) * B) * magProjNormSq M k n) (M.eig k) :=
            M.landau_kinetic k
          have hsub := h1.sub hkin
          refine hsub.congr_fun fun n => ?_
          ring
        -- Split `tsum` at `M_cut`: tail terms for `n ≥ M_cut ≥ N` are `≤ 0`
        have hsplit := hsum_diff.summable.sum_add_tsum_nat_add M_cut
        rw [hsum_diff.tsum_eq] at hsplit
        have htail_le : (∑' j : ℕ, (Λ - (2 * ((j + M_cut : ℕ) : ℝ) + 1) * B) *
            magProjNormSq M k (j + M_cut)) ≤ 0 := by
          refine tsum_nonpos fun j => ?_
          have hge : N ≤ j + M_cut := by omega
          have hbm : 0 ≤ b (j + M_cut) := hb_nn (j + M_cut) hge
          have hneg : Λ - (2 * ((j + M_cut : ℕ) : ℝ) + 1) * B ≤ 0 := by
            dsimp [b] at hbm; linarith
          exact mul_nonpos_of_nonpos_of_nonneg hneg (magnetic_projNormSq_nonneg M k (j + M_cut))
        have hpart : Λ - M.eig k ≤
            ∑ n ∈ Finset.range M_cut, (Λ - (2 * (n : ℝ) + 1) * B) * magProjNormSq M k n := by
          linarith
        have hrange_split : (∑ n ∈ Finset.range M_cut,
              (Λ - (2 * (n : ℝ) + 1) * B) * magProjNormSq M k n) =
            (∑ n ∈ Finset.range N, a n * magProjNormSq M k n) -
            (∑ m ∈ Finset.Ico N M_cut, b m * magProjNormSq M k m) := by
          rw [← Finset.sum_range_add_sum_Ico _ hM_cut]
          have h2 : (∑ m ∈ Finset.Ico N M_cut,
              (Λ - (2 * (m : ℝ) + 1) * B) * magProjNormSq M k m) =
              -(∑ m ∈ Finset.Ico N M_cut, b m * magProjNormSq M k m) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro m _
            dsimp [b]; ring
          rw [h2]
          ring
        linarith
      -- Sum over `k ∈ I` and use `magnetic_landau_splitting`
      have hsum_I : (∑ k ∈ I, (Λ - M.eig k)) ≤
          (∑ n ∈ Finset.range N, a n * ∑ k ∈ I, magProjNormSq M k n) -
          (∑ m ∈ Finset.Ico N M_cut, b m * ∑ k ∈ I, magProjNormSq M k m) := by
        calc (∑ k ∈ I, (Λ - M.eig k))
            ≤ ∑ k ∈ I, ((∑ n ∈ Finset.range N, a n * magProjNormSq M k n) -
                (∑ m ∈ Finset.Ico N M_cut, b m * magProjNormSq M k m)) :=
              Finset.sum_le_sum hterm_k
          _ = (∑ k ∈ I, ∑ n ∈ Finset.range N, a n * magProjNormSq M k n) -
              (∑ k ∈ I, ∑ m ∈ Finset.Ico N M_cut, b m * magProjNormSq M k m) :=
              Finset.sum_sub_distrib _ _
          _ = (∑ n ∈ Finset.range N, a n * ∑ k ∈ I, magProjNormSq M k n) -
              (∑ m ∈ Finset.Ico N M_cut, b m * ∑ k ∈ I, magProjNormSq M k m) := by
              rw [Finset.sum_comm (s := I) (t := Finset.range N),
                  Finset.sum_comm (s := I) (t := Finset.Ico N M_cut)]
              congr 1 <;> (apply Finset.sum_congr rfl; intro _ _; rw [Finset.mul_sum])
      have hΔ_ge1 :
          (∑ n ∈ Finset.range N, a n * (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n)) +
          (∑ m ∈ Finset.Ico N M_cut, b m * ∑ k ∈ I, magProjNormSq M k m) ≤ Δ_lhs := by
        have hS_exp : (B * vol O / (2 * Real.pi)) * S =
            ∑ n ∈ Finset.range N, a n * (B * vol O / (2 * Real.pi)) := by
          dsimp [S]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _; ring
        have hsub_eq : (∑ n ∈ Finset.range N,
              a n * (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n)) =
            (B * vol O / (2 * Real.pi)) * S -
              (∑ n ∈ Finset.range N, a n * ∑ k ∈ I, magProjNormSq M k n) := by
          rw [hS_exp, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro n _; ring
        dsimp [Δ_lhs]
        linarith
      -- Bound each factor by `inPart^2` and `outPart^2`
      have hΔ_ge2 :
          (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
            (a n * (inPart n m) ^ 2 + b m * (outPart n m) ^ 2)) ≤ Δ_lhs := by
        have hpart_in : (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut, a n * (inPart n m) ^ 2) ≤
            ∑ n ∈ Finset.range N, a n * (B * vol O / (2 * Real.pi) - ∑ k ∈ I, magProjNormSq M k n) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' : n < N := Finset.mem_range.mp hn
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (ha_pos n hn'))
          obtain ⟨hs_in, hle_in⟩ := hin_bd n hn'
          have hfin_le : (∑ m ∈ Finset.Ico N M_cut, (inPart n m) ^ 2) ≤
              ∑' m : ℕ, if N ≤ m then (inPart n m) ^ 2 else 0 := by
            have h1 : (∑ m ∈ Finset.Ico N M_cut, (inPart n m) ^ 2) =
                ∑ m ∈ Finset.Ico N M_cut, (if N ≤ m then (inPart n m) ^ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro m hm
              simp [(Finset.mem_Ico.mp hm).1]
            rw [h1]
            exact Summable.sum_le_tsum (Finset.Ico N M_cut) (fun m _ => by
              split_ifs <;> positivity) hs_in
          exact le_trans hfin_le hle_in
        have hpart_out : (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut, b m * (outPart n m) ^ 2) ≤
            ∑ m ∈ Finset.Ico N M_cut, b m * ∑ k ∈ I, magProjNormSq M k m := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro m hm
          have hm' : N ≤ m := (Finset.mem_Ico.mp hm).1
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hout_bd m hm') (hb_nn m hm')
        have hsplit_sum :
            (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
              (a n * (inPart n m) ^ 2 + b m * (outPart n m) ^ 2)) =
            (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut, a n * (inPart n m) ^ 2) +
            (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut, b m * (outPart n m) ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
        linarith
      -- Apply weighted Cauchy + `landau_weyl_plancherel`
      have hΔ_ge3 :
          (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
            (a n * b m / (a n + b m)) * magHsSq M n m) ≤ Δ_lhs := by
        refine le_trans ?_ hΔ_ge2
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro m hm
        have hn' : n < N := Finset.mem_range.mp hn
        have hm' : N ≤ m := (Finset.mem_Ico.mp hm).1
        have h1 : magHsSq M n m ≤ (inPart n m + outPart n m) ^ 2 := by
          have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) (hparts_tri n m)
          have hnn : 0 ≤ magHsSq M n m := tsum_nonneg fun _ => sq_nonneg _
          rw [Real.mul_self_sqrt hnn, ← sq] at hsq
          exact hsq
        have hcoeff_nn : 0 ≤ a n * b m / (a n + b m) := by
          have ha' := ha_pos n hn'
          have hb' := hb_nn m hm'
          exact div_nonneg (mul_nonneg (le_of_lt ha') hb') (by linarith)
        exact le_trans (mul_le_mul_of_nonneg_left h1 hcoeff_nn)
          (cauchy_real_weighted (ha_pos n hn') (hb_nn m hm'))
      -- Move the finite double sum inside the Bochner integral via `landau_weyl_plancherel`
      have hrew : (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
            (a n * b m / (a n + b m)) * magHsSq M n m) =
          (B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
            (∫ K : Euc 2, ‖hatInd O K‖ ^ 2 *
              (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
                (a n * b m / (a n + b m)) * landauTransW B n m K)) := by
        have hint_nm : ∀ n m : ℕ, Integrable (fun K : Euc 2 =>
            (a n * b m / (a n + b m)) * (‖hatInd O K‖ ^ 2 * landauTransW B n m K)) := fun n m =>
          (M.landau_weyl_plancherel_indicator hO hB n m).1.const_mul _
        have hstep1 : (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
              (a n * b m / (a n + b m)) * magHsSq M n m) =
            (B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
              (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N M_cut,
                ∫ K : Euc 2, (a n * b m / (a n + b m)) * (‖hatInd O K‖ ^ 2 * landauTransW B n m K)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [show magHsSq M n m = (B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ)) *
              ∫ K : Euc 2, ‖hatInd O K‖ ^ 2 * landauTransW B n m K from
            (M.landau_weyl_plancherel_indicator hO hB n m).2.tsum_eq, integral_const_mul]
          ring
        rw [hstep1]
        congr 1
        have hinner : ∀ n : ℕ,
            (∑ m ∈ Finset.Ico N M_cut,
              ∫ K : Euc 2, (a n * b m / (a n + b m)) * (‖hatInd O K‖ ^ 2 * landauTransW B n m K)) =
            ∫ K : Euc 2, ∑ m ∈ Finset.Ico N M_cut,
              (a n * b m / (a n + b m)) * (‖hatInd O K‖ ^ 2 * landauTransW B n m K) := fun n =>
          (integral_finsetSum (Finset.Ico N M_cut) fun m _ => hint_nm n m).symm
        simp_rw [hinner]
        rw [← integral_finsetSum (Finset.range N) (fun n _ =>
          integrable_finsetSum (Finset.Ico N M_cut) fun m _ => hint_nm n m)]
        congr 1
        ext K
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
      rwa [← hrew]
    -- `Δ_lhs ≥ 0` from `M_cut = N`
    have hΔ_nn : 0 ≤ Δ_lhs := by
      have h0 := hΔ_cutoff N (le_refl N)
      simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_const_zero,
        mul_zero, integral_zero] at h0
      exact h0
    -- Step 2: Monotone convergence via `lintegral_iSup` as `M_cut → ∞`
    set pref : ℝ := (B / (2 * Real.pi)) * (2 * Real.pi) ^ (-(2 : ℝ))
    have hpref_pos : 0 < pref := by positivity
    set G : ℕ → Euc 2 → ℝ := fun k K =>
      ‖hatInd O K‖ ^ 2 *
        (∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N (N + k),
          (a n * b m / (a n + b m)) * landauTransW B n m K)
    have hG_nn : ∀ k K, 0 ≤ G k K := by
      intro k K
      apply mul_nonneg (sq_nonneg _)
      apply Finset.sum_nonneg; intro n hn
      apply Finset.sum_nonneg; intro m hm
      have hn' := Finset.mem_range.mp hn
      have hm' := (Finset.mem_Ico.mp hm).1
      have ha' := ha_pos n hn'
      have hb' := hb_nn m hm'
      exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt ha') hb') (by linarith))
        (landauTransW_nonneg B n m K)
    have hG_int : ∀ k, Integrable (G k) := by
      intro k
      have heq : G k = fun K => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.Ico N (N + k),
          (a n * b m / (a n + b m)) * (‖hatInd O K‖ ^ 2 * landauTransW B n m K) := by
        ext K; dsimp [G]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m _; ring
      rw [heq]
      exact integrable_finsetSum _ fun n _ =>
        integrable_finsetSum _ fun m _ => (M.landau_weyl_plancherel_indicator hO hB n m).1.const_mul _
    have hG_mono : Monotone (fun k K => ENNReal.ofReal (G k K)) := by
      intro k₁ k₂ hk K
      apply ENNReal.ofReal_le_ofReal
      dsimp [G]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum; intro n hn
      have hn' := Finset.mem_range.mp hn
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.add_le_add_left hk N))
      intro m hm _
      have hm' := (Finset.mem_Ico.mp hm).1
      have ha' := ha_pos n hn'
      have hb' := hb_nn m hm'
      exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt ha') hb') (by linarith))
        (landauTransW_nonneg B n m K)
    have hsup_le : (∫⁻ K : Euc 2, ⨆ k : ℕ, ENNReal.ofReal (G k K)) ≤
        ENNReal.ofReal (Δ_lhs / pref) := by
      rw [lintegral_iSup' (fun k => (hG_int k).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun K k₁ k₂ hk => hG_mono hk K)]
      refine iSup_le fun k => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (hG_int k) (ae_of_all _ (hG_nn k))]
      apply ENNReal.ofReal_le_ofReal
      rw [le_div_iff₀' hpref_pos]
      exact hΔ_cutoff (N + k) (Nat.le_add_right N k)
    -- Step 3: Pointwise Chebyshev bound on `A = {K | √(32 Λ) < ‖K‖}`
    set R : ℝ := Real.sqrt (32 * Λ)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
    set A : Set (Euc 2) := {K : Euc 2 | R < ‖K‖}
    have hpt_cheb : ∀ K ∈ A,
        ENNReal.ofReal (((7 / 16 : ℝ) * S) * ‖hatInd O K‖ ^ 2) ≤
          ⨆ k : ℕ, ENNReal.ofReal (G k K) := by
      intro K hK
      -- Show `G k K → ‖hatInd O K‖² * ∑_{n<N} ∑'_{m≥N} ... ≥ ((7/16) S) ‖hatInd O K‖²`
      have hterm_tendsto : ∀ n ∈ Finset.range N,
          Tendsto (fun k : ℕ => ∑ m ∈ Finset.Ico N (N + k),
              (a n * b m / (a n + b m)) * landauTransW B n m K)
            atTop
            (nhds (∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0)) := by
        intro n hn
        have hn' := Finset.mem_range.mp hn
        have hsum_n := (magnetic_chebyshev_bound hB N hN_pos hN_lo hN_hi K hK n hn').1
        have ht1 := hsum_n.hasSum.tendsto_sum_nat
        have ht2 : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range (N + k),
            if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0)
            atTop (nhds (∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0)) :=
          ht1.comp ((tendsto_add_atTop_nat N).congr fun k => add_comm k N)
        refine ht2.congr fun k => ?_
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N k)]
        have hzero : (∑ m ∈ Finset.range N,
            if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0) = 0 := by
          apply Finset.sum_eq_zero; intro m hm
          simp [not_le.mpr (Finset.mem_range.mp hm)]
        rw [hzero, zero_add]
        apply Finset.sum_congr rfl; intro m hm
        simp [(Finset.mem_Ico.mp hm).1]
      have hG_tendsto : Tendsto (fun k : ℕ => G k K) atTop
          (nhds (‖hatInd O K‖ ^ 2 * ∑ n ∈ Finset.range N,
            ∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0)) :=
        (tendsto_finsetSum (Finset.range N) hterm_tendsto).const_mul (‖hatInd O K‖ ^ 2)
      have hlim_ge : ((7 / 16 : ℝ) * S) * ‖hatInd O K‖ ^ 2 ≤
          ‖hatInd O K‖ ^ 2 * ∑ n ∈ Finset.range N,
            ∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0 := by
        rw [mul_comm (((7 / 16 : ℝ) * S))]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro n hn
        exact (magnetic_chebyshev_bound hB N hN_pos hN_lo hN_hi K hK n (Finset.mem_range.mp hn)).2
      have hofReal_tendsto : Tendsto (fun k : ℕ => ENNReal.ofReal (G k K)) atTop
          (nhds (ENNReal.ofReal (‖hatInd O K‖ ^ 2 * ∑ n ∈ Finset.range N,
            ∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hG_tendsto
      have hlim_le_sup : ENNReal.ofReal (‖hatInd O K‖ ^ 2 * ∑ n ∈ Finset.range N,
            ∑' m : ℕ, if N ≤ m then (a n * b m / (a n + b m)) * landauTransW B n m K else 0) ≤
          ⨆ k : ℕ, ENNReal.ofReal (G k K) :=
        le_of_tendsto hofReal_tendsto (Eventually.of_forall fun k => le_iSup (fun k => ENNReal.ofReal (G k K)) k)
      exact le_trans (ENNReal.ofReal_le_ofReal hlim_ge) hlim_le_sup
    -- Step 4: Integrate over `A` and apply Lemma 4.1 (`d = 2`)
    have hlint_chain :
        ENNReal.ofReal (((7 / 16 : ℝ) * S) * ∫ K in A, ‖hatInd O K‖ ^ 2) ≤
          ENNReal.ofReal (Δ_lhs / pref) := by
      calc ENNReal.ofReal (((7 / 16 : ℝ) * S) * ∫ K in A, ‖hatInd O K‖ ^ 2)
          = ENNReal.ofReal (∫ K in A, ((7 / 16 : ℝ) * S) * ‖hatInd O K‖ ^ 2) := by
              rw [integral_const_mul]
        _ ≤ ∫⁻ K in A, ENNReal.ofReal (((7 / 16 : ℝ) * S) * ‖hatInd O K‖ ^ 2) :=
              ofReal_setIntegral_le_setLIntegral (fun K => by positivity)
        _ ≤ ∫⁻ K in A, ⨆ k : ℕ, ENNReal.ofReal (G k K) :=
              setLIntegral_mono' (isOpen_lt continuous_const continuous_norm).measurableSet hpt_cheb
        _ ≤ ∫⁻ K : Euc 2, ⨆ k : ℕ, ENNReal.ofReal (G k K) :=
              setLIntegral_le_lintegral A _
        _ ≤ ENNReal.ofReal (Δ_lhs / pref) := hsup_le
    have hreal_chain : ((7 / 16 : ℝ) * S) * (∫ K in A, ‖hatInd O K‖ ^ 2) ≤ Δ_lhs / pref :=
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg hΔ_nn (le_of_lt hpref_pos))).mp hlint_chain
    have htail_O := htail O hO.1.measurableSet hO.2.1 hO.2.2 R hR_pos
    have hmin_ge : (vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)) ≤
        min (vol O) ((vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / R) := by
      have hsqrt32_ge : (1 : ℝ) ≤ Real.sqrt 32 := by
        have : (1 : ℝ) = Real.sqrt 1 := by simp
        rw [this]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsqrt32_pos : 0 < Real.sqrt 32 := by positivity
      have hterm1 : (vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)) ≤ vol O := by
        calc (vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))
            ≤ (vol O / Real.sqrt 32) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = vol O / Real.sqrt 32 := mul_one _
          _ ≤ vol O := div_le_self (le_of_lt hvol_pos) hsqrt32_ge
      have hterm2 : (vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)) ≤
          (vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / R := by
        have heq_rhs : (vol O / Real.sqrt 32) * (Λ * vol O) ^ (-(1 : ℝ) / 2) =
            (vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / R := by
          have hR_eq : R = Real.sqrt 32 * Λ ^ ((1 : ℝ) / 2) := by
            dsimp [R]
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
            congr 1
            exact Real.sqrt_eq_rpow Λ
          rw [hR_eq]
          have hpow1 : (Λ * vol O) ^ (-(1 : ℝ) / 2) =
              Λ ^ (-(1 : ℝ) / 2) * (vol O) ^ (-(1 : ℝ) / 2) :=
            Real.mul_rpow (le_of_lt hΛ) (le_of_lt hvol_pos)
          have hpow2 : vol O * (vol O) ^ (-(1 : ℝ) / 2) = (vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (vol O)]
            rw [← Real.rpow_add hvol_pos]
            congr 1; norm_num
          have hpow3 : Λ ^ (-(1 : ℝ) / 2) = (Λ ^ ((1 : ℝ) / 2))⁻¹ := by
            rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hΛ)]
          rw [hpow1, hpow3]
          calc vol O / Real.sqrt 32 * ((Λ ^ ((1 : ℝ) / 2))⁻¹ * (vol O) ^ (-(1 : ℝ) / 2))
              = (vol O * (vol O) ^ (-(1 : ℝ) / 2)) / (Real.sqrt 32 * Λ ^ ((1 : ℝ) / 2)) := by
                  field_simp [ne_of_gt hsqrt32_pos, ne_of_gt (Real.rpow_pos_of_pos hΛ ((1 : ℝ) / 2))]
            _ = (vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / (Real.sqrt 32 * Λ ^ ((1 : ℝ) / 2)) := by
                  rw [hpow2]
        calc (vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))
            ≤ (vol O / Real.sqrt 32) * (Λ * vol O) ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = (vol O) ^ (((2 : ℝ) - 1) / (2 : ℝ)) / R := heq_rhs
      exact le_min hterm1 hterm2
    have hΔ_final :
        (B * vol O / (2 * Real.pi)) * S * (c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) ≤ Δ_lhs := by
      have h1 : pref * (((7 / 16 : ℝ) * S) *
          (c₂ * ((vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))))) ≤ Δ_lhs := by
        have hstep := le_trans (mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left hmin_ge (le_of_lt hc₂)) htail_O)
          (by positivity : 0 ≤ (7 / 16 : ℝ) * S)) hreal_chain
        exact (le_div_iff₀' hpref_pos).mp hstep
      have heq : pref * (((7 / 16 : ℝ) * S) *
          (c₂ * ((vol O / Real.sqrt 32) * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))))) =
          (B * vol O / (2 * Real.pi)) * S * (c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) := by
        dsimp [pref, c₁]
        have hpi : (2 * Real.pi) ^ (-(2 : ℝ)) = ((2 * Real.pi) ^ 2)⁻¹ := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
              Real.rpow_natCast]
        rw [hpi]
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
        have hsq_ne : Real.sqrt 32 ≠ 0 := by positivity
        field_simp [hpi_ne, hsq_ne]
      rwa [← heq]
    rw [hLHS_eq, hS_eq]
    dsimp [Δ_lhs] at hΔ_final
    linarith

/-- **Theorem 6.1 (`ac:thm:magnetic`)**: Constant magnetic field Riesz-mean bound in `ℝ²`. -/
theorem thm_6_1_magnetic_proof
    (σ : ℝ) (hσ : 1 ≤ σ)
    (P : DeGiorgiPerimeterData 2 (le_refl 2)) :
    ∃ c_σ : ℝ, 0 < c_σ ∧
      ∀ (O : Set (Euc 2)), IsFiniteVolOpen O →
        ∀ (B Λ : ℝ), 0 < B → 0 < Λ →
          ∀ (M : MagneticLandauData O B),
            Summable (fun k : ℕ => posPart (Λ - M.eig k) ^ σ) ∧
            Summable (fun n : ℕ => posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) ∧
            (∑' k : ℕ, posPart (Λ - M.eig k) ^ σ) ≤
              (B * vol O / (2 * Real.pi)) *
                (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) *
                (1 - c_σ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) := by
  obtain ⟨c₂, hc₂, htail⟩ := lem_4_1_tail 2 (le_refl 2) P
  set c₁ : ℝ := 7 * c₂ / (16 * (2 * Real.pi) ^ 2 * Real.sqrt 32)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁, hc₁, fun O hO B Λ hB hΛ M => ?_⟩
  have hσ_pos : 0 < σ := by linarith
  refine ⟨magnetic_eig_summable M hσ_pos, landau_level_summable hB hσ_pos, ?_⟩
  rcases eq_or_lt_of_le hσ with rfl | hσ_gt
  · simpa [Real.rpow_one] using magnetic_sigma_one hc₂ htail O hO B Λ hB hΛ M
  · -- Aizenman–Lieb lift for `σ > 1`
    have hvol_pos : 0 < vol O := ENNReal.toReal_pos (ne_of_gt hO.2.1) (ne_of_lt hO.2.2)
    -- Finite cutoffs for `k` and `n` valid uniformly for all `μ ∈ [0, Λ]`
    have hevK : ∀ᶠ k in atTop, Λ ≤ M.eig k :=
      M.eig_tendsto.eventually (Filter.eventually_ge_atTop Λ)
    rw [Filter.eventually_atTop] at hevK
    obtain ⟨K0, hK0⟩ := hevK
    set N0 : ℕ := Nat.ceil (max (Λ / B) 0) + 1
    have hN0 : ∀ n : ℕ, N0 ≤ n → Λ ≤ (2 * (n : ℝ) + 1) * B := by
      intro n hn
      have hn_real : Λ / B ≤ (n : ℝ) := by
        have h1 : Λ / B ≤ max (Λ / B) 0 := le_max_left _ _
        have h2 : max (Λ / B) 0 ≤ (Nat.ceil (max (Λ / B) 0) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (max (Λ / B) 0) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (max (Λ / B) 0) ≤ n)
        linarith
      have h1 : Λ ≤ (n : ℝ) * B := (div_le_iff₀ hB).mp hn_real
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    -- Rewrite both `tsum`s at `σ` and at `1` (for any `μ ≤ Λ`) as finite sums
    have htsum_eig : ∀ (s μ : ℝ), 0 < s → μ ≤ Λ →
        (∑' k : ℕ, posPart (μ - M.eig k) ^ s) =
          ∑ k ∈ Finset.range K0, posPart (μ - M.eig k) ^ s := by
      intro s μ hs hμ
      rw [tsum_eq_sum (s := Finset.range K0)]
      intro k hk
      have hge : K0 ≤ k := by rw [Finset.mem_range] at hk; omega
      have hle : μ - M.eig k ≤ 0 := by linarith [hK0 k hge]
      simp [posPart, max_eq_right hle, Real.zero_rpow (ne_of_gt hs)]
    have htsum_landau : ∀ (s μ : ℝ), 0 < s → μ ≤ Λ →
        (∑' n : ℕ, posPart (μ - (2 * (n : ℝ) + 1) * B) ^ s) =
          ∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B) ^ s := by
      intro s μ hs hμ
      rw [tsum_eq_sum (s := Finset.range N0)]
      intro n hn
      have hge : N0 ≤ n := by rw [Finset.mem_range] at hn; omega
      have hle : μ - (2 * (n : ℝ) + 1) * B ≤ 0 := by linarith [hN0 n hge]
      simp [posPart, max_eq_right hle, Real.zero_rpow (ne_of_gt hs)]
    -- Integrability of `(Λ - μ)^{σ - 2} * posPart (μ - lam)` on `[0, Λ]` for any `lam ≥ 0`
    have hint_al : ∀ lam : ℝ,
        IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - lam)) volume 0 Λ := by
      intro lam
      have hpow : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
        have hcomp : IntervalIntegrable (fun t : ℝ => t ^ (σ - 2)) volume 0 Λ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 2)
        have hsub := hcomp.comp_sub_left Λ
        simpa [sub_self, sub_zero] using hsub.symm
      have hcont : ContinuousOn (fun μ : ℝ => posPart (μ - lam)) (Set.uIcc 0 Λ) :=
        ((continuous_id.sub continuous_const).max continuous_const).continuousOn
      exact hpow.mul_continuousOn hcont
    -- Apply `aizenman_lieb_pointwise` to both sides
    have hL_al : (∑' k : ℕ, posPart (Λ - M.eig k) ^ σ) =
        σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ,
          (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range K0, posPart (μ - M.eig k)) := by
      rw [htsum_eig σ Λ hσ_pos (le_refl Λ)]
      have h1 : (∑ k ∈ Finset.range K0, posPart (Λ - M.eig k) ^ σ) =
          σ * (σ - 1) * ∑ k ∈ Finset.range K0,
            ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - M.eig k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        exact aizenman_lieb_pointwise hσ_gt hΛ (le_of_lt (M.eig_pos k))
      rw [h1, ← intervalIntegral.integral_finsetSum (fun k _ => hint_al (M.eig k))]
      congr 1; apply intervalIntegral.integral_congr; intro μ _
      dsimp only; rw [Finset.mul_sum]
    have hR_al : (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) =
        σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ,
          (Λ - μ) ^ (σ - 2) * (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)) := by
      rw [htsum_landau σ Λ hσ_pos (le_refl Λ)]
      have h1 : (∑ n ∈ Finset.range N0, posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) =
          σ * (σ - 1) * ∑ n ∈ Finset.range N0,
            ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - (2 * (n : ℝ) + 1) * B) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        exact aizenman_lieb_pointwise hσ_gt hΛ (by positivity)
      have hsum_int : (∑ n ∈ Finset.range N0,
            ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - (2 * (n : ℝ) + 1) * B)) =
          ∫ μ in (0 : ℝ)..Λ, ∑ n ∈ Finset.range N0,
            (Λ - μ) ^ (σ - 2) * posPart (μ - (2 * (n : ℝ) + 1) * B) :=
        (intervalIntegral.integral_finsetSum (s := Finset.range N0)
          (f := fun n μ => (Λ - μ) ^ (σ - 2) * posPart (μ - (2 * (n : ℝ) + 1) * B))
          (fun n _ => hint_al ((2 * (n : ℝ) + 1) * B))).symm
      rw [h1, hsum_int]
      congr 1; apply intervalIntegral.integral_congr; intro μ _
      dsimp only; rw [Finset.mul_sum]
    rw [hL_al, hR_al]
    set fac : ℝ := (B * vol O / (2 * Real.pi)) * (1 - c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)))
    have hrhs_eq : (B * vol O / (2 * Real.pi)) *
          (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ,
            (Λ - μ) ^ (σ - 2) * (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B))) *
          (1 - c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) =
        σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ,
          fac * ((Λ - μ) ^ (σ - 2) *
            (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B))) := by
      rw [intervalIntegral.integral_const_mul]
      dsimp [fac]; ring
    rw [hrhs_eq]
    apply mul_le_mul_of_nonneg_left _ (by nlinarith)
    have hint_L : IntervalIntegrable (fun μ : ℝ =>
        (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range K0, posPart (μ - M.eig k))) volume 0 Λ := by
      have heq : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range K0, posPart (μ - M.eig k))) =
          ∑ k ∈ Finset.range K0, (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - M.eig k)) := by
        ext μ; simp [Finset.mul_sum]
      rw [heq]
      exact IntervalIntegrable.sum (Finset.range K0) fun k _ => hint_al (M.eig k)
    have hint_R : IntervalIntegrable (fun μ : ℝ =>
        fac * ((Λ - μ) ^ (σ - 2) *
          (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)))) volume 0 Λ := by
      have hbase : IntervalIntegrable (fun μ : ℝ =>
          (Λ - μ) ^ (σ - 2) * (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B))) volume 0 Λ := by
        have heq : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
              (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B))) =
            ∑ n ∈ Finset.range N0,
              (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - (2 * (n : ℝ) + 1) * B)) := by
          ext μ; simp [Finset.mul_sum]
        rw [heq]
        exact IntervalIntegrable.sum (Finset.range N0) fun n _ =>
          hint_al ((2 * (n : ℝ) + 1) * B)
      exact hbase.const_mul fac
    refine intervalIntegral.integral_mono_on_of_le_Ioo (le_of_lt hΛ) hint_L hint_R ?_
    intro μ hμ
    have hμ_pos : 0 < μ := hμ.1
    have hμ_le : μ ≤ Λ := le_of_lt hμ.2
    have h1 := magnetic_sigma_one hc₂ htail O hO B μ hB hμ_pos M
    have h1' : (∑ k ∈ Finset.range K0, posPart (μ - M.eig k)) ≤
        (B * vol O / (2 * Real.pi)) *
          (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)) *
          (1 - c₁ * min 1 ((μ * vol O) ^ (-(1 : ℝ) / 2))) := by
      have hts1 : (∑' k : ℕ, posPart (μ - M.eig k)) =
          ∑ k ∈ Finset.range K0, posPart (μ - M.eig k) := by
        simpa [Real.rpow_one] using htsum_eig 1 μ zero_lt_one hμ_le
      have hts2 : (∑' n : ℕ, posPart (μ - (2 * (n : ℝ) + 1) * B)) =
          ∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B) := by
        simpa [Real.rpow_one] using htsum_landau 1 μ zero_lt_one hμ_le
      rwa [hts1, hts2] at h1
    -- Monotonicity: `(Λ * vol O)^{-1/2} ≤ (μ * vol O)^{-1/2}`
    have hmono_min : min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)) ≤
        min 1 ((μ * vol O) ^ (-(1 : ℝ) / 2)) := by
      apply min_le_min_left 1
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right hμ_le (le_of_lt hvol_pos)) (by norm_num)
    have hfac_mono : 1 - c₁ * min 1 ((μ * vol O) ^ (-(1 : ℝ) / 2)) ≤
        1 - c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2)) := by
      have := mul_le_mul_of_nonneg_left hmono_min (le_of_lt hc₁)
      linarith
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B) :=
      Finset.sum_nonneg fun n _ => le_max_right _ _
    have hstep_μ : (∑ k ∈ Finset.range K0, posPart (μ - M.eig k)) ≤
        fac * (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)) := by
      have h2 := mul_le_mul_of_nonneg_left hfac_mono
        (mul_nonneg (by positivity : 0 ≤ B * vol O / (2 * Real.pi)) hsum_nn)
      have heq : (B * vol O / (2 * Real.pi)) *
            (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)) *
            (1 - c₁ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) =
          fac * (∑ n ∈ Finset.range N0, posPart (μ - (2 * (n : ℝ) + 1) * B)) := by
        dsimp [fac]; ring
      exact le_trans h1' (heq ▸ h2)
    have hpow_nn : 0 ≤ (Λ - μ) ^ (σ - 2) := Real.rpow_nonneg (by linarith) _
    have hmul_μ := mul_le_mul_of_nonneg_left hstep_μ hpow_nn
    linarith

end PolyaSums

end