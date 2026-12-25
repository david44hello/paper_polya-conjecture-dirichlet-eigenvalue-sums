-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 3: The Function `W(k)` (Lemma 3.1)

This module proves Lemma 3.1 of the paper and the basic properties of `W(k)` (eq. (2.9)):
- Radial symmetry, continuity, positivity for `k ≠ 0`, `0 ≤ W(k) ≤ W_∞ = 2 ω_d / (d + 2)`,
  `W(k) ≤ C |k|²` for `|k| ≤ 1`, and `W(k) → W_∞` as `|k| → ∞`.
- Lemma 3.1(a): `W(k) = W_∞ (1 - g(|k|/2))` with Hilbert/principal-value representation
  `g(y) = H(y) / (y H'(0))`.
- Lemma 3.1(b): ODE `y (1 - y²) g'(y) + (1 + (d + 2) y²) g(y) = 1` for `y > 0`.
- Lemma 3.1(c): `W(k) ≥ W_∞ * (τ |k|² / (1 + τ |k|²))` for all `k ∈ ℝ^d`, where `τ = (d + 2) / 12`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal Pointwise

namespace PolyaSums

/-! ### Elementary helper lemmas -/

private lemma isOpen_W_domain {d : ℕ} (k : Euc d) :
    IsOpen {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k‖} :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.add continuous_const).norm)

private lemma W_integrand_nonneg {d : ℕ} {p k : Euc d} (hp : ‖p‖ < 1) (hpk : 1 < ‖p + k‖) :
    0 ≤ ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) := by
  have h1 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h2 : 0 < ‖p + k‖ ^ 2 - 1 := by nlinarith [norm_nonneg (p + k)]
  have h3 : 0 < ‖p + k‖ ^ 2 - ‖p‖ ^ 2 := by linarith
  positivity

private lemma W_integrand_le {d : ℕ} {p k : Euc d} (hp : ‖p‖ < 1) (hpk : 1 < ‖p + k‖) :
    ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) ≤ 1 - ‖p‖ ^ 2 := by
  have h1 : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h2 : 0 < ‖p + k‖ ^ 2 - 1 := by nlinarith [norm_nonneg (p + k)]
  have h3 : 0 < ‖p + k‖ ^ 2 - ‖p‖ ^ 2 := by linarith
  rw [div_le_iff₀ h3]
  nlinarith

private lemma unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  unfold unitBallVol
  exact ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos volume ⟨(0 : Euc d), Metric.mem_ball_self zero_lt_one⟩).ne'
    measure_ball_lt_top.ne

private lemma smul_unitBall_eq_ball {d : ℕ} {r : ℝ} (hr : 0 < r) :
    r • Metric.ball (0 : Euc d) 1 = Metric.ball (0 : Euc d) r := by
  ext x
  simp only [Set.mem_smul_set, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    have hr' : 0 < r⁻¹ := inv_pos.mpr hr
    calc r⁻¹ * ‖x‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hx hr'
      _ = 1 := inv_mul_cancel₀ hr.ne'

private lemma volume_ball_eq {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Euc d) r) =
      ENNReal.ofReal r ^ d * volume (Metric.ball (0 : Euc d) 1) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Metric.ball_zero, zero_pow (by omega : d ≠ 0)]
  · rw [← smul_unitBall_eq_ball hr_pos, Measure.addHaar_smul]
    simp [Real.norm_eq_abs, abs_of_pos hr_pos, ENNReal.ofReal_pow hr_pos.le]

private lemma integrableOn_one_sub_norm_sq_ball {d : ℕ} :
    IntegrableOn (fun p : Euc d => 1 - ‖p‖ ^ 2) (Metric.ball (0 : Euc d) 1) volume := by
  have hcont : Continuous (fun p : Euc d => 1 - ‖p‖ ^ 2) :=
    continuous_const.sub (continuous_norm.pow 2)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc d) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma integral_one_sub_norm_sq_ball {d : ℕ} (hd : 2 ≤ d) :
    (∫ p in Metric.ball (0 : Euc d) 1, (1 - ‖p‖ ^ 2)) =
      2 * unitBallVol d / ((d : ℝ) + 2) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : Euc d) 1)]
      fun p : Euc d => 1 - ‖p‖ ^ 2 := by
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right] at hp
    change 0 ≤ 1 - ‖p‖ ^ 2
    nlinarith [norm_nonneg p]
  have hmeas : AEStronglyMeasurable (fun p : Euc d => 1 - ‖p‖ ^ 2)
      (volume.restrict (Metric.ball (0 : Euc d) 1)) :=
    (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  let K : Euc d → ℝ → ℝ≥0∞ := fun p t => if ‖p‖ ^ 2 < t then 1 else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt (((continuous_norm.comp continuous_fst).pow 2).measurable)
        continuous_snd.measurable)
      measurable_const measurable_const
  have hinner_p : ∀ p ∈ Metric.ball (0 : Euc d) 1,
      ENNReal.ofReal (1 - ‖p‖ ^ 2) = ∫⁻ t in Set.Ioo (0 : ℝ) 1, K p t := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right] at hp
    have hind : (fun t : ℝ => K p t) =
        Set.indicator {t : ℝ | ‖p‖ ^ 2 < t} (fun _ => (1 : ℝ≥0∞)) := by
      ext t; simp [K, Set.indicator]
    have hm : MeasurableSet {t : ℝ | ‖p‖ ^ 2 < t} :=
      measurableSet_lt measurable_const measurable_id
    rw [hind, lintegral_indicator hm, Measure.restrict_restrict hm]
    have hset : {t : ℝ | ‖p‖ ^ 2 < t} ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (‖p‖ ^ 2) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt (sq_nonneg ‖p‖) h1, h2⟩
    rw [hset, setLIntegral_const, one_mul, Real.volume_Ioo]
  have h1 : (∫⁻ p in Metric.ball (0 : Euc d) 1, ENNReal.ofReal (1 - ‖p‖ ^ 2)) =
      ∫⁻ p in Metric.ball (0 : Euc d) 1, ∫⁻ t in Set.Ioo (0 : ℝ) 1, K p t :=
    lintegral_congr_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hinner_p)
  rw [h1, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner_t : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ p in Metric.ball (0 : Euc d) 1, K p t) =
        ENNReal.ofReal (t ^ ((d : ℝ) / 2)) * volume (Metric.ball (0 : Euc d) 1) := by
    intro t ht
    have hind : (fun p : Euc d => K p t) =
        Set.indicator {p : Euc d | ‖p‖ ^ 2 < t} (fun _ => (1 : ℝ≥0∞)) := by
      ext p; simp [K, Set.indicator]
    have hm : MeasurableSet {p : Euc d | ‖p‖ ^ 2 < t} :=
      measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    rw [hind, lintegral_indicator hm, Measure.restrict_restrict hm]
    have hset : {p : Euc d | ‖p‖ ^ 2 < t} ∩ Metric.ball (0 : Euc d) 1 =
        Metric.ball (0 : Euc d) (Real.sqrt t) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨hp1, _⟩
        exact Real.lt_sqrt_of_sq_lt hp1
      · intro hp
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
        constructor
        · nlinarith [norm_nonneg p, Real.sqrt_nonneg t]
        · nlinarith [Real.sqrt_nonneg t, ht.2]
    rw [hset, setLIntegral_const, one_mul, volume_ball_eq hd (Real.sqrt_nonneg t)]
    congr 1
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg t), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.1.le]
    congr 2
    ring
  have h2 : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ p in Metric.ball (0 : Euc d) 1, K p t) =
      (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ ((d : ℝ) / 2))) *
        volume (Metric.ball (0 : Euc d) 1) := by
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hinner_t)]
    exact lintegral_mul_const' _ _ measure_ball_lt_top.ne
  rw [h2, ENNReal.toReal_mul]
  have hpow_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ => t ^ ((d : ℝ) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => Real.rpow_nonneg ht.1.le _
  have hpow_cont : Continuous (fun t : ℝ => t ^ ((d : ℝ) / 2)) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have hpow_int : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ ((d : ℝ) / 2))).toReal =
      2 / ((d : ℝ) + 2) := by
    rw [← integral_eq_lintegral_of_nonneg_ae hpow_nonneg hpow_cont.aestronglyMeasurable,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 + 1 := by positivity
    have hftc : (∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2)) =
        (1 : ℝ) ^ ((d : ℝ) / 2 + 1) / ((d : ℝ) / 2 + 1) -
          (0 : ℝ) ^ ((d : ℝ) / 2 + 1) / ((d : ℝ) / 2 + 1) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun t : ℝ => t ^ ((d : ℝ) / 2 + 1) / ((d : ℝ) / 2 + 1)) zero_le_one
      · exact ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).div_const _).continuousOn
      · intro t ht
        have hder := (Real.hasDerivAt_rpow_const (x := t) (p := (d : ℝ) / 2 + 1)
          (Or.inl ht.1.ne')).div_const ((d : ℝ) / 2 + 1)
        convert hder using 1
        have hsub : (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 := by ring
        rw [hsub, mul_div_cancel_left₀ _ hd_pos.ne']
      · exact hpow_cont.intervalIntegrable 0 1
    rw [hftc, Real.one_rpow, Real.zero_rpow hd_pos.ne']
    have hne2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd_pos.ne', hne2]
    ring
  rw [hpow_int]
  unfold unitBallVol
  ring

private def W_ext {d : ℕ} (k p : Euc d) : ℝ :=
  if 1 < ‖p + k‖ then
    ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)
  else 0

private lemma W_ext_eq_max {d : ℕ} {p : Euc d} (hp : ‖p‖ < 1) (k : Euc d) :
    W_ext k p =
      ((1 - ‖p‖ ^ 2) * max (‖p + k‖ ^ 2 - 1) 0) / (max (‖p + k‖ ^ 2) 1 - ‖p‖ ^ 2) := by
  unfold W_ext
  split_ifs with h
  · have h1 : 1 < ‖p + k‖ ^ 2 := by nlinarith [norm_nonneg (p + k)]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ ‖p + k‖ ^ 2 - 1),
      max_eq_left (by linarith : (1 : ℝ) ≤ ‖p + k‖ ^ 2)]
  · push_neg at h
    have h1 : ‖p + k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p + k)]
    rw [max_eq_right (by linarith : ‖p + k‖ ^ 2 - 1 ≤ 0)]
    simp

private lemma W_ext_continuous_in_k {d : ℕ} {p : Euc d} (hp : ‖p‖ < 1) :
    Continuous (fun k : Euc d => W_ext k p) := by
  have heq : (fun k : Euc d => W_ext k p) =
      fun k => ((1 - ‖p‖ ^ 2) * max (‖p + k‖ ^ 2 - 1) 0) / (max (‖p + k‖ ^ 2) 1 - ‖p‖ ^ 2) :=
    funext (W_ext_eq_max hp)
  rw [heq]
  have hnorm_sq : Continuous (fun k : Euc d => ‖p + k‖ ^ 2) :=
    ((continuous_const.add continuous_id).norm).pow 2
  refine Continuous.div ?_ ?_ ?_
  · exact continuous_const.mul ((hnorm_sq.sub continuous_const).max continuous_const)
  · exact (hnorm_sq.max continuous_const).sub continuous_const
  · intro k
    have h1 : 1 ≤ max (‖p + k‖ ^ 2) 1 := le_max_right _ _
    have h2 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
    linarith

private lemma W_ext_measurable {d : ℕ} (k : Euc d) :
    Measurable (fun p : Euc d => W_ext k p) := by
  unfold W_ext
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (isOpen_lt continuous_const (continuous_id.add continuous_const).norm).measurableSet
  · have hm1 : Measurable (fun p : Euc d => ‖p‖ ^ 2) := (continuous_norm.pow 2).measurable
    have hm2 : Measurable (fun p : Euc d => ‖p + k‖ ^ 2) :=
      (((continuous_id.add continuous_const).norm).pow 2).measurable
    exact ((measurable_const.sub hm1).mul (hm2.sub measurable_const)).div (hm2.sub hm1)

private lemma W_func_eq_integral_W_ext {d : ℕ} (k : Euc d) :
    W_func k = ∫ p in Metric.ball (0 : Euc d) 1, W_ext k p := by
  unfold W_func W_ext
  have hm : MeasurableSet {p : Euc d | 1 < ‖p + k‖} :=
    (isOpen_lt continuous_const (continuous_id.add continuous_const).norm).measurableSet
  have hind : (fun p : Euc d =>
      if 1 < ‖p + k‖ then ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) else 0) =
      Set.indicator {p : Euc d | 1 < ‖p + k‖}
        (fun p => ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)) := by
    ext p
    simp [Set.indicator]
  have hset : Metric.ball (0 : Euc d) 1 ∩ {p : Euc d | 1 < ‖p + k‖} =
      {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k‖} := by
    ext p
    simp [Metric.mem_ball, dist_zero_right]
  rw [hind, setIntegral_indicator hm, hset]

private lemma one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
    have hpow1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-! ### Basic properties of `W_func` -/

/-- `W_func k` depends only on `‖k‖` (rotation invariance). -/
theorem W_func_eq_of_norm_eq {d : ℕ} (hd : 2 ≤ d) {k₁ k₂ : Euc d} (h : ‖k₁‖ = ‖k₂‖) :
    W_func k₁ = W_func k₂ := by
  by_cases hkk : k₁ = k₂
  · subst hkk; rfl
  · set v : Euc d := k₁ - k₂
    have hv : v ≠ 0 := sub_ne_zero.mpr hkk
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    let R : Euc d →ₗ[ℝ] Euc d :=
      { toFun := fun x => x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v
        map_add' := fun x y => by
          rw [inner_add_right]
          have hsc : 2 * (inner ℝ v x + inner ℝ v y) / ‖v‖ ^ 2 =
              2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * inner ℝ v y / ‖v‖ ^ 2 := by ring
          rw [hsc, add_smul]
          abel
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, real_inner_smul_right]
          have hsc : 2 * (c * inner ℝ v x) / ‖v‖ ^ 2 = c * (2 * inner ℝ v x / ‖v‖ ^ 2) := by ring
          rw [hsc, mul_smul]
          exact (smul_sub c x _).symm }
    have hR_inv : ∀ x, R (R x) = x := fun x => by
      change (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v) -
        (2 * inner ℝ v (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v) / ‖v‖ ^ 2) • v = x
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hsc : 2 * (inner ℝ v x - 2 * inner ℝ v x / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ v x / ‖v‖ ^ 2) := by
        field_simp [hv_sq.ne']
        ring
      rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hR_norm : ∀ x, ‖R x‖ = ‖x‖ := fun x => by
      have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        change inner ℝ (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v)
          (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v) = inner ℝ x x
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm x v]
        field_simp [hv_sq.ne']
        ring
      nlinarith [norm_nonneg (R x), norm_nonneg x]
    have hR_k₁ : R k₁ = k₂ := by
      change k₁ - (2 * inner ℝ v k₁ / ‖v‖ ^ 2) • v = k₂
      have hv_inner : 2 * inner ℝ v k₁ = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change 2 * inner ℝ (k₁ - k₂) k₁ = inner ℝ (k₁ - k₂) (k₁ - k₂)
        rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm k₂ k₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
        ring
      rw [hv_inner, div_self hv_sq.ne', one_smul]
      exact sub_sub_cancel k₁ k₂
    have hR_comp : R.comp R = LinearMap.id := LinearMap.ext hR_inv
    have hR_det : |R.det| = 1 := by
      have h1 : R.det * R.det = 1 := by
        rw [← LinearMap.det_comp, hR_comp, LinearMap.det_id]
      nlinarith [sq_abs R.det, abs_nonneg R.det]
    have hinner_cont : Continuous (fun x : Euc d => inner ℝ v x) :=
      continuous_const.inner continuous_id
    have hR_cont : Continuous (fun x : Euc d => R x) :=
      continuous_id.sub (((continuous_const.mul hinner_cont).div_const _).smul continuous_const)
    let e : Euc d ≃ₜ Euc d :=
      { toFun := R
        invFun := R
        left_inv := hR_inv
        right_inv := hR_inv
        continuous_toFun := hR_cont
        continuous_invFun := hR_cont }
    have hmp : MeasurePreserving e volume volume := by
      refine ⟨e.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.continuous.measurable hs]
      have hpre : e ⁻¹' s = R '' s := by
        ext x
        constructor
        · intro hx
          exact ⟨R x, hx, hR_inv x⟩
        · rintro ⟨y, hy, rfl⟩
          change R (R y) ∈ s
          rw [hR_inv]
          exact hy
      rw [hpre, Measure.addHaar_image_linearMap volume R s, hR_det, ENNReal.ofReal_one, one_mul]
    unfold W_func
    let s₂ : Set (Euc d) := {q | ‖q‖ < 1 ∧ 1 < ‖q + k₂‖}
    let g : Euc d → ℝ := fun q =>
      ((1 - ‖q‖ ^ 2) * (‖q + k₂‖ ^ 2 - 1)) / (‖q + k₂‖ ^ 2 - ‖q‖ ^ 2)
    have hstep := hmp.setIntegral_preimage_emb e.measurableEmbedding g s₂
    have hpre_s : e ⁻¹' s₂ = {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k₁‖} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_setOf_eq, s₂]
      change ‖R p‖ < 1 ∧ 1 < ‖R p + k₂‖ ↔ ‖p‖ < 1 ∧ 1 < ‖p + k₁‖
      rw [← hR_k₁, ← R.map_add, hR_norm, hR_norm]
    have hfun : ∀ p, g (e p) =
        ((1 - ‖p‖ ^ 2) * (‖p + k₁‖ ^ 2 - 1)) / (‖p + k₁‖ ^ 2 - ‖p‖ ^ 2) := fun p => by
      change ((1 - ‖R p‖ ^ 2) * (‖R p + k₂‖ ^ 2 - 1)) / (‖R p + k₂‖ ^ 2 - ‖R p‖ ^ 2) = _
      rw [← hR_k₁, ← R.map_add, hR_norm, hR_norm]
    rw [hpre_s] at hstep
    simpa only [hfun] using hstep

/-- `W_func k` is nonnegative and bounded by `W_∞ = 2 ω_d / (d + 2)`. -/
theorem W_func_nonneg {d : ℕ} (k : Euc d) : 0 ≤ W_func k := by
  unfold W_func
  exact setIntegral_nonneg (isOpen_W_domain k).measurableSet fun p hp =>
    W_integrand_nonneg hp.1 hp.2

theorem W_func_le_Winf {d : ℕ} (hd : 2 ≤ d) (k : Euc d) :
    W_func k ≤ 2 * unitBallVol d / ((d : ℝ) + 2) := by
  rw [← integral_one_sub_norm_sq_ball hd, W_func_eq_integral_W_ext]
  have hint_ext : IntegrableOn (fun p : Euc d => W_ext k p) (Metric.ball (0 : Euc d) 1) volume := by
    refine integrableOn_one_sub_norm_sq_ball.mono' (W_ext_measurable k).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right] at hp
    unfold W_ext
    split_ifs with h
    · rw [Real.norm_of_nonneg (W_integrand_nonneg hp h)]
      exact W_integrand_le hp h
    · simp only [norm_zero]
      nlinarith [norm_nonneg p]
  refine setIntegral_mono_on hint_ext integrableOn_one_sub_norm_sq_ball
    Metric.isOpen_ball.measurableSet fun p hp => ?_
  rw [Metric.mem_ball, dist_zero_right] at hp
  unfold W_ext
  split_ifs with h
  · exact W_integrand_le hp h
  · nlinarith [norm_nonneg p]

/-- `W_func` is continuous on `ℝ^d`. -/
theorem W_func_continuous (d : ℕ) (hd : 2 ≤ d) :
    Continuous (W_func (d := d)) := by
  have heq : (W_func (d := d)) = fun k => ∫ p in Metric.ball (0 : Euc d) 1, W_ext k p :=
    funext W_func_eq_integral_W_ext
  rw [heq]
  refine continuous_of_dominated (bound := fun p : Euc d => 1 - ‖p‖ ^ 2) ?_ ?_ ?_ ?_
  · intro k
    exact (W_ext_measurable k).aestronglyMeasurable
  · intro k
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right] at hp
    unfold W_ext
    split_ifs with h
    · rw [Real.norm_of_nonneg (W_integrand_nonneg hp h)]
      exact W_integrand_le hp h
    · simp only [norm_zero]
      nlinarith [norm_nonneg p]
  · exact integrableOn_one_sub_norm_sq_ball
  · refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right] at hp
    exact W_ext_continuous_in_k hp

/-- Eq. (2.12) small-`k` bound: `W(k) ≤ C ‖k‖²` for `‖k‖ ≤ 1`. -/
theorem W_func_small_k_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Euc d, ‖k‖ ≤ 1 → W_func k ≤ C * ‖k‖ ^ 2 := by
  refine ⟨2 * (d : ℝ) * unitBallVol d, ?_, ?_⟩
  · have hpos := unitBallVol_pos d
    have hd_pos : (0 : ℝ) < d := by positivity
    positivity
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have hempty : {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + 0‖} = ∅ := by
        ext p; simp only [add_zero, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      unfold W_func
      rw [hempty, setIntegral_empty]
      simp
    · have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      set s : Set (Euc d) := {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k‖}
      have hs_sub_ball : s ⊆ Metric.ball (0 : Euc d) 1 := fun p hp => by
        rw [Metric.mem_ball, dist_zero_right]; exact hp.1
      have hs_sub_shell : s ⊆ Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖) := by
        intro p hp
        refine ⟨hs_sub_ball hp, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, not_lt]
        have htri : ‖p + k‖ ≤ ‖p‖ + ‖k‖ := norm_add_le p k
        linarith [hp.2]
      have hint_s : IntegrableOn
          (fun p : Euc d => ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2))
          s volume := by
        have hmeas_s : AEStronglyMeasurable
            (fun p : Euc d => ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2))
            (volume.restrict s) := by
          have hm1 : Measurable (fun p : Euc d => ‖p‖ ^ 2) := (continuous_norm.pow 2).measurable
          have hm2 : Measurable (fun p : Euc d => ‖p + k‖ ^ 2) :=
            (((continuous_id.add continuous_const).norm).pow 2).measurable
          exact (((measurable_const.sub hm1).mul (hm2.sub measurable_const)).div
            (hm2.sub hm1)).aestronglyMeasurable
        refine (integrableOn_one_sub_norm_sq_ball.mono_set hs_sub_ball).mono' hmeas_s ?_
        refine ae_restrict_of_forall_mem (isOpen_W_domain k).measurableSet fun p hp => ?_
        rw [Real.norm_of_nonneg (W_integrand_nonneg hp.1 hp.2)]
        exact W_integrand_le hp.1 hp.2
      have hconst_int : IntegrableOn (fun _ : Euc d => 2 * ‖k‖) s volume :=
        (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : Euc d) 1)).mono_set
          (hs_sub_ball.trans Metric.ball_subset_closedBall)
      have hstep1 : W_func k ≤ (volume s).toReal * (2 * ‖k‖) := by
        unfold W_func
        have hle : (∫ p in s, ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)) ≤
            ∫ _ in s, (2 * ‖k‖) := by
          refine setIntegral_mono_on hint_s hconst_int (isOpen_W_domain k).measurableSet fun p hp => ?_
          have h1 : ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) ≤ 1 - ‖p‖ ^ 2 :=
            W_integrand_le hp.1 hp.2
          have htri : ‖p + k‖ ≤ ‖p‖ + ‖k‖ := norm_add_le p k
          have h2 : 1 - ‖p‖ < ‖k‖ := by linarith [hp.2]
          nlinarith [norm_nonneg p, hp.1]
        simpa only [setIntegral_const, smul_eq_mul, Measure.real] using hle
      have hball_sub : Metric.ball (0 : Euc d) (1 - ‖k‖) ⊆ Metric.ball (0 : Euc d) 1 :=
        Metric.ball_subset_ball (by linarith)
      have hvol_shell :
          (volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖))).toReal =
            unitBallVol d * (1 - (1 - ‖k‖) ^ d) := by
        have hunion :
            (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) ∪
              Metric.ball (0 : Euc d) (1 - ‖k‖) = Metric.ball (0 : Euc d) 1 :=
          Set.diff_union_of_subset hball_sub
        have hmeas_eq :
            volume ((Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) ∪
              Metric.ball (0 : Euc d) (1 - ‖k‖)) =
            volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) +
            volume (Metric.ball (0 : Euc d) (1 - ‖k‖)) :=
          measure_union disjoint_sdiff_self_left Metric.isOpen_ball.measurableSet
        rw [hunion] at hmeas_eq
        have hfin1 : volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono Set.diff_subset) measure_ball_lt_top).ne
        have hfin2 : volume (Metric.ball (0 : Euc d) (1 - ‖k‖)) ≠ ⊤ :=
          measure_ball_lt_top.ne
        have htoReal : (volume (Metric.ball (0 : Euc d) 1)).toReal =
            (volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖))).toReal +
            (volume (Metric.ball (0 : Euc d) (1 - ‖k‖))).toReal := by
          rw [hmeas_eq, ENNReal.toReal_add hfin1 hfin2]
        have hinner : (volume (Metric.ball (0 : Euc d) (1 - ‖k‖))).toReal =
            (1 - ‖k‖) ^ d * unitBallVol d := by
          rw [volume_ball_eq hd (by linarith), ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal (by linarith)]
          rfl
        unfold unitBallVol at hinner ⊢
        linarith
      have hvol_s : (volume s).toReal ≤ unitBallVol d * ((d : ℝ) * ‖k‖) := by
        have hmono : volume s ≤
            volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) :=
          measure_mono hs_sub_shell
        have hfin : volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖)) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono Set.diff_subset) measure_ball_lt_top).ne
        calc (volume s).toReal
            ≤ (volume (Metric.ball (0 : Euc d) 1 \ Metric.ball (0 : Euc d) (1 - ‖k‖))).toReal :=
              ENNReal.toReal_mono hfin hmono
          _ = unitBallVol d * (1 - (1 - ‖k‖) ^ d) := hvol_shell
          _ ≤ unitBallVol d * ((d : ℝ) * ‖k‖) :=
              mul_le_mul_of_nonneg_left (one_sub_one_sub_pow_le hk_pos.le hk d)
                (unitBallVol_pos d).le
      calc W_func k ≤ (volume s).toReal * (2 * ‖k‖) := hstep1
        _ ≤ (unitBallVol d * ((d : ℝ) * ‖k‖)) * (2 * ‖k‖) :=
            mul_le_mul_of_nonneg_right hvol_s (by positivity)
        _ = 2 * (d : ℝ) * unitBallVol d * ‖k‖ ^ 2 := by ring

/-! ### Lemma 3.1: Hilbert/ODE representation and lower bound -/

private def phiW (d : ℕ) (x : ℝ) : ℝ :=
  (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 3) / 2)

private def phiW' (d : ℕ) (x : ℝ) : ℝ :=
  -((d : ℝ) + 3) * x * (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2)

private def phiW'' (d : ℕ) (x : ℝ) : ℝ :=
  -((d : ℝ) + 3) * (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2) +
    ((d : ℝ) + 3) * ((d : ℝ) + 1) * x ^ 2 * (max (1 - x ^ 2) 0) ^ (((d : ℝ) - 1) / 2)

private def HW (d : ℕ) (y : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (phiW d (s - y) - phiW d (s + y)) / s

private def IphiW (d : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, phiW d x

private def H0W (d : ℕ) : ℝ :=
  ((d : ℝ) + 4) * IphiW d

private def gW (d : ℕ) (y : ℝ) : ℝ :=
  HW d y / (y * H0W d)

private lemma phiW_even (d : ℕ) (x : ℝ) : phiW d (-x) = phiW d x := by
  unfold phiW; rw [neg_sq]

private lemma phiW'_odd (d : ℕ) (x : ℝ) : phiW' d (-x) = -phiW' d x := by
  unfold phiW'; rw [neg_sq]; ring

private lemma phiW_nonneg (d : ℕ) (x : ℝ) : 0 ≤ phiW d x :=
  Real.rpow_nonneg (le_max_right _ _) _

private lemma phiW_eq_zero_of_abs_ge_one (d : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    phiW d x = 0 := by
  unfold phiW
  have h1 : 1 - x ^ 2 ≤ 0 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  rw [max_eq_right h1, Real.zero_rpow (by positivity)]

private lemma phiW'_eq_zero_of_abs_ge_one (d : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    phiW' d x = 0 := by
  unfold phiW'
  have h1 : 1 - x ^ 2 ≤ 0 := by
    have := sq_abs x; nlinarith [abs_nonneg x]
  rw [max_eq_right h1, Real.zero_rpow (by positivity), mul_zero]

private lemma continuous_phiW (d : ℕ) : Continuous (phiW d) := by
  unfold phiW
  exact ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
    fun _ => Or.inr (by positivity)

private lemma continuous_phiW' (d : ℕ) : Continuous (phiW' d) := by
  unfold phiW'
  exact (continuous_const.mul continuous_id).mul
    (((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
      fun _ => Or.inr (by positivity))

private lemma hasDerivAt_posPart_one_sub_sq_rpow {α : ℝ} (hα : 1 < α) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (1 - t ^ 2) 0) ^ α)
      (-2 * α * x * (max (1 - x ^ 2) 0) ^ (α - 1)) x := by
  rcases lt_trichotomy |x| 1 with hlt | habs | hgt
  · have hpos : 0 < 1 - x ^ 2 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    have hev : (fun t : ℝ => (max (1 - t ^ 2) 0) ^ α) =ᶠ[𝓝 x]
        fun t : ℝ => (1 - t ^ 2) ^ α := by
      have hopen : IsOpen {t : ℝ | 0 < 1 - t ^ 2} :=
        isOpen_lt continuous_const (continuous_const.sub (continuous_id.pow 2))
      filter_upwards [hopen.mem_nhds hpos] with t ht
      rw [max_eq_left (le_of_lt ht)]
    have hbase : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
      have h1 := (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
      convert h1 using 1
      ring
    have hder := (hbase.rpow_const (p := α) (Or.inl hpos.ne')).congr_of_eventuallyEq hev
    convert hder using 1
    rw [max_eq_left hpos.le]
    ring
  · have hx_sq : x ^ 2 = 1 := by
      have := sq_abs x; rw [habs] at this; linarith
    have hderiv0 : -2 * α * x * (max (1 - x ^ 2) 0) ^ (α - 1) = 0 := by
      rw [hx_sq, sub_self, max_self, Real.zero_rpow (by linarith), mul_zero]
    rw [hderiv0, hasDerivAt_iff_tendsto_slope_zero]
    have hball : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        ‖t⁻¹ • ((max (1 - (x + t) ^ 2) 0) ^ α - (max (1 - x ^ 2) 0) ^ α)‖ ≤
          3 ^ α * |t| ^ (α - 1) := by
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht hne
      have ht_ne : t ≠ 0 := hne
      have ht_abs : |t| < 1 := abs_lt.mpr ht
      have hx_eq0 : (max (1 - x ^ 2) 0) ^ α = 0 := by
        rw [hx_sq, sub_self, max_self, Real.zero_rpow (by linarith)]
      rw [hx_eq0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      have hmax_le : max (1 - (x + t) ^ 2) 0 ≤ 3 * |t| := by
        refine max_le ?_ (by positivity)
        have h1 : 1 - (x + t) ^ 2 = t * (-2 * x - t) := by nlinarith [hx_sq]
        have h2 : |1 - (x + t) ^ 2| ≤ 3 * |t| := by
          rw [h1, abs_mul]
          have h3 : |-2 * x - t| ≤ 3 := by
            calc |-2 * x - t| = |-(2 * x + t)| := by ring_nf
              _ = |2 * x + t| := abs_neg _
              _ ≤ |2 * x| + |t| := abs_add_le _ _
              _ = 2 * |x| + |t| := by rw [abs_mul, abs_of_pos two_pos]
              _ ≤ 3 := by linarith
          nlinarith [abs_nonneg t]
        exact (le_abs_self _).trans h2
      have hrpow_le : (max (1 - (x + t) ^ 2) 0) ^ α ≤ (3 * |t|) ^ α :=
        Real.rpow_le_rpow (le_max_right _ _) hmax_le (by linarith)
      have h3t : (3 * |t|) ^ α = 3 ^ α * |t| ^ α :=
        Real.mul_rpow (by norm_num) (abs_nonneg t)
      have htabs_pos : 0 < |t| := abs_pos.mpr ht_ne
      calc |t|⁻¹ * (max (1 - (x + t) ^ 2) 0) ^ α
          ≤ |t|⁻¹ * (3 ^ α * |t| ^ α) := by
            rw [← h3t]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = 3 ^ α * (|t| ^ α / |t|) := by ring
        _ = 3 ^ α * |t| ^ (α - 1) := by
            rw [← Real.rpow_sub_one htabs_pos.ne' α]
    have htend : Tendsto (fun t : ℝ => (3 : ℝ) ^ α * |t| ^ (α - 1))
        (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => (3 : ℝ) ^ α * |t| ^ (α - 1)) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith))
      have h0 := hcont.tendsto (0 : ℝ)
      simp only [abs_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0), mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hev htend
  · have hneg : 1 - x ^ 2 < 0 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    have hev : (fun t : ℝ => (max (1 - t ^ 2) 0) ^ α) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {t : ℝ | 1 - t ^ 2 < 0} :=
        isOpen_lt (continuous_const.sub (continuous_id.pow 2)) continuous_const
      filter_upwards [hopen.mem_nhds hneg] with t ht
      rw [max_eq_right (le_of_lt ht), Real.zero_rpow (by linarith)]
    have hderiv0 : -2 * α * x * (max (1 - x ^ 2) 0) ^ (α - 1) = 0 := by
      rw [max_eq_right hneg.le, Real.zero_rpow (by linarith), mul_zero]
    rw [hderiv0]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_phiW (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    HasDerivAt (phiW d) (phiW' d x) x := by
  unfold phiW phiW'
  have hα : (1 : ℝ) < ((d : ℝ) + 3) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h := hasDerivAt_posPart_one_sub_sq_rpow hα x
  convert h using 1
  have hexp : ((d : ℝ) + 3) / 2 - 1 = ((d : ℝ) + 1) / 2 := by ring
  rw [hexp]
  ring

private lemma hasDerivAt_phiW' (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    HasDerivAt (phiW' d) (phiW'' d x) x := by
  unfold phiW' phiW''
  have hα : (1 : ℝ) < ((d : ℝ) + 1) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : HasDerivAt (fun t : ℝ => -((d : ℝ) + 3) * t) (-((d : ℝ) + 3)) x := by
    simpa using (hasDerivAt_id x).const_mul (-((d : ℝ) + 3))
  have h2 := hasDerivAt_posPart_one_sub_sq_rpow hα x
  have h := h1.mul h2
  convert h using 1
  have hexp : ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
  rw [hexp]
  ring

private lemma phiW_ode_identity (d : ℕ) (x : ℝ) :
    (1 - x ^ 2) * phiW' d x = -((d : ℝ) + 3) * x * phiW d x := by
  unfold phiW phiW'
  by_cases h : 0 < 1 - x ^ 2
  · rw [max_eq_left h.le]
    have hexp : ((d : ℝ) + 3) / 2 = ((d : ℝ) + 1) / 2 + 1 := by ring
    rw [hexp, Real.rpow_add_one h.ne']
    ring
  · push_neg at h
    rw [max_eq_right h, Real.zero_rpow (by positivity : ((d : ℝ) + 1) / 2 ≠ 0),
      Real.zero_rpow (by positivity : ((d : ℝ) + 3) / 2 ≠ 0)]
    ring

private lemma abs_phiW'_le (d : ℕ) (x : ℝ) : |phiW' d x| ≤ (d : ℝ) + 3 := by
  by_cases hx : 1 ≤ |x|
  · rw [phiW'_eq_zero_of_abs_ge_one d hx, abs_zero]
    positivity
  · push_neg at hx
    unfold phiW'
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 3),
      abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    have hmax1 : max (1 - x ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg x]) zero_le_one
    have hrpow1 : (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) hmax1 (by positivity)
    have h1 : ((d : ℝ) + 3) * |x| ≤ (d : ℝ) + 3 := by
      nlinarith [abs_nonneg x]
    nlinarith [Real.rpow_nonneg (le_max_right (1 - x ^ 2) 0) (((d : ℝ) + 1) / 2)]

private lemma abs_phiW''_le (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    |phiW'' d x| ≤ ((d : ℝ) + 3) * ((d : ℝ) + 2) := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hx : 1 ≤ |x|
  · unfold phiW''
    have h1 : 1 - x ^ 2 ≤ 0 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    rw [max_eq_right h1, Real.zero_rpow (by positivity : ((d : ℝ) + 1) / 2 ≠ 0),
      Real.zero_rpow (by linarith : ((d : ℝ) - 1) / 2 ≠ 0)]
    simp only [mul_zero, add_zero, abs_zero]
    positivity
  · push_neg at hx
    unfold phiW''
    have hmax1 : max (1 - x ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg x]) zero_le_one
    have hr1 : (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) hmax1 (by positivity)
    have hr2 : (max (1 - x ^ 2) 0) ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
      Real.rpow_le_one (le_max_right _ _) hmax1 (by linarith)
    have hx2 : x ^ 2 ≤ 1 := by
      have := sq_abs x; nlinarith [abs_nonneg x]
    calc |phiW'' d x|
        ≤ |-((d : ℝ) + 3) * (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2)| +
          |((d : ℝ) + 3) * ((d : ℝ) + 1) * x ^ 2 *
            (max (1 - x ^ 2) 0) ^ (((d : ℝ) - 1) / 2)| := abs_add_le _ _
      _ ≤ ((d : ℝ) + 3) + ((d : ℝ) + 3) * ((d : ℝ) + 1) := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 3),
            abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
            abs_mul, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 3),
            abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 1),
            abs_of_nonneg (sq_nonneg x),
            abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
          have ht1 : ((d : ℝ) + 3) * (max (1 - x ^ 2) 0) ^ (((d : ℝ) + 1) / 2) ≤ (d : ℝ) + 3 :=
            by nlinarith
          have ht2 : ((d : ℝ) + 3) * ((d : ℝ) + 1) * x ^ 2 ≤ ((d : ℝ) + 3) * ((d : ℝ) + 1) :=
            mul_le_of_le_one_right (by positivity) hx2
          have ht3 : ((d : ℝ) + 3) * ((d : ℝ) + 1) * x ^ 2 *
              (max (1 - x ^ 2) 0) ^ (((d : ℝ) - 1) / 2) ≤ ((d : ℝ) + 3) * ((d : ℝ) + 1) :=
            (mul_le_of_le_one_right (by positivity) hr2).trans ht2
          linarith
      _ = ((d : ℝ) + 3) * ((d : ℝ) + 2) := by ring

private lemma IphiW_pos (d : ℕ) : 0 < IphiW d := by
  unfold IphiW
  have hint : ∀ a b : ℝ, IntervalIntegrable (phiW d) volume a b := fun a b =>
    (continuous_phiW d).intervalIntegrable a b
  have hsplit : (∫ x in (-1 : ℝ)..1, phiW d x) =
      (∫ x in (-1 : ℝ)..(-(1 / 2)), phiW d x) +
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2), phiW d x) +
      (∫ x in (1 / 2 : ℝ)..1, phiW d x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  have h1 : 0 ≤ ∫ x in (-1 : ℝ)..(-(1 / 2)), phiW d x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => phiW_nonneg d x
  have h3 : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, phiW d x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ => phiW_nonneg d x
  have hc_pos : (0 : ℝ) < ((3 : ℝ) / 4) ^ (((d : ℝ) + 3) / 2) := by positivity
  have h2 : ((3 : ℝ) / 4) ^ (((d : ℝ) + 3) / 2) ≤ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), phiW d x := by
    have hmono := intervalIntegral.integral_mono_on (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      (by norm_num) intervalIntegrable_const (hint _ _) fun x hx => by
        unfold phiW
        have h1x : (3 : ℝ) / 4 ≤ max (1 - x ^ 2) 0 :=
          le_trans (by nlinarith [hx.1, hx.2]) (le_max_left _ _)
        exact Real.rpow_le_rpow (by norm_num) h1x (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  linarith

private lemma H0W_pos (d : ℕ) : 0 < H0W d := by
  unfold H0W
  have := IphiW_pos d
  positivity

private lemma setIntegral_Ioi_eq_intervalIntegral {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hint : IntegrableOn f (Set.Ioc 0 R) volume)
    (hzero : ∀ s, R < s → f s = 0) :
    IntegrableOn f (Set.Ioi 0) volume ∧
      (∫ s in Set.Ioi (0 : ℝ), f s) = ∫ s in (0 : ℝ)..R, f s := by
  have hzero_int : IntegrableOn f (Set.Ioi R) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun
      (fun s hs => (hzero s hs).symm) measurableSet_Ioi
  have hunion : Set.Ioc (0 : ℝ) R ∪ Set.Ioi R = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hR.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) R) (Set.Ioi R) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  refine ⟨?_, ?_⟩
  · rw [← hunion]
    exact hint.union hzero_int
  · rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint hzero_int]
    have h0 : (∫ s in Set.Ioi R, f s) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi fun s hs => hzero s hs).trans (integral_zero ℝ ℝ)
    rw [h0, add_zero, intervalIntegral.integral_of_le hR.le]

private lemma integrableOn_HW_integrand (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => (phiW d (s - y) - phiW d (s + y)) / s) (Set.Ioi 0) volume := by
  set R : ℝ := y + 1
  have hR : 0 < R := by linarith
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) R,
      ‖(phiW d (s - y) - phiW d (s + y)) / s‖ ≤ 2 * ((d : ℝ) + 3) := by
    intro s hs
    have hlt : y - s < y + s := by linarith [hs.1]
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (phiW d) (phiW' d) hlt
      (continuous_phiW d).continuousOn fun t _ => hasDerivAt_phiW d hd t
    have hdiff : phiW d (s - y) - phiW d (s + y) = -(phiW d (y + s) - phiW d (y - s)) := by
      have hev : phiW d (s - y) = phiW d (y - s) := by
        rw [← phiW_even]; ring_nf
      rw [hev]; ring
    have hslope : (phiW d (y + s) - phiW d (y - s)) / (2 * s) = phiW' d c := by
      have : (y + s) - (y - s) = 2 * s := by ring
      rw [← this, ← hc]
    have heq : (phiW d (s - y) - phiW d (s + y)) / s = -2 * phiW' d c := by
      rw [hdiff]
      have hs0 : s ≠ 0 := hs.1.ne'
      have h2s : 2 * s ≠ 0 := by positivity
      have hmul : phiW d (y + s) - phiW d (y - s) = (2 * s) * phiW' d c := by
        rw [← hslope, mul_div_cancel₀ _ h2s]
      rw [hmul]
      field_simp [hs0]
    rw [heq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos two_pos]
    linarith [abs_phiW'_le d c]
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => (phiW d (s - y) - phiW d (s + y)) / s) (volume.restrict (Set.Ioc 0 R)) :=
    (((continuous_phiW d).comp (continuous_id.sub continuous_const)).sub
      ((continuous_phiW d).comp (continuous_id.add continuous_const))).measurable.div
      measurable_id |>.aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun s : ℝ => (phiW d (s - y) - phiW d (s + y)) / s)
      (Set.Ioc 0 R) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => 2 * ((d : ℝ) + 3)) (Set.Ioc 0 R) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
  refine (setIntegral_Ioi_eq_intervalIntegral hR hint_Ioc ?_).1
  intro s hs
  have h1 : 1 ≤ |s - y| := le_trans (by linarith) (le_abs_self _)
  have h2 : 1 ≤ |s + y| := le_trans (by linarith) (le_abs_self _)
  rw [phiW_eq_zero_of_abs_ge_one d h1, phiW_eq_zero_of_abs_ge_one d h2, sub_self, zero_div]

private lemma abs_phiW'_sub_le (d : ℕ) (hd : 2 ≤ d) (u v : ℝ) :
    |phiW' d u - phiW' d v| ≤ ((d : ℝ) + 3) * ((d : ℝ) + 2) * |u - v| := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (phiW' d) (phiW'' d) hlt
      (continuous_phiW' d).continuousOn fun t _ => hasDerivAt_phiW' d hd t
    have hvu : 0 < v - u := sub_pos.mpr hlt
    have hdiff : (v - u) * phiW'' d c = phiW' d v - phiW' d u := by
      rw [hc, mul_div_cancel₀ _ hvu.ne']
    have habs : |phiW' d u - phiW' d v| = |phiW'' d c| * |u - v| := by
      rw [← abs_neg (phiW' d u - phiW' d v), neg_sub, ← hdiff, abs_mul, mul_comm,
        ← abs_neg (v - u), neg_sub]
    rw [habs]
    exact mul_le_mul_of_nonneg_right (abs_phiW''_le d hd c) (abs_nonneg _)
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (phiW' d) (phiW'' d) hgt
      (continuous_phiW' d).continuousOn fun t _ => hasDerivAt_phiW' d hd t
    have huv : 0 < u - v := sub_pos.mpr hgt
    have hdiff : (u - v) * phiW'' d c = phiW' d u - phiW' d v := by
      rw [hc, mul_div_cancel₀ _ huv.ne']
    rw [← hdiff, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_phiW''_le d hd c) (abs_nonneg _)

private lemma abs_HW_deriv_integrand_le (d : ℕ) (hd : 2 ≤ d) (z : ℝ) {s : ℝ} (hs : 0 < s) :
    |(-phiW' d (s - z) - phiW' d (s + z)) / s| ≤ 2 * (((d : ℝ) + 3) * ((d : ℝ) + 2)) := by
  have hlt : z - s < z + s := by linarith
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (phiW' d) (phiW'' d) hlt
    (continuous_phiW' d).continuousOn fun t _ => hasDerivAt_phiW' d hd t
  have hdiff : -phiW' d (s - z) - phiW' d (s + z) = -(phiW' d (z + s) - phiW' d (z - s)) := by
    have hodd : -phiW' d (s - z) = phiW' d (z - s) := by
      rw [← phiW'_odd]; ring_nf
    rw [hodd]; ring
  have hslope : (phiW' d (z + s) - phiW' d (z - s)) / (2 * s) = phiW'' d c := by
    have : (z + s) - (z - s) = 2 * s := by ring
    rw [← this, ← hc]
  have heq : (-phiW' d (s - z) - phiW' d (s + z)) / s = -2 * phiW'' d c := by
    rw [hdiff]
    have hs0 : s ≠ 0 := hs.ne'
    have h2s : 2 * s ≠ 0 := by positivity
    have hmul : phiW' d (z + s) - phiW' d (z - s) = (2 * s) * phiW'' d c := by
      rw [← hslope, mul_div_cancel₀ _ h2s]
    rw [hmul]
    field_simp [hs0]
  rw [heq, abs_mul, abs_neg, abs_of_pos two_pos]
  linarith [abs_phiW''_le d hd c]

private lemma integrableOn_HW_deriv_integrand (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun s : ℝ => (-phiW' d (s - y) - phiW' d (s + y)) / s) (Set.Ioi 0) volume := by
  set R : ℝ := y + 1
  have hR : 0 < R := by linarith
  have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) R,
      ‖(-phiW' d (s - y) - phiW' d (s + y)) / s‖ ≤ 2 * (((d : ℝ) + 3) * ((d : ℝ) + 2)) :=
    fun s hs => by rw [Real.norm_eq_abs]; exact abs_HW_deriv_integrand_le d hd y hs.1
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => (-phiW' d (s - y) - phiW' d (s + y)) / s) (volume.restrict (Set.Ioc 0 R)) :=
    ((((continuous_phiW' d).comp (continuous_id.sub continuous_const)).neg.sub
      ((continuous_phiW' d).comp (continuous_id.add continuous_const))).measurable.div
      measurable_id).aestronglyMeasurable
  have hint_Ioc : IntegrableOn (fun s : ℝ => (-phiW' d (s - y) - phiW' d (s + y)) / s)
      (Set.Ioc 0 R) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => 2 * (((d : ℝ) + 3) * ((d : ℝ) + 2)))
        (Set.Ioc 0 R) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hconst.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc hbound)
  refine (setIntegral_Ioi_eq_intervalIntegral hR hint_Ioc ?_).1
  intro s hs
  have h1 : 1 ≤ |s - y| := le_trans (by linarith) (le_abs_self _)
  have h2 : 1 ≤ |s + y| := le_trans (by linarith) (le_abs_self _)
  rw [phiW'_eq_zero_of_abs_ge_one d h1, phiW'_eq_zero_of_abs_ge_one d h2]
  simp

/-- Differentiation under the integral sign for `HW d`. -/
private lemma hasDerivAt_HW {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (HW d)
      (∫ s in Set.Ioi (0 : ℝ), (-phiW' d (s - y) - phiW' d (s + y)) / s) y := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ((d : ℝ) + 3) * ((d : ℝ) + 2)
  have hM_pos : 0 < M := by positivity
  set R : ℝ := y + 2
  have hR_pos : 0 < R := by linarith
  set δ : ℝ := min (ε / (12 * M)) (R / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδ_le_ε : 4 * M * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (12 * M) := min_le_left _ _
    have h12 : 0 < 12 * M := by positivity
    have h2 : 12 * M * δ ≤ ε := by
      calc 12 * M * δ ≤ 12 * M * (ε / (12 * M)) :=
            mul_le_mul_of_nonneg_left h1 h12.le
        _ = ε := mul_div_cancel₀ ε h12.ne'
    linarith
  set η : ℝ := min (min (y / 2) 1) (ε * δ / (6 * M * R))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) zero_lt_one) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hη_pos),
    self_mem_nhdsWithin] with t ht hne
  have ht_ne : t ≠ 0 := hne
  have ht_abs : |t| < η := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have ht_y2 : |t| < y / 2 := lt_of_lt_of_le ht_abs ((min_le_left _ _).trans (min_le_left _ _))
  have ht_1 : |t| < 1 := lt_of_lt_of_le ht_abs ((min_le_left _ _).trans (min_le_right _ _))
  have ht_ε : |t| < ε * δ / (6 * M * R) := lt_of_lt_of_le ht_abs (min_le_right _ _)
  set z : ℝ := y + t
  have hz_pos : 0 < z := by linarith [(abs_lt.mp ht_y2).1]
  have hz_lt : z < y + 1 := by linarith [(abs_lt.mp ht_1).2]
  let g : ℝ → ℝ → ℝ := fun u s => (phiW d (s - u) - phiW d (s + u)) / s
  let g' : ℝ → ℝ → ℝ := fun u s => (-phiW' d (s - u) - phiW' d (s + u)) / s
  have hint_z : IntegrableOn (g z) (Set.Ioc 0 R) volume :=
    (integrableOn_HW_integrand d hd hz_pos).mono_set Set.Ioc_subset_Ioi_self
  have hint_y : IntegrableOn (g y) (Set.Ioc 0 R) volume :=
    (integrableOn_HW_integrand d hd hy).mono_set Set.Ioc_subset_Ioi_self
  have hint_dy : IntegrableOn (g' y) (Set.Ioc 0 R) volume :=
    (integrableOn_HW_deriv_integrand d hd hy).mono_set Set.Ioc_subset_Ioi_self
  have hHW_z : HW d z = ∫ s in Set.Ioc (0 : ℝ) R, g z s := by
    have h := (setIntegral_Ioi_eq_intervalIntegral hR_pos hint_z fun s hs => by
      have h1 : 1 ≤ |s - z| := le_trans (by linarith) (le_abs_self _)
      have h2 : 1 ≤ |s + z| := le_trans (by linarith) (le_abs_self _)
      dsimp only [g]
      rw [phiW_eq_zero_of_abs_ge_one d h1, phiW_eq_zero_of_abs_ge_one d h2, sub_self, zero_div]).2
    rw [intervalIntegral.integral_of_le hR_pos.le] at h
    exact h
  have hHW_y : HW d y = ∫ s in Set.Ioc (0 : ℝ) R, g y s := by
    have h := (setIntegral_Ioi_eq_intervalIntegral hR_pos hint_y fun s hs => by
      have h1 : 1 ≤ |s - y| := le_trans (by linarith) (le_abs_self _)
      have h2 : 1 ≤ |s + y| := le_trans (by linarith) (le_abs_self _)
      dsimp only [g]
      rw [phiW_eq_zero_of_abs_ge_one d h1, phiW_eq_zero_of_abs_ge_one d h2, sub_self, zero_div]).2
    rw [intervalIntegral.integral_of_le hR_pos.le] at h
    exact h
  have hL_eq : (∫ s in Set.Ioi (0 : ℝ), g' y s) = ∫ s in Set.Ioc (0 : ℝ) R, g' y s := by
    have h := (setIntegral_Ioi_eq_intervalIntegral hR_pos hint_dy fun s hs => by
      have h1 : 1 ≤ |s - y| := le_trans (by linarith) (le_abs_self _)
      have h2 : 1 ≤ |s + y| := le_trans (by linarith) (le_abs_self _)
      dsimp only [g']
      rw [phiW'_eq_zero_of_abs_ge_one d h1, phiW'_eq_zero_of_abs_ge_one d h2]; simp).2
    rw [intervalIntegral.integral_of_le hR_pos.le] at h
    exact h
  let Dfun : ℝ → ℝ := fun s => t⁻¹ * (g z s - g y s) - g' y s
  have hD_int : IntegrableOn Dfun (Set.Ioc 0 R) volume :=
    ((hint_z.sub hint_y).const_mul t⁻¹).sub hint_dy
  have hdiff_eq : t⁻¹ • (HW d z - HW d y) - (∫ s in Set.Ioi (0 : ℝ), g' y s) =
      ∫ s in Set.Ioc (0 : ℝ) R, Dfun s := by
    have hint_sub : IntegrableOn (fun s => t⁻¹ * (g z s - g y s)) (Set.Ioc 0 R) volume :=
      (hint_z.sub hint_y).const_mul t⁻¹
    rw [smul_eq_mul, hHW_z, hHW_y, hL_eq, ← integral_sub hint_z hint_y,
      ← integral_const_mul, ← integral_sub hint_sub hint_dy]
  have hD_mvt : ∀ s : ℝ, 0 < s → ∃ ξ : ℝ, |ξ - y| ≤ |t| ∧ Dfun s = g' ξ s - g' y s := by
    intro s hs
    have hder : ∀ u : ℝ, HasDerivAt (fun v => g v s) (g' u s) u := by
      intro u
      have hd1 : HasDerivAt (fun v => phiW d (s - v)) (-phiW' d (s - u)) u := by
        have hsub : HasDerivAt (fun v => s - v) (-1) u := (hasDerivAt_id u).const_sub s
        have hcomp : HasDerivAt (fun v => phiW d (s - v)) _ u :=
          (hasDerivAt_phiW d hd (s - u)).comp u hsub
        convert hcomp using 1; ring
      have hd2 : HasDerivAt (fun v => phiW d (s + v)) (phiW' d (s + u)) u := by
        have hadd : HasDerivAt (fun v => s + v) 1 u := (hasDerivAt_id u).const_add s
        have hcomp : HasDerivAt (fun v => phiW d (s + v)) _ u :=
          (hasDerivAt_phiW d hd (s + u)).comp u hadd
        convert hcomp using 1; ring
      exact (hd1.sub hd2).div_const s
    have hcont : Continuous (fun v => g v s) :=
      (((continuous_phiW d).comp (continuous_const.sub continuous_id)).sub
        ((continuous_phiW d).comp (continuous_const.add continuous_id))).div_const s
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hlt : z < y := by dsimp only [z]; linarith
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => g v s) (fun v => g' v s) hlt
        hcont.continuousOn fun u _ => hder u
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, abs_of_neg ht_neg]
      · dsimp only [Dfun]
        have hzy : y - z = -t := by dsimp only [z]; ring
        rw [hzy] at hslope
        have h2 : (-t) * g' ξ s = g y s - g z s := by
          rw [hslope, mul_div_cancel₀ _ (neg_ne_zero.mpr ht_ne)]
        have h1 : g z s - g y s = t * g' ξ s := by linarith
        rw [h1, inv_mul_cancel_left₀ ht_ne]
    · have hlt : y < z := by dsimp only [z]; linarith
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => g v s) (fun v => g' v s) hlt
        hcont.continuousOn fun u _ => hder u
      refine ⟨ξ, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, abs_of_pos ht_pos]
      · dsimp only [Dfun]
        have hzy : z - y = t := by dsimp only [z]; ring
        rw [hzy] at hslope
        have h1 : t * g' ξ s = g z s - g y s := by
          rw [hslope, mul_div_cancel₀ _ ht_ne]
        rw [← h1, inv_mul_cancel_left₀ ht_ne]
  have hunion : Set.Ioc (0 : ℝ) δ ∪ Set.Ioc δ R = Set.Ioc 0 R :=
    Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le hδ_lt_R.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioc δ R) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
  have hD_int1 : IntegrableOn Dfun (Set.Ioc 0 δ) volume :=
    hD_int.mono_set (Set.Ioc_subset_Ioc_right hδ_lt_R.le)
  have hD_int2 : IntegrableOn Dfun (Set.Ioc δ R) volume :=
    hD_int.mono_set (Set.Ioc_subset_Ioc_left hδ_pos.le)
  have hbound1 : ‖∫ s in Set.Ioc (0 : ℝ) δ, Dfun s‖ ≤ δ * (4 * M) := by
    have hconst : IntegrableOn (fun _ : ℝ => 4 * M) (Set.Ioc 0 δ) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ‖∫ s in Set.Ioc (0 : ℝ) δ, Dfun s‖
        ≤ ∫ s in Set.Ioc (0 : ℝ) δ, ‖Dfun s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) δ, (4 * M) := by
          refine setIntegral_mono_on hD_int1.norm hconst measurableSet_Ioc fun s hs => ?_
          obtain ⟨ξ, _, hξ⟩ := hD_mvt s hs.1
          rw [hξ, Real.norm_eq_abs]
          have h1 := abs_HW_deriv_integrand_le d hd ξ hs.1
          have h2 := abs_HW_deriv_integrand_le d hd y hs.1
          have htri : |g' ξ s - g' y s| ≤ |g' ξ s| + |g' y s| := by
            rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
          dsimp only [g', M] at h1 h2 htri ⊢
          linarith
      _ = δ * (4 * M) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hδ_pos.le]
  have hbound2 : ‖∫ s in Set.Ioc δ R, Dfun s‖ ≤ (R - δ) * (2 * M * |t| / δ) := by
    have hconst : IntegrableOn (fun _ : ℝ => 2 * M * |t| / δ) (Set.Ioc δ R) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ‖∫ s in Set.Ioc δ R, Dfun s‖
        ≤ ∫ s in Set.Ioc δ R, ‖Dfun s‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc δ R, (2 * M * |t| / δ) := by
          refine setIntegral_mono_on hD_int2.norm hconst measurableSet_Ioc fun s hs => ?_
          have hs_pos : 0 < s := lt_trans hδ_pos hs.1
          obtain ⟨ξ, hξ_le, hξ⟩ := hD_mvt s hs_pos
          rw [hξ, Real.norm_eq_abs]
          have hnum : g' ξ s - g' y s =
              ((phiW' d (s - y) - phiW' d (s - ξ)) + (phiW' d (s + y) - phiW' d (s + ξ))) / s := by
            dsimp only [g']; ring
          rw [hnum, abs_div, abs_of_pos hs_pos]
          have h1 : |phiW' d (s - y) - phiW' d (s - ξ)| ≤ M * |ξ - y| := by
            have := abs_phiW'_sub_le d hd (s - y) (s - ξ)
            have heq : (s - y) - (s - ξ) = ξ - y := by ring
            rwa [heq] at this
          have h2 : |phiW' d (s + y) - phiW' d (s + ξ)| ≤ M * |ξ - y| := by
            have := abs_phiW'_sub_le d hd (s + y) (s + ξ)
            have heq : (s + y) - (s + ξ) = -(ξ - y) := by ring
            rw [heq, abs_neg] at this
            exact this
          have htop : |(phiW' d (s - y) - phiW' d (s - ξ)) +
              (phiW' d (s + y) - phiW' d (s + ξ))| ≤ 2 * M * |t| := by
            calc |(phiW' d (s - y) - phiW' d (s - ξ)) + (phiW' d (s + y) - phiW' d (s + ξ))|
                ≤ |phiW' d (s - y) - phiW' d (s - ξ)| + |phiW' d (s + y) - phiW' d (s + ξ)| :=
                  abs_add_le _ _
              _ ≤ M * |ξ - y| + M * |ξ - y| := by linarith
              _ = 2 * M * |ξ - y| := by ring
              _ ≤ 2 * M * |t| := mul_le_mul_of_nonneg_left hξ_le (by positivity)
          calc |(phiW' d (s - y) - phiW' d (s - ξ)) + (phiW' d (s + y) - phiW' d (s + ξ))| / s
              ≤ (2 * M * |t|) / s := div_le_div_of_nonneg_right htop hs_pos.le
            _ ≤ (2 * M * |t|) / δ := div_le_div_of_nonneg_left (by positivity) hδ_pos hs.1.le
      _ = (R - δ) * (2 * M * |t| / δ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]
  have hbound2' : (R - δ) * (2 * M * |t| / δ) < ε / 3 := by
    have hstep1 : (R - δ) * (2 * M * |t| / δ) ≤ R * (2 * M * |t| / δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : R * (2 * M * |t| / δ) < R * (2 * M * (ε * δ / (6 * M * R)) / δ) := by
      apply mul_lt_mul_of_pos_left _ hR_pos
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht_ε (by positivity)) (inv_pos.mpr hδ_pos)
    have hstep3 : R * (2 * M * (ε * δ / (6 * M * R)) / δ) = ε / 3 := by
      field_simp [hM_pos.ne', hR_pos.ne', hδ_pos.ne']
      ring
    linarith
  rw [dist_eq_norm]
  change ‖t⁻¹ • (HW d z - HW d y) - (∫ s in Set.Ioi (0 : ℝ), g' y s)‖ < ε
  rw [hdiff_eq, ← hunion, setIntegral_union hdisj measurableSet_Ioc hD_int1 hD_int2]
  calc ‖(∫ s in Set.Ioc (0 : ℝ) δ, Dfun s) + ∫ s in Set.Ioc δ R, Dfun s‖
      ≤ ‖∫ s in Set.Ioc (0 : ℝ) δ, Dfun s‖ + ‖∫ s in Set.Ioc δ R, Dfun s‖ := norm_add_le _ _
    _ ≤ δ * (4 * M) + (R - δ) * (2 * M * |t| / δ) := add_le_add hbound1 hbound2
    _ < ε := by linarith

/-- Lemma 3.1(b) ODE for `HW d`. -/
private lemma HW_ode {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy : 0 < y) :
    (1 - y ^ 2) * (∫ s in Set.Ioi (0 : ℝ), (-phiW' d (s - y) - phiW' d (s + y)) / s) +
      ((d : ℝ) + 3) * y * HW d y = H0W d := by
  have hint1 := integrableOn_HW_deriv_integrand d hd hy
  have hint2 := integrableOn_HW_integrand d hd hy
  unfold HW
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
  let G : ℝ → ℝ := fun s =>
    ((d : ℝ) + 3) * (phiW d (s - y) + phiW d (s + y)) -
      (s - 2 * y) * phiW' d (s - y) - (s + 2 * y) * phiW' d (s + y)
  have hcongr : (∫ s in Set.Ioi (0 : ℝ),
      ((1 - y ^ 2) * ((-phiW' d (s - y) - phiW' d (s + y)) / s) +
        ((d : ℝ) + 3) * y * ((phiW d (s - y) - phiW d (s + y)) / s))) =
      ∫ s in Set.Ioi (0 : ℝ), G s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : s ≠ 0 := hs.ne'
    have hid1 := phiW_ode_identity d (s - y)
    have hid2 := phiW_ode_identity d (s + y)
    dsimp only [G]
    field_simp [hs0]
    linear_combination -hid1 - hid2
  rw [hcongr]
  set R : ℝ := y + 1
  have hR : 0 < R := by linarith
  have hG_cont : Continuous G := by
    dsimp only [G]
    have hc1 : Continuous (fun s : ℝ => phiW d (s - y)) :=
      (continuous_phiW d).comp (continuous_id.sub continuous_const)
    have hc2 : Continuous (fun s : ℝ => phiW d (s + y)) :=
      (continuous_phiW d).comp (continuous_id.add continuous_const)
    have hc3 : Continuous (fun s : ℝ => phiW' d (s - y)) :=
      (continuous_phiW' d).comp (continuous_id.sub continuous_const)
    have hc4 : Continuous (fun s : ℝ => phiW' d (s + y)) :=
      (continuous_phiW' d).comp (continuous_id.add continuous_const)
    exact ((continuous_const.mul (hc1.add hc2)).sub
      ((continuous_id.sub continuous_const).mul hc3)).sub
      ((continuous_id.add continuous_const).mul hc4)
  have hG_Ioc : IntegrableOn G (Set.Ioc 0 R) volume :=
    (hG_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hG_zero : ∀ s, R < s → G s = 0 := by
    intro s hs
    have h1 : 1 ≤ |s - y| := le_trans (by linarith) (le_abs_self _)
    have h2 : 1 ≤ |s + y| := le_trans (by linarith) (le_abs_self _)
    dsimp only [G]
    rw [phiW_eq_zero_of_abs_ge_one d h1, phiW_eq_zero_of_abs_ge_one d h2,
      phiW'_eq_zero_of_abs_ge_one d h1, phiW'_eq_zero_of_abs_ge_one d h2]
    ring
  rw [(setIntegral_Ioi_eq_intervalIntegral hR hG_Ioc hG_zero).2]
  -- Split G into the phiW part and the phiW' part on [0, R]
  let F : ℝ → ℝ := fun u => -(u - y) * phiW' d u
  have hF_cont : Continuous F :=
    ((continuous_id.sub continuous_const).neg).mul (continuous_phiW' d)
  have hG_eq : ∀ s, G s =
      ((d : ℝ) + 3) * (phiW d (s - y) + phiW d (s + y)) + (F (s - y) + F (-(s + y))) := by
    intro s
    dsimp only [G, F]
    rw [phiW'_odd]
    ring
  have hphi_int1 : IntervalIntegrable (fun s => phiW d (s - y)) volume 0 R :=
    ((continuous_phiW d).comp (continuous_id.sub continuous_const)).intervalIntegrable 0 R
  have hphi_int2 : IntervalIntegrable (fun s => phiW d (s + y)) volume 0 R :=
    ((continuous_phiW d).comp (continuous_id.add continuous_const)).intervalIntegrable 0 R
  have hF_int1 : IntervalIntegrable (fun s => F (s - y)) volume 0 R :=
    (hF_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 R
  have hF_int2 : IntervalIntegrable (fun s => F (-(s + y))) volume 0 R :=
    (hF_cont.comp (continuous_id.add continuous_const).neg).intervalIntegrable 0 R
  have hsplit1 : (∫ s in (0 : ℝ)..R, G s) =
      ((d : ℝ) + 3) * ((∫ s in (0 : ℝ)..R, phiW d (s - y)) + (∫ s in (0 : ℝ)..R, phiW d (s + y))) +
      ((∫ s in (0 : ℝ)..R, F (s - y)) + (∫ s in (0 : ℝ)..R, F (-(s + y)))) := by
    simp_rw [hG_eq]
    rw [intervalIntegral.integral_add ((hphi_int1.add hphi_int2).const_mul _) (hF_int1.add hF_int2),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hphi_int1 hphi_int2,
      intervalIntegral.integral_add hF_int1 hF_int2]
  -- Evaluate the phiW integrals
  have hphi_sum : (∫ s in (0 : ℝ)..R, phiW d (s - y)) + (∫ s in (0 : ℝ)..R, phiW d (s + y)) =
      IphiW d := by
    have hA : (∫ s in (0 : ℝ)..R, phiW d (s - y)) = ∫ x in (-y)..1, phiW d x := by
      rw [intervalIntegral.integral_comp_sub_right (phiW d) y]
      have h0 : (0 : ℝ) - y = -y := by ring
      have h1 : R - y = 1 := by dsimp only [R]; ring
      rw [h0, h1]
    have hB : (∫ s in (0 : ℝ)..R, phiW d (s + y)) = ∫ x in (-1 : ℝ)..(-y), phiW d x := by
      rw [intervalIntegral.integral_comp_add_right (phiW d) y]
      have h0 : (0 : ℝ) + y = y := by ring
      rw [h0]
      have hneg : (∫ x in y..(R + y), phiW d x) = ∫ x in (-(R + y))..(-y), phiW d x := by
        have hcomp := intervalIntegral.integral_comp_neg (a := y) (b := R + y) (phiW d)
        simpa only [phiW_even] using hcomp
      rw [hneg]
      have htail : (∫ x in (-(R + y))..(-1 : ℝ), phiW d x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => ?_),
          intervalIntegral.integral_zero]
        have hle : -(R + y) ≤ -1 := by dsimp only [R]; linarith
        rw [Set.uIcc_of_le hle] at hx
        exact phiW_eq_zero_of_abs_ge_one d (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((continuous_phiW d).intervalIntegrable (-(R + y)) (-1))
        ((continuous_phiW d).intervalIntegrable (-1) (-y))
      linarith
    rw [hA, hB, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((continuous_phiW d).intervalIntegrable (-1) (-y))
      ((continuous_phiW d).intervalIntegrable (-y) 1)
  -- Evaluate the F integrals
  have hF_sum : (∫ s in (0 : ℝ)..R, F (s - y)) + (∫ s in (0 : ℝ)..R, F (-(s + y))) = IphiW d := by
    have hA : (∫ s in (0 : ℝ)..R, F (s - y)) = ∫ x in (-y)..1, F x := by
      rw [intervalIntegral.integral_comp_sub_right F y]
      have h0 : (0 : ℝ) - y = -y := by ring
      have h1 : R - y = 1 := by dsimp only [R]; ring
      rw [h0, h1]
    have hB : (∫ s in (0 : ℝ)..R, F (-(s + y))) = ∫ x in (-1 : ℝ)..(-y), F x := by
      have hcomp1 : (∫ s in (0 : ℝ)..R, F (-(s + y))) = ∫ x in y..(R + y), F (-x) := by
        have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := R) (fun x => F (-x)) y
        simpa only [zero_add] using h
      rw [hcomp1, intervalIntegral.integral_comp_neg (a := y) (b := R + y) F]
      have htail : (∫ x in (-(R + y))..(-1 : ℝ), F x) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => ?_),
          intervalIntegral.integral_zero]
        have hle : -(R + y) ≤ -1 := by dsimp only [R]; linarith
        rw [Set.uIcc_of_le hle] at hx
        dsimp only [F]
        rw [phiW'_eq_zero_of_abs_ge_one d (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]),
          mul_zero]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hF_cont.intervalIntegrable (-(R + y)) (-1))
        (hF_cont.intervalIntegrable (-1) (-y))
      linarith
    rw [hA, hB, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        (hF_cont.intervalIntegrable (-1) (-y)) (hF_cont.intervalIntegrable (-y) 1)]
    -- FTC on x ↦ -(x - y) * phiW d x over [-1, 1]
    have hftc : (∫ x in (-1 : ℝ)..1, (F x - phiW d x)) = 0 := by
      have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt (fun t : ℝ => -(t - y) * phiW d t) (F x - phiW d x) x := by
        intro x _
        have hd1 : HasDerivAt (fun t : ℝ => -(t - y)) (-1) x :=
          ((hasDerivAt_id x).sub_const y).neg
        have hd2 := hasDerivAt_phiW d hd x
        convert hd1.mul hd2 using 1
        dsimp only [F]
        ring
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hF_cont.sub (continuous_phiW d)).intervalIntegrable (-1) 1)
      rw [hval, phiW_eq_zero_of_abs_ge_one d (by norm_num),
        phiW_eq_zero_of_abs_ge_one d (by norm_num)]
      ring
    rw [intervalIntegral.integral_sub (hF_cont.intervalIntegrable (-1) 1)
      ((continuous_phiW d).intervalIntegrable (-1) 1)] at hftc
    unfold IphiW
    linarith
  rw [hsplit1, hphi_sum, hF_sum]
  unfold H0W
  ring

/-- Lemma 3.1(b) ODE for `gW d`. -/
private lemma gW_ode {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (gW d) y ∧
      y * (1 - y ^ 2) * deriv (gW d) y + (1 + ((d : ℝ) + 2) * y ^ 2) * gW d y = 1 := by
  have hH := hasDerivAt_HW hd hy
  have hH_ode := HW_ode hd hy
  have hH0_pos : 0 < H0W d := H0W_pos d
  have hden : HasDerivAt (fun t : ℝ => t * H0W d) (H0W d) y := by
    simpa using (hasDerivAt_id y).mul_const (H0W d)
  have hg : HasDerivAt (gW d)
      (((∫ s in Set.Ioi (0 : ℝ), (-phiW' d (s - y) - phiW' d (s + y)) / s) * (y * H0W d) -
          HW d y * H0W d) / (y * H0W d) ^ 2) y :=
    hH.div hden (mul_pos hy hH0_pos).ne'
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.deriv]
  unfold gW
  field_simp [hy.ne', hH0_pos.ne']
  linear_combination y * hH_ode

private lemma volume_ball_eq_pos {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Euc m) r) =
      ENNReal.ofReal r ^ m * volume (Metric.ball (0 : Euc m) 1) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [Metric.ball_zero, zero_pow (by omega : m ≠ 0)]
  · rw [← smul_unitBall_eq_ball hr_pos, Measure.addHaar_smul]
    simp [Real.norm_eq_abs, abs_of_pos hr_pos, ENNReal.ofReal_pow hr_pos.le]

private lemma integral_h_sub_norm_sq_ball {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    (∫ y in Metric.ball (0 : Euc m) (Real.sqrt h), (h - ‖y‖ ^ 2)) =
      (2 * unitBallVol m / ((m : ℝ) + 2)) * h ^ (((m : ℝ) + 2) / 2) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : Euc m) (Real.sqrt h))]
      fun y : Euc m => h - ‖y‖ ^ 2 := by
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y hy => ?_
    rw [Metric.mem_ball, dist_zero_right] at hy
    change 0 ≤ h - ‖y‖ ^ 2
    nlinarith [norm_nonneg y, Real.sq_sqrt hh.le, Real.sqrt_nonneg h]
  have hmeas : AEStronglyMeasurable (fun y : Euc m => h - ‖y‖ ^ 2)
      (volume.restrict (Metric.ball (0 : Euc m) (Real.sqrt h))) :=
    (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  let K : Euc m → ℝ → ℝ≥0∞ := fun y u => if ‖y‖ ^ 2 < u then 1 else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt (((continuous_norm.comp continuous_fst).pow 2).measurable)
        continuous_snd.measurable)
      measurable_const measurable_const
  have hinner_y : ∀ y ∈ Metric.ball (0 : Euc m) (Real.sqrt h),
      ENNReal.ofReal (h - ‖y‖ ^ 2) = ∫⁻ u in Set.Ioo (0 : ℝ) h, K y u := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hind : (fun u : ℝ => K y u) =
        Set.indicator {u : ℝ | ‖y‖ ^ 2 < u} (fun _ => (1 : ℝ≥0∞)) := by
      ext u; simp [K, Set.indicator]
    have hm_set : MeasurableSet {u : ℝ | ‖y‖ ^ 2 < u} :=
      measurableSet_lt measurable_const measurable_id
    rw [hind, lintegral_indicator hm_set, Measure.restrict_restrict hm_set]
    have hset : {u : ℝ | ‖y‖ ^ 2 < u} ∩ Set.Ioo (0 : ℝ) h = Set.Ioo (‖y‖ ^ 2) h := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt (sq_nonneg ‖y‖) h1, h2⟩
    rw [hset, setLIntegral_const, one_mul, Real.volume_Ioo]
  have h1 : (∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), ENNReal.ofReal (h - ‖y‖ ^ 2)) =
      ∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), ∫⁻ u in Set.Ioo (0 : ℝ) h, K y u :=
    lintegral_congr_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hinner_y)
  rw [h1, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner_u : ∀ u ∈ Set.Ioo (0 : ℝ) h,
      (∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), K y u) =
        ENNReal.ofReal (u ^ ((m : ℝ) / 2)) * volume (Metric.ball (0 : Euc m) 1) := by
    intro u hu
    have hind : (fun y : Euc m => K y u) =
        Set.indicator {y : Euc m | ‖y‖ ^ 2 < u} (fun _ => (1 : ℝ≥0∞)) := by
      ext y; simp [K, Set.indicator]
    have hm_set : MeasurableSet {y : Euc m | ‖y‖ ^ 2 < u} :=
      measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    rw [hind, lintegral_indicator hm_set, Measure.restrict_restrict hm_set]
    have hset : {y : Euc m | ‖y‖ ^ 2 < u} ∩ Metric.ball (0 : Euc m) (Real.sqrt h) =
        Metric.ball (0 : Euc m) (Real.sqrt u) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨hp1, _⟩; exact Real.lt_sqrt_of_sq_lt hp1
      · intro hp
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.1.le
        exact ⟨by nlinarith [norm_nonneg y, Real.sqrt_nonneg u],
          lt_trans hp (Real.sqrt_lt_sqrt hu.1.le hu.2)⟩
    rw [hset, setLIntegral_const, one_mul, volume_ball_eq_pos hm (Real.sqrt_nonneg u)]
    congr 1
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg u), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hu.1.le]
    congr 2; ring
  have h2 : (∫⁻ u in Set.Ioo (0 : ℝ) h, ∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), K y u) =
      (∫⁻ u in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (u ^ ((m : ℝ) / 2))) *
        volume (Metric.ball (0 : Euc m) 1) := by
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hinner_u)]
    exact lintegral_mul_const' _ _ measure_ball_lt_top.ne
  rw [h2, ENNReal.toReal_mul]
  have hpow_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) h)]
      fun u : ℝ => u ^ ((m : ℝ) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => Real.rpow_nonneg hu.1.le _
  have hpow_cont : Continuous (fun u : ℝ => u ^ ((m : ℝ) / 2)) :=
    continuous_id.rpow_const fun _ => Or.inr (by positivity)
  have hpow_int : (∫⁻ u in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (u ^ ((m : ℝ) / 2))).toReal =
      (2 / ((m : ℝ) + 2)) * h ^ (((m : ℝ) + 2) / 2) := by
    rw [← integral_eq_lintegral_of_nonneg_ae hpow_nonneg hpow_cont.aestronglyMeasurable,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hm_pos : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
    have hftc : (∫ u in (0 : ℝ)..h, u ^ ((m : ℝ) / 2)) =
        h ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1) -
          (0 : ℝ) ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun u : ℝ => u ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1)) hh.le
      · exact ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).div_const _).continuousOn
      · intro u hu
        have hder := (Real.hasDerivAt_rpow_const (x := u) (p := (m : ℝ) / 2 + 1)
          (Or.inl hu.1.ne')).div_const ((m : ℝ) / 2 + 1)
        convert hder using 1
        have hsub : (m : ℝ) / 2 + 1 - 1 = (m : ℝ) / 2 := by ring
        rw [hsub, mul_div_cancel_left₀ _ hm_pos.ne']
      · exact hpow_cont.intervalIntegrable 0 h
    rw [hftc, Real.zero_rpow hm_pos.ne']
    have hexp : (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 := by ring
    rw [hexp]
    have hne2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm_pos.ne', hne2]
    ring
  rw [hpow_int]
  unfold unitBallVol
  ring

private lemma integral_h_sub_norm_sq_sq_ball {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h) :
    (∫ y in Metric.ball (0 : Euc m) (Real.sqrt h), (h - ‖y‖ ^ 2) ^ 2) =
      (8 * unitBallVol m / (((m : ℝ) + 2) * ((m : ℝ) + 4))) * h ^ (((m : ℝ) + 4) / 2) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : Euc m) (Real.sqrt h))]
      fun y : Euc m => (h - ‖y‖ ^ 2) ^ 2 :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun y _ => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun y : Euc m => (h - ‖y‖ ^ 2) ^ 2)
      (volume.restrict (Metric.ball (0 : Euc m) (Real.sqrt h))) :=
    ((continuous_const.sub (continuous_norm.pow 2)).pow 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  let K : Euc m → ℝ → ℝ≥0∞ := fun y u => if ‖y‖ ^ 2 < u then ENNReal.ofReal (2 * (h - u)) else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt (((continuous_norm.comp continuous_fst).pow 2).measurable)
        continuous_snd.measurable)
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.sub continuous_snd))).measurable
      measurable_const
  have hinner_y : ∀ y ∈ Metric.ball (0 : Euc m) (Real.sqrt h),
      ENNReal.ofReal ((h - ‖y‖ ^ 2) ^ 2) = ∫⁻ u in Set.Ioo (0 : ℝ) h, K y u := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_sq : ‖y‖ ^ 2 < h := by
      nlinarith [norm_nonneg y, Real.sq_sqrt hh.le, Real.sqrt_nonneg h]
    have hind : (fun u : ℝ => K y u) =
        Set.indicator {u : ℝ | ‖y‖ ^ 2 < u} (fun u => ENNReal.ofReal (2 * (h - u))) := by
      ext u; simp [K, Set.indicator]
    have hm_set : MeasurableSet {u : ℝ | ‖y‖ ^ 2 < u} :=
      measurableSet_lt measurable_const measurable_id
    rw [hind, lintegral_indicator hm_set, Measure.restrict_restrict hm_set]
    have hset : {u : ℝ | ‖y‖ ^ 2 < u} ∩ Set.Ioo (0 : ℝ) h = Set.Ioo (‖y‖ ^ 2) h := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_lt (sq_nonneg ‖y‖) h1, h2⟩
    rw [hset]
    have hf_cont : Continuous (fun u : ℝ => 2 * (h - u)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (‖y‖ ^ 2) h)] fun u : ℝ => 2 * (h - u) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
        change 0 ≤ 2 * (h - u); linarith [hu.2]
    have hne_top : (∫⁻ u in Set.Ioo (‖y‖ ^ 2) h, ENNReal.ofReal (2 * (h - u))) ≠ ⊤ := by
      have hle : (∫⁻ u in Set.Ioo (‖y‖ ^ 2) h, ENNReal.ofReal (2 * (h - u))) ≤
          ∫⁻ _ in Set.Ioo (‖y‖ ^ 2) h, ENNReal.ofReal (2 * h) := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
        exact ENNReal.ofReal_le_ofReal (by linarith [hu.1, sq_nonneg ‖y‖])
      rw [setLIntegral_const, Real.volume_Ioo] at hle
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
    have htoReal : (∫⁻ u in Set.Ioo (‖y‖ ^ 2) h, ENNReal.ofReal (2 * (h - u))).toReal =
        (h - ‖y‖ ^ 2) ^ 2 := by
      rw [← integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_cont.aestronglyMeasurable,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy_sq.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := ‖y‖ ^ 2) (b := h)
        (f := fun u : ℝ => -(h - u) ^ 2) (f' := fun u : ℝ => 2 * (h - u))
        (fun u _ => by
          have h1 : HasDerivAt (fun v : ℝ => h - v) (-1) u := (hasDerivAt_id u).const_sub h
          have h2 : HasDerivAt (fun v : ℝ => -(h - v) ^ 2) _ u := (h1.pow 2).neg
          convert h2 using 1; ring)
        (hf_cont.intervalIntegrable (‖y‖ ^ 2) h)
      rw [hftc]; ring
    rw [← htoReal, ENNReal.ofReal_toReal hne_top]
  have h1 : (∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), ENNReal.ofReal ((h - ‖y‖ ^ 2) ^ 2)) =
      ∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), ∫⁻ u in Set.Ioo (0 : ℝ) h, K y u :=
    lintegral_congr_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hinner_y)
  rw [h1, lintegral_lintegral_swap hK_meas.aemeasurable]
  have hinner_u : ∀ u ∈ Set.Ioo (0 : ℝ) h,
      (∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), K y u) =
        ENNReal.ofReal (2 * (h - u) * u ^ ((m : ℝ) / 2)) * volume (Metric.ball (0 : Euc m) 1) := by
    intro u hu
    have hind : (fun y : Euc m => K y u) =
        Set.indicator {y : Euc m | ‖y‖ ^ 2 < u} (fun _ => ENNReal.ofReal (2 * (h - u))) := by
      ext y; simp [K, Set.indicator]
    have hm_set : MeasurableSet {y : Euc m | ‖y‖ ^ 2 < u} :=
      measurableSet_lt (continuous_norm.pow 2).measurable measurable_const
    rw [hind, lintegral_indicator hm_set, Measure.restrict_restrict hm_set]
    have hset : {y : Euc m | ‖y‖ ^ 2 < u} ∩ Metric.ball (0 : Euc m) (Real.sqrt h) =
        Metric.ball (0 : Euc m) (Real.sqrt u) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨hp1, _⟩; exact Real.lt_sqrt_of_sq_lt hp1
      · intro hp
        have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.1.le
        exact ⟨by nlinarith [norm_nonneg y, Real.sqrt_nonneg u],
          lt_trans hp (Real.sqrt_lt_sqrt hu.1.le hu.2)⟩
    rw [hset, setLIntegral_const, volume_ball_eq_pos hm (Real.sqrt_nonneg u), ← mul_assoc]
    congr 1
    have hpow : ENNReal.ofReal (Real.sqrt u) ^ m = ENNReal.ofReal (u ^ ((m : ℝ) / 2)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg u), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul hu.1.le]
      congr 2; ring
    rw [hpow, ← ENNReal.ofReal_mul (by linarith [hu.2])]
  have h2 : (∫⁻ u in Set.Ioo (0 : ℝ) h, ∫⁻ y in Metric.ball (0 : Euc m) (Real.sqrt h), K y u) =
      (∫⁻ u in Set.Ioo (0 : ℝ) h, ENNReal.ofReal (2 * (h - u) * u ^ ((m : ℝ) / 2))) *
        volume (Metric.ball (0 : Euc m) 1) := by
    rw [lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo hinner_u)]
    exact lintegral_mul_const' _ _ measure_ball_lt_top.ne
  rw [h2, ENNReal.toReal_mul]
  have hpow_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) h)]
      fun u : ℝ => 2 * (h - u) * u ^ ((m : ℝ) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      change 0 ≤ 2 * (h - u) * u ^ ((m : ℝ) / 2)
      exact mul_nonneg (by linarith [hu.2]) (Real.rpow_nonneg hu.1.le _)
  have hpow_cont : Continuous (fun u : ℝ => 2 * (h - u) * u ^ ((m : ℝ) / 2)) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul
      (continuous_id.rpow_const fun _ => Or.inr (by positivity))
  have hpow_int : (∫⁻ u in Set.Ioo (0 : ℝ) h,
      ENNReal.ofReal (2 * (h - u) * u ^ ((m : ℝ) / 2))).toReal =
      (8 / (((m : ℝ) + 2) * ((m : ℝ) + 4))) * h ^ (((m : ℝ) + 4) / 2) := by
    rw [← integral_eq_lintegral_of_nonneg_ae hpow_nonneg hpow_cont.aestronglyMeasurable,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hh.le]
    have hm1_pos : (0 : ℝ) < (m : ℝ) / 2 + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) / 2 + 2 := by positivity
    let F2 : ℝ → ℝ := fun u =>
      2 * h * (u ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1)) -
        2 * (u ^ ((m : ℝ) / 2 + 2) / ((m : ℝ) / 2 + 2))
    have hftc : (∫ u in (0 : ℝ)..h, 2 * (h - u) * u ^ ((m : ℝ) / 2)) = F2 h - F2 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F2) hh.le
      · dsimp only [F2]
        exact ((continuous_const.mul
            ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).div_const _)).sub
          (continuous_const.mul
            ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).div_const _))).continuousOn
      · intro u hu
        have hd1 := ((Real.hasDerivAt_rpow_const (x := u) (p := (m : ℝ) / 2 + 1)
          (Or.inl hu.1.ne')).div_const ((m : ℝ) / 2 + 1)).const_mul (2 * h)
        have hd2 := ((Real.hasDerivAt_rpow_const (x := u) (p := (m : ℝ) / 2 + 2)
          (Or.inl hu.1.ne')).div_const ((m : ℝ) / 2 + 2)).const_mul 2
        have hder : HasDerivAt F2 _ u := hd1.sub hd2
        convert hder using 1
        have hs1 : (m : ℝ) / 2 + 1 - 1 = (m : ℝ) / 2 := by ring
        have hs2 : (m : ℝ) / 2 + 2 - 1 = (m : ℝ) / 2 + 1 := by ring
        rw [hs1, hs2, mul_div_cancel_left₀ _ hm1_pos.ne', mul_div_cancel_left₀ _ hm2_pos.ne',
          Real.rpow_add_one hu.1.ne']
        ring
      · exact hpow_cont.intervalIntegrable 0 h
    rw [hftc]
    dsimp only [F2]
    rw [Real.zero_rpow hm1_pos.ne', Real.zero_rpow hm2_pos.ne']
    have hh1 : h * h ^ ((m : ℝ) / 2 + 1) = h ^ (((m : ℝ) + 4) / 2) := by
      have := Real.rpow_add_one hh.ne' ((m : ℝ) / 2 + 1)
      have hexp : (m : ℝ) / 2 + 1 + 1 = ((m : ℝ) + 4) / 2 := by ring
      rw [hexp] at this
      rw [mul_comm]
      exact this.symm
    have hh2 : h ^ ((m : ℝ) / 2 + 2) = h ^ (((m : ℝ) + 4) / 2) := by
      congr 1; ring
    have hne1 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hne2 : (m : ℝ) + 4 ≠ 0 := by positivity
    calc 2 * h * (h ^ ((m : ℝ) / 2 + 1) / ((m : ℝ) / 2 + 1)) -
          2 * (h ^ ((m : ℝ) / 2 + 2) / ((m : ℝ) / 2 + 2)) -
          (2 * h * (0 / ((m : ℝ) / 2 + 1)) - 2 * (0 / ((m : ℝ) / 2 + 2)))
        = 2 * (h * h ^ ((m : ℝ) / 2 + 1)) / ((m : ℝ) / 2 + 1) -
          2 * h ^ ((m : ℝ) / 2 + 2) / ((m : ℝ) / 2 + 2) := by ring
      _ = 2 * h ^ (((m : ℝ) + 4) / 2) / ((m : ℝ) / 2 + 1) -
          2 * h ^ (((m : ℝ) + 4) / 2) / ((m : ℝ) / 2 + 2) := by rw [hh1, hh2]
      _ = (8 / (((m : ℝ) + 2) * ((m : ℝ) + 4))) * h ^ (((m : ℝ) + 4) / 2) := by
          field_simp [hm1_pos.ne', hm2_pos.ne', hne1, hne2]
          try ring
  rw [hpow_int]
  unfold unitBallVol
  ring

private lemma integral_one_sub_sq_rpow_step {α : ℝ} (hα : 1 < α) :
    (2 * α + 1) * (∫ x in (-1 : ℝ)..1, (max (1 - x ^ 2) 0) ^ α) =
      2 * α * (∫ x in (-1 : ℝ)..1, (max (1 - x ^ 2) 0) ^ (α - 1)) := by
  let F : ℝ → ℝ := fun x => x * (max (1 - x ^ 2) 0) ^ α
  let f : ℝ → ℝ := fun x =>
    (2 * α + 1) * (max (1 - x ^ 2) 0) ^ α - 2 * α * (max (1 - x ^ 2) 0) ^ (α - 1)
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (f x) x := by
    intro x _
    have hd1 := hasDerivAt_id x
    have hd2 := hasDerivAt_posPart_one_sub_sq_rpow hα x
    have hmul : HasDerivAt F _ x := hd1.mul hd2
    convert hmul using 1
    dsimp only [f]
    simp only [id_eq]
    by_cases h : 0 < 1 - x ^ 2
    · rw [max_eq_left h.le]
      have hr : (1 - x ^ 2) ^ α = (1 - x ^ 2) ^ (α - 1) * (1 - x ^ 2) := by
        have := Real.rpow_add_one h.ne' (α - 1)
        have hs : α - 1 + 1 = α := by ring
        rwa [hs] at this
      rw [hr]; ring
    · push_neg at h
      rw [max_eq_right h, Real.zero_rpow (by linarith : α ≠ 0),
        Real.zero_rpow (by linarith : α - 1 ≠ 0)]
      ring
  have hc1 : Continuous (fun x : ℝ => (max (1 - x ^ 2) 0) ^ α) :=
    ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  have hc2 : Continuous (fun x : ℝ => (max (1 - x ^ 2) 0) ^ (α - 1)) :=
    ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((hc1.const_mul _).sub (hc2.const_mul _)).intervalIntegrable (-1) 1)
  have hF1 : F 1 = 0 := by
    dsimp only [F]; norm_num; simp [Real.zero_rpow (by linarith : α ≠ 0)]
  have hFm1 : F (-1) = 0 := by
    dsimp only [F]; norm_num; simp [Real.zero_rpow (by linarith : α ≠ 0)]
  rw [hF1, hFm1, sub_self] at hftc
  rw [intervalIntegral.integral_sub ((hc1.const_mul _).intervalIntegrable (-1) 1)
      ((hc2.const_mul _).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma IphiW_eq_ratio_mul_slice (d : ℕ) (hd : 2 ≤ d) :
    (((d : ℝ) + 2) * ((d : ℝ) + 4)) * IphiW d =
      (((d : ℝ) + 1) * ((d : ℝ) + 3)) *
        ∫ x in (-1 : ℝ)..1, (max (1 - x ^ 2) 0) ^ (((d : ℝ) - 1) / 2) := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 := integral_one_sub_sq_rpow_step (α := ((d : ℝ) + 3) / 2) (by linarith)
  have h2 := integral_one_sub_sq_rpow_step (α := ((d : ℝ) + 1) / 2) (by linarith)
  have he1 : ((d : ℝ) + 3) / 2 - 1 = ((d : ℝ) + 1) / 2 := by ring
  have he2 : ((d : ℝ) + 1) / 2 - 1 = ((d : ℝ) - 1) / 2 := by ring
  rw [he1] at h1
  rw [he2] at h2
  unfold IphiW phiW
  linear_combination ((d : ℝ) + 2) * h1 + ((d : ℝ) + 3) * h2

private lemma setIntegral_Ioi_eq_intervalIntegral_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hint : IntegrableOn f (Set.Ioc a b) volume)
    (hzero : ∀ s, b < s → f s = 0) :
    IntegrableOn f (Set.Ioi a) volume ∧
      (∫ s in Set.Ioi a, f s) = ∫ s in a..b, f s := by
  have hzero_int : IntegrableOn f (Set.Ioi b) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi b)).congr_fun
      (fun s hs => (hzero s hs).symm) measurableSet_Ioi
  have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h) <;> linarith
    · intro h
      by_cases hx : x ≤ b
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr (not_le.mp hx)
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  refine ⟨?_, ?_⟩
  · rw [← hunion]; exact hint.union hzero_int
  · rw [← hunion, setIntegral_union hdisj measurableSet_Ioi hint hzero_int]
    have h0 : (∫ s in Set.Ioi b, f s) = 0 :=
      (setIntegral_congr_fun measurableSet_Ioi fun s hs => hzero s hs).trans (integral_zero ℝ ℝ)
    rw [h0, add_zero, intervalIntegral.integral_of_le hab.le]

private lemma setIntegral_Iic_eq_intervalIntegral_of_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hint : IntegrableOn f (Set.Ioc a b) volume)
    (hzero : ∀ s, s ≤ a → f s = 0) :
    IntegrableOn f (Set.Iic b) volume ∧
      (∫ s in Set.Iic b, f s) = ∫ s in a..b, f s := by
  have hzero_int : IntegrableOn f (Set.Iic a) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Iic a)).congr_fun
      (fun s hs => (hzero s hs).symm) measurableSet_Iic
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (h | ⟨_, h⟩) <;> linarith
    · intro h
      by_cases hx : x ≤ a
      · exact Or.inl hx
      · exact Or.inr ⟨not_le.mp hx, h⟩
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2.1
  refine ⟨?_, ?_⟩
  · rw [← hunion]; exact hzero_int.union hint
  · rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hzero_int hint]
    have h0 : (∫ s in Set.Iic a, f s) = 0 :=
      (setIntegral_congr_fun measurableSet_Iic fun s hs => hzero s hs).trans (integral_zero ℝ ℝ)
    rw [h0, zero_add, intervalIntegral.integral_of_le hab.le]

/-- Measure-preserving orthogonal splitting `Euc d ≃ₜ ℝ × Euc (d - 1)`. -/
private lemma exists_euc_split {d : ℕ} (hd : 2 ≤ d) :
    ∃ e : Euc d ≃ₜ ℝ × Euc (d - 1),
      MeasurePreserving e volume volume ∧
      (∀ p : Euc d, ‖p‖ ^ 2 = (e p).1 ^ 2 + ‖(e p).2‖ ^ 2) ∧
      (∀ (p : Euc d) (r : ℝ),
        ‖p + r • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ ^ 2 =
          ((e p).1 + r) ^ 2 + ‖(e p).2‖ ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let ofLpₗ : Euc (m + 1) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ofLp_homeo : Euc (m + 1) ≃ₜ (Fin (m + 1) → ℝ) :=
    ofLpₗ.toContinuousLinearEquiv.toHomeomorph
  let gₗ : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun q => Fin.cases q.1 q.2
      invFun := fun x => (x 0, fun j : Fin m => x j.succ)
      map_add' := fun q₁ q₂ => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c q => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      left_inv := fun q => by
        rcases q with ⟨a, y⟩
        refine Prod.ext (by simp) (funext fun j => by simp)
      right_inv := fun x => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp }
  let g_homeo : (ℝ × (Fin m → ℝ)) ≃ₜ (Fin (m + 1) → ℝ) :=
    gₗ.toContinuousLinearEquiv.toHomeomorph
  let pₗ : (ℝ × (Fin m → ℝ)) ≃ₗ[ℝ] (ℝ × Euc m) :=
    { toFun := fun q => (q.1, WithLp.toLp 2 q.2)
      invFun := fun q => (q.1, WithLp.ofLp q.2)
      map_add' := fun _ _ => Prod.ext rfl rfl
      map_smul' := fun _ _ => Prod.ext rfl rfl
      left_inv := fun _ => Prod.ext rfl rfl
      right_inv := fun _ => Prod.ext rfl rfl }
  let p_homeo : (ℝ × (Fin m → ℝ)) ≃ₜ (ℝ × Euc m) :=
    pₗ.toContinuousLinearEquiv.toHomeomorph
  let e : Euc (m + 1) ≃ₜ ℝ × Euc m :=
    (ofLp_homeo.trans g_homeo.symm).trans p_homeo
  have hmp_ofLp : MeasurePreserving ofLp_homeo volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have hmp_g : MeasurePreserving g_homeo volume volume := by
    refine ⟨g_homeo.continuous.measurable, ?_⟩
    let μ : Fin (m + 1) → Measure ℝ := fun _ => volume
    change Measure.map g_homeo volume = Measure.pi μ
    have hgoal : ∀ s : Fin (m + 1) → Set ℝ, (∀ i, MeasurableSet (s i)) →
        Measure.map g_homeo volume (Set.univ.pi s) = ∏ i : Fin (m + 1), μ i (s i) := by
      intro s hs
      rw [Measure.map_apply g_homeo.continuous.measurable (MeasurableSet.univ_pi hs)]
      have hpre : g_homeo ⁻¹' Set.univ.pi s =
          s 0 ×ˢ Set.univ.pi (fun j : Fin m => s j.succ) := by
        ext ⟨a, y⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
        change (∀ i : Fin (m + 1), Fin.cases a y i ∈ s i) ↔
          a ∈ s 0 ∧ ∀ j : Fin m, y j ∈ s j.succ
        constructor
        · intro h
          exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
        · rintro ⟨h0, hy⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa using h0
          · intro j; simpa using hy j
      rw [hpre]
      change (volume.prod volume) (s 0 ×ˢ Set.univ.pi (fun j : Fin m => s j.succ)) =
        ∏ i : Fin (m + 1), μ i (s i)
      rw [Measure.prod_prod]
      change volume (s 0) *
          Measure.pi (fun _ : Fin m => (volume : Measure ℝ))
            (Set.univ.pi (fun j : Fin m => s j.succ)) =
        ∏ i : Fin (m + 1), μ i (s i)
      rw [Measure.pi_pi]
      exact (Fin.prod_univ_succ (fun i : Fin (m + 1) => volume (s i))).symm
    have hpi := Measure.pi_eq (μ := μ) hgoal
    first | exact hpi | exact hpi.symm
  have hmp_f : MeasurePreserving g_homeo.symm volume volume := by
    refine ⟨g_homeo.symm.continuous.measurable, ?_⟩
    calc Measure.map g_homeo.symm volume
        = Measure.map g_homeo.symm (Measure.map g_homeo volume) := by rw [hmp_g.map_eq]
      _ = Measure.map (g_homeo.symm ∘ g_homeo) volume :=
          Measure.map_map g_homeo.symm.continuous.measurable g_homeo.continuous.measurable
      _ = Measure.map id volume := by congr 1
      _ = volume := Measure.map_id
  have hmp_toLp : MeasurePreserving (WithLp.toLp 2 : (Fin m → ℝ) → Euc m) volume volume :=
    PiLp.volume_preserving_toLp (Fin m)
  have hmp_prod : MeasurePreserving p_homeo volume volume := by
    refine ⟨p_homeo.continuous.measurable, ?_⟩
    change Measure.map p_homeo volume = volume.prod volume
    refine (Measure.prod_eq fun s t hs ht => ?_).symm
    have hst : Measure.map p_homeo volume (s ×ˢ t) = volume s * volume t := by
      rw [Measure.map_apply p_homeo.continuous.measurable (hs.prod ht)]
      have hpre : p_homeo ⁻¹' (s ×ˢ t) =
          s ×ˢ ((WithLp.toLp 2 : (Fin m → ℝ) → Euc m) ⁻¹' t) := by
        ext ⟨a, y⟩
        rfl
      rw [hpre]
      change (volume.prod volume) (s ×ˢ ((WithLp.toLp 2 : (Fin m → ℝ) → Euc m) ⁻¹' t)) =
        volume s * volume t
      rw [Measure.prod_prod, ← Measure.map_apply hmp_toLp.measurable ht, hmp_toLp.map_eq]
    first | exact hst | exact hst.symm
  have hmp_e : MeasurePreserving e volume volume :=
    hmp_prod.comp (hmp_f.comp hmp_ofLp)
  have hnorm_sq : ∀ {n : ℕ} (x : Euc n), ‖x‖ ^ 2 = ∑ i : Fin n, (WithLp.ofLp x i) ^ 2 := by
    intro n x
    have h2 := PiLp.norm_eq_sum (f := x)
      (by simp only [ENNReal.toReal_ofNat]; norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs] at h2
    rw [h2, ← Real.rpow_two, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
  refine ⟨e, hmp_e, ?_, ?_⟩
  · intro p
    rw [hnorm_sq, Fin.sum_univ_succ, hnorm_sq]
    rfl
  · intro p r
    have h0 : (⟨0, by omega⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := Fin.ext (by simp)
    rw [h0, hnorm_sq, Fin.sum_univ_succ, hnorm_sq]
    have hcoord0 : WithLp.ofLp (p + r • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0 =
        (e p).1 + r := by
      change WithLp.ofLp p 0 + r * (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) 0) =
        WithLp.ofLp p 0 + r
      simp
    have hcoordS : ∀ j : Fin m,
        WithLp.ofLp (p + r • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) j.succ =
          WithLp.ofLp (e p).2 j := by
      intro j
      change WithLp.ofLp p j.succ +
          r * (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) j.succ) =
        WithLp.ofLp p j.succ
      simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j)]
    rw [hcoord0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoordS j]

private lemma unitBallVol_eq_mul_slice {d : ℕ} (hd : 2 ≤ d) :
    unitBallVol d = unitBallVol (d - 1) *
      ∫ t in (-1 : ℝ)..1, (max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨e, hmp, hnorm, _⟩ := exists_euc_split hd
  have hm : 1 ≤ d - 1 := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  let s : Set (ℝ × Euc (d - 1)) := {q | q.1 ^ 2 + ‖q.2‖ ^ 2 < 1}
  have hs_open : IsOpen s :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.norm.pow 2)) continuous_const
  have hpre : e ⁻¹' s = Metric.ball (0 : Euc d) 1 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, s]
    rw [← hnorm p]
    constructor
    · intro h; nlinarith [norm_nonneg p]
    · intro h; nlinarith [norm_nonneg p]
  have hvol_eq : volume (Metric.ball (0 : Euc d) 1) = volume s := by
    rw [← hpre, ← Measure.map_apply e.continuous.measurable hs_open.measurableSet, hmp.map_eq]
  have hprod : volume s = ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' s) :=
    Measure.prod_apply hs_open.measurableSet
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' s) =
      ENNReal.ofReal ((max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2)) *
        volume (Metric.ball (0 : Euc (d - 1)) 1) := by
    intro t
    by_cases ht : 0 < 1 - t ^ 2
    · have hset : Prod.mk t ⁻¹' s = Metric.ball (0 : Euc (d - 1)) (Real.sqrt (1 - t ^ 2)) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, s]
        have hsq := Real.sq_sqrt ht.le
        constructor
        · intro h; exact Real.lt_sqrt_of_sq_lt (by linarith)
        · intro h; nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - t ^ 2)]
      rw [hset, volume_ball_eq_pos hm (Real.sqrt_nonneg _), max_eq_left ht.le]
      congr 1
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le, hcast]
      congr 2; ring
    · push_neg at ht
      have hempty : Prod.mk t ⁻¹' s = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, s]
        nlinarith [sq_nonneg ‖y‖]
      have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
      rw [hempty, measure_empty, max_eq_right ht, Real.zero_rpow (by linarith),
        ENNReal.ofReal_zero, zero_mul]
  have hvol_s : volume s =
      (∫⁻ t in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2))) *
      volume (Metric.ball (0 : Euc (d - 1)) 1) := by
    rw [hprod]
    simp_rw [hslice]
    rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    congr 1
    have hind : (fun t : ℝ => ENNReal.ofReal ((max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2))) =
        Set.indicator (Set.Ioo (-1 : ℝ) 1)
          (fun t : ℝ => ENNReal.ofReal ((max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2))) := by
      ext t
      by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
      · simp only [Set.indicator_apply, if_pos ht]
      · simp only [Set.indicator_apply, if_neg ht]
        have hle : 1 - t ^ 2 ≤ 0 := by
          rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
          rcases ht with h1 | h2 <;> nlinarith
        have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
        rw [max_eq_right hle, Real.zero_rpow (by linarith), ENNReal.ofReal_zero]
    exact (congr_arg (fun f : ℝ → ℝ≥0∞ => ∫⁻ t : ℝ, f t) hind).trans
      (lintegral_indicator measurableSet_Ioo _)
  have hcont : Continuous (fun t : ℝ => (max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2)) := by
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
      fun _ => Or.inr (by linarith)
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun t : ℝ => (max (1 - t ^ 2) 0) ^ (((d : ℝ) - 1) / 2) :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun t _ => Real.rpow_nonneg (le_max_right _ _) _
  unfold unitBallVol
  rw [hvol_eq, hvol_s, ENNReal.toReal_mul,
    ← integral_eq_lintegral_of_nonneg_ae hnonneg hcont.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  ring

private lemma indicator_eq_zero_of_not_mem {α M : Type*} [Zero M] {s : Set α} {f : α → M} {a : α}
    (h : a ∉ s) : Set.indicator s f a = 0 := by
  simp [Set.indicator, h]

private def V_prod_aux (d : ℕ) (r : ℝ) (q : ℝ × Euc (d - 1)) : ℝ :=
  if q.1 ^ 2 + ‖q.2‖ ^ 2 < 1 then
    if 1 - (q.1 ^ 2 + ‖q.2‖ ^ 2) < r ^ 2 + 2 * r * q.1 then
      (1 - (q.1 ^ 2 + ‖q.2‖ ^ 2)) ^ 2 / (r ^ 2 + 2 * r * q.1)
    else 1 - (q.1 ^ 2 + ‖q.2‖ ^ 2)
  else 0

private def J1W (d : ℕ) (h : ℝ) : ℝ :=
  (2 * unitBallVol (d - 1) / ((d : ℝ) + 1)) * (max h 0) ^ (((d : ℝ) + 1) / 2)

private def J2W (d : ℕ) (h : ℝ) : ℝ :=
  (8 * unitBallVol (d - 1) / (((d : ℝ) + 1) * ((d : ℝ) + 3))) * (max h 0) ^ (((d : ℝ) + 3) / 2)

private lemma J1W_ball {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    (∫ y in Metric.ball (0 : Euc (d - 1)) (Real.sqrt h), (h - ‖y‖ ^ 2)) = J1W d h := by
  have hm : 1 ≤ d - 1 := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [integral_h_sub_norm_sq_ball hm hh]
  dsimp only [J1W]
  rw [hcast, max_eq_left hh.le]
  have h1 : (d : ℝ) - 1 + 2 = (d : ℝ) + 1 := by ring
  rw [h1]

private lemma J2W_ball {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    (∫ y in Metric.ball (0 : Euc (d - 1)) (Real.sqrt h), (h - ‖y‖ ^ 2) ^ 2) = J2W d h := by
  have hm : 1 ≤ d - 1 := by omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [integral_h_sub_norm_sq_sq_ball hm hh]
  dsimp only [J2W]
  rw [hcast, max_eq_left hh.le]
  have h1 : (d : ℝ) - 1 + 2 = (d : ℝ) + 1 := by ring
  have h2 : (d : ℝ) - 1 + 4 = (d : ℝ) + 3 := by ring
  rw [h1, h2]

private lemma J1W_zero {d : ℕ} {h : ℝ} (hh : h ≤ 0) : J1W d h = 0 := by
  dsimp only [J1W]
  rw [max_eq_right hh, Real.zero_rpow (by positivity), mul_zero]

private lemma J2W_zero {d : ℕ} {h : ℝ} (hh : h ≤ 0) : J2W d h = 0 := by
  dsimp only [J2W]
  rw [max_eq_right hh, Real.zero_rpow (by positivity), mul_zero]

private lemma W_func_add_integral_V_prod_aux {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => ∫ y : Euc (d - 1), V_prod_aux d r (t, y)) volume ∧
    W_func (r • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) +
      (∫ t : ℝ, ∫ y : Euc (d - 1), V_prod_aux d r (t, y)) =
      2 * unitBallVol d / ((d : ℝ) + 2) := by
  obtain ⟨e, hmp, hnorm, hnorm_add⟩ := exists_euc_split hd
  set k : Euc d := r • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  have hint_ext : IntegrableOn (fun p : Euc d => W_ext k p) (Metric.ball (0 : Euc d) 1) volume := by
    refine integrableOn_one_sub_norm_sq_ball.mono' (W_ext_measurable k).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun p hp => ?_
    rw [Metric.mem_ball, dist_zero_right] at hp
    unfold W_ext
    split_ifs with h
    · rw [Real.norm_of_nonneg (W_integrand_nonneg hp h)]
      exact W_integrand_le hp h
    · simp only [norm_zero]
      nlinarith [norm_nonneg p]
  let V_ext : Euc d → ℝ :=
    Set.indicator (Metric.ball (0 : Euc d) 1) (fun p => (1 - ‖p‖ ^ 2) - W_ext k p)
  have hV_ext_int : Integrable V_ext volume := by
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact integrableOn_one_sub_norm_sq_ball.sub hint_ext
  have hW_add_V : W_func k + ∫ p : Euc d, V_ext p = 2 * unitBallVol d / ((d : ℝ) + 2) := by
    dsimp only [V_ext]
    rw [integral_indicator Metric.isOpen_ball.measurableSet,
      integral_sub integrableOn_one_sub_norm_sq_ball hint_ext,
      integral_one_sub_norm_sq_ball hd, ← W_func_eq_integral_W_ext]
    ring
  let V_prod : ℝ × Euc (d - 1) → ℝ := V_prod_aux d r
  have hV_eq : ∀ p : Euc d, V_ext p = V_prod (e p) := by
    intro p
    dsimp only [V_ext, V_prod, V_prod_aux]
    by_cases hp : p ∈ Metric.ball (0 : Euc d) 1
    · rw [Set.indicator_of_mem hp]
      rw [Metric.mem_ball, dist_zero_right] at hp
      have hsq : (e p).1 ^ 2 + ‖(e p).2‖ ^ 2 < 1 := by
        rw [← hnorm p]; nlinarith [norm_nonneg p]
      rw [if_pos hsq]
      have hpk_sq : ‖p + k‖ ^ 2 = ((e p).1 + r) ^ 2 + ‖(e p).2‖ ^ 2 := hnorm_add p r
      have hdiff_pk : ‖p + k‖ ^ 2 - ‖p‖ ^ 2 = r ^ 2 + 2 * r * (e p).1 := by
        rw [hpk_sq, hnorm p]; ring
      have ha_pos : 0 < 1 - ((e p).1 ^ 2 + ‖(e p).2‖ ^ 2) := by linarith
      unfold W_ext
      by_cases hpk : 1 < ‖p + k‖
      · have hlt : 1 - ((e p).1 ^ 2 + ‖(e p).2‖ ^ 2) < r ^ 2 + 2 * r * (e p).1 := by
          have : 1 < ‖p + k‖ ^ 2 := by nlinarith [norm_nonneg (p + k)]
          linarith [hnorm p, hdiff_pk]
        rw [if_pos hpk, if_pos hlt]
        have hc_pos : 0 < r ^ 2 + 2 * r * (e p).1 := by linarith
        rw [hdiff_pk, hnorm p]
        have hpk1 : ‖p + k‖ ^ 2 - 1 = (r ^ 2 + 2 * r * (e p).1) - (1 - ((e p).1 ^ 2 + ‖(e p).2‖ ^ 2)) := by
          linarith [hnorm p, hdiff_pk]
        rw [hpk1]
        have hcalc : ∀ x y : ℝ, y ≠ 0 → x - x * (y - x) / y = x ^ 2 / y := fun x y hy => by
          rw [eq_div_iff hy, sub_mul, div_mul_cancel₀ _ hy]
          ring
        exact hcalc _ _ hc_pos.ne'
      · have hle : ¬(1 - ((e p).1 ^ 2 + ‖(e p).2‖ ^ 2) < r ^ 2 + 2 * r * (e p).1) := by
          push_neg at hpk ⊢
          have : ‖p + k‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (p + k)]
          linarith [hnorm p, hdiff_pk]
        rw [if_neg hpk, if_neg hle, sub_zero, hnorm p]
    · rw [indicator_eq_zero_of_not_mem hp]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hp
      have hge : ¬((e p).1 ^ 2 + ‖(e p).2‖ ^ 2 < 1) := by
        rw [← hnorm p, not_lt]; nlinarith [norm_nonneg p]
      rw [if_neg hge]
  have hV_prod_int : Integrable V_prod volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mp
      (hV_ext_int.congr (Eventually.of_forall hV_eq))
  have hV_int_prod : (∫ p : Euc d, V_ext p) = ∫ t : ℝ, ∫ y : Euc (d - 1), V_prod (t, y) := by
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding V_prod Set.univ
    simp only [Set.preimage_univ, setIntegral_univ] at h1
    rw [← integral_prod V_prod hV_prod_int]
    change (∫ p : Euc d, V_ext p) = ∫ y : ℝ × Euc (d - 1), V_prod y
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall hV_eq)
  have hinner_int : Integrable (fun t : ℝ => ∫ y : Euc (d - 1), V_prod (t, y)) volume :=
    hV_prod_int.integral_prod_left
  rw [hV_int_prod] at hW_add_V
  exact ⟨hinner_int, hW_add_V⟩

private lemma integral_V_prod_aux_le {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (ht : t ≤ -r / 2) :
    (∫ y : Euc (d - 1), V_prod_aux d r (t, y)) = J1W d (1 - t ^ 2) := by
    let V_prod : ℝ × Euc (d - 1) → ℝ := V_prod_aux d r
    have hJ1_ball : ∀ {h : ℝ}, 0 < h →
        (∫ y in Metric.ball (0 : Euc (d - 1)) (Real.sqrt h), (h - ‖y‖ ^ 2)) = J1W d h :=
      J1W_ball hd
    have hJ1_zero : ∀ {h : ℝ}, h ≤ 0 → J1W d h = 0 := J1W_zero
    change (∫ y : Euc (d - 1), V_prod (t, y)) = J1W d (1 - t ^ 2)
    set q : ℝ := 1 - t ^ 2
    set c : ℝ := r ^ 2 + 2 * r * t with hc_def
    have hc_le : c ≤ 0 := by dsimp only [c]; nlinarith
    by_cases hq : 0 < q
    · have hpt : ∀ y : Euc (d - 1), V_prod (t, y) =
          Set.indicator (Metric.ball (0 : Euc (d - 1)) (Real.sqrt q)) (fun y => q - ‖y‖ ^ 2) y := by
        intro y
        dsimp only [V_prod, V_prod_aux]
        rw [← hc_def]
        by_cases hy : y ∈ Metric.ball (0 : Euc (d - 1)) (Real.sqrt q)
        · rw [Set.indicator_of_mem hy]
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hy_sq : ‖y‖ ^ 2 < q := by
            nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
          have hlt1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by dsimp only [q] at hy_sq; linarith
          have ha_not_lt : ¬(1 - (t ^ 2 + ‖y‖ ^ 2) < c) := by
            push_neg; linarith
          rw [if_pos hlt1, if_neg ha_not_lt]
          dsimp only [q]; ring
        · rw [indicator_eq_zero_of_not_mem hy]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
          have hy_sq : q ≤ ‖y‖ ^ 2 := by
            nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
          have hnot : ¬(t ^ 2 + ‖y‖ ^ 2 < 1) := by dsimp only [q] at hy_sq; linarith
          rw [if_neg hnot]
      rw [show (fun y => V_prod (t, y)) = _ from funext hpt,
        integral_indicator Metric.isOpen_ball.measurableSet, hJ1_ball hq]
    · push_neg at hq
      have hzero : ∀ y : Euc (d - 1), V_prod (t, y) = 0 := by
        intro y
        dsimp only [V_prod, V_prod_aux]
        have hnot : ¬(t ^ 2 + ‖y‖ ^ 2 < 1) := by
          dsimp only [q] at hq; nlinarith [sq_nonneg ‖y‖]
        rw [if_neg hnot]
      rw [show (fun y => V_prod (t, y)) = fun _ => (0 : ℝ) from funext hzero,
        integral_zero, hJ1_zero hq]

private lemma integral_V_prod_aux_gt {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    (t : ℝ) (ht : -r / 2 < t) :
    (∫ y : Euc (d - 1), V_prod_aux d r (t, y)) =
      (J2W d (1 - t ^ 2) - J2W d (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) -
        J1W d (1 - (t + r) ^ 2) := by
    let V_prod : ℝ × Euc (d - 1) → ℝ := V_prod_aux d r
    have hJ1_ball : ∀ {h : ℝ}, 0 < h →
        (∫ y in Metric.ball (0 : Euc (d - 1)) (Real.sqrt h), (h - ‖y‖ ^ 2)) = J1W d h :=
      J1W_ball hd
    have hJ2_ball : ∀ {h : ℝ}, 0 < h →
        (∫ y in Metric.ball (0 : Euc (d - 1)) (Real.sqrt h), (h - ‖y‖ ^ 2) ^ 2) = J2W d h :=
      J2W_ball hd
    have hJ1_zero : ∀ {h : ℝ}, h ≤ 0 → J1W d h = 0 := J1W_zero
    have hJ2_zero : ∀ {h : ℝ}, h ≤ 0 → J2W d h = 0 := J2W_zero
    change (∫ y : Euc (d - 1), V_prod (t, y)) =
      (J2W d (1 - t ^ 2) - J2W d (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) -
        J1W d (1 - (t + r) ^ 2)
    set q : ℝ := 1 - t ^ 2
    set c : ℝ := r ^ 2 + 2 * r * t with hc_def
    set h' : ℝ := 1 - (t + r) ^ 2
    have hc_pos : 0 < c := by dsimp only [c]; nlinarith
    have hh'_eq : h' = q - c := by dsimp only [h', q, c]; ring
    by_cases hq : 0 < q
    · by_cases hqc : c < q
      · have hh'_pos : 0 < h' := by linarith
        let f1 : Euc (d - 1) → ℝ := Set.indicator (Metric.ball (0 : Euc (d - 1)) (Real.sqrt q))
          (fun y => c⁻¹ * (q - ‖y‖ ^ 2) ^ 2)
        let f2 : Euc (d - 1) → ℝ := Set.indicator (Metric.ball (0 : Euc (d - 1)) (Real.sqrt h'))
          (fun y => c⁻¹ * (h' - ‖y‖ ^ 2) ^ 2)
        let f3 : Euc (d - 1) → ℝ := Set.indicator (Metric.ball (0 : Euc (d - 1)) (Real.sqrt h'))
          (fun y => h' - ‖y‖ ^ 2)
        have hf1_int : Integrable f1 volume := by
          rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
          have hc : Continuous (fun y : Euc (d - 1) => c⁻¹ * (q - ‖y‖ ^ 2) ^ 2) :=
            continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).pow 2)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
            Metric.ball_subset_closedBall
        have hf2_int : Integrable f2 volume := by
          rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
          have hc : Continuous (fun y : Euc (d - 1) => c⁻¹ * (h' - ‖y‖ ^ 2) ^ 2) :=
            continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).pow 2)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
            Metric.ball_subset_closedBall
        have hf3_int : Integrable f3 volume := by
          rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
          have hc : Continuous (fun y : Euc (d - 1) => h' - ‖y‖ ^ 2) :=
            continuous_const.sub (continuous_norm.pow 2)
          exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
            Metric.ball_subset_closedBall
        have hpt : ∀ y : Euc (d - 1), V_prod (t, y) = f1 y - f2 y - f3 y := by
          intro y
          dsimp only [V_prod, V_prod_aux, f1, f2, f3]
          rw [← hc_def]
          by_cases hy1 : y ∈ Metric.ball (0 : Euc (d - 1)) (Real.sqrt q)
          · rw [Set.indicator_of_mem hy1]
            rw [Metric.mem_ball, dist_zero_right] at hy1
            have hy_sq1 : ‖y‖ ^ 2 < q := by
              nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
            have hlt1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by dsimp only [q] at hy_sq1; linarith
            rw [if_pos hlt1]
            by_cases hy2 : y ∈ Metric.ball (0 : Euc (d - 1)) (Real.sqrt h')
            · rw [Set.indicator_of_mem hy2, Set.indicator_of_mem hy2]
              rw [Metric.mem_ball, dist_zero_right] at hy2
              have hy_sq2 : ‖y‖ ^ 2 < h' := by
                nlinarith [norm_nonneg y, Real.sq_sqrt hh'_pos.le, Real.sqrt_nonneg h']
              have hnot_lt : ¬(1 - (t ^ 2 + ‖y‖ ^ 2) < c) := by
                push_neg; dsimp only [q] at hh'_eq; linarith
              rw [if_neg hnot_lt, hh'_eq]
              have ha_eq : 1 - (t ^ 2 + ‖y‖ ^ 2) = q - ‖y‖ ^ 2 := by dsimp only [q]; ring
              rw [ha_eq]
              field_simp [hc_pos.ne']
              try ring
            · rw [indicator_eq_zero_of_not_mem hy2, indicator_eq_zero_of_not_mem hy2,
                sub_zero, sub_zero]
              rw [Metric.mem_ball, dist_zero_right, not_lt] at hy2
              have hy_sq2 : h' ≤ ‖y‖ ^ 2 := by
                nlinarith [norm_nonneg y, Real.sq_sqrt hh'_pos.le, Real.sqrt_nonneg h']
              have ha_eq : 1 - (t ^ 2 + ‖y‖ ^ 2) = q - ‖y‖ ^ 2 := by dsimp only [q]; ring
              rw [ha_eq]
              split_ifs with hltc
              · rw [div_eq_inv_mul]
              · have ha_eq_c : q - ‖y‖ ^ 2 = c := by linarith
                rw [ha_eq_c, sq, inv_mul_cancel_left₀ hc_pos.ne']
          · have hy2 : y ∉ Metric.ball (0 : Euc (d - 1)) (Real.sqrt h') := fun h =>
              hy1 (Metric.ball_subset_ball (Real.sqrt_le_sqrt (by linarith)) h)
            rw [indicator_eq_zero_of_not_mem hy1, indicator_eq_zero_of_not_mem hy2,
              indicator_eq_zero_of_not_mem hy2, sub_self, sub_self]
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hy1
            have hy_sq1 : q ≤ ‖y‖ ^ 2 := by
              nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
            have hnot1 : ¬(t ^ 2 + ‖y‖ ^ 2 < 1) := by dsimp only [q] at hy_sq1; linarith
            rw [if_neg hnot1]
        have hf12_int : Integrable (fun y => f1 y - f2 y) volume := hf1_int.sub hf2_int
        rw [show (fun y => V_prod (t, y)) = fun y => (f1 y - f2 y) - f3 y from funext hpt,
          integral_sub hf12_int hf3_int, integral_sub hf1_int hf2_int]
        dsimp only [f1, f2, f3]
        rw [integral_indicator Metric.isOpen_ball.measurableSet,
          integral_indicator Metric.isOpen_ball.measurableSet,
          integral_indicator Metric.isOpen_ball.measurableSet,
          integral_const_mul, integral_const_mul,
          hJ2_ball hq, hJ2_ball hh'_pos, hJ1_ball hh'_pos]
        ring
      · push_neg at hqc
        have hh'_le : h' ≤ 0 := by linarith
        have hpt : ∀ y : Euc (d - 1), V_prod (t, y) =
            Set.indicator (Metric.ball (0 : Euc (d - 1)) (Real.sqrt q))
              (fun y => c⁻¹ * (q - ‖y‖ ^ 2) ^ 2) y := by
          intro y
          dsimp only [V_prod, V_prod_aux]
          rw [← hc_def]
          by_cases hy : y ∈ Metric.ball (0 : Euc (d - 1)) (Real.sqrt q)
          · rw [Set.indicator_of_mem hy]
            rw [Metric.mem_ball, dist_zero_right] at hy
            have hy_sq : ‖y‖ ^ 2 < q := by
              nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
            have hlt1 : t ^ 2 + ‖y‖ ^ 2 < 1 := by dsimp only [q] at hy_sq; linarith
            rw [if_pos hlt1]
            have ha_eq : 1 - (t ^ 2 + ‖y‖ ^ 2) = q - ‖y‖ ^ 2 := by dsimp only [q]; ring
            rw [ha_eq]
            split_ifs with hltc
            · rw [div_eq_inv_mul]
            · have ha_eq_c : q - ‖y‖ ^ 2 = c := by nlinarith [sq_nonneg ‖y‖]
              rw [ha_eq_c, sq, inv_mul_cancel_left₀ hc_pos.ne']
          · rw [indicator_eq_zero_of_not_mem hy]
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
            have hy_sq : q ≤ ‖y‖ ^ 2 := by
              nlinarith [norm_nonneg y, Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
            have hnot : ¬(t ^ 2 + ‖y‖ ^ 2 < 1) := by dsimp only [q] at hy_sq; linarith
            rw [if_neg hnot]
        rw [show (fun y => V_prod (t, y)) = _ from funext hpt,
          integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul,
          hJ2_ball hq, hJ2_zero hh'_le, hJ1_zero hh'_le]
        ring
    · push_neg at hq
      have hh'_le : h' ≤ 0 := by linarith
      have hzero : ∀ y : Euc (d - 1), V_prod (t, y) = 0 := by
        intro y
        dsimp only [V_prod, V_prod_aux]
        have hnot : ¬(t ^ 2 + ‖y‖ ^ 2 < 1) := by
          dsimp only [q] at hq; nlinarith [sq_nonneg ‖y‖]
        rw [if_neg hnot]
      rw [show (fun y => V_prod (t, y)) = fun _ => (0 : ℝ) from funext hzero,
        integral_zero, hJ2_zero hq, hJ2_zero hh'_le, hJ1_zero hh'_le]
      ring

/-- Lemma 3.1(a): Radial Fubini reduction expressing `W_func (r • e₀)` in terms of `gW`. -/
private lemma W_func_eq_Winf_mul_one_sub_gW {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    W_func (r • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) =
      (2 * unitBallVol d / ((d : ℝ) + 2)) * (1 - gW d (r / 2)) := by
  set k : Euc d := r • EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)
  obtain ⟨hinner_int, hW_add_V⟩ := W_func_add_integral_V_prod_aux hd hr
  let V_prod : ℝ × Euc (d - 1) → ℝ := V_prod_aux d r
  change Integrable (fun t : ℝ => ∫ y : Euc (d - 1), V_prod (t, y)) volume at hinner_int
  change W_func k + (∫ t : ℝ, ∫ y : Euc (d - 1), V_prod (t, y)) =
    2 * unitBallVol d / ((d : ℝ) + 2) at hW_add_V
  let C₂ : ℝ := 8 * unitBallVol (d - 1) / (((d : ℝ) + 1) * ((d : ℝ) + 3))
  let J₁ : ℝ → ℝ := J1W d
  let J₂ : ℝ → ℝ := J2W d
  have hJ1_zero : ∀ {h : ℝ}, h ≤ 0 → J₁ h = 0 := J1W_zero
  have hJ2_zero : ∀ {h : ℝ}, h ≤ 0 → J₂ h = 0 := J2W_zero
  have hF_le : ∀ t : ℝ, t ≤ -r / 2 →
      (∫ y : Euc (d - 1), V_prod (t, y)) = J₁ (1 - t ^ 2) :=
    integral_V_prod_aux_le hd hr
  have hF_gt : ∀ t : ℝ, -r / 2 < t →
      (∫ y : Euc (d - 1), V_prod (t, y)) =
        (J₂ (1 - t ^ 2) - J₂ (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) - J₁ (1 - (t + r) ^ 2) :=
    integral_V_prod_aux_gt hd hr
  -- Split outer t-integral at -r / 2
  have huniv : Set.Iic (-r / 2) ∪ Set.Ioi (-r / 2) = Set.univ := Set.Iic_union_Ioi
  have hdisj_t : Disjoint (Set.Iic (-r / 2)) (Set.Ioi (-r / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1 h2
  have hV_split : (∫ t : ℝ, ∫ y : Euc (d - 1), V_prod (t, y)) =
      (∫ t in Set.Iic (-r / 2), J₁ (1 - t ^ 2)) +
      (∫ t in Set.Ioi (-r / 2),
        ((J₂ (1 - t ^ 2) - J₂ (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) - J₁ (1 - (t + r) ^ 2))) := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hdisj_t measurableSet_Ioi hinner_int.integrableOn hinner_int.integrableOn,
      setIntegral_congr_fun measurableSet_Iic fun t ht => hF_le t ht,
      setIntegral_congr_fun measurableSet_Ioi fun t ht => hF_gt t ht]
  -- Evaluate and cancel the two J₁ integrals
  set L : ℝ := r + 2
  have hJ1_cont : Continuous (fun t : ℝ => J₁ (1 - t ^ 2)) := by
    dsimp only [J₁, J1W]
    exact continuous_const.mul
      (((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const
        fun _ => Or.inr (by positivity))
  have hJ1_shift_cont : Continuous (fun t : ℝ => J₁ (1 - (t + r) ^ 2)) :=
    hJ1_cont.comp (continuous_id.add continuous_const)
  have hJ1_left_res := setIntegral_Iic_eq_intervalIntegral_of_lt (a := -L) (b := -r / 2)
    (by dsimp only [L]; linarith)
    ((hJ1_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (fun s hs => hJ1_zero (by dsimp only [L] at hs; nlinarith))
  have hJ1_right_res := setIntegral_Ioi_eq_intervalIntegral_of_lt (a := -r / 2) (b := L - r)
    (by dsimp only [L]; linarith)
    ((hJ1_shift_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
    (fun s hs => hJ1_zero (by dsimp only [L] at hs; nlinarith))
  have hJ1_cancel : (∫ t in Set.Ioi (-r / 2), J₁ (1 - (t + r) ^ 2)) =
      ∫ t in Set.Iic (-r / 2), J₁ (1 - t ^ 2) := by
    rw [hJ1_right_res.2, hJ1_left_res.2]
    have h1 := intervalIntegral.integral_comp_add_right (a := -r / 2) (b := L - r)
      (fun u : ℝ => J₁ (1 - u ^ 2)) r
    have ha : -r / 2 + r = r / 2 := by ring
    have hb : L - r + r = L := by ring
    rw [ha, hb] at h1
    rw [h1]
    have h2 := intervalIntegral.integral_comp_neg (a := r / 2) (b := L)
      (fun u : ℝ => J₁ (1 - u ^ 2))
    have hneg : -(r / 2) = -r / 2 := by ring
    rw [hneg] at h2
    simpa only [neg_sq] using h2
  -- Integrability and evaluation of the J₂ difference quotient on Set.Ioi (-r / 2)
  have hterm1_int : IntegrableOn
      (fun t : ℝ => (J₂ (1 - t ^ 2) - J₂ (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t))
      (Set.Ioi (-r / 2)) volume := by
    refine (hinner_int.integrableOn.add hJ1_right_res.1).congr_fun (fun t ht => ?_) measurableSet_Ioi
    change (∫ y : Euc (d - 1), V_prod (t, y)) + J₁ (1 - (t + r) ^ 2) = _
    rw [hF_gt t ht]
    ring
  have hV_eq_J2 : (∫ t : ℝ, ∫ y : Euc (d - 1), V_prod (t, y)) =
      ∫ t in Set.Ioi (-r / 2),
        (J₂ (1 - t ^ 2) - J₂ (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) := by
    rw [hV_split, integral_sub hterm1_int hJ1_right_res.1, hJ1_cancel]
    ring
  set B₂ : ℝ := r / 2 + 1
  have hJ2_Ioc := setIntegral_Ioi_eq_intervalIntegral_of_lt (a := -r / 2) (b := B₂)
    (by dsimp only [B₂]; linarith)
    (hterm1_int.mono_set Set.Ioc_subset_Ioi_self)
    (fun s hs => by
      have h1 : 1 - s ^ 2 ≤ 0 := by dsimp only [B₂] at hs; nlinarith
      have h2 : 1 - (s + r) ^ 2 ≤ 0 := by dsimp only [B₂] at hs; nlinarith
      rw [hJ2_zero h1, hJ2_zero h2, sub_self, zero_div])
  have hshift_eq : ∀ t : ℝ,
      (J₂ (1 - t ^ 2) - J₂ (1 - (t + r) ^ 2)) / (r ^ 2 + 2 * r * t) =
        (C₂ / (2 * r)) * ((phiW d ((t + r / 2) - r / 2) - phiW d ((t + r / 2) + r / 2)) / (t + r / 2)) := by
    intro t
    have h1 : (t + r / 2) - r / 2 = t := by ring
    have h2 : (t + r / 2) + r / 2 = t + r := by ring
    have h3 : r ^ 2 + 2 * r * t = (2 * r) * (t + r / 2) := by ring
    have hJ2_eq : ∀ h : ℝ, J₂ h = C₂ * (max h 0) ^ (((d : ℝ) + 3) / 2) := fun _ => rfl
    rw [h1, h2, h3, hJ2_eq, hJ2_eq]
    dsimp only [phiW]
    by_cases hs : t + r / 2 = 0
    · simp [hs]
    · field_simp [hr.ne', hs]
      try ring
  have hV_val : (∫ t : ℝ, ∫ y : Euc (d - 1), V_prod (t, y)) = (C₂ / (2 * r)) * HW d (r / 2) := by
    rw [hV_eq_J2, hJ2_Ioc.2]
    simp_rw [hshift_eq]
    rw [intervalIntegral.integral_comp_add_right
      (fun s : ℝ => (C₂ / (2 * r)) * ((phiW d (s - r / 2) - phiW d (s + r / 2)) / s)) (r / 2)]
    have ha : -r / 2 + r / 2 = 0 := by ring
    have hb : B₂ + r / 2 = r + 1 := by dsimp only [B₂]; ring
    rw [ha, hb, intervalIntegral.integral_const_mul]
    congr 1
    have hHW_eq := (setIntegral_Ioi_eq_intervalIntegral (R := r + 1) (by linarith)
      ((integrableOn_HW_integrand d hd (by linarith : 0 < r / 2)).mono_set Set.Ioc_subset_Ioi_self)
      fun s hs => by
        have h1 : 1 ≤ |s - r / 2| := le_trans (by linarith) (le_abs_self _)
        have h2 : 1 ≤ |s + r / 2| := le_trans (by linarith) (le_abs_self _)
        rw [phiW_eq_zero_of_abs_ge_one d h1, phiW_eq_zero_of_abs_ge_one d h2, sub_self, zero_div]).2
    exact hHW_eq.symm
  -- Match the exact dimensional constant via unitBallVol_eq_mul_slice and IphiW_eq_ratio_mul_slice
  have hvol := unitBallVol_eq_mul_slice hd
  have hrat := IphiW_eq_ratio_mul_slice d hd
  have hIpos : 0 < IphiW d := IphiW_pos d
  have hconst : 4 * unitBallVol (d - 1) / (((d : ℝ) + 1) * ((d : ℝ) + 3)) =
      4 * unitBallVol d / (((d : ℝ) + 2) * ((d : ℝ) + 4) * IphiW d) := by
    rw [div_eq_div_iff (by positivity) (by positivity), hvol]
    linear_combination 4 * unitBallVol (d - 1) * hrat
  have hV_eq_gW : (C₂ / (2 * r)) * HW d (r / 2) =
      (2 * unitBallVol d / ((d : ℝ) + 2)) * gW d (r / 2) := by
    unfold gW H0W
    dsimp only [C₂]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
    have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
    have hstep1 : (8 * unitBallVol (d - 1) / (((d : ℝ) + 1) * ((d : ℝ) + 3)) / (2 * r)) *
        HW d (r / 2) =
        (4 * unitBallVol (d - 1) / (((d : ℝ) + 1) * ((d : ℝ) + 3))) * (HW d (r / 2) / r) := by
      field_simp [hd1, hd3, hr.ne']
      try ring
    have hstep2 : (2 * unitBallVol d / ((d : ℝ) + 2)) *
        (HW d (r / 2) / (r / 2 * (((d : ℝ) + 4) * IphiW d))) =
        (4 * unitBallVol d / (((d : ℝ) + 2) * ((d : ℝ) + 4) * IphiW d)) * (HW d (r / 2) / r) := by
      field_simp [hd2, hd4, hr.ne', hIpos.ne']
      try ring
    rw [hstep1, hstep2, hconst]
  have hW_eq : W_func k = 2 * unitBallVol d / ((d : ℝ) + 2) -
      (2 * unitBallVol d / ((d : ℝ) + 2)) * gW d (r / 2) := by
    rw [← hV_eq_gW, ← hV_val, ← hW_add_V]
    ring
  rw [hW_eq]
  ring

/-- Lemma 3.1(c): ODE comparison `g(y) ≤ (1 + (D/3) y^2)⁻¹` for `y > 0`. -/
private lemma lem_3_1_ode_comparison {D : ℝ} (hD : 4 ≤ D) {g : ℝ → ℝ}
    (hg_diff : ∀ y > 0, DifferentiableAt ℝ g y)
    (hg_ode : ∀ y > 0, y * (1 - y ^ 2) * deriv g y + (1 + D * y ^ 2) * g y = 1)
    (hg_bound : ∀ y > 0, 0 ≤ g y ∧ g y ≤ 1) :
    ∀ y > 0, g y ≤ (1 + (D / 3) * y ^ 2)⁻¹ := by
  let u : ℝ → ℝ := fun y => (1 + (D / 3) * y ^ 2)⁻¹
  let w : ℝ → ℝ := fun y => u y - g y
  have hu_pos : ∀ y : ℝ, 0 < 1 + (D / 3) * y ^ 2 := fun y => by
    have : 0 ≤ (D / 3) * y ^ 2 := by positivity
    linarith
  have hu_deriv : ∀ y : ℝ, HasDerivAt u (-(2 * (D / 3) * y) / (1 + (D / 3) * y ^ 2) ^ 2) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => 1 + (D / 3) * t ^ 2) (2 * (D / 3) * y) y := by
      have h := ((hasDerivAt_pow 2 y).const_mul (D / 3)).const_add (1 : ℝ)
      convert h using 1
      ring
    exact h1.inv (hu_pos y).ne'
  have hw_diff : ∀ y > 0, DifferentiableAt ℝ w y := fun y hy =>
    (hu_deriv y).differentiableAt.sub (hg_diff y hy)
  have hw_ode : ∀ y > 0, 0 ≤ y * (1 - y ^ 2) * deriv w y + (1 + D * y ^ 2) * w y := by
    intro y hy
    have hwd : HasDerivAt w (-(2 * (D / 3) * y) / (1 + (D / 3) * y ^ 2) ^ 2 - deriv g y) y :=
      (hu_deriv y).sub (hg_diff y hy).hasDerivAt
    rw [hwd.deriv]
    have hstep : y * (1 - y ^ 2) * (-(2 * (D / 3) * y) / (1 + (D / 3) * y ^ 2) ^ 2 - deriv g y) +
        (1 + D * y ^ 2) * (u y - g y) =
        (2 * (D / 3) * (1 + D / 3) * y ^ 4) / (1 + (D / 3) * y ^ 2) ^ 2 := by
      have hode := hg_ode y hy
      have hsplit : y * (1 - y ^ 2) * (-(2 * (D / 3) * y) / (1 + (D / 3) * y ^ 2) ^ 2 - deriv g y) +
          (1 + D * y ^ 2) * (u y - g y) =
          y * (1 - y ^ 2) * (-(2 * (D / 3) * y) / (1 + (D / 3) * y ^ 2) ^ 2) +
          (1 + D * y ^ 2) * u y - 1 := by
        linear_combination -hode
      rw [hsplit]
      dsimp only [u]
      have hpos := (hu_pos y).ne'
      field_simp [hpos]
      try ring
    rw [hstep]
    positivity
  have hw_abs_le : ∀ y > 0, |w y| ≤ 2 := by
    intro y hy
    have hu_le : u y ≤ 1 := by
      dsimp only [u]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
    have hu_nonneg : 0 ≤ u y := inv_nonneg.mpr (hu_pos y).le
    have ⟨hg0, hg1⟩ := hg_bound y hy
    exact abs_le.mpr ⟨by dsimp only [w]; linarith, by dsimp only [w]; linarith⟩
  let p : ℝ := -((D + 1) / 2)
  have hw_pos_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w y := by
    intro y hy
    let ϱ₁ : ℝ → ℝ := fun t => t * (1 - t ^ 2) ^ p
    have hϱ₁_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => ϱ₁ s * w s)
          ((1 - t ^ 2) ^ (p - 1) * (t * (1 - t ^ 2) * deriv w t + (1 + D * t ^ 2) * w t)) t := by
      intro t ht
      have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hbase : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
        convert h using 1
        ring
      have hpow := hbase.rpow_const (p := p) (Or.inl h1t.ne')
      have hϱ := (hasDerivAt_id t).mul hpow
      have hprod : HasDerivAt (fun s => ϱ₁ s * w s) _ t := hϱ.mul (hw_diff t ht.1).hasDerivAt
      convert hprod using 1
      simp only [Pi.mul_apply, id_eq]
      have hpow_eq : (1 - t ^ 2) ^ p = (1 - t ^ 2) ^ (p - 1) * (1 - t ^ 2) := by
        have := Real.rpow_add_one h1t.ne' (p - 1)
        have hsub : p - 1 + 1 = p := by ring
        rwa [hsub] at this
      dsimp only [ϱ₁, p] at hpow_eq ⊢
      rw [hpow_eq]
      ring
    have hmono : ∀ ε ∈ Set.Ioo (0 : ℝ) y, ϱ₁ ε * w ε ≤ ϱ₁ y * w y := by
      intro ε hε
      have hsub : Set.Icc ε y ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht =>
        ⟨lt_of_lt_of_le hε.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
      have hcont : ContinuousOn (fun s => ϱ₁ s * w s) (Set.Icc ε y) := fun t ht =>
        (hϱ₁_deriv t (hsub ht)).continuousAt.continuousWithinAt
      have hdiff_on : DifferentiableOn ℝ (fun s => ϱ₁ s * w s) (interior (Set.Icc ε y)) := fun t ht =>
        (hϱ₁_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt
      have hnonneg_deriv : ∀ t ∈ interior (Set.Icc ε y), 0 ≤ deriv (fun s => ϱ₁ s * w s) t := by
        intro t ht
        have ht01 := hsub (interior_subset ht)
        rw [(hϱ₁_deriv t ht01).deriv]
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht01.1, ht01.2]
        exact mul_nonneg (Real.rpow_nonneg h1t.le _) (hw_ode t ht01.1)
      exact (monotoneOn_of_deriv_nonneg (convex_Icc ε y) hcont hdiff_on hnonneg_deriv)
        ⟨le_refl ε, hε.2.le⟩ ⟨hε.2.le, le_refl y⟩ hε.2.le
    have hIoo_mem : Set.Ioo (0 : ℝ) y ∈ nhdsWithin 0 (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio y, isOpen_Iio, hy.1, fun x hx => ⟨hx.2, hx.1⟩⟩
    have htend0 : Tendsto (fun ε => ϱ₁ ε * w ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖ϱ₁ ε * w ε‖ ≤ 2 * ϱ₁ ε := by
        filter_upwards [hIoo_mem] with ε hε
        have h1ε : 0 < 1 - ε ^ 2 := by nlinarith [hε.1, hε.2, hy.2]
        have hϱ_pos : 0 < ϱ₁ ε := mul_pos hε.1 (Real.rpow_pos_of_pos h1ε _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hϱ_pos]
        nlinarith [hw_abs_le ε hε.1]
      have hϱ_cont : ContinuousAt ϱ₁ 0 := by
        have hbase : ContinuousAt (fun s : ℝ => 1 - s ^ 2) 0 :=
          (continuous_const.sub (continuous_id.pow 2)).continuousAt
        have h1 : (1 : ℝ) - (0 : ℝ) ^ 2 ≠ 0 := by norm_num
        exact continuousAt_id.mul (hbase.rpow_const (Or.inl h1))
      have hϱ_tend : Tendsto (fun ε => 2 * ϱ₁ ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
        have h0 : Tendsto (fun ε => 2 * ϱ₁ ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (2 * ϱ₁ 0)) :=
          (hϱ_cont.tendsto.const_mul 2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hval : 2 * ϱ₁ 0 = 0 := by dsimp only [ϱ₁]; ring
        rwa [hval] at h0
      exact squeeze_zero_norm' hev hϱ_tend
    have hle0 : 0 ≤ ϱ₁ y * w y :=
      le_of_tendsto htend0 (eventually_of_mem hIoo_mem hmono)
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hϱy_pos : 0 < ϱ₁ y := mul_pos hy.1 (Real.rpow_pos_of_pos h1y _)
    exact nonneg_of_mul_nonneg_right hle0 hϱy_pos
  have hw_pos_Ioi : ∀ y : ℝ, 1 < y → 0 ≤ w y := by
    intro y hy
    let ϱ₂ : ℝ → ℝ := fun t => t * (t ^ 2 - 1) ^ p
    have hϱ₂_deriv : ∀ t : ℝ, 1 < t →
        HasDerivAt (fun s => ϱ₂ s * w s)
          (-((t ^ 2 - 1) ^ (p - 1) * (t * (1 - t ^ 2) * deriv w t + (1 + D * t ^ 2) * w t))) t := by
      intro t ht
      have ht1 : 0 < t ^ 2 - 1 := by nlinarith
      have hbase : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * t) t := by
        have h := (hasDerivAt_pow 2 t).sub_const (1 : ℝ)
        convert h using 1
        ring
      have hpow := hbase.rpow_const (p := p) (Or.inl ht1.ne')
      have hϱ := (hasDerivAt_id t).mul hpow
      have hprod : HasDerivAt (fun s => ϱ₂ s * w s) _ t := hϱ.mul (hw_diff t (by linarith)).hasDerivAt
      convert hprod using 1
      simp only [Pi.mul_apply, id_eq]
      have hpow_eq : (t ^ 2 - 1) ^ p = (t ^ 2 - 1) ^ (p - 1) * (t ^ 2 - 1) := by
        have := Real.rpow_add_one ht1.ne' (p - 1)
        have hsub : p - 1 + 1 = p := by ring
        rwa [hsub] at this
      dsimp only [ϱ₂, p] at hpow_eq ⊢
      rw [hpow_eq]
      ring
    have hanti : ∀ M : ℝ, y < M → ϱ₂ M * w M ≤ ϱ₂ y * w y := by
      intro M hM
      have hsub : ∀ t ∈ Set.Icc y M, 1 < t := fun t ht => lt_of_lt_of_le hy ht.1
      have hcont : ContinuousOn (fun s => ϱ₂ s * w s) (Set.Icc y M) := fun t ht =>
        (hϱ₂_deriv t (hsub t ht)).continuousAt.continuousWithinAt
      have hdiff_on : DifferentiableOn ℝ (fun s => ϱ₂ s * w s) (interior (Set.Icc y M)) := fun t ht =>
        (hϱ₂_deriv t (hsub t (interior_subset ht))).differentiableAt.differentiableWithinAt
      have hnonpos_deriv : ∀ t ∈ interior (Set.Icc y M), deriv (fun s => ϱ₂ s * w s) t ≤ 0 := by
        intro t ht
        have ht1 := hsub t (interior_subset ht)
        rw [(hϱ₂_deriv t ht1).deriv]
        have ht_sq : 0 < t ^ 2 - 1 := by nlinarith
        exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg ht_sq.le _) (hw_ode t (by linarith)))
      exact (antitoneOn_of_deriv_nonpos (convex_Icc y M) hcont hdiff_on hnonpos_deriv)
        ⟨le_refl y, hM.le⟩ ⟨hM.le, le_refl M⟩ hM.le
    have htend_inf : Tendsto (fun M => ϱ₂ M * w M) atTop (𝓝 0) := by
      have hev : ∀ᶠ M : ℝ in atTop, ‖ϱ₂ M * w M‖ ≤ 2 * M⁻¹ := by
        filter_upwards [eventually_ge_atTop (max (y + 1) 2)] with M hM
        have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
        have hM_pos : 0 < M := by linarith
        have hM1 : 1 ≤ M := by linarith
        have hM_le : M ≤ M ^ 2 - 1 := by nlinarith
        have hp_le : p ≤ -2 := by dsimp only [p]; linarith
        have hϱ_pos : 0 < ϱ₂ M := mul_pos hM_pos (Real.rpow_pos_of_pos (by linarith) _)
        have hϱ_le : ϱ₂ M ≤ M⁻¹ := by
          dsimp only [ϱ₂]
          have h1 : (M ^ 2 - 1) ^ p ≤ M ^ p :=
            Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by linarith)
          have h2 : M ^ p ≤ M ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM1 hp_le
          calc M * (M ^ 2 - 1) ^ p ≤ M * M ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) hM_pos.le
            _ = M * (M ^ (2 : ℕ))⁻¹ := by
                rw [Real.rpow_neg hM_pos.le, Real.rpow_two]
            _ = M⁻¹ := by rw [sq, mul_inv, mul_inv_cancel_left₀ hM_pos.ne']
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hϱ_pos]
        have habs := hw_abs_le M hM_pos
        calc ϱ₂ M * |w M| ≤ ϱ₂ M * 2 := mul_le_mul_of_nonneg_left habs hϱ_pos.le
          _ ≤ M⁻¹ * 2 := mul_le_mul_of_nonneg_right hϱ_le (by norm_num)
          _ = 2 * M⁻¹ := by ring
      have htend2 : Tendsto (fun M : ℝ => 2 * M⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
      exact squeeze_zero_norm' hev htend2
    have hle0 : 0 ≤ ϱ₂ y * w y :=
      le_of_tendsto htend_inf ((eventually_gt_atTop y).mono hanti)
    have hy1 : 0 < y ^ 2 - 1 := by nlinarith
    have hϱy_pos : 0 < ϱ₂ y := mul_pos (by linarith) (Real.rpow_pos_of_pos hy1 _)
    exact nonneg_of_mul_nonneg_right hle0 hϱy_pos
  intro y hy
  have hw_nonneg : 0 ≤ w y := by
    rcases lt_trichotomy y 1 with hlt | rfl | hgt
    · exact hw_pos_Ioo y ⟨hy, hlt⟩
    · have hcont : ContinuousAt w 1 := (hw_diff 1 zero_lt_one).continuousAt
      exact ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))))
        (eventually_of_mem self_mem_nhdsWithin hw_pos_Ioi)
    · exact hw_pos_Ioi y hgt
  dsimp only [w, u] at hw_nonneg
  linarith

/-- **Lemma 3.1(c)**: For all `d ≥ 2` and all `k ∈ ℝ^d`, with `τ = (d + 2) / 12`,
`W(k) ≥ (2 ω_d / (d + 2)) * (τ ‖k‖² / (1 + τ ‖k‖²))`. -/
theorem lem_3_1_W_lower_bound (d : ℕ) (hd : 2 ≤ d) (k : Euc d) :
    let Winf : ℝ := 2 * unitBallVol d / ((d : ℝ) + 2)
    let τ : ℝ := ((d : ℝ) + 2) / 12
    Winf * (τ * ‖k‖ ^ 2 / (1 + τ * ‖k‖ ^ 2)) ≤ W_func k := by
  intro Winf τ
  by_cases hk0 : k = 0
  · subst hk0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div]
    exact W_func_nonneg 0
  · have hr_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    let e₀ : Euc d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀]
    have hk_eq : W_func k = W_func (‖k‖ • e₀) := by
      apply W_func_eq_of_norm_eq hd
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
    have hWinf_pos : 0 < Winf := by
      dsimp only [Winf]
      have := unitBallVol_pos d
      positivity
    have hg_bound : ∀ y > 0, 0 ≤ gW d y ∧ gW d y ≤ 1 := by
      intro y hy
      have hrep := W_func_eq_Winf_mul_one_sub_gW hd (r := 2 * y) (by linarith)
      have h2y : 2 * y / 2 = y := by ring
      rw [h2y] at hrep
      have h0 : 0 ≤ W_func ((2 * y) • e₀) := W_func_nonneg _
      have h1 : W_func ((2 * y) • e₀) ≤ Winf := W_func_le_Winf hd _
      dsimp only [e₀, Winf] at h0 h1 hWinf_pos
      rw [hrep] at h0 h1
      constructor
      · nlinarith
      · nlinarith
    have hD : (4 : ℝ) ≤ (d : ℝ) + 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hg_le := lem_3_1_ode_comparison hD
      (fun y hy => (gW_ode hd hy).1)
      (fun y hy => (gW_ode hd hy).2)
      hg_bound (‖k‖ / 2) (by linarith)
    have hrep := W_func_eq_Winf_mul_one_sub_gW hd hr_pos
    dsimp only [e₀] at hk_eq
    rw [hk_eq, hrep]
    have htau_eq : ((d : ℝ) + 2) / 3 * (‖k‖ / 2) ^ 2 = τ * ‖k‖ ^ 2 := by
      dsimp only [τ]; ring
    rw [htau_eq] at hg_le
    have h1_sub : τ * ‖k‖ ^ 2 / (1 + τ * ‖k‖ ^ 2) ≤ 1 - gW d (‖k‖ / 2) := by
      have hden : 0 < 1 + τ * ‖k‖ ^ 2 := by
        dsimp only [τ]; positivity
      have halg : τ * ‖k‖ ^ 2 / (1 + τ * ‖k‖ ^ 2) = 1 - (1 + τ * ‖k‖ ^ 2)⁻¹ := by
        field_simp [hden.ne']
        try ring
      linarith
    exact mul_le_mul_of_nonneg_left h1_sub hWinf_pos.le

end PolyaSums

end
