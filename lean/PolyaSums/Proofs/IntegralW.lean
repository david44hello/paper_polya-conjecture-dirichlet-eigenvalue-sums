-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.ZetaValues

/-!
# Lemma 4.2: Exact Radial Integrals of `W(s) / s²` and `W_N(s) / s²`

Proves Lemma 4.2 of the paper: with `ℓ_d = 2 ω_{d-1} / (d + 1)`,
- `∫_{s > 0} W(s e_1) / s² ds = (π² / 8) ℓ_d`
- `∫_{s > 0} W_N(s) / s² ds = ℓ_d`
as well as the basic properties of `W_N` (continuity, monotonicity, `W_N(s) = W_∞` for `s ≥ 2`,
and `W_N(s) ≤ C s³` for `0 ≤ s ≤ 1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

private def wnIntegrand (d : ℕ) (s : ℝ) : ℝ :=
  s ^ 2 * posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)

private lemma W_N_func_eq (d : ℕ) (r : ℝ) :
    W_N_func d r = (unitBallVol (d - 1) / 2) * ∫ s in (0 : ℝ)..r, wnIntegrand d s :=
  rfl

private lemma posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

private lemma wnIntegrand_nonneg (d : ℕ) (s : ℝ) : 0 ≤ wnIntegrand d s :=
  mul_nonneg (sq_nonneg s) (Real.rpow_nonneg (posPart_nonneg _) _)

private lemma wnIntegrand_continuous (d : ℕ) (hd : 2 ≤ d) : Continuous (wnIntegrand d) := by
  have hexp : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  unfold wnIntegrand posPart
  refine (continuous_pow 2).mul ?_
  have h1 : Continuous (fun s : ℝ => max (1 - s ^ 2 / 4) 0) :=
    (continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const
  exact h1.rpow_const (fun _ => Or.inr (le_of_lt hexp))

private lemma wnIntegrand_zero_of_two_le (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 2 ≤ s) :
    wnIntegrand d s = 0 := by
  unfold wnIntegrand posPart
  have hexp : ((d : ℝ) - 1) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  have hmax : max (1 - s ^ 2 / 4) 0 = 0 := by
    refine max_eq_right ?_
    have : 4 ≤ s ^ 2 := by nlinarith
    linarith
  rw [hmax, Real.zero_rpow hexp, mul_zero]

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  unfold unitBallVol
  refine ENNReal.toReal_pos ?_ ?_
  · exact ne_of_gt (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one)
  · exact measure_ball_ne_top

private lemma unitBallVol_nonneg (n : ℕ) : 0 ≤ unitBallVol n :=
  le_of_lt (unitBallVol_pos n)

private lemma unitBallVol_eq_formula (n : ℕ) :
    unitBallVol n = Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold unitBallVol
    have hball : Metric.ball (0 : Euc 0) 1 = {(0 : Euc 0)} := by
      ext x
      simp [Subsingleton.elim x 0]
    rw [hball]
    have hvol : volume ({(0 : Euc 0)} : Set (Euc 0)) = 1 := by
      have h := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        (MeasurableSet.singleton (0 : Euc 0)).nullMeasurableSet
      have hpre : (@WithLp.toLp 2 (Fin 0 → ℝ)) ⁻¹' {(0 : Euc 0)} = Set.univ := by
        ext x
        simp [Subsingleton.elim (WithLp.toLp 2 x) 0]
      rw [hpre] at h
      have huniv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := Measure.pi_empty_univ _
      rw [huniv] at h
      exact h.symm
    rw [hvol]
    simp [Real.Gamma_one]
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    unfold unitBallVol
    rw [EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal]
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_nonneg_of_nonneg (by positivity))

/-- `W_N_func d` is continuous on `[0, ∞)`, monotone on `[0, ∞)`, nonnegative, and bounded. -/
theorem W_N_func_continuous (d : ℕ) (hd : 2 ≤ d) : Continuous (W_N_func d) := by
  have hcont : Continuous (wnIntegrand d) := wnIntegrand_continuous d hd
  have hprim : Continuous (fun r : ℝ => ∫ s in (0 : ℝ)..r, wnIntegrand d s) :=
    intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
  have hmul : Continuous (fun r : ℝ => (unitBallVol (d - 1) / 2) * ∫ s in (0 : ℝ)..r, wnIntegrand d s) :=
    continuous_const.mul hprim
  exact hmul

theorem W_N_func_nonneg (d : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ W_N_func d r := by
  rw [W_N_func_eq]
  refine mul_nonneg (div_nonneg (unitBallVol_nonneg _) (by norm_num)) ?_
  exact intervalIntegral.integral_nonneg hr (fun s _ => wnIntegrand_nonneg d s)

private lemma wnIntegrand_zero_integrable_0_2 :
    IntervalIntegrable (wnIntegrand 0) volume 0 2 := by
  have hdom : IntervalIntegrable (fun s : ℝ => 8 * (2 - s) ^ (-(1 : ℝ) / 2)) volume 0 2 := by
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 2)) volume 0 2 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun s : ℝ => (2 - s) ^ (-(1 : ℝ) / 2)) volume 0 2 := by
      have := (h1.comp_sub_left 2).symm
      simpa using this
    exact h2.const_mul 8
  have hmeas : AEStronglyMeasurable (wnIntegrand 0) (volume.restrict (Set.uIoc 0 2)) := by
    unfold wnIntegrand posPart
    fun_prop
  refine hdom.mono_fun hmeas ?_
  change ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 2)),
    ‖wnIntegrand 0 s‖ ≤ ‖8 * (2 - s) ^ (-(1 : ℝ) / 2)‖
  rw [ae_restrict_iff' measurableSet_uIoc]
  have hne2 : ∀ᵐ s : ℝ, s ≠ 2 := by
    rw [ae_iff]
    simp
  filter_upwards [hne2] with s hsne2 hs
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
  have hs0 : 0 ≤ s := le_of_lt hs.1
  have hs2 : s < 2 := lt_of_le_of_ne hs.2 hsne2
  rw [Real.norm_of_nonneg (wnIntegrand_nonneg 0 s)]
  have hrhs_nn : 0 ≤ 8 * (2 - s) ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)
  rw [Real.norm_of_nonneg hrhs_nn]
  unfold wnIntegrand posPart
  have h1s : 0 < 1 - s ^ 2 / 4 := by nlinarith
  rw [max_eq_left (le_of_lt h1s)]
  have hexp : ((0 : ℕ) : ℝ) - 1 = -1 := by norm_num
  rw [hexp]
  have hbound_base : (2 - s) / 4 ≤ 1 - s ^ 2 / 4 := by
    have : (2 - s) / 4 * (2 + s) = 1 - s ^ 2 / 4 := by ring
    nlinarith
  have hrpow_le : (1 - s ^ 2 / 4) ^ ((-1 : ℝ) / 2) ≤ ((2 - s) / 4) ^ ((-1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hbound_base (by norm_num)
  have hdiv_rpow : ((2 - s) / 4) ^ ((-1 : ℝ) / 2) = 2 * (2 - s) ^ (-(1 : ℝ) / 2) := by
    rw [Real.div_rpow (by linarith) (by norm_num)]
    have h4 : (4 : ℝ) ^ ((-1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4]
    ring_nf
  have hs_sq : s ^ 2 ≤ 4 := by nlinarith
  calc s ^ 2 * (1 - s ^ 2 / 4) ^ ((-1 : ℝ) / 2)
      ≤ 4 * ((2 - s) / 4) ^ ((-1 : ℝ) / 2) := by
        nlinarith [Real.rpow_nonneg (le_of_lt h1s) ((-1 : ℝ) / 2)]
    _ = 8 * (2 - s) ^ (-(1 : ℝ) / 2) := by
        rw [hdiv_rpow]; ring

private lemma wnIntegrand_zero_intervalIntegrable (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (wnIntegrand 0) volume a b := by
  have h0B : ∀ B : ℝ, 0 ≤ B → IntervalIntegrable (wnIntegrand 0) volume 0 B := by
    intro B hB
    rcases le_or_gt B 2 with hB2 | hB2
    · exact wnIntegrand_zero_integrable_0_2.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hB, hB2⟩))
    · refine wnIntegrand_zero_integrable_0_2.trans ?_
      have hzero : ∀ s ∈ Set.uIoc 2 B, wnIntegrand 0 s = 0 := by
        intro s hs
        rw [Set.uIoc_of_le (le_of_lt hB2)] at hs
        unfold wnIntegrand posPart
        have hle : 1 - s ^ 2 / 4 ≤ 0 := by
          have : 4 < s ^ 2 := by nlinarith [hs.1]
          linarith
        rw [max_eq_right hle, Real.zero_rpow (by norm_num), mul_zero]
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hB2)]
      refine (integrableOn_zero (s := Set.Ioc 2 B) (μ := volume)).congr_fun (fun s hs => ?_) measurableSet_Ioc
      symm
      exact hzero s (by rwa [Set.uIoc_of_le (le_of_lt hB2)])
  exact (h0B b (ha.trans hab)).mono_set (by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
    exact Set.Icc_subset_Icc ha (le_refl b))

theorem W_N_func_mono (d : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    W_N_func d r₁ ≤ W_N_func d r₂ := by
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · rw [W_N_func_eq, W_N_func_eq]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (unitBallVol_nonneg _) (by norm_num))
      have hint1 := wnIntegrand_zero_intervalIntegrable 0 r₁ (le_refl 0) hr₁
      have hint2 := wnIntegrand_zero_intervalIntegrable r₁ r₂ hr₁ h
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hnn : 0 ≤ ∫ s in r₁..r₂, wnIntegrand 0 s :=
        intervalIntegral.integral_nonneg h (fun s _ => wnIntegrand_nonneg 0 s)
      linarith
    · have h1 : ∀ r : ℝ, W_N_func 1 r = (unitBallVol 0 / 2) * ∫ s in (0 : ℝ)..r, s ^ 2 := by
        intro r
        unfold W_N_func
        norm_num
      rw [h1 r₁, h1 r₂]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (unitBallVol_nonneg _) (by norm_num))
      have hint1 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 r₁ :=
        (continuous_pow 2).intervalIntegrable 0 r₁
      have hint2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume r₁ r₂ :=
        (continuous_pow 2).intervalIntegrable r₁ r₂
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hnn : 0 ≤ ∫ s in r₁..r₂, s ^ 2 :=
        intervalIntegral.integral_nonneg h (fun s _ => sq_nonneg s)
      linarith
  · rw [W_N_func_eq, W_N_func_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (unitBallVol_nonneg _) (by norm_num))
    have hcont := wnIntegrand_continuous d hd2
    have hint1 : IntervalIntegrable (wnIntegrand d) volume 0 r₁ := hcont.intervalIntegrable 0 r₁
    have hint2 : IntervalIntegrable (wnIntegrand d) volume r₁ r₂ := hcont.intervalIntegrable r₁ r₂
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnn : 0 ≤ ∫ s in r₁..r₂, wnIntegrand d s :=
      intervalIntegral.integral_nonneg h (fun s _ => wnIntegrand_nonneg d s)
    linarith

theorem W_N_func_pos (d : ℕ) (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) : 0 < W_N_func d r := by
  let r₀ := min r 2
  have hr₀_pos : 0 < r₀ := lt_min hr (by norm_num)
  have hr₀_le_r : r₀ ≤ r := min_le_left r 2
  have hr₀_le_2 : r₀ ≤ 2 := min_le_right r 2
  refine lt_of_lt_of_le ?_ (W_N_func_mono d (le_of_lt hr₀_pos) hr₀_le_r)
  rw [W_N_func_eq]
  refine mul_pos (div_pos (unitBallVol_pos _) (by norm_num)) ?_
  have hcont := wnIntegrand_continuous d hd
  refine intervalIntegral.integral_pos hr₀_pos hcont.continuousOn
    (fun s _ => wnIntegrand_nonneg d s) ?_
  refine ⟨r₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  unfold wnIntegrand posPart
  refine mul_pos (sq_pos_of_pos (by linarith)) ?_
  refine Real.rpow_pos_of_pos ?_ _
  refine lt_max_of_lt_left ?_
  have : (r₀ / 2) ^ 2 < 4 := by nlinarith
  linarith

private lemma real_beta_half (a : ℝ) (ha : 0 ≤ a) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2) * (1 - t) ^ a) =
      Real.Gamma (3 / 2) * Real.Gamma (a + 1) / Real.Gamma (a + 5 / 2) := by
  let u : ℂ := (3 : ℂ) / 2
  let v : ℂ := (a : ℂ) + 1
  have hu : 0 < u.re := by simp [u]
  have hv : 0 < v.re := by simp [v]; linarith
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv
  have hre : (Complex.betaIntegral u v).re =
      ∫ t : ℝ in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2) * (1 - t) ^ a := by
    unfold Complex.betaIntegral
    have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) volume 0 1 :=
      Complex.betaIntegral_convergent hu hv
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hre_int
    rw [← hre_int]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ 1 := by
      refine Eventually.and ?_ ?_ <;> (rw [ae_iff]; simp)
    filter_upwards [hne] with t ⟨ht0, ht1⟩ ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_pos : 0 < t := lt_of_le_of_ne (le_of_lt ht.1) ht0.symm
    have h1t_pos : 0 < 1 - t := by
      have : t < 1 := lt_of_le_of_ne ht.2 ht1
      linarith
    have hu1 : u - 1 = (((1 : ℝ) / 2 : ℝ) : ℂ) := by dsimp [u]; norm_num
    have hv1 : v - 1 = (a : ℂ) := by simp [v]
    rw [hu1, hv1]
    have h1 : (t : ℂ) ^ (((1 : ℝ) / 2 : ℝ) : ℂ) = ((t ^ ((1 : ℝ) / 2) : ℝ) : ℂ) :=
      (Complex.ofReal_cpow (le_of_lt ht_pos) _).symm
    have h2 : (1 - (t : ℂ)) ^ (a : ℂ) = (((1 - t) ^ a : ℝ) : ℂ) := by
      have hsub : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
      rw [hsub]
      exact (Complex.ofReal_cpow (le_of_lt h1t_pos) a).symm
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hGamma_u : Complex.Gamma u = (Real.Gamma (3 / 2) : ℂ) := by
    have : u = ((3 / 2 : ℝ) : ℂ) := by dsimp [u]; push_cast; norm_num
    rw [this, Complex.Gamma_ofReal]
  have hGamma_v : Complex.Gamma v = (Real.Gamma (a + 1) : ℂ) := by
    have : v = ((a + 1 : ℝ) : ℂ) := by simp [v]
    rw [this, Complex.Gamma_ofReal]
  have hGamma_uv : Complex.Gamma (u + v) = (Real.Gamma (a + 5 / 2) : ℂ) := by
    have : u + v = ((a + 5 / 2 : ℝ) : ℂ) := by
      dsimp [u, v]
      push_cast
      ring
    rw [this, Complex.Gamma_ofReal]
  rw [hGamma_u, hGamma_v, hGamma_uv] at hbeta
  have hbeta_re := congr_arg Complex.re hbeta
  simp only [← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hbeta_re
  rw [hre] at hbeta_re
  have hGpos : Real.Gamma (a + 5 / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  rw [eq_div_iff hGpos, mul_comm]
  exact hbeta_re.symm

private lemma integral_wnIntegrand_two (d : ℕ) (hd : 2 ≤ d) :
    (∫ s in (0 : ℝ)..2, wnIntegrand d s) =
      4 * (∫ t : ℝ in (0 : ℝ)..1, t ^ ((1 : ℝ) / 2) * (1 - t) ^ (((d : ℝ) - 1) / 2)) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha_pos : 0 < a := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    dsimp [a]; linarith
  have hstep1 : (∫ s in (0 : ℝ)..2, wnIntegrand d s) =
      ∫ s in (0 : ℝ)..2, s ^ 2 * (1 - s ^ 2 / 4) ^ a := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    unfold wnIntegrand posPart
    have : 0 ≤ 1 - s ^ 2 / 4 := by
      have : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
      linarith
    rw [max_eq_left this]
  rw [hstep1]
  -- Define primitive `F(t) = ∫ u in 0..t, 4 * (u^(1/2) * (1 - u)^a)` and use FTC on `F(s^2 / 4)`!
  let f : ℝ → ℝ := fun t => 4 * (t ^ ((1 : ℝ) / 2) * (1 - t) ^ a)
  have hf_cont : Continuous f := by
    dsimp [f]
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · exact Real.continuous_rpow_const (by norm_num)
    · exact (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (le_of_lt ha_pos))
  let F : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, f u
  let G : ℝ → ℝ := fun s => F (s ^ 2 / 4)
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt G (s ^ 2 * (1 - s ^ 2 / 4) ^ a) s := by
    intro s hs
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
    have hF : HasDerivAt F (f (s ^ 2 / 4)) (s ^ 2 / 4) :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    have hg : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (s / 2) s := by
      convert (hasDerivAt_pow 2 s).div_const 4 using 1
      ring
    have hcomp : HasDerivAt G (f (s ^ 2 / 4) * (s / 2)) s := by
      change HasDerivAt (F ∘ fun x : ℝ => x ^ 2 / 4) (f (s ^ 2 / 4) * (s / 2)) s
      exact HasDerivAt.comp s hF hg
    refine hcomp.congr_deriv ?_
    dsimp [f]
    have hsq : (s ^ 2 / 4) ^ ((1 : ℝ) / 2) = s / 2 := by
      rw [← Real.sqrt_eq_rpow, show s ^ 2 / 4 = (s / 2) ^ 2 by ring,
        Real.sqrt_sq (by linarith [hs.1])]
    rw [hsq]
    ring
  have hint : IntervalIntegrable (fun s : ℝ => s ^ 2 * (1 - s ^ 2 / 4) ^ a) volume 0 2 := by
    have hc : Continuous (fun s : ℝ => s ^ 2 * (1 - s ^ 2 / 4) ^ a) :=
      (continuous_pow 2).mul ((continuous_const.sub ((continuous_pow 2).div_const 4)).rpow_const
        (fun _ => Or.inr (le_of_lt ha_pos)))
    exact hc.intervalIntegrable 0 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
  dsimp [G, F, f]
  have h0 : (0 : ℝ) ^ 2 / 4 = 0 := by norm_num
  have h2 : (2 : ℝ) ^ 2 / 4 = 1 := by norm_num
  rw [h0, h2, intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_const_mul]

/-- For `r ≥ 2`, `W_N(r) = W_∞ = 2 ω_d / (d + 2)`. -/
theorem W_N_func_eq_Winf_of_two_le (d : ℕ) (hd : 2 ≤ d) {r : ℝ} (hr : 2 ≤ r) :
    W_N_func d r = 2 * unitBallVol d / ((d : ℝ) + 2) := by
  have hcut : W_N_func d r = W_N_func d 2 := by
    rw [W_N_func_eq, W_N_func_eq]
    congr 1
    have hcont := wnIntegrand_continuous d hd
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 r)]
    have hzero : (∫ s in (2 : ℝ)..r, wnIntegrand d s) = 0 := by
      have : ∀ s ∈ Set.uIcc 2 r, wnIntegrand d s = 0 := by
        intro s hs
        rw [Set.uIcc_of_le hr] at hs
        exact wnIntegrand_zero_of_two_le d hd hs.1
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    linarith
  rw [hcut, W_N_func_eq, integral_wnIntegrand_two d hd]
  have ha_nonneg : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    linarith
  rw [real_beta_half (((d : ℝ) - 1) / 2) ha_nonneg]
  rw [unitBallVol_eq_formula (d - 1), unitBallVol_eq_formula d]
  have hd1_le : 1 ≤ d := by omega
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hd1_le
  rw [hd1_cast]
  have hpow : Real.sqrt Real.pi ^ d = Real.sqrt Real.pi ^ (d - 1) * Real.sqrt Real.pi := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1_le, pow_succ]
  rw [hpow]
  have hG32 : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [hG32]
  have ha52 : ((d : ℝ) - 1) / 2 + 5 / 2 = ((d : ℝ) / 2 + 1) + 1 := by ring
  have hd2_half_pos : 0 < (d : ℝ) / 2 + 1 := by positivity
  rw [ha52, Real.Gamma_add_one (ne_of_gt hd2_half_pos)]
  set G1 := Real.Gamma (((d : ℝ) - 1) / 2 + 1)
  set G2 := Real.Gamma ((d : ℝ) / 2 + 1)
  have hG1_ne : G1 ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG2_ne : G2 ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hd2_half_pos)
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd2_half_ne : (d : ℝ) / 2 + 1 ≠ 0 := ne_of_gt hd2_half_pos
  field_simp [hG1_ne, hG2_ne, hd2_ne, hd2_half_ne]
  ring

/-- Eq. (2.12): `W_N(r) ≤ C r³` for `0 ≤ r ≤ 1`. -/
theorem W_N_func_small_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → W_N_func d r ≤ C * r ^ 3 := by
  refine ⟨unitBallVol (d - 1) / 6, div_pos (unitBallVol_pos _) (by norm_num), ?_⟩
  intro r hr0 hr1
  rw [W_N_func_eq]
  have hle : (∫ s in (0 : ℝ)..r, wnIntegrand d s) ≤ ∫ s in (0 : ℝ)..r, s ^ 2 := by
    refine intervalIntegral.integral_mono_on hr0
      ((wnIntegrand_continuous d hd).intervalIntegrable 0 r)
      ((continuous_pow 2).intervalIntegrable 0 r) ?_
    intro s hs
    unfold wnIntegrand
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2.trans hr1
    have hpos : posPart (1 - s ^ 2 / 4) ≤ 1 := by
      unfold posPart
      refine max_le ?_ (by norm_num)
      have : 0 ≤ s ^ 2 / 4 := div_nonneg (sq_nonneg s) (by norm_num)
      linarith
    have hexp : 0 ≤ ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    have hrpow : posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
      Real.rpow_le_one (posPart_nonneg _) hpos hexp
    exact mul_le_of_le_one_right (sq_nonneg s) hrpow
  have hint : (∫ s in (0 : ℝ)..r, s ^ 2) = r ^ 3 / 3 := by
    rw [integral_pow]
    ring
  calc (unitBallVol (d - 1) / 2) * (∫ s in (0 : ℝ)..r, wnIntegrand d s)
      ≤ (unitBallVol (d - 1) / 2) * (∫ s in (0 : ℝ)..r, s ^ 2) :=
        mul_le_mul_of_nonneg_left hle (div_nonneg (unitBallVol_nonneg _) (by norm_num))
    _ = (unitBallVol (d - 1) / 6) * r ^ 3 := by rw [hint]; ring

private lemma integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => (1 : ℝ) / s ^ 2) (Set.Ioi a) := by
  have hrpow : IntegrableOn (fun s : ℝ => s ^ (-(2 : ℝ))) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  refine hrpow.congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs_pos : 0 < s := ha.trans hs
  change s ^ (-(2 : ℝ)) = (1 : ℝ) / s ^ 2
  rw [Real.rpow_neg (le_of_lt hs_pos), Real.rpow_two, one_div]

private lemma integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ s in Set.Ioi a, (1 : ℝ) / s ^ 2) = 1 / a := by
  have hrpow := integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) ha
  have hcongr : (∫ s in Set.Ioi a, (1 : ℝ) / s ^ 2) = ∫ s in Set.Ioi a, s ^ (-(2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs_pos : 0 < s := ha.trans hs
    change (1 : ℝ) / s ^ 2 = s ^ (-(2 : ℝ))
    rw [Real.rpow_neg (le_of_lt hs_pos), Real.rpow_two, one_div]
  rw [hcongr, hrpow]
  have h1 : -(2 : ℝ) + 1 = -1 := by norm_num
  rw [h1, Real.rpow_neg_one]
  ring

private lemma integrableOn_WN_div_sq (d : ℕ) (hd : 2 ≤ d) :
    IntegrableOn (fun s : ℝ => W_N_func d s / s ^ 2) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_two).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC_pos, hC_bound⟩ := W_N_func_small_le d hd
    let M : ℝ := max C (W_N_func d 2)
    have hdom : IntegrableOn (fun _ : ℝ => M) (Set.Ioc (0 : ℝ) 2) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hcont_on : ContinuousOn (fun s : ℝ => W_N_func d s / s ^ 2) (Set.Ioc 0 2) :=
      (W_N_func_continuous d hd).continuousOn.div (continuous_pow 2).continuousOn
        (fun s hs => ne_of_gt (sq_pos_of_pos hs.1))
    have hmeas : AEStronglyMeasurable (fun s : ℝ => W_N_func d s / s ^ 2)
        (volume.restrict (Set.Ioc 0 2)) :=
      hcont_on.aestronglyMeasurable measurableSet_Ioc
    refine hdom.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    have hs_pos : 0 < s := hs.1
    have hs_le2 : s ≤ 2 := hs.2
    have hnn : 0 ≤ W_N_func d s / s ^ 2 :=
      div_nonneg (W_N_func_nonneg d (le_of_lt hs_pos)) (sq_nonneg s)
    rw [Real.norm_of_nonneg hnn]
    rcases le_or_gt s 1 with hs1 | hs1
    · have hb := hC_bound s (le_of_lt hs_pos) hs1
      calc W_N_func d s / s ^ 2
          ≤ (C * s ^ 3) / s ^ 2 := div_le_div_of_nonneg_right hb (sq_nonneg s)
        _ = C * s := by field_simp
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hs1 (le_of_lt hC_pos)
        _ = C := mul_one C
        _ ≤ M := le_max_left _ _
    · have hmono : W_N_func d s ≤ W_N_func d 2 :=
        W_N_func_mono d (le_of_lt hs_pos) hs_le2
      have hs_sq_ge : (1 : ℝ) ≤ s ^ 2 := by nlinarith
      calc W_N_func d s / s ^ 2
          ≤ W_N_func d 2 / s ^ 2 := div_le_div_of_nonneg_right hmono (sq_nonneg s)
        _ ≤ W_N_func d 2 / 1 :=
            div_le_div_of_nonneg_left (W_N_func_nonneg d zero_le_two) zero_lt_one hs_sq_ge
        _ = W_N_func d 2 := div_one _
        _ ≤ M := le_max_right _ _
  · have hdom : IntegrableOn (fun s : ℝ => W_N_func d 2 * ((1 : ℝ) / s ^ 2)) (Set.Ioi (2 : ℝ)) :=
      (integrableOn_inv_sq_Ioi (by norm_num : (0 : ℝ) < 2)).const_mul (W_N_func d 2)
    refine hdom.congr_fun (fun s hs => ?_) measurableSet_Ioi
    dsimp only
    have hs2 : 2 ≤ s := le_of_lt hs
    have heq : W_N_func d s = W_N_func d 2 := by
      rw [W_N_func_eq_Winf_of_two_le d hd hs2, W_N_func_eq_Winf_of_two_le d hd (le_refl 2)]
    rw [heq, mul_one_div]

private lemma integral_t_mul_one_sub_rpow (d : ℕ) (hd : 2 ≤ d) :
    (∫ t in (0 : ℝ)..2, t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
      4 / ((d : ℝ) + 1) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha_pos : 0 < a := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    dsimp [a]; linarith
  have ha1_pos : 0 < a + 1 := by linarith
  let F : ℝ → ℝ := fun t => -2 / (a + 1) * (1 - t ^ 2 / 4) ^ (a + 1)
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivAt F (t * (1 - t ^ 2 / 4) ^ a) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_two] at ht
    have hg : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 4) (-t / 2) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 4) using 1
      ring
    have hbase : 1 - t ^ 2 / 4 ≠ 0 ∨ 1 ≤ a + 1 := Or.inr (by linarith)
    have hrpow := HasDerivAt.rpow_const hg hbase
    have hmul := hrpow.const_mul (-2 / (a + 1))
    convert hmul using 1
    have hsub : a + 1 - 1 = a := by ring
    rw [hsub]
    have ha1_ne : a + 1 ≠ 0 := ne_of_gt ha1_pos
    field_simp [ha1_ne]
  have hint : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2 / 4) ^ a) volume 0 2 := by
    have hc : Continuous (fun t : ℝ => t * (1 - t ^ 2 / 4) ^ a) :=
      continuous_id.mul ((continuous_const.sub ((continuous_pow 2).div_const 4)).rpow_const
        (fun _ => Or.inr (le_of_lt ha_pos)))
    exact hc.intervalIntegrable 0 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp [F]
  have h2 : (1 : ℝ) - 2 ^ 2 / 4 = 0 := by norm_num
  have h0 : (1 : ℝ) - 0 ^ 2 / 4 = 1 := by norm_num
  rw [h2, h0, Real.zero_rpow (ne_of_gt ha1_pos), Real.one_rpow]
  have ha1_eq : a + 1 = ((d : ℝ) + 1) / 2 := by dsimp [a]; ring
  rw [ha1_eq]
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1_ne]
  ring

/-- **Lemma 4.2 (Neumann integral)**: `∫_{s > 0} W_N(s) / s² ds = 2 ω_{d-1} / (d + 1)`. -/
theorem lem_4_2_WN_integral (d : ℕ) (hd : 2 ≤ d) :
    IntegrableOn (fun s : ℝ => W_N_func d s / s ^ 2) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), W_N_func d s / s ^ 2) =
      2 * unitBallVol (d - 1) / ((d : ℝ) + 1) := by
  have hint : IntegrableOn (fun s : ℝ => W_N_func d s / s ^ 2) (Set.Ioi 0) :=
    integrableOn_WN_div_sq d hd
  refine ⟨hint, ?_⟩
  -- Use Tonelli (`lintegral_lintegral_swap`) on `(s, t) ∈ Ioi 0 × Ioi 0` for the indicator of `t < s`!
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    if t < s then ENNReal.ofReal (wnIntegrand d t / s ^ 2) else 0
  have hmeas_K : AEMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable ?_
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp
      (((wnIntegrand_continuous d hd).measurable.comp measurable_snd).div
        ((continuous_pow 2).measurable.comp measurable_fst))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hmeas_K
  -- Evaluate LHS of `hswap`: `∫⁻ s > 0, ENNReal.ofReal (∫ t in 0..s, wnIntegrand d t / s^2)`
  have hlhs : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), K s t) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs_pos : 0 < s := hs
    have hae_K : (fun t : ℝ => K s t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun t : ℝ => (Set.Ioc 0 s).indicator
          (fun u => ENNReal.ofReal (wnIntegrand d u / s ^ 2)) t) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
      have hnes : ∀ᵐ t : ℝ, t ≠ s := by rw [ae_iff]; simp
      filter_upwards [hnes] with t hts ht_pos
      dsimp [K]
      by_cases hlt : t < s
      · have hmem : t ∈ Set.Ioc 0 s := ⟨ht_pos, le_of_lt hlt⟩
        rw [if_pos hlt, Set.indicator_of_mem hmem]
      · have hnot : t ∉ Set.Ioc 0 s := fun hm => hlt (lt_of_le_of_ne hm.2 hts)
        rw [if_neg hlt, Set.indicator_of_notMem hnot]
    rw [lintegral_congr_ae hae_K]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hsub : Set.Ioc 0 s ∩ Set.Ioi 0 = Set.Ioc 0 s :=
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self
    rw [hsub]
    have hint_t : IntegrableOn (fun u => wnIntegrand d u / s ^ 2) (Set.Ioc 0 s) :=
      (((wnIntegrand_continuous d hd).div_const (s ^ 2)).intervalIntegrable 0 s).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_of_all _ (fun u => div_nonneg (wnIntegrand_nonneg d u) (sq_nonneg s)))]
    rw [← intervalIntegral.integral_of_le (le_of_lt hs_pos), intervalIntegral.integral_div]
  -- Evaluate RHS of `hswap`: `∫⁻ t > 0, ENNReal.ofReal (wnIntegrand d t / t)`
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), K s t) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ s in Set.Ioi (0 : ℝ), K s t) = ENNReal.ofReal (wnIntegrand d t / t) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hae_s : (fun s : ℝ => K s t) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (fun s : ℝ => (Set.Ioi t).indicator
            (fun u => ENNReal.ofReal (wnIntegrand d t * ((1 : ℝ) / u ^ 2))) s) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with s _
        dsimp [K]
        by_cases hlt : t < s
        · have hmem : s ∈ Set.Ioi t := hlt
          rw [if_pos hlt, Set.indicator_of_mem hmem, div_eq_mul_one_div]
        · have hnot : s ∉ Set.Ioi t := hlt
          rw [if_neg hlt, Set.indicator_of_notMem hnot]
      rw [lintegral_congr_ae hae_s, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      have hsub : Set.Ioi t ∩ Set.Ioi 0 = Set.Ioi t :=
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (le_of_lt ht_pos))
      rw [hsub]
      have hint_s : IntegrableOn (fun u : ℝ => wnIntegrand d t * ((1 : ℝ) / u ^ 2)) (Set.Ioi t) :=
        (integrableOn_inv_sq_Ioi ht_pos).const_mul (wnIntegrand d t)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_of_all _ (fun u => mul_nonneg (wnIntegrand_nonneg d t) (div_nonneg zero_le_one (sq_nonneg u))))]
      rw [integral_const_mul, integral_inv_sq_Ioi ht_pos, mul_one_div]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_two).symm
    rw [hsplit, lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    have hzero2 : (∫⁻ t in Set.Ioi (2 : ℝ), ENNReal.ofReal (wnIntegrand d t / t)) = 0 := by
      have : ∀ t ∈ Set.Ioi (2 : ℝ), ENNReal.ofReal (wnIntegrand d t / t) = 0 := by
        intro t ht
        rw [wnIntegrand_zero_of_two_le d hd (le_of_lt ht), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_zero]
    rw [hzero2, add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    have ht_ne : t ≠ 0 := ne_of_gt ht.1
    unfold wnIntegrand posPart
    have h1t : 0 ≤ 1 - t ^ 2 / 4 := by
      have : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
      linarith
    rw [max_eq_left h1t]
    congr 1
    field_simp
  -- Combine `hlhs`, `hrhs`, and `hswap` and convert back to Bochner integrals!
  rw [hlhs, hrhs] at hswap
  have hc_ne : unitBallVol (d - 1) / 2 ≠ 0 :=
    ne_of_gt (div_pos (unitBallVol_pos _) (by norm_num))
  have hint_raw : IntegrableOn (fun s : ℝ => (∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2)
      (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun s : ℝ => (unitBallVol (d - 1) / 2)⁻¹ * (W_N_func d s / s ^ 2))
        (Set.Ioi (0 : ℝ)) := hint.const_mul ((unitBallVol (d - 1) / 2)⁻¹)
    refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioi
    dsimp only
    rw [W_N_func_eq]
    have hu_ne : unitBallVol (d - 1) ≠ 0 := ne_of_gt (unitBallVol_pos _)
    field_simp [hu_ne]
  have hbochner_lhs : ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ),
      (∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2) := by
    refine ofReal_integral_eq_lintegral_ofReal hint_raw ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    exact div_nonneg (intervalIntegral.integral_nonneg (le_of_lt hs)
      (fun u _ => wnIntegrand_nonneg d u)) (sq_nonneg s)
  have hint_rhs : IntegrableOn (fun t : ℝ => t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2))
      (Set.Ioc (0 : ℝ) 2) := by
    have hexp : 0 < ((d : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      linarith
    have hc : Continuous (fun t : ℝ => t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) :=
      continuous_id.mul ((continuous_const.sub ((continuous_pow 2).div_const 4)).rpow_const
        (fun _ => Or.inr (le_of_lt hexp)))
    exact (hc.intervalIntegrable 0 2).1
  have hbochner_rhs : ENNReal.ofReal (∫ t in (0 : ℝ)..2,
      t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 2, ENNReal.ofReal (t * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 1) / 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_two]
    refine ofReal_integral_eq_lintegral_ofReal hint_rhs ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have h1t : 0 ≤ 1 - t ^ 2 / 4 := by
      have : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
      linarith
    exact mul_nonneg (le_of_lt ht.1) (Real.rpow_nonneg h1t _)
  rw [← hbochner_lhs, ← hbochner_rhs] at hswap
  have hlhs_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), (∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2 := by
    refine setIntegral_nonneg measurableSet_Ioi (fun s hs => ?_)
    exact div_nonneg (intervalIntegral.integral_nonneg (le_of_lt hs)
      (fun u _ => wnIntegrand_nonneg d u)) (sq_nonneg s)
  have hrhs_val := integral_t_mul_one_sub_rpow d hd
  rw [hrhs_val] at hswap
  have hrhs_nn : (0 : ℝ) ≤ 4 / ((d : ℝ) + 1) := by positivity
  have heq_raw : (∫ s in Set.Ioi (0 : ℝ), (∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2) =
      4 / ((d : ℝ) + 1) := by
    have := congr_arg ENNReal.toReal hswap
    rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal hrhs_nn] at this
  have hWN_eq : (∫ s in Set.Ioi (0 : ℝ), W_N_func d s / s ^ 2) =
      (unitBallVol (d - 1) / 2) *
        (∫ s in Set.Ioi (0 : ℝ), (∫ t in (0 : ℝ)..s, wnIntegrand d t) / s ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
    rw [W_N_func_eq, mul_div_assoc]
  rw [hWN_eq, heq_raw]
  have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Series and 2D kernel integral `C_0 = π² / 8` for Lemma 4.2 (Dirichlet integral) -/

private lemma tsum_odd_inv_sq :
    Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) ∧
    (∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 8 := by
  have hzeta : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hzeta.summable
  have hpart : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) +
      (1 / 4 : ℝ) * (∑ m ∈ Finset.range N, (1 : ℝ) / (m : ℝ) ^ 2) =
      ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [h2k, Finset.sum_range_succ, Finset.sum_range_succ]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hev : (1 / 4 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) = (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ 2 := by
        push_cast; ring
      have hod : (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2 = (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; ring
      linarith
  have ht2N : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 6)) :=
    hzeta.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' (by omega : 0 < 2))
  have htN : Tendsto (fun N : ℕ => (1 / 4 : ℝ) * ∑ m ∈ Finset.range N, (1 : ℝ) / (m : ℝ) ^ 2)
      atTop (nhds ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6))) :=
    hzeta.tendsto_sum_nat.const_mul (1 / 4 : ℝ)
  have hhas : HasSum (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 8) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    have hdiff := ht2N.sub htN
    have hcongr : (fun N : ℕ => (∑ n ∈ Finset.range (2 * N), (1 : ℝ) / (n : ℝ) ^ 2) -
        (1 / 4 : ℝ) * (∑ m ∈ Finset.range N, (1 : ℝ) / (m : ℝ) ^ 2)) =
        (fun N : ℕ => ∑ m ∈ Finset.range N, (1 : ℝ) / (2 * (m : ℝ) + 1) ^ 2) := by
      ext N; linarith [hpart N]
    rw [hcongr] at hdiff
    convert hdiff using 2
    ring
  exact ⟨hhas.summable, hhas.tsum_eq⟩

private lemma tsum_shifted_odd_inv_sq :
    Summable (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 3) ^ 2) ∧
    (∑' m : ℕ, (1 : ℝ) / (2 * (m : ℝ) + 3) ^ 2) = Real.pi ^ 2 / 8 - 1 := by
  obtain ⟨hsum, hval⟩ := tsum_odd_inv_sq
  have hshift : (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 3) ^ 2) =
      (fun m : ℕ => (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    ext m; push_cast; ring
  have hsum' : Summable (fun m : ℕ => (1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum
  refine ⟨hshift ▸ hsum', ?_⟩
  rw [hshift]
  have heq := Summable.sum_add_tsum_nat_add 1 hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, one_pow, div_one] at heq
  linarith

private lemma tsum_telescoping_odd :
    Summable (fun m : ℕ => (2 : ℝ) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) ∧
    (∑' m : ℕ, (2 : ℝ) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) = 1 := by
  have hpart : ∀ n : ℕ,
      (∑ m ∈ Finset.range n, (2 : ℝ) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) =
        1 - 1 / (2 * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (2 : ℝ) * (k : ℝ) + 3 ≠ 0 := by positivity
      push_cast
      have h3 : (2 : ℝ) * ((k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 3 := by ring
      rw [h3]
      field_simp [h1, h2]
      ring
  have hhas : HasSum (fun m : ℕ => (2 : ℝ) / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    simp_rw [hpart]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1)) atTop (nhds 0) := by
      have hlin : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      have hcomp : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hlin
      simpa only [one_div] using hcomp
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hinv
    simpa using hsub
  exact ⟨hhas.summable, hhas.tsum_eq⟩

private lemma tsum_C0_series :
    (2 : ℝ) * (∑' m : ℕ, ((m : ℝ) + 1) ^ 2 *
      (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) ^ 2) = Real.pi ^ 2 / 8 := by
  obtain ⟨hs1, hv1⟩ := tsum_odd_inv_sq
  obtain ⟨hs2, hv2⟩ := tsum_shifted_odd_inv_sq
  obtain ⟨hs3, hv3⟩ := tsum_telescoping_odd
  have hterm : ∀ m : ℕ,
      (2 : ℝ) * (((m : ℝ) + 1) ^ 2 * (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) ^ 2) =
      (1 / 2 : ℝ) * ((1 / (2 * (m : ℝ) + 1) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2) +
        2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
    intro m
    have h1 : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) * (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [← tsum_mul_left]
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hadd123 : (∑' m : ℕ, ((1 / (2 * (m : ℝ) + 1) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2) +
      2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)))) =
      (∑' m : ℕ, (1 / (2 * (m : ℝ) + 1) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2)) +
      (∑' m : ℕ, 2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) :=
    Summable.tsum_add (hs1.add hs2) hs3
  have hadd12 : (∑' m : ℕ, (1 / (2 * (m : ℝ) + 1) ^ 2 + 1 / (2 * (m : ℝ) + 3) ^ 2)) =
      (∑' m : ℕ, 1 / (2 * (m : ℝ) + 1) ^ 2) + (∑' m : ℕ, 1 / (2 * (m : ℝ) + 3) ^ 2) :=
    Summable.tsum_add hs1 hs2
  rw [hadd123, hadd12, hv1, hv2, hv3]
  ring

private lemma hasSum_one_add_div_one_sub_cube {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * z ^ m) ((1 + z) / (1 - z) ^ 3) := by
  by_cases hz : z = 0
  · subst hz
    have hcongr : (fun m : ℕ => ((m : ℝ) + 1) ^ 2 * (0 : ℝ) ^ m) =
        fun m : ℕ => if m = 0 then (1 : ℝ) else 0 := by
      ext m
      rcases m with _ | m <;> simp
    rw [hcongr]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  · have hz_pos : 0 < z := lt_of_le_of_ne hz0 (Ne.symm hz)
    have h1z_ne : 1 - z ≠ 0 := by linarith
    -- Step 1: `HasSum (fun m => z^m) (1 / (1 - z))`
    have hS0 : HasSum (fun m : ℕ => z ^ m) (1 / (1 - z)) := by
      simpa [one_div] using hasSum_geometric_of_lt_one hz0 hz1
    have ht0 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, z ^ m) atTop (nhds (1 / (1 - z))) :=
      hS0.tendsto_sum_nat
    -- Step 2: `HasSum (fun m => (m + 1) * z^m) (1 / (1 - z)^2)`
    have hpart1 : ∀ N : ℕ,
        (1 - z) * (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m) =
          (∑ m ∈ Finset.range N, z ^ m) - (N : ℝ) * z ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    have hlim_Nz : Tendsto (fun N : ℕ => (N : ℝ) * z ^ N) atTop (nhds 0) := by
      have := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_inv_iff₀.mpr ⟨hz_pos, hz1⟩)
      have heq : (fun N : ℕ => (N : ℝ) ^ 1 / (z⁻¹) ^ N) = (fun N : ℕ => (N : ℝ) * z ^ N) := by
        ext N
        rw [pow_one, inv_pow, div_inv_eq_mul]
      rwa [heq] at this
    have hlim_N2z : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * z ^ N) atTop (nhds 0) := by
      have := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_inv_iff₀.mpr ⟨hz_pos, hz1⟩)
      have heq : (fun N : ℕ => (N : ℝ) ^ 2 / (z⁻¹) ^ N) = (fun N : ℕ => (N : ℝ) ^ 2 * z ^ N) := by
        ext N
        rw [inv_pow, div_inv_eq_mul]
      rwa [heq] at this
    have ht1 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m)
        atTop (nhds (1 / (1 - z) ^ 2)) := by
      have h1 : Tendsto (fun N : ℕ => (1 - z) * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m)
          atTop (nhds (1 / (1 - z))) := by
        simp_rw [hpart1]
        simpa using ht0.sub hlim_Nz
      have h2 := h1.const_mul ((1 - z)⁻¹)
      have hcongr : (fun N : ℕ => (1 - z)⁻¹ * ((1 - z) * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m)) =
          (fun N : ℕ => ∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m) := by
        ext N; field_simp [h1z_ne]
      rw [hcongr] at h2
      convert h2 using 2
      field_simp [h1z_ne]
    -- Step 3: `HasSum (fun m => (m + 1)^2 * z^m) ((1 + z) / (1 - z)^3)`
    have hpart2 : ∀ N : ℕ,
        (1 - z) * (∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * z ^ m) =
          2 * (∑ m ∈ Finset.range N, ((m : ℝ) + 1) * z ^ m) -
          (∑ m ∈ Finset.range N, z ^ m) - (N : ℝ) ^ 2 * z ^ N := by
      intro N
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
    have h1 : Tendsto (fun N : ℕ => (1 - z) * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * z ^ m)
        atTop (nhds (2 * (1 / (1 - z) ^ 2) - 1 / (1 - z) - 0)) := by
      simp_rw [hpart2]
      exact ((ht1.const_mul 2).sub ht0).sub hlim_N2z
    have h2 := h1.const_mul ((1 - z)⁻¹)
    have hcongr : (fun N : ℕ => (1 - z)⁻¹ * ((1 - z) * ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * z ^ m)) =
        (fun N : ℕ => ∑ m ∈ Finset.range N, ((m : ℝ) + 1) ^ 2 * z ^ m) := by
      ext N; field_simp [h1z_ne]
    rw [hcongr] at h2
    convert h2 using 2
    field_simp [h1z_ne]
    ring

private lemma lintegral_u_pow_one_sub_sq (m : ℕ) :
    (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2))) =
      ENNReal.ofReal (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
  have hcont : Continuous (fun u : ℝ => u ^ (2 * m) * (1 - u ^ 2)) :=
    (continuous_pow (2 * m)).mul (continuous_const.sub (continuous_pow 2))
  have hint_Ioc : IntegrableOn (fun u : ℝ => u ^ (2 * m) * (1 - u ^ 2)) (Set.Ioc (0 : ℝ) 1) :=
    (hcont.intervalIntegrable 0 1).1
  have hIoo_Ioc : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hIoo_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_Ioc]
  · rw [← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (fun u : ℝ => u ^ (2 * m) * (1 - u ^ 2)) =
        (fun u : ℝ => u ^ (2 * m) - u ^ (2 * m + 2)) := by
      ext u; ring
    rw [hsub, intervalIntegral.integral_sub
      ((continuous_pow (2 * m)).intervalIntegrable 0 1)
      ((continuous_pow (2 * m + 2)).intervalIntegrable 0 1)]
    rw [integral_pow, integral_pow]
    congr 1
    simp only [one_pow, zero_pow (by omega : 2 * m + 1 ≠ 0),
      zero_pow (by omega : 2 * m + 2 + 1 ≠ 0), sub_zero]
    push_cast
    have h1 : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) * (m : ℝ) + 2 + 1 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2, h3]
    ring
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with u hu
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    exact mul_nonneg (pow_nonneg (le_of_lt hu.1) _) (by linarith)

/-- Exact evaluation of the 2D rescaled kernel integral
`C_0 = ∫_{-1}^1 ∫_1^∞ (1 - u²)(v² - 1) / ((v² - u²)(v - u)²) dv du = π² / 8`. -/
private lemma lintegral_C0_eq :
    (∫⁻ u in Set.Ioo (-1 : ℝ) 1, ∫⁻ v in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (((1 - u ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - u ^ 2) * (v - u) ^ 2))) =
      ENNReal.ofReal (Real.pi ^ 2 / 8) := by
  let g : ℝ → ℝ≥0∞ := fun u =>
    ∫⁻ v in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (((1 - u ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - u ^ 2) * (v - u) ^ 2))
  -- Step 1: Split `Ioo (-1) 1` into `Ioo (-1) 0` and `Ioo 0 1` (up to `{0}` of measure 0)
  have hsplit_u : (∫⁻ u in Set.Ioo (-1 : ℝ) 1, g u) =
      (∫⁻ u in Set.Ioo (-1 : ℝ) 0, g u) + (∫⁻ u in Set.Ioo (0 : ℝ) 1, g u) := by
    have h1 : volume.restrict (Set.Ioo (-1 : ℝ) 1) = volume.restrict (Set.Ioc (-1 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    have h2 : volume.restrict (Set.Ioo (-1 : ℝ) 0) = volume.restrict (Set.Ioc (-1 : ℝ) 0) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    have h3 : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [h1, h2, h3]
    have hunion : Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1) := by
      rw [Set.disjoint_iff]
      rintro x ⟨⟨_, hx0⟩, ⟨hx0', _⟩⟩
      linarith
    rw [hunion, lintegral_union measurableSet_Ioc hdisj]
  -- Step 2: Change variables `u ↦ -u` on `Ioo (-1) 0` via `lintegral_image_eq_lintegral_abs_deriv_mul`
  have himg_neg : (fun u : ℝ => -u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; constructor <;> linarith
    · intro ⟨hx1, hx0⟩; exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩
  have hneg_u : (∫⁻ u in Set.Ioo (-1 : ℝ) 0, g u) = ∫⁻ u in Set.Ioo (0 : ℝ) 1, g (-u) := by
    rw [← himg_neg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u _ => (hasDerivAt_neg u).hasDerivWithinAt) neg_injective.injOn g]
    simp only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  -- Step 3: Combine `g (-u) + g u` on `Ioo 0 1`
  have hg_meas : Measurable g := by
    have hK : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (((1 - p.1 ^ 2) * (p.2 ^ 2 - 1)) /
          ((p.2 ^ 2 - p.1 ^ 2) * (p.2 - p.1) ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (measurable_fst.pow_const 2)).mul
          ((measurable_snd.pow_const 2).sub measurable_const)).div
          (((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)).mul
            ((measurable_snd.sub measurable_fst).pow_const 2)))
    simpa [g] using hK.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (1 : ℝ)))
  have hcomb_u : (∫⁻ u in Set.Ioo (-1 : ℝ) 1, g u) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        (∫⁻ v in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (2 * (1 - u ^ 2) * (v ^ 2 - 1) * (v ^ 2 + u ^ 2) /
            (v ^ 2 - u ^ 2) ^ 3)) := by
    have hneg_meas : Measurable (fun u : ℝ => g (-u)) := hg_meas.comp measurable_neg
    rw [hsplit_u, hneg_u, ← lintegral_add_left hneg_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    dsimp [g]
    have hm1 : Measurable (fun v : ℝ =>
        ENNReal.ofReal (((1 - (-u) ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - (-u) ^ 2) * (v - -u) ^ 2))) := by
      fun_prop
    rw [← lintegral_add_left hm1]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have hv1 : 1 < v := hv
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hv_sq : 0 ≤ v ^ 2 - 1 := by nlinarith
    have hvu_sq : 0 < v ^ 2 - u ^ 2 := by nlinarith
    have hvu_sub : v - u ≠ 0 := by linarith
    have hvu_add : v + u ≠ 0 := by linarith
    have hm_neg : Measurable (fun v : ℝ =>
        ENNReal.ofReal (((1 - (-u) ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - (-u) ^ 2) * (v - -u) ^ 2))) := by
      fun_prop
    -- Note: `hm1` above was used for `lintegral_add_left`; since `g (-u)` is first, replace `hm1`!
    have hnn_neg : 0 ≤ ((1 - (-u) ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - (-u) ^ 2) * (v - -u) ^ 2) := by
      rw [neg_sq]
      exact div_nonneg (mul_nonneg h1u hv_sq) (mul_nonneg (le_of_lt hvu_sq) (sq_nonneg _))
    have hnn_pos : 0 ≤ ((1 - u ^ 2) * (v ^ 2 - 1)) / ((v ^ 2 - u ^ 2) * (v - u) ^ 2) :=
      div_nonneg (mul_nonneg h1u hv_sq) (mul_nonneg (le_of_lt hvu_sq) (sq_nonneg _))
    rw [← ENNReal.ofReal_add hnn_neg hnn_pos]
    congr 1
    rw [neg_sq, sub_neg_eq_add]
    have hvu_ne : v ^ 2 - u ^ 2 ≠ 0 := ne_of_gt hvu_sq
    field_simp [hvu_ne, hvu_sub, hvu_add]
    ring
  rw [hcomb_u]
  -- Step 4: Substitute `v = 1 / t` (`t ∈ Ioo 0 1`) in the inner integral
  have himg_inv : (fun t : ℝ => t⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact one_lt_inv_iff₀.mpr ⟨ht0, ht1⟩
    · intro hv1
      have hv_pos : 0 < v := zero_lt_one.trans hv1
      exact ⟨v⁻¹, ⟨inv_pos.mpr hv_pos, inv_lt_one_of_one_lt₀ hv1⟩, inv_inv v⟩
  have hinj_inv : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioo (0 : ℝ) 1) :=
    fun _ _ _ _ h => inv_injective h
  have hsub_v : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ v in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (2 * (1 - u ^ 2) * (v ^ 2 - 1) * (v ^ 2 + u ^ 2) /
          (v ^ 2 - u ^ 2) ^ 3)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (1 - u ^ 2) * (1 - t ^ 2) * (1 + u ^ 2 * t ^ 2) /
          (1 - u ^ 2 * t ^ 2) ^ 3) := by
    intro u hu
    rw [← himg_inv, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t ht => (hasDerivAt_inv (ne_of_gt ht.1)).hasDerivWithinAt) hinj_inv
      (fun v => ENNReal.ofReal (2 * (1 - u ^ 2) * (v ^ 2 - 1) * (v ^ 2 + u ^ 2) /
        (v ^ 2 - u ^ 2) ^ 3))]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
    have ht_pos : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hu_pos : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hut : u ^ 2 * t ^ 2 < 1 := by
      have hu2 : u ^ 2 < 1 := by nlinarith
      have ht2 : t ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg u, sq_nonneg t]
    have h1ut_pos : 0 < 1 - u ^ 2 * t ^ 2 := by linarith
    have hv_ut_pos : 0 < (t⁻¹) ^ 2 - u ^ 2 := by
      have : (t⁻¹) ^ 2 - u ^ 2 = (1 - u ^ 2 * t ^ 2) / t ^ 2 := by field_simp [ht_ne]
      rw [this]
      exact div_pos h1ut_pos (sq_pos_of_pos ht_pos)
    have habs : |-(t ^ 2)⁻¹| = 1 / t ^ 2 := by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht_pos)), one_div]
    rw [habs]
    have hnn_jac : 0 ≤ 1 / t ^ 2 := by positivity
    have hnn_val : 0 ≤ 2 * (1 - u ^ 2) * ((t⁻¹) ^ 2 - 1) * ((t⁻¹) ^ 2 + u ^ 2) /
        ((t⁻¹) ^ 2 - u ^ 2) ^ 3 := by
      have hv1 : 1 < t⁻¹ := one_lt_inv_iff₀.mpr ⟨ht_pos, ht1⟩
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
      have hv2 : 0 ≤ (t⁻¹) ^ 2 - 1 := by nlinarith
      have hv3 : 0 ≤ (t⁻¹) ^ 2 + u ^ 2 := by positivity
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1u) hv2) hv3)
        (pow_nonneg (le_of_lt hv_ut_pos) 3)
    rw [← ENNReal.ofReal_mul hnn_jac]
    congr 1
    have h1ut_ne : 1 - u ^ 2 * t ^ 2 ≠ 0 := ne_of_gt h1ut_pos
    have hv_ut_ne : (t⁻¹) ^ 2 - u ^ 2 ≠ 0 := ne_of_gt hv_ut_pos
    field_simp [ht_ne, h1ut_ne, hv_ut_ne]
  rw [setLIntegral_congr_fun measurableSet_Ioo hsub_v]
  -- Step 5: Expand `(1 + u² t²) / (1 - u² t²)³ = ∑' m, (m + 1)² (u² t²)^m` and swap with `∫⁻`!
  have hexpand : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (1 - u ^ 2) * (1 - t ^ 2) * (1 + u ^ 2 * t ^ 2) /
          (1 - u ^ 2 * t ^ 2) ^ 3)) =
      ∑' m : ℕ, ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
        ENNReal.ofReal (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (1 - u ^ 2) * (1 - t ^ 2) * (1 + u ^ 2 * t ^ 2) /
          (1 - u ^ 2 * t ^ 2) ^ 3) =
        ∑' m : ℕ, ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
          ENNReal.ofReal (t ^ (2 * m) * (1 - t ^ 2)) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
      have hz0 : 0 ≤ u ^ 2 * t ^ 2 := by positivity
      have hz1 : u ^ 2 * t ^ 2 < 1 := by
        have : u ^ 2 < 1 := by nlinarith
        have : t ^ 2 < 1 := by nlinarith
        nlinarith [sq_nonneg u, sq_nonneg t]
      have hhas := (hasSum_one_add_div_one_sub_cube hz0 hz1).mul_left
        (2 * (1 - u ^ 2) * (1 - t ^ 2))
      have hval_eq : 2 * (1 - u ^ 2) * (1 - t ^ 2) *
          ((1 + u ^ 2 * t ^ 2) / (1 - u ^ 2 * t ^ 2) ^ 3) =
          2 * (1 - u ^ 2) * (1 - t ^ 2) * (1 + u ^ 2 * t ^ 2) /
            (1 - u ^ 2 * t ^ 2) ^ 3 := by
        ring
      rw [← hval_eq, ← hhas.tsum_eq]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hhas.summable]
      refine tsum_congr (fun m => ?_)
      have hc1 : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
      have hc2 : 0 ≤ u ^ (2 * m) * (1 - u ^ 2) := mul_nonneg (pow_nonneg (le_of_lt hu0) _) h1u
      rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul (mul_nonneg hc1 hc2)]
      congr 1
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hpt]
    rw [lintegral_tsum (fun m => by fun_prop)]
    refine tsum_congr (fun m => ?_)
    have hconst_pull : (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
          ENNReal.ofReal (t ^ (2 * m) * (1 - t ^ 2))) =
        ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
          (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (2 * m) * (1 - t ^ 2))) := by
      rw [lintegral_const_mul _ (by fun_prop)]
    rw [hconst_pull, lintegral_u_pow_one_sub_sq m]
  rw [setLIntegral_congr_fun measurableSet_Ioo hexpand]
  rw [lintegral_tsum (fun m => by fun_prop)]
  have houter_term : ∀ m : ℕ,
      (∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
          ENNReal.ofReal (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)))) =
      ENNReal.ofReal (2 * (((m : ℝ) + 1) ^ 2 *
        (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) ^ 2)) := by
    intro m
    have hreorder : (fun u : ℝ =>
        ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
          ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2)) *
          ENNReal.ofReal (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)))) =
        (fun u : ℝ =>
          (ENNReal.ofReal (2 * ((m : ℝ) + 1) ^ 2) *
            ENNReal.ofReal (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)))) *
            ENNReal.ofReal (u ^ (2 * m) * (1 - u ^ 2))) := by
      ext u; ring
    rw [hreorder, lintegral_const_mul _ (by fun_prop), lintegral_u_pow_one_sub_sq m]
    have hc1 : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 := by positivity
    have hc2 : 0 ≤ 2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) := by positivity
    rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul (mul_nonneg hc1 hc2)]
    congr 1
    ring
  simp_rw [houter_term]
  obtain ⟨hs1, _⟩ := tsum_odd_inv_sq
  obtain ⟨hs2, _⟩ := tsum_shifted_odd_inv_sq
  obtain ⟨hs3, _⟩ := tsum_telescoping_odd
  have hsum_final : Summable (fun m : ℕ =>
      2 * (((m : ℝ) + 1) ^ 2 * (2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3))) ^ 2)) := by
    have hdom := ((hs1.add hs2).add hs3).mul_left (1 / 2 : ℝ)
    refine hdom.congr (fun m => ?_)
    have h1 : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) * (m : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum_final]
  rw [tsum_mul_left, tsum_C0_series]

/-! ### Coordinate splitting `ℝ × Euc n ≃ₗᵢ[ℝ] Euc (n + 1)` and rescaled 2D kernel -/

private def splitEucEquiv (n : ℕ) : ℝ × Euc n ≃ᵐ Euc (n + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma splitEucEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (splitEucEquiv n) (volume.prod volume) volume := by
  unfold splitEucEquiv
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  exact (h3.comp h2).comp h1

private lemma splitEucEquiv_apply_zero (n : ℕ) (x : ℝ) (y : Euc n) :
    (splitEucEquiv n (x, y)).ofLp 0 = x :=
  rfl

private lemma splitEucEquiv_apply_succ (n : ℕ) (x : ℝ) (y : Euc n) (i : Fin n) :
    (splitEucEquiv n (x, y)).ofLp i.succ = y.ofLp i :=
  rfl

private lemma splitEucEquiv_norm_sq (n : ℕ) (x : ℝ) (y : Euc n) :
    ‖splitEucEquiv n (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma splitEucEquiv_add_single_zero (n : ℕ) (x s : ℝ) (y : Euc n) :
    splitEucEquiv n (x, y) + s • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1)) =
      splitEucEquiv n (x + s, y) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [splitEucEquiv_apply_zero]
  · intro j
    simp [splitEucEquiv_apply_succ, Fin.succ_ne_zero]

private lemma lintegral_ball_one_sub_norm_sq (m : ℕ) (hm : 1 ≤ m) :
    (∫⁻ y in Metric.ball (0 : Euc m) 1, ENNReal.ofReal (1 - ‖y‖ ^ 2)) =
      ENNReal.ofReal (2 * unitBallVol m / ((m : ℝ) + 2)) := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  -- Use Tonelli: `1 - ‖y‖^2 = ∫_0^1 1_{‖y‖^2 < t} dt` for `‖y‖ < 1`
  have hrep : ∀ y ∈ Metric.ball (0 : Euc m) 1,
      ENNReal.ofReal (1 - ‖y‖ ^ 2) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1, if ‖y‖ ^ 2 < t then (1 : ℝ≥0∞) else 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy2_lt : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
    have hy2_nn : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
    have hcongr : (fun t : ℝ => if ‖y‖ ^ 2 < t then (1 : ℝ≥0∞) else 0) =
        (Set.Ioi (‖y‖ ^ 2)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext t
      by_cases h : ‖y‖ ^ 2 < t
      · simp [h, Set.mem_Ioi]
      · simp [h, Set.mem_Ioi]
    rw [hcongr, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hinter : Set.Ioi (‖y‖ ^ 2) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (‖y‖ ^ 2) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_lt hy2_nn h1, h2⟩⟩
    rw [hinter, setLIntegral_const, one_mul, Real.volume_Ioo]
  rw [setLIntegral_congr_fun measurableSet_ball hrep]
  have hmeas : AEMeasurable
      (Function.uncurry fun (y : Euc m) (t : ℝ) => if ‖y‖ ^ 2 < t then (1 : ℝ≥0∞) else 0)
      ((volume.restrict (Metric.ball (0 : Euc m) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable ?_
    exact Measurable.ite
      (measurableSet_lt ((continuous_norm.pow 2).measurable.comp measurable_fst) measurable_snd)
      measurable_const measurable_const
  rw [lintegral_lintegral_swap hmeas]
  have hinner : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ y in Metric.ball (0 : Euc m) 1, if ‖y‖ ^ 2 < t then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (unitBallVol m * t ^ ((m : ℝ) / 2)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hrt0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hrt1 : Real.sqrt t < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      simpa using ht1
    have hcongr : (fun y : Euc m => if ‖y‖ ^ 2 < t then (1 : ℝ≥0∞) else 0) =
        (Metric.ball (0 : Euc m) (Real.sqrt t)).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext y
      have hiff : ‖y‖ ^ 2 < t ↔ y ∈ Metric.ball (0 : Euc m) (Real.sqrt t) := by
        rw [Metric.mem_ball, dist_zero_right]
        refine ⟨fun h => Real.lt_sqrt_of_sq_lt h, fun h => ?_⟩
        have hsq : ‖y‖ ^ 2 < Real.sqrt t ^ 2 := by nlinarith [norm_nonneg y]
        rwa [Real.sq_sqrt (le_of_lt ht0)] at hsq
      by_cases h : ‖y‖ ^ 2 < t
      · rw [if_pos h, Set.indicator_of_mem (hiff.mp h)]
      · rw [if_neg h, Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [hcongr, lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball]
    have hinter : Metric.ball (0 : Euc m) (Real.sqrt t) ∩ Metric.ball (0 : Euc m) 1 =
        Metric.ball (0 : Euc m) (Real.sqrt t) :=
      Set.inter_eq_left.mpr (Metric.ball_subset_ball (le_of_lt hrt1))
    rw [hinter, setLIntegral_const, one_mul, EuclideanSpace.volume_ball, Fintype.card_fin,
      ← unitBallVol_eq_formula m]
    rw [← ENNReal.ofReal_pow (le_of_lt hrt0), ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hrt0) m)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht0)]
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hIoo_Ioc : volume.restrict (Set.Ioo (0 : ℝ) 1) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hm_div_nn : 0 ≤ (m : ℝ) / 2 := by positivity
  have hcont : Continuous (fun t : ℝ => unitBallVol m * t ^ ((m : ℝ) / 2)) :=
    continuous_const.mul (Real.continuous_rpow_const hm_div_nn)
  have hint : IntegrableOn (fun t : ℝ => unitBallVol m * t ^ ((m : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) :=
    (hcont.intervalIntegrable 0 1).1
  rw [hIoo_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    have hm_gt : (-1 : ℝ) < (m : ℝ) / 2 := by linarith
    rw [integral_rpow (Or.inl hm_gt)]
    have hm_pos : 0 < (m : ℝ) / 2 + 1 := by positivity
    rw [Real.zero_rpow (ne_of_gt hm_pos), Real.one_rpow, sub_zero]
    congr 1
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm_ne : (m : ℝ) / 2 + 1 ≠ 0 := ne_of_gt hm_pos
    field_simp [hm2, hm_ne]
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    exact mul_nonneg (unitBallVol_nonneg m) (Real.rpow_nonneg (le_of_lt ht.1) _)

/-- Rescaling identity: for `r > 0`,
`∫_{-r}^r ∫_r^∞ (r² - x²)(x'² - r²) / ((x'² - x²)(x' - x)²) dx' dx = r² * (π² / 8)`. -/
private lemma lintegral_rescaled_C0 {r : ℝ} (hr : 0 < r) :
    (∫⁻ x in Set.Ioo (-r) r, ∫⁻ x' in Set.Ioi r,
      ENNReal.ofReal (((r ^ 2 - x ^ 2) * (x' ^ 2 - r ^ 2)) /
        ((x' ^ 2 - x ^ 2) * (x' - x) ^ 2))) =
      ENNReal.ofReal (r ^ 2 * (Real.pi ^ 2 / 8)) := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hinj : Set.InjOn (fun t : ℝ => r * t) (Set.Ioo (-1 : ℝ) 1) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr_ne h
  have hinj' : Set.InjOn (fun t : ℝ => r * t) (Set.Ioi (1 : ℝ)) :=
    fun _ _ _ _ h => mul_left_cancel₀ hr_ne h
  have himg_u : (fun u : ℝ => r * u) '' Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-r) r := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · intro ⟨hx1, hx2⟩
      refine ⟨x / r, ⟨?_, ?_⟩, mul_div_cancel₀ x hr_ne⟩
      · rw [lt_div_iff₀ hr]; linarith
      · rw [div_lt_iff₀ hr]; linarith
  have himg_v : (fun v : ℝ => r * v) '' Set.Ioi (1 : ℝ) = Set.Ioi r := by
    ext x'
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; nlinarith
    · intro hx'
      refine ⟨x' / r, ?_, mul_div_cancel₀ x' hr_ne⟩
      rw [one_lt_div hr]; exact hx'
  have hderiv : ∀ t : ℝ, HasDerivAt (fun z : ℝ => r * z) r t := by
    intro t
    simpa using (hasDerivAt_id t).const_mul r
  rw [← himg_u, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun u _ => (hderiv u).hasDerivWithinAt) hinj
    (fun x => ∫⁻ x' in Set.Ioi r,
      ENNReal.ofReal (((r ^ 2 - x ^ 2) * (x' ^ 2 - r ^ 2)) /
        ((x' ^ 2 - x ^ 2) * (x' - x) ^ 2)))]
  have hinner : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      ENNReal.ofReal |r| *
        (∫⁻ x' in Set.Ioi r,
          ENNReal.ofReal (((r ^ 2 - (r * u) ^ 2) * (x' ^ 2 - r ^ 2)) /
            ((x' ^ 2 - (r * u) ^ 2) * (x' - r * u) ^ 2))) =
      ENNReal.ofReal (r ^ 2) *
        (∫⁻ v in Set.Ioi (1 : ℝ),
          ENNReal.ofReal (((1 - u ^ 2) * (v ^ 2 - 1)) /
            ((v ^ 2 - u ^ 2) * (v - u) ^ 2))) := by
    intro u hu
    rw [← himg_v, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
      (fun v _ => (hderiv v).hasDerivWithinAt) hinj'
      (fun x' => ENNReal.ofReal (((r ^ 2 - (r * u) ^ 2) * (x' ^ 2 - r ^ 2)) /
        ((x' ^ 2 - (r * u) ^ 2) * (x' - r * u) ^ 2)))]
    rw [abs_of_pos hr]
    have hpull : (∫⁻ v in Set.Ioi (1 : ℝ),
        ENNReal.ofReal r *
          ENNReal.ofReal (((r ^ 2 - (r * u) ^ 2) * ((r * v) ^ 2 - r ^ 2)) /
            (((r * v) ^ 2 - (r * u) ^ 2) * (r * v - r * u) ^ 2))) =
        ENNReal.ofReal r *
          (∫⁻ v in Set.Ioi (1 : ℝ),
            ENNReal.ofReal (((1 - u ^ 2) * (v ^ 2 - 1)) /
              ((v ^ 2 - u ^ 2) * (v - u) ^ 2))) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
      congr 2
      have hv1 : 1 < v := hv
      have hvu_ne : v - u ≠ 0 := by linarith [hu.2, hv1]
      have hvu2_ne : v ^ 2 - u ^ 2 ≠ 0 := by
        have : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
        have : 1 < v ^ 2 := by nlinarith [hv1]
        linarith
      have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_ne
      have hnum : (r ^ 2 - (r * u) ^ 2) * ((r * v) ^ 2 - r ^ 2) =
          r ^ 4 * ((1 - u ^ 2) * (v ^ 2 - 1)) := by ring
      have hden : ((r * v) ^ 2 - (r * u) ^ 2) * (r * v - r * u) ^ 2 =
          r ^ 4 * ((v ^ 2 - u ^ 2) * (v - u) ^ 2) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hr4_ne]
    rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hr), ← sq]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hK_meas : Measurable (fun u : ℝ =>
      ∫⁻ v in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (((1 - u ^ 2) * (v ^ 2 - 1)) /
          ((v ^ 2 - u ^ 2) * (v - u) ^ 2))) := by
    have hK2 : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (((1 - p.1 ^ 2) * (p.2 ^ 2 - 1)) /
          ((p.2 ^ 2 - p.1 ^ 2) * (p.2 - p.1) ^ 2))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.sub (measurable_fst.pow_const 2)).mul
          ((measurable_snd.pow_const 2).sub measurable_const)).div
          (((measurable_snd.pow_const 2).sub (measurable_fst.pow_const 2)).mul
            ((measurable_snd.sub measurable_fst).pow_const 2)))
    simpa using hK2.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (1 : ℝ)))
  rw [lintegral_const_mul _ hK_meas]
  rw [lintegral_C0_eq, ← ENNReal.ofReal_mul (sq_nonneg r)]

private lemma W_func_nonneg {d : ℕ} (k : Euc d) : 0 ≤ W_func k := by
  unfold W_func
  refine setIntegral_nonneg (by
    exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))).measurableSet)
    (fun p hp => ?_)
  rcases hp with ⟨hp1, hp2⟩
  have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have h2 : 0 ≤ ‖p + k‖ ^ 2 - 1 := by nlinarith [norm_nonneg (p + k)]
  have h3 : 0 ≤ ‖p + k‖ ^ 2 - ‖p‖ ^ 2 := by linarith
  exact div_nonneg (mul_nonneg h1 h2) h3

private lemma W_func_integrand_integrableOn {d : ℕ} (k : Euc d) :
    IntegrableOn
      (fun p : Euc d => ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2))
      {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k‖} := by
  let S : Set (Euc d) := {p : Euc d | ‖p‖ < 1 ∧ 1 < ‖p + k‖}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))).measurableSet
  have hS_sub : S ⊆ Metric.ball (0 : Euc d) 1 := by
    intro p hp
    rw [Metric.mem_ball, dist_zero_right]
    exact hp.1
  have hdom : IntegrableOn (fun _ : Euc d => (1 + ‖k‖) ^ 2) S := by
    refine integrableOn_const (hs := ne_of_lt ?_)
    exact lt_of_le_of_lt (measure_mono hS_sub) measure_ball_lt_top
  have hcont : ContinuousOn
      (fun p : Euc d => ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)) S := by
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro p hp
      rcases hp with ⟨hp1, hp2⟩
      have h1 : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
      have h2 : 1 < ‖p + k‖ ^ 2 := by nlinarith [norm_nonneg (p + k)]
      linarith
  refine hdom.mono' (hcont.aestronglyMeasurable hS_meas) ?_
  rw [ae_restrict_iff' hS_meas]
  filter_upwards with p hp
  rcases hp with ⟨hp1, hp2⟩
  have hp_sq : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  have hpk_sq : 1 < ‖p + k‖ ^ 2 := by nlinarith [norm_nonneg (p + k)]
  have hnn : 0 ≤ ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rw [Real.norm_of_nonneg hnn]
  have hfrac_le : (1 - ‖p‖ ^ 2) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hpk_bound : ‖p + k‖ ^ 2 - 1 ≤ (1 + ‖k‖) ^ 2 := by
    have htri : ‖p + k‖ ≤ 1 + ‖k‖ := (norm_add_le p k).trans (by linarith)
    have hsq : ‖p + k‖ ^ 2 ≤ (1 + ‖k‖) ^ 2 := by nlinarith [norm_nonneg (p + k), norm_nonneg k]
    linarith
  calc ((1 - ‖p‖ ^ 2) * (‖p + k‖ ^ 2 - 1)) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)
      = ((1 - ‖p‖ ^ 2) / (‖p + k‖ ^ 2 - ‖p‖ ^ 2)) * (‖p + k‖ ^ 2 - 1) := by ring
    _ ≤ 1 * (1 + ‖k‖) ^ 2 := mul_le_mul hfrac_le hpk_bound (by linarith) zero_le_one
    _ = (1 + ‖k‖) ^ 2 := one_mul _

private lemma lem_4_2_W_integral_succ (n : ℕ) (hn : 1 ≤ n) :
    let e₁ : Euc (n + 1) := EuclideanSpace.single 0 1
    IntegrableOn (fun s : ℝ => W_func (s • e₁) / s ^ 2) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), W_func (s • e₁) / s ^ 2) =
      (Real.pi ^ 2 / 8) * (2 * unitBallVol n / ((n : ℝ) + 2)) := by
  intro e₁
  -- Express `ENNReal.ofReal (W_func (s • e₁) / s^2)` as a `lintegral` over `(x, y) ∈ ℝ × Euc n`
  let φ : ℝ → ℝ × Euc n → ℝ≥0∞ := fun s q =>
    let x := q.1
    let y := q.2
    if x ^ 2 + ‖y‖ ^ 2 < 1 ∧ 1 < (x + s) ^ 2 + ‖y‖ ^ 2 then
      ENNReal.ofReal (((1 - (x ^ 2 + ‖y‖ ^ 2)) * ((x + s) ^ 2 + ‖y‖ ^ 2 - 1)) /
        (((x + s) ^ 2 - x ^ 2) * s ^ 2))
    else 0
  have hW_lintegral : ∀ s ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (W_func (s • e₁) / s ^ 2) = ∫⁻ q : ℝ × Euc n, φ s q := by
    intro s hs
    have hs_pos : 0 < s := hs
    let S : Set (Euc (n + 1)) := {p : Euc (n + 1) | ‖p‖ < 1 ∧ 1 < ‖p + s • e₁‖}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_norm continuous_const).measurableSet.inter
        (isOpen_lt continuous_const
          (continuous_norm.comp (continuous_id.add continuous_const))).measurableSet
    have hint := (W_func_integrand_integrableOn (s • e₁)).div_const (s ^ 2)
    have hW_div : W_func (s • e₁) / s ^ 2 =
        ∫ p in S, (((1 - ‖p‖ ^ 2) * (‖p + s • e₁‖ ^ 2 - 1)) / (‖p + s • e₁‖ ^ 2 - ‖p‖ ^ 2)) / s ^ 2 := by
      unfold W_func
      rw [← integral_div]
    rw [hW_div, ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← lintegral_indicator hS_meas]
      -- Pull back along `splitEucEquiv n : ℝ × Euc n ≃ᵐ Euc (n + 1)`
      have hmp := splitEucEquiv_measurePreserving n
      rw [← hmp.lintegral_comp_emb (splitEucEquiv n).measurableEmbedding]
      refine lintegral_congr (fun ⟨x, y⟩ => ?_)
      dsimp [φ, S]
      have hnorm1 : ‖splitEucEquiv n (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 :=
        splitEucEquiv_norm_sq n x y
      have hnorm2 : ‖splitEucEquiv n (x, y) + s • e₁‖ ^ 2 = (x + s) ^ 2 + ‖y‖ ^ 2 := by
        rw [splitEucEquiv_add_single_zero n x s y, splitEucEquiv_norm_sq n (x + s) y]
      have hiff1 : ‖splitEucEquiv n (x, y)‖ < 1 ↔ x ^ 2 + ‖y‖ ^ 2 < 1 := by
        rw [← hnorm1]
        exact ⟨fun h => by nlinarith [norm_nonneg (splitEucEquiv n (x, y))],
          fun h => by nlinarith [norm_nonneg (splitEucEquiv n (x, y))]⟩
      have hiff2 : 1 < ‖splitEucEquiv n (x, y) + s • e₁‖ ↔ 1 < (x + s) ^ 2 + ‖y‖ ^ 2 := by
        rw [← hnorm2]
        exact ⟨fun h => by nlinarith [norm_nonneg (splitEucEquiv n (x, y) + s • e₁)],
          fun h => by nlinarith [norm_nonneg (splitEucEquiv n (x, y) + s • e₁)]⟩
      by_cases hcond : x ^ 2 + ‖y‖ ^ 2 < 1 ∧ 1 < (x + s) ^ 2 + ‖y‖ ^ 2
      · have hmem : splitEucEquiv n (x, y) ∈ S := ⟨hiff1.mpr hcond.1, hiff2.mpr hcond.2⟩
        rw [Set.indicator_of_mem hmem, if_pos hcond, hnorm1, hnorm2, div_div]
        congr 2
        ring
      · have hnot : splitEucEquiv n (x, y) ∉ S :=
          fun hm => hcond ⟨hiff1.mp hm.1, hiff2.mp hm.2⟩
        rw [Set.indicator_of_notMem hnot, if_neg hcond]
    · rw [Filter.EventuallyLE, ae_restrict_iff' hS_meas]
      filter_upwards with p hp
      rcases hp with ⟨hp1, hp2⟩
      have h1 : 0 ≤ 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
      have h2 : 0 ≤ ‖p + s • e₁‖ ^ 2 - 1 := by nlinarith [norm_nonneg (p + s • e₁)]
      have h3 : 0 ≤ ‖p + s • e₁‖ ^ 2 - ‖p‖ ^ 2 := by linarith
      exact div_nonneg (div_nonneg (mul_nonneg h1 h2) h3) (sq_nonneg s)
  -- Swap `∫⁻ s in Ioi 0` and `∫⁻ q : ℝ × Euc n` via Tonelli!
  have hmeas_φ_raw : Measurable (Function.uncurry φ) := by
    have mx : Measurable (fun p : ℝ × (ℝ × Euc n) => p.2.1) := measurable_fst.comp measurable_snd
    have my : Measurable (fun p : ℝ × (ℝ × Euc n) => ‖p.2.2‖ ^ 2) :=
      ((continuous_norm.pow 2).measurable.comp measurable_snd).comp measurable_snd
    have ms : Measurable (fun p : ℝ × (ℝ × Euc n) => p.1) := measurable_fst
    have hc1 : MeasurableSet {p : ℝ × (ℝ × Euc n) | p.2.1 ^ 2 + ‖p.2.2‖ ^ 2 < 1} :=
      measurableSet_lt ((mx.pow_const 2).add my) measurable_const
    have hc2 : MeasurableSet {p : ℝ × (ℝ × Euc n) | 1 < (p.2.1 + p.1) ^ 2 + ‖p.2.2‖ ^ 2} :=
      measurableSet_lt measurable_const (((mx.add ms).pow_const 2).add my)
    refine Measurable.ite (hc1.inter hc2) ?_ measurable_const
    refine ENNReal.measurable_ofReal.comp ?_
    exact (((measurable_const.sub ((mx.pow_const 2).add my)).mul
      ((((mx.add ms).pow_const 2).add my).sub measurable_const)).div
      ((((mx.add ms).pow_const 2).sub (mx.pow_const 2)).mul (ms.pow_const 2)))
  have hmeas_φ : AEMeasurable (Function.uncurry φ)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (ℝ × Euc n))) :=
    hmeas_φ_raw.aemeasurable
  have hswap1 : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (W_func (s • e₁) / s ^ 2)) =
      ∫⁻ q : ℝ × Euc n, ∫⁻ s in Set.Ioi (0 : ℝ), φ s q := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hW_lintegral]
    exact lintegral_lintegral_swap hmeas_φ
  -- Split `∫⁻ q : ℝ × Euc n` as `∫⁻ y : Euc n, ∫⁻ x : ℝ` via `lintegral_prod_symm`
  have hmeas_inner_s : AEMeasurable
      (fun q : ℝ × Euc n => ∫⁻ s in Set.Ioi (0 : ℝ), φ s q) (volume.prod volume) := by
    have hm : Measurable (fun q : ℝ × Euc n => ∫⁻ s in Set.Ioi (0 : ℝ), φ s q) := by
      simpa [Function.uncurry] using
        hmeas_φ_raw.lintegral_prod_left' (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    exact hm.aemeasurable
  have hprod_split : (∫⁻ q : ℝ × Euc n, ∫⁻ s in Set.Ioi (0 : ℝ), φ s q) =
      ∫⁻ y : Euc n, ∫⁻ x : ℝ, ∫⁻ s in Set.Ioi (0 : ℝ), φ s (x, y) :=
    lintegral_prod_symm _ hmeas_inner_s
  -- Evaluate `∫⁻ x : ℝ, ∫⁻ s in Ioi 0, φ s (x, y)` for every `y : Euc n`!
  have hy_eval : ∀ y : Euc n,
      (∫⁻ x : ℝ, ∫⁻ s in Set.Ioi (0 : ℝ), φ s (x, y)) =
      if ‖y‖ < 1 then
        ENNReal.ofReal ((1 - ‖y‖ ^ 2) * (Real.pi ^ 2 / 8))
      else 0 := by
    intro y
    by_cases hy : ‖y‖ < 1
    · rw [if_pos hy]
      let r : ℝ := Real.sqrt (1 - ‖y‖ ^ 2)
      have hr2 : r ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg y])
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [norm_nonneg y])
      -- Restrict `x` to `Set.Ioo (-r) r`
      have hx_ind : (fun x : ℝ => ∫⁻ s in Set.Ioi (0 : ℝ), φ s (x, y)) =
          (Set.Ioo (-r) r).indicator
            (fun x : ℝ => ∫⁻ s in Set.Ioi (0 : ℝ), φ s (x, y)) := by
        ext x
        have hiff_x : x ^ 2 + ‖y‖ ^ 2 < 1 ↔ x ∈ Set.Ioo (-r) r := by
          rw [Set.mem_Ioo]
          constructor
          · intro hx
            have hx2 : x ^ 2 < r ^ 2 := by linarith
            have habs : |x| < r := by
              have := Real.sqrt_lt_sqrt (sq_nonneg x) hx2
              rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hr_pos)] at this
            exact abs_lt.mp habs
          · intro ⟨hx1, hx2⟩
            have hx2' : x ^ 2 < r ^ 2 := by nlinarith
            linarith
        by_cases hx_mem : x ∈ Set.Ioo (-r) r
        · rw [Set.indicator_of_mem hx_mem]
        · rw [Set.indicator_of_notMem hx_mem]
          have hnot_c : ¬ (x ^ 2 + ‖y‖ ^ 2 < 1) := mt hiff_x.mp hx_mem
          have hzero : ∀ s : ℝ, φ s (x, y) = 0 := by
            intro s
            dsimp [φ]
            rw [if_neg (fun h => hnot_c h.1)]
          simp_rw [hzero, lintegral_zero]
      rw [hx_ind, lintegral_indicator measurableSet_Ioo]
      -- For `x ∈ Ioo (-r) r`, substitute `x' = x + s` (`s ∈ Ioi (r - x)` ↔ `x' ∈ Ioi r`)
      have hs_eval : ∀ x ∈ Set.Ioo (-r) r,
          (∫⁻ s in Set.Ioi (0 : ℝ), φ s (x, y)) =
          ∫⁻ x' in Set.Ioi r,
            ENNReal.ofReal (((r ^ 2 - x ^ 2) * (x' ^ 2 - r ^ 2)) /
              ((x' ^ 2 - x ^ 2) * (x' - x) ^ 2)) := by
        intro x hx
        have hrx_pos : 0 < r - x := by linarith [hx.2]
        have hx_c1 : x ^ 2 + ‖y‖ ^ 2 < 1 := by
          have : x ^ 2 < r ^ 2 := by nlinarith [hx.1, hx.2]
          linarith
        -- For `s > 0`, `1 < (x + s)^2 + ‖y‖^2` iff `r - x < s`!
        have hs_ind : ∀ s ∈ Set.Ioi (0 : ℝ),
            φ s (x, y) =
            (Set.Ioi (r - x)).indicator
              (fun s : ℝ => ENNReal.ofReal
                (((r ^ 2 - x ^ 2) * ((x + s) ^ 2 - r ^ 2)) /
                  (((x + s) ^ 2 - x ^ 2) * s ^ 2))) s := by
          intro s hs
          have hs_pos : 0 < s := hs
          have hiff_s : 1 < (x + s) ^ 2 + ‖y‖ ^ 2 ↔ s ∈ Set.Ioi (r - x) := by
            rw [Set.mem_Ioi]
            constructor
            · intro h1
              have hxs2 : r ^ 2 < (x + s) ^ 2 := by linarith
              -- Note `x + s > -r + 0 = -r`, so `x + s` cannot be `≤ -r`!
              have hxs_gt : -r < x + s := by linarith [hx.1]
              have : r < x + s := by nlinarith
              linarith
            · intro h1
              have : r < x + s := by linarith
              have : r ^ 2 < (x + s) ^ 2 := by nlinarith [hr_pos]
              linarith
          dsimp [φ]
          by_cases hs_mem : s ∈ Set.Ioi (r - x)
          · rw [if_pos ⟨hx_c1, hiff_s.mpr hs_mem⟩, Set.indicator_of_mem hs_mem]
            congr 2
            have h1 : 1 - (x ^ 2 + ‖y‖ ^ 2) = r ^ 2 - x ^ 2 := by linarith
            have h2 : (x + s) ^ 2 + ‖y‖ ^ 2 - 1 = (x + s) ^ 2 - r ^ 2 := by linarith
            rw [h1, h2]
          · rw [if_neg (fun h => hs_mem (hiff_s.mp h.2)), Set.indicator_of_notMem hs_mem]
        rw [setLIntegral_congr_fun measurableSet_Ioi hs_ind,
          lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        have hinter : Set.Ioi (r - x) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (r - x) :=
          Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (le_of_lt hrx_pos))
        rw [hinter]
        -- Shift `x' = x + s` on `Ioi (r - x)` -> `Ioi r`
        have himg_shift : (fun s : ℝ => x + s) '' Set.Ioi (r - x) = Set.Ioi r := by
          ext x'
          simp only [Set.mem_image, Set.mem_Ioi]
          constructor
          · rintro ⟨s, hs, rfl⟩; linarith
          · intro hx'; exact ⟨x' - x, by linarith, by ring⟩
        have hinj_shift : Set.InjOn (fun s : ℝ => x + s) (Set.Ioi (r - x)) :=
          fun _ _ _ _ h => add_left_cancel h
        have hderiv_shift : ∀ s : ℝ, HasDerivAt (fun z : ℝ => x + z) 1 s := by
          intro s
          simpa using (hasDerivAt_id s).const_add x
        rw [← himg_shift, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
          (fun s _ => (hderiv_shift s).hasDerivWithinAt) hinj_shift
          (fun x' => ENNReal.ofReal (((r ^ 2 - x ^ 2) * (x' ^ 2 - r ^ 2)) /
            ((x' ^ 2 - x ^ 2) * (x' - x) ^ 2)))]
        simp only [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_left]
      rw [setLIntegral_congr_fun measurableSet_Ioo hs_eval]
      rw [lintegral_rescaled_C0 hr_pos, hr2]
    · rw [if_neg hy]
      have hy_ge : 1 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
      have hzero : ∀ (x s : ℝ), φ s (x, y) = 0 := by
        intro x s
        dsimp [φ]
        rw [if_neg]
        rintro ⟨h1, _⟩
        nlinarith [sq_nonneg x]
      simp_rw [hzero, lintegral_zero]
  -- Combine `hswap1`, `hprod_split`, `hy_eval`, and `lintegral_ball_one_sub_norm_sq`!
  have htotal_lintegral :
      (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (W_func (s • e₁) / s ^ 2)) =
      ENNReal.ofReal ((Real.pi ^ 2 / 8) * (2 * unitBallVol n / ((n : ℝ) + 2))) := by
    rw [hswap1, hprod_split]
    simp_rw [hy_eval]
    have hind_y : (fun y : Euc n =>
        if ‖y‖ < 1 then
          ENNReal.ofReal ((1 - ‖y‖ ^ 2) * (Real.pi ^ 2 / 8))
        else 0) =
        (Metric.ball (0 : Euc n) 1).indicator
          (fun y : Euc n => ENNReal.ofReal (Real.pi ^ 2 / 8) * ENNReal.ofReal (1 - ‖y‖ ^ 2)) := by
      ext y
      have hmem_iff : ‖y‖ < 1 ↔ y ∈ Metric.ball (0 : Euc n) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
      by_cases hy : ‖y‖ < 1
      · rw [if_pos hy, Set.indicator_of_mem (hmem_iff.mp hy), mul_comm (1 - ‖y‖ ^ 2),
          ENNReal.ofReal_mul (by positivity)]
      · rw [if_neg hy, Set.indicator_of_notMem (mt hmem_iff.mpr hy)]
    rw [hind_y, lintegral_indicator measurableSet_ball,
      lintegral_const_mul _ (by fun_prop),
      lintegral_ball_one_sub_norm_sq n hn,
      ← ENNReal.ofReal_mul (by positivity)]
  -- Deduce `IntegrableOn` and Bochner integral equality from `htotal_lintegral`!
  have hmeas_W : AEStronglyMeasurable (fun s : ℝ => W_func (s • e₁) / s ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hmeas_enn : Measurable (fun s : ℝ => ∫⁻ q : ℝ × Euc n, φ s q) := by
      simpa [Function.uncurry] using
        hmeas_φ_raw.lintegral_prod_right' (ν := (volume : Measure (ℝ × Euc n)))
    have hmeas_toReal : Measurable (fun s : ℝ => (∫⁻ q : ℝ × Euc n, φ s q).toReal) :=
      ENNReal.measurable_toReal.comp hmeas_enn
    refine hmeas_toReal.aestronglyMeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s hs
    have hnn : 0 ≤ W_func (s • e₁) / s ^ 2 :=
      div_nonneg (W_func_nonneg (s • e₁)) (sq_nonneg s)
    rw [← hW_lintegral s hs, ENNReal.toReal_ofReal hnn]
  have hint_W : IntegrableOn (fun s : ℝ => W_func (s • e₁) / s ^ 2) (Set.Ioi (0 : ℝ)) := by
    refine ⟨hmeas_W, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ s in Set.Ioi (0 : ℝ), ‖W_func (s • e₁) / s ^ 2‖ₑ) =
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (W_func (s • e₁) / s ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      have hnn : 0 ≤ W_func (s • e₁) / s ^ 2 :=
        div_nonneg (W_func_nonneg (s • e₁)) (sq_nonneg s)
      exact Real.enorm_eq_ofReal hnn
    rw [hcongr, htotal_lintegral]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_W, ?_⟩
  have hbochner : ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ), W_func (s • e₁) / s ^ 2) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (W_func (s • e₁) / s ^ 2) := by
    refine ofReal_integral_eq_lintegral_ofReal hint_W ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s _
    exact div_nonneg (W_func_nonneg (s • e₁)) (sq_nonneg s)
  rw [htotal_lintegral] at hbochner
  have hnn_int : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), W_func (s • e₁) / s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi (fun s _ => div_nonneg (W_func_nonneg (s • e₁)) (sq_nonneg s))
  have hnn_rhs : 0 ≤ (Real.pi ^ 2 / 8) * (2 * unitBallVol n / ((n : ℝ) + 2)) :=
    mul_nonneg (by positivity) (div_nonneg (mul_nonneg zero_le_two (unitBallVol_nonneg n)) (by positivity))
  have := congr_arg ENNReal.toReal hbochner
  rwa [ENNReal.toReal_ofReal hnn_int, ENNReal.toReal_ofReal hnn_rhs] at this

/-- **Lemma 4.2 (Dirichlet integral)**: `∫_{s > 0} W(s e_1) / s² ds = (π² / 8) (2 ω_{d-1} / (d + 1))`. -/
theorem lem_4_2_W_integral (d : ℕ) (hd : 2 ≤ d) :
    let e₁ : Euc d := EuclideanSpace.single ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩ 1
    IntegrableOn (fun s : ℝ => W_func (s • e₁) / s ^ 2) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), W_func (s • e₁) / s ^ 2) =
      (Real.pi ^ 2 / 8) * (2 * unitBallVol (d - 1) / ((d : ℝ) + 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm⟩
  intro e₁
  have hn : 1 ≤ n := by omega
  have he1 : e₁ = EuclideanSpace.single 0 1 := rfl
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [he1, hsub, hcast]
  exact lem_4_2_W_integral_succ n hn

end PolyaSums

end
