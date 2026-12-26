-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic

/-!
# Elementary Calculus, Weyl Integrals, Aizenman–Lieb, Gamma/Stirling, and Corollaries 1.6–1.7

This module proves all elementary, one-variable calculus, Gamma/Stirling, and convexity lemmas
of the paper:
- Weighted Cauchy inequality (2.3)
- Semiclassical constant `L_{1,d}` and Weyl ball integral (2.2)
- Aizenman–Lieb pointwise identity (4.2) and semiclassical constant identity (4.3)
- Elementary Gamma bound `Γ(d/2 + 1)^{4/d} ≤ (d + 2)² / 16` for all `d ≥ 2`
- Stirling upper bound for `d ≥ 24` (`4 Γ(ν+1)^{2/ν} ν^{1/ν} ≤ (ν-1)(ν+1)`)
- Trapezoidal upper bound (5.2) and midpoint lower bound (Step 1 of Theorem 1.5(1.8))
- Corollary 1.6 (infinitely many Dirichlet & Neumann eigenvalues satisfy Pólya)
- Corollary 1.7 (nonincreasing convex functions, Riesz means (1.9), and Riemann zeta bound)
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Private tools -/

private theorem mono_of_deriv {G g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : ∀ t ∈ Set.Icc a b, HasDerivAt G (g t) t) (h0 : ∀ t ∈ Set.Icc a b, 0 ≤ g t) :
    G a ≤ G b := by
  have hm : MonotoneOn G (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro t ht
      exact (hG t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hG t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hG t (interior_subset ht)).deriv]
      exact h0 t (interior_subset ht)
  exact hm (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab

private theorem rp (x : ℝ) (n : ℕ) (y : ℝ) (h : y = (n : ℝ)) : x ^ y = x ^ n := by
  rw [h, Real.rpow_natCast]

private theorem cs_real (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
  push_cast
  ring

private theorem ubv_eq (d : ℕ) :
    unitBallVol d = (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  unfold unitBallVol
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [volume_euclideanSpace_eq_dirac,
      Measure.dirac_apply_of_mem (Metric.mem_ball_self one_pos)]
    simp
  · haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have h := EuclideanSpace.volume_ball (Fin d) (0 : EuclideanSpace ℝ (Fin d)) 1
    have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [h, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal]
    exact div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hG.le

private theorem ubv_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [ubv_eq]
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) hG

/-- Basic positivity of `unitBallVol d` for `d ≥ 1`. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  exact ubv_pos d

/-- Exact formula `unitBallVol d = (√π)^d / Γ(d/2 + 1)`. -/
theorem unitBallVol_eq (d : ℕ) :
    unitBallVol d = (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  exact ubv_eq d

/-- Basic positivity of `vol O` and `equivRadius O` for a finite-volume open set. -/
theorem vol_pos {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) : 0 < vol O := by
  exact ENNReal.toReal_pos hO.2.1.ne' hO.2.2.ne

theorem equivRadius_pos {d : ℕ} (hd : 1 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    0 < equivRadius O := by
  exact Real.rpow_pos_of_pos (div_pos (vol_pos hO) (unitBallVol_pos d)) _

theorem unitBallVol_mul_equivRadius_pow {d : ℕ} (hd : 1 ≤ d) {O : Set (Euc d)}
    (hO : IsFiniteVolOpen O) :
    unitBallVol d * (equivRadius O) ^ d = vol O := by
  have hw := unitBallVol_pos d
  unfold equivRadius
  rw [one_div, Real.rpow_inv_natCast_pow (div_pos (vol_pos hO) hw).le (by omega)]
  field_simp

theorem L_const_pos (σ : ℝ) (hσ : 0 ≤ σ) (d : ℕ) : 0 < L_const σ d := by
  have h1 : 0 < Real.Gamma (σ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (σ + 1 + (d : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by linarith) (by positivity))
  have h3 : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
  exact div_pos h1 (mul_pos (Real.rpow_pos_of_pos h3 _) h2)

/-- Eq. (2.2) constant identity: `L_{1,d} = (2π)^{-d} (2 ω_d / (d + 2))`. -/
theorem L_const_one_eq (d : ℕ) :
    L_const 1 d = (2 * Real.pi) ^ (-(d : ℝ)) * (2 * unitBallVol d / ((d : ℝ) + 2)) := by
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have e1 : (1 : ℝ) + 1 + (d : ℝ) / 2 = ((d : ℝ) / 2 + 1) + 1 := by ring
  have hne : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
  have h2 : Real.Gamma (1 + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  have h4 : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
    rw [show (4 : ℝ) * Real.pi = (2 * Real.sqrt Real.pi) ^ 2 by rw [mul_pow, sq (Real.sqrt _), hss]; norm_num,
      Real.sqrt_sq (by positivity)]
  have hpi4 : (0 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_pos]
  have hP : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ d := by
    rw [show (d : ℝ) / 2 = (1 / 2) * (d : ℝ) by ring, Real.rpow_mul hpi4, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast, h4]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have h3 : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.sqrt Real.pi) ^ d * Real.sqrt Real.pi ^ d)⁻¹ := by
    rw [Real.rpow_neg h2pi, Real.rpow_natCast, ← mul_pow, mul_assoc, hss]
  unfold L_const
  rw [h2, e1, Real.Gamma_add_one hne, hP, h3, ubv_eq]
  have ha : (2 * Real.sqrt Real.pi) ^ d ≠ 0 := by positivity
  have hb : Real.sqrt Real.pi ^ d ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  generalize (2 * Real.sqrt Real.pi) ^ d = A at ha ⊢
  generalize Real.sqrt Real.pi ^ d = B at hb ⊢
  generalize Real.Gamma ((d : ℝ) / 2 + 1) = G at hG ⊢
  have hG' := hG.ne'
  field_simp

private theorem radial_int (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    (∫ p in Metric.ball (0 : Euc d) R, (R ^ 2 - ‖p‖ ^ 2)) =
      2 * unitBallVol d / ((d : ℝ) + 2) * R ^ (d + 2) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hfr : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have h1 : (∫ p in Metric.ball (0 : Euc d) R, (R ^ 2 - ‖p‖ ^ 2)) =
      ∫ p : Euc d, (Set.Iio R).indicator (fun y : ℝ => R ^ 2 - y ^ 2) ‖p‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    by_cases hp : ‖p‖ < R
    · have h2 : p ∈ Metric.ball (0 : Euc d) R := mem_ball_zero_iff.2 hp
      rw [Set.indicator_of_mem h2, Set.indicator_of_mem (Set.mem_Iio.2 hp)]
    · have h2 : p ∉ Metric.ball (0 : Euc d) R := fun h => hp (mem_ball_zero_iff.1 h)
      have h3 : ‖p‖ ∉ Set.Iio R := fun h => hp (Set.mem_Iio.1 h)
      rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
  have h2 := integral_fun_norm_addHaar (volume : Measure (Euc d))
    ((Set.Iio R).indicator (fun y : ℝ => R ^ 2 - y ^ 2))
  have h3 : (∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) •
      (Set.Iio R).indicator (fun y : ℝ => R ^ 2 - y ^ 2) y) =
      ∫ y in (0 : ℝ)..R, y ^ (d - 1) * (R ^ 2 - y ^ 2) := by
    have e : (fun y : ℝ => y ^ (d - 1) • (Set.Iio R).indicator (fun y : ℝ => R ^ 2 - y ^ 2) y) =
        (Set.Iio R).indicator (fun y : ℝ => y ^ (d - 1) * (R ^ 2 - y ^ 2)) := by
      funext y
      by_cases hy : y ∈ Set.Iio R
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, smul_eq_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, smul_zero]
    rw [e, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  have h4 : (volume : Measure (Euc d)).real (Metric.ball 0 1) = unitBallVol d := rfl
  rw [hfr, h3, h4, nsmul_eq_mul, smul_eq_mul] at h2
  rw [h1, h2]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have e : (fun y : ℝ => y ^ (m + 1 - 1) * (R ^ 2 - y ^ 2)) =
      fun y : ℝ => R ^ 2 * y ^ m - y ^ (m + 2) := by
    funext y
    rw [Nat.add_sub_cancel]
    ring
  have c1 : Continuous (fun y : ℝ => R ^ 2 * y ^ m) := by fun_prop
  have c2 : Continuous (fun y : ℝ => y ^ (m + 2)) := by fun_prop
  rw [e, intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow,
    zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m + 2 + 1 ≠ 0)]
  push_cast
  have k1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have k2 : (m : ℝ) + 2 + 1 ≠ 0 := by positivity
  have k3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem overlap_diag {d : ℕ} (O : Set (Euc d)) (p : Euc d) :
    (overlapP O p p).re = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
  have h : hatInd O (p - p) = ((vol O : ℝ) : ℂ) := by
    unfold hatInd
    simp only [sub_self, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [setIntegral_const, Complex.real_smul, mul_one]
    rfl
  unfold overlapP
  rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Eq. (2.2) Weyl ball integral:
`∫_{|p| < √Λ} (Λ - |p|²) (2π)^{-d} |O| dp = L_{1,d} |O| Λ^{1 + d/2}`. -/
theorem weyl_ball_integral (d : ℕ) (hd : 1 ≤ d) (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
      (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) =
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) := by
  simp only [overlap_diag]
  rw [MeasureTheory.integral_mul_const]
  have h := radial_int d hd (Real.sqrt Λ) (Real.sqrt_pos.2 hΛ)
  rw [Real.sq_sqrt hΛ.le] at h
  have h2 : Real.sqrt Λ ^ (d + 2) = Λ ^ (1 + (d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
    congr 1
    push_cast
    ring
  rw [h, h2, L_const_one_eq]
  ring

/-- Radial ball integral: for `r > 0`, `∫_{|p| < r} (1 - |p|²/r²) dp = (2 ω_d / (d + 2)) r^d`
and `∫_{|p| < 1} (1 - |p|²) dp = 2 ω_d / (d + 2)`. -/
theorem integral_one_sub_norm_sq_unitBall (d : ℕ) (hd : 1 ≤ d) :
    (∫ p in Metric.ball (0 : Euc d) 1, (1 - ‖p‖ ^ 2)) =
      2 * unitBallVol d / ((d : ℝ) + 2) := by
  have h := radial_int d hd 1 one_pos
  simpa only [one_pow, mul_one] using h

/-- Eq. (2.3): weighted Cauchy inequality `α |x|² + β |y|² ≥ (αβ / (α + β)) |x + y|²`. -/
theorem cauchy_weighted {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x y : ℂ) :
    (α * β / (α + β)) * ‖x + y‖ ^ 2 ≤ α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hab : 0 < α * β := mul_pos hα hβ
  have h2 : α * β * ‖x + y‖ ^ 2 ≤ α * β * (‖x‖ + ‖y‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 hab.le
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hα hβ)]
  nlinarith [sq_nonneg (α * ‖x‖ - β * ‖y‖)]

private theorem posPart_cont : Continuous posPart := by
  show Continuous (fun x : ℝ => max x 0)
  exact continuous_id.max continuous_const

private theorem posPart_nonneg' (x : ℝ) : 0 ≤ posPart x := le_max_right _ _

private theorem posPart_of_nonneg {x : ℝ} (h : 0 ≤ x) : posPart x = x := max_eq_left h

private theorem posPart_of_nonpos {x : ℝ} (h : x ≤ 0) : posPart x = 0 := max_eq_right h

private theorem al_int {σ D : ℝ} (hσ : 1 < σ) (hD : 0 ≤ D) :
    (∫ v in (0 : ℝ)..D, v ^ (σ - 2) * (D - v)) = D ^ σ / (σ * (σ - 1)) := by
  have hs : ∀ v : ℝ, 0 ≤ v → v ^ (σ - 1) = v ^ (σ - 2) * v := by
    intro v hv
    have hne : (σ - 2) + 1 ≠ 0 := by linarith
    rw [show σ - 1 = (σ - 2) + 1 by ring, Real.rpow_add' hv hne, Real.rpow_one]
  have hs2 : D ^ σ = D ^ (σ - 1) * D := by
    have hne : (σ - 1) + 1 ≠ 0 := by linarith
    have h := Real.rpow_add' hD hne
    rwa [Real.rpow_one, show (σ - 1) + 1 = σ by ring] at h
  have e : Set.EqOn (fun v : ℝ => v ^ (σ - 2) * (D - v))
      (fun v : ℝ => D * v ^ (σ - 2) - v ^ (σ - 1)) (Set.uIcc 0 D) := by
    intro v hv
    rw [Set.uIcc_of_le hD] at hv
    beta_reduce
    rw [hs v hv.1]
    ring
  have i1 : IntervalIntegrable (fun v : ℝ => v ^ (σ - 2)) volume 0 D :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun v : ℝ => v ^ (σ - 1)) volume 0 D :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have a1 : σ - 2 + 1 = σ - 1 := by ring
  have a2 : σ - 1 + 1 = σ := by ring
  have b1 : σ - 1 ≠ 0 := by linarith
  have b2 : σ ≠ 0 := by linarith
  have j1 : (∫ v in (0 : ℝ)..D, v ^ (σ - 2)) = D ^ (σ - 1) / (σ - 1) := by
    rw [integral_rpow (Or.inl (by linarith)), a1, Real.zero_rpow b1, sub_zero]
  have j2 : (∫ v in (0 : ℝ)..D, v ^ (σ - 1)) = D ^ σ / σ := by
    rw [integral_rpow (Or.inl (by linarith)), a2, Real.zero_rpow b2, sub_zero]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub (i1.const_mul D) i2,
    intervalIntegral.integral_const_mul, j1, j2, hs2]
  field_simp
  ring

private theorem al_integrable {σ : ℝ} (hσ : 1 < σ) (a b : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun v : ℝ => v ^ (σ - 2) * g v) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn hg.continuousOn

private theorem al_integrable' {σ : ℝ} (hσ : 1 < σ) (Λ : ℝ) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.uIcc 0 Λ)) :
    IntervalIntegrable (fun v : ℝ => (Λ - v) ^ (σ - 2) * g v) volume 0 Λ := by
  have h0 : IntervalIntegrable (fun v : ℝ => v ^ (σ - 2)) volume Λ 0 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 := h0.comp_sub_left Λ
  rw [sub_self, sub_zero] at h1
  exact h1.mul_continuousOn hg

/-- Eq. (4.2): Aizenman–Lieb identity for `λ ≥ 0`, `Λ > 0`, `σ > 1`. -/
theorem aizenman_lieb_pointwise {σ Λ lam : ℝ} (hσ : 1 < σ) (hΛ : 0 < Λ) (hlam : 0 ≤ lam) :
    posPart (Λ - lam) ^ σ =
      σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - lam) := by
  have b0 : σ ≠ 0 := by linarith
  have b1 : σ - 1 ≠ 0 := by linarith
  have step : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - lam)) =
      ∫ v in (0 : ℝ)..Λ, v ^ (σ - 2) * posPart ((Λ - lam) - v) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Λ)
      (fun v : ℝ => v ^ (σ - 2) * posPart ((Λ - lam) - v)) Λ
    rw [sub_self, sub_zero] at h
    refine Eq.trans ?_ h
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [show (Λ - lam) - (Λ - x) = x - lam by ring]
  rw [step]
  rcases le_or_gt (Λ - lam) 0 with hD | hD
  · have hz : (∫ v in (0 : ℝ)..Λ, v ^ (σ - 2) * posPart ((Λ - lam) - v)) =
        ∫ _v in (0 : ℝ)..Λ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hΛ.le] at hv
      beta_reduce
      rw [posPart_of_nonpos (by linarith [hv.1]), mul_zero]
    rw [hz, intervalIntegral.integral_zero, mul_zero, posPart_of_nonpos hD, Real.zero_rpow b0]
  · have hc : Continuous (fun v : ℝ => posPart ((Λ - lam) - v)) :=
      posPart_cont.comp (continuous_const.sub continuous_id)
    have hle : Λ - lam ≤ Λ := by linarith
    have h1 : (∫ v in (0 : ℝ)..(Λ - lam), v ^ (σ - 2) * posPart ((Λ - lam) - v)) =
        ∫ v in (0 : ℝ)..(Λ - lam), v ^ (σ - 2) * ((Λ - lam) - v) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hD.le] at hv
      beta_reduce
      rw [posPart_of_nonneg (by linarith [hv.2])]
    have h2 : (∫ v in (Λ - lam)..Λ, v ^ (σ - 2) * posPart ((Λ - lam) - v)) =
        ∫ _v in (Λ - lam)..Λ, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hle] at hv
      beta_reduce
      rw [posPart_of_nonpos (by linarith [hv.1]), mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (al_integrable hσ 0 (Λ - lam) hc) (al_integrable hσ (Λ - lam) Λ hc), h1, h2,
      intervalIntegral.integral_zero, add_zero, al_int hσ hD.le, posPart_of_nonneg hD.le]
    field_simp

private theorem beta_scaled {a s t : ℝ} (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..a, x ^ (s - 1) * (a - x) ^ (t - 1)) =
      a ^ (s + t - 1) * (Real.Gamma s * Real.Gamma t / Real.Gamma (s + t)) := by
  have h := Complex.betaIntegral_scaled (s : ℂ) (t : ℂ) ha
  rw [Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ) (by simpa using hs) (by simpa using ht)] at h
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have e : (∫ x in (0 : ℝ)..a, ((x ^ (s - 1) * (a - x) ^ (t - 1) : ℝ) : ℂ)) =
      ∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((s : ℂ) - 1) * ((a : ℂ) - x) ^ ((t : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le ha.le] at hx
    beta_reduce
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (sub_nonneg.2 hx.2),
      Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [e, h, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cpow ha.le, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]

/-- Eq. (4.3): Aizenman–Lieb semiclassical constant identity for all `d ≥ 1`, `σ > 1`, `Λ > 0`. -/
theorem aizenman_lieb_weyl_const {d : ℕ} (hd : 1 ≤ d) {σ Λ : ℝ} (hσ : 1 < σ) (hΛ : 0 < Λ) :
    σ * (σ - 1) *
      (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) =
      L_const σ d * Λ ^ (σ + (d : ℝ) / 2) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have e : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) =
      L_const 1 d * ∫ μ in (0 : ℝ)..Λ,
        μ ^ ((2 + (d : ℝ) / 2) - 1) * (Λ - μ) ^ ((σ - 1) - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun μ _ => ?_
    beta_reduce
    rw [show (2 + (d : ℝ) / 2) - 1 = 1 + (d : ℝ) / 2 by ring, show (σ - 1) - 1 = σ - 2 by ring]
    ring
  have hb := beta_scaled (a := Λ) (s := 2 + (d : ℝ) / 2) (t := σ - 1) hΛ (by linarith) (by linarith)
  rw [show 2 + (d : ℝ) / 2 + (σ - 1) - 1 = σ + (d : ℝ) / 2 by ring,
    show 2 + (d : ℝ) / 2 + (σ - 1) = σ + 1 + (d : ℝ) / 2 by ring] at hb
  rw [e, hb]
  have g1 : Real.Gamma (σ + 1) = σ * ((σ - 1) * Real.Gamma (σ - 1)) := by
    rw [Real.Gamma_add_one (by linarith)]
    have h := Real.Gamma_add_one (s := σ - 1) (by linarith)
    rw [show σ - 1 + 1 = σ by ring] at h
    rw [h]
  have g2 : Real.Gamma (1 + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
  have p1 : 0 < Real.Gamma (2 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p2 : 0 < Real.Gamma (σ + 1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have p3 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by linarith [Real.pi_pos]) _
  unfold L_const
  rw [g1, g2, show (1 : ℝ) + 1 + (d : ℝ) / 2 = 2 + (d : ℝ) / 2 by ring]
  generalize Real.Gamma (2 + (d : ℝ) / 2) = A at p1 ⊢
  generalize Real.Gamma (σ + 1 + (d : ℝ) / 2) = B at p2 ⊢
  generalize (4 * Real.pi) ^ ((d : ℝ) / 2) = C at p3 ⊢
  have q1 := p1.ne'
  have q2 := p2.ne'
  have q3 := p3.ne'
  field_simp

private theorem gamma_step {ν : ℝ} (hν : 0 ≤ ν)
    (h : Real.Gamma (ν + 1) ≤ ((ν + 1) / 2) ^ ν) :
    Real.Gamma (ν + 1 + 1) ≤ ((ν + 1 + 1) / 2) ^ (ν + 1) := by
  have hp : 0 < ν + 1 := by linarith
  have hs : (0 : ℝ) ≤ 1 / (ν + 1) := by positivity
  have b := one_add_mul_self_le_rpow_one_add (s := 1 / (ν + 1)) (by linarith)
    (p := ν + 1) (by linarith)
  have b2 : 1 + (ν + 1) * (1 / (ν + 1)) = 2 := by
    field_simp
    norm_num
  rw [b2] at b
  have e1 : ((ν + 1 + 1) / 2) ^ (ν + 1) =
      ((ν + 1) / 2) ^ (ν + 1) * (1 + 1 / (ν + 1)) ^ (ν + 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have e2 : ((ν + 1) / 2) ^ (ν + 1) = ((ν + 1) / 2) ^ ν * ((ν + 1) / 2) :=
    Real.rpow_add_one (by positivity) ν
  have hA : 0 ≤ ((ν + 1) / 2) ^ ν := Real.rpow_nonneg (by positivity) _
  rw [Real.Gamma_add_one hp.ne', e1, e2]
  calc (ν + 1) * Real.Gamma (ν + 1) ≤ (ν + 1) * ((ν + 1) / 2) ^ ν :=
        mul_le_mul_of_nonneg_left h hp.le
    _ = ((ν + 1) / 2) ^ ν * ((ν + 1) / 2) * 2 := by ring
    _ ≤ ((ν + 1) / 2) ^ ν * ((ν + 1) / 2) * (1 + 1 / (ν + 1)) ^ (ν + 1) :=
        mul_le_mul_of_nonneg_left b (mul_nonneg hA (by positivity))

private theorem gamma_half_bound : ∀ d : ℕ, 2 ≤ d →
    Real.Gamma ((d : ℝ) / 2 + 1) ≤ (((d : ℝ) / 2 + 1) / 2) ^ ((d : ℝ) / 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.Gamma_two, Real.rpow_one]
    norm_num
  | 3, _ => by
    rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num]
    have g1 : Real.Gamma (3 / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
      have h1 := Real.Gamma_add_one (s := 3 / 2) (by norm_num)
      have h2 := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
      rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h2
      rw [h1, h2]
      ring
    have hB : ((3 / 2 + 1 : ℝ) / 2) ^ (3 / 2 : ℝ) * ((3 / 2 + 1 : ℝ) / 2) ^ (3 / 2 : ℝ) =
        125 / 64 := by
      rw [← Real.rpow_add (by norm_num), rp _ 3 _ (by norm_num)]
      norm_num
    have hB0 : 0 < ((3 / 2 + 1 : ℝ) / 2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hs := Real.mul_self_sqrt Real.pi_pos.le
    have hs0 := Real.sqrt_nonneg Real.pi
    have hpi := Real.pi_lt_d2
    rw [g1]
    generalize ((3 / 2 + 1 : ℝ) / 2) ^ (3 / 2 : ℝ) = B at hB hB0 ⊢
    generalize Real.sqrt Real.pi = S at hs hs0 ⊢
    by_contra hlt
    push Not at hlt
    have h9 : B * B ≤ (3 / 4 * S) * (3 / 4 * S) :=
      mul_le_mul hlt.le hlt.le hB0.le (by positivity)
    nlinarith
  | (n + 4), _ => by
    have ih := gamma_half_bound (n + 2) (by omega)
    have h := gamma_step (ν := ((n + 2 : ℕ) : ℝ) / 2) (by positivity) ih
    rw [show ((n + 4 : ℕ) : ℝ) / 2 = ((n + 2 : ℕ) : ℝ) / 2 + 1 by push_cast; ring]
    exact h

private theorem stirling_step {ν : ℝ} (hν : 12 ≤ ν)
    (h : (4 : ℝ) ^ ν * Real.Gamma (ν + 1) ^ 2 * ν ≤ (ν ^ 2 - 1) ^ ν) :
    (4 : ℝ) ^ (ν + 1) * Real.Gamma (ν + 1 + 1) ^ 2 * (ν + 1) ≤ ((ν + 1) ^ 2 - 1) ^ (ν + 1) := by
  have hν0 : 0 < ν := by linarith
  have hp : 0 < ν + 1 := by linarith
  have ha : 0 < ν ^ 2 - 1 := by nlinarith
  have hb : 0 < (ν + 1) ^ 2 - 1 := by nlinarith
  have hr0 : 0 ≤ (2 * ν + 1) / (ν ^ 2 - 1) := by positivity
  have hr : 2 / ν ≤ (2 * ν + 1) / (ν ^ 2 - 1) := by
    rw [div_le_div_iff₀ hν0 ha]
    nlinarith
  have b := one_add_mul_self_le_rpow_one_add (s := (2 * ν + 1) / (ν ^ 2 - 1)) (by linarith)
    (p := ν / 3) (by linarith)
  have b1 : (5 / 3 : ℝ) ≤ (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ (ν / 3) := by
    refine le_trans ?_ b
    have h1 : ν / 3 * (2 / ν) ≤ ν / 3 * ((2 * ν + 1) / (ν ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    have h2 : ν / 3 * (2 / ν) = 2 / 3 := by field_simp
    linarith
  have b2 : (125 / 27 : ℝ) ≤ (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν := by
    have h1 : (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν =
        ((1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ (ν / 3)) ^ 3 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring
    rw [h1]
    calc (125 / 27 : ℝ) = (5 / 3) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) b1 3
  have e1 : ((ν + 1) ^ 2 - 1) ^ (ν + 1) =
      (ν ^ 2 - 1) ^ ν * (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν * ((ν + 1) ^ 2 - 1) := by
    rw [Real.rpow_add_one hb.ne', ← Real.mul_rpow ha.le (by positivity)]
    congr 2
    field_simp
    ring
  have e2 : (4 : ℝ) ^ (ν + 1) = (4 : ℝ) ^ ν * 4 := Real.rpow_add_one (by norm_num) ν
  have hY : 0 < (ν ^ 2 - 1) ^ ν := Real.rpow_pos_of_pos ha _
  rw [e1, e2, Real.Gamma_add_one hp.ne']
  generalize (1 + (2 * ν + 1) / (ν ^ 2 - 1)) ^ ν = C at b2 ⊢
  generalize (ν ^ 2 - 1) ^ ν = Y at h hY ⊢
  generalize Real.Gamma (ν + 1) = G at h ⊢
  generalize (4 : ℝ) ^ ν = X at h ⊢
  have k1 : 4 * (ν + 1) ^ 3 ≤ 125 / 27 * ((ν + 1) ^ 2 - 1) * ν := by
    obtain ⟨t, rfl⟩ : ∃ t, ν = 12 + t := ⟨ν - 12, by ring⟩
    have ht : 0 ≤ t := by linarith
    nlinarith [pow_nonneg ht 3, pow_nonneg ht 2]
  refine le_of_mul_le_mul_right ?_ hν0
  calc X * 4 * ((ν + 1) * G) ^ 2 * (ν + 1) * ν = 4 * (ν + 1) ^ 3 * (X * G ^ 2 * ν) := by ring
    _ ≤ 4 * (ν + 1) ^ 3 * Y := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 125 / 27 * ((ν + 1) ^ 2 - 1) * ν * Y := mul_le_mul_of_nonneg_right k1 hY.le
    _ = 125 / 27 * (((ν + 1) ^ 2 - 1) * ν * Y) := by ring
    _ ≤ C * (((ν + 1) ^ 2 - 1) * ν * Y) := mul_le_mul_of_nonneg_right b2 (by positivity)
    _ = Y * C * ((ν + 1) ^ 2 - 1) * ν := by ring
private theorem stirling_base_12 :
    (4 : ℝ) ^ (12 : ℝ) * Real.Gamma (12 + 1) ^ 2 * 12 ≤ ((12 : ℝ) ^ 2 - 1) ^ (12 : ℝ) := by
  have g : Real.Gamma (12 + 1) = 479001600 := by
    have h := Real.Gamma_nat_eq_factorial 12
    rw [show ((12 : ℕ) : ℝ) = 12 by norm_num] at h
    rw [h]
    norm_num [Nat.factorial]
  rw [g, rp 4 12 12 (by norm_num), rp _ 12 12 (by norm_num)]
  norm_num

private theorem stirling_base_25 :
    (4 : ℝ) ^ (25 / 2 : ℝ) * Real.Gamma (25 / 2 + 1) ^ 2 * (25 / 2) ≤
      ((25 / 2 : ℝ) ^ 2 - 1) ^ (25 / 2 : ℝ) := by
  have g : Real.Gamma (25 / 2 + 1) = 7905853580625 * Real.sqrt Real.pi / 2 ^ 13 := by
    have h := Real.Gamma_nat_add_half 13
    have hdf : Nat.doubleFactorial (2 * 13 - 1) = 7905853580625 := by
      norm_num [Nat.doubleFactorial]
    rw [hdf] at h
    rw [show (25 : ℝ) / 2 + 1 = ((13 : ℕ) : ℝ) + 1 / 2 by norm_num, h]
    norm_num
  have p4 : (4 : ℝ) ^ (25 / 2 : ℝ) = 2 ^ 25 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num), rp 2 25 _ (by norm_num)]
  have p5 : ((25 / 2 : ℝ) ^ 2 - 1) ^ (25 / 2 : ℝ) =
      (621 / 4 : ℝ) ^ 12 * Real.sqrt (621 / 4) := by
    rw [show (25 / 2 : ℝ) ^ 2 - 1 = 621 / 4 by norm_num,
      show (25 / 2 : ℝ) = ((12 : ℕ) : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have p6 : (12 : ℝ) ≤ Real.sqrt (621 / 4) := (Real.le_sqrt' (by norm_num)).2 (by norm_num)
  have hpi := Real.pi_lt_d2
  rw [g, p4, p5, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
  calc (2 : ℝ) ^ 25 * (7905853580625 ^ 2 * Real.pi / (2 ^ 13) ^ 2) * (25 / 2)
      ≤ (2 : ℝ) ^ 25 * (7905853580625 ^ 2 * 3.15 / (2 ^ 13) ^ 2) * (25 / 2) := by gcongr
    _ ≤ (621 / 4 : ℝ) ^ 12 * 12 := by norm_num
    _ ≤ (621 / 4 : ℝ) ^ 12 * Real.sqrt (621 / 4) := mul_le_mul_of_nonneg_left p6 (by positivity)

private theorem stirling_all : ∀ m : ℕ,
    (4 : ℝ) ^ (((m + 24 : ℕ) : ℝ) / 2) * Real.Gamma (((m + 24 : ℕ) : ℝ) / 2 + 1) ^ 2 *
      (((m + 24 : ℕ) : ℝ) / 2) ≤ ((((m + 24 : ℕ) : ℝ) / 2) ^ 2 - 1) ^ (((m + 24 : ℕ) : ℝ) / 2)
  | 0 => by
    rw [show ((0 + 24 : ℕ) : ℝ) / 2 = 12 by norm_num]
    exact stirling_base_12
  | 1 => by
    rw [show ((1 + 24 : ℕ) : ℝ) / 2 = 25 / 2 by norm_num]
    exact stirling_base_25
  | (m + 2) => by
    have ih := stirling_all m
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h := stirling_step (ν := ((m + 24 : ℕ) : ℝ) / 2) (by push_cast; linarith) ih
    rw [show ((m + 2 + 24 : ℕ) : ℝ) / 2 = ((m + 24 : ℕ) : ℝ) / 2 + 1 by push_cast; ring]
    exact h

/-- Elementary Gamma bound (Proof of Lemma 5.3 & Theorem 1.5 Step 4):
`Γ(d/2 + 1)^{4/d} ≤ (d + 2)² / 16` for all `d ≥ 2`. -/
theorem gamma_rpow_le_half_add_one (d : ℕ) (hd : 2 ≤ d) :
    Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) ≤ ((d : ℝ) + 2) ^ 2 / 16 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h := gamma_half_bound d hd
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2 := Real.rpow_le_rpow hG.le h (by positivity : (0 : ℝ) ≤ 4 / (d : ℝ))
  rw [← Real.rpow_mul (by positivity), rp _ 2 ((d : ℝ) / 2 * (4 / (d : ℝ)))
    (by field_simp; norm_num)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-- Stirling upper bound for `d ≥ 24` (Proof of Lemma 5.4):
with `ν = d / 2`, `4 Γ(ν+1)^{2/ν} ν^{1/ν} ≤ (ν - 1)(ν + 1)`. -/
theorem stirling_gamma_upper_d24 (d : ℕ) (hd : 24 ≤ d) :
    let ν : ℝ := (d : ℝ) / 2
    4 * Real.Gamma (ν + 1) ^ (2 / ν) * ν ^ (1 / ν) ≤ (ν - 1) * (ν + 1) := by
  intro ν
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 24 := ⟨d - 24, by omega⟩
  have h : (4 : ℝ) ^ ν * Real.Gamma (ν + 1) ^ 2 * ν ≤ (ν ^ 2 - 1) ^ ν := stirling_all m
  have hν : 12 ≤ ν := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    show (12 : ℝ) ≤ ((m + 24 : ℕ) : ℝ) / 2
    push_cast
    linarith
  clear_value ν
  have hν0 : 0 < ν := by linarith
  have ha : 0 < ν ^ 2 - 1 := by nlinarith
  have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : (0 : ℝ) < 4 ^ ν := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (0 : ℝ) ≤ 1 / ν := by positivity
  have h2 := Real.rpow_le_rpow (by positivity) h hinv
  have hνν : ν * (1 / ν) = 1 := by field_simp
  rw [Real.mul_rpow (by positivity) hν0.le, Real.mul_rpow h4.le (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul ha.le, hνν, Real.rpow_one, Real.rpow_one,
    ← Real.rpow_natCast_mul hG.le, show ((2 : ℕ) : ℝ) * (1 / ν) = 2 / ν by push_cast; ring] at h2
  refine h2.trans (le_of_eq ?_)
  ring

/-- `polyaNum O s = polyaC O * s ^ (2 / d)`. -/
private def polyaC {d : ℕ} (O : Set (Euc d)) : ℝ :=
  4 * Real.pi ^ 2 * ((unitBallVol d * vol O) ^ (2 / (d : ℝ)))⁻¹

private theorem wv_pos {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    0 < unitBallVol d * vol O := mul_pos (unitBallVol_pos d) (vol_pos hO)

private theorem polyaC_pos {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) : 0 < polyaC O :=
  mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))
    (inv_pos.2 (Real.rpow_pos_of_pos (wv_pos hO) _))

private theorem polyaNum_eq {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) {s : ℝ}
    (hs : 0 ≤ s) : polyaNum O s = polyaC O * s ^ (2 / (d : ℝ)) := by
  unfold polyaNum polyaC
  rw [Real.div_rpow hs (wv_pos hO).le]
  ring

private theorem polyaNum_pos {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) {s : ℝ}
    (hs : 0 < s) : 0 < polyaNum O s := by
  rw [polyaNum_eq hO hs.le]
  exact mul_pos (polyaC_pos hO) (Real.rpow_pos_of_pos hs _)

/-- Relation `R_O² P_s = 4 Γ(d/2 + 1)^{4/d} s^{2/d}` (eq. (5.1)). -/
theorem equivRadius_sq_mul_polyaNum {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)}
    (hO : IsFiniteVolOpen O) {s : ℝ} (hs : 0 ≤ s) :
    (equivRadius O) ^ 2 * polyaNum O s =
      4 * Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) * s ^ (2 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hv := vol_pos hO
  have hw := unitBallVol_pos d
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpd : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  have hx : (0 : ℝ) ≤ 2 / (d : ℝ) := by positivity
  have a : equivRadius O ^ 2 = (vol O / unitBallVol d) ^ (2 / (d : ℝ)) := by
    unfold equivRadius
    rw [← Real.rpow_mul_natCast (div_pos hv hw).le]
    congr 1
    push_cast
    ring
  have hw2 : unitBallVol d * unitBallVol d =
      Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 := by
    rw [unitBallVol_eq, div_mul_div_comm, ← mul_pow, Real.mul_self_sqrt Real.pi_pos.le, sq]
  have b : vol O / unitBallVol d * (s / (unitBallVol d * vol O)) =
      Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 * s / Real.pi ^ d := by
    have h1 : vol O / unitBallVol d * (s / (unitBallVol d * vol O)) =
        s / (unitBallVol d * unitBallVol d) := by field_simp
    rw [h1, hw2]
    field_simp
  have c1 : (Real.Gamma ((d : ℝ) / 2 + 1) ^ 2) ^ (2 / (d : ℝ)) =
      Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := by
    rw [← Real.rpow_natCast_mul hG.le]
    congr 1
    push_cast
    ring
  have c2 : (Real.pi ^ d) ^ (2 / (d : ℝ)) = Real.pi ^ 2 := by
    rw [← Real.rpow_natCast_mul Real.pi_pos.le, rp _ 2 _ (by push_cast; field_simp)]
  have hpi := Real.pi_pos.ne'
  calc equivRadius O ^ 2 * polyaNum O s
      = 4 * Real.pi ^ 2 * ((vol O / unitBallVol d) ^ (2 / (d : ℝ)) *
          (s / (unitBallVol d * vol O)) ^ (2 / (d : ℝ))) := by
        rw [a]
        unfold polyaNum
        ring
    _ = 4 * Real.pi ^ 2 * (Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) *
          s ^ (2 / (d : ℝ)) / Real.pi ^ 2) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), b,
          Real.div_rpow (by positivity) hpd.le, Real.mul_rpow (by positivity) hs, c1, c2]
    _ = _ := by field_simp

/-- Weyl identity `L_{1,d} |O| P_n^{1 + d/2} = (2n / (d + 2)) P_n` for `n ≥ 1`. -/
theorem L_const_one_mul_vol_mul_polyaNum_rpow {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)}
    (hO : IsFiniteVolOpen O) {ν : ℝ} (hν : 0 < ν) :
    L_const 1 d * vol O * (polyaNum O ν) ^ (1 + (d : ℝ) / 2) =
      (2 * ν / ((d : ℝ) + 2)) * polyaNum O ν := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hv := vol_pos hO
  have hw := unitBallVol_pos d
  have hP := polyaNum_pos hO hν
  have hq : 0 < ν / (unitBallVol d * vol O) := div_pos hν (wv_pos hO)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hT : (0 : ℝ) < (2 * Real.pi) ^ d := pow_pos h2pi d
  have a : polyaNum O ν ^ ((d : ℝ) / 2) =
      (2 * Real.pi) ^ d * (ν / (unitBallVol d * vol O)) := by
    unfold polyaNum
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
      show 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 by field_simp, Real.rpow_one,
      show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring, ← Real.rpow_natCast_mul h2pi.le,
      rp _ d _ (by push_cast; ring)]
  rw [Real.rpow_add hP, Real.rpow_one, a, L_const_one_eq, Real.rpow_neg h2pi.le,
    Real.rpow_natCast]
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  generalize (2 * Real.pi) ^ d = T at hT ⊢
  field_simp

private theorem hasDerivAt_pow_div {x : ℝ} (hx : 0 < x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (1 + x) / (1 + x)) (t ^ x) t := by
  have h := (Real.hasDerivAt_rpow_const (x := t) (p := 1 + x) (Or.inr (by linarith))).div_const
    (1 + x)
  have e : (1 + x) * t ^ (1 + x - 1) / (1 + x) = t ^ x := by
    have hne : 1 + x ≠ 0 := by linarith
    rw [show 1 + x - 1 = x by ring]
    field_simp
  rwa [e] at h

private theorem hasDerivAt_quad (m c a t : ℝ) :
    HasDerivAt (fun t : ℝ => m * t + c * ((t - a) * (t - a) / 2)) (m + c * (t - a)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 : HasDerivAt (fun t : ℝ => m * t) (m * 1) t := (hasDerivAt_id t).const_mul m
  have h3 := h2.add (((h1.mul h1).div_const 2).const_mul c)
  convert h3 using 1
  ring

private theorem step_up {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ (1 + x) / (1 + x) - a ^ (1 + x) / (1 + x) ≤ (b - a) * b ^ x := by
  have h := mono_of_deriv (G := fun t : ℝ =>
      (b ^ x * t + 0 * ((t - a) * (t - a) / 2)) - t ^ (1 + x) / (1 + x))
    (g := fun t : ℝ => (b ^ x + 0 * (t - a)) - t ^ x) hab
    (fun t _ => (hasDerivAt_quad (b ^ x) 0 a t).sub (hasDerivAt_pow_div hx t))
    (fun t ht => by
      have h1 := Real.rpow_le_rpow (ha.trans ht.1) ht.2 hx.le
      beta_reduce
      linarith)
  beta_reduce at h
  linarith

private theorem step_trap {x a : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (ha : 0 ≤ a) :
    (a ^ x + (a + 1) ^ x) / 2 ≤ (a + 1) ^ (1 + x) / (1 + x) - a ^ (1 + x) / (1 + x) := by
  have h := mono_of_deriv (a := a) (b := a + 1) (G := fun t : ℝ => t ^ (1 + x) / (1 + x) -
      (a ^ x * t + ((a + 1) ^ x - a ^ x) * ((t - a) * (t - a) / 2)))
    (g := fun t : ℝ => t ^ x - (a ^ x + ((a + 1) ^ x - a ^ x) * (t - a))) (by linarith)
    (fun t _ => (hasDerivAt_pow_div hx t).sub (hasDerivAt_quad (a ^ x) _ a t))
    (fun t ht => by
      have h1 := (Real.concaveOn_rpow hx.le hx1).2 (Set.mem_Ici.2 ha)
        (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ a + 1))
        (by linarith [ht.2] : (0 : ℝ) ≤ 1 - (t - a)) (by linarith [ht.1] : (0 : ℝ) ≤ t - a)
        (by ring)
      simp only [smul_eq_mul] at h1
      rw [show (1 - (t - a)) * a + (t - a) * (a + 1) = t by ring] at h1
      beta_reduce
      linarith)
  beta_reduce at h
  linarith

private theorem step_mid {x k : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hk : 1 ≤ k) :
    (k + 1 / 2) ^ (1 + x) / (1 + x) - (k - 1 / 2) ^ (1 + x) / (1 + x) ≤ k ^ x := by
  have hk0 : 0 < k := by linarith
  have h := mono_of_deriv (a := k - 1 / 2) (b := k + 1 / 2) (G := fun t : ℝ =>
      (k ^ x * t + (k ^ x * x / k) * ((t - k) * (t - k) / 2)) - t ^ (1 + x) / (1 + x))
    (g := fun t : ℝ => (k ^ x + (k ^ x * x / k) * (t - k)) - t ^ x) (by linarith)
    (fun t _ => (hasDerivAt_quad (k ^ x) _ k t).sub (hasDerivAt_pow_div hx t))
    (fun t ht => by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have h0 : 0 ≤ t / k := div_nonneg ht0 hk0.le
      have h1 : (t / k) ^ x ≤ 1 + x * (t / k - 1) := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hx.le (show 0 ≤ 1 - x by linarith) h0 zero_le_one (by ring)
        simpa [Real.one_rpow] using hgm.trans_eq (by ring)
      rw [Real.div_rpow ht0 hk0.le] at h1
      have hkx : 0 < k ^ x := Real.rpow_pos_of_pos hk0 _
      rw [div_le_iff₀ hkx] at h1
      have e : (1 + x * (t / k - 1)) * k ^ x = k ^ x + (k ^ x * x / k) * (t - k) := by
        field_simp
      beta_reduce
      linarith)
  beta_reduce at h
  linarith

private theorem sum_lower {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (n : ℝ) ^ (1 + x) / (1 + x) ≤ ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ x := by
  induction n with
  | zero =>
    have hne : 1 + x ≠ 0 := by linarith
    simp [Real.zero_rpow hne]
  | succ n ih =>
    have h := step_up hx (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    rw [Finset.sum_range_succ, cs_real]
    linarith

private theorem sum_lower' {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (n : ℝ) ^ (1 + x) / (1 + x) ≤ (∑ k ∈ Finset.range n, (k : ℝ) ^ x) + (n : ℝ) ^ x := by
  induction n with
  | zero =>
    have hne : 1 + x ≠ 0 := by linarith
    simp [Real.zero_rpow hne, Real.zero_rpow hx.ne']
  | succ n ih =>
    have h := step_up hx (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    rw [Finset.sum_range_succ, cs_real]
    linarith

private theorem sum_upper {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ x) ≤
      (n : ℝ) ^ (1 + x) / (1 + x) + (n : ℝ) ^ x / 2 := by
  induction n with
  | zero =>
    have hne : 1 + x ≠ 0 := by linarith
    simp [Real.zero_rpow hne, Real.zero_rpow hx.ne']
  | succ n ih =>
    have h := step_trap hx hx1 (Nat.cast_nonneg n)
    rw [Finset.sum_range_succ, cs_real]
    linarith

private theorem sum_mid {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 1 / 2) ^ (1 + x) / (1 + x) - (1 / 2 : ℝ) ^ (1 + x) / (1 + x) ≤
      ∑ k ∈ Finset.range n, (k : ℝ) ^ x := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_one, Nat.cast_one, Nat.cast_zero, Real.zero_rpow hx.ne',
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self]
  | succ n hn ih =>
    have h := step_mid hx hx1 (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))
    rw [Finset.sum_range_succ, cs_real, show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring]
    linarith

private theorem exp_facts {d : ℕ} (hd : 2 ≤ d) :
    (0 : ℝ) < d ∧ (0 : ℝ) < 2 / (d : ℝ) ∧ 2 / (d : ℝ) ≤ 1 ∧
      1 / (1 + 2 / (d : ℝ)) = (d : ℝ) / ((d : ℝ) + 2) := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨hd0, by positivity, (div_le_one hd0).2 h2, ?_⟩
  field_simp

private theorem rpow_one_add_eq {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    t ^ (1 + x) = t * t ^ x := by
  rw [Real.rpow_add' ht (by linarith), Real.rpow_one]

private theorem sum_polya_succ {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (n : ℕ) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) =
      polyaC O * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (2 / (d : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polyaNum_eq hO (Nat.cast_nonneg _), cs_real]

private theorem sum_polya {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (n : ℕ) :
    (∑ k ∈ Finset.range n, polyaNum O (k : ℝ)) =
      polyaC O * ∑ k ∈ Finset.range n, (k : ℝ) ^ (2 / (d : ℝ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [polyaNum_eq hO (Nat.cast_nonneg _)]

/-- Eq. (5.2): Trapezoidal upper bound for `∑_{k=1}^n P_k`. -/
theorem trapezoidal_polya_sum {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      polyaNum O (n : ℝ) * ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) + 1 / 2) := by
  obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
  have h := mul_le_mul_of_nonneg_left (sum_upper hx hx1 n) (polyaC_pos hO).le
  rw [sum_polya_succ hO, polyaNum_eq hO (Nat.cast_nonneg n)]
  refine h.trans (le_of_eq ?_)
  rw [rpow_one_add_eq hx (Nat.cast_nonneg n), div_eq_mul_one_div _ (1 + 2 / (d : ℝ)), hr]
  ring

/-- Step 1 of Theorem 1.5(1.8): Midpoint lower bound for `∑_{k=0}^{n-1} P_k`. -/
theorem midpoint_polya_sum_neumann {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (n : ℕ) (hn : 1 ≤ n) :
    polyaNum O (n : ℝ) *
      ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) -
        (1 / 2 + (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) / (2 * (1 + 2 / (d : ℝ))))) ≤
      (∑ k ∈ Finset.range n, polyaNum O (k : ℝ)) := by
  obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have h := sum_mid hx hx1 n hn
  rw [sum_polya hO, polyaNum_eq hO hn0.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (polyaC_pos hO).le
  have hnx : 0 < (n : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have e1 : (n : ℝ) ^ (2 / (d : ℝ)) * (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) =
      (1 / 2 : ℝ) ^ (2 / (d : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hn0.le,
      Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
    have h2 : 0 < (2 : ℝ) ^ (2 / (d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    field_simp
  have e2 : (1 / 2 : ℝ) ^ (1 + 2 / (d : ℝ)) = 1 / 2 * (1 / 2 : ℝ) ^ (2 / (d : ℝ)) :=
    rpow_one_add_eq hx (by norm_num)
  have hinv : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have b := one_add_mul_self_le_rpow_one_add (s := -(1 / (2 * (n : ℝ)))) (by linarith)
    (p := 1 + 2 / (d : ℝ)) (by linarith)
  have e3 : ((n : ℝ) - 1 / 2) ^ (1 + 2 / (d : ℝ)) =
      (n : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * (1 + -(1 / (2 * (n : ℝ)))) ^ (1 + 2 / (d : ℝ)) := by
    rw [← rpow_one_add_eq hx hn0.le, ← Real.mul_rpow hn0.le (by linarith)]
    congr 1
    field_simp
    ring
  have b2 := mul_le_mul_of_nonneg_left b (mul_pos hn0 hnx).le
  rw [← e3] at b2
  have e4 : (n : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * (1 + (1 + 2 / (d : ℝ)) * -(1 / (2 * (n : ℝ)))) =
      (n : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) - (1 + 2 / (d : ℝ)) * (n : ℝ) ^ (2 / (d : ℝ)) / 2 := by
    field_simp
    ring
  rw [e4] at b2
  have hr2 : (n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) = (n : ℝ) / (1 + 2 / (d : ℝ)) := by
    rw [div_eq_mul_one_div (n : ℝ) (1 + 2 / (d : ℝ)), hr]
    ring
  rw [e2, hr2]
  have hX : 0 < 1 + 2 / (d : ℝ) := by linarith
  generalize (n : ℝ) ^ (2 / (d : ℝ)) = N at *
  generalize (1 / 2 : ℝ) ^ (2 / (d : ℝ)) = H at *
  generalize (2 * (n : ℝ)) ^ (-(2 : ℝ) / (d : ℝ)) = J at *
  generalize ((n : ℝ) - 1 / 2) ^ (1 + 2 / (d : ℝ)) = Q at *
  generalize 1 + 2 / (d : ℝ) = X at *
  have e5 : N * ((n : ℝ) / X - (1 / 2 + J / (2 * X))) =
      ((n : ℝ) * N - X * N / 2) / X - 1 / 2 * (N * J) / X := by
    field_simp
    ring
  rw [e5, e1]
  have h9 := div_le_div_of_nonneg_right b2 hX.le
  linarith

/-- Eq. (5.5): Simple lower bound `∑_{k=0}^{n-1} P_k ≥ (d/(d+2)) n P_n - P_n`. -/
theorem lower_polya_sum_neumann {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (n : ℕ) (hn : 1 ≤ n) :
    ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * polyaNum O (n : ℝ) - polyaNum O (n : ℝ) ≤
      (∑ k ∈ Finset.range n, polyaNum O (k : ℝ)) := by
  obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
  have h := mul_le_mul_of_nonneg_left (sum_lower' hx n) (polyaC_pos hO).le
  rw [sum_polya hO, polyaNum_eq hO (Nat.cast_nonneg n)]
  rw [rpow_one_add_eq hx (Nat.cast_nonneg n), div_eq_mul_one_div _ (1 + 2 / (d : ℝ)), hr,
    mul_add] at h
  have e : polyaC O * ((n : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 2))) =
      (d : ℝ) / ((d : ℝ) + 2) * (n : ℝ) * (polyaC O * (n : ℝ) ^ (2 / (d : ℝ))) := by ring
  rw [e] at h
  linarith

private theorem abel_ineq (s a : ℕ → ℝ) (hs : ∀ k, s (k + 1) ≤ s k)
    (hD : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, a k) (n : ℕ) :
    s n * (∑ k ∈ Finset.range n, a k) ≤ ∑ k ∈ Finset.range n, s k * a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_right (hs n) (hD (n + 1))
    rw [Finset.sum_range_succ] at h1 ⊢
    rw [Finset.sum_range_succ]
    nlinarith

private theorem convex_tangent {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    f x + derivWithin f (Set.Ioi x) x * (y - x) ≤ f y := by
  have hxi : x ∈ interior (Set.Ioi (0 : ℝ)) := by
    rw [interior_Ioi]
    exact hx
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h := hf.rightDeriv_le_slope_of_mem_interior hxi (Set.mem_Ioi.2 hy) hxy
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h
    linarith
  · subst hxy
    simp
  · have h := (hf.slope_le_leftDeriv_of_mem_interior (Set.mem_Ioi.2 hy) hxi hxy).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hxi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at h
    linarith

private theorem convex_sum_le {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hanti : AntitoneOn f (Set.Ioi 0)) (e p : ℕ → ℝ) (he : ∀ k, 0 < e k) (hp : ∀ k, 0 < p k)
    (hem : Monotone e)
    (hsum : ∀ n, (∑ k ∈ Finset.range n, p k) ≤ ∑ k ∈ Finset.range n, e k) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (e k)) ≤ ∑ k ∈ Finset.range n, f (p k) := by
  have hint : ∀ x : ℝ, 0 < x → x ∈ interior (Set.Ioi (0 : ℝ)) := by
    intro x hx
    rw [interior_Ioi]
    exact hx
  have hs0 : 0 ≤ -derivWithin f (Set.Ioi (e n)) (e n) := by
    have h1 := convex_tangent hf (he n) (by linarith [he n] : 0 < e n + 1)
    have h2 := hanti (Set.mem_Ioi.2 (he n)) (Set.mem_Ioi.2 (by linarith [he n] : 0 < e n + 1))
      (by linarith)
    rw [show e n + 1 - e n = 1 by ring, mul_one] at h1
    linarith
  have hsa : ∀ k, -derivWithin f (Set.Ioi (e (k + 1))) (e (k + 1)) ≤
      -derivWithin f (Set.Ioi (e k)) (e k) := by
    intro k
    exact neg_le_neg (hf.monotoneOn_rightDeriv (hint _ (he k)) (hint _ (he (k + 1)))
      (hem (Nat.le_succ k)))
  have hD : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, (e k - p k) := by
    intro n
    rw [Finset.sum_sub_distrib]
    linarith [hsum n]
  have h1 := abel_ineq (fun k => -derivWithin f (Set.Ioi (e k)) (e k)) (fun k => e k - p k)
    hsa hD n
  beta_reduce at h1
  have h2 := mul_nonneg hs0 (hD n)
  have h3 : (∑ k ∈ Finset.range n, -derivWithin f (Set.Ioi (e k)) (e k) * (e k - p k)) ≤
      ∑ k ∈ Finset.range n, (f (p k) - f (e k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h4 := convex_tangent hf (he k) (hp k)
    linarith
  rw [Finset.sum_sub_distrib] at h3
  linarith

private theorem pos_sum {p : ℕ → ℝ} (hp : Monotone p) (Λ : ℝ) (N : ℕ) :
    ∃ m : ℕ, (∑ k ∈ Finset.range N, posPart (Λ - p k)) ≤
      (m : ℝ) * Λ - ∑ k ∈ Finset.range m, p k := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    by_cases h : p N < Λ
    · refine ⟨N + 1, le_of_eq ?_⟩
      have h1 : (∑ k ∈ Finset.range (N + 1), posPart (Λ - p k)) =
          ∑ k ∈ Finset.range (N + 1), (Λ - p k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have h2 : p k ≤ p N := hp (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        exact posPart_of_nonneg (by linarith)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · obtain ⟨m, hm⟩ := ih
      refine ⟨m, ?_⟩
      rw [Finset.sum_range_succ, posPart_of_nonpos (by linarith), add_zero]
      exact hm
private theorem polya_succ_mono {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    Monotone (fun k : ℕ => polyaNum O ((k + 1 : ℕ) : ℝ)) := by
  intro i j hij
  beta_reduce
  rw [polyaNum_eq hO (Nat.cast_nonneg _), polyaNum_eq hO (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (polyaC_pos hO).le
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ hij)
    (exp_facts hd).2.1.le

private theorem riesz_one {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {Λ : ℝ} (hΛ : 0 < Λ) (N : ℕ) :
    (∑ k ∈ Finset.range N, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ))) ≤
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) := by
  obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
  have hC := polyaC_pos hO
  obtain ⟨m, hm⟩ := pos_sum (polya_succ_mono hd hO) Λ N
  refine hm.trans ?_
  obtain ⟨s, hs, hsΛ⟩ : ∃ s : ℝ, 0 < s ∧ polyaC O * s ^ (2 / (d : ℝ)) = Λ := by
    have hq : 0 < Λ / polyaC O := div_pos hΛ hC
    refine ⟨(Λ / polyaC O) ^ ((d : ℝ) / 2), Real.rpow_pos_of_pos hq _, ?_⟩
    rw [← Real.rpow_mul hq.le, show (d : ℝ) / 2 * (2 / (d : ℝ)) = 1 by field_simp, Real.rpow_one]
    field_simp
  have key := L_const_one_mul_vol_mul_polyaNum_rpow hd hO hs
  rw [polyaNum_eq hO hs.le, hsΛ] at key
  rw [key, sum_polya_succ hO]
  have h1 := mul_le_mul_of_nonneg_left (sum_lower hx m) hC.le
  have hms : 0 ≤ (m : ℝ) / s := div_nonneg (Nat.cast_nonneg m) hs.le
  have b := one_add_mul_self_le_rpow_one_add (s := (m : ℝ) / s - 1) (by linarith)
    (p := 1 + 2 / (d : ℝ)) (by linarith)
  have hsx : 0 < s ^ (1 + 2 / (d : ℝ)) := Real.rpow_pos_of_pos hs _
  rw [show 1 + ((m : ℝ) / s - 1) = (m : ℝ) / s by ring,
    Real.div_rpow (Nat.cast_nonneg m) hs.le, le_div_iff₀ hsx] at b
  have hX : 0 < 1 + 2 / (d : ℝ) := by linarith
  have b2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right b hX.le) hC.le
  have e : polyaC O * ((1 + (1 + 2 / (d : ℝ)) * ((m : ℝ) / s - 1)) * s ^ (1 + 2 / (d : ℝ)) /
      (1 + 2 / (d : ℝ))) = Λ * (s * (1 / (1 + 2 / (d : ℝ))) + m - s) := by
    rw [rpow_one_add_eq hx hs.le, ← hsΛ]
    generalize s ^ (2 / (d : ℝ)) = Z
    generalize 1 + 2 / (d : ℝ) = X at hX ⊢
    field_simp
    ring
  rw [e, hr] at b2
  have hf : 2 * s / ((d : ℝ) + 2) * Λ = Λ * (s - s * ((d : ℝ) / ((d : ℝ) + 2))) := by
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [hf]
  nlinarith

private theorem riesz_gt {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {σ Λ : ℝ} (hσ : 1 < σ) (hΛ : 0 < Λ) (N : ℕ) :
    (∑ k ∈ Finset.range N, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ≤
      L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by
  have hv := vol_pos hO
  have hσσ : 0 ≤ σ * (σ - 1) := mul_nonneg (by linarith) (by linarith)
  have hP : ∀ k : ℕ, 0 < polyaNum O ((k + 1 : ℕ) : ℝ) := fun k =>
    polyaNum_pos hO (by exact_mod_cast Nat.succ_pos k)
  have hcp : ∀ k : ℕ, Continuous (fun μ : ℝ => posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ))) :=
    fun k => posPart_cont.comp (continuous_id.sub continuous_const)
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hcr : Continuous (fun μ : ℝ => vol O * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 + (d : ℝ) / 2)))
  have hcs : Continuous (fun μ : ℝ => ∑ k ∈ Finset.range N,
      posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ))) :=
    continuous_finsetSum _ fun k _ => hcp k
  have e1 : (∑ k ∈ Finset.range N, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) =
      σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        ∑ k ∈ Finset.range N, posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ)) := by
    have e2 : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        ∑ k ∈ Finset.range N, posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ))) =
        ∑ k ∈ Finset.range N, ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
          posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ)) := by
      rw [← intervalIntegral.integral_finsetSum
        (fun k _ => al_integrable' hσ Λ (hcp k).continuousOn)]
      refine intervalIntegral.integral_congr fun μ _ => ?_
      beta_reduce
      rw [Finset.mul_sum]
    rw [e2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => aizenman_lieb_pointwise hσ hΛ (hP k).le
  have h1 : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        ∑ k ∈ Finset.range N, posPart (μ - polyaNum O ((k + 1 : ℕ) : ℝ))) ≤
      ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        (vol O * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) := by
    refine intervalIntegral.integral_mono_on hΛ.le (al_integrable' hσ Λ hcs.continuousOn)
      (al_integrable' hσ Λ hcr.continuousOn) fun μ hμ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (sub_nonneg.2 hμ.2) _)
    rcases hμ.1.eq_or_lt with h0 | h0
    · rw [← h0]
      have h2 : (∑ k ∈ Finset.range N, posPart (0 - polyaNum O ((k + 1 : ℕ) : ℝ))) = 0 :=
        Finset.sum_eq_zero fun k _ => posPart_of_nonpos (by linarith [hP k])
      rw [h2]
      exact mul_nonneg hv.le (mul_nonneg (L_const_pos 1 zero_le_one d).le
        (Real.rpow_nonneg le_rfl _))
    · refine (riesz_one hd hO h0 N).trans (le_of_eq ?_)
      ring
  have e3 : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        (vol O * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2)))) =
      vol O * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) *
        (L_const 1 d * μ ^ (1 + (d : ℝ) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun μ _ => ?_
    beta_reduce
    ring
  have key := aizenman_lieb_weyl_const (d := d) (by omega) hσ hΛ
  rw [e1]
  refine (mul_le_mul_of_nonneg_left h1 hσσ).trans (le_of_eq ?_)
  rw [e3]
  linear_combination vol O * key

private theorem riesz_all {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {σ Λ : ℝ} (hσ : 1 ≤ σ) (hΛ : 0 < Λ) (N : ℕ) :
    (∑ k ∈ Finset.range N, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ≤
      L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by
  rcases hσ.eq_or_lt with h | h
  · subst h
    simp only [Real.rpow_one]
    exact riesz_one hd hO hΛ N
  · exact riesz_gt hd hO h hΛ N

private theorem riesz_fun_convex {σ : ℝ} (hσ : 1 ≤ σ) (Λ : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => posPart (Λ - t) ^ σ) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
  beta_reduce
  have h1 : posPart (Λ - (a • x + b • y)) ≤ a • posPart (Λ - x) + b • posPart (Λ - y) := by
    simp only [smul_eq_mul]
    have hx1 : Λ - x ≤ posPart (Λ - x) := le_max_left _ _
    have hy1 : Λ - y ≤ posPart (Λ - y) := le_max_left _ _
    have k1 := mul_le_mul_of_nonneg_left hx1 ha
    have k2 := mul_le_mul_of_nonneg_left hy1 hb
    have k3 := mul_nonneg ha (posPart_nonneg' (Λ - x))
    have k4 := mul_nonneg hb (posPart_nonneg' (Λ - y))
    have k5 : Λ - (a * x + b * y) = a * (Λ - x) + b * (Λ - y) := by
      linear_combination (-Λ) * hab
    refine max_le ?_ (by linarith)
    linarith
  exact (Real.rpow_le_rpow (posPart_nonneg' _) h1 (by linarith)).trans
    ((convexOn_rpow hσ).2 (Set.mem_Ici.2 (posPart_nonneg' _)) (Set.mem_Ici.2 (posPart_nonneg' _))
      ha hb hab)

private theorem neg_rpow_convex {s : ℝ} (hs : 0 ≤ s) :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ => t ^ (-s)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hz0 : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have h2 := convexOn_exp.2 (Set.mem_univ (Real.log x * -s)) (Set.mem_univ (Real.log y * -s))
    ha hb hab
  beta_reduce
  rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hz0]
  refine le_trans (Real.exp_le_exp.2 ?_) h2
  have h3 := mul_le_mul_of_nonneg_right h1 hs
  simp only [smul_eq_mul] at h3 ⊢
  linarith

private theorem zeta_real {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ p) = (riemannZeta ((p : ℝ) : ℂ)).re := by
  have h : riemannZeta ((p : ℝ) : ℂ) = ((∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ p : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (s := ((p : ℝ) : ℂ)) (by simpa using hp), Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast, Nat.cast_succ]
  rw [h, Complex.ofReal_re]

/-- Deduction of Corollary 1.7 from Theorem 1.4 (`∀ n ≥ 1, ∑_{k<n} P_{k+1} ≤ ∑_{k<n} λ_k`). -/
theorem cor_1_7_of_dirichlet_sums
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (eig : ℕ → ℝ) (heig_pos : ∀ k : ℕ, 0 < eig k)
    (heig_mono : Monotone eig) (heig_tendsto : Tendsto eig atTop atTop)
    (hsums : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
        (∑ k ∈ Finset.range n, eig k)) :
    (∀ (f : ℝ → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f →
      AntitoneOn f (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (∀ n : ℕ,
        (∑ k ∈ Finset.range n, f (eig k)) ≤
          (∑ k ∈ Finset.range n, f (polyaNum O ((k + 1 : ℕ) : ℝ)))) ∧
      (∑' k : ℕ, ENNReal.ofReal (f (eig k))) ≤
        (∑' k : ℕ, ENNReal.ofReal (f (polyaNum O ((k + 1 : ℕ) : ℝ))))) ∧
    (∀ (σ Λ : ℝ), 1 ≤ σ → 0 < Λ →
      Summable (fun k : ℕ => posPart (Λ - eig k) ^ σ) ∧
      Summable (fun k : ℕ => posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ∧
      (∑' k : ℕ, posPart (Λ - eig k) ^ σ) ≤
        (∑' k : ℕ, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ∧
      (∑' k : ℕ, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ≤
        L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2)) ∧
    (∀ (s : ℝ), (d : ℝ) / 2 < s →
      Summable (fun k : ℕ => (eig k) ^ (-s)) ∧
      (∑' k : ℕ, (eig k) ^ (-s)) ≤
        (4 * Real.pi ^ 2) ^ (-s) * (unitBallVol d * vol O) ^ (2 * s / (d : ℝ)) *
          (riemannZeta ((2 * s / (d : ℝ) : ℝ) : ℂ)).re) := by
  have hP : ∀ k : ℕ, 0 < polyaNum O ((k + 1 : ℕ) : ℝ) := fun k =>
    polyaNum_pos hO (by exact_mod_cast Nat.succ_pos k)
  have hsum' : ∀ n : ℕ, (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.range n, eig k := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · exact hsums n h
  have part1_real : ∀ (f : ℝ → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f →
      AntitoneOn f (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (∀ n : ℕ,
        (∑ k ∈ Finset.range n, f (eig k)) ≤
          (∑ k ∈ Finset.range n, f (polyaNum O ((k + 1 : ℕ) : ℝ)))) ∧
      (Summable (fun k : ℕ => f (polyaNum O ((k + 1 : ℕ) : ℝ))) →
        Summable (fun k : ℕ => f (eig k)) ∧
        (∑' k : ℕ, f (eig k)) ≤
          (∑' k : ℕ, f (polyaNum O ((k + 1 : ℕ) : ℝ)))) := by
    intro f hf hanti hnn
    have h1 := convex_sum_le hf hanti eig (fun k => polyaNum O ((k + 1 : ℕ) : ℝ)) heig_pos hP
      heig_mono hsum'
    refine ⟨h1, fun hS => ?_⟩
    have h2 : ∀ n : ℕ, (∑ k ∈ Finset.range n, f (eig k)) ≤
        ∑' k : ℕ, f (polyaNum O ((k + 1 : ℕ) : ℝ)) := fun n =>
      (h1 n).trans (hS.sum_le_tsum (Finset.range n) fun k _ => hnn _ (hP k))
    exact ⟨summable_of_sum_range_le (fun k => hnn _ (heig_pos k)) h2,
      Real.tsum_le_of_sum_range_le (fun k => hnn _ (heig_pos k)) h2⟩
  have part1 : ∀ (f : ℝ → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f →
      AntitoneOn f (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (∀ n : ℕ,
        (∑ k ∈ Finset.range n, f (eig k)) ≤
          (∑ k ∈ Finset.range n, f (polyaNum O ((k + 1 : ℕ) : ℝ)))) ∧
      (∑' k : ℕ, ENNReal.ofReal (f (eig k))) ≤
        (∑' k : ℕ, ENNReal.ofReal (f (polyaNum O ((k + 1 : ℕ) : ℝ)))) := by
    intro f hf hanti hnn
    have h1 := (part1_real f hf hanti hnn).1
    refine ⟨h1, ?_⟩
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn _ (heig_pos k))]
    calc ENNReal.ofReal (∑ k ∈ Finset.range n, f (eig k))
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range n, f (polyaNum O ((k + 1 : ℕ) : ℝ))) :=
            ENNReal.ofReal_le_ofReal (h1 n)
      _ = ∑ k ∈ Finset.range n, ENNReal.ofReal (f (polyaNum O ((k + 1 : ℕ) : ℝ))) :=
            ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn _ (hP k))
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (f (polyaNum O ((k + 1 : ℕ) : ℝ))) :=
            ENNReal.sum_le_tsum (Finset.range n)
  refine ⟨part1, ?_, ?_⟩
  · intro σ Λ hσ hΛ
    have hnn : ∀ x : ℝ, 0 ≤ posPart (Λ - x) ^ σ := fun x => Real.rpow_nonneg (posPart_nonneg' _) _
    have hb := riesz_all hd hO hσ hΛ
    have hS : Summable (fun k : ℕ => posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) :=
      summable_of_sum_range_le (fun k => hnn _) hb
    have hanti : AntitoneOn (fun t : ℝ => posPart (Λ - t) ^ σ) (Set.Ioi 0) := by
      intro x _ y _ hxy
      refine Real.rpow_le_rpow (posPart_nonneg' _) ?_ (by linarith)
      exact max_le_max (by linarith) le_rfl
    have h := (part1_real _ (riesz_fun_convex hσ Λ) hanti fun x _ => hnn x).2 hS
    exact ⟨h.1, hS, h.2, Real.tsum_le_of_sum_range_le (fun k => hnn _) hb⟩
  · intro s hs
    obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
    have hs0 : 0 < s := by linarith
    have hp : 1 < 2 * s / (d : ℝ) := by
      rw [lt_div_iff₀ hd0]
      linarith
    have hwv := wv_pos hO
    have hw : 0 < unitBallVol d * vol O := hwv
    have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := mul_pos (by norm_num) (pow_pos Real.pi_pos 2)
    have e : ∀ k : ℕ, polyaNum O ((k + 1 : ℕ) : ℝ) ^ (-s) =
        (4 * Real.pi ^ 2) ^ (-s) * (unitBallVol d * vol O) ^ (2 * s / (d : ℝ)) *
          (1 / ((k + 1 : ℕ) : ℝ) ^ (2 * s / (d : ℝ))) := by
      intro k
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hq : 0 < ((k + 1 : ℕ) : ℝ) / (unitBallVol d * vol O) := div_pos hk hw
      unfold polyaNum
      rw [Real.mul_rpow hpi.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
        show 2 / (d : ℝ) * -s = -(2 * s / (d : ℝ)) by ring, Real.rpow_neg hq.le,
        Real.div_rpow hk.le hw.le, inv_div]
      ring
    have hS0 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (2 * s / (d : ℝ))) :=
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * s / (d : ℝ))) 1).2
        (Real.summable_one_div_nat_rpow.2 hp)
    have hS : Summable (fun k : ℕ => polyaNum O ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
      simp only [e]
      exact hS0.mul_left _
    have hanti : AntitoneOn (fun t : ℝ => t ^ (-s)) (Set.Ioi 0) := by
      intro x hx _ _ hxy
      exact Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
    have h := (part1_real _ (neg_rpow_convex hs0.le) hanti
      fun x hx => Real.rpow_nonneg hx.le _).2 hS
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    simp only [e]
    rw [tsum_mul_left, zeta_real hp]

private theorem freq_aux {y c B : ℝ} (hy : 0 < y) (hy2 : y ≤ 1 / 2) (hc : 0 < c) (hB : 0 ≤ B)
    (a : ℕ → ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → 2 * c * ((n : ℝ) * (n : ℝ) ^ y) - B * ((n : ℝ) ^ y * (n : ℝ) ^ y) ≤
      ∑ k ∈ Finset.range n, a k) :
    ∃ᶠ k : ℕ in atTop, c * ((k : ℝ) + 1) ^ y ≤ a k := by
  by_contra hn
  rw [Filter.not_frequently, Filter.eventually_atTop] at hn
  obtain ⟨K, hK⟩ := hn
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ Finset.range K, a k := ⟨_, rfl⟩
  have claim : ∀ m : ℕ, (∑ k ∈ Finset.range (K + m), a k) ≤
      S + (m : ℝ) * (c * ((K + m : ℕ) : ℝ) ^ y) := by
    intro m
    induction m with
    | zero => simp [hS]
    | succ m ih =>
      have h1 := hK (K + m) (Nat.le_add_right K m)
      push Not at h1
      have e : ((K + (m + 1) : ℕ) : ℝ) = ((K + m : ℕ) : ℝ) + 1 := by push_cast; ring
      have h2 : ((K + m : ℕ) : ℝ) ^ y ≤ (((K + m : ℕ) : ℝ) + 1) ^ y :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hy.le
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hc.le)
        (Nat.cast_nonneg (α := ℝ) m)
      rw [← Nat.add_assoc, Finset.sum_range_succ, Nat.add_assoc, e, cs_real]
      linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ y) atTop atTop :=
    (tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((|S| + B + 1) / c))
  have h1 := claim (N + 1)
  have h2 := h (K + (N + 1)) (by omega)
  have h3 := hN (K + (N + 1)) (by omega)
  have hn1 : (1 : ℝ) ≤ ((K + (N + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + (N + 1))
  have hmn : ((N + 1 : ℕ) : ℝ) ≤ ((K + (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N + 1 ≤ K + (N + 1))
  generalize ((K + (N + 1) : ℕ) : ℝ) = n at *
  generalize ((N + 1 : ℕ) : ℝ) = m at *
  have hn0 : 0 < n := by linarith
  have hu : 0 < n ^ y := Real.rpow_pos_of_pos hn0 _
  have huu : n ^ y * n ^ y ≤ n := by
    rw [← Real.rpow_add hn0]
    calc n ^ (y + y) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = n := Real.rpow_one n
  generalize n ^ y = u at *
  rw [div_le_iff₀ hc] at h3
  have k1 : m * (c * u) ≤ n * (c * u) := mul_le_mul_of_nonneg_right hmn (by positivity)
  have k2 : B * (u * u) ≤ B * n := mul_le_mul_of_nonneg_left huu hB
  have k3 : n * (|S| + B + 1) ≤ n * (u * c) := mul_le_mul_of_nonneg_left h3 hn0.le
  have k4 : S ≤ |S| := le_abs_self S
  have k5 : |S| ≤ n * |S| := le_mul_of_one_le_left (abs_nonneg S) hn1
  nlinarith

private theorem half_exp {d : ℕ} (hd : 2 ≤ d) :
    (0 : ℝ) < 1 / (d : ℝ) ∧ 1 / (d : ℝ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h2⟩

private theorem rpow_two_div {d : ℕ} {t : ℝ} (ht : 0 < t) :
    t ^ (2 / (d : ℝ)) = t ^ (1 / (d : ℝ)) * t ^ (1 / (d : ℝ)) := by
  rw [← Real.rpow_add ht]
  congr 1
  ring

/-- `polyaC O` splits into a factor from `d` and the power of `vol O`. -/
private theorem polyaC_split {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    polyaC O = 4 * Real.pi ^ 2 * (unitBallVol d ^ (2 / (d : ℝ)))⁻¹ *
      vol O ^ (-(2 : ℝ) / (d : ℝ)) := by
  unfold polyaC
  rw [Real.mul_rpow (unitBallVol_pos d).le (vol_pos hO).le, neg_div,
    Real.rpow_neg (vol_pos hO).le, mul_inv]
  ring

/-- Deduction of Corollary 1.6 (Dirichlet part) from Theorem 1.1 (`σ = 1` ball bound). -/
theorem cor_1_6_dirichlet_of_bound
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (eig : ℕ → ℝ),
          (∀ (Λ : ℝ), 0 < Λ →
            Summable (fun k : ℕ => posPart (Λ - eig k)) ∧
            (∑' k : ℕ, posPart (Λ - eig k)) ≤
              L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) *
                (1 - (d : ℝ) / Real.sqrt (((d : ℝ) + 1) ^ 2 +
                  (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2))) →
          ∃ᶠ (k : ℕ) in atTop,
            polyaNum O ((k + 1 : ℕ) : ℝ) +
              c * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) ≤
              eig k := by
  obtain ⟨hd0, hx, hx1, hr⟩ := exp_facts hd
  obtain ⟨hy, hy2⟩ := half_exp hd
  have hw : 0 < (unitBallVol d ^ (2 / (d : ℝ)))⁻¹ :=
    inv_pos.2 (Real.rpow_pos_of_pos (unitBallVol_pos d) _)
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 4 * Real.pi ^ 2 * (unitBallVol d ^ (2 / (d : ℝ)))⁻¹ := ⟨_, rfl⟩
  have hW0 : 0 < W := by
    rw [hW]
    have := Real.pi_pos
    positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Real.Gamma ((d : ℝ) / 2 + 1) ^ (4 / (d : ℝ)) := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    exact Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * (4 * G) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  have hT0 : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  refine ⟨W * (d : ℝ) / (((d : ℝ) + 2) * Real.sqrt A), by positivity, ?_⟩
  intro O hO eig hbound
  have hV : 0 < vol O ^ (-(2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos (vol_pos hO) _
  have hC := polyaC_pos hO
  have hCs : polyaC O = W * vol O ^ (-(2 : ℝ) / (d : ℝ)) := by rw [hW, polyaC_split hO]
  have hc : 0 < W * (d : ℝ) / (((d : ℝ) + 2) * Real.sqrt A) * vol O ^ (-(2 : ℝ) / (d : ℝ)) := by
    positivity
  have hfreq := freq_aux (B := polyaC O / 2) hy hy2 hc (by positivity)
    (fun k => eig k - polyaNum O ((k + 1 : ℕ) : ℝ)) ?_
  · refine hfreq.mono fun k hk => ?_
    rw [← cs_real] at hk
    linarith
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hΛ := polyaNum_pos hO hn0
  obtain ⟨hS, hb⟩ := hbound _ hΛ
  have key := L_const_one_mul_vol_mul_polyaNum_rpow hd hO hn0
  have trap := trapezoidal_polya_sum hd hO n hn
  have hR := equivRadius_sq_mul_polyaNum hd hO hn0.le
  have s1 : (∑ k ∈ Finset.range n, (polyaNum O (n : ℝ) - eig k)) ≤
      ∑' k : ℕ, posPart (polyaNum O (n : ℝ) - eig k) :=
    (Finset.sum_le_sum fun k _ => le_max_left _ _).trans
      (hS.sum_le_tsum (Finset.range n) fun k _ => posPart_nonneg' _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1
  have hu1 : 1 ≤ (n : ℝ) ^ (1 / (d : ℝ)) := Real.one_le_rpow hn1 hy.le
  have harg : ((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * polyaNum O (n : ℝ) * equivRadius O ^ 2 =
      ((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * (4 * G) *
        ((n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ))) := by
    rw [mul_assoc, mul_comm (polyaNum O (n : ℝ)), hR, ← hG, ← rpow_two_div hn0]
    ring
  rw [key, harg] at hb
  rw [polyaNum_eq hO hn0.le, rpow_two_div hn0] at hb s1 trap
  rw [Finset.sum_sub_distrib]
  generalize (n : ℝ) ^ (1 / (d : ℝ)) = u at *
  have hu0 : 0 < u := by linarith
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = Real.sqrt (((d : ℝ) + 1) ^ 2 +
      (48 / ((d : ℝ) + 2)) * (4 * G) * (u * u)) := ⟨_, rfl⟩
  rw [← hSd] at hb
  have hS0 : 0 < S := by
    rw [hSd]
    exact Real.sqrt_pos.2 (by positivity)
  have hSle : S ≤ Real.sqrt A * u := by
    have h1 : Real.sqrt A * u = Real.sqrt (A * (u * u)) := by
      rw [Real.sqrt_mul hA0.le, Real.sqrt_mul_self hu0.le]
    rw [h1, hSd]
    refine Real.sqrt_le_sqrt ?_
    have huu : 1 ≤ u * u := one_le_mul_of_one_le_of_one_le hu1 hu1
    have h2 := mul_le_mul_of_nonneg_left huu (sq_nonneg ((d : ℝ) + 1))
    rw [hA]
    linarith
  have hdS : (d : ℝ) / (Real.sqrt A * u) ≤ (d : ℝ) / S :=
    div_le_div_of_nonneg_left hd0.le hS0 hSle
  have hM : 0 ≤ 2 * (n : ℝ) / ((d : ℝ) + 2) * (polyaC O * (u * u)) := by positivity
  have h5 := mul_le_mul_of_nonneg_left hdS hM
  have e1 : 2 * (n : ℝ) / ((d : ℝ) + 2) * (polyaC O * (u * u)) * ((d : ℝ) / (Real.sqrt A * u)) =
      2 * (W * (d : ℝ) / (((d : ℝ) + 2) * Real.sqrt A) * vol O ^ (-(2 : ℝ) / (d : ℝ))) *
        ((n : ℝ) * u) := by
    rw [hCs]
    field_simp
  rw [e1] at h5
  have e2 : (n : ℝ) * (polyaC O * (u * u)) - polyaC O * (u * u) *
      ((n : ℝ) * (d : ℝ) / ((d : ℝ) + 2) + 1 / 2) =
      2 * (n : ℝ) / ((d : ℝ) + 2) * (polyaC O * (u * u)) - polyaC O / 2 * (u * u) := by
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  linarith

/-- Deduction of Corollary 1.6 (Neumann part) from Theorem 1.5 eq. (1.7). -/
theorem cor_1_6_neumann_of_bound
    (d : ℕ) (hd : 2 ≤ d) (c_d : ℝ) (hc_d : 0 < c_d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (mu : ℕ → ℝ),
          (∀ n : ℕ, 1 ≤ n →
            (∑ k ∈ Finset.range n, mu k) ≤
              ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * polyaNum O (n : ℝ) -
                c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))) →
          ∃ᶠ (k : ℕ) in atTop,
            mu k ≤
              polyaNum O (k : ℝ) -
                c * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (k : ℝ) ^ (1 / (d : ℝ)) := by
  obtain ⟨hy, hy2⟩ := half_exp hd
  refine ⟨c_d / 2, by positivity, ?_⟩
  intro O hO mu hmu
  have hV : 0 < vol O ^ (-(2 : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos (vol_pos hO) _
  have hC := polyaC_pos hO
  have hc : 0 < c_d / 2 * vol O ^ (-(2 : ℝ) / (d : ℝ)) := by positivity
  have hfreq := freq_aux (B := polyaC O) hy hy2 hc hC.le (fun k => polyaNum O (k : ℝ) - mu k) ?_
  · refine hfreq.mono fun k hk => ?_
    have h1 : (k : ℝ) ^ (1 / (d : ℝ)) ≤ ((k : ℝ) + 1) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hy.le
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  intro n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := hmu n hn
  have h2 := lower_polya_sum_neumann hd hO n hn
  have e : polyaNum O (n : ℝ) =
      polyaC O * ((n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) ^ (1 / (d : ℝ))) := by
    rw [polyaNum_eq hO hn0.le, rpow_two_div hn0]
  rw [rpow_one_add_eq hy hn0.le] at h1
  rw [Finset.sum_sub_distrib]
  have e2 : 2 * (c_d / 2 * vol O ^ (-(2 : ℝ) / (d : ℝ))) * ((n : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) =
      c_d * vol O ^ (-(2 : ℝ) / (d : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (1 / (d : ℝ))) := by ring
  rw [e2, ← e]
  linarith

/-- First inequality of Lemma 5.1, derived from Lieb–Loss Thm. 6.23 (Yukawa kernel) and
Thm. 3.7 (Riesz symmetric-decreasing rearrangement). -/
theorem YukawaRieszData.resolvent_rearrangement {d : ℕ} (hd : 1 ≤ d) (Y : YukawaRieszData d) :
    RieszResolventRearrangement d := by
  intro O hO m hm
  have hR_pos : 0 < equivRadius O := equivRadius_pos hd hO
  have hB_fvo : IsFiniteVolOpen (Metric.ball (0 : Euc d) (equivRadius O)) :=
    ⟨Metric.isOpen_ball, Metric.measure_ball_pos volume 0 hR_pos,
      MeasureTheory.measure_ball_lt_top⟩
  rw [Y.yukawa_plancherel m hm O hO, Y.yukawa_plancherel m hm _ hB_fvo]
  exact Y.riesz_rearrangement (Y.yukawaKernel m) (Y.yukawa_integrable m hm)
    (Y.yukawa_nonneg m hm) (Y.yukawa_radial_antitone m hm) O hO

/-- First equality of eq. (5.4): min-max Legendre duality
`∑_{k=1}^n μ_k + Tr(μ_n - H)_+ = n μ_n` (for `n ≥ 1`, `μ_n > 0`), proved directly from
`NeumannRieszData.rieszTrace_eq_tsum` and monotonicity `mu_mono`. -/
theorem NeumannRieszData.minmax_duality {d : ℕ} {O : Set (Euc d)}
    (N : NeumannRieszData d O) (n : ℕ) (hn : 1 ≤ n) (hmu : 0 < N.mu (n - 1)) :
    ENNReal.ofReal (∑ k ∈ Finset.range n, N.mu k) + N.rieszTrace 1 (N.mu (n - 1)) =
      ENNReal.ofReal ((n : ℝ) * N.mu (n - 1)) := by
  rw [N.rieszTrace_eq_tsum 1 (N.mu (n - 1)) le_rfl hmu]
  have htail : ∀ k : ℕ, k ∉ Finset.range n →
      ENNReal.ofReal (posPart (N.mu (n - 1) - N.mu k) ^ (1 : ℝ)) = 0 := by
    intro k hk
    have hge : n - 1 ≤ k := by rw [Finset.mem_range] at hk; omega
    have hle : N.mu (n - 1) ≤ N.mu k := N.mu_mono hge
    rw [Real.rpow_one, posPart_of_nonpos (by linarith), ENNReal.ofReal_zero]
  rw [tsum_eq_sum htail]
  have hsum : (∑ k ∈ Finset.range n, ENNReal.ofReal (posPart (N.mu (n - 1) - N.mu k) ^ (1 : ℝ))) =
      ENNReal.ofReal (∑ k ∈ Finset.range n, (N.mu (n - 1) - N.mu k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k hk => by
      have hle : N.mu k ≤ N.mu (n - 1) := N.mu_mono (by rw [Finset.mem_range] at hk; omega)
      linarith)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : N.mu k ≤ N.mu (n - 1) := N.mu_mono (by rw [Finset.mem_range] at hk; omega)
    rw [Real.rpow_one, posPart_of_nonneg (by linarith)]
  rw [hsum, ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => N.mu_nonneg k)
    (Finset.sum_nonneg fun k hk => by
      have hle : N.mu k ≤ N.mu (n - 1) := N.mu_mono (by rw [Finset.mem_range] at hk; omega)
      linarith)]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Extended-real Aizenman–Lieb identity for `NeumannRieszData`, proved from
`rieszTrace_eq_tsum`, Tonelli (`lintegral_tsum`), and `aizenman_lieb_pointwise`. -/
theorem NeumannRieszData.rieszTrace_aizenmanLieb {d : ℕ} {O : Set (Euc d)}
    (N : NeumannRieszData d O) (σ Λ : ℝ) (hσ : 1 < σ) (hΛ : 0 < Λ) :
    N.rieszTrace σ Λ =
      ENNReal.ofReal (σ * (σ - 1)) *
        ∫⁻ μ in Set.Ioo (0 : ℝ) Λ,
          ENNReal.ofReal ((Λ - μ) ^ (σ - 2)) * N.rieszTrace 1 μ := by
  rw [N.rieszTrace_eq_tsum σ Λ hσ.le hΛ]
  have hcongr : ∫⁻ μ in Set.Ioo (0 : ℝ) Λ,
        ENNReal.ofReal ((Λ - μ) ^ (σ - 2)) * N.rieszTrace 1 μ =
      ∫⁻ μ in Set.Ioo (0 : ℝ) Λ,
        ∑' k : ℕ, ENNReal.ofReal ((Λ - μ) ^ (σ - 2) * posPart (μ - N.mu k)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
    rw [N.rieszTrace_eq_tsum 1 μ le_rfl hμ.1, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [Real.rpow_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hμ.2]) _)]
  have hmeas : ∀ k : ℕ, Measurable (fun μ : ℝ =>
      ENNReal.ofReal ((Λ - μ) ^ (σ - 2) * posPart (μ - N.mu k))) := fun k =>
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_id).pow_const (σ - 2)).mul
        ((measurable_id.sub measurable_const).max measurable_const))
  rw [hcongr, lintegral_tsum (fun k => (hmeas k).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hpt := aizenman_lieb_pointwise hσ hΛ (N.mu_nonneg k)
  have hint : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - N.mu k)) volume 0 Λ :=
    al_integrable' hσ Λ ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hint_Ioo : IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - N.mu k)) (Set.Ioo 0 Λ) volume := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hΛ.le] at hint
    exact hint
  have hnn : ∀ μ ∈ Set.Ioo (0 : ℝ) Λ, 0 ≤ (Λ - μ) ^ (σ - 2) * posPart (μ - N.mu k) := fun μ hμ =>
    mul_nonneg (Real.rpow_nonneg (by linarith [hμ.2]) _) (le_max_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
    ← ENNReal.ofReal_mul (by nlinarith : 0 ≤ σ * (σ - 1)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le, ← hpt]

end PolyaSums

end
