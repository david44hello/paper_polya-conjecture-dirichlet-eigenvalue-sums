-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.FuncW
public import PolyaSums.Proofs.IntegralW
public import PolyaSums.Proofs.DirichletPair
public import PolyaSums.Proofs.NeumannAndTail
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Order.Filter.ENNReal
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Section 4.4: Theorem 1.3 (Perimeter-Law Liminf Bounds)

Proves Theorem 1.3 (eqs. (1.5) and (1.6)) for all `d ≥ 2`, finite-volume open `O ⊂ ℝ^d`
(both finite and infinite `Per(O)`), and all `σ ≥ 1`, via eq. (4.7), eq. (4.6), Lemma 4.2,
Fatou's lemma, and Aizenman–Lieb.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform ContDiff

namespace PolyaSums

private lemma hatInd_sq_integrable {d : ℕ} (O : Set (Euc d)) (hO : IsFiniteVolOpen O) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2) :=
  (integrable_and_plancherel_hatInd hO.1.measurableSet hO.2.2).1

private lemma hatInd_measurable {d : ℕ} (O : Set (Euc d)) (hO : IsFiniteVolOpen O) :
    Measurable (fun K : Euc d => ‖hatInd O K‖ ^ 2) := by
  have hcont : Continuous (hatInd O) := by
    unfold hatInd
    have h_bound : Integrable (fun _ : Euc d => (1 : ℝ)) (volume.restrict O) := by
      haveI : Fact (volume O < ⊤) := ⟨hO.2.2⟩
      exact integrable_const (1 : ℝ)
    refine continuous_of_dominated ?_ ?_ h_bound ?_
    · intro K
      have hc : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
      exact hc.aestronglyMeasurable
    · intro K
      filter_upwards with x
      have hre : (-Complex.I * (inner ℝ K x : ℂ)).re = 0 := by
        simp
      rw [Complex.norm_exp, hre, Real.exp_zero]
    · filter_upwards with x
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  exact ((continuous_norm.comp hcont).pow 2).measurable

/-! ### Auxiliary lemmas for the finite-perimeter branch of eq. (4.6) -/

private lemma one_sub_cos_le_sq_div_two (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (u / 2)
    have h2 := Real.sin_sq_add_cos_sq (u / 2)
    have h3 : 2 * (u / 2) = u := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    have habs : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (u / 2)), sq_abs (u / 2), abs_nonneg (Real.sin (u / 2)),
      abs_nonneg (u / 2)]
  nlinarith

private lemma one_sub_cos_div_sq_le (a s : ℝ) (hs : 0 < s) :
    (1 - Real.cos (s * a)) / s ^ 2 ≤ (a ^ 2 + 4) / (1 + s ^ 2) := by
  have hpos1 : 0 < 1 + s ^ 2 := by positivity
  have hpos2 : 0 < s ^ 2 := sq_pos_of_pos hs
  rcases le_or_gt s 1 with hs1 | hs1
  · have h1s : 1 + s ^ 2 ≤ 2 := by nlinarith
    have hbound : 1 - Real.cos (s * a) ≤ (s * a) ^ 2 / 2 := one_sub_cos_le_sq_div_two (s * a)
    have hdiv : (1 - Real.cos (s * a)) / s ^ 2 ≤ a ^ 2 / 2 := by
      rw [div_le_div_iff₀ hpos2 two_pos]
      nlinarith
    calc (1 - Real.cos (s * a)) / s ^ 2
        ≤ a ^ 2 / 2 := hdiv
      _ ≤ (a ^ 2 + 4) / (1 + s ^ 2) := by
          rw [div_le_div_iff₀ two_pos hpos1]
          nlinarith [sq_nonneg a]
  · have h1s : 1 + s ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    have hcos : 1 - Real.cos (s * a) ≤ 2 := by linarith [Real.neg_one_le_cos (s * a)]
    calc (1 - Real.cos (s * a)) / s ^ 2
        ≤ 2 / s ^ 2 := div_le_div_of_nonneg_right hcos hpos2.le
      _ ≤ (a ^ 2 + 4) / (1 + s ^ 2) := by
          rw [div_le_div_iff₀ hpos2 hpos1]
          nlinarith [sq_nonneg a]

private lemma integrableOn_one_sub_cos_div_sq (a : ℝ) :
    IntegrableOn (fun s : ℝ => (1 - Real.cos (s * a)) / s ^ 2) (Set.Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun s : ℝ => (a ^ 2 + 4) * (1 + s ^ 2)⁻¹) (Set.Ioi (0 : ℝ)) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul (a ^ 2 + 4)
  have hmeas : AEStronglyMeasurable (fun s : ℝ => (1 - Real.cos (s * a)) / s ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun s : ℝ => (1 - Real.cos (s * a)) / s ^ 2) (Set.Ioi (0 : ℝ)) :=
      (continuousOn_const.sub (Real.continuous_cos.comp
        (continuous_id.mul continuous_const)).continuousOn).div
        (continuous_pow 2).continuousOn (fun s hs => ne_of_gt (sq_pos_of_pos hs))
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with s hs
  have hnn : 0 ≤ (1 - Real.cos (s * a)) / s ^ 2 :=
    div_nonneg (by linarith [Real.cos_le_one (s * a)]) (sq_nonneg s)
  rw [Real.norm_of_nonneg hnn, ← div_eq_mul_inv]
  exact one_sub_cos_div_sq_le a s hs

private lemma integral_Ioi_t_mul_exp_neg {s : ℝ} (hs : 0 < s) :
    (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s * t)) = 1 / s ^ 2 := by
  let F : ℝ → ℝ := fun t => -(t / s + 1 / s ^ 2) * Real.exp (-s * t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-s * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x / s + 1 / s ^ 2)) (-(1 / s)) t := by
      have h0 := ((hasDerivAt_id t).div_const s |>.add_const (1 / s ^ 2)).neg
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := by
      have hlin : HasDerivAt (fun x : ℝ => -s * x) (-s) t := by
        simpa using (hasDerivAt_id t).const_mul (-s)
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp [hs_ne]
    ring
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-s * t)) (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => (2 / s) * Real.exp (-(s / 2) * t)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(s / 2) < 0) 0).const_mul (2 / s)
    refine hdom.mono' ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_nonneg _))]
    have hexp_le : (s / 2) * t ≤ Real.exp ((s / 2) * t) := by
      linarith [Real.add_one_le_exp ((s / 2) * t)]
    have hprod : Real.exp ((s / 2) * t) * Real.exp (-s * t) = Real.exp (-(s / 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (s / 2) * t * Real.exp (-s * t) ≤ Real.exp (-(s / 2) * t) := by
      calc (s / 2) * t * Real.exp (-s * t)
          ≤ Real.exp ((s / 2) * t) * Real.exp (-s * t) :=
            mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
        _ = Real.exp (-(s / 2) * t) := hprod
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / s by positivity)
    have hcancel : (2 / s) * ((s / 2) * t * Real.exp (-s * t)) = t * Real.exp (-s * t) := by
      have hs_ne : s ≠ 0 := hs.ne'
      field_simp [hs_ne]
    linarith
  have htend : Tendsto F atTop (nhds 0) := by
    have hlin : Tendsto (fun t : ℝ => s * t) atTop atTop :=
      tendsto_id.const_mul_atTop hs
    have h1 : Tendsto (fun t : ℝ => (s * t) ^ 1 * Real.exp (-(s * t))) atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlin
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(s * t))) atTop (nhds 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero).comp hlin
    have hcomb : Tendsto (fun t : ℝ =>
        -(1 / s ^ 2) * ((s * t) ^ 1 * Real.exp (-(s * t))) -
        (1 / s ^ 2) * Real.exp (-(s * t))) atTop (nhds 0) := by
      have hsub := (h1.const_mul (-(1 / s ^ 2))).sub (h2.const_mul (1 / s ^ 2))
      simp only [mul_zero, sub_zero] at hsub
      exact hsub
    refine hcomb.congr fun t => ?_
    dsimp only [F]
    have hs_ne : s ≠ 0 := hs.ne'
    have hneg : -(s * t) = -s * t := by ring
    rw [hneg, pow_one]
    field_simp [hs_ne]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [F]
  simp

private lemma integral_Ioi_one_sub_cos_mul_exp {t : ℝ} (ht : 0 < t) :
    (∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) * t * Real.exp (-s * t)) = 1 / (t ^ 2 + 1) := by
  have ht2 : 0 < t ^ 2 + 1 := by positivity
  let G : ℝ → ℝ := fun s => (-1 + (t ^ 2 * Real.cos s - t * Real.sin s) / (t ^ 2 + 1)) * Real.exp (-s * t)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt G ((1 - Real.cos s) * t * Real.exp (-s * t)) s := by
    intro s _
    have hnum : HasDerivAt (fun x : ℝ => t ^ 2 * Real.cos x - t * Real.sin x)
        (t ^ 2 * (-Real.sin s) - t * Real.cos s) s :=
      ((Real.hasDerivAt_cos s).const_mul (t ^ 2)).sub ((Real.hasDerivAt_sin s).const_mul t)
    have h1 : HasDerivAt (fun x : ℝ => -1 + (t ^ 2 * Real.cos x - t * Real.sin x) / (t ^ 2 + 1))
        ((t ^ 2 * (-Real.sin s) - t * Real.cos s) / (t ^ 2 + 1)) s :=
      (hnum.div_const (t ^ 2 + 1)).const_add (-1)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x * t)) (-t * Real.exp (-s * t)) s := by
      have hlin : HasDerivAt (fun x : ℝ => -x * t) (-t) s := by
        simpa using (hasDerivAt_id s).neg.mul_const t
      simpa [mul_comm] using hlin.exp
    convert h1.mul h2 using 1
    have ht2_ne : t ^ 2 + 1 ≠ 0 := ht2.ne'
    field_simp [ht2_ne]
    ring
  have hint : IntegrableOn (fun s : ℝ => (1 - Real.cos s) * t * Real.exp (-s * t)) (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun s : ℝ => (2 * t) * Real.exp (-t * s)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -t < 0) 0).const_mul (2 * t)
    refine hdom.mono' (((continuous_const.sub Real.continuous_cos).mul continuous_const).mul
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with s _
    have h1 : 0 ≤ 1 - Real.cos s := by linarith [Real.cos_le_one s]
    have h2 : 1 - Real.cos s ≤ 2 := by linarith [Real.neg_one_le_cos s]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 ht.le) (Real.exp_nonneg _)),
      show -s * t = -t * s by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht.le) (Real.exp_nonneg _)
  have htend : Tendsto G atTop (nhds 0) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-s * t)) atTop (nhds 0) := by
      have hlin : Tendsto (fun s : ℝ => s * t) atTop atTop :=
        tendsto_id.atTop_mul_const ht
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun s => ?_
      dsimp only [Function.comp_apply]
      congr 1; ring
    refine squeeze_zero_norm (a := fun s : ℝ => (1 + (t ^ 2 + t) / (t ^ 2 + 1)) * Real.exp (-s * t))
      (fun s => ?_) (by simpa using hexp.const_mul (1 + (t ^ 2 + t) / (t ^ 2 + 1)))
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    have hcos : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
    have hsin : |Real.sin s| ≤ 1 := Real.abs_sin_le_one s
    have hnum : |t ^ 2 * Real.cos s - t * Real.sin s| ≤ t ^ 2 + t := by
      calc |t ^ 2 * Real.cos s - t * Real.sin s|
          ≤ |t ^ 2 * Real.cos s| + |t * Real.sin s| := abs_sub _ _
        _ = t ^ 2 * |Real.cos s| + t * |Real.sin s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos ht]
        _ ≤ t ^ 2 * 1 + t * 1 := by nlinarith
        _ = t ^ 2 + t := by ring
    calc |-1 + (t ^ 2 * Real.cos s - t * Real.sin s) / (t ^ 2 + 1)|
        ≤ |-1| + |(t ^ 2 * Real.cos s - t * Real.sin s) / (t ^ 2 + 1)| := abs_add_le _ _
      _ = 1 + |t ^ 2 * Real.cos s - t * Real.sin s| / (t ^ 2 + 1) := by
          rw [abs_neg, abs_one, abs_div, abs_of_pos ht2]
      _ ≤ 1 + (t ^ 2 + t) / (t ^ 2 + 1) := by
          gcongr
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [G]
  simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, neg_zero, zero_mul,
    Real.exp_zero, zero_sub]
  have ht2_ne : t ^ 2 + 1 ≠ 0 := ht2.ne'
  field_simp [ht2_ne]
  ring

private lemma integral_one_sub_cos_div_sq_one :
    (∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) / s ^ 2) = Real.pi / 2 := by
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    ENNReal.ofReal ((1 - Real.cos s) * t * Real.exp (-s * t))
  have hmeas_K : AEMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine Measurable.aemeasurable ?_
    exact ENNReal.measurable_ofReal.comp
      ((((measurable_const.sub (Real.continuous_cos.measurable.comp measurable_fst)).mul
        measurable_snd).mul
        (Real.continuous_exp.measurable.comp (measurable_fst.neg.mul measurable_snd))))
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) hmeas_K
  have hlhs : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), K s t) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos s) / s ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
    have hs_pos : 0 < s := hs
    have hnn_c : 0 ≤ 1 - Real.cos s := by linarith [Real.cos_le_one s]
    have hint_t : IntegrableOn (fun t : ℝ => (1 - Real.cos s) * (t * Real.exp (-s * t))) (Set.Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (2 / s) * Real.exp (-(s / 2) * t)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(s / 2) < 0) 0).const_mul (2 / s)
      have ht_int : IntegrableOn (fun t : ℝ => t * Real.exp (-s * t)) (Set.Ioi (0 : ℝ)) := by
        refine hdom.mono' ((continuous_id.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_nonneg _))]
        have hexp_le : (s / 2) * t ≤ Real.exp ((s / 2) * t) := by
          linarith [Real.add_one_le_exp ((s / 2) * t)]
        have hprod : Real.exp ((s / 2) * t) * Real.exp (-s * t) = Real.exp (-(s / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1 : (s / 2) * t * Real.exp (-s * t) ≤ Real.exp (-(s / 2) * t) := by
          calc (s / 2) * t * Real.exp (-s * t)
              ≤ Real.exp ((s / 2) * t) * Real.exp (-s * t) :=
                mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg _)
            _ = Real.exp (-(s / 2) * t) := hprod
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / s by positivity)
        have hcancel : (2 / s) * ((s / 2) * t * Real.exp (-s * t)) = t * Real.exp (-s * t) := by
          have hs_ne : s ≠ 0 := hs_pos.ne'
          field_simp [hs_ne]
        linarith
      exact ht_int.const_mul (1 - Real.cos s)
    have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), K s t) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos s) * (t * Real.exp (-s * t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      dsimp only [K]; ring_nf
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_t
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg hnn_c (mul_nonneg (le_of_lt ht) (Real.exp_nonneg _)))]
    rw [integral_const_mul, integral_Ioi_t_mul_exp_neg hs_pos, mul_one_div]
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), K s t) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (t ^ 2 + 1)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht_pos : 0 < t := ht
    have hint_s : IntegrableOn (fun s : ℝ => (1 - Real.cos s) * t * Real.exp (-s * t)) (Set.Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun s : ℝ => (2 * t) * Real.exp (-t * s)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith : -t < 0) 0).const_mul (2 * t)
      refine hdom.mono' (((continuous_const.sub Real.continuous_cos).mul continuous_const).mul
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s _
      have h1 : 0 ≤ 1 - Real.cos s := by linarith [Real.cos_le_one s]
      have h2 : 1 - Real.cos s ≤ 2 := by linarith [Real.neg_one_le_cos s]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h1 ht_pos.le) (Real.exp_nonneg _)),
        show -s * t = -t * s by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht_pos.le) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
        mul_nonneg (mul_nonneg (by linarith [Real.cos_le_one s]) ht_pos.le) (Real.exp_nonneg _))]
    rw [integral_Ioi_one_sub_cos_mul_exp ht_pos]
  rw [hlhs, hrhs] at hswap
  have hint_lhs : IntegrableOn (fun s : ℝ => (1 - Real.cos s) / s ^ 2) (Set.Ioi (0 : ℝ)) := by
    simpa only [mul_one] using integrableOn_one_sub_cos_div_sq 1
  have hint_rhs : IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + 1)) (Set.Ioi (0 : ℝ)) := by
    have h1 := integrable_inv_one_add_sq.integrableOn (s := Set.Ioi (0 : ℝ))
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp only; rw [one_div, add_comm]
  have hval_rhs : (∫ t in Set.Ioi (0 : ℝ), 1 / (t ^ 2 + 1)) = Real.pi / 2 := by
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (t ^ 2 + 1)) t := by
      intro t _
      simpa [add_comm] using Real.hasDerivAt_arctan t
    have htend : Tendsto Real.arctan atTop (nhds (Real.pi / 2)) :=
      Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs htend, Real.arctan_zero, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
        div_nonneg (by linarith [Real.cos_le_one s]) (sq_nonneg s)),
    ← ofReal_integral_eq_lintegral_ofReal hint_rhs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by positivity),
    hval_rhs] at hswap
  have hlhs_nn : 0 ≤ ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos s) / s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun s _ =>
      div_nonneg (by linarith [Real.cos_le_one s]) (sq_nonneg s)
  have := congr_arg ENNReal.toReal hswap
  rwa [ENNReal.toReal_ofReal hlhs_nn, ENNReal.toReal_ofReal (by positivity)] at this

private lemma integral_one_sub_cos_div_sq (a : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos (s * a)) / s ^ 2) = (Real.pi / 2) * |a| := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    have hcos_abs : ∀ s : ℝ, Real.cos (s * a) = Real.cos (|a| * s) := by
      intro s
      rcases le_or_gt 0 a with h | h
      · rw [abs_of_nonneg h, mul_comm]
      · rw [abs_of_neg h, show (-a) * s = -(s * a) by ring, Real.cos_neg]
    have hcongr : (∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos (s * a)) / s ^ 2) =
        |a| ^ 2 * ∫ s in Set.Ioi (0 : ℝ), (1 - Real.cos (|a| * s)) / (|a| * s) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
      rw [hcos_abs s]
      have ha_ne : |a| ≠ 0 := ha_pos.ne'
      field_simp [ha_ne]
    rw [hcongr]
    have hchg := integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) (0 : ℝ) ha_pos
    rw [mul_zero, smul_eq_mul] at hchg
    rw [hchg, integral_one_sub_cos_div_sq_one]
    have ha_ne : |a| ≠ 0 := ha_pos.ne'
    field_simp [ha_ne]

/-- Smooth compactly supported radial minorant approximating `w` from below in `∫ w(s)/s² ds`. -/
private lemma exists_smooth_radial_minorant
    (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r)
    (hw_int : IntegrableOn (fun s : ℝ => w s / s ^ 2) (Set.Ioi 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (a b : ℝ) (η_rad : ℝ → ℝ),
      0 < a ∧ a < b ∧
      ContDiff ℝ ∞ η_rad ∧
      (∀ r : ℝ, 0 ≤ η_rad r) ∧
      (∀ r : ℝ, 0 ≤ r → η_rad r ≤ w r) ∧
      (∀ r : ℝ, r ≤ a / 2 ∨ b + 1 ≤ r → η_rad r = 0) ∧
      (∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) - ε ≤
        ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2 := by
  -- Step 1: pick `0 < a < b` such that `∫_{Ioc a b} w(s)/s² ds ≥ ∫_{Ioi 0} w(s)/s² ds - ε / 2`.
  have hIoc_tend : Tendsto (fun n : ℕ =>
      ∫ s in Set.Ioi (0 : ℝ),
        (Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2)).indicator (fun s => w s / s ^ 2) s)
      atTop (nhds (∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => w s / s ^ 2) ?_ hw_int ?_ ?_
    · intro n
      exact hw_int.aestronglyMeasurable.indicator measurableSet_Ioc
    · intro n
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs_pos
      have hs0 : 0 ≤ s := le_of_lt hs_pos
      by_cases hs : s ∈ Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2)
      · rw [Set.indicator_of_mem hs,
          Real.norm_of_nonneg (div_nonneg (hw_nonneg s hs0) (sq_nonneg s))]
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact div_nonneg (hw_nonneg s hs0) (sq_nonneg s)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      have h_ev : ∀ᶠ n : ℕ in atTop, s ∈ Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2) := by
        have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < s :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hs)
        have h2 : ∀ᶠ n : ℕ in atTop, s ≤ (n : ℝ) + 2 :=
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually_ge_atTop s)
        filter_upwards [h1, h2] with n hn1 hn2
        exact ⟨hn1, hn2⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev] with n hn
      exact (Set.indicator_of_mem hn (fun s => w s / s ^ 2)).symm
  have hex_ab : ∃ n : ℕ,
      (∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) - ε / 2 ≤
        ∫ s in Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2), w s / s ^ 2 := by
    have hlt := hIoc_tend.eventually (lt_mem_nhds (by linarith :
      (∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) - ε / 2 < ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2))
    rcases hlt.exists with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hsub : Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2) ∩ Set.Ioi (0 : ℝ) =
        Set.Ioc ((1 : ℝ) / ((n : ℝ) + 1)) ((n : ℝ) + 2) :=
      Set.inter_eq_left.mpr fun s hs => lt_trans (by positivity) hs.1
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub] at hn
    exact le_of_lt hn
  rcases hex_ab with ⟨n, hab_int⟩
  set a : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  set b : ℝ := (n : ℝ) + 2
  have ha_pos : 0 < a := by unfold a; positivity
  have hab : a < b := by
    unfold a b
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  -- Step 2: choose `δ > 0` small enough that `2 * δ * ∫_{Ioc a b} 1/s² ≤ ε / 2`.
  have hIoc_inv_le : (∫ s in Set.Ioc a b, (1 : ℝ) / s ^ 2) ≤ (b - a) / a ^ 2 := by
    have hint_inv : IntegrableOn (fun s : ℝ => (1 : ℝ) / s ^ 2) (Set.Ioc a b) := by
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2) (Set.Icc a b) :=
        continuousOn_const.div (continuous_pow 2).continuousOn
          (fun s hs => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha_pos hs.1)))
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ) / a ^ 2) (Set.Ioc a b) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hmono := setIntegral_mono_on hint_inv hconst measurableSet_Ioc fun s hs => by
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos ha_pos)
        (pow_le_pow_left₀ ha_pos.le hs.1.le 2)
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
    simpa [div_eq_mul_inv, mul_comm] using hmono
  set C_ab : ℝ := (b - a) / a ^ 2
  have hC_ab_pos : 0 < C_ab := div_pos (by linarith) (sq_pos_of_pos ha_pos)
  set δ : ℝ := ε / (4 * C_ab)
  have hδ_pos : 0 < δ := by positivity
  -- Step 3: clamp `w` to `[a/2, b+1]`, making it uniformly continuous on `ℝ`.
  let clamp : ℝ → ℝ := fun r => max (min r (b + 1)) (a / 2)
  have hclamp_cont : Continuous clamp :=
    (continuous_id.min continuous_const).max continuous_const
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Set.Icc (a / 2) (b + 1) := by
    intro r
    refine ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hclamp_nonneg : ∀ r : ℝ, 0 ≤ clamp r := fun r => by linarith [(hclamp_mem r).1]
  have hclamp_id : ∀ r ∈ Set.Icc (a / 2) (b + 1), clamp r = r := by
    intro r hr
    dsimp only [clamp]
    rw [min_eq_left hr.2, max_eq_left hr.1]
  let w_c : ℝ → ℝ := fun r => w (clamp r)
  have hw_c_cont : Continuous w_c :=
    hw_cont.comp_continuous hclamp_cont hclamp_nonneg
  have hw_c_uc : UniformContinuous w_c := by
    have huc_on : UniformContinuousOn w (Set.Icc (a / 2) (b + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hw_cont.mono fun r hr => show (0 : ℝ) ≤ r by linarith [hr.1, ha_pos])
    rw [Metric.uniformContinuous_iff]
    intro η hη
    rcases Metric.uniformContinuousOn_iff.mp huc_on η hη with ⟨r₀, hr₀, hmod⟩
    refine ⟨r₀, hr₀, fun x y hxy => ?_⟩
    apply hmod _ (hclamp_mem x) _ (hclamp_mem y)
    have hlip : dist (clamp x) (clamp y) ≤ dist x y := by
      rw [Real.dist_eq, Real.dist_eq]
      dsimp only [clamp]
      have h1 : |max (min x (b + 1)) (a / 2) - max (min y (b + 1)) (a / 2)| ≤
          |min x (b + 1) - min y (b + 1)| := abs_max_sub_max_le_abs _ _ _
      have h2 : |min x (b + 1) - min y (b + 1)| ≤ |x - y| := by
        rcases le_total x (b + 1) with hx | hx <;> rcases le_total y (b + 1) with hy | hy
        · rw [min_eq_left hx, min_eq_left hy]
        · rw [min_eq_left hx, min_eq_right hy, abs_le]
          exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
        · rw [min_eq_right hx, min_eq_left hy, abs_le]
          exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
        · rw [min_eq_right hx, min_eq_right hy, sub_self, abs_zero]
          exact abs_nonneg _
      exact h1.trans h2
    exact lt_of_le_of_lt hlip hxy
  -- Step 4: convolve `f₀ r = max (w_c r - δ) 0` with a normalized smooth bump of radius `r₀`.
  rcases Metric.uniformContinuous_iff.mp hw_c_uc δ hδ_pos with ⟨r₀, hr₀_pos, hr₀_mod⟩
  let f₀ : ℝ → ℝ := fun r => max (w_c r - δ) 0
  have hf₀_cont : Continuous f₀ := (hw_c_cont.sub continuous_const).max continuous_const
  have hf₀_nonneg : ∀ r : ℝ, 0 ≤ f₀ r := fun _ => le_max_right _ _
  let φ : ContDiffBump (0 : ℝ) := ⟨r₀ / 2, r₀, half_pos hr₀_pos, half_lt_self hr₀_pos⟩
  let g : ℝ → ℝ := convolution (φ.normed volume) f₀ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg_smooth : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hf₀_cont.locallyIntegrable)
  have hg_nonneg : ∀ r : ℝ, 0 ≤ g r := by
    intro r
    change 0 ≤ ∫ t : ℝ, (φ.normed volume t) * f₀ (r - t)
    exact integral_nonneg fun t => mul_nonneg (φ.nonneg_normed t) (hf₀_nonneg (r - t))
  have hg_int_eq : ∀ r : ℝ, g r = ∫ t : ℝ, φ.normed volume t * f₀ (r - t) := fun _ => rfl
  have hg_integrable : ∀ r : ℝ, Integrable (fun t : ℝ => φ.normed volume t * f₀ (r - t)) := by
    intro r
    have hcont : Continuous (fun t : ℝ => φ.normed volume t * f₀ (r - t)) :=
      φ.continuous_normed.mul (hf₀_cont.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
  have hg_le : ∀ r : ℝ, g r ≤ w_c r := by
    intro r
    rw [hg_int_eq r]
    have h1 : (∫ t : ℝ, φ.normed volume t * f₀ (r - t)) ≤
        ∫ t : ℝ, φ.normed volume t * w_c r := by
      refine integral_mono (hg_integrable r) (φ.integrable_normed.mul_const (w_c r)) fun t => ?_
      by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
      · apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        have hdist : dist (r - t) r < r₀ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
          simpa [φ, Real.dist_eq] using ht
        have hdiff : |w_c (r - t) - w_c r| < δ := by
          simpa [Real.dist_eq] using hr₀_mod hdist
        have hw_nn : 0 ≤ w_c r := hw_nonneg _ (hclamp_nonneg r)
        exact max_le (by linarith [(abs_lt.mp hdiff).2]) hw_nn
      · have hzero : φ.normed volume t = 0 := by
          by_contra hne
          have hmem : t ∈ Function.support (φ.normed volume) := hne
          rw [φ.support_normed_eq] at hmem
          exact ht hmem
        simp [hzero]
    rw [integral_mul_const, φ.integral_normed, one_mul] at h1
    exact h1
  have hg_ge : ∀ r : ℝ, w_c r - 2 * δ ≤ g r := by
    intro r
    rw [hg_int_eq r]
    have h1 : (∫ t : ℝ, φ.normed volume t * (w_c r - 2 * δ)) ≤
        ∫ t : ℝ, φ.normed volume t * f₀ (r - t) := by
      refine integral_mono (φ.integrable_normed.mul_const _) (hg_integrable r) fun t => ?_
      by_cases ht : t ∈ Metric.ball (0 : ℝ) φ.rOut
      · apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        have hdist : dist (r - t) r < r₀ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg]
          simpa [φ, Real.dist_eq] using ht
        have hdiff : |w_c (r - t) - w_c r| < δ := by
          simpa [Real.dist_eq] using hr₀_mod hdist
        exact le_trans (by linarith [(abs_lt.mp hdiff).1]) (le_max_left _ _)
      · have hzero : φ.normed volume t = 0 := by
          by_contra hne
          have hmem : t ∈ Function.support (φ.normed volume) := hne
          rw [φ.support_normed_eq] at hmem
          exact ht hmem
        simp [hzero]
    rw [integral_mul_const, φ.integral_normed, one_mul] at h1
    exact h1
  -- Step 5: multiply `g` by a smooth cutoff `χ` equal to `1` on `[a, b]` and `0` outside `(a/2, b+1)`.
  let χ : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2, (b - a) / 2 + min (a / 2) 1, by linarith,
      by linarith [lt_min (half_pos ha_pos) zero_lt_one]⟩
  let η_rad : ℝ → ℝ := fun r => χ r * g r
  have hη_smooth : ContDiff ℝ ∞ η_rad := χ.contDiff.mul hg_smooth
  have hη_nonneg : ∀ r : ℝ, 0 ≤ η_rad r := fun r => mul_nonneg χ.nonneg (hg_nonneg r)
  have hη_supp : ∀ r : ℝ, r ≤ a / 2 ∨ b + 1 ≤ r → η_rad r = 0 := by
    intro r hr
    have hχ0 : χ r = 0 := by
      apply χ.zero_of_le_dist
      rw [Real.dist_eq]
      rcases hr with hr | hr
      · have : χ.rOut ≤ (a + b) / 2 - r := by
          dsimp only [χ]; linarith [min_le_left (a / 2) 1]
        linarith [neg_le_abs (r - (a + b) / 2)]
      · have : χ.rOut ≤ r - (a + b) / 2 := by
          dsimp only [χ]; linarith [min_le_right (a / 2) 1]
        linarith [le_abs_self (r - (a + b) / 2)]
    dsimp only [η_rad]
    rw [hχ0, zero_mul]
  have hη_le_w : ∀ r : ℝ, 0 ≤ r → η_rad r ≤ w r := by
    intro r hr
    by_cases hmem : r ∈ Set.Icc (a / 2) (b + 1)
    · calc η_rad r = χ r * g r := rfl
        _ ≤ 1 * g r := mul_le_mul_of_nonneg_right χ.le_one (hg_nonneg r)
        _ = g r := one_mul _
        _ ≤ w_c r := hg_le r
        _ = w r := by dsimp only [w_c]; rw [hclamp_id r hmem]
    · have hout : r ≤ a / 2 ∨ b + 1 ≤ r := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hmem
        rcases hmem with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le
      rw [hη_supp r hout]
      exact hw_nonneg r hr
  have hη_ge_Ioc : ∀ s ∈ Set.Ioc a b, w s - 2 * δ ≤ η_rad s := by
    intro s hs
    have hχ1 : χ s = 1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq]
      dsimp only [χ]
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : s ∈ Set.Icc (a / 2) (b + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    dsimp only [η_rad]
    rw [hχ1, one_mul]
    have := hg_ge s
    dsimp only [w_c] at this
    rwa [hclamp_id s hmem] at this
  have hη_int_Ioi : IntegrableOn (fun s : ℝ => η_rad s / s ^ 2) (Set.Ioi (0 : ℝ)) := by
    refine hw_int.mono' ?_ ?_
    · have hc : ContinuousOn (fun s : ℝ => η_rad s / s ^ 2) (Set.Ioi (0 : ℝ)) :=
        hη_smooth.continuous.continuousOn.div (continuous_pow 2).continuousOn
          (fun s hs => ne_of_gt (sq_pos_of_pos hs))
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      rw [Real.norm_of_nonneg (div_nonneg (hη_nonneg s) (sq_nonneg s))]
      exact div_le_div_of_nonneg_right (hη_le_w s hs.le) (sq_nonneg s)
  have hIoc_sub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun s hs => lt_trans ha_pos hs.1
  have hη_lower : (∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) - ε ≤
      ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2 := by
    have h1 : (∫ s in Set.Ioc a b, η_rad s / s ^ 2) ≤ ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2 :=
      setIntegral_mono_set hη_int_Ioi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ =>
          div_nonneg (hη_nonneg s) (sq_nonneg s))
        hIoc_sub.eventuallyLE
    have hw_Ioc : IntegrableOn (fun s : ℝ => w s / s ^ 2) (Set.Ioc a b) :=
      hw_int.mono_set hIoc_sub
    have hinv_Ioc : IntegrableOn (fun s : ℝ => (1 : ℝ) / s ^ 2) (Set.Ioc a b) := by
      have hc : ContinuousOn (fun s : ℝ => (1 : ℝ) / s ^ 2) (Set.Icc a b) :=
        continuousOn_const.div (continuous_pow 2).continuousOn
          (fun s hs => ne_of_gt (sq_pos_of_pos (lt_of_lt_of_le ha_pos hs.1)))
      exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have h2 : (∫ s in Set.Ioc a b, w s / s ^ 2 - (2 * δ) * ((1 : ℝ) / s ^ 2)) ≤
        ∫ s in Set.Ioc a b, η_rad s / s ^ 2 := by
      refine setIntegral_mono_on (hw_Ioc.sub (hinv_Ioc.const_mul (2 * δ)))
        (hη_int_Ioi.mono_set hIoc_sub) measurableSet_Ioc fun s hs => ?_
      have hge := hη_ge_Ioc s hs
      have hsub_eq : w s / s ^ 2 - (2 * δ) * ((1 : ℝ) / s ^ 2) = (w s - 2 * δ) / s ^ 2 := by ring
      rw [hsub_eq]
      exact div_le_div_of_nonneg_right hge (sq_nonneg s)
    rw [integral_sub hw_Ioc (hinv_Ioc.const_mul (2 * δ)), integral_const_mul] at h2
    have h3 : 2 * δ * ∫ s in Set.Ioc a b, (1 : ℝ) / s ^ 2 ≤ ε / 2 := by
      calc 2 * δ * ∫ s in Set.Ioc a b, (1 : ℝ) / s ^ 2
          ≤ 2 * δ * C_ab := mul_le_mul_of_nonneg_left hIoc_inv_le (by positivity)
        _ = ε / 2 := by
            dsimp only [δ]
            have hC_ne : C_ab ≠ 0 := hC_ab_pos.ne'
            field_simp [hC_ne]
            ring
    linarith
  exact ⟨a, b, η_rad, ha_pos, hab, hη_smooth, hη_nonneg, hη_le_w, hη_supp, hη_lower⟩

/-- Eq. (4.7) via elementary Fubini on `Euc d × (O × O)` and change of variables. -/
private lemma eq_4_7_fubini
    {d : ℕ} (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (η ψ : Euc d → ℝ)
    (hη_cont : Continuous η) (hη_cpt : HasCompactSupport η) (hη_nonneg : ∀ k, 0 ≤ η k)
    (hη_bdd : ∃ M : ℝ, ∀ k : Euc d, η k ≤ M)
    (hψ_cont : Continuous ψ) (hψ_int : Integrable ψ) (hψ_abs_int : Integrable (fun z : Euc d => |ψ z|))
    (hψ_bdd : ∃ M : ℝ, ∀ z : Euc d, ‖ψ z‖ ≤ M)
    (hψ_zero_int : (∫ z : Euc d, ψ z) = 0)
    (hψ_integral_k : ∀ z : Euc d,
      (∫ k : Euc d, (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k z : ℂ))) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) * (ψ z : ℂ))
    (hcov_eq : ∀ h : Euc d,
      vol (O ∩ ((fun x : Euc d => x + h) '' O)) =
        ∫ x : Euc d, O.indicator (fun _ => (1 : ℝ)) x * O.indicator (fun _ => (1 : ℝ)) (x + h))
    (hφ_meas : Measurable (fun h : Euc d => vol O - vol (O ∩ ((fun x : Euc d => x + h) '' O))))
    (hφ_nonneg : ∀ h : Euc d, 0 ≤ vol O - vol (O ∩ ((fun x : Euc d => x + h) '' O)))
    (hφ_le_vol : ∀ h : Euc d, vol O - vol (O ∩ ((fun x : Euc d => x + h) '' O)) ≤ vol O)
    (t : ℝ) (ht : 0 < t) :
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η (t • K) =
      - ∫ z : Euc d, ψ z * (vol O - vol (O ∩ ((fun x : Euc d => x + t • z) '' O))) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_pow_cancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add h2pi_pos, neg_add_cancel,
      Real.rpow_zero]
  have ht_ne : t ≠ 0 := ht.ne'
  let μO : Measure (Euc d) := volume.restrict O
  haveI : IsFiniteMeasure μO := ⟨by rw [Measure.restrict_apply_univ]; exact hO.2.2⟩
  let F : Euc d × (Euc d × Euc d) → ℂ := fun p =>
    (η (t • p.1) : ℂ) * Complex.exp (Complex.I * (inner ℝ p.1 (p.2.1 - p.2.2) : ℂ))
  have hη_int : Integrable (fun K : Euc d => η (t • K)) :=
    (hη_cont.integrable_of_hasCompactSupport hη_cpt).comp_smul ht_ne
  have hF_int : Integrable F (volume.prod (μO.prod μO)) := by
    have hdom : Integrable (fun p : Euc d × (Euc d × Euc d) => η (t • p.1) * (1 : ℝ))
        (volume.prod (μO.prod μO)) :=
      hη_int.mul_prod (integrable_const (1 : ℝ))
    have hF_cont : Continuous F := by
      unfold F
      fun_prop
    refine hdom.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nonneg _),
      show Complex.I * (inner ℝ p.1 (p.2.1 - p.2.2) : ℂ) =
        (inner ℝ p.1 (p.2.1 - p.2.2) : ℝ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hfub1 := integral_prod_symm F hF_int
  have hfub1_lhs : (∫ K : Euc d, ∫ p : Euc d × Euc d, F (K, p) ∂(μO.prod μO)) =
      ((∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η (t • K) : ℝ) : ℂ) := by
    have hinner : ∀ K : Euc d, (∫ p : Euc d × Euc d, F (K, p) ∂(μO.prod μO)) =
        ((‖hatInd O K‖ ^ 2 * η (t • K) : ℝ) : ℂ) := by
      intro K
      have hfac : ∀ y x : Euc d,
          F (K, (y, x)) = (η (t • K) : ℂ) *
            (Complex.exp (Complex.I * (inner ℝ K y : ℂ)) *
              Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) := by
        intro y x
        dsimp only [F]
        rw [← Complex.exp_add]
        congr 2
        rw [inner_sub_right]
        push_cast; ring
      simp_rw [hfac, integral_const_mul]
      rw [integral_prod_mul (f := fun y : Euc d => Complex.exp (Complex.I * (inner ℝ K y : ℂ)))
        (g := fun x : Euc d => Complex.exp (-Complex.I * (inner ℝ K x : ℂ)))]
      have hconj_hat : (∫ y : Euc d, Complex.exp (Complex.I * (inner ℝ K y : ℂ)) ∂μO) =
          star (hatInd O K) := by
        unfold hatInd
        change _ = Complex.conjCLE (∫ x : Euc d, Complex.exp (-Complex.I * (inner ℝ K x : ℂ)) ∂μO)
        rw [← Complex.conjCLE.integral_comp_comm]
        congr 1; ext y
        simp [← Complex.exp_conj]
      rw [hconj_hat]
      change (η (t • K) : ℂ) * (star (hatInd O K) * hatInd O K) = _
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; ring
    simp_rw [hinner]
    rcases hη_bdd with ⟨M, hM⟩
    have hint_K : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * η (t • K)) := by
      refine ((hatInd_sq_integrable O hO).mul_const M).mono'
        ((hatInd_measurable O hO).aestronglyMeasurable.mul
          (hη_cont.comp (continuous_const_smul t)).aestronglyMeasurable) ?_
      filter_upwards with K
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hη_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)
    exact Complex.ofRealCLM.integral_comp_comm hint_K
  rcases hψ_bdd with ⟨Mψ, hMψ⟩
  have hint_p : Integrable (fun p : Euc d × Euc d => ψ (t⁻¹ • (p.1 - p.2))) (μO.prod μO) := by
    have hc : Continuous (fun p : Euc d × Euc d => ψ (t⁻¹ • (p.1 - p.2))) := by fun_prop
    exact (integrable_const Mψ).mono' hc.aestronglyMeasurable (Eventually.of_forall fun p => hMψ _)
  have hfub1_rhs : (∫ p : Euc d × Euc d, ∫ K : Euc d, F (K, p) ∂volume ∂(μO.prod μO)) =
      (((2 * Real.pi) ^ d * t⁻¹ ^ d *
        ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO) : ℝ) : ℂ) := by
    have hinner : ∀ p : Euc d × Euc d, (∫ K : Euc d, F (K, p)) =
        (((2 * Real.pi) ^ d * t⁻¹ ^ d : ℝ) : ℂ) * (ψ (t⁻¹ • (p.1 - p.2)) : ℂ) := by
      intro p
      have hrew : (fun K : Euc d => F (K, p)) =
          (fun K : Euc d => (fun k : Euc d => (η k : ℂ) *
            Complex.exp (Complex.I * (inner ℝ k (t⁻¹ • (p.1 - p.2)) : ℂ))) (t • K)) := by
        ext K
        dsimp only [F]
        congr 2
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        push_cast
        field_simp [ht_ne]
      rw [hrew]
      have hchg := Measure.integral_comp_smul volume
        (fun k : Euc d => (η k : ℂ) *
          Complex.exp (Complex.I * (inner ℝ k (t⁻¹ • (p.1 - p.2)) : ℂ))) t
      rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ht d)), ← inv_pow] at hchg
      rw [hchg, hψ_integral_k (t⁻¹ • (p.1 - p.2)), Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_comm (t⁻¹ ^ d)]
    simp_rw [hinner, integral_const_mul]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_p
    change (∫ p : Euc d × Euc d, (ψ (t⁻¹ • (p.1 - p.2)) : ℂ) ∂(μO.prod μO)) =
      ((∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO) : ℝ) : ℂ) at hcomm
    rw [hcomm]
    push_cast; ring
  have hreal_eq : (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η (t • K)) =
      (2 * Real.pi) ^ d * t⁻¹ ^ d *
        ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO) := by
    apply Complex.ofReal_injective
    rw [← hfub1_lhs, ← hfub1_rhs]
    exact (integral_prod F hF_int).symm.trans hfub1
  have hstep1 : (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η (t • K) =
      t⁻¹ ^ d * ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO) := by
    rw [hreal_eq]
    calc (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ d * t⁻¹ ^ d *
            ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO))
        = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) *
            (t⁻¹ ^ d * ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO)) := by ring
      _ = t⁻¹ ^ d * ∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO) := by
          rw [h2pi_pow_cancel, one_mul]
  have hstep2 : t⁻¹ ^ d * (∫ p : Euc d × Euc d, ψ (t⁻¹ • (p.1 - p.2)) ∂(μO.prod μO)) =
      ∫ z : Euc d, ψ z * vol (O ∩ ((fun x : Euc d => x + t • z) '' O)) := by
    rw [integral_prod_symm _ hint_p]
    have hinner_x : ∀ x : Euc d,
        t⁻¹ ^ d * (∫ y : Euc d, ψ (t⁻¹ • (y - x)) ∂μO) =
          ∫ z : Euc d, O.indicator (fun _ => (1 : ℝ)) (x + t • z) * ψ z := by
      intro x
      dsimp only [μO]
      rw [← integral_indicator hO.1.measurableSet]
      have hrew1 : (fun y : Euc d => O.indicator (fun y => ψ (t⁻¹ • (y - x))) y) =
          (fun y : Euc d => O.indicator (fun _ => (1 : ℝ)) y * ψ (t⁻¹ • (y - x))) := by
        ext y; by_cases hy : y ∈ O <;> simp [hy]
      rw [hrew1]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun y : Euc d => O.indicator (fun _ => (1 : ℝ)) y * ψ (t⁻¹ • (y - x))) x
      rw [← hshift]
      have hrew2 : (fun h : Euc d => O.indicator (fun _ => (1 : ℝ)) (x + h) * ψ (t⁻¹ • (x + h - x))) =
          (fun h : Euc d => (fun z : Euc d => O.indicator (fun _ => (1 : ℝ)) (x + t • z) * ψ z) (t⁻¹ • h)) := by
        ext h
        simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht_ne, one_smul]
      rw [hrew2]
      have hchg := Measure.integral_comp_smul volume
        (fun z : Euc d => O.indicator (fun _ => (1 : ℝ)) (x + t • z) * ψ z) t⁻¹
      rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos ht d), smul_eq_mul] at hchg
      rw [hchg, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero d ht_ne), one_mul]
    rw [← integral_const_mul]
    simp_rw [hinner_x]
    dsimp only [μO]
    rw [← integral_indicator hO.1.measurableSet]
    have hrew3 : (fun x : Euc d =>
        O.indicator (fun x => ∫ z : Euc d, O.indicator (fun _ => (1 : ℝ)) (x + t • z) * ψ z) x) =
        (fun x : Euc d => ∫ z : Euc d,
          O.indicator (fun _ => (1 : ℝ)) x * O.indicator (fun _ => (1 : ℝ)) (x + t • z) * ψ z) := by
      ext x
      by_cases hx : x ∈ O
      · simp only [Set.indicator_of_mem hx, one_mul]
      · simp only [Set.indicator_of_notMem hx, zero_mul, integral_zero]
    rw [hrew3]
    let G : Euc d × Euc d → ℝ := fun p =>
      O.indicator (fun _ => (1 : ℝ)) p.1 * O.indicator (fun _ => (1 : ℝ)) (p.1 + t • p.2) * ψ p.2
    have hG_int : Integrable G (volume.prod volume) := by
      have h1O_int : Integrable (O.indicator (fun _ => (1 : ℝ))) :=
        (integrableOn_const hO.2.2.ne).integrable_indicator hO.1.measurableSet
      have hdom : Integrable (fun p : Euc d × Euc d =>
          O.indicator (fun _ => (1 : ℝ)) p.1 * |ψ p.2|) (volume.prod volume) :=
        h1O_int.mul_prod hψ_abs_int
      have hG_meas : Measurable G := by
        have hadd_cont : Continuous (fun p : Euc d × Euc d => p.1 + t • p.2) := by fun_prop
        exact (((measurable_const.indicator hO.1.measurableSet).comp measurable_fst).mul
          ((measurable_const.indicator hO.1.measurableSet).comp hadd_cont.measurable)).mul
          (hψ_cont.measurable.comp measurable_snd)
      refine hdom.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases h1 : p.1 ∈ O <;> by_cases h2 : p.1 + t • p.2 ∈ O <;> simp [h1, h2]
    rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
    congr 1; ext z
    dsimp only [G]
    rw [integral_mul_const, mul_comm, hcov_eq (t • z)]
  rw [hstep1, hstep2]
  have hψ_φ_int : Integrable (fun z : Euc d =>
      ψ z * (vol O - vol (O ∩ ((fun x : Euc d => x + t • z) '' O)))) := by
    refine (hψ_abs_int.mul_const (vol O)).mono'
      (hψ_cont.aestronglyMeasurable.mul
        (hφ_meas.comp (continuous_const_smul t).measurable).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hφ_le_vol _) (abs_nonneg _)
  have hsub : (fun z : Euc d => ψ z * vol (O ∩ ((fun x : Euc d => x + t • z) '' O))) =
      (fun z : Euc d => ψ z * vol O -
        ψ z * (vol O - vol (O ∩ ((fun x : Euc d => x + t • z) '' O)))) := by
    ext z; ring
  rw [hsub, integral_sub (hψ_int.mul_const (vol O)) hψ_φ_int, integral_mul_const,
    hψ_zero_int, zero_mul, zero_sub]

/-- Exact limit of eq. (4.7) for a smooth radial compactly supported test function `η_rad`
vanishing in a neighborhood of `0`. -/
private lemma eq_4_6_smooth_radial_limit
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (P : DeGiorgiPerimeterData d hd) (hfin : P.Per O < ⊤)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (η_rad : ℝ → ℝ)
    (hη_smooth : ContDiff ℝ ∞ η_rad)
    (hη_nonneg : ∀ r : ℝ, 0 ≤ η_rad r)
    (hη_supp : ∀ r : ℝ, r ≤ a / 2 ∨ b + 1 ≤ r → η_rad r = 0) :
    Tendsto (fun Λ : ℝ =>
        Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ))
      atTop
      (nhds (((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2) * (P.Per O).toReal)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have h2pi_pow_cancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add h2pi_pos, neg_add_cancel,
      Real.rpow_zero]
  -- 1. Build radial Schwartz function `η_S : 𝓢(Euc d, ℂ)`.
  let η : Euc d → ℝ := fun k => η_rad ‖k‖
  have hη_cd : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro k
    by_cases hk : k = 0
    · subst hk
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Euc d) (half_pos ha)] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hη_supp ‖x‖ (Or.inl hx.le)
    · exact hη_smooth.contDiffAt.comp k (contDiffAt_norm ℝ hk)
  have hη_cpt : HasCompactSupport η := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euc d) (b + 1)) ?_
    intro k hk
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hk (hη_supp ‖k‖ (Or.inr hgt.le))
  let η_C : Euc d → ℂ := Complex.ofRealCLM ∘ η
  have hη_C_cd : ContDiff ℝ ∞ η_C := Complex.ofRealCLM.contDiff.comp hη_cd
  have hη_C_cpt : HasCompactSupport η_C := hη_cpt.comp_left rfl
  let η_S : SchwartzMap (Euc d) ℂ := hη_C_cpt.toSchwartzMap hη_C_cd
  have hη_S_apply : ∀ k : Euc d, η_S k = (η k : ℂ) := fun _ => rfl
  -- 2. Define `ψ` via the inverse Fourier transform of `η_S`, rescaled by `(2π)^{-1}`.
  let ψ_C : Euc d → ℂ := fun z =>
    ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) * (𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z)
  let ψ : Euc d → ℝ := fun z => (ψ_C z).re
  have h𝓕inv_eq : ∀ z : Euc d,
      (𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z) =
        ∫ k : Euc d, (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k z : ℂ)) := by
    intro z
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    congr 1; ext k
    rw [hη_S_apply, smul_eq_mul, mul_comm]
    congr 2
    rw [inner_smul_right]
    push_cast
    field_simp [h2pi_ne]
  have hψ_real : ∀ z : Euc d, (ψ z : ℂ) = ψ_C z := by
    intro z
    have hconj : star (ψ_C z) = ψ_C z := by
      dsimp only [ψ_C]
      rw [h𝓕inv_eq z, star_mul', Complex.star_def, Complex.conj_ofReal]
      congr 1
      change Complex.conjCLE (∫ k : Euc d, (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k z : ℂ))) = _
      rw [← Complex.conjCLE.integral_comp_comm]
      have hneg := integral_neg_eq_self
        (fun k : Euc d => (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k z : ℂ))) volume
      rw [← hneg]
      congr 1; ext k
      simp only [Complex.conjCLE_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        Complex.conj_I, neg_mul, inner_neg_left, Complex.ofReal_neg, mul_neg]
      congr 2
      dsimp only [η]
      rw [norm_neg]
    have him : (ψ_C z).im = 0 := by
      have := congr_arg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    apply Complex.ext
    · rfl
    · simp [him]
  have hψ_integral_k : ∀ z : Euc d,
      (∫ k : Euc d, (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k z : ℂ))) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) * (ψ z : ℂ) := by
    intro z
    rw [hψ_real z]
    dsimp only [ψ_C]
    rw [← h𝓕inv_eq z, ← mul_assoc, ← Complex.ofReal_mul, mul_comm ((2 * Real.pi) ^ d),
      h2pi_pow_cancel, Complex.ofReal_one, one_mul]
  have hψ_cont : Continuous ψ :=
    Complex.continuous_re.comp
      (continuous_const.mul ((𝓕⁻ η_S).continuous.comp (continuous_const_smul (2 * Real.pi)⁻¹)))
  have hψ_decay : ∀ m : ℕ, Integrable (fun z : Euc d => ‖z‖ ^ m * |ψ z|) := by
    intro m
    have hS : Integrable (fun w : Euc d => ‖w‖ ^ m * ‖(𝓕⁻ η_S) w‖) :=
      (𝓕⁻ η_S).integrable_pow_mul volume m
    have hcomp : Integrable (fun z : Euc d => ‖(2 * Real.pi)⁻¹ • z‖ ^ m * ‖(𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z)‖) :=
      hS.comp_smul (inv_ne_zero h2pi_ne)
    have hscaled := hcomp.const_mul ((2 * Real.pi) ^ m * (2 * Real.pi) ^ (-(d : ℝ)))
    refine hscaled.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    have habs : |ψ z| = ‖ψ_C z‖ := by
      rw [← hψ_real z, Complex.norm_real, Real.norm_eq_abs]
    rw [habs]
    dsimp only [ψ_C]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), mul_pow (2 * Real.pi)⁻¹, inv_pow]
    have hcancel : (2 * Real.pi) ^ m * ((2 * Real.pi) ^ m)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero m h2pi_ne)
    calc (2 * Real.pi) ^ m * (2 * Real.pi) ^ (-(d : ℝ)) *
            (((2 * Real.pi) ^ m)⁻¹ * ‖z‖ ^ m * ‖(𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z)‖)
        = ((2 * Real.pi) ^ m * ((2 * Real.pi) ^ m)⁻¹) *
            (‖z‖ ^ m * ((2 * Real.pi) ^ (-(d : ℝ)) * ‖(𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z)‖)) := by ring
      _ = ‖z‖ ^ m * ((2 * Real.pi) ^ (-(d : ℝ)) * ‖(𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z)‖) := by
            rw [hcancel, one_mul]
  have hψ_int : Integrable ψ :=
    (hψ_decay 0).mono hψ_cont.aestronglyMeasurable
      (Eventually.of_forall fun z => by simp [Real.norm_eq_abs])
  have hψ_radial : ∀ (U : Euc d ≃ₗᵢ[ℝ] Euc d) (z : Euc d), ψ (U z) = ψ z := by
    intro U z
    have hC : ψ_C (U z) = ψ_C z := by
      dsimp only [ψ_C]
      rw [h𝓕inv_eq (U z), h𝓕inv_eq z]
      congr 1
      have hmp := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        (fun k : Euc d => (η k : ℂ) * Complex.exp (Complex.I * (inner ℝ k (U z) : ℂ)))
      rw [← hmp]
      congr 1; ext k
      dsimp only [η]
      rw [U.norm_map, U.inner_map_map]
    exact congr_arg Complex.re hC
  -- 3. Fourier inversion for `ψ`: `∫ z, ψ z * cos ⟪k, z⟫ = η k`.
  have hψ_fourier : ∀ k : Euc d, ∫ z : Euc d, ψ z * Real.cos (inner ℝ k z) = η k := by
    intro k
    have hC : (∫ z : Euc d, (ψ z : ℂ) * Complex.exp (-Complex.I * (inner ℝ k z : ℂ))) = (η k : ℂ) := by
      have hrew : (fun z : Euc d => (ψ z : ℂ) * Complex.exp (-Complex.I * (inner ℝ k z : ℂ))) =
          (fun z : Euc d => ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) *
            (Complex.exp (-(2 * Real.pi * inner ℝ ((2 * Real.pi)⁻¹ • z) k : ℝ) * Complex.I) *
              (𝓕⁻ η_S) ((2 * Real.pi)⁻¹ • z))) := by
        ext z
        rw [hψ_real z]
        dsimp only [ψ_C]
        rw [mul_assoc]
        congr 1
        rw [mul_comm]
        congr 2
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        push_cast
        field_simp [h2pi_ne]
      rw [hrew, integral_const_mul]
      have hchg := Measure.integral_comp_smul volume
        (fun w : Euc d => Complex.exp (-(2 * Real.pi * inner ℝ w k : ℝ) * Complex.I) * (𝓕⁻ η_S) w)
        (2 * Real.pi)⁻¹
      rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos h2pi_pos d)] at hchg
      rw [hchg, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, h2pi_pow_cancel,
        Complex.ofReal_one, one_mul]
      have hF : (∫ w : Euc d,
          Complex.exp (-(2 * Real.pi * inner ℝ w k : ℝ) * Complex.I) * (𝓕⁻ η_S) w) =
          𝓕 (𝓕⁻ (η_S : Euc d → ℂ)) k := by
        rw [Real.fourier_eq, SchwartzMap.fourierInv_coe]
        congr 1; ext w
        simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
        congr 2
        push_cast; ring
      rw [hF]
      have hinv := η_S.continuous.fourier_fourierInv_eq (η_S.integrable) ((𝓕 η_S).integrable)
      exact congr_fun hinv k
    have hre := congr_arg Complex.re hC
    rw [Complex.ofReal_re] at hre
    have hint_c : Integrable (fun z : Euc d =>
        (ψ z : ℂ) * Complex.exp (-Complex.I * (inner ℝ k z : ℂ))) := by
      refine (hψ_decay 0).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.comp hψ_cont).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))).aestronglyMeasurable
      · filter_upwards with z
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -Complex.I * (inner ℝ k z : ℂ) = (-(inner ℝ k z) : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero, one_mul]
    change Complex.reCLM (∫ z : Euc d, (ψ z : ℂ) * Complex.exp (-Complex.I * (inner ℝ k z : ℂ))) = η k at hre
    rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
    rw [← hre]
    congr 1; ext z
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [show -Complex.I * (inner ℝ k z : ℂ) = (-(inner ℝ k z) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hψ_zero_int : (∫ z : Euc d, ψ z) = 0 := by
    have h0 := hψ_fourier 0
    simp only [inner_zero_left, Real.cos_zero, mul_one] at h0
    rw [h0]
    exact hη_supp ‖(0 : Euc d)‖ (Or.inl (by simp; linarith))
  -- 4. Eq. (4.7) via elementary Fubini on `Euc d × (O × O)` and change of variables.
  let φ : Euc d → ℝ := fun h => vol O - vol (O ∩ ((fun x : Euc d => x + h) '' O))
  have hcov_eq : ∀ h : Euc d,
      vol (O ∩ ((fun x : Euc d => x + h) '' O)) =
        ∫ x : Euc d, O.indicator (fun _ => (1 : ℝ)) x * O.indicator (fun _ => (1 : ℝ)) (x + h) := by
    intro h
    let S : Set (Euc d) := {x : Euc d | x ∈ O ∧ x + h ∈ O}
    have hS_eq : S = (fun x : Euc d => x + h) ⁻¹' (O ∩ ((fun y : Euc d => y + h) '' O)) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_image,
        add_left_inj, exists_eq_right]
      exact and_comm
    have hS_meas : MeasurableSet S :=
      hO.1.measurableSet.inter ((continuous_id.add continuous_const).measurable hO.1.measurableSet)
    have hprod_ind : (fun x : Euc d => O.indicator (fun _ => (1 : ℝ)) x *
        O.indicator (fun _ => (1 : ℝ)) (x + h)) = S.indicator (1 : Euc d → ℝ) := by
      ext x
      by_cases hx : x ∈ O <;> by_cases hxh : x + h ∈ O <;> simp [S, hx, hxh]
    rw [hprod_ind, integral_indicator_one hS_meas, Measure.real_def, hS_eq, measure_preimage_add_right]
    rfl
  have hφ_meas : Measurable φ := by
    have h1 : StronglyMeasurable (fun h : Euc d =>
        ∫ x : Euc d, O.indicator (fun _ => (1 : ℝ)) x * O.indicator (fun _ => (1 : ℝ)) (x + h)) := by
      have hm : Measurable (fun p : Euc d × Euc d =>
          O.indicator (fun _ => (1 : ℝ)) p.2 * O.indicator (fun _ => (1 : ℝ)) (p.2 + p.1)) :=
        ((measurable_const.indicator hO.1.measurableSet).comp measurable_snd).mul
          ((measurable_const.indicator hO.1.measurableSet).comp (measurable_snd.add measurable_fst))
      exact hm.stronglyMeasurable.integral_prod_right
    have h2 : (fun h : Euc d => vol (O ∩ ((fun x : Euc d => x + h) '' O))) =
        (fun h : Euc d => ∫ x : Euc d, O.indicator (fun _ => (1 : ℝ)) x *
          O.indicator (fun _ => (1 : ℝ)) (x + h)) := funext hcov_eq
    exact measurable_const.sub (h2 ▸ h1.measurable)
  have hφ_nonneg : ∀ h : Euc d, 0 ≤ φ h := by
    intro h
    dsimp only [φ, vol]
    exact sub_nonneg.mpr (ENNReal.toReal_mono hO.2.2.ne (measure_mono Set.inter_subset_left))
  have hφ_le_vol : ∀ h : Euc d, φ h ≤ vol O := by
    intro h
    dsimp only [φ, vol]
    linarith [ENNReal.toReal_nonneg (a := volume (O ∩ ((fun x : Euc d => x + h) '' O)))]
  have hη_bdd : ∃ M : ℝ, ∀ k : Euc d, η k ≤ M := by
    obtain ⟨x₀, hx₀⟩ := (isCompact_closedBall (0 : Euc d) (b + 1)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by linarith)) hη_cd.continuous.continuousOn
    refine ⟨max (η x₀) 0, fun k => ?_⟩
    by_cases hk : k ∈ Metric.closedBall (0 : Euc d) (b + 1)
    · exact le_trans (hx₀.2 hk) (le_max_left _ _)
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk
      dsimp only [η]
      rw [hη_supp ‖k‖ (Or.inr hk.le)]
      exact le_max_right _ _
  have hψ_bdd : ∃ M : ℝ, ∀ z : Euc d, ‖ψ z‖ ≤ M := by
    refine ⟨(2 * Real.pi) ^ (-(d : ℝ)) * ∫ k : Euc d, η k, fun z => ?_⟩
    rw [Real.norm_eq_abs]
    have h1 : |ψ z| = ‖ψ_C z‖ := by rw [← hψ_real z, Complex.norm_real, Real.norm_eq_abs]
    rw [h1]
    dsimp only [ψ_C]
    rw [h𝓕inv_eq z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _)]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h2pi_pos.le _)
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    congr 1; ext k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nonneg _),
      show Complex.I * (inner ℝ k z : ℂ) = (inner ℝ k z : ℝ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have heq47 : ∀ t : ℝ, 0 < t →
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η (t • K) =
        - ∫ z : Euc d, ψ z * φ (t • z) :=
    fun t ht => eq_4_7_fubini O hO η ψ hη_cd.continuous hη_cpt (fun k => hη_nonneg ‖k‖) hη_bdd
      hψ_cont hψ_int (by simpa using hψ_decay 0) hψ_bdd hψ_zero_int hψ_integral_k hcov_eq
      hφ_meas hφ_nonneg hφ_le_vol t ht
  -- 5. Obtain `g` and `σ_bdry` from `P.reducedBdryLimit` and apply DCT as `Λ → ∞`.
  obtain ⟨g, σ_bdry, hσ_fin, hσ_unit, hσ_tot, hg_eq, hg_tend⟩ :=
    P.reducedBdryLimit O hO.1.measurableSet hO.2.2 hfin
  have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 M ^ 2, fun x hx => ?_⟩
    calc M ≤ max 0 M := le_max_right 0 M
      _ = Real.sqrt (max 0 M ^ 2) := (Real.sqrt_sq (le_max_left 0 M)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have ht_tend : Tendsto (fun Λ : ℝ => (Real.sqrt Λ)⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_inv_atTop_zero.comp hsqrt_top) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    exact inv_pos.mpr (Real.sqrt_pos.mpr hΛ)
  have hdct : Tendsto (fun Λ : ℝ => - ∫ z : Euc d, ψ z * (φ ((Real.sqrt Λ)⁻¹ • z) / (Real.sqrt Λ)⁻¹))
      atTop (nhds (- ∫ z : Euc d, ψ z * g z)) := by
    apply Filter.Tendsto.neg
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z : Euc d => ((1 : ℝ) / 2 * (P.Per O).toReal) * (‖z‖ * |ψ z|)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ _
      exact hψ_cont.aestronglyMeasurable.mul
        (((hφ_meas.comp (continuous_const_smul (Real.sqrt Λ)⁻¹).measurable).div_const _).aestronglyMeasurable)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      filter_upwards with z
      have ht_pos : 0 < (Real.sqrt Λ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hΛ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hφ_nonneg _) ht_pos.le)]
      have hcov := P.covariogram_le O hO.1.measurableSet hO.2.2 hfin ((Real.sqrt Λ)⁻¹ • z)
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hcov
      have hdiv_le : φ ((Real.sqrt Λ)⁻¹ • z) / (Real.sqrt Λ)⁻¹ ≤
          (1 : ℝ) / 2 * ‖z‖ * (P.Per O).toReal := by
        rw [div_le_iff₀ ht_pos]
        calc φ ((Real.sqrt Λ)⁻¹ • z)
            ≤ (1 : ℝ) / 2 * ((Real.sqrt Λ)⁻¹ * ‖z‖) * (P.Per O).toReal := hcov
          _ = (1 : ℝ) / 2 * ‖z‖ * (P.Per O).toReal * (Real.sqrt Λ)⁻¹ := by ring
      calc |ψ z| * (φ ((Real.sqrt Λ)⁻¹ • z) / (Real.sqrt Λ)⁻¹)
          ≤ |ψ z| * ((1 : ℝ) / 2 * ‖z‖ * (P.Per O).toReal) :=
            mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg _)
        _ = (1 : ℝ) / 2 * (P.Per O).toReal * (‖z‖ * |ψ z|) := by ring
    · exact ((by simpa using hψ_decay 1 : Integrable (fun z : Euc d => ‖z‖ * |ψ z|)).const_mul _)
    · filter_upwards with z
      exact (hg_tend z |>.comp ht_tend).const_mul (ψ z)
  have hlim_ev : (fun Λ : ℝ =>
      Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ)) =ᶠ[atTop]
      (fun Λ : ℝ => - ∫ z : Euc d, ψ z * (φ ((Real.sqrt Λ)⁻¹ • z) / (Real.sqrt Λ)⁻¹)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    have ht_pos : 0 < (Real.sqrt Λ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hΛ)
    have hη_eq : (fun K : Euc d => ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ)) =
        (fun K : Euc d => ‖hatInd O K‖ ^ 2 * η ((Real.sqrt Λ)⁻¹ • K)) := by
      ext K; congr 1
      dsimp only [η]
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, inv_mul_eq_div]
    rw [hη_eq, mul_assoc, heq47 (Real.sqrt Λ)⁻¹ ht_pos, mul_neg, ← integral_const_mul]
    congr 1; congr 1; ext z
    rw [div_inv_eq_mul]; ring
  -- 6. Rotational averaging on `σ_bdry`: `- ∫ z, ψ z * g z = - ((P.Per O).toReal / 2) * ∫ z, ψ z * |z i₀|`.
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let e₁ : Euc d := EuclideanSpace.single i₀ 1
  have he₁_norm : ‖e₁‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have hrot_avg : (∫ z : Euc d, ψ z * g z) =
      ((P.Per O).toReal / 2) * ∫ z : Euc d, ψ z * |z i₀| := by
    have hrew : (fun z : Euc d => ψ z * g z) =
        (fun z : Euc d => (1 / 2 : ℝ) * ∫ u : Euc d, ψ z * |inner ℝ u z| ∂σ_bdry) := by
      ext z; rw [hg_eq z, ← mul_assoc, mul_comm (ψ z), mul_assoc, ← integral_const_mul]
    rw [hrew, integral_const_mul]
    have hF2_int : Integrable (fun p : Euc d × Euc d => ψ p.1 * |inner ℝ p.2 p.1|)
        (volume.prod σ_bdry) := by
      have hdom : Integrable (fun p : Euc d × Euc d => (‖p.1‖ * |ψ p.1|) * (1 : ℝ))
          (volume.prod σ_bdry) :=
        (by simpa using hψ_decay 1 : Integrable (fun z : Euc d => ‖z‖ * |ψ z|)).mul_prod
          (integrable_const (1 : ℝ))
      have hcont : Continuous (fun p : Euc d × Euc d => ψ p.1 * |inner ℝ p.2 p.1|) :=
        (hψ_cont.comp continuous_fst).mul (continuous_abs.comp (continuous_snd.inner continuous_fst))
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      have hae_snd : ∀ᵐ p : Euc d × Euc d ∂(volume.prod σ_bdry), ‖p.2‖ = 1 :=
        Measure.quasiMeasurePreserving_snd.ae hσ_unit
      filter_upwards [hae_snd] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_abs, mul_one]
      have hcs : |inner ℝ p.2 p.1| ≤ ‖p.2‖ * ‖p.1‖ := abs_real_inner_le_norm p.2 p.1
      rw [hp, one_mul] at hcs
      calc |ψ p.1| * |inner ℝ p.2 p.1|
          ≤ |ψ p.1| * ‖p.1‖ := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        _ = ‖p.1‖ * |ψ p.1| := mul_comm _ _
    rw [← integral_prod _ hF2_int, integral_prod_symm _ hF2_int]
    have hrot_u : ∀ u : Euc d, ‖u‖ = 1 →
        (∫ z : Euc d, ψ z * |inner ℝ u z|) = ∫ z : Euc d, ψ z * |z i₀| := by
      intro u hu
      have hortho : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict (fun _ : Fin d => u)) := by
        rw [orthonormal_iff_ite]
        intro x y
        have hxy : x = y := Subtype.ext (by
          have hx := x.2; have hy := y.2
          simp only [Set.mem_singleton_iff] at hx hy
          rw [hx, hy])
        subst hxy
        simp [hu]
      obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq
        (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
      let U : Euc d ≃ₗᵢ[ℝ] Euc d := b.repr.symm
      have hUe₁ : U e₁ = u := by
        have h1 : b.repr (b i₀) = e₁ := b.repr_self i₀
        have h2 : U e₁ = b i₀ := by
          dsimp only [U]
          rw [← h1, LinearIsometryEquiv.symm_apply_apply]
        rw [h2, hb i₀ (Set.mem_singleton i₀)]
      have hmp := U.measurePreserving.integral_comp U.toHomeomorph.measurableEmbedding
        (fun z : Euc d => ψ z * |inner ℝ u z|)
      rw [← hmp]
      congr 1; ext z
      rw [hψ_radial U z, ← hUe₁, U.inner_map_map]
      congr 2
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hcongr_u : (∫ u : Euc d, ∫ z : Euc d, ψ z * |inner ℝ u z| ∂volume ∂σ_bdry) =
        ∫ _ : Euc d, (∫ z : Euc d, ψ z * |z i₀|) ∂σ_bdry :=
      integral_congr_ae (hσ_unit.mono fun u hu => hrot_u u hu)
    rw [hcongr_u, integral_const, smul_eq_mul, Measure.real_def, hσ_tot]
    ring
  -- 7. 1D cosine identity + Fubini: `∫ z, ψ z * |z i₀| = -(2/π) ∫_{Ioi 0} η_rad s / s² ds`.
  have hcos_fub : (∫ z : Euc d, ψ z * |z i₀|) =
      -(2 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2 := by
    have hstep_a : (∫ z : Euc d, ψ z * |z i₀|) =
        (2 / Real.pi) * ∫ z : Euc d, ∫ s in Set.Ioi (0 : ℝ),
          ψ z * ((1 - Real.cos (s * z i₀)) / s ^ 2) := by
      rw [← integral_const_mul]
      congr 1; ext z
      rw [integral_const_mul, integral_one_sub_cos_div_sq (z i₀)]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
    rw [hstep_a]
    let H : Euc d × ℝ → ℝ := fun p => ψ p.1 * ((1 - Real.cos (p.2 * p.1 i₀)) / p.2 ^ 2)
    have hH_int : Integrable H (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hfactor1 : Integrable (fun z : Euc d => (‖z‖ ^ 2 + 4) * |ψ z|) := by
        have h2 := hψ_decay 2
        have h0 : Integrable (fun z : Euc d => 4 * |ψ z|) := by
          simpa using (hψ_decay 0).const_mul 4
        refine (h2.add h0).congr (Eventually.of_forall fun z => ?_)
        simp only [Pi.add_apply]; ring
      have hfactor2 : Integrable (fun s : ℝ => (1 + s ^ 2)⁻¹) (volume.restrict (Set.Ioi (0 : ℝ))) :=
        integrable_inv_one_add_sq.integrableOn
      have hdom : Integrable (fun p : Euc d × ℝ => ((‖p.1‖ ^ 2 + 4) * |ψ p.1|) * (1 + p.2 ^ 2)⁻¹)
          (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        hfactor1.mul_prod hfactor2
      have hH_meas : Measurable H :=
        (hψ_cont.measurable.comp measurable_fst).mul
          ((measurable_const.sub (Real.continuous_cos.measurable.comp
            (measurable_snd.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i₀).measurable.comp measurable_fst)))).div
            (measurable_snd.pow_const 2))
      refine hdom.mono' hH_meas.aestronglyMeasurable ?_
      have hae_s : ∀ᵐ p : Euc d × ℝ ∂(volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))), 0 < p.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hae_s] with p hp
      dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (by linarith [Real.cos_le_one (p.2 * p.1 i₀)]) (sq_nonneg p.2))]
      have h1 := one_sub_cos_div_sq_le (p.1 i₀) p.2 hp
      have hcoord : (p.1 i₀) ^ 2 ≤ ‖p.1‖ ^ 2 := by
        have hle : ‖p.1 i₀‖ ≤ ‖p.1‖ := PiLp.norm_apply_le p.1 i₀
        rw [Real.norm_eq_abs] at hle
        nlinarith [sq_abs (p.1 i₀), abs_nonneg (p.1 i₀), norm_nonneg p.1]
      have h2 : (1 - Real.cos (p.2 * p.1 i₀)) / p.2 ^ 2 ≤ (‖p.1‖ ^ 2 + 4) * (1 + p.2 ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
      calc |ψ p.1| * ((1 - Real.cos (p.2 * p.1 i₀)) / p.2 ^ 2)
          ≤ |ψ p.1| * ((‖p.1‖ ^ 2 + 4) * (1 + p.2 ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = (‖p.1‖ ^ 2 + 4) * |ψ p.1| * (1 + p.2 ^ 2)⁻¹ := by ring
    rw [← integral_prod _ hH_int, integral_prod_symm _ hH_int]
    have hinner_s : ∀ s ∈ Set.Ioi (0 : ℝ),
        (∫ z : Euc d, H (z, s)) = -(η_rad s / s ^ 2) := by
      intro s hs
      have hsub : (fun z : Euc d => H (z, s)) =
          (fun z : Euc d => (ψ z - ψ z * Real.cos (inner ℝ (s • e₁) z)) * (s ^ 2)⁻¹) := by
        ext z
        dsimp only [H]
        rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_single_left, map_one, one_mul]
        ring
      rw [hsub, integral_mul_const]
      have hcos_int : Integrable (fun z : Euc d => ψ z * Real.cos (inner ℝ (s • e₁) z)) := by
        have hc : Continuous (fun z : Euc d => ψ z * Real.cos (inner ℝ (s • e₁) z)) := by fun_prop
        refine (by simpa using hψ_decay 0 : Integrable (fun z : Euc d => |ψ z|)).mono'
          hc.aestronglyMeasurable ?_
        filter_upwards with z
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      rw [integral_sub hψ_int hcos_int, hψ_zero_int, hψ_fourier (s • e₁)]
      dsimp only [η]
      rw [norm_smul, Real.norm_of_nonneg hs.le, he₁_norm, mul_one]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_s, integral_neg]
    ring
  -- 8. Combine steps 5, 6, 7!
  have hval : - ∫ z : Euc d, ψ z * g z =
      ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2) * (P.Per O).toReal := by
    rw [hrot_avg, hcos_fub]
    ring
  rw [← hval]
  exact hdct.congr' hlim_ev.symm

theorem eq_4_6_perimeter_liminf
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (P : DeGiorgiPerimeterData d hd)
    (w : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r)
    (hw_bdd : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → w r ≤ M)
    (hw_pos1 : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c ≤ w r)
    (hw_int : IntegrableOn (fun s : ℝ => w s / s ^ 2) (Set.Ioi 0)) :
    ENNReal.ofReal ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) * P.Per O ≤
      liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop := by
  rcases eq_top_or_lt_top (P.Per O) with hinf | hfin
  · rcases hw_pos1 with ⟨c, hc_pos, hcw⟩
    rcases hw_bdd with ⟨M, hwM⟩
    have htail := lem_4_1_inf_perimeter d hd P O hO.1.measurableSet hO.2.1 hO.2.2 hinf
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have hcomp : Tendsto (fun Λ : ℝ =>
        Real.sqrt Λ * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2) atTop atTop :=
      htail.comp hsqrt
    have hconst_pos : 0 < c * (2 * Real.pi) ^ (-(d : ℝ)) :=
      mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hscaled : Tendsto (fun Λ : ℝ =>
        (c * (2 * Real.pi) ^ (-(d : ℝ))) *
          (Real.sqrt Λ * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2)) atTop atTop :=
      Tendsto.const_mul_atTop hconst_pos hcomp
    have h_ofReal : Tendsto (fun Λ : ℝ =>
        ENNReal.ofReal ((c * (2 * Real.pi) ^ (-(d : ℝ))) *
          (Real.sqrt Λ * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2)))
        atTop (nhds ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro y
      filter_upwards [hscaled.eventually_gt_atTop (y : ℝ)] with Λ hΛ
      rw [ENNReal.coe_lt_ofReal]
      exact hΛ
    have h_le : ∀ᶠ Λ : ℝ in atTop,
        ENNReal.ofReal ((c * (2 * Real.pi) ^ (-(d : ℝ))) *
          (Real.sqrt Λ * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2)) ≤
        ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      have hint : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) := by
        have hhat := hatInd_sq_integrable O hO
        have hw_meas : Continuous (fun K : Euc d => w (‖K‖ / Real.sqrt Λ)) := by
          have hg : Continuous (fun K : Euc d => ‖K‖ / Real.sqrt Λ) :=
            continuous_norm.div_const _
          exact hw_cont.comp_continuous hg (fun K => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        refine (hhat.mul_const M).mono'
          (hhat.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable) ?_
        filter_upwards with K
        have hr : 0 ≤ ‖K‖ / Real.sqrt Λ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nonneg _ hr))]
        exact mul_le_mul_of_nonneg_left (hwM _ hr) (sq_nonneg _)
      apply ENNReal.ofReal_le_ofReal
      have h1 : c * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2 ≤
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ) := by
        have hS_meas : MeasurableSet {K : Euc d | Real.sqrt Λ < ‖K‖} :=
          measurableSet_lt measurable_const measurable_norm
        have h_ind_int : Integrable (fun K : Euc d =>
            ({K : Euc d | Real.sqrt Λ < ‖K‖}).indicator (fun K => ‖hatInd O K‖ ^ 2 * c) K) :=
          ((hatInd_sq_integrable O hO).mul_const c).indicator hS_meas
        have h_pt : ∀ K : Euc d,
            ({K : Euc d | Real.sqrt Λ < ‖K‖}).indicator (fun K => ‖hatInd O K‖ ^ 2 * c) K ≤
              ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ) := by
          intro K
          by_cases hK : K ∈ {K : Euc d | Real.sqrt Λ < ‖K‖}
          · rw [Set.indicator_of_mem hK]
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            apply hcw
            rw [le_div_iff₀ (Real.sqrt_pos.mpr hΛ), one_mul]
            exact le_of_lt hK
          · rw [Set.indicator_of_notMem hK]
            exact mul_nonneg (sq_nonneg _) (hw_nonneg _ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
        calc c * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2
            = ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, c * ‖hatInd O K‖ ^ 2 :=
              (integral_const_mul c _).symm
          _ = ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2 * c := by
              congr 1; ext K; ring
          _ = ∫ K : Euc d, ({K : Euc d | Real.sqrt Λ < ‖K‖}).indicator
                (fun K => ‖hatInd O K‖ ^ 2 * c) K :=
              (integral_indicator hS_meas).symm
          _ ≤ ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ) :=
              integral_mono h_ind_int hint h_pt
      calc (c * (2 * Real.pi) ^ (-(d : ℝ))) *
              (Real.sqrt Λ * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2)
          = Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              (c * ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2) := by ring
        _ ≤ Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ) := by
            apply mul_le_mul_of_nonneg_left h1
            exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have htop : liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop = ⊤ := by
      rw [eq_top_iff, ← h_ofReal.liminf_eq]
      exact liminf_le_liminf h_le
    rw [htop]
    exact le_top
  · -- Finite perimeter `P.Per O < ⊤`: approximate `w` from below by smooth radial minorants.
    rcases hw_bdd with ⟨M, hwM⟩
    set L : ℝ≥0∞ := liminf (fun Λ : ℝ =>
      ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop
    set Iw : ℝ := ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2
    have hIw_nn : 0 ≤ Iw :=
      setIntegral_nonneg measurableSet_Ioi fun s hs =>
        div_nonneg (hw_nonneg s hs.le) (sq_nonneg s)
    have hper_eq : ENNReal.ofReal ((1 / Real.pi) * Iw) * P.Per O =
        ENNReal.ofReal (((1 / Real.pi) * Iw) * (P.Per O).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hfin.ne]
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) hIw_nn)]
    rw [hper_eq]
    have hε_bound : ∀ ε : ℝ, 0 < ε →
        ENNReal.ofReal (((1 / Real.pi) * (Iw - ε)) * (P.Per O).toReal) ≤ L := by
      intro ε hε
      obtain ⟨a, b, η_rad, ha_pos, hab, hη_smooth, hη_nonneg, hη_le_w, hη_supp, hη_lower⟩ :=
        exists_smooth_radial_minorant w hw_cont hw_nonneg hw_int ε hε
      have hlim := eq_4_6_smooth_radial_limit d hd O hO P hfin a b ha_pos hab η_rad
        hη_smooth hη_nonneg hη_supp
      have hlim_enn : Tendsto (fun Λ : ℝ =>
          ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ)))
          atTop
          (nhds (ENNReal.ofReal (((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2) *
            (P.Per O).toReal))) :=
        ENNReal.tendsto_ofReal hlim
      have hmono_ev : ∀ᶠ Λ : ℝ in atTop,
          ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ)) ≤
          ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _
          (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _))
        have hw_int_K : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) := by
          have hhat := hatInd_sq_integrable O hO
          have hw_meas : Continuous (fun K : Euc d => w (‖K‖ / Real.sqrt Λ)) :=
            hw_cont.comp_continuous (continuous_norm.div_const _)
              (fun K => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
          refine (hhat.mul_const M).mono'
            (hhat.aestronglyMeasurable.mul hw_meas.aestronglyMeasurable) ?_
          filter_upwards with K
          have hr : 0 ≤ ‖K‖ / Real.sqrt Λ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nonneg _ hr))]
          exact mul_le_mul_of_nonneg_left (hwM _ hr) (sq_nonneg _)
        have hη_int_K : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ)) := by
          refine hw_int_K.mono'
            ((hatInd_measurable O hO).aestronglyMeasurable.mul
              (hη_smooth.continuous.comp (continuous_norm.div_const _)).aestronglyMeasurable) ?_
          filter_upwards with K
          have hr : 0 ≤ ‖K‖ / Real.sqrt Λ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hη_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hη_le_w _ hr) (sq_nonneg _)
        exact integral_mono hη_int_K hw_int_K fun K =>
          mul_le_mul_of_nonneg_left
            (hη_le_w _ (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) (sq_nonneg _)
      calc ENNReal.ofReal (((1 / Real.pi) * (Iw - ε)) * (P.Per O).toReal)
          ≤ ENNReal.ofReal (((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), η_rad s / s ^ 2) *
              (P.Per O).toReal) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη_lower (by positivity)) ENNReal.toReal_nonneg
        _ = liminf (fun Λ : ℝ =>
              ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
                ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * η_rad (‖K‖ / Real.sqrt Λ))) atTop :=
            hlim_enn.liminf_eq.symm
        _ ≤ L := liminf_le_liminf hmono_ev
    have htend_eps : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (((1 / Real.pi) * (Iw - 1 / ((n : ℝ) + 1))) * (P.Per O).toReal))
        atTop (nhds (ENNReal.ofReal (((1 / Real.pi) * Iw) * (P.Per O).toReal))) := by
      apply ENNReal.tendsto_ofReal
      have h1 : Tendsto (fun n : ℕ => Iw - (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds Iw) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (h1.const_mul (1 / Real.pi)).mul_const (P.Per O).toReal
    exact le_of_tendsto htend_eps (Eventually.of_forall fun n => hε_bound _ (by positivity))

private lemma const_mul_liminf_ennreal {α : Type*} {f : Filter α} [f.NeBot]
    {u : α → ℝ≥0∞} {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    a * liminf u f = liminf (fun x => a * u x) f := by
  simpa only [mul_comm a] using (ENNReal.liminf_mul_const_of_ne_top (u := u) ha).symm

private lemma two_pi_neg_d_eq (d : ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ)) = (2 * Real.pi) ^ (-((d : ℝ) - 1)) * (2 * Real.pi)⁻¹ := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Real.rpow_neg_one (2 * Real.pi), ← Real.rpow_add hpos]
  congr 1
  ring

private lemma thm_1_3_dirichlet_sigma_one
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (P : DeGiorgiPerimeterData d hd) :
    ENNReal.ofReal ((1 / 16 : ℝ) * L_const 1 (d - 1)) * P.Per O ≤
      liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
          (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
            ∑' k : ℕ, posPart (Λ - D.eig k)))) atTop := by
  let i₀ : Fin d := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩
  let e₁ : Euc d := EuclideanSpace.single i₀ 1
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  let w : ℝ → ℝ := fun r => W_func (r • e₁)
  have hw_eq : ∀ K : Euc d, ∀ r : ℝ, 0 ≤ r → ‖K‖ = r → W_func K = w r := by
    intro K r hr hKr
    apply W_func_eq_of_norm_eq hd
    rw [hKr, norm_smul, Real.norm_of_nonneg hr, he₁_norm, mul_one]
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    ((W_func_continuous d hd).comp (continuous_id.smul continuous_const)).continuousOn
  have hw_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r := fun r _ => W_func_nonneg _
  have hw_bdd : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → w r ≤ M :=
    ⟨2 * unitBallVol d / ((d : ℝ) + 2), fun r _ => W_func_le_Winf hd _⟩
  have hw_pos1 : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c ≤ w r := by
    let Winf : ℝ := 2 * unitBallVol d / ((d : ℝ) + 2)
    let τ : ℝ := ((d : ℝ) + 2) / 12
    have hWinf_pos : 0 < Winf := div_pos (mul_pos two_pos (unitBallVol_pos d)) (by positivity)
    have hτ_pos : 0 < τ := by positivity
    refine ⟨Winf * (τ / (1 + τ)), mul_pos hWinf_pos (div_pos hτ_pos (by linarith)), fun r hr => ?_⟩
    have hlb : Winf * (τ * ‖r • e₁‖ ^ 2 / (1 + τ * ‖r • e₁‖ ^ 2)) ≤ W_func (r • e₁) :=
      lem_3_1_W_lower_bound d hd (r • e₁)
    have hnorm : ‖r • e₁‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he₁_norm, mul_one]
    rw [hnorm] at hlb
    refine le_trans ?_ hlb
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hWinf_pos)
    have hr2 : (1 : ℝ) ≤ r ^ 2 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hw_int_val := lem_4_2_W_integral d hd
  have hw_int : IntegrableOn (fun s : ℝ => w s / s ^ 2) (Set.Ioi 0) := hw_int_val.1
  have h46 := eq_4_6_perimeter_liminf d hd O hO P w hw_cont hw_nonneg hw_bdd hw_pos1 hw_int
  have hconst_eq :
      (2 * Real.pi) ^ (-(d : ℝ)) * ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) =
        (1 / 16 : ℝ) * L_const 1 (d - 1) := by
    change (2 * Real.pi) ^ (-(d : ℝ)) *
        ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), W_func (s • e₁) / s ^ 2) =
      (1 / 16 : ℝ) * L_const 1 (d - 1)
    rw [hw_int_val.2, L_const_one_eq (d - 1)]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hd), Nat.cast_one]
    rw [hd1, two_pi_neg_d_eq d]
    have hsub : (d : ℝ) - 1 + 2 = (d : ℝ) + 1 := by ring
    rw [hsub]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd_pos : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h_le : ∀ᶠ Λ : ℝ in atTop,
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
        ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) ≤
      ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
        (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
          ∑' k : ℕ, posPart (Λ - D.eig k))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    apply ENNReal.ofReal_le_ofReal
    have hcor := (cor_2_3_dirichlet d hd O hO D Λ hΛ).2
    have hint_eq : (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) =
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
      congr 1; ext K; congr 1
      symm
      apply hw_eq
      · exact div_nonneg (norm_nonneg K) (Real.sqrt_nonneg Λ)
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_inv, inv_mul_eq_div]
    rw [hint_eq]
    have hpow : Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) = Real.sqrt Λ := by
      rw [← Real.rpow_add hΛ, Real.sqrt_eq_rpow]
      congr 1; ring
    have h2pi2 : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hdiff : (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) ≤
        L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) - ∑' k : ℕ, posPart (Λ - D.eig k) := by
      linarith
    calc (2 * Real.pi) ^ (-(d : ℝ)) * (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K))
        = Real.sqrt Λ * (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
          rw [← h2pi2]; ring
      _ = Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
            ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) := by
          rw [← hpow]; ring
      _ ≤ Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
            (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
              ∑' k : ℕ, posPart (Λ - D.eig k)) :=
          mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg (le_of_lt hΛ) _)
  calc ENNReal.ofReal ((1 / 16 : ℝ) * L_const 1 (d - 1)) * P.Per O
      = ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
          (ENNReal.ofReal ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) * P.Per O) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hconst_eq]
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
          liminf (fun Λ : ℝ =>
            ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
        mul_le_mul_right h46 _
    _ = liminf (fun Λ : ℝ =>
          ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
            ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
        const_mul_liminf_ennreal ENNReal.ofReal_ne_top
    _ ≤ liminf (fun Λ : ℝ =>
          ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
            (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
              ∑' k : ℕ, posPart (Λ - D.eig k)))) atTop :=
        liminf_le_liminf h_le

private lemma thm_1_3_neumann_sigma_one
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (P : DeGiorgiPerimeterData d hd) :
    ENNReal.ofReal ((1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)) * P.Per O ≤
      liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2)) *
          (N.rieszTrace 1 Λ -
            ENNReal.ofReal (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2)))) atTop := by
  let w : ℝ → ℝ := W_N_func d
  have hw_cont : ContinuousOn w (Set.Ici 0) := (W_N_func_continuous d hd).continuousOn
  have hw_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r := fun r hr => W_N_func_nonneg d hr
  have hw_bdd : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → w r ≤ M := by
    refine ⟨W_N_func d 2, fun r hr => ?_⟩
    rcases le_or_gt r 2 with hr2 | hr2
    · exact W_N_func_mono d hr hr2
    · have h1 := W_N_func_eq_Winf_of_two_le d hd (le_of_lt hr2)
      have h2 := W_N_func_eq_Winf_of_two_le d hd le_rfl
      dsimp only [w]
      linarith
  have hw_pos1 : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c ≤ w r :=
    ⟨W_N_func d 1, W_N_func_pos d hd one_pos, fun r hr => W_N_func_mono d zero_le_one hr⟩
  have hw_int_val := lem_4_2_WN_integral d hd
  have hw_int : IntegrableOn (fun s : ℝ => w s / s ^ 2) (Set.Ioi 0) := hw_int_val.1
  have h46 := eq_4_6_perimeter_liminf d hd O hO P w hw_cont hw_nonneg hw_bdd hw_pos1 hw_int
  have hconst_eq :
      (2 * Real.pi) ^ (-(d : ℝ)) * ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) =
        (1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1) := by
    change (2 * Real.pi) ^ (-(d : ℝ)) *
        ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), W_N_func d s / s ^ 2) =
      (1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)
    rw [hw_int_val.2, L_const_one_eq (d - 1)]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hd), Nat.cast_one]
    rw [hd1, two_pi_neg_d_eq d]
    have hsub : (d : ℝ) - 1 + 2 = (d : ℝ) + 1 := by ring
    rw [hsub]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hd_pos : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have h_le : ∀ᶠ Λ : ℝ in atTop,
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
        ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) ≤
      ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2)) *
        (N.rieszTrace 1 Λ -
          ENNReal.ofReal (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    have hcor := (cor_2_3_neumann d hd O hO N Λ hΛ).2
    have hpow : Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) = Real.sqrt Λ := by
      rw [← Real.rpow_add hΛ, Real.sqrt_eq_rpow]
      congr 1; ring
    have h2pi2 : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; ring
    have hweyl_nn : 0 ≤ L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) :=
      mul_nonneg (mul_nonneg (L_const_pos 1 (by norm_num) d).le (vol_pos hO).le)
        (Real.rpow_nonneg hΛ.le _)
    have hrem_nn : 0 ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hΛ.le _))
        (integral_nonneg fun K => mul_nonneg (sq_nonneg _)
          (hw_nonneg _ (div_nonneg (norm_nonneg K) (Real.sqrt_nonneg Λ))))
    have hdiff :
        ENNReal.ofReal ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) ≤
        N.rieszTrace 1 Λ - ENNReal.ofReal (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2)) := by
      rw [ENNReal.ofReal_add hweyl_nn hrem_nn] at hcor
      exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top hcor
    have hlhs_eq :
        (2 * Real.pi) ^ (-(d : ℝ)) * (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) =
        Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
          ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) := by
      rw [← hpow, ← h2pi2]; ring
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hlhs_eq,
      ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _)]
    exact mul_le_mul_of_nonneg_left hdiff zero_le
  calc ENNReal.ofReal ((1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)) * P.Per O
      = ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
          (ENNReal.ofReal ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) * P.Per O) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hconst_eq]
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
          liminf (fun Λ : ℝ =>
            ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
        mul_le_mul_right h46 _
    _ = liminf (fun Λ : ℝ =>
          ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
            ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
        const_mul_liminf_ennreal ENNReal.ofReal_ne_top
    _ ≤ liminf (fun Λ : ℝ =>
          ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2)) *
            (N.rieszTrace 1 Λ -
              ENNReal.ofReal (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2)))) atTop :=
        liminf_le_liminf h_le

private lemma kernel_integrableOn {σ p : ℝ} (hσ : 1 < σ) (hp : 0 ≤ p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ (σ - 2) * t ^ p) (Set.Ioo (0 : ℝ) 1) := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (σ - 2)) volume 0 1 := by
    have hcomp := h1.comp_sub_left 1
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm
  have h2_int : IntegrableOn (fun t : ℝ => (1 - t) ^ (σ - 2)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h2
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 - t) ^ (σ - 2) * t ^ p)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (((measurable_const.sub measurable_id).pow_const _).mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  refine h2_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht.1
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht1 _) (Real.rpow_nonneg ht0 _))]
  calc (1 - t) ^ (σ - 2) * t ^ p ≤ (1 - t) ^ (σ - 2) * 1 ^ p := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht1 _)
        exact Real.rpow_le_rpow ht0 (le_of_lt ht.2) hp
    _ = (1 - t) ^ (σ - 2) := by rw [Real.one_rpow, mul_one]

private lemma aizenman_lieb_liminf_lift
    (d : ℕ) (hd : 2 ≤ d)
    (σ C : ℝ) (hσ : 1 < σ) (hC : 0 ≤ C)
    (PerO : ℝ≥0∞)
    (Δ₁ Δ_σ : ℝ → ℝ)
    (hΔ₁_meas : Measurable Δ₁)
    (hΔ₁_nonneg : ∀ μ : ℝ, 0 < μ → 0 ≤ Δ₁ μ)
    (hΔ_AL : ∀ Λ : ℝ, 0 < Λ →
      IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁ μ) (Set.Ioo 0 Λ) ∧
      Δ_σ Λ = σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ)
    (hlim1 : ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO ≤
      liminf (fun Λ : ℝ => ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Δ₁ Λ)) atTop) :
    ENNReal.ofReal (C * L_const σ (d - 1)) * PerO ≤
      liminf (fun Λ : ℝ => ENNReal.ofReal (Λ ^ (-σ - ((d : ℝ) - 1) / 2) * Δ_σ Λ)) atTop := by
  let p : ℝ := (1 : ℝ) + ((d : ℝ) - 1) / 2
  have hp_nonneg : 0 ≤ p := by
    dsimp only [p]
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  let kernel : ℝ → ℝ := fun t => (1 - t) ^ (σ - 2) * t ^ p
  have hd1 : 1 ≤ d - 1 := by omega
  have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hd), Nat.cast_one]
  have hkernel_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ kernel t := by
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg (le_of_lt ht.1) _)
  have hkernel_meas : Measurable kernel :=
    ((measurable_const.sub measurable_id).pow_const _).mul (measurable_id.pow_const _)
  have h_int_k : IntegrableOn kernel (Set.Ioo (0 : ℝ) 1) := kernel_integrableOn hσ hp_nonneg
  have hkernel_int :
      σ * (σ - 1) * (∫ t in Set.Ioo (0 : ℝ) 1, kernel t * L_const 1 (d - 1)) =
        L_const σ (d - 1) := by
    have hAL := aizenman_lieb_weyl_const (d := d - 1) hd1 hσ one_pos
    rw [hd1_cast, Real.one_rpow, mul_one] at hAL
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hAL
    convert hAL using 2
    refine setIntegral_congr_fun measurableSet_Ioo (fun t _ => ?_)
    dsimp only [kernel, p]
    ring
  have h_lintegral_kernel :
      ENNReal.ofReal (σ * (σ - 1)) *
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (kernel t) *
          (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO)) =
      ENNReal.ofReal (C * L_const σ (d - 1)) * PerO := by
    have h1 : (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (kernel t) *
        (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO)) =
        (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (kernel t)) *
          (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO) := by
      rw [lintegral_mul_const _ hkernel_meas.ennreal_ofReal]
    rw [h1, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_k
      (ae_restrict_of_forall_mem measurableSet_Ioo hkernel_nonneg)]
    have hσ_pos : 0 ≤ σ * (σ - 1) := by nlinarith
    have hint_nonneg : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, kernel t :=
      setIntegral_nonneg measurableSet_Ioo hkernel_nonneg
    rw [← ENNReal.ofReal_mul hσ_pos, ← ENNReal.ofReal_mul (mul_nonneg hσ_pos hint_nonneg)]
    congr 1
    have hpull : (∫ t in Set.Ioo (0 : ℝ) 1, kernel t * L_const 1 (d - 1)) =
        (∫ t in Set.Ioo (0 : ℝ) 1, kernel t) * L_const 1 (d - 1) :=
      integral_mul_const _ _
    rw [hpull] at hkernel_int
    calc (σ * (σ - 1) * ∫ t in Set.Ioo (0 : ℝ) 1, kernel t) * (C * L_const 1 (d - 1))
        = C * (σ * (σ - 1) * ((∫ t in Set.Ioo (0 : ℝ) 1, kernel t) * L_const 1 (d - 1))) := by
            ring
      _ = C * L_const σ (d - 1) := by rw [hkernel_int]
  let g : ℝ → ℝ≥0∞ := fun μ => ENNReal.ofReal (μ ^ (-p) * Δ₁ μ)
  have hg_meas : Measurable g :=
    ((measurable_id.pow_const _).mul hΔ₁_meas).ennreal_ofReal
  have hlim1' : ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO ≤ liminf g atTop := by
    have hp_neg : -(1 : ℝ) - ((d : ℝ) - 1) / 2 = -p := by dsimp only [p]; ring
    simpa only [g, hp_neg] using hlim1
  let F : ℝ → ℝ → ℝ≥0∞ := fun Λ t => ENNReal.ofReal (kernel t) * g (Λ * t)
  have hF_meas : ∀ Λ : ℝ, Measurable (F Λ) := fun Λ =>
    hkernel_meas.ennreal_ofReal.mul (hg_meas.comp (measurable_const.mul measurable_id))
  have h_pt_liminf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (kernel t) * (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO) ≤
        liminf (fun Λ : ℝ => F Λ t) atTop := by
    intro t ht
    have ht_pos : 0 < t := ht.1
    have hmul_tendsto : Tendsto (fun Λ : ℝ => Λ * t) atTop atTop :=
      Tendsto.atTop_mul_const ht_pos tendsto_id
    have hcomp_le : liminf g atTop ≤ liminf (fun Λ : ℝ => g (Λ * t)) atTop :=
      hmul_tendsto.liminf_le_liminf_comp
    calc ENNReal.ofReal (kernel t) * (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO)
        ≤ ENNReal.ofReal (kernel t) * liminf g atTop :=
          mul_le_mul_right hlim1' _
      _ ≤ ENNReal.ofReal (kernel t) * liminf (fun Λ : ℝ => g (Λ * t)) atTop :=
          mul_le_mul_right hcomp_le _
      _ = liminf (fun Λ : ℝ => F Λ t) atTop :=
          const_mul_liminf_ennreal ENNReal.ofReal_ne_top
  have h_fatou :
      (∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (kernel t) * (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO)) ≤
      liminf (fun Λ : ℝ => ∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) atTop := by
    calc (∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (kernel t) * (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO))
        ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, liminf (fun Λ : ℝ => F Λ t) atTop :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo h_pt_liminf)
      _ ≤ liminf (fun Λ : ℝ => ∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) atTop :=
          lintegral_liminf_le hF_meas
  have h_eq_ev : ∀ᶠ Λ : ℝ in atTop,
      ENNReal.ofReal (σ * (σ - 1)) * (∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) =
        ENNReal.ofReal (Λ ^ (-σ - ((d : ℝ) - 1) / 2) * Δ_σ Λ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    rcases hΔ_AL Λ hΛ with ⟨h_int_μ, h_eq_σ⟩
    have h_ii_μ : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁ μ) volume 0 Λ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hΛ)).mpr h_int_μ
    have h_ii_t : IntervalIntegrable (fun t : ℝ => (Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t)) volume 0 1 := by
      have hc := h_ii_μ.comp_mul_left (c := Λ)
      have h0 : (0 : ℝ) / Λ = 0 := zero_div _
      have h1 : Λ / Λ = 1 := div_self (ne_of_gt hΛ)
      rw [h0, h1] at hc
      exact hc
    have h_int_t0 : IntegrableOn (fun t : ℝ => (Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h_ii_t
    let f_real : ℝ → ℝ := fun t => kernel t * ((Λ * t) ^ (-p) * Δ₁ (Λ * t))
    have h_f_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        f_real t = Λ ^ (-p - (σ - 2)) * ((Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t)) := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      dsimp only [f_real, kernel]
      have hsub : Λ - Λ * t = Λ * (1 - t) := by ring
      rw [hsub, Real.mul_rpow (le_of_lt hΛ) h1t,
          Real.mul_rpow (le_of_lt hΛ) (le_of_lt ht_pos)]
      have hpow1 : t ^ p * t ^ (-p) = 1 := by
        rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
      have hpow2 : Λ ^ (-p - (σ - 2)) * Λ ^ (σ - 2) = Λ ^ (-p) := by
        rw [← Real.rpow_add hΛ]
        congr 1; ring
      calc (1 - t) ^ (σ - 2) * t ^ p * ((Λ ^ (-p) * t ^ (-p)) * Δ₁ (Λ * t))
          = (t ^ p * t ^ (-p)) * Λ ^ (-p) * ((1 - t) ^ (σ - 2) * Δ₁ (Λ * t)) := by ring
        _ = Λ ^ (-p) * ((1 - t) ^ (σ - 2) * Δ₁ (Λ * t)) := by rw [hpow1, one_mul]
        _ = (Λ ^ (-p - (σ - 2)) * Λ ^ (σ - 2)) * ((1 - t) ^ (σ - 2) * Δ₁ (Λ * t)) := by rw [hpow2]
        _ = Λ ^ (-p - (σ - 2)) * (Λ ^ (σ - 2) * (1 - t) ^ (σ - 2) * Δ₁ (Λ * t)) := by ring
    have h_int_f : IntegrableOn f_real (Set.Ioo (0 : ℝ) 1) :=
      IntegrableOn.congr_fun (h_int_t0.const_mul (Λ ^ (-p - (σ - 2))))
        (fun t ht => (h_f_eq t ht).symm) measurableSet_Ioo
    have h_f_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f_real t := by
      intro t ht
      exact mul_nonneg (hkernel_nonneg t ht)
        (mul_nonneg (Real.rpow_nonneg (le_of_lt (mul_pos hΛ ht.1)) _)
          (hΔ₁_nonneg _ (mul_pos hΛ ht.1)))
    have h_F_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F Λ t = ENNReal.ofReal (f_real t) := by
      intro t ht
      dsimp only [F, g, f_real]
      rw [ENNReal.ofReal_mul (hkernel_nonneg t ht)]
    have h_lint : (∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) =
        ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, f_real t) := by
      rw [setLIntegral_congr_fun measurableSet_Ioo h_F_eq,
          ← ofReal_integral_eq_lintegral_ofReal h_int_f
            (ae_restrict_of_forall_mem measurableSet_Ioo h_f_nonneg)]
    rw [h_lint, ← ENNReal.ofReal_mul (by nlinarith)]
    congr 1
    have h_chg : (∫ t in (0 : ℝ)..1, (Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t)) =
        Λ⁻¹ * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁ μ) (ne_of_gt hΛ) (a := 0) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hc
      exact hc
    have h_ioo_eq : (∫ t in Set.Ioo (0 : ℝ) 1, f_real t) =
        Λ ^ (-p - (σ - 2)) * (Λ⁻¹ * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ) := by
      have h_ioo_ioc : (∫ t in Set.Ioo (0 : ℝ) 1, (Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t)) =
          ∫ t in (0 : ℝ)..1, (Λ - Λ * t) ^ (σ - 2) * Δ₁ (Λ * t) := by
        rw [intervalIntegral.integral_of_le zero_le_one,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      rw [setIntegral_congr_fun measurableSet_Ioo h_f_eq, integral_const_mul, h_ioo_ioc, h_chg]
    rw [h_ioo_eq, h_eq_σ]
    have hexp : Λ ^ (-p - (σ - 2)) * Λ⁻¹ = Λ ^ (-σ - ((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_neg_one Λ, ← Real.rpow_add hΛ]
      congr 1
      dsimp only [p]
      ring
    calc σ * (σ - 1) * (Λ ^ (-p - (σ - 2)) * (Λ⁻¹ * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ))
        = (Λ ^ (-p - (σ - 2)) * Λ⁻¹) * (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ) := by
            ring
      _ = Λ ^ (-σ - ((d : ℝ) - 1) / 2) * (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ) := by
            rw [hexp]
  calc ENNReal.ofReal (C * L_const σ (d - 1)) * PerO
      = ENNReal.ofReal (σ * (σ - 1)) *
          (∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (kernel t) *
            (ENNReal.ofReal (C * L_const 1 (d - 1)) * PerO)) :=
        h_lintegral_kernel.symm
    _ ≤ ENNReal.ofReal (σ * (σ - 1)) *
          liminf (fun Λ : ℝ => ∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) atTop :=
        mul_le_mul_right h_fatou _
    _ = liminf (fun Λ : ℝ =>
          ENNReal.ofReal (σ * (σ - 1)) * ∫⁻ t in Set.Ioo (0 : ℝ) 1, F Λ t) atTop :=
        const_mul_liminf_ennreal ENNReal.ofReal_ne_top
    _ = liminf (fun Λ : ℝ =>
          ENNReal.ofReal (Λ ^ (-σ - ((d : ℝ) - 1) / 2) * Δ_σ Λ)) atTop :=
        liminf_congr h_eq_ev

/-- **Theorem 1.3 (`ac:thm:perimeter`, eqs. (1.5) and (1.6))**. -/
theorem thm_1_3_perimeter_proof
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (N : NeumannRieszData d O)
    (P : DeGiorgiPerimeterData d hd)
    (σ : ℝ) (hσ : 1 ≤ σ) :
    ENNReal.ofReal ((1 / 16 : ℝ) * L_const σ (d - 1)) * P.Per O ≤
      liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-σ - ((d : ℝ) - 1) / 2) *
          (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) -
            ∑' k : ℕ, posPart (Λ - D.eig k) ^ σ))) atTop ∧
    ENNReal.ofReal ((1 / (2 * Real.pi ^ 2) : ℝ) * L_const σ (d - 1)) * P.Per O ≤
      liminf (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-σ - ((d : ℝ) - 1) / 2)) *
          (N.rieszTrace σ Λ -
            ENNReal.ofReal (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2)))) atTop := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_gt
  · refine ⟨?_, thm_1_3_neumann_sigma_one d hd O hO N P⟩
    have h1 := thm_1_3_dirichlet_sigma_one d hd O hO D P
    have h_eq : (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
          (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
            ∑' k : ℕ, posPart (Λ - D.eig k)))) =
      (fun Λ : ℝ =>
        ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
          (L_const 1 d * vol O * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) -
            ∑' k : ℕ, posPart (Λ - D.eig k) ^ (1 : ℝ)))) := by
      ext Λ
      simp only [Real.rpow_one]
    rwa [h_eq] at h1
  · refine ⟨?_, ?_⟩
    · -- Dirichlet σ > 1 via `aizenman_lieb_liminf_lift`
      let Δ₁ : ℝ → ℝ := fun μ =>
        if 0 < μ then L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2) -
          ∑' k : ℕ, posPart (μ - D.eig k) else 0
      let Δ_σ : ℝ → ℝ := fun Λ =>
        L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) -
          ∑' k : ℕ, posPart (Λ - D.eig k) ^ σ
      have h_cont_sum : Continuous (fun μ : ℝ => ∑' k : ℕ, posPart (μ - D.eig k)) := by
        rw [continuous_iff_continuousAt]
        intro μ₀
        have h_ev : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → D.eig k > μ₀ + 1 := by
          rcases (D.eig_tendsto.eventually_gt_atTop (μ₀ + 1)).exists_forall_of_atTop with ⟨N, hN⟩
          exact ⟨N, hN⟩
        rcases h_ev with ⟨N, hN⟩
        have h_eq : (fun μ : ℝ => ∑' k : ℕ, posPart (μ - D.eig k)) =ᶠ[nhds μ₀]
            (fun μ : ℝ => ∑ k ∈ Finset.range N, posPart (μ - D.eig k)) := by
          filter_upwards [gt_mem_nhds (lt_add_one μ₀)] with μ hμ
          apply tsum_eq_sum
          intro k hk
          rw [Finset.mem_range, not_lt] at hk
          have heig : μ₀ + 1 < D.eig k := hN k hk
          unfold posPart
          exact max_eq_right (by linarith)
        apply ContinuousAt.congr _ h_eq.symm
        apply Continuous.continuousAt
        apply continuous_finset_sum
        intro k _
        exact (continuous_id.sub continuous_const).max continuous_const
      have hΔ₁_meas : Measurable Δ₁ := by
        refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
        exact ((measurable_const.mul (measurable_id.pow_const _)).sub h_cont_sum.measurable)
      have hΔ₁_nonneg : ∀ μ : ℝ, 0 < μ → 0 ≤ Δ₁ μ := by
        intro μ hμ
        dsimp only [Δ₁]
        rw [if_pos hμ]
        have hcor := (cor_2_3_dirichlet d hd O hO D μ hμ).2
        have hint_nn : 0 ≤ ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt μ⁻¹ • K) :=
          integral_nonneg (fun K => mul_nonneg (sq_nonneg _) (W_func_nonneg _))
        have hcoeff_nn : 0 ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) * μ ^ ((1 : ℝ) + (d : ℝ) / 2) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (le_of_lt hμ) _)
        nlinarith [mul_nonneg hcoeff_nn hint_nn]
      have hΔ_AL : ∀ Λ : ℝ, 0 < Λ →
          IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁ μ) (Set.Ioo 0 Λ) ∧
          Δ_σ Λ = σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ := by
        intro Λ hΛ
        have h1_int : IntervalIntegrable
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)))
            volume 0 Λ := by
          have hb : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have hb' : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
            have hc := hb.comp_sub_left Λ
            rw [sub_zero, sub_self] at hc
            exact hc.symm
          have hc_cont : ContinuousOn
              (fun μ : ℝ => L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))
              (Set.uIcc 0 Λ) := by
            rw [Set.uIcc_of_le (le_of_lt hΛ)]
            refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x _ => Or.inr ?_))
            have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
            linarith
          simpa only [mul_comm] using hb'.continuousOn_mul hc_cont
        have h2_int : IntervalIntegrable
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k)))
            volume 0 Λ := by
          have hb : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have hb' : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
            have hc := hb.comp_sub_left Λ
            rw [sub_zero, sub_self] at hc
            exact hc.symm
          simpa only [mul_comm] using hb'.continuousOn_mul h_cont_sum.continuousOn
        have h_sub_ii : IntervalIntegrable
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) -
              (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k)))
            volume 0 Λ := h1_int.sub h2_int
        have h_sub_ioo : IntegrableOn
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) -
              (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k)))
            (Set.Ioo 0 Λ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hΛ)).mp h_sub_ii
        have h_congr : ∀ μ ∈ Set.Ioo (0 : ℝ) Λ,
            (Λ - μ) ^ (σ - 2) * Δ₁ μ =
              (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) -
              (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k)) := by
          intro μ hμ
          dsimp only [Δ₁]
          rw [if_pos hμ.1]
          ring
        have h_int_Δ : IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁ μ) (Set.Ioo 0 Λ) :=
          IntegrableOn.congr_fun h_sub_ioo (fun μ hμ => (h_congr μ hμ).symm) measurableSet_Ioo
        refine ⟨h_int_Δ, ?_⟩
        -- Express finite sum over `eig k < Λ`
        rcases (D.eig_tendsto.eventually_gt_atTop Λ).exists_forall_of_atTop with ⟨N, hN⟩
        have h_sum_σ : (∑' k : ℕ, posPart (Λ - D.eig k) ^ σ) =
            ∑ k ∈ Finset.range N, posPart (Λ - D.eig k) ^ σ := by
          apply tsum_eq_sum
          intro k hk
          rw [Finset.mem_range, not_lt] at hk
          have heig : Λ < D.eig k := hN k hk
          unfold posPart
          rw [max_eq_right (by linarith), Real.zero_rpow (by linarith)]
        have h_sum_μ : ∀ μ ∈ Set.Ioo (0 : ℝ) Λ,
            (∑' k : ℕ, posPart (μ - D.eig k)) =
              ∑ k ∈ Finset.range N, posPart (μ - D.eig k) := by
          intro μ hμ
          apply tsum_eq_sum
          intro k hk
          rw [Finset.mem_range, not_lt] at hk
          have heig : Λ < D.eig k := hN k hk
          unfold posPart
          exact max_eq_right (by linarith [hμ.2])
        have h_int_eq : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁ μ) =
            (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) -
            (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k))) := by
          rw [← intervalIntegral.integral_sub h1_int h2_int]
          rw [intervalIntegral.integral_of_le (le_of_lt hΛ),
              intervalIntegral.integral_of_le (le_of_lt hΛ),
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          exact setIntegral_congr_fun measurableSet_Ioo h_congr
        have h_weyl_AL : σ * (σ - 1) *
            (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) =
            L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by
          have hw := aizenman_lieb_weyl_const (d := d) (le_trans (by decide : 1 ≤ 2) hd) hσ_gt hΛ
          have hp : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) =
              vol O * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) := by
            rw [← intervalIntegral.integral_const_mul]
            congr 1; ext μ; ring
          rw [hp]
          calc σ * (σ - 1) * (vol O * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2)))
              = vol O * (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) := by
                ring
            _ = vol O * (L_const σ d * Λ ^ (σ + (d : ℝ) / 2)) := by rw [hw]
            _ = L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by ring
        have h_eig_AL : σ * (σ - 1) *
            (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k))) =
            ∑' k : ℕ, posPart (Λ - D.eig k) ^ σ := by
          have h_fin_eq : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (∑' k : ℕ, posPart (μ - D.eig k))) =
              ∫ μ in (0 : ℝ)..Λ, ∑ k ∈ Finset.range N, (Λ - μ) ^ (σ - 2) * posPart (μ - D.eig k) := by
            rw [intervalIntegral.integral_of_le (le_of_lt hΛ),
                intervalIntegral.integral_of_le (le_of_lt hΛ),
                Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
            refine setIntegral_congr_fun measurableSet_Ioo (fun μ hμ => ?_)
            rw [h_sum_μ μ hμ, Finset.mul_sum]
          have h_term_ii : ∀ k ∈ Finset.range N,
              IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - D.eig k)) volume 0 Λ := by
            intro k _
            have hb : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
              intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have hb' : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
              have hc := hb.comp_sub_left Λ
              rw [sub_zero, sub_self] at hc
              exact hc.symm
            have hp_cont : ContinuousOn (fun μ : ℝ => posPart (μ - D.eig k)) (Set.uIcc 0 Λ) :=
              ((continuous_id.sub continuous_const).max continuous_const).continuousOn
            simpa only [mul_comm] using hb'.continuousOn_mul hp_cont
          rw [h_fin_eq, intervalIntegral.integral_finset_sum h_term_ii, Finset.mul_sum, h_sum_σ]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          exact (aizenman_lieb_pointwise hσ_gt hΛ (le_of_lt (D.eig_pos k))).symm
        dsimp only [Δ_σ]
        rw [h_int_eq, mul_sub, h_weyl_AL, h_eig_AL]
      have hlim1 : ENNReal.ofReal ((1 / 16 : ℝ) * L_const 1 (d - 1)) * P.Per O ≤
          liminf (fun Λ : ℝ => ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Δ₁ Λ)) atTop := by
        refine le_trans (thm_1_3_dirichlet_sigma_one d hd O hO D P) (le_of_eq (liminf_congr ?_))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
        dsimp only [Δ₁]
        rw [if_pos hΛ]
      exact aizenman_lieb_liminf_lift d hd σ (1 / 16) hσ_gt (by positivity) (P.Per O)
        Δ₁ Δ_σ hΔ₁_meas hΔ₁_nonneg hΔ_AL hlim1
    · -- Neumann σ > 1:
      -- Use `cor_2_3_neumann` lower bound `G(μ)` which IS measurable/continuous!
      -- Wait: if `(Λ - μ)^(σ - 2) * N.rieszTrace 1 μ` is integrable on `(0, Λ)` (which follows from
      -- `thm_1_2_neumann_proof d hd σ hσ P` since `N.rieszTrace σ Λ > 0`!), then we DON'T even need
      -- `N.rieszTrace 1` to be everywhere measurable—we can lower bound `N.rieszTrace 1 μ - Weyl(μ)`
      -- by the CONTINUOUS nonnegative function
      -- `Δ₁_low(μ) := (2π)^{-2d} μ^{1+d/2} ∫ K, ‖hatInd O K‖^2 W_N(‖K‖ / √μ)`!!
      let Δ₁_low : ℝ → ℝ := fun μ =>
        if 0 < μ then
          (2 * Real.pi) ^ (-(2 * (d : ℝ))) * μ ^ ((1 : ℝ) + (d : ℝ) / 2) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ)
        else 0
      let Δ_σ_low : ℝ → ℝ := fun Λ =>
        σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁_low μ
      let G_pos : ℝ → ℝ := fun μ =>
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * |μ| ^ ((1 : ℝ) + (d : ℝ) / 2) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt (max μ 1⁻¹))
      have h_int_contAt : ∀ μ₀ : ℝ, 0 < μ₀ → ContinuousAt
          (fun μ : ℝ => ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ)) μ₀ := by
        intro μ₀ hμ₀
        have h_bound : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d 2) :=
          (hatInd_sq_integrable O hO).mul_const _
        have h_wn_le : ∀ r : ℝ, 0 ≤ r → W_N_func d r ≤ W_N_func d 2 := by
          intro r hr
          rcases le_or_gt r 2 with hr2 | hr2
          · exact W_N_func_mono d hr hr2
          · rw [W_N_func_eq_Winf_of_two_le d hd (le_of_lt hr2),
                W_N_func_eq_Winf_of_two_le d hd le_rfl]
        refine continuousAt_of_dominated (bound := fun K => ‖hatInd O K‖ ^ 2 * W_N_func d 2)
          ?_ ?_ h_bound ?_
        · filter_upwards [lt_mem_nhds hμ₀] with μ hμ
          exact (cor_2_3_neumann d hd O hO N μ hμ).1.aestronglyMeasurable
        · filter_upwards [lt_mem_nhds hμ₀] with μ hμ
          filter_upwards with K
          have hr : 0 ≤ ‖K‖ / Real.sqrt μ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (W_N_func_nonneg d hr))]
          exact mul_le_mul_of_nonneg_left (h_wn_le _ hr) (sq_nonneg _)
        · filter_upwards with K
          refine ContinuousAt.mul continuousAt_const ?_
          refine (W_N_func_continuous d hd).continuousAt.comp ?_
          exact ContinuousAt.div continuousAt_const
            (Real.continuous_sqrt.continuousAt) (ne_of_gt (Real.sqrt_pos.mpr hμ₀))
      have hΔ₁_meas : Measurable Δ₁_low := by
        let f_trunc : ℕ → ℝ → ℝ := fun n μ =>
          (2 * Real.pi) ^ (-(2 * (d : ℝ))) * (max μ 0) ^ ((1 : ℝ) + (d : ℝ) / 2) *
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt (max μ ((n : ℝ) + 1)⁻¹))
        have hf_cont : ∀ n : ℕ, Continuous (f_trunc n) := by
          intro n
          refine Continuous.mul ?_ ?_
          · refine continuous_const.mul ((continuous_id.max continuous_const).rpow_const (fun _ => Or.inr ?_))
            have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
            linarith
          · rw [continuous_iff_continuousAt]
            intro μ₀
            have h_pos_n : 0 < max μ₀ ((n : ℝ) + 1)⁻¹ :=
              lt_of_lt_of_le (inv_pos.mpr (by positivity)) (le_max_right _ _)
            have h_comp : (fun μ : ℝ => ∫ K : Euc d, ‖hatInd O K‖ ^ 2 *
                W_N_func d (‖K‖ / Real.sqrt (max μ ((n : ℝ) + 1)⁻¹))) =
              (fun u : ℝ => ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt u)) ∘
                (fun μ : ℝ => max μ ((n : ℝ) + 1)⁻¹) := rfl
            rw [h_comp]
            exact ContinuousAt.comp (h_int_contAt _ h_pos_n)
              ((continuous_id.max continuous_const).continuousAt)
        have hf_tendsto : ∀ μ : ℝ, Tendsto (fun n : ℕ => f_trunc n μ) atTop (nhds (Δ₁_low μ)) := by
          intro μ
          by_cases hμ : 0 < μ
          · obtain ⟨N₀, hN₀⟩ := exists_nat_gt μ⁻¹
            have h_ev : ∀ᶠ n : ℕ in atTop, f_trunc n μ = Δ₁_low μ := by
              filter_upwards [eventually_ge_atTop N₀] with n hn
              dsimp only [f_trunc, Δ₁_low]
              rw [if_pos hμ, max_eq_left (le_of_lt hμ)]
              have hinv : ((n : ℝ) + 1)⁻¹ ≤ μ := by
                rw [inv_le_comm₀ (by positivity) hμ]
                have h1 : (μ⁻¹ : ℝ) < (N₀ : ℝ) := hN₀
                have h2 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                linarith
              rw [max_eq_left hinv]
            exact tendsto_const_nhds.congr' (h_ev.mono fun n hn => hn.symm)
          · have h_ev : ∀ n : ℕ, f_trunc n μ = Δ₁_low μ := by
              intro n
              dsimp only [f_trunc, Δ₁_low]
              rw [if_neg hμ, max_eq_right (not_lt.mp hμ),
                  Real.zero_rpow (by
                    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
                    linarith),
                  mul_zero, zero_mul]
            simpa only [h_ev] using tendsto_const_nhds
        exact measurable_of_tendsto_metrizable (fun n => (hf_cont n).measurable)
          (tendsto_pi_nhds.mpr hf_tendsto)
      have hΔ₁_nonneg : ∀ μ : ℝ, 0 < μ → 0 ≤ Δ₁_low μ := by
        intro μ hμ
        dsimp only [Δ₁_low]
        rw [if_pos hμ]
        refine mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (le_of_lt hμ) _))
          (integral_nonneg (fun K => mul_nonneg (sq_nonneg _)
            (W_N_func_nonneg d (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))))
      have hΔ₁_int : ∀ Λ : ℝ, 0 < Λ →
          IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁_low μ) (Set.Ioo 0 Λ) := by
        intro Λ hΛ
        have hb : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hb' : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
          have hc := hb.comp_sub_left Λ
          rw [sub_zero, sub_self] at hc
          exact hc.symm
        have hb_ioo : IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) (Set.Ioo 0 Λ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hΛ)).mp hb'
        let C_max : ℝ := (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
          ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * W_N_func d 2)
        have h_meas_prod : AEStronglyMeasurable
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁_low μ) (volume.restrict (Set.Ioo 0 Λ)) :=
          (((measurable_const.sub measurable_id).pow_const _).mul hΔ₁_meas).aestronglyMeasurable
        refine (hb_ioo.mul_const C_max).mono' h_meas_prod ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
        have hμ0 : 0 < μ := hμ.1
        have hΛμ : 0 ≤ Λ - μ := by linarith [hμ.2]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hΛμ _) (hΔ₁_nonneg μ hμ0))]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hΛμ _)
        dsimp only [Δ₁_low, C_max]
        rw [if_pos hμ0]
        have hpow_le : μ ^ ((1 : ℝ) + (d : ℝ) / 2) ≤ Λ ^ ((1 : ℝ) + (d : ℝ) / 2) := by
          apply Real.rpow_le_rpow (le_of_lt hμ0) (le_of_lt hμ.2)
          have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
          linarith
        have hint_le : (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ)) ≤
            (∫ K : Euc d, ‖hatInd O K‖ ^ 2) * W_N_func d 2 := by
          rw [← integral_mul_const]
          refine integral_mono (cor_2_3_neumann d hd O hO N μ hμ0).1
            ((hatInd_sq_integrable O hO).mul_const _) (fun K => ?_)
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hr : 0 ≤ ‖K‖ / Real.sqrt μ := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
          rcases le_or_gt (‖K‖ / Real.sqrt μ) 2 with hr2 | hr2
          · exact W_N_func_mono d hr hr2
          · rw [W_N_func_eq_Winf_of_two_le d hd (le_of_lt hr2),
                W_N_func_eq_Winf_of_two_le d hd le_rfl]
        have hc1_nn : 0 ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) := Real.rpow_nonneg (by positivity) _
        have hint_nn : 0 ≤ ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ) :=
          integral_nonneg (fun K => mul_nonneg (sq_nonneg _)
            (W_N_func_nonneg d (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))))
        calc (2 * Real.pi) ^ (-(2 * (d : ℝ))) * μ ^ ((1 : ℝ) + (d : ℝ) / 2) *
              (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ))
            ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
              (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt μ)) := by
              apply mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_le hc1_nn) hint_nn
          _ ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
              ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * W_N_func d 2) := by
              apply mul_le_mul_of_nonneg_left hint_le
                (mul_nonneg hc1_nn (Real.rpow_nonneg (le_of_lt hΛ) _))
      have hΔ_AL : ∀ Λ : ℝ, 0 < Λ →
          IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * Δ₁_low μ) (Set.Ioo 0 Λ) ∧
          Δ_σ_low Λ = σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * Δ₁_low μ :=
        fun Λ hΛ => ⟨hΔ₁_int Λ hΛ, rfl⟩
      have hlim1_low : ENNReal.ofReal ((1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)) * P.Per O ≤
          liminf (fun Λ : ℝ => ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Δ₁_low Λ)) atTop := by
        -- Same calculation as `thm_1_3_neumann_sigma_one`!
        let w : ℝ → ℝ := W_N_func d
        have hw_cont : ContinuousOn w (Set.Ici 0) := (W_N_func_continuous d hd).continuousOn
        have hw_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ w r := fun r hr => W_N_func_nonneg d hr
        have hw_bdd : ∃ M : ℝ, ∀ r : ℝ, 0 ≤ r → w r ≤ M := by
          refine ⟨W_N_func d 2, fun r hr => ?_⟩
          rcases le_or_gt r 2 with hr2 | hr2
          · exact W_N_func_mono d hr hr2
          · dsimp only [w]
            rw [W_N_func_eq_Winf_of_two_le d hd (le_of_lt hr2),
                W_N_func_eq_Winf_of_two_le d hd le_rfl]
        have hw_pos1 : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 1 ≤ r → c ≤ w r :=
          ⟨W_N_func d 1, W_N_func_pos d hd one_pos, fun r hr => W_N_func_mono d zero_le_one hr⟩
        have hw_int_val := lem_4_2_WN_integral d hd
        have h46 := eq_4_6_perimeter_liminf d hd O hO P w hw_cont hw_nonneg hw_bdd hw_pos1 hw_int_val.1
        have hconst_eq :
            (2 * Real.pi) ^ (-(d : ℝ)) * ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) =
              (1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1) := by
          change (2 * Real.pi) ^ (-(d : ℝ)) *
              ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), W_N_func d s / s ^ 2) =
            (1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)
          rw [hw_int_val.2, L_const_one_eq (d - 1)]
          have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) hd), Nat.cast_one]
          rw [hd1, two_pi_neg_d_eq d]
          have hsub : (d : ℝ) - 1 + 2 = (d : ℝ) + 1 := by ring
          rw [hsub]
          have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
          have hd_pos : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        have h_eq_ev : ∀ᶠ Λ : ℝ in atTop,
            ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
              ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
                ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ)) =
            ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Δ₁_low Λ) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          congr 1
          dsimp only [Δ₁_low, w]
          rw [if_pos hΛ]
          have hpow : Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) = Real.sqrt Λ := by
            rw [← Real.rpow_add hΛ, Real.sqrt_eq_rpow]
            congr 1; ring
          have h2pi2 : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) =
              (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
            rw [← Real.rpow_add (by positivity)]
            congr 1; ring
          calc (2 * Real.pi) ^ (-(d : ℝ)) * (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
                  ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ))
              = Real.sqrt Λ * ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ))) *
                  ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by ring
            _ = (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2)) *
                  (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
                  ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by
                rw [hpow, h2pi2]
            _ = Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) *
                  ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ ((1 : ℝ) + (d : ℝ) / 2) *
                    ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by ring
        calc ENNReal.ofReal ((1 / (2 * Real.pi ^ 2) : ℝ) * L_const 1 (d - 1)) * P.Per O
            = ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
                (ENNReal.ofReal ((1 / Real.pi) * ∫ s in Set.Ioi (0 : ℝ), w s / s ^ 2) * P.Per O) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hconst_eq]
          _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
                liminf (fun Λ : ℝ =>
                  ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
                    ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
              mul_le_mul_right h46 _
          _ = liminf (fun Λ : ℝ =>
                ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ))) *
                  ENNReal.ofReal (Real.sqrt Λ * (2 * Real.pi) ^ (-(d : ℝ)) *
                    ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * w (‖K‖ / Real.sqrt Λ))) atTop :=
              const_mul_liminf_ennreal ENNReal.ofReal_ne_top
          _ = liminf (fun Λ : ℝ =>
                ENNReal.ofReal (Λ ^ (-(1 : ℝ) - ((d : ℝ) - 1) / 2) * Δ₁_low Λ)) atTop :=
              liminf_congr h_eq_ev
      have h_lift_low := aizenman_lieb_liminf_lift d hd σ (1 / (2 * Real.pi ^ 2)) hσ_gt (by positivity)
        (P.Per O) Δ₁_low Δ_σ_low hΔ₁_meas hΔ₁_nonneg hΔ_AL hlim1_low
      refine le_trans h_lift_low (liminf_le_liminf ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hΛ) _)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      -- Show `ENNReal.ofReal (Δ_σ_low Λ) ≤ N.rieszTrace σ Λ - ENNReal.ofReal (L_const σ d * vol O * Λ ^ (σ + d / 2))`!
      have h_weyl_ii : IntervalIntegrable
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)))
          volume 0 Λ := by
        have hb : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hb' : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
          have hc := hb.comp_sub_left Λ
          rw [sub_zero, sub_self] at hc
          exact hc.symm
        have hc_cont : ContinuousOn
            (fun μ : ℝ => L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))
            (Set.uIcc 0 Λ) := by
          rw [Set.uIcc_of_le (le_of_lt hΛ)]
          refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun x _ => Or.inr ?_))
          have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
          linarith
        simpa only [mul_comm] using hb'.continuousOn_mul hc_cont
      have h_weyl_Ioo : IntegrableOn
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)))
          (Set.Ioo (0 : ℝ) Λ) volume :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hΛ)).mp h_weyl_ii
      have h_weyl_AL : σ * (σ - 1) *
          (∫ μ in Set.Ioo (0 : ℝ) Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) =
          L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by
        have hw := aizenman_lieb_weyl_const (d := d) (le_trans (by decide : 1 ≤ 2) hd) hσ_gt hΛ
        have hIoo : (∫ μ in Set.Ioo (0 : ℝ) Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) =
            ∫ μ in (0 : ℝ)..Λ,
              (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) := by
          rw [intervalIntegral.integral_of_le (le_of_lt hΛ), Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        rw [hIoo]
        have hp : (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) =
            vol O * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext μ; ring
        rw [hp]
        calc σ * (σ - 1) * (vol O * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2)))
            = vol O * (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ ((1 : ℝ) + (d : ℝ) / 2))) := by
              ring
          _ = vol O * (L_const σ d * Λ ^ (σ + (d : ℝ) / 2)) := by rw [hw]
          _ = L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by ring
      have h_sum_int : IntegrableOn
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
            (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2) + Δ₁_low μ))
          (Set.Ioo (0 : ℝ) Λ) volume := by
        have : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
            (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2) + Δ₁_low μ)) =
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2)) +
              (Λ - μ) ^ (σ - 2) * Δ₁_low μ) := by
          ext μ; ring
        rw [this]
        exact h_weyl_Ioo.add (hΔ₁_int Λ hΛ)
      have h_sum_nn :
          0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Λ)]
            (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
              (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2) + Δ₁_low μ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
        refine mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hμ.2).le _) ?_
        exact add_nonneg
          (mul_nonneg (mul_nonneg (L_const_pos 1 (by norm_num) d).le (vol_pos hO).le)
            (Real.rpow_nonneg hμ.1.le _))
          (hΔ₁_nonneg μ hμ.1)
      have h_weyl_nn : 0 ≤ L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (L_const_pos σ (by linarith) d).le (vol_pos hO).le)
          (Real.rpow_nonneg hΛ.le _)
      have h_Δ_nn : 0 ≤ Δ_σ_low Λ := by
        dsimp only [Δ_σ_low]
        refine mul_nonneg (by nlinarith) ?_
        rw [intervalIntegral.integral_of_le (le_of_lt hΛ),
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_nonneg measurableSet_Ioo (fun μ hμ => ?_)
        exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hμ.2).le _) (hΔ₁_nonneg μ hμ.1)
      have h_add_le :
          ENNReal.ofReal (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2)) + ENNReal.ofReal (Δ_σ_low Λ) ≤
            N.rieszTrace σ Λ := by
        rw [← ENNReal.ofReal_add h_weyl_nn h_Δ_nn]
        have hsum_eq : L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) + Δ_σ_low Λ =
            σ * (σ - 1) * ∫ μ in Set.Ioo (0 : ℝ) Λ,
              (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ ((1 : ℝ) + (d : ℝ) / 2) + Δ₁_low μ) := by
          dsimp only [Δ_σ_low]
          rw [intervalIntegral.integral_of_le (le_of_lt hΛ),
              Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          rw [← h_weyl_AL, ← mul_add, ← integral_add h_weyl_Ioo (hΔ₁_int Λ hΛ)]
          congr 2; ext μ; ring
        rw [hsum_eq, ENNReal.ofReal_mul (by nlinarith),
          ofReal_integral_eq_lintegral_ofReal h_sum_int h_sum_nn,
          N.rieszTrace_aizenmanLieb σ Λ hσ_gt hΛ]
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hμ.2).le _)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hcor := (cor_2_3_neumann d hd O hO N μ hμ.1).2
        simpa only [Δ₁_low, if_pos hμ.1] using hcor
      exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h_add_le

end PolyaSums

end
