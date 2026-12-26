-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.FuncW
public import PolyaSums.Proofs.BesselBall
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Section 2.2 & Section 4.1: Dirichlet Pair Inequality and Theorem 1.1

Proves:
- **Proposition 2.1**: finite-rank `0 ≤ γ ≤ 1` pair inequality (eq. (2.4)), proved internally for spectral projections
- **Corollary 2.3 (Dirichlet, eq. (2.10))** (`cor_2_3_dirichlet`):
  `∑_k (Λ - λ_k)_+ ≤ L_{1,d} |O| Λ^{1+d/2} - (2π)^{-2d} Λ^{1+d/2} ∫ |hatInd O K|² W(K/√Λ) dK`
- **Theorem 1.1** (`thm_1_1_dirichlet_proof`): full Dirichlet Riesz-mean bound for all `σ ≥ 1`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ## Elementary complex, plane-wave, and Plancherel helper lemmas -/

private lemma complex_star_mul_self (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star z * z = ((z.re * z.re + z.im * z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have h2 : 0 ≤ z.re * z.re + z.im * z.im :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h3 : ‖star z * z‖ = z.re * z.re + z.im * z.im := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg h2]
  have h4 : ‖star z * z‖ = ‖z‖ ^ 2 := by
    rw [norm_mul, norm_star, sq]
  rw [h1, ← h3, h4]

private lemma integral_ofReal_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa using Complex.ofRealCLM.integral_comp_comm hf

private lemma norm_exp_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma norm_exp_neg_I_mul_ofReal (r : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  have h : -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I (-r)

private lemma star_exp_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma star_exp_neg_I_mul_ofReal (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  change starRingEnd ℂ (Complex.exp (-Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

private lemma star_planeWave {d : ℕ} (O : Set (Euc d)) (p x : Euc d) :
    star (planeWave O p x) =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
        Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) *
        O.indicator (fun _ => (1 : ℂ)) x := by
  unfold planeWave
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  have h1 : starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ p x : ℂ))) =
      Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) :=
    star_exp_I_mul_ofReal (inner ℝ p x)
  have h2 : starRingEnd ℂ (O.indicator (fun _ => (1 : ℂ)) x) =
      O.indicator (fun _ => (1 : ℂ)) x := by
    by_cases hx : x ∈ O <;> simp [Set.indicator_apply, hx]
  rw [h1, h2]
  ring

private lemma norm_planeWave_le {d : ℕ} (O : Set (Euc d)) (p x : Euc d) :
    ‖planeWave O p x‖ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
  unfold planeWave
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    norm_exp_I_mul_ofReal, mul_one]
  by_cases hx : x ∈ O
  · simp [Set.indicator_apply, hx]
  · simp [Set.indicator_apply, hx]; positivity

private lemma indicator_one_memLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    MemLp (O.indicator (fun _ => (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 hO.1.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr hO.2.2.ne)

private lemma planeWave_memLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p : Euc d) :
    MemLp (planeWave O p) 2 volume := by
  have h_ind : MemLp (O.indicator (fun _ => (1 : ℂ))) 2 volume := indicator_one_memLp hO
  have h_bound : MemLp (fun x : Euc d => (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      O.indicator (fun _ => (1 : ℂ)) x) 2 volume :=
    h_ind.const_mul _
  have h_meas : AEStronglyMeasurable (planeWave O p) volume := by
    unfold planeWave
    have hc : Continuous (fun x : Euc d =>
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (inner ℝ p x : ℂ))) :=
      continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id))))
    exact hc.aestronglyMeasurable.mul h_ind.aestronglyMeasurable
  refine h_bound.mono h_meas (ae_of_all _ fun x => ?_)
  unfold planeWave
  rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one, norm_mul]

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => star (f x)) 2 μ :=
  hf.mono (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp)

private lemma integrable_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

private lemma integrable_const_mul_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c : ℂ) {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => c * (f x * g x)) μ :=
  (integrable_mul_of_memLp hf hg).const_mul c

private lemma integrable_of_memLp_two_support {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {g : Euc d → ℂ} (hg : MemLp g 2 volume) (hsupp : ∀ x, x ∉ O → g x = 0) :
    Integrable g volume := by
  haveI : IsFiniteMeasure (volume.restrict O) := ⟨by simp [hO.2.2]⟩
  have hg_res : MemLp g 2 (volume.restrict O) := hg.restrict O
  have hg_one : MemLp g 1 (volume.restrict O) := hg_res.mono_exponent (by norm_num)
  have hg_on : IntegrableOn g O volume := memLp_one_iff_integrable.mp hg_one
  have hind : O.indicator g = g := by
    ext x
    by_cases hx : x ∈ O <;> simp [Set.indicator_apply, hx, hsupp]
  rw [← hind]
  exact (integrable_indicator_iff hO.1.measurableSet).mpr hg_on

private lemma continuous_hatInd {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    Continuous (hatInd O) := by
  haveI : IsFiniteMeasure (volume.restrict O) := ⟨by simp [hO.2.2]⟩
  unfold hatInd
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : Euc d => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro K
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))).aestronglyMeasurable
  · intro K
    exact ae_of_all _ fun x => by rw [norm_exp_neg_I_mul_ofReal]
  · exact integrable_const (1 : ℝ)
  · exact ae_of_all _ fun x =>
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

private lemma hatInd_neg {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (K : Euc d) :
    hatInd O (-K) = star (hatInd O K) := by
  haveI : IsFiniteMeasure (volume.restrict O) := ⟨by simp [hO.2.2]⟩
  have hint : IntegrableOn (fun x : Euc d => Complex.exp (-Complex.I * (inner ℝ K x : ℂ)))
      O volume := by
    have hc : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_exp_neg_I_mul_ofReal]
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  unfold hatInd
  change _ = Complex.conjCLE.toContinuousLinearMap _
  rw [← hconj]
  congr 1; ext x
  change Complex.exp (-Complex.I * (inner ℝ (-K) x : ℂ)) =
    star (Complex.exp (-Complex.I * (inner ℝ K x : ℂ)))
  rw [star_exp_neg_I_mul_ofReal, inner_neg_left]
  congr 1; push_cast; ring

private lemma norm_hatInd_neg {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (K : Euc d) :
    ‖hatInd O (-K)‖ = ‖hatInd O K‖ := by
  rw [hatInd_neg hO, norm_star]

private lemma star_overlapP {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p q : Euc d) :
    star (overlapP O p q) = overlapP O q p := by
  unfold overlapP
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [mul_comm]
  congr 1
  change star (hatInd O (p - q)) = hatInd O (q - p)
  rw [← hatInd_neg hO, neg_sub]

private lemma overlapP_self_re {d : ℕ} (O : Set (Euc d)) (p : Euc d) :
    (overlapP O p p).re = (2 * Real.pi) ^ (-(d : ℝ)) * vol O := by
  have hhat : hatInd O (p - p) = ((vol O : ℝ) : ℂ) := by
    unfold hatInd vol
    simp [sub_self, setIntegral_const, Measure.real_def]
  unfold overlapP
  rw [hhat, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integral_star_planeWave_mul_planeWave {d : ℕ} {O : Set (Euc d)}
    (hO : IsFiniteVolOpen O) (p q : Euc d) :
    (∫ x : Euc d, star (planeWave O p x) * planeWave O q x) = overlapP O p q := by
  have hpow : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have heq : (fun x : Euc d => star (planeWave O p x) * planeWave O q x) =
      fun x => (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        O.indicator (fun x => Complex.exp (-Complex.I * (inner ℝ (p - q) x : ℂ))) x := by
    ext x
    rw [star_planeWave]
    unfold planeWave
    by_cases hx : x ∈ O
    · simp only [Set.indicator_of_mem hx, mul_one]
      calc
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (inner ℝ q x : ℂ)))
          = ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) *
              Complex.exp (Complex.I * (inner ℝ q x : ℂ))) := by ring
        _ = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (inner ℝ (p - q) x : ℂ)) := by
          rw [hpow, ← Complex.exp_add, inner_sub_left]
          congr 2; push_cast; ring
    · simp [Set.indicator_apply, hx]
  rw [heq, integral_const_mul, integral_indicator hO.1.measurableSet]
  rfl

private lemma continuous_planeWave_transform {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {g : Euc d → ℂ} (hg : MemLp g 2 volume) (hsupp : ∀ x, x ∉ O → g x = 0) :
    Continuous (fun p : Euc d => ∫ x : Euc d, star (planeWave O p x) * g x) := by
  have hg_int : Integrable g volume := integrable_of_memLp_two_support hO hg hsupp
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x : Euc d => (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖g x‖) ?_ ?_ ?_ ?_
  · intro p
    exact (memLp_star (planeWave_memLp hO p)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro p
    refine ae_of_all _ fun x => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (norm_planeWave_le O p x) (norm_nonneg _)
  · exact hg_int.norm.const_mul _
  · refine ae_of_all _ fun x => ?_
    simp_rw [star_planeWave]
    exact ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))).mul
      continuous_const).mul continuous_const

private lemma complex_inner_eq (x y : ℂ) : inner ℂ x y = star x * y := by
  rw [RCLike.inner_apply, Complex.star_def]
  ring

private lemma L2_inner_eq_integral {d : ℕ} (u v : Lp (α := Euc d) ℂ 2) :
    inner ℂ u v = ∫ x : Euc d, star (u x) * v x := by
  change (∫ x : Euc d, inner ℂ (u x) (v x)) = _
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact complex_inner_eq (u x) (v x)

private lemma fourier_apply_eq {d : ℕ} (f : Euc d → ℂ) (w : Euc d) :
    FourierTransform.fourier f w =
      ∫ x : Euc d, Complex.exp (↑(-2 * Real.pi * inner ℝ x w) * Complex.I) * f x := by
  change VectorFourier.fourierIntegral Real.fourierChar volume _ f w = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [smul_eq_mul]
  first
  | rfl
  | (change Complex.exp (↑(-2 * Real.pi * inner ℝ w x) * Complex.I) * f x = _
     rw [real_inner_comm])

private def schwartz_bump_mul {d : ℕ} (R : ℝ) (b : ContDiffBump (0 : Euc d))
    (hb_out : b.rOut = R + 1) (φ : SchwartzMap (Euc d) ℂ) : SchwartzMap (Euc d) ℂ where
  toFun ξ := (b ξ : ℂ) * φ ξ
  smooth' := by
    have hb_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      first | exact b.contDiff | exact b.contDiff (by simp)
    exact (Complex.ofRealCLM.contDiff.comp hb_cd).mul φ.smooth'
  decay' k n := by
    let ψ : Euc d → ℂ := fun ξ => (b ξ : ℂ) * φ ξ
    have hb_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := by
      first | exact b.contDiff | exact b.contDiff (by simp)
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
      (Complex.ofRealCLM.contDiff.comp hb_cd).mul φ.smooth'
    have hcont : Continuous (fun x : Euc d => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n ψ x‖) := by
      refine (continuous_norm.pow k).mul ?_
      have hmn : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        first | simp | exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
      first
      | exact (hsmooth.continuous_iteratedFDeriv n hmn).norm
      | exact (hsmooth.continuous_iteratedFDeriv hmn).norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Euc d) (R + 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Euc d) (R + 1)
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))] at h1
      exact le_trans h1 (le_max_left _ _)
    · have hzero_ev : ψ =ᶠ[nhds x] (0 : Euc d → ℂ) := by
        have hopen : IsOpen (Metric.closedBall (0 : Euc d) (R + 1))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => ?_
        have hnot : y ∉ Metric.ball (0 : Euc d) b.rOut := by
          intro hmem
          rw [hb_out] at hmem
          exact hy (Metric.ball_subset_closedBall hmem)
        have hb0 : b y = 0 := by
          by_contra hne
          have hmem : y ∈ Function.support b := hne
          rw [b.support_eq] at hmem
          exact hnot hmem
        simp [ψ, hb0]
      have hderiv0 : iteratedFDeriv ℝ n ψ x = 0 := by
        rw [(hzero_ev.iteratedFDeriv ℝ n).eq_of_nhds]
        change iteratedFDeriv ℝ n (fun _ : Euc d => (0 : ℂ)) x = 0
        rcases eq_or_ne n 0 with rfl | hn
        · ext m
          simp [iteratedFDeriv_zero_apply]
        · simp [iteratedFDeriv_const_of_ne hn]
      rw [hderiv0, norm_zero, mul_zero]
      exact le_max_right _ _

private lemma fourier_fubini {d : ℕ} {g : Euc d → ℂ} (hg1 : Integrable g volume)
    (φ : SchwartzMap (Euc d) ℂ) :
    (∫ ξ : Euc d, φ ξ * FourierTransform.fourier g ξ) =
      ∫ x : Euc d, (FourierTransform.fourier φ) x * g x := by
  have hφ_int : Integrable (φ : Euc d → ℂ) volume :=
    memLp_one_iff_integrable.mp (φ.memLp 1 volume)
  let K : Euc d × Euc d → ℂ := fun p =>
    φ p.1 * (Complex.exp (↑(-2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) * g p.2)
  have h_exp_cont : Continuous (fun p : Euc d × Euc d =>
      Complex.exp (↑(-2 * Real.pi * inner ℝ p.2 p.1) * Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_snd.inner continuous_fst))).mul continuous_const)
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
    (φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      (h_exp_cont.aestronglyMeasurable.mul
        (hg1.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hK_int : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨ae_of_all _ fun ξ => ?_, ?_⟩
    · have h_meas_x : AEStronglyMeasurable (fun x : Euc d => K (ξ, x)) volume := by
        dsimp only [K]
        have h_c : Continuous (fun _ : Euc d => φ ξ) := continuous_const
        have h_exp_x : Continuous (fun x : Euc d =>
            Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_id.inner continuous_const))).mul
            continuous_const)
        exact h_c.aestronglyMeasurable.mul
          (h_exp_x.aestronglyMeasurable.mul hg1.aestronglyMeasurable)
      refine (hg1.norm.const_mul ‖φ ξ‖).mono' h_meas_x (ae_of_all _ fun x => ?_)
      dsimp only [K]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · have heq : (fun ξ : Euc d => ∫ x : Euc d, ‖K (ξ, x)‖) =
          fun ξ => ‖φ ξ‖ * ∫ x : Euc d, ‖g x‖ := by
        ext ξ
        have heq_x : (fun x : Euc d => ‖K (ξ, x)‖) = fun x => ‖φ ξ‖ * ‖g x‖ := by
          ext x
          dsimp only [K]
          rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [heq_x, integral_const_mul]
      rw [heq]
      exact hφ_int.norm.mul_const _
  have h1 : (∫ ξ : Euc d, φ ξ * FourierTransform.fourier g ξ) =
      ∫ ξ : Euc d, ∫ x : Euc d, K (ξ, x) := by
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [K]
    rw [integral_const_mul, fourier_apply_eq]
  have h2 : (∫ ξ : Euc d, ∫ x : Euc d, K (ξ, x)) = ∫ x : Euc d, ∫ ξ : Euc d, K (ξ, x) :=
    integral_integral_swap hK_int
  have h3 : (∫ x : Euc d, ∫ ξ : Euc d, K (ξ, x)) =
      ∫ x : Euc d, (FourierTransform.fourier φ) x * g x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have heq_ξ : (fun ξ : Euc d => K (ξ, x)) =
        fun ξ => (Complex.exp (↑(-2 * Real.pi * inner ℝ ξ x) * Complex.I) * φ ξ) * g x := by
      ext ξ
      dsimp only [K]
      rw [real_inner_comm x ξ]
      ring
    rw [heq_ξ, integral_mul_const, ← fourier_apply_eq (φ : Euc d → ℂ) x]
    rfl
  rw [h1, h2, h3]

private lemma continuous_L2_fourier {d : ℕ} :
    Continuous (FourierTransform.fourier : Lp (α := Euc d) ℂ 2 → Lp (α := Euc d) ℂ 2) := by
  first
  | exact Lp.instContinuousFourier.continuous_fourier
  | exact (Lp.fourierTransformₗᵢ (Euc d) ℂ).continuous

private lemma schwartz_toLp_ae_eq {d : ℕ} (η : SchwartzMap (Euc d) ℂ) :
    ((η.toLp 2 volume : Lp (α := Euc d) ℂ 2) : Euc d → ℂ) =ᵐ[volume] (η : Euc d → ℂ) :=
  (η.memLp 2 volume).coeFn_toLp

private lemma L2_fourier_toLp_schwartz {d : ℕ} (η : SchwartzMap (Euc d) ℂ) :
    (FourierTransform.fourier (η.toLp 2 volume : Lp (α := Euc d) ℂ 2) : Lp (α := Euc d) ℂ 2) =
      (FourierTransform.fourier η).toLp 2 volume := by
  simp

private lemma L2_fourier_self_adjoint_schwartz {d : ℕ} (φ η : SchwartzMap (Euc d) ℂ) :
    (∫ ξ : Euc d, φ ξ * ((FourierTransform.fourier η).toLp 2 volume : Lp (α := Euc d) ℂ 2) ξ) =
      ∫ x : Euc d, (FourierTransform.fourier φ) x * (η.toLp 2 volume : Lp (α := Euc d) ℂ 2) x := by
  have hη_ae := schwartz_toLp_ae_eq η
  have hfη_ae := schwartz_toLp_ae_eq (FourierTransform.fourier η)
  have h_lhs :
      (∫ ξ : Euc d, φ ξ * ((FourierTransform.fourier η).toLp 2 volume : Lp (α := Euc d) ℂ 2) ξ) =
        ∫ ξ : Euc d, φ ξ * FourierTransform.fourier (η : Euc d → ℂ) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hfη_ae] with ξ hξ
    rw [hξ]; rfl
  have h_rhs :
      (∫ x : Euc d, (FourierTransform.fourier φ) x * (η.toLp 2 volume : Lp (α := Euc d) ℂ 2) x) =
        ∫ x : Euc d, (FourierTransform.fourier φ) x * η x := by
    refine integral_congr_ae ?_
    filter_upwards [hη_ae] with x hx
    rw [hx]
  rw [h_lhs, h_rhs]
  exact fourier_fubini (memLp_one_iff_integrable.mp (η.memLp 1 volume)) φ

private lemma L2_fourier_inner_eq_of_schwartz {d : ℕ} (u v f : Lp (α := Euc d) ℂ 2)
    (hsch : ∀ η : SchwartzMap (Euc d) ℂ,
      inner ℂ u ((FourierTransform.fourier η).toLp 2 volume) = inner ℂ v (η.toLp 2 volume)) :
    inner ℂ u (FourierTransform.fourier f) = inner ℂ v f := by
  let p : Lp (α := Euc d) ℂ 2 → Prop := fun h =>
    inner ℂ u (FourierTransform.fourier h) = inner ℂ v h
  change p f
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · have h1 : Continuous (fun h : Lp (α := Euc d) ℂ 2 => inner ℂ u (FourierTransform.fourier h)) :=
      Continuous.inner (continuous_const : Continuous fun _ : Lp (α := Euc d) ℂ 2 => u)
        continuous_L2_fourier
    have h2 : Continuous (fun h : Lp (α := Euc d) ℂ 2 => inner ℂ v h) :=
      Continuous.inner (continuous_const : Continuous fun _ : Lp (α := Euc d) ℂ 2 => v)
        (continuous_id : Continuous fun h : Lp (α := Euc d) ℂ 2 => h)
    exact isClosed_eq h1 h2
  · intro η
    dsimp only [p]
    have h_rewrite : ∀ (h₁ h₂ : Lp (α := Euc d) ℂ 2), h₁ = h₂ →
        inner ℂ u h₂ = inner ℂ v (η.toLp 2 volume) →
        inner ℂ u h₁ = inner ℂ v (η.toLp 2 volume) := fun _ _ heq h => heq ▸ h
    refine h_rewrite _ ((FourierTransform.fourier η).toLp 2 volume)
      (L2_fourier_toLp_schwartz η) (hsch η)

private lemma L2_fourier_self_adjoint {d : ℕ} (f : Lp (α := Euc d) ℂ 2)
    (φ : SchwartzMap (Euc d) ℂ) :
    (∫ ξ : Euc d, φ ξ * (FourierTransform.fourier f : Lp (α := Euc d) ℂ 2) ξ) =
      ∫ x : Euc d, (FourierTransform.fourier φ) x * f x := by
  have hu_mem : MemLp (fun ξ : Euc d => star (φ ξ)) 2 volume := memLp_star (φ.memLp 2 volume)
  have hv_mem : MemLp (fun x : Euc d => star ((FourierTransform.fourier φ) x)) 2 volume :=
    memLp_star ((FourierTransform.fourier φ).memLp 2 volume)
  let u : Lp (α := Euc d) ℂ 2 := hu_mem.toLp (fun ξ => star (φ ξ))
  let v : Lp (α := Euc d) ℂ 2 := hv_mem.toLp (fun x => star ((FourierTransform.fourier φ) x))
  have hu_inner : ∀ h : Lp (α := Euc d) ℂ 2,
      inner ℂ u h = ∫ ξ : Euc d, φ ξ * h ξ := by
    intro h
    rw [L2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hu_mem.coeFn_toLp] with ξ hξ
    rw [hξ, star_star]
  have hv_inner : ∀ h : Lp (α := Euc d) ℂ 2,
      inner ℂ v h = ∫ x : Euc d, (FourierTransform.fourier φ) x * h x := by
    intro h
    rw [L2_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hv_mem.coeFn_toLp] with x hx
    rw [hx, star_star]
  rw [← hu_inner (FourierTransform.fourier f), ← hv_inner f]
  refine L2_fourier_inner_eq_of_schwartz u v f fun η => ?_
  rw [hu_inner, hv_inner]
  exact L2_fourier_self_adjoint_schwartz φ η

private lemma plancherel_L1_L2_dual {d : ℕ} {g : Euc d → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) (φ : SchwartzMap (Euc d) ℂ) :
    (∫ ξ : Euc d, φ ξ * (FourierTransform.fourier (hg2.toLp g) : Lp (α := Euc d) ℂ 2) ξ) =
      ∫ ξ : Euc d, φ ξ * FourierTransform.fourier g ξ := by
  rw [L2_fourier_self_adjoint (hg2.toLp g) φ, fourier_fubini hg1 φ]
  refine integral_congr_ae ?_
  filter_upwards [hg2.coeFn_toLp] with x hx
  rw [hx]

private lemma plancherel_L1_L2_ae_eq {d : ℕ} {g : Euc d → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ((FourierTransform.fourier (hg2.toLp g) : Lp (α := Euc d) ℂ 2) : Euc d → ℂ) =ᵐ[volume]
      FourierTransform.fourier g := by
  let fgLp : Lp (α := Euc d) ℂ 2 := FourierTransform.fourier (hg2.toLp g)
  let fg : Euc d → ℂ := FourierTransform.fourier g
  let M : ℝ := ∫ x : Euc d, ‖g x‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hfg_bd : ∀ ξ : Euc d, ‖fg ξ‖ ≤ M := by
    intro ξ
    dsimp only [fg, M]
    rw [fourier_apply_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hfg_cont : Continuous fg := by
    have heq : fg = fun ξ => ∫ x : Euc d,
        Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) * g x :=
      funext (fourier_apply_eq g)
    rw [heq]
    refine MeasureTheory.continuous_of_dominated (bound := fun x : Euc d => ‖g x‖) ?_ ?_ hg1.norm ?_
    · intro ξ
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.mul hg1.aestronglyMeasurable
    · intro ξ
      refine ae_of_all _ fun x => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · refine ae_of_all _ fun x => ?_
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.inner continuous_id))).mul
        continuous_const)).mul continuous_const
  have h_zero_ball : ∀ R : ℝ, 0 < R →
      ∀ᵐ ξ : Euc d ∂volume, ξ ∈ Metric.closedBall (0 : Euc d) R → fgLp ξ = fg ξ := by
    intro R hR
    let b : ContDiffBump (0 : Euc d) := ⟨R, R + 1, hR, by linarith⟩
    have hb_nn : ∀ ξ : Euc d, 0 ≤ b ξ := fun ξ => by
      first | exact b.nonneg | exact b.nonneg ξ
    have hb_le : ∀ ξ : Euc d, b ξ ≤ 1 := fun ξ => by
      first | exact b.le_one | exact b.le_one ξ
    let bh : Euc d → ℂ := fun ξ => (b ξ : ℂ) * (fgLp ξ - fg ξ)
    have h_part1 : MemLp (fun ξ : Euc d => (b ξ : ℂ) * fgLp ξ) 2 volume := by
      have h1_meas : AEStronglyMeasurable (fun ξ : Euc d => (b ξ : ℂ) * fgLp ξ) volume :=
        (Complex.continuous_ofReal.comp b.continuous).aestronglyMeasurable.mul
          (Lp.memLp fgLp).aestronglyMeasurable
      refine (Lp.memLp fgLp).mono h1_meas (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn ξ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb_le ξ)
    have h_part2 : MemLp (fun ξ : Euc d => (b ξ : ℂ) * fg ξ) 2 volume := by
      have h_ball_mem :
          MemLp ((Metric.ball (0 : Euc d) (R + 1)).indicator (fun _ => (M : ℂ))) 2 volume :=
        memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (M : ℂ)
          (Or.inr MeasureTheory.measure_ball_lt_top.ne)
      have h2_meas : AEStronglyMeasurable (fun ξ : Euc d => (b ξ : ℂ) * fg ξ) volume :=
        ((Complex.continuous_ofReal.comp b.continuous).mul hfg_cont).aestronglyMeasurable
      refine h_ball_mem.mono h2_meas (ae_of_all _ fun ξ => ?_)
      by_cases hmem : ξ ∈ Metric.ball (0 : Euc d) (R + 1)
      · rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hb_nn ξ), Real.norm_of_nonneg hM_nn]
        calc
          b ξ * ‖fg ξ‖ ≤ 1 * M := mul_le_mul (hb_le ξ) (hfg_bd ξ) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      · have hb0 : b ξ = 0 := by
          by_contra hne
          have hs : ξ ∈ Function.support b := hne
          rw [b.support_eq] at hs
          exact hmem hs
        simp [Set.indicator_apply, hmem, hb0]
    have hbh_mem : MemLp bh 2 volume := by
      have heq : bh = fun ξ => (b ξ : ℂ) * fgLp ξ - (b ξ : ℂ) * fg ξ := by
        ext ξ; dsimp only [bh]; ring
      rw [heq]
      exact h_part1.sub h_part2
    let bhConj : Euc d → ℂ := fun ξ => star (bh ξ)
    have hbhConj_mem : MemLp bhConj 2 volume := memLp_star hbh_mem
    let bhConjLp : Lp (α := Euc d) ℂ 2 := hbhConj_mem.toLp bhConj
    have h_inner_zero : ∀ φ : SchwartzMap (Euc d) ℂ,
        inner ℂ bhConjLp (φ.toLp 2 volume) = 0 := by
      intro φ
      let bφ : SchwartzMap (Euc d) ℂ := schwartz_bump_mul R b rfl φ
      have hφ_ae : ((φ.toLp 2 volume : Lp (α := Euc d) ℂ 2) : Euc d → ℂ) =ᵐ[volume]
          (φ : Euc d → ℂ) := (φ.memLp 2 volume).coeFn_toLp
      have h_eq1 : inner ℂ bhConjLp (φ.toLp 2 volume) = ∫ ξ : Euc d, bh ξ * φ ξ := by
        rw [L2_inner_eq_integral]
        refine integral_congr_ae ?_
        filter_upwards [hbhConj_mem.coeFn_toLp, hφ_ae] with ξ h1 h2
        rw [h1, h2]
        simp only [bhConj, star_star]
      have h_eq2 : (fun ξ : Euc d => bh ξ * φ ξ) =
          fun ξ => bφ ξ * fgLp ξ - bφ ξ * fg ξ := by
        ext ξ
        change ((b ξ : ℂ) * (fgLp ξ - fg ξ)) * φ ξ =
          ((b ξ : ℂ) * φ ξ) * fgLp ξ - ((b ξ : ℂ) * φ ξ) * fg ξ
        ring
      have h_int1 : Integrable (fun ξ : Euc d => bφ ξ * fgLp ξ) volume :=
        integrable_mul_of_memLp (bφ.memLp 2 volume) (Lp.memLp fgLp)
      have h_int2 : Integrable (fun ξ : Euc d => bφ ξ * fg ξ) volume := by
        have h_bφ_int : Integrable (bφ : Euc d → ℂ) volume :=
          memLp_one_iff_integrable.mp (bφ.memLp 1 volume)
        refine (h_bφ_int.norm.mul_const M).mono'
          (bφ.continuous.mul hfg_cont).aestronglyMeasurable
          (ae_of_all _ fun ξ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hfg_bd ξ) (norm_nonneg _)
      rw [h_eq1, h_eq2, integral_sub h_int1 h_int2, plancherel_L1_L2_dual hg1 hg2 bφ, sub_self]
    have h_all_zero : ∀ f : Lp (α := Euc d) ℂ 2, inner ℂ bhConjLp f = 0 := by
      intro f
      have h_inner_cont : Continuous (fun g : Lp (α := Euc d) ℂ 2 => inner ℂ bhConjLp g) :=
        Continuous.inner (continuous_const : Continuous fun _ : Lp (α := Euc d) ℂ 2 => bhConjLp)
          (continuous_id : Continuous fun g : Lp (α := Euc d) ℂ 2 => g)
      have h_zero_cont : Continuous (fun _ : Lp (α := Euc d) ℂ 2 => (0 : ℂ)) :=
        continuous_const
      refine DenseRange.induction_on (p := fun g : Lp (α := Euc d) ℂ 2 => inner ℂ bhConjLp g = 0)
        (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
        (isClosed_eq h_inner_cont h_zero_cont)
        fun φ => h_inner_zero φ
    have h_self : inner ℂ bhConjLp bhConjLp = 0 := h_all_zero bhConjLp
    have h_bhConjLp_zero : bhConjLp = 0 := inner_self_eq_zero.mp h_self
    have h_zero_ae : (bhConjLp : Euc d → ℂ) =ᵐ[volume] (0 : Euc d → ℂ) := by
      rw [h_bhConjLp_zero]
      exact Lp.coeFn_zero ℂ 2 volume
    have h_bhConj_zero : bhConj =ᵐ[volume] (0 : Euc d → ℂ) :=
      hbhConj_mem.coeFn_toLp.symm.trans h_zero_ae
    refine h_bhConj_zero.mono fun ξ hξ hmem => ?_
    have hbh0 : bh ξ = 0 := star_eq_zero.mp (by simpa [bhConj] using hξ)
    have hb1 : b ξ = 1 := b.one_of_mem_closedBall hmem
    simp only [bh, hb1, Complex.ofReal_one, one_mul] at hbh0
    exact sub_eq_zero.mp hbh0
  have h_ae_all : ∀ᵐ ξ : Euc d ∂volume,
      ∀ n : ℕ, ξ ∈ Metric.closedBall (0 : Euc d) ((n : ℝ) + 1) → fgLp ξ = fg ξ :=
    ae_all_iff.mpr fun n => h_zero_ball ((n : ℝ) + 1) (by positivity)
  refine h_ae_all.mono fun ξ hξ => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖ξ‖
  refine hξ n ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

private lemma plancherel_L1_L2 {d : ℕ} {g : Euc d → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    Integrable (fun ξ : Euc d => ‖FourierTransform.fourier g ξ‖ ^ 2) ∧
    (∫ ξ : Euc d, ‖FourierTransform.fourier g ξ‖ ^ 2) = ∫ x : Euc d, ‖g x‖ ^ 2 := by
  let gLp : Lp (α := Euc d) ℂ 2 := hg2.toLp g
  let fgLp : Lp (α := Euc d) ℂ 2 := FourierTransform.fourier gLp
  let fg : Euc d → ℂ := FourierTransform.fourier g
  have h_ae_eq : (fgLp : Euc d → ℂ) =ᵐ[volume] fg := plancherel_L1_L2_ae_eq hg1 hg2
  have hfg2 : MemLp fg 2 volume := (Lp.memLp fgLp).ae_eq h_ae_eq
  have hint_fg_sq : Integrable (fun ξ : Euc d => ‖fg ξ‖ ^ 2) volume := by
    have hmul := integrable_mul_of_memLp (memLp_star hfg2) hfg2
    have hre : (fun ξ : Euc d => ‖fg ξ‖ ^ 2) = fun ξ => (star (fg ξ) * fg ξ).re := by
      ext ξ; rw [complex_star_mul_self, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.integrable_comp hmul
  have hint_g_sq : Integrable (fun x : Euc d => ‖g x‖ ^ 2) volume := by
    have hmul := integrable_mul_of_memLp (memLp_star hg2) hg2
    have hre : (fun x : Euc d => ‖g x‖ ^ 2) = fun x => (star (g x) * g x).re := by
      ext x; rw [complex_star_mul_self, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.integrable_comp hmul
  refine ⟨hint_fg_sq, ?_⟩
  have h_inner_eq : inner ℂ fgLp fgLp = inner ℂ gLp gLp := by
    change inner ℂ (FourierTransform.fourier gLp) (FourierTransform.fourier gLp) = inner ℂ gLp gLp
    first
    | exact Lp.inner_fourier_eq gLp gLp
    | exact (Lp.fourierTransformₗᵢ (Euc d) ℂ).inner_map_map gLp gLp
  rw [L2_inner_eq_integral, L2_inner_eq_integral] at h_inner_eq
  have h_lhs : (∫ ξ : Euc d, star (fgLp ξ) * fgLp ξ) =
      ((∫ ξ : Euc d, ‖fg ξ‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∫ ξ : Euc d, star (fgLp ξ) * fgLp ξ) = ∫ ξ : Euc d, star (fg ξ) * fg ξ := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae_eq] with ξ hξ
      rw [hξ]
    have h2 : (fun ξ : Euc d => star (fg ξ) * fg ξ) = fun ξ => ((‖fg ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ; exact complex_star_mul_self (fg ξ)
    rw [h1, h2, integral_ofReal_eq hint_fg_sq]
  have h_rhs : (∫ x : Euc d, star (gLp x) * gLp x) =
      ((∫ x : Euc d, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∫ x : Euc d, star (gLp x) * gLp x) = ∫ x : Euc d, star (g x) * g x := by
      refine integral_congr_ae ?_
      filter_upwards [hg2.coeFn_toLp] with x hx
      rw [hx]
    have h2 : (fun x : Euc d => star (g x) * g x) = fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
      ext x; exact complex_star_mul_self (g x)
    rw [h1, h2, integral_ofReal_eq hint_g_sq]
  rw [h_lhs, h_rhs] at h_inner_eq
  exact Complex.ofReal_inj.mp h_inner_eq

/-- Plancherel identity for `g ∈ L²(ℝ^d)` supported on a finite-volume open set `O`:
`∫_p |⟨u_p, g⟩|² dp = ∫_x |g(x)|² dx`. -/
private lemma plancherel_L2_support_O {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {g : Euc d → ℂ} (hg : MemLp g 2 volume) (hsupp : ∀ x, x ∉ O → g x = 0) :
    Integrable (fun p : Euc d => ‖∫ x : Euc d, star (planeWave O p x) * g x‖ ^ 2) ∧
    (∫ p : Euc d, ‖∫ x : Euc d, star (planeWave O p x) * g x‖ ^ 2) =
      ∫ x : Euc d, ‖g x‖ ^ 2 := by
  have hg1 : Integrable g volume := integrable_of_memLp_two_support hO hg hsupp
  obtain ⟨hP_int, hP_eq⟩ := plancherel_L1_L2 hg1 hg
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hF_eq : ∀ p : Euc d,
      (∫ x : Euc d, star (planeWave O p x) * g x) =
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          FourierTransform.fourier g ((2 * Real.pi)⁻¹ • p) := by
    intro p
    have heq : (fun x : Euc d => star (planeWave O p x) * g x) =
        fun x => (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (↑(-2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • p)) * Complex.I) * g x) := by
      ext x
      have harg : (-2 * Real.pi * inner ℝ x ((2 * Real.pi)⁻¹ • p) : ℝ) = -inner ℝ p x := by
        rw [real_inner_smul_right, real_inner_comm]
        field_simp [hpi]
      rw [harg, star_planeWave]
      have hexp : Complex.exp (↑(-inner ℝ p x) * Complex.I) =
          Complex.exp (-Complex.I * (inner ℝ p x : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]
      by_cases hx : x ∈ O
      · simp only [Set.indicator_of_mem hx, mul_one]; ring
      · simp [Set.indicator_apply, hx, hsupp x hx]
    rw [heq, integral_const_mul, fourier_apply_eq]
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hnorm_sq :
      (fun p : Euc d => ‖∫ x : Euc d, star (planeWave O p x) * g x‖ ^ 2) =
        fun p => (2 * Real.pi) ^ (-(d : ℝ)) *
          ‖FourierTransform.fourier g ((2 * Real.pi)⁻¹ • p)‖ ^ 2 := by
    ext p
    rw [hF_eq p, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hpow]
  rw [hnorm_sq]
  refine ⟨(hP_int.comp_smul (inv_ne_zero hpi)).const_mul _, ?_⟩
  have hdim : Module.finrank ℝ (Euc d) = d := by simp
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume (fun ξ : Euc d => ‖FourierTransform.fourier g ξ‖ ^ 2)
      (2 * Real.pi)⁻¹,
    hdim, inv_pow, inv_inv, abs_of_pos (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) d),
    smul_eq_mul, ← mul_assoc, hcancel, one_mul, hP_eq]

private lemma plancherel_hatInd {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2) ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 = vol O := by
  have hP := plancherel_L2_support_O hO (indicator_one_memLp hO)
    (fun x hx => by simp [Set.indicator_apply, hx])
  have hF : ∀ K : Euc d,
      (∫ x : Euc d, star (planeWave O K x) * O.indicator (fun _ => (1 : ℂ)) x) =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * hatInd O K := by
    intro K
    have heq : (fun x : Euc d => star (planeWave O K x) * O.indicator (fun _ => (1 : ℂ)) x) =
        fun x => (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          O.indicator (fun x => Complex.exp (-Complex.I * (inner ℝ K x : ℂ))) x := by
      ext x
      rw [star_planeWave]
      by_cases hx : x ∈ O <;> simp [Set.indicator_apply, hx]
    rw [heq, integral_const_mul, integral_indicator hO.1.measurableSet]
    rfl
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have hnorm_sq :
      (fun K : Euc d => ‖∫ x : Euc d, star (planeWave O K x) * O.indicator (fun _ => (1 : ℂ)) x‖ ^ 2) =
      fun K => (2 * Real.pi) ^ (-(d : ℝ)) * ‖hatInd O K‖ ^ 2 := by
    ext K
    rw [hF K, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), hpow]
  have hrhs : (∫ x : Euc d, ‖O.indicator (fun _ => (1 : ℂ)) x‖ ^ 2) = vol O := by
    have heq : (fun x : Euc d => ‖O.indicator (fun _ => (1 : ℂ)) x‖ ^ 2) =
        O.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ O <;> simp [Set.indicator_apply, hx]
    rw [heq, integral_indicator hO.1.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
    rfl
  rw [hnorm_sq, hrhs] at hP
  have hpos : (2 * Real.pi) ^ (-(d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  refine ⟨?_, ?_⟩
  · have h' := hP.1.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))⁻¹
    refine h'.congr (ae_of_all _ fun K => ?_)
    field_simp [hpos]
  · rw [← integral_const_mul]
    exact hP.2

private lemma efunc_norm_sq_integral {d : ℕ} {O : Set (Euc d)}
    (D : DirichletSpectrumData d O) (k : ℕ) :
    (∫ x : Euc d, ‖D.efunc k x‖ ^ 2) = 1 := by
  have horth := D.efunc_orthonormal k k
  simp only [↓reduceIte] at horth
  have heq : (fun x : Euc d => star (D.efunc k x) * D.efunc k x) =
      fun x => ((‖D.efunc k x‖ ^ 2 : ℝ) : ℂ) := by
    ext x; exact complex_star_mul_self (D.efunc k x)
  have hint_sq : Integrable (fun x : Euc d => ‖D.efunc k x‖ ^ 2) volume := by
    have hmul := integrable_mul_of_memLp (memLp_star (D.efunc_memLp k)) (D.efunc_memLp k)
    have hre : (fun x : Euc d => ‖D.efunc k x‖ ^ 2) =
        fun x => (star (D.efunc k x) * D.efunc k x).re := by
      ext x; rw [complex_star_mul_self, Complex.ofReal_re]
    rw [hre]
    exact Complex.reCLM.integrable_comp hmul
  rw [heq, integral_ofReal_eq hint_sq] at horth
  exact Complex.ofReal_inj.mp horth

private lemma integral_dirichlet_kernel_eq_W {d : ℕ} (Λ : ℝ) (hΛ : 0 < Λ) (K : Euc d) :
    (∫ p : Euc d,
      if ‖p‖ < Real.sqrt Λ ∧ Real.sqrt Λ < ‖p + K‖ then
        ((Λ - ‖p‖ ^ 2) * (‖p + K‖ ^ 2 - Λ)) / (‖p + K‖ ^ 2 - ‖p‖ ^ 2)
      else 0) =
      Λ ^ (1 + (d : ℝ) / 2) * W_func (Real.sqrt Λ⁻¹ • K) := by
  let s : ℝ := Real.sqrt Λ
  have hs : 0 < s := Real.sqrt_pos.mpr hΛ
  have hs_sq : s ^ 2 = Λ := Real.sq_sqrt hΛ.le
  let k : Euc d := Real.sqrt Λ⁻¹ • K
  let H : Euc d → ℝ := fun p =>
    if ‖p‖ < s ∧ s < ‖p + K‖ then
      ((Λ - ‖p‖ ^ 2) * (‖p + K‖ ^ 2 - Λ)) / (‖p + K‖ ^ 2 - ‖p‖ ^ 2)
    else 0
  have hscale : (∫ p' : Euc d, H (s • p')) = (s ^ d)⁻¹ * ∫ p : Euc d, H p := by
    have hdim : Module.finrank ℝ (Euc d) = d := by simp
    rw [Measure.integral_comp_smul volume H s, hdim,
      abs_of_pos (inv_pos.mpr (pow_pos hs d)), smul_eq_mul]
  have h_unscale : (∫ p : Euc d, H p) = s ^ d * ∫ p' : Euc d, H (s • p') := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_pos hs d).ne', one_mul]
  have hsk : s • k = K := by
    change Real.sqrt Λ • (Real.sqrt Λ⁻¹ • K) = K
    rw [smul_smul, Real.sqrt_inv, mul_inv_cancel₀ hs.ne', one_smul]
  have hH_smul : ∀ p' : Euc d,
      H (s • p') = Λ * ({p' : Euc d | ‖p'‖ < 1 ∧ 1 < ‖p' + k‖}.indicator
        (fun p' => ((1 - ‖p'‖ ^ 2) * (‖p' + k‖ ^ 2 - 1)) / (‖p' + k‖ ^ 2 - ‖p'‖ ^ 2)) p') := by
    intro p'
    have hnorm1 : ‖s • p'‖ = s * ‖p'‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
    have hnorm2 : ‖s • p' + K‖ = s * ‖p' + k‖ := by
      rw [← hsk, ← smul_add, norm_smul, Real.norm_of_nonneg hs.le]
    have hcond : (‖s • p'‖ < s ∧ s < ‖s • p' + K‖) ↔ (‖p'‖ < 1 ∧ 1 < ‖p' + k‖) := by
      rw [hnorm1, hnorm2]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
    dsimp only [H]
    by_cases hp' : ‖p'‖ < 1 ∧ 1 < ‖p' + k‖
    · have hp'_s : ‖s • p'‖ < s ∧ s < ‖s • p' + K‖ := hcond.mpr hp'
      rw [if_pos hp'_s,
        Set.indicator_of_mem (show p' ∈ {p' : Euc d | ‖p'‖ < 1 ∧ 1 < ‖p' + k‖} from hp'),
        hnorm1, hnorm2, mul_pow, mul_pow, hs_sq]
      have hnum : (Λ - Λ * ‖p'‖ ^ 2) * (Λ * ‖p' + k‖ ^ 2 - Λ) =
          Λ * (Λ * ((1 - ‖p'‖ ^ 2) * (‖p' + k‖ ^ 2 - 1))) := by ring
      have hden : Λ * ‖p' + k‖ ^ 2 - Λ * ‖p'‖ ^ 2 = Λ * (‖p' + k‖ ^ 2 - ‖p'‖ ^ 2) := by ring
      rw [hnum, hden, mul_div_mul_left _ _ hΛ.ne', mul_div_assoc]
    · have hp'_s : ¬ (‖s • p'‖ < s ∧ s < ‖s • p' + K‖) := fun h => hp' (hcond.mp h)
      simp [hp'_s, hp']
  have hS_open : IsOpen {p' : Euc d | ‖p'‖ < 1 ∧ 1 < ‖p' + k‖} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const)))
  have hpow : s ^ d * Λ = Λ ^ (1 + (d : ℝ) / 2) := by
    change (Real.sqrt Λ) ^ d * Λ = Λ ^ (1 + (d : ℝ) / 2)
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le]
    conv_lhs => rhs; rw [← Real.rpow_one Λ]
    rw [← Real.rpow_add hΛ]
    congr 1; ring
  change (∫ p : Euc d, H p) = Λ ^ (1 + (d : ℝ) / 2) * W_func k
  rw [h_unscale]
  simp_rw [hH_smul]
  rw [integral_const_mul, integral_indicator hS_open.measurableSet, ← mul_assoc, hpow]
  rfl

private lemma resolventForm_integrable {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) := by
  have h_int := (plancherel_hatInd hO).1
  have h_cont : Continuous (fun K : Euc d => ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) := by
    refine ((continuous_norm.comp (continuous_hatInd hO)).pow 2).div ?_ fun K => ?_
    · exact continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
    · positivity
  refine h_int.mono' h_cont.aestronglyMeasurable (ae_of_all _ fun K => ?_)
  have hden : (1 : ℝ) ≤ 1 + c * ‖K‖ ^ 2 := by
    have : 0 ≤ c * ‖K‖ ^ 2 := by positivity
    linarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) hden

private lemma resolventForm_antitone {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) :
    resolventForm O c₂ ≤ resolventForm O c₁ := by
  unfold resolventForm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (resolventForm_integrable hO (le_trans hc₁ hle))
    (resolventForm_integrable hO hc₁) fun K => ?_
  have hden1 : 0 < 1 + c₁ * ‖K‖ ^ 2 := by positivity
  have hden_le : 1 + c₁ * ‖K‖ ^ 2 ≤ 1 + c₂ * ‖K‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖K‖)
    linarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden_le

/-! ## Main Theorems -/

/-- Summability of `posPart (Λ - D.eig k) ^ σ` (finitely supported since `D.eig k → ∞`). -/
theorem dirichlet_riesz_summable {d : ℕ} {O : Set (Euc d)} (D : DirichletSpectrumData d O)
    {σ Λ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => posPart (Λ - D.eig k) ^ σ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp D.eig_tendsto Λ)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun k hk => ?_
  have hge : N ≤ k := by
    rw [Finset.mem_range] at hk
    omega
  have hle : Λ ≤ D.eig k := hN k hge
  have hpos : posPart (Λ - D.eig k) = 0 := by
    unfold posPart
    exact max_eq_right (sub_nonpos.mpr hle)
  rw [hpos, Real.zero_rpow hσ.ne']

/-- **Corollary 2.3 (Dirichlet part, eq. (2.10))** via **Proposition 2.1**. -/
theorem cor_2_3_dirichlet
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) ∧
    (∑' k : ℕ, posPart (Λ - D.eig k)) ≤
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
  classical
  -- Part 1: Integrability of K ↦ ‖hatInd O K‖² * W(K / √Λ)
  have hW_int : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) := by
    have h_hat_int := (plancherel_hatInd hO).1
    have h_cont : Continuous (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) :=
      ((continuous_norm.comp (continuous_hatInd hO)).pow 2).mul
        ((W_func_continuous d hd).comp (continuous_const_smul (Real.sqrt Λ⁻¹)))
    refine (h_hat_int.const_mul (2 * unitBallVol d / ((d : ℝ) + 2))).mono'
      h_cont.aestronglyMeasurable (ae_of_all _ fun K => ?_)
    have hWn : 0 ≤ W_func (Real.sqrt Λ⁻¹ • K) := W_func_nonneg _
    have hWu : W_func (Real.sqrt Λ⁻¹ • K) ≤ 2 * unitBallVol d / ((d : ℝ) + 2) :=
      W_func_le_Winf hd _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hWn), mul_comm]
    exact mul_le_mul_of_nonneg_right hWu (sq_nonneg _)
  refine ⟨hW_int, ?_⟩
  -- Part 2: Finite active spectral set I = {k | D.eig k < Λ}
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp D.eig_tendsto Λ)
  let I : Finset ℕ := (Finset.range N).filter (fun k => D.eig k < Λ)
  have hI_iff : ∀ k : ℕ, k ∈ I ↔ D.eig k < Λ := by
    intro k
    simp only [I, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    intro hlt
    by_contra hge
    exact not_lt.mpr (hN k (Nat.le_of_not_lt hge)) hlt
  have htsum_eq : (∑' k : ℕ, posPart (Λ - D.eig k)) = ∑ k ∈ I, (Λ - D.eig k) := by
    rw [tsum_eq_sum (s := I)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : D.eig k < Λ := (hI_iff k).mp hk
      unfold posPart
      exact max_eq_left (sub_nonneg.mpr hlt.le)
    · intro k hk
      have hle : Λ ≤ D.eig k := not_lt.mp (fun h => hk ((hI_iff k).mpr h))
      unfold posPart
      exact max_eq_right (sub_nonpos.mpr hle)
  -- Fourier transforms of eigenfunctions F_k(p) = ⟨u_p, φ_k⟩ and spectral density ρ(p)
  let F : ℕ → Euc d → ℂ := fun k p => ∫ x : Euc d, star (planeWave O p x) * D.efunc k x
  let ρ : Euc d → ℝ := fun p => ∑ k ∈ I, ‖F k p‖ ^ 2
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k =>
    continuous_planeWave_transform hO (D.efunc_memLp k) (D.efunc_support k)
  have hF_pl : ∀ k : ℕ, Integrable (fun p : Euc d => ‖F k p‖ ^ 2) ∧
      (∫ p : Euc d, ‖F k p‖ ^ 2) = 1 := by
    intro k
    have hP := plancherel_L2_support_O hO (D.efunc_memLp k) (D.efunc_support k)
    rw [efunc_norm_sq_integral D k] at hP
    exact hP
  -- Exact identity (2.5): ∫ (‖p‖² - Λ) ρ(p) dp = - ∑_{k ∈ I} (Λ - λ_k)
  have hρ_term_int : ∀ k ∈ I,
      Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖F k p‖ ^ 2 - Λ * ‖F k p‖ ^ 2) :=
    fun k _ => (D.efunc_kinetic k).1.sub ((hF_pl k).1.const_mul Λ)
  have hρ_kin_int : Integrable (fun p : Euc d => (‖p‖ ^ 2 - Λ) * ρ p) := by
    have heq : (fun p : Euc d => (‖p‖ ^ 2 - Λ) * ρ p) =
        fun p => ∑ k ∈ I, (‖p‖ ^ 2 * ‖F k p‖ ^ 2 - Λ * ‖F k p‖ ^ 2) := by
      ext p; simp only [ρ, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq]
    exact integrable_finset_sum I hρ_term_int
  have hρ_kin_eq : (∫ p : Euc d, (‖p‖ ^ 2 - Λ) * ρ p) = -(∑ k ∈ I, (Λ - D.eig k)) := by
    have heq : (fun p : Euc d => (‖p‖ ^ 2 - Λ) * ρ p) =
        fun p => ∑ k ∈ I, (‖p‖ ^ 2 * ‖F k p‖ ^ 2 - Λ * ‖F k p‖ ^ 2) := by
      ext p; simp only [ρ, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [heq, integral_finset_sum I hρ_term_int]
    have hterm : ∀ k ∈ I,
        (∫ p : Euc d, (‖p‖ ^ 2 * ‖F k p‖ ^ 2 - Λ * ‖F k p‖ ^ 2)) = D.eig k - Λ := by
      intro k _
      have hk1 : Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖F k p‖ ^ 2) := (D.efunc_kinetic k).1
      have hk2 : Integrable (fun p : Euc d => Λ * ‖F k p‖ ^ 2) := (hF_pl k).1.const_mul Λ
      have hk1_eq : (∫ p : Euc d, ‖p‖ ^ 2 * ‖F k p‖ ^ 2) = D.eig k := (D.efunc_kinetic k).2
      rw [integral_sub hk1 hk2, integral_const_mul, hk1_eq, (hF_pl k).2, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Split into B = {‖p‖ < √Λ} and A = {‖q‖ > √Λ}
  let B : Set (Euc d) := Metric.ball (0 : Euc d) (Real.sqrt Λ)
  let A : Set (Euc d) := {q : Euc d | Real.sqrt Λ < ‖q‖}
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_norm
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have h_compl_eq_A :
      (∫ q in Bᶜ, (‖q‖ ^ 2 - Λ) * ρ q) = ∫ q in A, (‖q‖ ^ 2 - Λ) * ρ q := by
    have hind : (Bᶜ).indicator (fun q => (‖q‖ ^ 2 - Λ) * ρ q) =
        A.indicator (fun q => (‖q‖ ^ 2 - Λ) * ρ q) := by
      ext q
      by_cases hqA : q ∈ A
      · have hqBc : q ∈ Bᶜ := by
          simp only [Set.mem_compl_iff, B, Metric.mem_ball, dist_zero_right, not_lt]
          exact le_of_lt hqA
        simp [Set.indicator_apply, hqA, hqBc]
      · by_cases hqBc : q ∈ Bᶜ
        · have hle : ‖q‖ ≤ Real.sqrt Λ := not_lt.mp hqA
          have hge : Real.sqrt Λ ≤ ‖q‖ := by
            simp only [Set.mem_compl_iff, B, Metric.mem_ball, dist_zero_right, not_lt] at hqBc
            exact hqBc
          have heq_norm : ‖q‖ = Real.sqrt Λ := le_antisymm hle hge
          have hsq : ‖q‖ ^ 2 - Λ = 0 := by rw [heq_norm, Real.sq_sqrt hΛ.le, sub_self]
          simp [Set.indicator_apply, hqA, hqBc, hsq]
        · simp [Set.indicator_apply, hqA, hqBc]
    rw [← integral_indicator hB_meas.compl, ← integral_indicator hA_meas, hind]
  have h_weyl := weyl_ball_integral d (by omega) O hO Λ hΛ
  have h_weyl_int : IntegrableOn (fun p : Euc d => (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) B volume := by
    haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simp [B, MeasureTheory.measure_ball_lt_top]⟩
    have hconst : ∀ p : Euc d, (overlapP O p p).re = (2 * Real.pi) ^ (-(d : ℝ)) * vol O :=
      overlapP_self_re O
    simp_rw [hconst]
    have hc : Continuous (fun p : Euc d => (Λ - ‖p‖ ^ 2) * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O)) :=
      (continuous_const.sub (continuous_norm.pow 2)).mul continuous_const
    refine (integrable_const (Λ * ((2 * Real.pi) ^ (-(d : ℝ)) * vol O))).mono'
      hc.aestronglyMeasurable (ae_restrict_of_forall_mem hB_meas fun p hp => ?_)
    have hp_lt : ‖p‖ < Real.sqrt Λ := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    have h1 : 0 ≤ Λ - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p, Real.sq_sqrt hΛ.le]
    have h2 : Λ - ‖p‖ ^ 2 ≤ Λ := by nlinarith [sq_nonneg ‖p‖]
    have h3 : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * vol O :=
      mul_nonneg (by positivity) (vol_pos hO).le
    rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
    exact mul_le_mul_of_nonneg_right h2 h3
  have h_split :
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) - ∑ k ∈ I, (Λ - D.eig k) =
        (∫ p in B, (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p)) +
        (∫ q in A, (‖q‖ ^ 2 - Λ) * ρ q) := by
    have h_add := integral_add_compl hB_meas hρ_kin_int
    rw [hρ_kin_eq, h_compl_eq_A] at h_add
    have h_comb :
        (∫ p in B, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
        (∫ p in B, (‖p‖ ^ 2 - Λ) * ρ p) =
        ∫ p in B, (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p) := by
      rw [← integral_add h_weyl_int hρ_kin_int.integrableOn]
      refine setIntegral_congr_fun hB_meas fun p _ => by ring
    linarith [h_weyl, h_add, h_comb]
  -- Define Y(p, q) = ⟨u_p, γ u_q⟩ and X(p, q) = ⟨u_p, (1 - γ) u_q⟩
  let Y : Euc d → Euc d → ℂ := fun p q => ∑ k ∈ I, star (F k q) * F k p
  let X : Euc d → Euc d → ℂ := fun p q => overlapP O p q - Y p q
  -- Helper identities for γ u_q = ∑_{k ∈ I} star(F_k q) • φ_k
  have h_trans_g_all : ∀ p q : Euc d,
      (∫ x : Euc d, star (planeWave O p x) * (∑ k ∈ I, star (F k q) * D.efunc k x)) = Y p q := by
    intro p q
    have heq : (fun x : Euc d => star (planeWave O p x) * (∑ k ∈ I, star (F k q) * D.efunc k x)) =
        fun x => ∑ k ∈ I, star (F k q) * (star (planeWave O p x) * D.efunc k x) := by
      ext x; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hint : ∀ k ∈ I,
        Integrable (fun x : Euc d => star (F k q) * (star (planeWave O p x) * D.efunc k x)) volume :=
      fun k _ =>
        integrable_const_mul_mul_of_memLp _ (memLp_star (planeWave_memLp hO p)) (D.efunc_memLp k)
    rw [heq, integral_finset_sum I hint]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
  have h_g_star_mul : ∀ q : Euc d,
      (∫ x : Euc d,
        star (∑ k ∈ I, star (F k q) * D.efunc k x) * (∑ k ∈ I, star (F k q) * D.efunc k x)) =
        ((ρ q : ℝ) : ℂ) := by
    intro q
    let g : Euc d → ℂ := fun x => ∑ k ∈ I, star (F k q) * D.efunc k x
    have heq : (fun x : Euc d => star (g x) * g x) =
        fun x => ∑ j ∈ I, ∑ k ∈ I,
          (F j q * star (F k q)) * (star (D.efunc j x) * D.efunc k x) := by
      ext x
      simp only [g, star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hint_jk : ∀ j ∈ I, ∀ k ∈ I,
        Integrable (fun x : Euc d =>
          (F j q * star (F k q)) * (star (D.efunc j x) * D.efunc k x)) volume :=
      fun j _ k _ =>
        integrable_const_mul_mul_of_memLp _ (memLp_star (D.efunc_memLp j)) (D.efunc_memLp k)
    have hint_j : ∀ j ∈ I,
        Integrable (fun x : Euc d =>
          ∑ k ∈ I, (F j q * star (F k q)) * (star (D.efunc j x) * D.efunc k x)) volume :=
      fun j hj => integrable_finset_sum I fun k hk => hint_jk j hj k hk
    change (∫ x : Euc d, star (g x) * g x) = ((ρ q : ℝ) : ℂ)
    rw [heq, integral_finset_sum I hint_j]
    have hinner : ∀ j ∈ I,
        (∫ x : Euc d, ∑ k ∈ I, (F j q * star (F k q)) * (star (D.efunc j x) * D.efunc k x)) =
        ((‖F j q‖ ^ 2 : ℝ) : ℂ) := by
      intro j hj
      rw [integral_finset_sum I (fun k hk => hint_jk j hj k hk)]
      have hterm : ∀ k ∈ I,
          (∫ x : Euc d, (F j q * star (F k q)) * (star (D.efunc j x) * D.efunc k x)) =
          if j = k then ((‖F j q‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro k _
        rw [integral_const_mul, D.efunc_orthonormal j k]
        split_ifs with hjk
        · subst hjk; rw [mul_one, mul_comm, complex_star_mul_self]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq I j, if_pos hj]
    rw [Finset.sum_congr rfl hinner]
    simp [ρ]
  -- Parseval lower bound for γ u_q: ∫_{p ∈ B} |Y(p, q)|² dp ≤ ρ(q)
  have hY_bound : ∀ q : Euc d,
      Integrable (fun p : Euc d => ‖Y p q‖ ^ 2) ∧
      (∫ p in B, ‖Y p q‖ ^ 2) ≤ ρ q := by
    intro q
    let g : Euc d → ℂ := fun x => ∑ k ∈ I, star (F k q) * D.efunc k x
    have hg_mem : MemLp g 2 volume :=
      memLp_finset_sum I fun k _ => (D.efunc_memLp k).const_mul (star (F k q))
    have hg_supp : ∀ x, x ∉ O → g x = 0 := fun x hx =>
      Finset.sum_eq_zero fun k _ => by rw [D.efunc_support k x hx, mul_zero]
    have hP := plancherel_L2_support_O hO hg_mem hg_supp
    have h_trans : ∀ p : Euc d, (∫ x : Euc d, star (planeWave O p x) * g x) = Y p q :=
      fun p => h_trans_g_all p q
    have h_norm : (∫ x : Euc d, ‖g x‖ ^ 2) = ρ q := by
      have hint_sq : Integrable (fun x : Euc d => ‖g x‖ ^ 2) volume := by
        have hmul := integrable_mul_of_memLp (memLp_star hg_mem) hg_mem
        have hre : (fun x : Euc d => ‖g x‖ ^ 2) = fun x => (star (g x) * g x).re := by
          ext x; rw [complex_star_mul_self, Complex.ofReal_re]
        rw [hre]; exact Complex.reCLM.integrable_comp hmul
      have h_star_mul : (∫ x : Euc d, star (g x) * g x) = ((ρ q : ℝ) : ℂ) := h_g_star_mul q
      have h_lhs : (∫ x : Euc d, star (g x) * g x) = ((∫ x : Euc d, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
        have heq : (fun x : Euc d => star (g x) * g x) = fun x => ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; exact complex_star_mul_self (g x)
        rw [heq, integral_ofReal_eq hint_sq]
      exact Complex.ofReal_inj.mp (h_lhs.symm.trans h_star_mul)
    simp_rw [h_trans] at hP
    rw [h_norm] at hP
    exact ⟨hP.1, hP.2 ▸ setIntegral_le_integral hP.1 (ae_of_all _ fun _ => sq_nonneg _)⟩
  -- Parseval lower bound for (1 - γ) u_p: ∫_{q ∈ A} |X(p, q)|² dq ≤ P(p, p).re - ρ(p)
  have hX_bound : ∀ p : Euc d,
      Integrable (fun q : Euc d => ‖X p q‖ ^ 2) ∧
      (∫ q in A, ‖X p q‖ ^ 2) ≤ (overlapP O p p).re - ρ p := by
    intro p
    let g : Euc d → ℂ := fun x => ∑ k ∈ I, star (F k p) * D.efunc k x
    let h : Euc d → ℂ := fun x => planeWave O p x - g x
    have hg_mem : MemLp g 2 volume :=
      memLp_finset_sum I fun k _ => (D.efunc_memLp k).const_mul (star (F k p))
    have hh_mem : MemLp h 2 volume := (planeWave_memLp hO p).sub hg_mem
    have hg_supp : ∀ x, x ∉ O → g x = 0 := fun x hx =>
      Finset.sum_eq_zero fun k _ => by rw [D.efunc_support k x hx, mul_zero]
    have hh_supp : ∀ x, x ∉ O → h x = 0 := fun x hx => by
      simp only [h, planeWave, Set.indicator_apply, hx, ↓reduceIte, mul_zero, hg_supp x hx, sub_self]
    have hP := plancherel_L2_support_O hO hh_mem hh_supp
    have h_trans_g : ∀ q : Euc d, (∫ x : Euc d, star (planeWave O q x) * g x) = Y q p :=
      fun q => h_trans_g_all q p
    have h_trans_norm : ∀ q : Euc d,
        ‖∫ x : Euc d, star (planeWave O q x) * h x‖ = ‖X p q‖ := by
      intro q
      have heq : (fun x : Euc d => star (planeWave O q x) * h x) =
          fun x => star (planeWave O q x) * planeWave O p x - star (planeWave O q x) * g x := by
        ext x; simp only [h, mul_sub]
      rw [heq, integral_sub
        (integrable_mul_of_memLp (memLp_star (planeWave_memLp hO q)) (planeWave_memLp hO p))
        (integrable_mul_of_memLp (memLp_star (planeWave_memLp hO q)) hg_mem),
        integral_star_planeWave_mul_planeWave hO q p, h_trans_g q]
      have hstar : star (X p q) = overlapP O q p - Y q p := by
        simp only [X, Y, star_sub, star_overlapP hO p q, star_sum, star_mul, star_star]
      rw [← hstar, norm_star]
    have h_norm : (∫ x : Euc d, ‖h x‖ ^ 2) = (overlapP O p p).re - ρ p := by
      have hint_sq : Integrable (fun x : Euc d => ‖h x‖ ^ 2) volume := by
        have hmul := integrable_mul_of_memLp (memLp_star hh_mem) hh_mem
        have hre : (fun x : Euc d => ‖h x‖ ^ 2) = fun x => (star (h x) * h x).re := by
          ext x; rw [complex_star_mul_self, Complex.ofReal_re]
        rw [hre]; exact Complex.reCLM.integrable_comp hmul
      have huu := integrable_mul_of_memLp (memLp_star (planeWave_memLp hO p)) (planeWave_memLp hO p)
      have hug := integrable_mul_of_memLp (memLp_star (planeWave_memLp hO p)) hg_mem
      have hgu := integrable_mul_of_memLp (memLp_star hg_mem) (planeWave_memLp hO p)
      have hgg := integrable_mul_of_memLp (memLp_star hg_mem) hg_mem
      have huu_sub_hug : Integrable (fun x : Euc d =>
          star (planeWave O p x) * planeWave O p x - star (planeWave O p x) * g x) volume :=
        huu.sub hug
      have hgu_sub_hgg : Integrable (fun x : Euc d =>
          star (g x) * planeWave O p x - star (g x) * g x) volume :=
        hgu.sub hgg
      have h_int_ug : (∫ x : Euc d, star (planeWave O p x) * g x) = ((ρ p : ℝ) : ℂ) := by
        rw [h_trans_g p]
        simp only [Y, ρ, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => complex_star_mul_self (F k p)
      have h_int_gu : (∫ x : Euc d, star (g x) * planeWave O p x) = ((ρ p : ℝ) : ℂ) := by
        have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hug
        have heq_gu : (fun x : Euc d => star (g x) * planeWave O p x) =
            fun x => Complex.conjCLE.toContinuousLinearMap (star (planeWave O p x) * g x) := by
          ext x
          change star (g x) * planeWave O p x = star (star (planeWave O p x) * g x)
          rw [star_mul, star_star]
        rw [heq_gu, hconj, h_int_ug]
        change star ((ρ p : ℝ) : ℂ) = ((ρ p : ℝ) : ℂ)
        simp
      have h_int_gg : (∫ x : Euc d, star (g x) * g x) = ((ρ p : ℝ) : ℂ) := h_g_star_mul p
      have h_star_h : (∫ x : Euc d, star (h x) * h x) = overlapP O p p - ((ρ p : ℝ) : ℂ) := by
        have heq : (fun x : Euc d => star (h x) * h x) =
            fun x => (star (planeWave O p x) * planeWave O p x - star (planeWave O p x) * g x) -
              (star (g x) * planeWave O p x - star (g x) * g x) := by
          ext x; simp only [h, star_sub]; ring
        rw [heq, integral_sub huu_sub_hug hgu_sub_hgg, integral_sub huu hug,
          integral_sub hgu hgg, integral_star_planeWave_mul_planeWave hO p p,
          h_int_ug, h_int_gu, h_int_gg]
        ring
      have h_lhs : (∫ x : Euc d, star (h x) * h x) = ((∫ x : Euc d, ‖h x‖ ^ 2 : ℝ) : ℂ) := by
        have heq : (fun x : Euc d => star (h x) * h x) = fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
          ext x; exact complex_star_mul_self (h x)
        rw [heq, integral_ofReal_eq hint_sq]
      have hre := congrArg Complex.re (h_lhs.symm.trans h_star_h)
      simpa using hre
    simp_rw [h_trans_norm] at hP
    rw [h_norm] at hP
    exact ⟨hP.1, hP.2 ▸ setIntegral_le_integral hP.1 (ae_of_all _ fun _ => sq_nonneg _)⟩
  -- Continuity of X, Y on Euc d × Euc d
  have hY_cont : Continuous (fun pq : Euc d × Euc d => Y pq.1 pq.2) := by
    refine continuous_finset_sum I fun k _ => ?_
    exact (continuous_star.comp ((hF_cont k).comp continuous_snd)).mul
      ((hF_cont k).comp continuous_fst)
  have hP_cont : Continuous (fun pq : Euc d × Euc d => overlapP O pq.1 pq.2) := by
    unfold overlapP
    exact continuous_const.mul ((continuous_hatInd hO).comp (continuous_fst.sub continuous_snd))
  have hX_cont : Continuous (fun pq : Euc d × Euc d => X pq.1 pq.2) := hP_cont.sub hY_cont
  -- Product measure μBA = (volume.restrict B).prod (volume.restrict A)
  let μB : Measure (Euc d) := volume.restrict B
  let μA : Measure (Euc d) := volume.restrict A
  let μBA : Measure (Euc d × Euc d) := μB.prod μA
  let f1 : Euc d × Euc d → ℝ := fun pq => (Λ - ‖pq.1‖ ^ 2) * ‖X pq.1 pq.2‖ ^ 2
  let f2 : Euc d × Euc d → ℝ := fun pq => (‖pq.2‖ ^ 2 - Λ) * ‖Y pq.1 pq.2‖ ^ 2
  have hf1_cont : Continuous f1 :=
    (continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).mul
      ((continuous_norm.comp hX_cont).pow 2)
  have hf2_cont : Continuous f2 :=
    (((continuous_norm.comp continuous_snd).pow 2).sub continuous_const).mul
      ((continuous_norm.comp hY_cont).pow 2)
  -- Integrability and bound of f1 on μBA
  have h_dom1 : Integrable (fun p : Euc d => (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p)) μB := by
    have heq : (fun p : Euc d => (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p)) =
        fun p => (Λ - ‖p‖ ^ 2) * (overlapP O p p).re + (‖p‖ ^ 2 - Λ) * ρ p := by
      ext p; ring
    rw [heq]
    exact h_weyl_int.add hρ_kin_int.integrableOn
  have hf1_int : Integrable f1 μBA := by
    rw [integrable_prod_iff hf1_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p =>
      show Integrable (fun q : Euc d => (Λ - ‖p‖ ^ 2) * ‖X p q‖ ^ 2) (volume.restrict A) from
        (hX_bound p).1.integrableOn.const_mul (Λ - ‖p‖ ^ 2), ?_⟩
    have hmeas : AEStronglyMeasurable (fun p : Euc d => ∫ q : Euc d, ‖f1 (p, q)‖ ∂μA) μB :=
      hf1_cont.norm.aestronglyMeasurable.integral_prod_right'
    refine h_dom1.mono' hmeas (ae_restrict_of_forall_mem hB_meas fun p hp => ?_)
    have hp_lt : ‖p‖ < Real.sqrt Λ := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    have hα : 0 ≤ Λ - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p, Real.sq_sqrt hΛ.le]
    have hnorm_eq : (∫ q : Euc d, ‖f1 (p, q)‖ ∂μA) = (Λ - ‖p‖ ^ 2) * ∫ q in A, ‖X p q‖ ^ 2 := by
      have heq : (fun q : Euc d => ‖f1 (p, q)‖) = fun q => (Λ - ‖p‖ ^ 2) * ‖X p q‖ ^ 2 := by
        ext q; exact Real.norm_of_nonneg (mul_nonneg hα (sq_nonneg _))
      rw [heq, integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
    exact mul_le_mul_of_nonneg_left (hX_bound p).2 hα
  have hf1_le : (∫ pq : Euc d × Euc d, f1 pq ∂μBA) ≤
      ∫ p in B, (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p) := by
    rw [integral_prod f1 hf1_int]
    have h_inner_int : Integrable (fun p : Euc d => ∫ q : Euc d, f1 (p, q) ∂μA) μB :=
      hf1_int.integral_prod_left
    refine integral_mono_ae h_inner_int h_dom1 (ae_restrict_of_forall_mem hB_meas fun p hp => ?_)
    have hp_lt : ‖p‖ < Real.sqrt Λ := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    have hα : 0 ≤ Λ - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p, Real.sq_sqrt hΛ.le]
    change (∫ q in A, (Λ - ‖p‖ ^ 2) * ‖X p q‖ ^ 2) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hX_bound p).2 hα
  -- Integrability and bound of f2 on μBA (via swap to μA.prod μB)
  have h_dom2 : Integrable (fun q : Euc d => (‖q‖ ^ 2 - Λ) * ρ q) μA :=
    hρ_kin_int.integrableOn
  have hf2_swap_int : Integrable (f2 ∘ Prod.swap) (μA.prod μB) := by
    rw [integrable_prod_iff (hf2_cont.comp continuous_swap).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun q =>
      show Integrable (fun p : Euc d => (‖q‖ ^ 2 - Λ) * ‖Y p q‖ ^ 2) (volume.restrict B) from
        (hY_bound q).1.integrableOn.const_mul (‖q‖ ^ 2 - Λ), ?_⟩
    have hmeas : AEStronglyMeasurable (fun q : Euc d => ∫ p : Euc d, ‖(f2 ∘ Prod.swap) (q, p)‖ ∂μB) μA :=
      (hf2_cont.comp continuous_swap).norm.aestronglyMeasurable.integral_prod_right'
    refine h_dom2.mono' hmeas (ae_restrict_of_forall_mem hA_meas fun q hq => ?_)
    have hq_gt : Real.sqrt Λ < ‖q‖ := hq
    have hβ : 0 ≤ ‖q‖ ^ 2 - Λ := by nlinarith [Real.sqrt_nonneg Λ, Real.sq_sqrt hΛ.le, hq_gt]
    have hnorm_eq : (∫ p : Euc d, ‖(f2 ∘ Prod.swap) (q, p)‖ ∂μB) =
        (‖q‖ ^ 2 - Λ) * ∫ p in B, ‖Y p q‖ ^ 2 := by
      have heq : (fun p : Euc d => ‖(f2 ∘ Prod.swap) (q, p)‖) =
          fun p => (‖q‖ ^ 2 - Λ) * ‖Y p q‖ ^ 2 := by
        ext p; exact Real.norm_of_nonneg (mul_nonneg hβ (sq_nonneg _))
      rw [heq, integral_const_mul]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_eq]
    exact mul_le_mul_of_nonneg_left (hY_bound q).2 hβ
  have hf2_int : Integrable f2 μBA := by
    simpa [Function.comp_def] using hf2_swap_int.swap
  have hf2_le : (∫ pq : Euc d × Euc d, f2 pq ∂μBA) ≤ ∫ q in A, (‖q‖ ^ 2 - Λ) * ρ q := by
    rw [integral_prod_symm f2 hf2_int]
    have h_inner_int : Integrable (fun q : Euc d => ∫ p : Euc d, f2 (p, q) ∂μB) μA :=
      hf2_int.integral_prod_right
    refine integral_mono_ae h_inner_int h_dom2 (ae_restrict_of_forall_mem hA_meas fun q hq => ?_)
    have hq_gt : Real.sqrt Λ < ‖q‖ := hq
    have hβ : 0 ≤ ‖q‖ ^ 2 - Λ := by nlinarith [Real.sqrt_nonneg Λ, Real.sq_sqrt hΛ.le, hq_gt]
    change (∫ p in B, (‖q‖ ^ 2 - Λ) * ‖Y p q‖ ^ 2) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hY_bound q).2 hβ
  -- Apply weighted Cauchy on B × A
  let Kker : Euc d × Euc d → ℝ := fun pq =>
    (((Λ - ‖pq.1‖ ^ 2) * (‖pq.2‖ ^ 2 - Λ)) / (‖pq.2‖ ^ 2 - ‖pq.1‖ ^ 2)) * ‖overlapP O pq.1 pq.2‖ ^ 2
  have hKker_meas : Measurable Kker :=
    (((measurable_const.sub ((continuous_norm.comp continuous_fst).measurable.pow_const 2)).mul
      (((continuous_norm.comp continuous_snd).measurable.pow_const 2).sub measurable_const)).div
      (((continuous_norm.comp continuous_snd).measurable.pow_const 2).sub
        ((continuous_norm.comp continuous_fst).measurable.pow_const 2))).mul
      ((continuous_norm.comp hP_cont).measurable.pow_const 2)
  have hμBA_eq : μBA = (volume : Measure (Euc d × Euc d)).restrict (B ×ˢ A) := by
    change (volume.restrict B).prod (volume.restrict A) = (volume.prod volume).restrict (B ×ˢ A)
    simp [Measure.prod_restrict]
  have hBA_meas : MeasurableSet (B ×ˢ A) := hB_meas.prod hA_meas
  have h_cauchy_ae : ∀ᵐ pq ∂μBA, 0 ≤ Kker pq ∧ Kker pq ≤ f1 pq + f2 pq := by
    rw [hμBA_eq]
    refine ae_restrict_of_forall_mem hBA_meas fun pq hpq => ?_
    have hp_lt : ‖pq.1‖ < Real.sqrt Λ := by simpa [B, Metric.mem_ball, dist_zero_right] using hpq.1
    have hq_gt : Real.sqrt Λ < ‖pq.2‖ := hpq.2
    have hα : 0 < Λ - ‖pq.1‖ ^ 2 := by nlinarith [norm_nonneg pq.1, Real.sq_sqrt hΛ.le]
    have hβ : 0 < ‖pq.2‖ ^ 2 - Λ := by nlinarith [Real.sqrt_nonneg Λ, Real.sq_sqrt hΛ.le]
    have hαβ : (Λ - ‖pq.1‖ ^ 2) + (‖pq.2‖ ^ 2 - Λ) = ‖pq.2‖ ^ 2 - ‖pq.1‖ ^ 2 := by ring
    have hXY : X pq.1 pq.2 + Y pq.1 pq.2 = overlapP O pq.1 pq.2 := sub_add_cancel _ _
    have hcw := cauchy_weighted hα hβ (X pq.1 pq.2) (Y pq.1 pq.2)
    rw [hαβ, hXY] at hcw
    refine ⟨?_, hcw⟩
    have hden : 0 < ‖pq.2‖ ^ 2 - ‖pq.1‖ ^ 2 := by linarith
    exact mul_nonneg (div_nonneg (mul_nonneg hα.le hβ.le) hden.le) (sq_nonneg _)
  have hKker_int : Integrable Kker μBA := by
    refine (hf1_int.add hf2_int).mono' hKker_meas.aestronglyMeasurable ?_
    refine h_cauchy_ae.mono fun pq ⟨h0, hle⟩ => ?_
    rw [Real.norm_of_nonneg h0]
    exact hle
  have hKker_le_diff :
      (∫ pq : Euc d × Euc d, Kker pq ∂μBA) ≤
        L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) - ∑ k ∈ I, (Λ - D.eig k) := by
    calc
      (∫ pq : Euc d × Euc d, Kker pq ∂μBA)
        ≤ ∫ pq : Euc d × Euc d, (f1 pq + f2 pq) ∂μBA :=
          integral_mono_ae hKker_int (hf1_int.add hf2_int) (h_cauchy_ae.mono fun _ h => h.2)
      _ = (∫ pq : Euc d × Euc d, f1 pq ∂μBA) + (∫ pq : Euc d × Euc d, f2 pq ∂μBA) :=
          integral_add hf1_int hf2_int
      _ ≤ (∫ p in B, (Λ - ‖p‖ ^ 2) * ((overlapP O p p).re - ρ p)) +
          (∫ q in A, (‖q‖ ^ 2 - Λ) * ρ q) := add_le_add hf1_le hf2_le
      _ = L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) - ∑ k ∈ I, (Λ - D.eig k) := h_split.symm
  -- Rewrite ∫_{B × A} Kker via shear q = p + K and rescaling p = √Λ • p'
  let G : Euc d → Euc d → ℝ := fun p q =>
    if ‖p‖ < Real.sqrt Λ ∧ Real.sqrt Λ < ‖q‖ then Kker (p, q) else 0
  have hG_eq_ind : (fun pq : Euc d × Euc d => G pq.1 pq.2) = (B ×ˢ A).indicator Kker := by
    ext ⟨p, q⟩
    simp only [G, Set.indicator_apply, Set.mem_prod, B, A, Metric.mem_ball, dist_zero_right,
      Set.mem_setOf_eq]
  have hG_int : Integrable (fun pq : Euc d × Euc d => G pq.1 pq.2) (volume.prod volume) := by
    rw [hG_eq_ind]
    rw [hμBA_eq] at hKker_int
    exact (integrable_indicator_iff hBA_meas).mpr hKker_int
  have hG_meas : Measurable (fun pq : Euc d × Euc d => G pq.1 pq.2) := by
    rw [hG_eq_ind]
    exact hKker_meas.indicator hBA_meas
  have hG_shear_meas : Measurable (fun pK : Euc d × Euc d => G pK.1 (pK.1 + pK.2)) :=
    hG_meas.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)).measurable
  have hG_shear_int : Integrable (fun pK : Euc d × Euc d => G pK.1 (pK.1 + pK.2))
      (volume.prod volume) := by
    obtain ⟨h_ae, h_norm⟩ := (integrable_prod_iff hG_meas.aestronglyMeasurable).mp hG_int
    rw [integrable_prod_iff hG_shear_meas.aestronglyMeasurable]
    refine ⟨h_ae.mono fun p hp => hp.comp_add_left p, ?_⟩
    refine h_norm.congr (ae_of_all _ fun p => ?_)
    exact (integral_add_left_eq_self (fun q => ‖G p q‖) p).symm
  have h_eval_Kker :
      (∫ pq : Euc d × Euc d, Kker pq ∂μBA) =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
    have h1 : (∫ pq : Euc d × Euc d, Kker pq ∂μBA) =
        ∫ p : Euc d, ∫ q : Euc d, G p q := by
      rw [hμBA_eq, ← integral_indicator hBA_meas, ← hG_eq_ind]
      exact integral_prod (fun pq => G pq.1 pq.2) hG_int
    have h2 : (∫ p : Euc d, ∫ q : Euc d, G p q) =
        ∫ p : Euc d, ∫ K : Euc d, G p (p + K) := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact (integral_add_left_eq_self (fun q => G p q) p).symm
    have h3 : (∫ p : Euc d, ∫ K : Euc d, G p (p + K)) =
        ∫ K : Euc d, ∫ p : Euc d, G p (p + K) :=
      integral_integral_swap hG_shear_int
    have hpow2 : ((2 * Real.pi) ^ (-(d : ℝ))) ^ 2 = (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have h4 : ∀ K : Euc d, (∫ p : Euc d, G p (p + K)) =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          (‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K)) := by
      intro K
      have h_ov : ∀ p : Euc d, ‖overlapP O p (p + K)‖ ^ 2 =
          (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O K‖ ^ 2 := by
        intro p
        unfold overlapP
        have hsub : p - (p + K) = -K := by abel
        rw [hsub, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hpow2, norm_hatInd_neg hO K]
      have hG_p : (fun p : Euc d => G p (p + K)) = fun p =>
          ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O K‖ ^ 2) *
            (if ‖p‖ < Real.sqrt Λ ∧ Real.sqrt Λ < ‖p + K‖ then
              ((Λ - ‖p‖ ^ 2) * (‖p + K‖ ^ 2 - Λ)) / (‖p + K‖ ^ 2 - ‖p‖ ^ 2)
            else 0) := by
        ext p
        dsimp only [G, Kker]
        split_ifs
        · rw [h_ov p]; ring
        · rw [mul_zero]
      rw [hG_p, integral_const_mul, integral_dirichlet_kernel_eq_W Λ hΛ K]
      ring
    rw [h1, h2, h3]
    simp_rw [h4]
    rw [integral_const_mul]
  rw [htsum_eq]
  linarith [hKker_le_diff, h_eval_Kker]

/-- `σ = 1` case of Theorem 1.1. -/
private lemma thm_1_1_sigma_one
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    (∑' k : ℕ, posPart (Λ - D.eig k)) ≤
      L_const 1 d * Λ ^ (1 + (d : ℝ) / 2) *
        resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by
  obtain ⟨hW_int, h_cor⟩ := cor_2_3_dirichlet d hd O hO D Λ hΛ
  let Winf : ℝ := 2 * unitBallVol d / ((d : ℝ) + 2)
  let τ : ℝ := ((d : ℝ) + 2) / 12
  let c : ℝ := ((d : ℝ) + 2) / (12 * Λ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have h_pt : ∀ K : Euc d,
      Winf * (‖hatInd O K‖ ^ 2 - ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) ≤
        ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
    intro K
    have hW := lem_3_1_W_lower_bound d hd (Real.sqrt Λ⁻¹ • K)
    have hnorm : ‖Real.sqrt Λ⁻¹ • K‖ ^ 2 = Λ⁻¹ * ‖K‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.mpr hΛ.le)]
    have hτ_eq : τ * ‖Real.sqrt Λ⁻¹ • K‖ ^ 2 = c * ‖K‖ ^ 2 := by
      rw [hnorm]; dsimp only [τ, c]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hden : 0 < 1 + c * ‖K‖ ^ 2 := by positivity
    have hfrac : c * ‖K‖ ^ 2 / (1 + c * ‖K‖ ^ 2) = 1 - 1 / (1 + c * ‖K‖ ^ 2) := by
      field_simp [hden.ne']; ring
    dsimp only at hW
    rw [hτ_eq, hfrac] at hW
    have hmul := mul_le_mul_of_nonneg_left hW (sq_nonneg ‖hatInd O K‖)
    have halg : ‖hatInd O K‖ ^ 2 * (Winf * (1 - 1 / (1 + c * ‖K‖ ^ 2))) =
        Winf * (‖hatInd O K‖ ^ 2 - ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) := by
      ring
    linarith
  have h_hat_int := (plancherel_hatInd hO).1
  have h_res_int := resolventForm_integrable hO hc.le
  have h_lhs_int : Integrable (fun K : Euc d =>
      Winf * (‖hatInd O K‖ ^ 2 - ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2))) :=
    (h_hat_int.sub h_res_int).const_mul Winf
  have h_int_le :
      Winf * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) -
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) ≤
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_func (Real.sqrt Λ⁻¹ • K) := by
    have h := integral_mono h_lhs_int hW_int h_pt
    rwa [integral_const_mul, integral_sub h_hat_int h_res_int] at h
  have h2d : (2 * Real.pi) ^ (-(2 * (d : ℝ))) =
      (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  have h_pref_nn : 0 ≤ (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (Real.rpow_pos_of_pos hΛ _).le
  have h_mul := mul_le_mul_of_nonneg_left h_int_le h_pref_nn
  have h_id :
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
        (Winf * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) -
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2))) =
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
        L_const 1 d * Λ ^ (1 + (d : ℝ) / 2) * resolventForm O c := by
    have hvol := (plancherel_hatInd hO).2
    have hL : (2 * Real.pi) ^ (-(d : ℝ)) * Winf = L_const 1 d := (L_const_one_eq d).symm
    unfold resolventForm
    calc
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          (Winf * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) -
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)))
        = ((2 * Real.pi) ^ (-(d : ℝ)) * Winf) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2) *
            Λ ^ (1 + (d : ℝ) / 2) -
          ((2 * Real.pi) ^ (-(d : ℝ)) * Winf) * Λ ^ (1 + (d : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(d : ℝ)) *
              ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) := by
          rw [h2d]; ring
      _ = L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
            L_const 1 d * Λ ^ (1 + (d : ℝ) / 2) *
              ((2 * Real.pi) ^ (-(d : ℝ)) *
                ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)) := by
          rw [hL, hvol]
  change (∑' k : ℕ, posPart (Λ - D.eig k)) ≤
    L_const 1 d * Λ ^ (1 + (d : ℝ) / 2) * resolventForm O c
  linarith [h_cor, h_mul, h_id]

/-- **Theorem 1.1 (`ac:thm:dirichlet`, eq. (1.3))**. -/
theorem thm_1_1_dirichlet_proof
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    (σ Λ : ℝ) (hσ : 1 ≤ σ) (hΛ : 0 < Λ) :
    Summable (fun k : ℕ => posPart (Λ - D.eig k) ^ σ) ∧
    (∑' k : ℕ, posPart (Λ - D.eig k) ^ σ) ≤
      L_const σ d * Λ ^ (σ + (d : ℝ) / 2) *
        resolventForm O (((d : ℝ) + 2) / (12 * Λ)) ∧
    L_const σ d * Λ ^ (σ + (d : ℝ) / 2) *
      resolventForm O (((d : ℝ) + 2) / (12 * Λ)) ≤
      L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) *
        (1 - (d : ℝ) / Real.sqrt (((d : ℝ) + 1) ^ 2 +
          (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2)) := by
  refine ⟨dirichlet_riesz_summable D (by linarith), ?_, ?_⟩
  · -- First inequality: resolvent bound (σ = 1 directly, σ > 1 via Aizenman-Lieb)
    rcases eq_or_lt_of_le hσ with rfl | hσ_gt
    · simp only [Real.rpow_one]
      exact thm_1_1_sigma_one d hd O hO D Λ hΛ
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp D.eig_tendsto Λ)
      have htsum_σ : (∑' k : ℕ, posPart (Λ - D.eig k) ^ σ) =
          ∑ k ∈ Finset.range N, posPart (Λ - D.eig k) ^ σ := by
        refine tsum_eq_sum fun k hk => ?_
        have hge : N ≤ k := by rw [Finset.mem_range] at hk; omega
        have hpos : posPart (Λ - D.eig k) = 0 := by
          unfold posPart; exact max_eq_right (sub_nonpos.mpr (hN k hge))
        rw [hpos, Real.zero_rpow (by linarith)]
      -- Integrability of (Λ - μ)^(σ - 2) * g(μ) on Ioc 0 Λ for bounded measurable g
      have h_rpow_ii : IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (σ - 2)) volume 0 Λ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 := h0.comp_sub_left Λ
        simp only [sub_self, sub_zero] at h1
        first | exact h1 | exact h1.symm
      have h_rpow_on : IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) (Set.Ioc 0 Λ) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le).mp h_rpow_ii
      have h_mul_on : ∀ (g : ℝ → ℝ) (M : ℝ),
          AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 Λ)) →
          (∀ μ ∈ Set.Ioc 0 Λ, 0 ≤ g μ ∧ g μ ≤ M) →
          IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g μ) (Set.Ioc 0 Λ) volume := by
        intro g M hg_meas hg_bd
        refine (h_rpow_on.mul_const M).mono'
          (h_rpow_on.aestronglyMeasurable.mul hg_meas)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_)
        have h1 : 0 ≤ (Λ - μ) ^ (σ - 2) := Real.rpow_nonneg (sub_nonneg.mpr hμ.2) _
        obtain ⟨hg0, hgM⟩ := hg_bd μ hμ
        rw [Real.norm_of_nonneg (mul_nonneg h1 hg0)]
        exact mul_le_mul_of_nonneg_left hgM h1
      have h_term_ii : ∀ k : ℕ,
          IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * posPart (μ - D.eig k)) volume 0 Λ := by
        intro k
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le]
        have hc : Continuous (fun μ : ℝ => posPart (μ - D.eig k)) :=
          (continuous_id.sub continuous_const).max continuous_const
        refine h_mul_on _ Λ hc.aestronglyMeasurable fun μ hμ => ⟨le_max_right _ _, ?_⟩
        unfold posPart
        exact max_le (by linarith [D.eig_pos k, hμ.2]) hΛ.le
      have h_lhs_eq :
          (∑ k ∈ Finset.range N, posPart (Λ - D.eig k) ^ σ) =
            σ * (σ - 1) * ∫ μ in Set.Ioc 0 Λ,
              (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k)) := by
        have h_al : ∀ k ∈ Finset.range N,
            posPart (Λ - D.eig k) ^ σ =
              σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * posPart (μ - D.eig k) :=
          fun k _ => aizenman_lieb_pointwise hσ_gt hΛ (D.eig_pos k).le
        rw [Finset.sum_congr rfl h_al, ← Finset.mul_sum,
          ← intervalIntegral.integral_finset_sum fun k _ => h_term_ii k,
          intervalIntegral.integral_of_le hΛ.le]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun μ _ => ?_
        rw [Finset.mul_sum]
      have h_int_L :
          IntegrableOn (fun μ : ℝ =>
            (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k)))
            (Set.Ioc 0 Λ) volume := by
        have heq : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k))) =
            fun μ => ∑ k ∈ Finset.range N, (Λ - μ) ^ (σ - 2) * posPart (μ - D.eig k) := by
          ext μ; rw [Finset.mul_sum]
        rw [heq]
        exact integrable_finset_sum (Finset.range N) fun k _ =>
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hΛ.le).mp (h_term_ii k)
      have h_int_weyl :
          IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2)))
            (Set.Ioc 0 Λ) volume := by
        have hc : Continuous (fun μ : ℝ => L_const 1 d * μ ^ (1 + (d : ℝ) / 2)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by positivity))
        refine h_mul_on _ (L_const 1 d * Λ ^ (1 + (d : ℝ) / 2)) hc.aestronglyMeasurable fun μ hμ => ?_
        refine ⟨mul_nonneg (L_const_pos 1 (by norm_num) d).le (Real.rpow_nonneg hμ.1.le _), ?_⟩
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hμ.1.le hμ.2 (by positivity)) (L_const_pos 1 (by norm_num) d).le
      have h_pt_le : ∀ μ ∈ Set.Ioc 0 Λ,
          (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k)) ≤
            ((Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) *
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by
        intro μ hμ
        have hμ_pos : 0 < μ := hμ.1
        have hsum_eq : (∑ k ∈ Finset.range N, posPart (μ - D.eig k)) =
            ∑' k : ℕ, posPart (μ - D.eig k) := by
          symm
          refine tsum_eq_sum fun k hk => ?_
          have hge : N ≤ k := by rw [Finset.mem_range] at hk; omega
          have hle : μ ≤ D.eig k := le_trans hμ.2 (hN k hge)
          unfold posPart; exact max_eq_right (sub_nonpos.mpr hle)
        have h_one := thm_1_1_sigma_one d hd O hO D μ hμ_pos
        have h_res_mono :
            resolventForm O (((d : ℝ) + 2) / (12 * μ)) ≤
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by
          refine resolventForm_antitone hO (by positivity) ?_
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hμ.2])
        have h_s : (∑ k ∈ Finset.range N, posPart (μ - D.eig k)) ≤
            L_const 1 d * μ ^ (1 + (d : ℝ) / 2) *
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by
          rw [hsum_eq]
          exact h_one.trans (mul_le_mul_of_nonneg_left h_res_mono
            (mul_nonneg (L_const_pos 1 (by norm_num) d).le (Real.rpow_nonneg hμ_pos.le _)))
        have h1 : 0 ≤ (Λ - μ) ^ (σ - 2) := Real.rpow_nonneg (sub_nonneg.mpr hμ.2) _
        calc
          (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k))
            ≤ (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2) *
                resolventForm O (((d : ℝ) + 2) / (12 * Λ))) :=
              mul_le_mul_of_nonneg_left h_s h1
          _ = ((Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) *
                resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by ring
      have h_int_R :
          IntegrableOn (fun μ : ℝ =>
            ((Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) *
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)))
            (Set.Ioc 0 Λ) volume :=
        h_int_weyl.mul_const _
      have h_int_mono :=
        setIntegral_mono_on h_int_L h_int_R measurableSet_Ioc h_pt_le
      have h_weyl_ii :
          (∫ μ in Set.Ioc 0 Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) =
            ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2)) :=
        (intervalIntegral.integral_of_le hΛ.le).symm
      rw [integral_mul_const, h_weyl_ii] at h_int_mono
      have h_pref : 0 ≤ σ * (σ - 1) := by nlinarith
      calc
        (∑' k : ℕ, posPart (Λ - D.eig k) ^ σ)
          = σ * (σ - 1) * ∫ μ in Set.Ioc 0 Λ,
              (Λ - μ) ^ (σ - 2) * (∑ k ∈ Finset.range N, posPart (μ - D.eig k)) := by
            rw [htsum_σ, h_lhs_eq]
        _ ≤ σ * (σ - 1) *
              ((∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) *
                resolventForm O (((d : ℝ) + 2) / (12 * Λ))) :=
            mul_le_mul_of_nonneg_left h_int_mono h_pref
        _ = (σ * (σ - 1) *
              ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) *
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by ring
        _ = L_const σ d * Λ ^ (σ + (d : ℝ) / 2) *
              resolventForm O (((d : ℝ) + 2) / (12 * Λ)) := by
            rw [aizenman_lieb_weyl_const (by omega) hσ_gt hΛ]
  · -- Second inequality: ball rearrangement bound via Lemma 5.1
    let m : ℝ := Real.sqrt (12 * Λ / ((d : ℝ) + 2))
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
    have hm_sq : m ^ 2 = 12 * Λ / ((d : ℝ) + 2) := Real.sq_sqrt (by positivity)
    have h_inv : m⁻¹ ^ 2 = ((d : ℝ) + 2) / (12 * Λ) := by
      rw [inv_pow, hm_sq, inv_div]
    have h_rad :
        4 * (m * equivRadius O) ^ 2 + ((d : ℝ) + 1) ^ 2 =
          ((d : ℝ) + 1) ^ 2 + (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2 := by
      rw [mul_pow, hm_sq]; ring
    have h_ball := lem_5_1_ball d hd O hO hRiesz B hm_pos
    rw [h_inv, h_rad] at h_ball
    have hpref : 0 ≤ L_const σ d * Λ ^ (σ + (d : ℝ) / 2) :=
      mul_nonneg (L_const_pos σ (by linarith) d).le (Real.rpow_pos_of_pos hΛ _).le
    calc
      L_const σ d * Λ ^ (σ + (d : ℝ) / 2) *
          resolventForm O (((d : ℝ) + 2) / (12 * Λ))
        ≤ L_const σ d * Λ ^ (σ + (d : ℝ) / 2) *
            (vol O * (1 - (d : ℝ) / Real.sqrt (((d : ℝ) + 1) ^ 2 +
              (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2))) :=
          mul_le_mul_of_nonneg_left h_ball hpref
      _ = L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) *
            (1 - (d : ℝ) / Real.sqrt (((d : ℝ) + 1) ^ 2 +
              (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2)) := by ring

end PolyaSums

end
