-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.IntegralW
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sections 2.3, 2.4, 4.2, and 4.3: Neumann Pair Inequality, Momentum Tail (Lemma 4.1), and Theorem 1.2

Proves:
- **Proposition 2.2** (`prop_2_2_neumann`): `2A - A²` trial operator bound (eq. (2.6))
- **Corollary 2.3 (Neumann, eq. (2.11))** (`cor_2_3_neumann`): exact reduction `W_∞ - F(k) = W_N(k)`
- **Lemma 4.1** (`lem_4_1_tail` and `lem_4_1_inf_perimeter`): long momentum tail
  `∫_{|K|>R} |hatInd O K|² dK ≥ c_d min(|O|, |O|^{(d-1)/d} / R)` and divergence when `Per(O) = ∞`
- **Theorem 1.2** (`thm_1_2_neumann_proof`): Neumann Riesz-mean remainder bound for all `σ ≥ 1`
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform ContDiff

namespace PolyaSums

/-- `hatInd O` is continuous on `Euc d` whenever `volume O < ⊤`. -/
private lemma continuous_hatInd {d : ℕ} {O : Set (Euc d)} (hOfin : volume O < ⊤) :
    Continuous (hatInd O) := by
  rw [continuous_iff_seqContinuous]
  intro u K hu
  unfold hatInd
  apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Euc d => (1 : ℝ))
  · intro n
    have hcont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (inner ℝ (u n) x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    exact hcont.aestronglyMeasurable
  · exact integrableOn_const hOfin.ne
  · intro n
    refine Eventually.of_forall fun x => ?_
    have : (-Complex.I * (inner ℝ (u n) x : ℂ)) = (-(inner ℝ (u n) x) : ℝ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  · refine Eventually.of_forall fun x => ?_
    have hcont : Continuous (fun K' : Euc d => Complex.exp (-Complex.I * (inner ℝ K' x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
    exact hcont.continuousAt.tendsto.comp hu

/-- Relation between `hatInd O` and the `L¹` Fourier transform `𝓕`:
`hatInd O ((2 * π) • ξ) = 𝓕 (O.indicator 1) ξ`. -/
private lemma hatInd_two_pi_smul_eq_fourier {d : ℕ} {O : Set (Euc d)}
    (hOm : MeasurableSet O) (ξ : Euc d) :
    hatInd O ((2 * Real.pi) • ξ) =
      𝓕 (O.indicator (fun _ => (1 : ℂ))) ξ := by
  unfold hatInd
  rw [Real.fourier_eq, ← MeasureTheory.integral_indicator hOm]
  congr 1
  ext x
  by_cases hx : x ∈ O
  · simp only [Set.indicator_of_mem hx, Circle.smul_def, Real.fourierChar_apply, mul_one]
    congr 1
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    push_cast
    ring
  · simp only [Set.indicator_of_notMem hx, smul_zero]

/-- On `L¹ ∩ L²`, the `L²` Fourier transform `𝓕 (hL2.toLp f)` agrees a.e. with the `L¹`
Fourier integral `𝓕 f`. -/
private lemma coeFn_fourier_toLp_ae_eq {d : ℕ} {f : Euc d → ℂ}
    (hL1 : Integrable f volume) (hL2 : MemLp f 2 volume) :
    ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕 f := by
  set F₂ : Euc d → ℂ := ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ)
  have hF₁_cont : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc d)) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hL1
  have hloc : LocallyIntegrable (fun ξ : Euc d => F₂ ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp (𝓕 (hL2.toLp f))).locallyIntegrable (by norm_num)).sub hF₁_cont.locallyIntegrable
  have hzero : (fun ξ : Euc d => F₂ ξ - 𝓕 f ξ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : SchwartzMap (Euc d) ℂ := hg₁.toSchwartzMap hg₂
    have hψ_apply : ∀ ξ : Euc d, ψ ξ = (g ξ : ℂ) := fun _ => rfl
    have h1_int : Integrable (fun ξ : Euc d => g ξ • F₂ ξ) volume := by
      have hψ_L2 : MemLp (fun ξ : Euc d => ψ ξ) 2 volume := ψ.memLp 2 volume
      have hmul : Integrable (fun ξ : Euc d => ψ ξ • F₂ ξ) volume :=
        hψ_L2.integrable_mul (Lp.memLp (𝓕 (hL2.toLp f)))
      refine hmul.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [hψ_apply, Complex.real_smul, smul_eq_mul]
    have h2_int : Integrable (fun ξ : Euc d => g ξ • 𝓕 f ξ) volume := by
      have hcont_g : Continuous (fun ξ : Euc d => g ξ • 𝓕 f ξ) :=
        hg_smooth.continuous.smul hF₁_cont
      exact hcont_g.integrable_of_hasCompactSupport (hg_cpt.smul_right)
    have hsub : (∫ ξ : Euc d, g ξ • (F₂ ξ - 𝓕 f ξ)) =
        (∫ ξ : Euc d, g ξ • F₂ ξ) - (∫ ξ : Euc d, g ξ • 𝓕 f ξ) := by
      simp_rw [smul_sub]
      exact integral_sub h1_int h2_int
    rw [hsub, sub_eq_zero]
    have hL : (∫ ξ : Euc d, g ξ • F₂ ξ) =
        ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      congr 1
    have hR : ((𝓕 (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ =
        ∫ x : Euc d, (𝓕 (ψ : Euc d → ℂ) x) • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq (hL2.toLp f),
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hL2.coeFn_toLp.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      rfl
    have hflip : (∫ x : Euc d, (𝓕 (ψ : Euc d → ℂ) x) • f x) =
        ∫ ξ : Euc d, (ψ ξ) • 𝓕 f ξ := by
      have hfl := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euc d))
        Real.continuous_fourierChar continuous_inner (ψ.integrable (μ := volume)) hL1
      have hLflip : (innerₗ (Euc d)).flip = innerₗ (Euc d) := by
        ext x y; exact real_inner_comm x y
      rw [hLflip] at hfl
      exact hfl
    rw [hL, hR, hflip]
    congr 1
  exact hzero.mono fun ξ hξ => sub_eq_zero.mp hξ

/-- Plancherel identity for `hatInd O`: `(2π)^{-d} ∫ K, ‖hatInd O K‖² dK = vol O`
and `‖hatInd O ·‖²` is integrable on `Euc d`. -/
theorem integrable_and_plancherel_hatInd {d : ℕ} {O : Set (Euc d)}
    (hOm : MeasurableSet O) (hOfin : volume O < ⊤) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2) ∧
    (2 * Real.pi) ^ (-(d : ℝ)) * (∫ K : Euc d, ‖hatInd O K‖ ^ 2) = vol O := by
  let g : Euc d → ℂ := O.indicator (fun _ => (1 : ℂ))
  have hg_L1 : Integrable g volume := (integrableOn_const hOfin.ne).integrable_indicator hOm
  have hg_L2 : MemLp g 2 volume := memLp_indicator_const 2 hOm.nullMeasurableSet (1 : ℂ) (Or.inr hOfin.ne)
  have hae : ((𝓕 (hg_L2.toLp g) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕 g :=
    coeFn_fourier_toLp_ae_eq hg_L1 hg_L2
  have hmem_F : MemLp (𝓕 g) 2 volume :=
    (Lp.memLp (𝓕 (hg_L2.toLp g))).ae_eq hae
  have hInt_F : Integrable (fun ξ : Euc d => ‖𝓕 g ξ‖ ^ 2) volume :=
    hmem_F.integrable_norm_pow (by norm_num)
  have hnorm_sq : (∫ ξ : Euc d, ‖𝓕 g ξ‖ ^ 2) = vol O := by
    have hplanch : ‖𝓕 (hg_L2.toLp g)‖ ^ 2 = ‖hg_L2.toLp g‖ ^ 2 := by
      rw [Lp.norm_fourier_eq]
    have hlhs : ‖𝓕 (hg_L2.toLp g)‖ ^ 2 = ∫ ξ : Euc d, ‖𝓕 g ξ‖ ^ 2 := by
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 (hg_L2.toLp g))
      rw [L2.inner_def] at h1
      have h2 : (∫ ξ : Euc d, @inner ℂ ℂ _
          (((𝓕 (hg_L2.toLp g) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) ξ)
          (((𝓕 (hg_L2.toLp g) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) ξ)) =
          ((∫ ξ : Euc d, ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [show ((∫ ξ : Euc d, ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) = ∫ ξ : Euc d, ((‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hInt_F).symm]
        refine integral_congr_ae (hae.mono fun ξ hξ => ?_)
        dsimp only
        rw [hξ]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (𝓕 g ξ)).trans (by simp)
      have hc : ((‖𝓕 (hg_L2.toLp g)‖ ^ 2 : ℝ) : ℂ) = ((∫ ξ : Euc d, ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← h2, h1]; simp
      exact Complex.ofReal_injective hc
    have hrhs : ‖hg_L2.toLp g‖ ^ 2 = vol O := by
      have hg_norm_sq : Integrable (fun x : Euc d => ‖g x‖ ^ 2) volume :=
        hg_L2.integrable_norm_pow (by norm_num)
      have hae_g : ((hg_L2.toLp g : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] g :=
        hg_L2.coeFn_toLp
      have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hg_L2.toLp g)
      rw [L2.inner_def] at h1
      have h2 : (∫ x : Euc d, @inner ℂ ℂ _
          (((hg_L2.toLp g : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) x)
          (((hg_L2.toLp g : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) x)) =
          ((∫ x : Euc d, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
        rw [show ((∫ x : Euc d, ‖g x‖ ^ 2 : ℝ) : ℂ) = ∫ x : Euc d, ((‖g x‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hg_norm_sq).symm]
        refine integral_congr_ae (hae_g.mono fun x hx => ?_)
        dsimp only
        rw [hx]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g x)).trans (by simp)
      have hc : ((‖hg_L2.toLp g‖ ^ 2 : ℝ) : ℂ) = ((∫ x : Euc d, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← h2, h1]; simp
      have hreal : ‖hg_L2.toLp g‖ ^ 2 = ∫ x : Euc d, ‖g x‖ ^ 2 := Complex.ofReal_injective hc
      rw [hreal]
      have hfun_eq : (fun x : Euc d => ‖g x‖ ^ 2) = O.indicator (1 : Euc d → ℝ) := by
        ext x
        by_cases hx : x ∈ O
        · simp [g, hx]
        · simp [g, hx]
      rw [hfun_eq, MeasureTheory.integral_indicator_one hOm]
      rfl
    linarith
  -- Rescale `K = (2 * Real.pi) • ξ`
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  have hhat_eq : (fun K : Euc d => ‖hatInd O K‖ ^ 2) =
      (fun K : Euc d => ‖𝓕 g ((2 * Real.pi)⁻¹ • K)‖ ^ 2) := by
    ext K
    have : K = (2 * Real.pi) • ((2 * Real.pi)⁻¹ • K) := by
      rw [smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul]
    conv_lhs => rw [this, hatInd_two_pi_smul_eq_fourier hOm]
  rw [hhat_eq]
  have hInt_scaled : Integrable (fun K : Euc d => ‖𝓕 g ((2 * Real.pi)⁻¹ • K)‖ ^ 2) volume :=
    hInt_F.comp_smul (inv_ne_zero h2pi_ne)
  refine ⟨hInt_scaled, ?_⟩
  rw [MeasureTheory.Measure.integral_comp_smul volume (fun ξ : Euc d => ‖𝓕 g ξ‖ ^ 2) (2 * Real.pi)⁻¹,
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr h2pi_pos) d)),
    inv_pow, inv_inv, smul_eq_mul, hnorm_sq]
  have hrpow : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add h2pi_pos, neg_add_cancel,
      Real.rpow_zero]
  calc (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ d * vol O)
      = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) * vol O := by ring
    _ = vol O := by rw [hrpow, one_mul]

/-- Unit spherical lens `{m : Euc d | ‖m - k/2‖ < 1 ∧ ‖m + k/2‖ < 1}`. -/
def lensSet {d : ℕ} (k : Euc d) : Set (Euc d) :=
  {m : Euc d | ‖m - (1 / 2 : ℝ) • k‖ < 1 ∧ ‖m + (1 / 2 : ℝ) • k‖ < 1}

/-- Volume of the unit spherical lens `lensSet k`. -/
def lensVol {d : ℕ} (k : Euc d) : ℝ :=
  (volume (lensSet k)).toReal

/-- Energy integral `∫_{lensSet k} (1 - ‖m‖² + ‖k‖²/4) dm`. -/
def lensEnergy {d : ℕ} (k : Euc d) : ℝ :=
  ∫ m in lensSet k, (1 - ‖m‖ ^ 2 + ‖k‖ ^ 2 / 4)

/-- Auxiliary kernel `F(k) = ∫_{‖m - k/2‖ < 1 ∧ ‖m + k/2‖ < 1} (1 - ‖m‖² + ‖k‖²/4) dm`. -/
private def F_neumann {d : ℕ} (k : Euc d) : ℝ :=
  ∫ m in {m : Euc d | ‖m - (1 / 2 : ℝ) • k‖ < 1 ∧ ‖m + (1 / 2 : ℝ) • k‖ < 1},
    (1 - ‖m‖ ^ 2 + ‖k‖ ^ 2 / 4)

private lemma F_neumann_eq_lensEnergy {d : ℕ} (k : Euc d) : F_neumann k = lensEnergy k :=
  rfl

private lemma measurableSet_lensSet {d : ℕ} (k : Euc d) : MeasurableSet (lensSet k) :=
  (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet.inter
    (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const).measurableSet

private lemma lensSet_subset_unitBall {d : ℕ} (k : Euc d) :
    lensSet k ⊆ Metric.ball (0 : Euc d) 1 := by
  intro m hm
  rw [Metric.mem_ball, dist_zero_right]
  have hm_eq : m = (1 / 2 : ℝ) • (m - (1 / 2 : ℝ) • k) + (1 / 2 : ℝ) • (m + (1 / 2 : ℝ) • k) := by
    ext i; simp; ring
  calc ‖m‖ = ‖(1 / 2 : ℝ) • (m - (1 / 2 : ℝ) • k) + (1 / 2 : ℝ) • (m + (1 / 2 : ℝ) • k)‖ := by
        rw [← hm_eq]
    _ ≤ ‖(1 / 2 : ℝ) • (m - (1 / 2 : ℝ) • k)‖ + ‖(1 / 2 : ℝ) • (m + (1 / 2 : ℝ) • k)‖ :=
        norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖m - (1 / 2 : ℝ) • k‖ + (1 / 2 : ℝ) * ‖m + (1 / 2 : ℝ) • k‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    _ < (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith [hm.1, hm.2]
    _ = 1 := by norm_num

private lemma volume_lensSet_lt_top {d : ℕ} (k : Euc d) : volume (lensSet k) < ⊤ :=
  lt_of_le_of_lt (measure_mono (lensSet_subset_unitBall k)) measure_ball_lt_top

private lemma lensSet_eq_empty_of_two_le {d : ℕ} {k : Euc d} (hk : 2 ≤ ‖k‖) :
    lensSet k = ∅ := by
  ext m
  simp only [lensSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have htri : ‖k‖ ≤ ‖m + (1 / 2 : ℝ) • k‖ + ‖m - (1 / 2 : ℝ) • k‖ := by
    have hk_eq : k = (m + (1 / 2 : ℝ) • k) - (m - (1 / 2 : ℝ) • k) := by
      ext i; simp; ring
    calc ‖k‖ = ‖(m + (1 / 2 : ℝ) • k) - (m - (1 / 2 : ℝ) • k)‖ := by rw [← hk_eq]
      _ ≤ ‖m + (1 / 2 : ℝ) • k‖ + ‖m - (1 / 2 : ℝ) • k‖ := norm_sub_le _ _
  linarith

private lemma F_neumann_eq_zero_of_two_le {d : ℕ} {k : Euc d} (hk : 2 ≤ ‖k‖) :
    F_neumann k = 0 := by
  rw [F_neumann_eq_lensEnergy, lensEnergy, lensSet_eq_empty_of_two_le hk,
    MeasureTheory.setIntegral_empty]

theorem lensVol_nonneg {d : ℕ} (k : Euc d) : 0 ≤ lensVol k :=
  ENNReal.toReal_nonneg

theorem lensEnergy_nonneg {d : ℕ} (k : Euc d) : 0 ≤ lensEnergy k := by
  unfold lensEnergy
  refine setIntegral_nonneg (measurableSet_lensSet k) (fun m hm => ?_)
  have hlt : ‖m‖ < 1 := by
    have := lensSet_subset_unitBall k hm
    rwa [Metric.mem_ball, dist_zero_right] at this
  have hsq : ‖m‖ ^ 2 < 1 := by nlinarith [norm_nonneg m]
  linarith [div_nonneg (sq_nonneg ‖k‖) (by norm_num : (0 : ℝ) ≤ 4)]

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `v`. -/
private def householderRefl {d : ℕ} (v : Euc d) (hv : v ≠ 0) :
    Euc d ≃ₗᵢ[ℝ] Euc d := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  let f : Euc d → Euc d := fun x => x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v
  have hf_inner : ∀ x : Euc d, inner ℝ v (f x) = -inner ℝ v x := by
    intro x
    dsimp [f]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hv2]
    ring
  have hf_inv : ∀ x : Euc d, f (f x) = x := by
    intro x
    dsimp [f]
    rw [hf_inner x]
    have hcoeff : 2 * (-inner ℝ v x) / ‖v‖ ^ 2 = -(2 * inner ℝ v x / ‖v‖ ^ 2) := by ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  refine
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv
      map_add' := fun x y => by
        dsimp [f]
        rw [inner_add_right]
        have : 2 * (inner ℝ v x + inner ℝ v y) / ‖v‖ ^ 2 =
            2 * inner ℝ v x / ‖v‖ ^ 2 + 2 * inner ℝ v y / ‖v‖ ^ 2 := by ring
        rw [this, add_smul]
        abel
      map_smul' := fun c x => by
        dsimp [f]
        rw [inner_smul_right]
        have : 2 * (c * inner ℝ v x) / ‖v‖ ^ 2 = c * (2 * inner ℝ v x / ‖v‖ ^ 2) := by ring
        rw [this, mul_smul, smul_sub]
      norm_map' := fun x => by
        have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
          dsimp [f]
          rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
            inner_smul_right, real_inner_comm x v]
          field_simp [hv2]
          ring
        change ‖f x‖ = ‖x‖
        nlinarith [norm_nonneg (f x), norm_nonneg x] }

private lemma norm_single_zero_one (n : ℕ) :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))]

/-- Existence of a linear isometry sending `k` to `‖k‖ • e₁`. -/
private lemma exists_rot_to_single_zero {n : ℕ} (k : Euc (n + 1)) :
    ∃ R : Euc (n + 1) ≃ₗᵢ[ℝ] Euc (n + 1),
      R k = ‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1)) := by
  let e₁ : Euc (n + 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := norm_single_zero_one n
  by_cases hk : k = 0
  · subst hk
    exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  · have hkn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
    let u : Euc (n + 1) := ‖k‖⁻¹ • k
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hkn]
    have hk_eq : k = ‖k‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hkn]
    by_cases hue : u = e₁
    · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
      change k = ‖k‖ • e₁
      calc k = ‖k‖ • u := hk_eq
        _ = ‖k‖ • e₁ := by rw [hue]
    · have hv : u - e₁ ≠ 0 := sub_ne_zero.mpr hue
      refine ⟨householderRefl (u - e₁) hv, ?_⟩
      have hRu : householderRefl (u - e₁) hv u = e₁ := by
        change u - (2 * inner ℝ (u - e₁) u / ‖u - e₁‖ ^ 2) • (u - e₁) = e₁
        have hv2 : ‖u - e₁‖ ^ 2 = 2 * inner ℝ (u - e₁) u := by
          rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
            real_inner_comm e₁ u, hu_norm, he₁_norm]
          ring
        have hv2_ne : ‖u - e₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
        rw [← hv2, div_self hv2_ne, one_smul, sub_sub_cancel]
      calc householderRefl (u - e₁) hv k
          = householderRefl (u - e₁) hv (‖k‖ • u) := congrArg (householderRefl (u - e₁) hv) hk_eq
        _ = ‖k‖ • householderRefl (u - e₁) hv u := map_smul _ _ _
        _ = ‖k‖ • e₁ := by rw [hRu]

private lemma lensVol_rot_invariant {n : ℕ} (k : Euc (n + 1)) :
    lensVol k = lensVol (‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) := by
  obtain ⟨R, hRk⟩ := exists_rot_to_single_zero k
  unfold lensVol
  have hpre : R ⁻¹' lensSet (‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) = lensSet k := by
    ext m
    simp only [Set.mem_preimage, lensSet, Set.mem_setOf_eq, ← hRk]
    rw [← map_smul, ← map_sub, ← map_add, R.norm_map, R.norm_map]
  have hmeas := R.measurePreserving.measure_preimage
    (measurableSet_lensSet (‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1)))).nullMeasurableSet
  rw [hpre] at hmeas
  rw [hmeas]

private lemma lensEnergy_rot_invariant {n : ℕ} (k : Euc (n + 1)) :
    lensEnergy k = lensEnergy (‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) := by
  obtain ⟨R, hRk⟩ := exists_rot_to_single_zero k
  let k' : Euc (n + 1) := ‖k‖ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))
  have hk'_norm : ‖k'‖ = ‖k‖ := by
    dsimp only [k']
    rw [← hRk, R.norm_map]
  unfold lensEnergy
  rw [← integral_indicator (measurableSet_lensSet k),
    ← integral_indicator (measurableSet_lensSet k')]
  conv_rhs => rw [← R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding]
  congr 1
  ext m
  have hmem : R m ∈ lensSet k' ↔ m ∈ lensSet k := by
    simp only [lensSet, Set.mem_setOf_eq, k', ← hRk]
    rw [← map_smul, ← map_sub, ← map_add, R.norm_map, R.norm_map]
  by_cases hm : m ∈ lensSet k
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mpr hm), R.norm_map, hk'_norm]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem.mp hm)]

/-- Coordinate splitting `ℝ × Euc n ≃ᵐ Euc (n + 1)` preserving Lebesgue measure. -/
private def lensSplitEquiv (n : ℕ) : ℝ × Euc n ≃ᵐ Euc (n + 1) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma lensSplitEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (lensSplitEquiv n) (volume.prod volume) volume := by
  unfold lensSplitEquiv
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).symm
  exact (h3.comp h2).comp h1

private lemma lensSplitEquiv_norm_sq (n : ℕ) (x : ℝ) (y : Euc n) :
    ‖lensSplitEquiv n (x, y)‖ ^ 2 = x ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private lemma lensSplitEquiv_apply_zero (n : ℕ) (x : ℝ) (y : Euc n) :
    (lensSplitEquiv n (x, y)).ofLp 0 = x :=
  rfl

private lemma lensSplitEquiv_apply_succ (n : ℕ) (x : ℝ) (y : Euc n) (i : Fin n) :
    (lensSplitEquiv n (x, y)).ofLp i.succ = y.ofLp i :=
  rfl

private lemma lensSplitEquiv_add_single_zero (n : ℕ) (x s : ℝ) (y : Euc n) :
    lensSplitEquiv n (x, y) + s • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1)) =
      lensSplitEquiv n (x + s, y) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [lensSplitEquiv_apply_zero]
  · intro j
    simp [lensSplitEquiv_apply_succ, Fin.succ_ne_zero]

private lemma lensSplitEquiv_sub_single_zero (n : ℕ) (x s : ℝ) (y : Euc n) :
    lensSplitEquiv n (x, y) - s • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1)) =
      lensSplitEquiv n (x - s, y) := by
  have h := lensSplitEquiv_add_single_zero n x (-s) y
  rw [neg_smul, ← sub_eq_add_neg] at h
  simpa [sub_eq_add_neg] using h

private lemma mem_lensSet_split_iff {n : ℕ} {κ : ℝ} (hκ0 : 0 ≤ κ) (x : ℝ) (y : Euc n) :
    lensSplitEquiv n (x, y) ∈
      lensSet (κ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) ↔
    (|x| < 1 - κ / 2 ∧ y ∈ Metric.ball (0 : Euc n) (Real.sqrt (1 - (|x| + κ / 2) ^ 2))) := by
  simp only [lensSet, Set.mem_setOf_eq, smul_smul, Metric.mem_ball, dist_zero_right]
  have hmul : (1 / 2 : ℝ) * κ = κ / 2 := by ring
  rw [hmul, lensSplitEquiv_sub_single_zero, lensSplitEquiv_add_single_zero]
  have h1 : ‖lensSplitEquiv n (x - κ / 2, y)‖ < 1 ↔ (x - κ / 2) ^ 2 + ‖y‖ ^ 2 < 1 := by
    rw [← lensSplitEquiv_norm_sq]
    exact ⟨fun h => by nlinarith [norm_nonneg (lensSplitEquiv n (x - κ / 2, y))],
      fun h => by nlinarith [norm_nonneg (lensSplitEquiv n (x - κ / 2, y))]⟩
  have h2 : ‖lensSplitEquiv n (x + κ / 2, y)‖ < 1 ↔ (x + κ / 2) ^ 2 + ‖y‖ ^ 2 < 1 := by
    rw [← lensSplitEquiv_norm_sq]
    exact ⟨fun h => by nlinarith [norm_nonneg (lensSplitEquiv n (x + κ / 2, y))],
      fun h => by nlinarith [norm_nonneg (lensSplitEquiv n (x + κ / 2, y))]⟩
  rw [h1, h2]
  have hmax : ((x - κ / 2) ^ 2 + ‖y‖ ^ 2 < 1 ∧ (x + κ / 2) ^ 2 + ‖y‖ ^ 2 < 1) ↔
      (|x| + κ / 2) ^ 2 + ‖y‖ ^ 2 < 1 := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      constructor
      · exact fun h => h.2
      · intro h; refine ⟨?_, h⟩; nlinarith
    · rw [abs_of_neg hx]
      have hsq : (-x + κ / 2) ^ 2 = (x - κ / 2) ^ 2 := by ring
      rw [hsq]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; nlinarith
  rw [hmax]
  constructor
  · intro h
    have hlt1 : (|x| + κ / 2) ^ 2 < 1 := by linarith [sq_nonneg ‖y‖]
    have hnn : 0 ≤ |x| + κ / 2 := by positivity
    have hlt : |x| + κ / 2 < 1 := by nlinarith
    refine ⟨by linarith, ?_⟩
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rintro ⟨hx, hy⟩
    have hnn : 0 ≤ |x| + κ / 2 := by positivity
    have hlt : |x| + κ / 2 < 1 := by linarith
    have h1_pos : 0 ≤ 1 - (|x| + κ / 2) ^ 2 := by nlinarith
    have hy2 : ‖y‖ ^ 2 < Real.sqrt (1 - (|x| + κ / 2) ^ 2) ^ 2 := by
      nlinarith [norm_nonneg y, Real.sqrt_nonneg (1 - (|x| + κ / 2) ^ 2)]
    rw [Real.sq_sqrt h1_pos] at hy2
    linarith

private lemma integral_Ioo_even_shift {a κ : ℝ} (ha : 0 < a) (hκa : a + κ / 2 = 1)
    {h : ℝ → ℝ} (hh : Continuous h) :
    (∫ x in Set.Ioo (-a) a, h (|x| + κ / 2)) = 2 * ∫ t in (κ / 2)..1, h t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have hcont : Continuous (fun x : ℝ => h (|x| + κ / 2)) :=
    hh.comp (continuous_abs.add continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-a) 0) (hcont.intervalIntegrable 0 a)]
  have hleft : (∫ x in (-a)..0, h (|x| + κ / 2)) = ∫ u in (0 : ℝ)..a, h (u + κ / 2) := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
      (fun x : ℝ => h (|x| + κ / 2))
    simp only [neg_zero, abs_neg] at hneg
    rw [← hneg]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le ha.le] at hu
    rw [abs_of_nonneg hu.1]
  have hright : (∫ x in (0 : ℝ)..a, h (|x| + κ / 2)) = ∫ u in (0 : ℝ)..a, h (u + κ / 2) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le ha.le] at hu
    rw [abs_of_nonneg hu.1]
  rw [hleft, hright, intervalIntegral.integral_comp_add_right h (κ / 2), zero_add, hκa]
  ring

private lemma volume_ball_toReal_eq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball (0 : Euc n) R)).toReal = R ^ n * unitBallVol n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le]
  unfold unitBallVol
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]

private lemma integral_ball_Rsq_sub_norm_sq {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (∫ y in Metric.ball (0 : Euc n) R, (R ^ 2 - ‖y‖ ^ 2)) =
      R ^ (n + 2) * (2 * unitBallVol n / ((n : ℝ) + 2)) := by
  rw [← integral_indicator measurableSet_ball]
  have hcomp := MeasureTheory.Measure.integral_comp_smul volume
    ((Metric.ball (0 : Euc n) R).indicator (fun y : Euc n => R ^ 2 - ‖y‖ ^ 2)) R
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hR n)), smul_eq_mul] at hcomp
  have hscaled : (∫ y : Euc n, (Metric.ball (0 : Euc n) R).indicator (fun z : Euc n => R ^ 2 - ‖z‖ ^ 2) y) =
      R ^ n * ∫ z : Euc n, (Metric.ball (0 : Euc n) R).indicator (fun y : Euc n => R ^ 2 - ‖y‖ ^ 2) (R • z) := by
    have hRn : R ^ n ≠ 0 := (pow_pos hR n).ne'
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hRn, one_mul]
  rw [hscaled]
  have hind : (fun z : Euc n =>
      (Metric.ball (0 : Euc n) R).indicator (fun y : Euc n => R ^ 2 - ‖y‖ ^ 2) (R • z)) =
      (fun z : Euc n => R ^ 2 * (Metric.ball (0 : Euc n) 1).indicator (fun y : Euc n => 1 - ‖y‖ ^ 2) z) := by
    ext z
    have hmem : R • z ∈ Metric.ball (0 : Euc n) R ↔ z ∈ Metric.ball (0 : Euc n) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    by_cases hz : z ∈ Metric.ball (0 : Euc n) 1
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz,
        norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
      ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz, mul_zero]
  rw [hind, integral_const_mul, integral_indicator measurableSet_ball,
    integral_one_sub_norm_sq_unitBall n hn, pow_add]
  ring

private lemma lensVol_single_eq {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ < 2) :
    lensVol (κ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) =
      2 * unitBallVol n * ∫ t in (κ / 2)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
  let k : Euc (n + 1) := κ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))
  have ha : 0 < 1 - κ / 2 := by linarith
  have hvol_int : lensVol k = ∫ m : Euc (n + 1), (lensSet k).indicator (fun _ => (1 : ℝ)) m := by
    rw [integral_indicator (measurableSet_lensSet k), setIntegral_const, Measure.real,
      smul_eq_mul, mul_one]
    rfl
  rw [hvol_int]
  have hInt_k : Integrable ((lensSet k).indicator (fun _ : Euc (n + 1) => (1 : ℝ))) volume :=
    (integrableOn_const (volume_lensSet_lt_top k).ne).integrable_indicator (measurableSet_lensSet k)
  have hmp := lensSplitEquiv_measurePreserving n
  rw [← hmp.integral_comp (lensSplitEquiv n).measurableEmbedding]
  have hInt_prod : Integrable (fun p : ℝ × Euc n =>
      (lensSet k).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) (lensSplitEquiv n p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (lensSplitEquiv n).measurableEmbedding).mpr hInt_k
  rw [MeasureTheory.integral_prod _ hInt_prod]
  have hslice : (fun x : ℝ => ∫ y : Euc n,
      (lensSet k).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) (lensSplitEquiv n (x, y))) =
      (Set.Ioo (-(1 - κ / 2)) (1 - κ / 2)).indicator
        (fun x : ℝ => unitBallVol n * (1 - (|x| + κ / 2) ^ 2) ^ ((n : ℝ) / 2)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-(1 - κ / 2)) (1 - κ / 2)
    · rw [Set.indicator_of_mem hx]
      have habs : |x| < 1 - κ / 2 := abs_lt.mpr hx
      have ht_nn : 0 ≤ |x| + κ / 2 := by positivity
      have ht_lt : |x| + κ / 2 < 1 := by linarith
      have h1t_pos : 0 < 1 - (|x| + κ / 2) ^ 2 := by nlinarith
      set R : ℝ := Real.sqrt (1 - (|x| + κ / 2) ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr h1t_pos
      have hfun_y : (fun y : Euc n =>
          (lensSet k).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) (lensSplitEquiv n (x, y))) =
          (Metric.ball (0 : Euc n) R).indicator (fun _ => (1 : ℝ)) := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : Euc n) R
        · rw [Set.indicator_of_mem ((mem_lensSet_split_iff hκ0 x y).mpr ⟨habs, hy⟩),
            Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (fun hm => hy ((mem_lensSet_split_iff hκ0 x y).mp hm).2),
            Set.indicator_of_notMem hy]
      rw [hfun_y, integral_indicator measurableSet_ball, setIntegral_const, Measure.real,
        smul_eq_mul, mul_one, volume_ball_toReal_eq hn hR_pos]
      have hRn : R ^ n = (1 - (|x| + κ / 2) ^ 2) ^ ((n : ℝ) / 2) := by
        dsimp [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t_pos.le]
        congr 1; ring
      rw [hRn, mul_comm]
    · rw [Set.indicator_of_notMem hx]
      have hnot : ¬ (|x| < 1 - κ / 2) := fun h => hx (abs_lt.mp h)
      have hzero : ∀ y : Euc n,
          (lensSet k).indicator (fun _ : Euc (n + 1) => (1 : ℝ)) (lensSplitEquiv n (x, y)) = 0 := by
        intro y
        exact Set.indicator_of_notMem (fun hm => hnot ((mem_lensSet_split_iff hκ0 x y).mp hm).1) _
      simp [hzero]
  rw [hslice, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hh_cont : Continuous (fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) / 2)) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr (by positivity))
  rw [integral_Ioo_even_shift ha (by ring) hh_cont]
  ring

/-- Unit ball volume minus spherical lens volume equals the Cavalieri integral
`ω_{d-1} ∫_0^{‖k‖} (1 - s²/4)_+^{(d-1)/2} ds`. -/
theorem unitBallVol_sub_lensVol_eq {d : ℕ} (hd : 2 ≤ d) (k : Euc d) :
    unitBallVol d - lensVol k =
      unitBallVol (d - 1) *
        ∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm⟩
  have hn : 1 ≤ n := by omega
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  have hcast : (((n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) / 2 := by push_cast; ring
  rw [hsub, hcast]
  have hball_eq : unitBallVol (n + 1) =
      2 * unitBallVol n * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
    have h0 := lensVol_single_eq hn (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) < 2)
    have hzero : lensVol ((0 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) =
        unitBallVol (n + 1) := by
      simp only [zero_smul]
      unfold lensVol unitBallVol
      congr 2
      ext m
      simp [lensSet, Metric.mem_ball, dist_zero_right]
    rw [hzero] at h0
    simpa using h0
  have hcont_t : Continuous (fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) / 2)) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr (by positivity))
  have hcont_s : Continuous (fun s : ℝ => posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) := by
    unfold posPart
    exact ((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
      (fun _ => Or.inr (by positivity))
  by_cases hk2 : 2 ≤ ‖k‖
  · have hlv0 : lensVol k = 0 := by
      unfold lensVol
      rw [lensSet_eq_empty_of_two_le hk2, measure_empty, ENNReal.toReal_zero]
    rw [hlv0, sub_zero, hball_eq]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_s.intervalIntegrable 0 2) (hcont_s.intervalIntegrable 2 ‖k‖)]
    have htail : (∫ s in (2 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) = 0 := by
      have hzero : ∀ s ∈ Set.uIcc (2 : ℝ) ‖k‖, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le hk2] at hs
        have hneg : 1 - s ^ 2 / 4 ≤ 0 := by nlinarith [hs.1]
        rw [show posPart (1 - s ^ 2 / 4) = 0 from max_eq_right hneg,
          Real.zero_rpow (by positivity)]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    rw [htail, add_zero]
    have h02 : (∫ s in (0 : ℝ)..2, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) =
        2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      have hcongr : (∫ s in (0 : ℝ)..2, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) =
          ∫ s in (0 : ℝ)..2, (1 - (s / 2) ^ 2) ^ ((n : ℝ) / 2) := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hs
        have hnn : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith [hs.1, hs.2]
        rw [show posPart (1 - s ^ 2 / 4) = 1 - s ^ 2 / 4 from max_eq_left hnn]
        congr 1; ring
      rw [hcongr]
      have hsub2 := intervalIntegral.integral_comp_div
        (a := (0 : ℝ)) (b := 2) (f := fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) / 2))
        (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at hsub2
      simpa using hsub2
    rw [h02]; ring
  · push_neg at hk2
    rw [lensVol_rot_invariant k, lensVol_single_eq hn (norm_nonneg k) hk2, hball_eq]
    have hsplit : (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2)) -
        (∫ t in (‖k‖ / 2)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2)) =
        ∫ t in (0 : ℝ)..(‖k‖ / 2), (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont_t.intervalIntegrable (μ := volume) 0 (‖k‖ / 2))
        (hcont_t.intervalIntegrable (μ := volume) (‖k‖ / 2) 1)
      linarith
    have hdiff : 2 * unitBallVol n * (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2)) -
        2 * unitBallVol n * (∫ t in (‖k‖ / 2)..1, (1 - t ^ 2) ^ ((n : ℝ) / 2)) =
        2 * unitBallVol n * ∫ t in (0 : ℝ)..(‖k‖ / 2), (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← mul_sub, hsplit]
    rw [hdiff]
    have hsub2 : (∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) =
        2 * ∫ t in (0 : ℝ)..(‖k‖ / 2), (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      have hcongr : (∫ s in (0 : ℝ)..‖k‖, posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) =
          ∫ s in (0 : ℝ)..‖k‖, (1 - (s / 2) ^ 2) ^ ((n : ℝ) / 2) := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        rw [Set.uIcc_of_le (norm_nonneg k)] at hs
        have hnn : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith [hs.1, hs.2]
        rw [show posPart (1 - s ^ 2 / 4) = 1 - s ^ 2 / 4 from max_eq_left hnn]
        congr 1; ring
      rw [hcongr]
      have hdiv := intervalIntegral.integral_comp_div
        (a := (0 : ℝ)) (b := ‖k‖) (f := fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) / 2))
        (by norm_num : (2 : ℝ) ≠ 0)
      rw [zero_div] at hdiv
      simpa using hdiv
    rw [hsub2]; ring

private lemma lensEnergy_single_eq {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ2 : κ < 2) :
    lensEnergy (κ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))) =
      2 * unitBallVol n *
        ((2 / ((n : ℝ) + 2)) * (∫ t in (κ / 2)..1, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) +
          (κ / ((n : ℝ) + 2)) * (1 - κ ^ 2 / 4) ^ (((n : ℝ) + 2) / 2)) := by
  let k : Euc (n + 1) := κ • (EuclideanSpace.single 0 (1 : ℝ) : Euc (n + 1))
  have hk_norm : ‖k‖ = κ := by
    simp [k, norm_smul, norm_single_zero_one n, abs_of_nonneg hκ0]
  have ha : 0 < 1 - κ / 2 := by linarith
  have hIntOn_k : IntegrableOn (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4) (lensSet k) := by
    refine (integrableOn_const (C := 1 + κ ^ 2 / 4) (volume_lensSet_lt_top k).ne).mono' ?_ ?_
    · exact ((continuous_const.sub (continuous_norm.pow 2)).add continuous_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (measurableSet_lensSet k)] with m hm
      have hlt : ‖m‖ < 1 := by
        have := lensSet_subset_unitBall k hm
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hsq : ‖m‖ ^ 2 < 1 := by nlinarith [norm_nonneg m]
      rw [Real.norm_of_nonneg (by linarith [div_nonneg (sq_nonneg κ) (by norm_num : (0 : ℝ) ≤ 4)])]
      linarith [sq_nonneg ‖m‖]
  have hInt_k : Integrable ((lensSet k).indicator (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4))
      volume :=
    hIntOn_k.integrable_indicator (measurableSet_lensSet k)
  change ∫ m in lensSet k, (1 - ‖m‖ ^ 2 + ‖k‖ ^ 2 / 4) = _
  simp_rw [hk_norm]
  rw [← integral_indicator (measurableSet_lensSet k)]
  have hmp := lensSplitEquiv_measurePreserving n
  rw [← hmp.integral_comp (lensSplitEquiv n).measurableEmbedding]
  have hInt_prod : Integrable (fun p : ℝ × Euc n =>
      (lensSet k).indicator (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4) (lensSplitEquiv n p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb (lensSplitEquiv n).measurableEmbedding).mpr hInt_k
  rw [MeasureTheory.integral_prod _ hInt_prod]
  have hslice : (fun x : ℝ => ∫ y : Euc n,
      (lensSet k).indicator (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4)
        (lensSplitEquiv n (x, y))) =
      (Set.Ioo (-(1 - κ / 2)) (1 - κ / 2)).indicator
        (fun x : ℝ => unitBallVol n *
          ((2 / ((n : ℝ) + 2)) * (1 - (|x| + κ / 2) ^ 2) ^ (((n : ℝ) + 2) / 2) +
            κ * (|x| + κ / 2) * (1 - (|x| + κ / 2) ^ 2) ^ ((n : ℝ) / 2))) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-(1 - κ / 2)) (1 - κ / 2)
    · rw [Set.indicator_of_mem hx]
      have habs : |x| < 1 - κ / 2 := abs_lt.mpr hx
      set t : ℝ := |x| + κ / 2
      have ht_nn : 0 ≤ t := by positivity
      have ht_lt : t < 1 := by dsimp only [t]; linarith
      have h1t_pos : 0 < 1 - t ^ 2 := by nlinarith
      set R : ℝ := Real.sqrt (1 - t ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr h1t_pos
      have hR_sq : R ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t_pos.le
      have hfun_y : (fun y : Euc n =>
          (lensSet k).indicator (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4)
            (lensSplitEquiv n (x, y))) =
          (Metric.ball (0 : Euc n) R).indicator
            (fun y : Euc n => (R ^ 2 - ‖y‖ ^ 2) + κ * t) := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : Euc n) R
        · rw [Set.indicator_of_mem ((mem_lensSet_split_iff hκ0 x y).mpr ⟨habs, hy⟩),
            Set.indicator_of_mem hy, lensSplitEquiv_norm_sq, hR_sq]
          have hax : |x| ^ 2 = x ^ 2 := sq_abs x
          dsimp [t]
          nlinarith
        · rw [Set.indicator_of_notMem (fun hm => hy ((mem_lensSet_split_iff hκ0 x y).mp hm).2),
            Set.indicator_of_notMem hy]
      rw [hfun_y, integral_indicator measurableSet_ball]
      have hInt1 : IntegrableOn (fun y : Euc n => R ^ 2 - ‖y‖ ^ 2) (Metric.ball (0 : Euc n) R) := by
        refine (integrableOn_const (C := R ^ 2) measure_ball_lt_top.ne).mono'
          (continuous_const.sub (continuous_norm.pow 2)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        have hysq : ‖y‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg y]
        rw [Real.norm_of_nonneg (by linarith)]
        linarith [sq_nonneg ‖y‖]
      have hInt2 : IntegrableOn (fun _ : Euc n => κ * t) (Metric.ball (0 : Euc n) R) :=
        integrableOn_const measure_ball_lt_top.ne
      rw [integral_add hInt1 hInt2, integral_ball_Rsq_sub_norm_sq hn hR_pos,
        setIntegral_const, Measure.real, volume_ball_toReal_eq hn hR_pos, smul_eq_mul]
      have hRn : R ^ n = (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
        dsimp [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t_pos.le]
        congr 1; ring
      have hRn2 : R ^ (n + 2) = (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2) := by
        dsimp [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1t_pos.le]
        congr 1; push_cast; ring
      rw [hRn, hRn2]
      ring
    · rw [Set.indicator_of_notMem hx]
      have hnot : ¬ (|x| < 1 - κ / 2) := fun h => hx (abs_lt.mp h)
      have hzero : ∀ y : Euc n,
          (lensSet k).indicator (fun m : Euc (n + 1) => 1 - ‖m‖ ^ 2 + κ ^ 2 / 4)
            (lensSplitEquiv n (x, y)) = 0 := by
        intro y
        exact Set.indicator_of_notMem (fun hm => hnot ((mem_lensSet_split_iff hκ0 x y).mp hm).1) _
      simp [hzero]
  rw [hslice, integral_indicator measurableSet_Ioo, integral_const_mul]
  have hc1 : Continuous (fun t : ℝ => (2 / ((n : ℝ) + 2)) * (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) :=
    continuous_const.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      (fun _ => Or.inr (by positivity)))
  have hc2 : Continuous (fun t : ℝ => κ * t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) :=
    (continuous_const.mul continuous_id).mul ((continuous_const.sub (continuous_pow 2)).rpow_const
      (fun _ => Or.inr (by positivity)))
  have hc12 : Continuous (fun t : ℝ =>
      (2 / ((n : ℝ) + 2)) * (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2) +
        κ * t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) := hc1.add hc2
  rw [integral_Ioo_even_shift ha (by ring) hc12,
    intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  -- Evaluate `∫ t in (κ / 2)..1, κ * t * (1 - t ^ 2) ^ (n / 2)` by FTC!
  have hterm2 : (∫ t in (κ / 2)..1, κ * t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) =
      (κ / ((n : ℝ) + 2)) * (1 - κ ^ 2 / 4) ^ (((n : ℝ) + 2) / 2) := by
    have hpull : (∫ t in (κ / 2)..1, κ * t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) =
        κ * ∫ t in (κ / 2)..1, t * (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    rw [hpull]
    let G : ℝ → ℝ := fun t => -(1 / ((n : ℝ) + 2)) * (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)
    have hG_deriv : ∀ t ∈ Set.uIcc (κ / 2) 1,
        HasDerivAt G (t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t) using 1
        ring
      have hbase : 1 - t ^ 2 ≠ 0 ∨ (1 : ℝ) ≤ ((n : ℝ) + 2) / 2 :=
        Or.inr (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      have hrpow := HasDerivAt.rpow_const h1 hbase
      have hmul := hrpow.const_mul (-(1 / ((n : ℝ) + 2)))
      convert hmul using 1
      have hexp : ((n : ℝ) + 2) / 2 - 1 = (n : ℝ) / 2 := by ring
      rw [hexp]
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2]
    have hint_t : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ ((n : ℝ) / 2))
        volume (κ / 2) 1 :=
      (continuous_id.mul ((continuous_const.sub (continuous_pow 2)).rpow_const
        (fun _ => Or.inr (by positivity)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_t]
    dsimp [G]
    have h1 : (1 : ℝ) - 1 ^ 2 = 0 := by norm_num
    rw [h1, Real.zero_rpow (by positivity), mul_zero, zero_sub, neg_mul, neg_neg,
      show 1 - (κ / 2) ^ 2 = 1 - κ ^ 2 / 4 by ring]
    ring
  rw [hterm2]
  ring

/-- Exact Neumann spherical-lens identity: `2 ω_d / (d + 2) - lensEnergy k = W_N_func d ‖k‖`. -/
theorem Winf_sub_lensEnergy_eq_W_N_func {d : ℕ} (hd : 2 ≤ d) (k : Euc d) :
    2 * unitBallVol d / ((d : ℝ) + 2) - lensEnergy k = W_N_func d ‖k‖ := by
  by_cases hk : 2 ≤ ‖k‖
  · rw [← F_neumann_eq_lensEnergy, F_neumann_eq_zero_of_two_le hk, sub_zero,
      W_N_func_eq_Winf_of_two_le d hd hk]
  · push_neg at hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm⟩
    have hn : 1 ≤ n := by omega
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    have hcast : (((n + 1 : ℕ) : ℝ) - 1) / 2 = (n : ℝ) / 2 := by push_cast; ring
    have hκ0 : 0 ≤ ‖k‖ := norm_nonneg k
    rw [lensEnergy_rot_invariant k, lensEnergy_single_eq hn hκ0 hk]
    let g : ℝ → ℝ := fun κ =>
      2 * unitBallVol n *
        ((2 / ((n : ℝ) + 2)) * (∫ t in (κ / 2)..1, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) +
          (κ / ((n : ℝ) + 2)) * (1 - κ ^ 2 / 4) ^ (((n : ℝ) + 2) / 2))
    have hf_cont : Continuous (fun t : ℝ => (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) :=
      (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr (by positivity))
    have hg_deriv : ∀ κ ∈ Set.uIcc ‖k‖ (2 : ℝ),
        HasDerivAt g (-(unitBallVol n / 2) * κ ^ 2 * (1 - κ ^ 2 / 4) ^ ((n : ℝ) / 2)) κ := by
      intro κ _
      have hprim_eq : (fun x : ℝ => ∫ t in (x / 2)..1, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) =
          (fun x : ℝ => (∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) -
            ∫ t in (0 : ℝ)..(x / 2), (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) := by
        ext x
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hf_cont.intervalIntegrable (μ := volume) 0 (x / 2))
          (hf_cont.intervalIntegrable (μ := volume) (x / 2) 1)
        linarith
      have hF : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2))
          ((1 - (κ / 2) ^ 2) ^ (((n : ℝ) + 2) / 2)) (κ / 2) :=
        intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable _ _)
          (hf_cont.stronglyMeasurableAtFilter volume (nhds (κ / 2))) hf_cont.continuousAt
      have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) κ := by
        simpa using (hasDerivAt_id κ).div_const 2
      have hcomp : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..(x / 2), (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2))
          ((1 - (κ / 2) ^ 2) ^ (((n : ℝ) + 2) / 2) * (1 / 2)) κ := by
        change HasDerivAt ((fun y : ℝ => ∫ t in (0 : ℝ)..y, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2)) ∘
          fun x : ℝ => x / 2) _ κ
        exact HasDerivAt.comp κ hF hhalf
      have hd1 : HasDerivAt (fun x : ℝ => ∫ t in (x / 2)..1, (1 - t ^ 2) ^ (((n : ℝ) + 2) / 2))
          (-((1 - κ ^ 2 / 4) ^ (((n : ℝ) + 2) / 2) * (1 / 2))) κ := by
        rw [hprim_eq]
        convert (hasDerivAt_const κ _).sub hcomp using 1
        rw [show (κ / 2) ^ 2 = κ ^ 2 / 4 by ring]
        ring
      have hd_base : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 4) (-κ / 2) κ := by
        convert (hasDerivAt_const κ (1 : ℝ)).sub ((hasDerivAt_pow 2 κ).div_const 4) using 1
        ring
      have hbase_cond : 1 - κ ^ 2 / 4 ≠ 0 ∨ (1 : ℝ) ≤ ((n : ℝ) + 2) / 2 :=
        Or.inr (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      have hd_rpow := HasDerivAt.rpow_const hd_base hbase_cond
      have hd_lin : HasDerivAt (fun x : ℝ => x / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) κ := by
        simpa using (hasDerivAt_id κ).div_const ((n : ℝ) + 2)
      have hd2 := hd_lin.mul hd_rpow
      have hsum := (hd1.const_mul (2 / ((n : ℝ) + 2))).add hd2
      have htot := hsum.const_mul (2 * unitBallVol n)
      refine htot.congr_deriv ?_
      have hexp : ((n : ℝ) + 2) / 2 - 1 = (n : ℝ) / 2 := by ring
      rw [hexp]
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn2]
      ring
    have hint_g' : IntervalIntegrable
        (fun κ : ℝ => -(unitBallVol n / 2) * κ ^ 2 * (1 - κ ^ 2 / 4) ^ ((n : ℝ) / 2))
        volume ‖k‖ 2 :=
      ((continuous_const.mul (continuous_pow 2)).mul
        ((continuous_const.sub ((continuous_pow 2).div_const 4)).rpow_const
          (fun _ => Or.inr (by positivity)))).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_g'
    have hg2 : g 2 = 0 := by
      dsimp [g]
      have h2div : (2 : ℝ) / 2 = 1 := by norm_num
      have h1sub : (1 : ℝ) - 2 ^ 2 / 4 = 0 := by norm_num
      rw [h2div, intervalIntegral.integral_same, h1sub, Real.zero_rpow (by positivity)]
      ring
    rw [hg2, zero_sub] at hftc
    have hWN2 : W_N_func (n + 1) 2 = 2 * unitBallVol (n + 1) / (((n + 1 : ℕ) : ℝ) + 2) :=
      W_N_func_eq_Winf_of_two_le (n + 1) hd (le_refl 2)
    have hWN_diff : W_N_func (n + 1) 2 - W_N_func (n + 1) ‖k‖ =
        (unitBallVol n / 2) * ∫ s in ‖k‖..(2 : ℝ), s ^ 2 * (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2) := by
      unfold W_N_func
      rw [hsub, hcast]
      have hc_wn : Continuous (fun s : ℝ => s ^ 2 * posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) :=
        (continuous_pow 2).mul
          (((continuous_const.sub ((continuous_pow 2).div_const 4)).max continuous_const).rpow_const
            (fun _ => Or.inr (by positivity)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hc_wn.intervalIntegrable (μ := volume) 0 ‖k‖)
        (hc_wn.intervalIntegrable (μ := volume) ‖k‖ 2)
      rw [← mul_sub, show (∫ s in (0 : ℝ)..2, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) -
          (∫ s in (0 : ℝ)..‖k‖, s ^ 2 * posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2)) =
          ∫ s in ‖k‖..(2 : ℝ), s ^ 2 * posPart (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2) by linarith]
      congr 1
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le hk.le] at hs
      have hnn : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith [hs.1, hs.2, hκ0]
      rw [show posPart (1 - s ^ 2 / 4) = 1 - s ^ 2 / 4 from max_eq_left hnn]
    have hg_eq : g ‖k‖ = (unitBallVol n / 2) * ∫ s in ‖k‖..(2 : ℝ), s ^ 2 * (1 - s ^ 2 / 4) ^ ((n : ℝ) / 2) := by
      have hneg : (∫ κ in ‖k‖..(2 : ℝ), -(unitBallVol n / 2) * κ ^ 2 * (1 - κ ^ 2 / 4) ^ ((n : ℝ) / 2)) =
          -(unitBallVol n / 2) * ∫ κ in ‖k‖..(2 : ℝ), κ ^ 2 * (1 - κ ^ 2 / 4) ^ ((n : ℝ) / 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun κ _ => by ring)
      rw [hneg] at hftc
      linarith
    change 2 * unitBallVol (n + 1) / (((n + 1 : ℕ) : ℝ) + 2) - g ‖k‖ = W_N_func (n + 1) ‖k‖
    linarith

private lemma Winf_sub_F_neumann_eq_W_N_func {d : ℕ} (hd : 2 ≤ d) (k : Euc d) :
    2 * unitBallVol d / ((d : ℝ) + 2) - F_neumann k = W_N_func d ‖k‖ :=
  Winf_sub_lensEnergy_eq_W_N_func hd k

private lemma norm_hatInd_le_vol {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (K : Euc d) :
    ‖hatInd O K‖ ≤ vol O := by
  unfold hatInd vol
  calc ‖∫ x in O, Complex.exp (-Complex.I * (inner ℝ K x : ℂ))‖
      ≤ ∫ x in O, ‖Complex.exp (-Complex.I * (inner ℝ K x : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _ in O, (1 : ℝ) := by
        refine setIntegral_congr_fun hO.1.measurableSet (fun x _ => ?_)
        have : -Complex.I * (inner ℝ K x : ℂ) = (-(inner ℝ K x) : ℝ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
    _ = (volume O).toReal := by
        rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one]

/-- General double-ball overlap identity for any `Λ > 0` and radius `r > 0`:
`∫_{|p|<r} ∫_{|q|<r} (Λ - ⟨p, q⟩) |P(p, q)|² dq dp = (2π)^{-2d} r^d ∫_K |hatInd O K|² ((Λ - r²) lensVol(K/r) + r² lensEnergy(K/r)) dK`. -/
theorem double_ball_overlap_eq_lens {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Euc d)} (hO : IsFiniteVolOpen O) {Λ r : ℝ} (hΛ : 0 < Λ) (hr : 0 < r) :
    (∫ p in Metric.ball (0 : Euc d) r,
      ∫ q in Metric.ball (0 : Euc d) r,
        (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) * r ^ d *
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 *
          ((Λ - r ^ 2) * lensVol ((1 / r) • K) + r ^ 2 * lensEnergy ((1 / r) • K)) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_sq : ((2 * Real.pi) ^ (-(d : ℝ))) ^ 2 = (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
    rw [sq, ← Real.rpow_add h2pi_pos]
    congr 1; ring
  have hoverlap_sq : ∀ p q : Euc d,
      ‖overlapP O p q‖ ^ 2 = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O (p - q)‖ ^ 2 := by
    intro p q
    unfold overlapP
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _),
      mul_pow, h2pi_sq]
  let g : Euc d → Euc d → ℝ := fun p q =>
    (Metric.ball (0 : Euc d) r).indicator
      (fun p => (Metric.ball (0 : Euc d) r).indicator
        (fun q => (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) q) p
  have hstep1 : (∫ p in Metric.ball (0 : Euc d) r,
      ∫ q in Metric.ball (0 : Euc d) r,
        (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
      ∫ p : Euc d, ∫ q : Euc d, g p q := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext p
    by_cases hp : p ∈ Metric.ball (0 : Euc d) r
    · simp only [g, Set.indicator_of_mem hp, integral_indicator measurableSet_ball]
    · simp only [g, Set.indicator_of_notMem hp, integral_zero]
  -- Substitute `q = p - K` inside the inner integral using `integral_sub_left_eq_self`!
  let h : Euc d → Euc d → ℝ := fun p K => g p (p - K)
  have hstep2 : (∫ p : Euc d, ∫ q : Euc d, g p q) = ∫ p : Euc d, ∫ K : Euc d, h p K := by
    congr 1
    ext p
    exact (MeasureTheory.integral_sub_left_eq_self (g p) volume p).symm
  -- Prove `Integrable (Function.uncurry h) (volume.prod volume)` to swap `∫ p` and `∫ K`!
  have hInt_h : Integrable (Function.uncurry h) (volume.prod volume) := by
    let C : ℝ := (Λ + r ^ 2) * ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * (vol O) ^ 2)
    have hC_nn : 0 ≤ C := by positivity
    let Bset : Set (Euc d × Euc d) := Metric.ball (0 : Euc d) r ×ˢ Metric.ball (0 : Euc d) (2 * r)
    have hB_meas : MeasurableSet Bset := measurableSet_ball.prod measurableSet_ball
    have hB_fin : (volume.prod volume) Bset < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    have hdom : Integrable (Bset.indicator (fun _ : Euc d × Euc d => C)) (volume.prod volume) :=
      (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
    have hmeas_h : AEStronglyMeasurable (Function.uncurry h) (volume.prod volume) := by
      have hS1 : MeasurableSet {z : Euc d × Euc d | z.1 ∈ Metric.ball (0 : Euc d) r} :=
        measurableSet_ball.preimage measurable_fst
      have hS2 : MeasurableSet {z : Euc d × Euc d | z.1 - z.2 ∈ Metric.ball (0 : Euc d) r} :=
        measurableSet_ball.preimage (measurable_fst.sub measurable_snd)
      have hcont : Continuous (fun z : Euc d × Euc d =>
          (Λ - inner ℝ z.1 (z.1 - z.2)) * ‖overlapP O z.1 (z.1 - z.2)‖ ^ 2) := by
        have h1 : Continuous (fun z : Euc d × Euc d => Λ - inner ℝ z.1 (z.1 - z.2)) :=
          continuous_const.sub (continuous_fst.inner (continuous_fst.sub continuous_snd))
        have h2 : Continuous (fun z : Euc d × Euc d => ‖overlapP O z.1 (z.1 - z.2)‖ ^ 2) := by
          have : (fun z : Euc d × Euc d => ‖overlapP O z.1 (z.1 - z.2)‖ ^ 2) =
              (fun z : Euc d × Euc d => (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O z.2‖ ^ 2) := by
            ext ⟨p, K⟩; rw [hoverlap_sq, sub_sub_cancel]
          rw [this]
          exact continuous_const.mul (((continuous_hatInd hO.2.2).comp continuous_snd).norm.pow 2)
        exact h1.mul h2
      let S12 : Set (Euc d × Euc d) :=
        {z : Euc d × Euc d | z.1 ∈ Metric.ball (0 : Euc d) r} ∩
          {z : Euc d × Euc d | z.1 - z.2 ∈ Metric.ball (0 : Euc d) r}
      have hS12 : MeasurableSet S12 := hS1.inter hS2
      have hEq : Function.uncurry h =
          S12.indicator
            (fun z : Euc d × Euc d =>
              (Λ - inner ℝ z.1 (z.1 - z.2)) * ‖overlapP O z.1 (z.1 - z.2)‖ ^ 2) := by
        ext ⟨p, K⟩
        dsimp only [Function.uncurry, h, g]
        by_cases hp : p ∈ Metric.ball (0 : Euc d) r
        · by_cases hq : p - K ∈ Metric.ball (0 : Euc d) r
          · have hpq : (p, K) ∈ S12 := ⟨hp, hq⟩
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq, Set.indicator_of_mem hpq]
          · have hpq : (p, K) ∉ S12 := fun hm => hq hm.2
            rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hq, Set.indicator_of_notMem hpq]
        · have hpq : (p, K) ∉ S12 := fun hm => hp hm.1
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hpq]
      rw [hEq]
      exact hcont.aestronglyMeasurable.indicator hS12
    refine hdom.mono' hmeas_h (Eventually.of_forall fun ⟨p, K⟩ => ?_)
    dsimp only [Function.uncurry, h, g]
    by_cases hp : p ∈ Metric.ball (0 : Euc d) r
    · by_cases hq : p - K ∈ Metric.ball (0 : Euc d) r
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq]
        have hp_lt : ‖p‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hp
        have hq_lt : ‖p - K‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hq
        have hK_lt : ‖K‖ < 2 * r := by
          have hK_eq : K = p - (p - K) := (sub_sub_cancel p K).symm
          calc ‖K‖ = ‖p - (p - K)‖ := by rw [← hK_eq]
            _ ≤ ‖p‖ + ‖p - K‖ := norm_sub_le _ _
            _ < 2 * r := by linarith
        have hmemB : (p, K) ∈ Bset := ⟨hp, by rwa [Metric.mem_ball, dist_zero_right]⟩
        rw [Set.indicator_of_mem hmemB]
        have hcs : |inner ℝ p (p - K)| ≤ r ^ 2 := by
          calc |inner ℝ p (p - K)| ≤ ‖p‖ * ‖p - K‖ := abs_real_inner_le_norm p (p - K)
            _ ≤ r * r := mul_le_mul hp_lt.le hq_lt.le (norm_nonneg _) hr.le
            _ = r ^ 2 := (sq r).symm
        have h1 : |Λ - inner ℝ p (p - K)| ≤ Λ + r ^ 2 := by
          calc |Λ - inner ℝ p (p - K)| ≤ |Λ| + |inner ℝ p (p - K)| := abs_sub _ _
            _ = Λ + |inner ℝ p (p - K)| := by rw [abs_of_pos hΛ]
            _ ≤ Λ + r ^ 2 := by linarith
        have h2 : ‖overlapP O p (p - K)‖ ^ 2 ≤
            (2 * Real.pi) ^ (-(2 * (d : ℝ))) * (vol O) ^ 2 := by
          rw [hoverlap_sq, sub_sub_cancel]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_hatInd_le_vol hO K) 2)
            (Real.rpow_nonneg h2pi_pos.le _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖overlapP O p (p - K)‖)]
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      · rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hq, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hC_nn) _
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC_nn) _
  -- Swap `∫ p` and `∫ K`, then evaluate the inner `p`-integral for every `K : Euc d`!
  rw [hstep1, hstep2, MeasureTheory.integral_integral_swap hInt_h]
  have hinner : ∀ K : Euc d,
      (∫ p : Euc d, h p K) =
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) * r ^ d *
        (‖hatInd O K‖ ^ 2 *
          ((Λ - r ^ 2) * lensVol ((1 / r) • K) + r ^ 2 * lensEnergy ((1 / r) • K))) := by
    intro K
    let k : Euc d := (1 / r) • K
    have hK_eq : K = r • k := by
      simp [k, smul_smul, mul_inv_cancel₀ hr.ne']
    have hpull : (fun p : Euc d => h p K) =
        (fun p : Euc d => ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O K‖ ^ 2) *
          ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator (fun p => Λ - inner ℝ p (p - K)) p) := by
      ext p
      dsimp only [h, g]
      by_cases hp : p ∈ Metric.ball (0 : Euc d) r
      · by_cases hq : p - K ∈ Metric.ball (0 : Euc d) r
        · have hmem : p ∈ {p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r} :=
            ⟨by rwa [Metric.mem_ball, dist_zero_right] at hp,
             by rwa [Metric.mem_ball, dist_zero_right] at hq⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hq, Set.indicator_of_mem hmem,
            hoverlap_sq, sub_sub_cancel]
          ring
        · have hnot : p ∉ {p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r} := fun hm =>
            hq (by rw [Metric.mem_ball, dist_zero_right]; exact hm.2)
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hq, Set.indicator_of_notMem hnot,
            mul_zero]
      · have hnot : p ∉ {p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r} := fun hm =>
          hp (by rw [Metric.mem_ball, dist_zero_right]; exact hm.1)
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hnot, mul_zero]
    rw [hpull, integral_const_mul]
    -- Shift `p = m + (1 / 2) • K`
    have hshift := (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun p : Euc d => ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator
        (fun p => Λ - inner ℝ p (p - K)) p) ((1 / 2 : ℝ) • K)).symm
    rw [hshift]
    -- Rescale `m = r • y`
    have hcomp := MeasureTheory.Measure.integral_comp_smul volume
      (fun m : Euc d => ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator
        (fun p => Λ - inner ℝ p (p - K)) (m + (1 / 2 : ℝ) • K)) r
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr d)), smul_eq_mul] at hcomp
    have hscale : (∫ m : Euc d, ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator
        (fun p => Λ - inner ℝ p (p - K)) (m + (1 / 2 : ℝ) • K)) =
        r ^ d * ∫ y : Euc d, ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator
          (fun p => Λ - inner ℝ p (p - K)) (r • y + (1 / 2 : ℝ) • K) := by
      have hrd : r ^ d ≠ 0 := (pow_pos hr d).ne'
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hrd, one_mul]
    rw [hscale]
    have hy_fun : (fun y : Euc d => ({p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r}).indicator
        (fun p => Λ - inner ℝ p (p - K)) (r • y + (1 / 2 : ℝ) • K)) =
        (lensSet k).indicator (fun y : Euc d => (Λ - r ^ 2) + r ^ 2 * (1 - ‖y‖ ^ 2 + ‖k‖ ^ 2 / 4)) := by
      ext y
      have hplus : r • y + (1 / 2 : ℝ) • K = r • (y + (1 / 2 : ℝ) • k) := by
        rw [hK_eq]; ext i; simp; ring
      have hminus : r • y + (1 / 2 : ℝ) • K - K = r • (y - (1 / 2 : ℝ) • k) := by
        rw [hK_eq]; ext i; simp; ring
      have hiff : (r • y + (1 / 2 : ℝ) • K) ∈ {p : Euc d | ‖p‖ < r ∧ ‖p - K‖ < r} ↔
          y ∈ lensSet k := by
        simp only [Set.mem_setOf_eq, lensSet]
        rw [hminus, hplus, norm_smul, norm_smul, Real.norm_of_nonneg hr.le]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
      by_cases hy : y ∈ lensSet k
      · rw [Set.indicator_of_mem (hiff.mpr hy), Set.indicator_of_mem hy, hminus, hplus,
          inner_smul_left, inner_smul_right]
        have hinner_diff : inner ℝ (y + (1 / 2 : ℝ) • k) (y - (1 / 2 : ℝ) • k) =
            ‖y‖ ^ 2 - ‖k‖ ^ 2 / 4 := by
          rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
            real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
            real_inner_comm k y, norm_smul, Real.norm_of_nonneg (by positivity)]
          ring
        rw [hinner_diff, RCLike.conj_to_real]
        ring
      · rw [Set.indicator_of_notMem (mt hiff.mp hy), Set.indicator_of_notMem hy]
    rw [hy_fun, integral_indicator (measurableSet_lensSet k)]
    have hInt_c : IntegrableOn (fun _ : Euc d => Λ - r ^ 2) (lensSet k) :=
      integrableOn_const (volume_lensSet_lt_top k).ne
    have hInt_e : IntegrableOn (fun y : Euc d => r ^ 2 * (1 - ‖y‖ ^ 2 + ‖k‖ ^ 2 / 4)) (lensSet k) := by
      refine (integrableOn_const (C := r ^ 2 * (1 + ‖k‖ ^ 2 / 4)) (volume_lensSet_lt_top k).ne).mono'
        (continuous_const.mul ((continuous_const.sub (continuous_norm.pow 2)).add continuous_const)).aestronglyMeasurable
        ?_
      filter_upwards [ae_restrict_mem (measurableSet_lensSet k)] with y hy
      have hlt : ‖y‖ < 1 := by
        have := lensSet_subset_unitBall k hy
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hsq : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
      have hnn : 0 ≤ 1 - ‖y‖ ^ 2 + ‖k‖ ^ 2 / 4 := by
        linarith [div_nonneg (sq_nonneg ‖k‖) (by norm_num : (0 : ℝ) ≤ 4)]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) hnn)]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖y‖]) (sq_nonneg r)
    rw [integral_add hInt_c hInt_e, setIntegral_const, Measure.real, smul_eq_mul,
      integral_const_mul]
    change ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖hatInd O K‖ ^ 2) *
        (r ^ d * (lensVol k * (Λ - r ^ 2) + r ^ 2 * lensEnergy k)) = _
    ring
  simp_rw [hinner]
  rw [integral_const_mul]

private lemma double_ball_overlap_eq_F_neumann {d : ℕ} (hd : 2 ≤ d)
    {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (Λ : ℝ) (hΛ : 0 < Λ) :
    (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
      ∫ q in Metric.ball (0 : Euc d) (Real.sqrt Λ),
        (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K) := by
  have hsqrt : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  rw [double_ball_overlap_eq_lens hd hO hΛ hsqrt]
  have hsq : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ.le
  simp_rw [hsq, sub_self, zero_mul, zero_add]
  have hpull : (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * (Λ * lensEnergy ((1 / Real.sqrt Λ) • K))) =
      Λ * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K) := by
    rw [← integral_const_mul]
    congr 1; ext K
    rw [F_neumann_eq_lensEnergy]; ring
  rw [hpull]
  have hrpow : Real.sqrt Λ ^ d * Λ = Λ ^ (1 + (d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hΛ.le,
      Real.rpow_add hΛ, Real.rpow_one]
    have : ((1 : ℝ) / 2) * (d : ℝ) = (d : ℝ) / 2 := by ring
    rw [this]; ring
  calc (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Real.sqrt Λ ^ d *
        (Λ * ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K))
      = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * (Real.sqrt Λ ^ d * Λ) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K) := by ring
    _ = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K) := by rw [hrpow]

/-- **Quadratic trial-operator variational bound (`c₁ A_r + c₂ A_r²`)** proved from the classical
Berezin–Lieb variational principle on the eigenbasis of `A_r` (`0 ≤ A_r ≤ 1`).
Taking `c₁ = 2, c₂ = -1` gives Proposition 2.2 (`δ = 1 - (1 - A_r)² = 2 A_r - A_r²`) and the
trial-operator bound of Lemma 5.6. -/
theorem neumann_variational_poly {d : ℕ} {O : Set (Euc d)} (N : NeumannRieszData d O)
    (Λ r c₁ c₂ : ℝ) (hΛ : 0 < Λ) (hr : 0 < r)
    (hpoly : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ c₁ * t + c₂ * t ^ 2 ∧ c₁ * t + c₂ * t ^ 2 ≤ 1) :
    ENNReal.ofReal
      (c₁ * (∫ p in Metric.ball (0 : Euc d) r, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
       c₂ * (∫ p in Metric.ball (0 : Euc d) r, ∫ q in Metric.ball (0 : Euc d) r,
         (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2)) ≤ N.rieszTrace 1 Λ := by
  obtain ⟨α, q, hα, hsum1, hsum2, hvar⟩ := N.berezin_lieb_var Λ r hΛ hr
  have hcomb : HasSum (fun j : ℕ => (c₁ * α j + c₂ * (α j) ^ 2) * q j)
      (c₁ * (∫ p in Metric.ball (0 : Euc d) r, (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
       c₂ * (∫ p in Metric.ball (0 : Euc d) r, ∫ q' in Metric.ball (0 : Euc d) r,
         (Λ - inner ℝ p q') * ‖overlapP O p q'‖ ^ 2)) := by
    have h1 := hsum1.mul_left c₁
    have h2 := hsum2.mul_left c₂
    exact (h1.add h2).congr_fun (fun j => by ring)
  rw [← hcomb.tsum_eq]
  exact hvar (fun j => c₁ * α j + c₂ * (α j) ^ 2)
    (fun j => hpoly (α j) (hα j).1 (hα j).2) hcomb.summable

/-- **Proposition 2.2**: Trial operator `δ = 1 - (1 - A)² = 2A - A²` bound (eq. (2.6)). -/
theorem prop_2_2_neumann
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    ENNReal.ofReal
      (2 * L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
        (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
          ∫ q in Metric.ball (0 : Euc d) (Real.sqrt Λ),
            (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2)) ≤
      N.rieszTrace 1 Λ := by
  have hpoly := neumann_variational_poly N Λ (Real.sqrt Λ) 2 (-1) hΛ (Real.sqrt_pos.mpr hΛ)
    (fun t ht0 ht1 => ⟨by nlinarith, by nlinarith [sq_nonneg (1 - t)]⟩)
  have hweyl := weyl_ball_integral d (by omega) O hO Λ hΛ
  have heq :
      2 * L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
        (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
          ∫ q in Metric.ball (0 : Euc d) (Real.sqrt Λ),
            (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) =
      2 * (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
          (Λ - ‖p‖ ^ 2) * (overlapP O p p).re) +
        (-1) * (∫ p in Metric.ball (0 : Euc d) (Real.sqrt Λ),
          ∫ q in Metric.ball (0 : Euc d) (Real.sqrt Λ),
            (Λ - inner ℝ p q) * ‖overlapP O p q‖ ^ 2) := by
    rw [hweyl]; ring
  rwa [heq]

/-- **Corollary 2.3 (Neumann part, eq. (2.11))**. -/
theorem cor_2_3_neumann
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (N : NeumannRieszData d O)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) ∧
    ENNReal.ofReal
      (L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ))) ≤
      N.rieszTrace 1 Λ := by
  have hsqrt : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  obtain ⟨hInt_hat, hPlanch⟩ := integrable_and_plancherel_hatInd hO.1.measurableSet hO.2.2
  set Winf : ℝ := 2 * unitBallVol d / ((d : ℝ) + 2)
  have hWinf_pos : 0 < Winf := by
    unfold Winf
    have := unitBallVol_pos d
    positivity
  have hWN_le : ∀ K : Euc d, W_N_func d (‖K‖ / Real.sqrt Λ) ≤ Winf := by
    intro K
    have hr0 : 0 ≤ ‖K‖ / Real.sqrt Λ := div_nonneg (norm_nonneg K) hsqrt.le
    calc W_N_func d (‖K‖ / Real.sqrt Λ)
        ≤ W_N_func d (max (‖K‖ / Real.sqrt Λ) 2) := W_N_func_mono d hr0 (le_max_left _ _)
      _ = Winf := W_N_func_eq_Winf_of_two_le d hd (le_max_right _ _)
  have hInt_WN : Integrable (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
    refine (hInt_hat.mul_const Winf).mono' ?_ ?_
    · have hcont : Continuous (fun K : Euc d =>
          ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) :=
        ((continuous_hatInd hO.2.2).norm.pow 2).mul
          ((W_N_func_continuous d hd).comp (continuous_norm.div_const _))
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun K => ?_
      have hnonneg : 0 ≤ W_N_func d (‖K‖ / Real.sqrt Λ) :=
        W_N_func_nonneg d (div_nonneg (norm_nonneg K) hsqrt.le)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg)]
      exact mul_le_mul_of_nonneg_left (hWN_le K) (sq_nonneg _)
  refine ⟨hInt_WN, ?_⟩
  have hprop := prop_2_2_neumann d hd O hO N Λ hΛ
  have hdouble := double_ball_overlap_eq_F_neumann hd hO Λ hΛ
  have hF_eq : ∀ K : Euc d,
      F_neumann ((1 / Real.sqrt Λ) • K) = Winf - W_N_func d (‖K‖ / Real.sqrt Λ) := by
    intro K
    have hnorm : ‖(1 / Real.sqrt Λ) • K‖ = ‖K‖ / Real.sqrt Λ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have h1 := Winf_sub_F_neumann_eq_W_N_func hd ((1 / Real.sqrt Λ) • K)
    rw [hnorm] at h1
    linarith
  have hInt_F : Integrable (fun K : Euc d =>
      ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K)) := by
    have : (fun K : Euc d => ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K)) =
        (fun K : Euc d => ‖hatInd O K‖ ^ 2 * Winf -
          ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
      ext K; rw [hF_eq K]; ring
    rw [this]
    exact (hInt_hat.mul_const Winf).sub hInt_WN
  have hint_sub :
      (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K)) =
        (∫ K : Euc d, ‖hatInd O K‖ ^ 2) * Winf -
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
    have : (fun K : Euc d => ‖hatInd O K‖ ^ 2 * F_neumann ((1 / Real.sqrt Λ) • K)) =
        (fun K : Euc d => ‖hatInd O K‖ ^ 2 * Winf -
          ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
      ext K; rw [hF_eq K]; ring
    rw [this, MeasureTheory.integral_sub (hInt_hat.mul_const Winf) hInt_WN,
      MeasureTheory.integral_mul_const]
  have hL_weyl :
      L_const 1 d * vol O =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * Winf) := by
    rw [L_const_one_eq d, ← hPlanch]
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hrpow : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) =
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) := by
      rw [← Real.rpow_add h2pi]
      congr 1; ring
    calc ((2 * Real.pi) ^ (-(d : ℝ)) * Winf) *
          ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ K : Euc d, ‖hatInd O K‖ ^ 2)
        = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ))) *
            ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * Winf) := by ring
      _ = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * Winf) := by
            rw [hrpow]
  rw [hdouble, hint_sub] at hprop
  have hlhs_eq :
      2 * L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) -
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          ((∫ K : Euc d, ‖hatInd O K‖ ^ 2) * Winf -
            ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) =
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
    have : 2 * L_const 1 d * vol O = L_const 1 d * vol O + L_const 1 d * vol O := by ring
    rw [this, hL_weyl]
    ring
  rwa [hlhs_eq] at hprop

/-- On `L¹ ∩ L²`, the `L²` inverse Fourier transform `𝓕⁻ (hL2.toLp f)` agrees a.e. with the `L¹`
inverse Fourier integral `𝓕⁻ f`. -/
private lemma coeFn_fourierInv_toLp_ae_eq {d : ℕ} {f : Euc d → ℂ}
    (hL1 : Integrable f volume) (hL2 : MemLp f 2 volume) :
    ((𝓕⁻ (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  set F₂ : Euc d → ℂ := ((𝓕⁻ (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ)
  have hF₁_cont : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = fun x : Euc d => (𝓕 f) (-x) from funext (Real.fourierInv_eq_fourier_neg f)]
    have hc : Continuous (𝓕 f) := by
      change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc d)) f)
      exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hL1
    exact hc.comp continuous_neg
  have hloc : LocallyIntegrable (fun x : Euc d => F₂ x - 𝓕⁻ f x) volume :=
    ((Lp.memLp (𝓕⁻ (hL2.toLp f))).locallyIntegrable (by norm_num)).sub hF₁_cont.locallyIntegrable
  have hzero : (fun x : Euc d => F₂ x - 𝓕⁻ f x) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    intro g hg_smooth hg_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    let ψ : SchwartzMap (Euc d) ℂ := hg₁.toSchwartzMap hg₂
    have hψ_apply : ∀ x : Euc d, ψ x = (g x : ℂ) := fun _ => rfl
    have h1_int : Integrable (fun x : Euc d => g x • F₂ x) volume := by
      have hψ_L2 : MemLp (fun x : Euc d => ψ x) 2 volume := ψ.memLp 2 volume
      have hmul : Integrable (fun x : Euc d => ψ x • F₂ x) volume :=
        hψ_L2.integrable_mul (Lp.memLp (𝓕⁻ (hL2.toLp f)))
      refine hmul.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hψ_apply, Complex.real_smul, smul_eq_mul]
    have h2_int : Integrable (fun x : Euc d => g x • 𝓕⁻ f x) volume :=
      (hg_smooth.continuous.smul hF₁_cont).integrable_of_hasCompactSupport hg_cpt.smul_right
    have hsub : (∫ x : Euc d, g x • (F₂ x - 𝓕⁻ f x)) =
        (∫ x : Euc d, g x • F₂ x) - (∫ x : Euc d, g x • 𝓕⁻ f x) := by
      simp_rw [smul_sub]
      exact integral_sub h1_int h2_int
    rw [hsub, sub_eq_zero]
    have hL : (∫ x : Euc d, g x • F₂ x) =
        ((𝓕⁻ (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ := by
      rw [Lp.toTemperedDistribution_apply]
      congr 1
    have hR : ((𝓕⁻ (hL2.toLp f) : Lp ℂ 2 (volume : Measure (Euc d))) : TemperedDistribution (Euc d) ℂ) ψ =
        ∫ ξ : Euc d, (𝓕⁻ (ψ : Euc d → ℂ) ξ) • f ξ := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq (hL2.toLp f),
        TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hL2.coeFn_toLp.mono fun ξ hξ => ?_)
      dsimp only
      rw [hξ, SchwartzMap.fourierInv_coe]
    have hflip : (∫ ξ : Euc d, (𝓕⁻ (ψ : Euc d → ℂ) ξ) • f ξ) =
        ∫ x : Euc d, (ψ x) • 𝓕⁻ f x := by
      have hfl := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ (Euc d)))
        Real.continuous_fourierChar continuous_inner.neg (ψ.integrable (μ := volume)) hL1
      have hLflip : (-(innerₗ (Euc d))).flip = -(innerₗ (Euc d)) := by
        ext x y
        change -(inner ℝ y x) = -(inner ℝ x y)
        rw [real_inner_comm]
      rw [hLflip] at hfl
      exact hfl
    rw [hL, hR, hflip]
    congr 1
  exact hzero.mono fun x hx => sub_eq_zero.mp hx

/-- Helper: `‖F‖^2 = ∫ x, ‖f x‖^2` when `F : Lp ℂ 2 volume` has representative `f`. -/
private lemma lp_norm_sq_eq_integral {d : ℕ} {F : Lp ℂ 2 (volume : Measure (Euc d))} {f : Euc d → ℂ}
    (hae : (F : Euc d → ℂ) =ᵐ[volume] f) :
    ‖F‖ ^ 2 = ∫ x : Euc d, ‖f x‖ ^ 2 := by
  have hmem : MemLp f 2 volume := (Lp.memLp F).ae_eq hae
  have hInt : Integrable (fun x : Euc d => ‖f x‖ ^ 2) volume := hmem.integrable_norm_pow (by norm_num)
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) F
  rw [L2.inner_def] at h1
  have h2 : (∫ x : Euc d, @inner ℂ ℂ _ ((F : Euc d → ℂ) x) ((F : Euc d → ℂ) x)) =
      ((∫ x : Euc d, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((∫ x : Euc d, ‖f x‖ ^ 2 : ℝ) : ℂ) = ∫ x : Euc d, ((‖f x‖ ^ 2 : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hInt).symm]
    refine integral_congr_ae (hae.mono fun x hx => ?_)
    dsimp only
    rw [hx]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f x)).trans (by simp)
  have hc : ((‖F‖ ^ 2 : ℝ) : ℂ) = ((∫ x : Euc d, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h2, h1]; simp
  exact Complex.ofReal_injective hc

/-- Mollification lemma for Lemma 4.1: there exists `C₁ > 0` depending only on `d` such that
for every finite-volume measurable set `O ⊂ ℝ^d` and `R > 0`, there is a `C^∞` function
`f : Euc d → ℝ` in `L²(ℝ^d)` satisfying `‖fderiv ℝ f x‖ ≤ C₁ * R` everywhere and
`∫ x, (O.indicator 1 x - f x)² dx ≤ (2π)^{-d} ∫_{‖K‖ > R} ‖hatInd O K‖² dK`. -/
private lemma lem_4_1_smooth_approx (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (O : Set (Euc d)), MeasurableSet O → volume O < ⊤ →
        ∀ (R : ℝ), 0 < R →
          ∃ f : Euc d → ℝ,
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
            MemLp f 2 volume ∧
            (∀ x : Euc d, ‖fderiv ℝ f x‖ ≤ C₁ * R) ∧
            Integrable (fun x : Euc d => (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ∧
            (∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ≤
              (2 * Real.pi) ^ (-(d : ℝ)) *
                ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by
  let b : ContDiffBump (0 : Euc d) :=
    { rIn := 1
      rOut := 2
      rIn_pos := zero_lt_one
      rIn_lt_rOut := one_lt_two }
  have hb_cpt : HasCompactSupport (Complex.ofRealCLM ∘ (b : Euc d → ℝ)) :=
    b.hasCompactSupport.comp_left rfl
  have hb_smooth : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (b : Euc d → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let bS : SchwartzMap (Euc d) ℂ := hb_cpt.toSchwartzMap hb_smooth
  let ψS : SchwartzMap (Euc d) ℂ := 𝓕⁻ bS
  let DψS : SchwartzMap (Euc d) (Euc d →L[ℝ] ℂ) := SchwartzMap.fderivCLM ℝ (Euc d) ℂ ψS
  have hDψ_int : Integrable (fun u : Euc d => ‖fderiv ℝ (ψS : Euc d → ℂ) u‖) volume :=
    DψS.integrable.norm
  obtain ⟨M_Dψ, hM_Dψ⟩ := ψS.decay' 0 1
  have hDψ_bdd : ∀ u : Euc d, ‖fderiv ℝ (ψS : Euc d → ℂ) u‖ ≤ M_Dψ := by
    intro u
    have h := hM_Dψ u
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h
    exact h
  let I_Dψ : ℝ := ∫ u : Euc d, ‖fderiv ℝ (ψS : Euc d → ℂ) u‖
  have hI_nonneg : 0 ≤ I_Dψ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 + (1 / (2 * Real.pi)) * I_Dψ, by positivity, ?_⟩
  intro O hOm hOfin R hR
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  let a : ℝ := R / (2 * Real.pi)
  have ha_pos : 0 < a := div_pos hR h2pi_pos
  have ha_ne : a ≠ 0 := ha_pos.ne'
  let g : Euc d → ℂ := O.indicator (fun _ => (1 : ℂ))
  have hg_L1 : Integrable g volume := (integrableOn_const hOfin.ne).integrable_indicator hOm
  have hg_L2 : MemLp g 2 volume :=
    memLp_indicator_const 2 hOm.nullMeasurableSet (1 : ℂ) (Or.inr hOfin.ne)
  have hFg_cont : Continuous (𝓕 g) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (Euc d)) g)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hg_L1
  let mR : Euc d → ℂ := fun ξ => (b (a⁻¹ • ξ) : ℂ)
  have hmR_cont : Continuous mR :=
    Complex.continuous_ofReal.comp (b.continuous.comp (continuous_const_smul a⁻¹))
  have hmR_cpt : HasCompactSupport mR :=
    (b.hasCompactSupport.comp_smul (inv_ne_zero ha_ne)).comp_left Complex.ofReal_zero
  let h : Euc d → ℂ := fun ξ => mR ξ * 𝓕 g ξ
  have hh_cont : Continuous h := hmR_cont.mul hFg_cont
  have hh_cpt : HasCompactSupport h := hmR_cpt.mul_right
  have hh_L1 : Integrable h volume := hh_cont.integrable_of_hasCompactSupport hh_cpt
  have hh_L2 : MemLp h 2 volume := hh_cont.memLp_of_hasCompactSupport hh_cpt
  let fC : Euc d → ℂ := 𝓕⁻ h
  let f : Euc d → ℝ := fun x => (fC x).re
  -- 1. Smoothness: `fC` is `C^∞` via `Real.contDiff_fourier`
  have hfC_smooth : ContDiff ℝ ∞ fC := by
    rw [show fC = fun x : Euc d => (𝓕 h) (-x) from funext (Real.fourierInv_eq_fourier_neg h)]
    have hF_smooth : ContDiff ℝ ∞ (𝓕 h) := by
      apply Real.contDiff_fourier
      intro n _
      have hc : Continuous (fun ξ : Euc d => ‖ξ‖ ^ n * ‖h ξ‖) :=
        (continuous_norm.pow n).mul hh_cont.norm
      have hcpt : HasCompactSupport (fun ξ : Euc d => ‖ξ‖ ^ n * ‖h ξ‖) :=
        hh_cpt.norm.mul_left
      exact hc.integrable_of_hasCompactSupport hcpt
    exact hF_smooth.comp contDiff_neg
  have hf_smooth : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp hfC_smooth
  -- 2. `L²` membership and `L²` error bound via Plancherel
  let Glp : Lp ℂ 2 (volume : Measure (Euc d)) := hg_L2.toLp g
  let Hlp : Lp ℂ 2 (volume : Measure (Euc d)) := hh_L2.toLp h
  let Flp : Lp ℂ 2 (volume : Measure (Euc d)) := 𝓕⁻ Hlp
  have hae_Fg : ((𝓕 Glp : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] 𝓕 g :=
    coeFn_fourier_toLp_ae_eq hg_L1 hg_L2
  have hae_F : ((Flp : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume] fC :=
    coeFn_fourierInv_toLp_ae_eq hh_L1 hh_L2
  have hfC_L2 : MemLp fC 2 volume := (Lp.memLp Flp).ae_eq hae_F
  have hf_L2 : MemLp f 2 volume :=
    hfC_L2.norm.mono' hf_smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [f] using Complex.abs_re_le_norm (fC x))
  have hae_sub : ((Glp - Flp : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume]
      fun x => g x - fC x := by
    filter_upwards [Lp.coeFn_sub Glp Flp, hg_L2.coeFn_toLp, hae_F] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hae_fsub : ((𝓕 Glp - Hlp : Lp ℂ 2 (volume : Measure (Euc d))) : Euc d → ℂ) =ᵐ[volume]
      fun ξ => 𝓕 g ξ - h ξ := by
    filter_upwards [Lp.coeFn_sub (𝓕 Glp) Hlp, hae_Fg, hh_L2.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hnorm_eq : ‖Glp - Flp‖ = ‖𝓕 Glp - Hlp‖ := by
    rw [← Lp.norm_fourier_eq (Glp - Flp)]
    have hsub : 𝓕 (Glp - Flp) = 𝓕 Glp - 𝓕 Flp := (Lp.fourierTransformₗᵢ (Euc d) ℂ).map_sub Glp Flp
    rw [hsub]
    dsimp only [Flp]
    rw [FourierTransform.fourier_fourierInv_eq]
  have hL2_id : (∫ x : Euc d, ‖g x - fC x‖ ^ 2) = ∫ ξ : Euc d, ‖𝓕 g ξ - h ξ‖ ^ 2 := by
    rw [← lp_norm_sq_eq_integral hae_sub, ← lp_norm_sq_eq_integral hae_fsub, hnorm_eq]
  have hg_sub_fC_int : Integrable (fun x : Euc d => ‖g x - fC x‖ ^ 2) volume :=
    (hg_L2.sub hfC_L2).integrable_norm_pow (by norm_num)
  have hf_err_int : Integrable (fun x : Euc d => (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) volume := by
    have hre_L2 : MemLp (fun x : Euc d => O.indicator (fun _ => (1 : ℝ)) x - f x) 2 volume :=
      (memLp_indicator_const 2 hOm.nullMeasurableSet (1 : ℝ) (Or.inr hOfin.ne)).sub hf_L2
    simpa [Real.norm_eq_abs, sq_abs] using hre_L2.integrable_norm_pow (by norm_num)
  have hL2_le_C : (∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ≤
      ∫ x : Euc d, ‖g x - fC x‖ ^ 2 := by
    apply integral_mono hf_err_int hg_sub_fC_int
    intro x
    dsimp only
    have hre_eq : O.indicator (fun _ => (1 : ℝ)) x - f x = (g x - fC x).re := by
      by_cases hx : x ∈ O <;> simp [g, f, hx]
    rw [hre_eq]
    have h1 : |(g x - fC x).re| ≤ ‖g x - fC x‖ := Complex.abs_re_le_norm _
    nlinarith [sq_abs (g x - fC x).re, abs_nonneg (g x - fC x).re]
  have hFg_sq_int : Integrable (fun ξ : Euc d => ‖𝓕 g ξ‖ ^ 2) volume :=
    ((Lp.memLp (𝓕 Glp)).ae_eq hae_Fg).integrable_norm_pow (by norm_num)
  have hdiff_sq_int : Integrable (fun ξ : Euc d => ‖𝓕 g ξ - h ξ‖ ^ 2) volume :=
    ((Lp.memLp (𝓕 Glp - Hlp)).ae_eq hae_fsub).integrable_norm_pow (by norm_num)
  have hS_meas : MeasurableSet {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (measurable_const_smul _))
  have hfreq_le : (∫ ξ : Euc d, ‖𝓕 g ξ - h ξ‖ ^ 2) ≤
      ∫ ξ in {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖}, ‖𝓕 g ξ‖ ^ 2 := by
    rw [← integral_indicator hS_meas]
    apply integral_mono hdiff_sq_int (hFg_sq_int.indicator hS_meas)
    intro ξ
    dsimp only
    have hfactor : ‖𝓕 g ξ - h ξ‖ ^ 2 = (1 - b (a⁻¹ • ξ)) ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
      have : 𝓕 g ξ - h ξ = ((1 - b (a⁻¹ • ξ) : ℝ) : ℂ) * 𝓕 g ξ := by
        simp only [h, mR]; push_cast; ring
      rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hfactor]
    by_cases hξ : ξ ∈ {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖}
    · rw [Set.indicator_of_mem hξ]
      have hb0 : 0 ≤ b (a⁻¹ • ξ) := b.nonneg
      have hb1 : b (a⁻¹ • ξ) ≤ 1 := b.le_one
      have hsq : (1 - b (a⁻¹ • ξ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖𝓕 g ξ‖]
    · rw [Set.indicator_of_notMem hξ]
      have hle : ‖(2 * Real.pi) • ξ‖ ≤ R := not_lt.mp hξ
      have hnorm_in : ‖a⁻¹ • ξ‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
        rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le] at hle
        rw [show a⁻¹ = (2 * Real.pi) / R by simp [a, inv_div]]
        rw [div_mul_eq_mul_div, div_le_one hR]
        exact hle
      have hb_eq : b (a⁻¹ • ξ) = 1 :=
        b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm_in)
      rw [hb_eq, sub_self, zero_pow two_ne_zero, zero_mul]
  have htail_rescale : (∫ ξ in {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖}, ‖𝓕 g ξ‖ ^ 2) =
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by
    have hK_meas : MeasurableSet {K : Euc d | R < ‖K‖} :=
      measurableSet_lt measurable_const measurable_norm
    rw [← integral_indicator hS_meas, ← integral_indicator hK_meas]
    have hfun : (fun K : Euc d => ({K : Euc d | R < ‖K‖}).indicator (fun K => ‖hatInd O K‖ ^ 2) K) =
        fun K => ({ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖}).indicator (fun ξ => ‖𝓕 g ξ‖ ^ 2)
          ((2 * Real.pi)⁻¹ • K) := by
      ext K
      have hK_eq : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • K) = K := by
        rw [smul_smul, mul_inv_cancel₀ h2pi_ne, one_smul]
      by_cases hK : K ∈ {K : Euc d | R < ‖K‖}
      · have hK' : (2 * Real.pi)⁻¹ • K ∈ {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖} := by
          change R < ‖(2 * Real.pi) • ((2 * Real.pi)⁻¹ • K)‖
          rw [hK_eq]; exact hK
        rw [Set.indicator_of_mem hK, Set.indicator_of_mem hK']
        conv_lhs => rw [← hK_eq, hatInd_two_pi_smul_eq_fourier hOm]
      · have hK' : (2 * Real.pi)⁻¹ • K ∉ {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖} := by
          intro hmem
          change R < ‖(2 * Real.pi) • ((2 * Real.pi)⁻¹ • K)‖ at hmem
          rw [hK_eq] at hmem
          exact hK hmem
        rw [Set.indicator_of_notMem hK, Set.indicator_of_notMem hK']
    rw [hfun, MeasureTheory.Measure.integral_comp_smul volume _ (2 * Real.pi)⁻¹,
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr h2pi_pos) d)),
      inv_pow, inv_inv, smul_eq_mul, ← mul_assoc]
    have hrpow : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
      rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add h2pi_pos, neg_add_cancel,
        Real.rpow_zero]
    rw [hrpow, one_mul]
  have hL2_bound : (∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by
    calc (∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2)
        ≤ ∫ x : Euc d, ‖g x - fC x‖ ^ 2 := hL2_le_C
      _ = ∫ ξ : Euc d, ‖𝓕 g ξ - h ξ‖ ^ 2 := hL2_id
      _ ≤ ∫ ξ in {ξ : Euc d | R < ‖(2 * Real.pi) • ξ‖}, ‖𝓕 g ξ‖ ^ 2 := hfreq_le
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := htail_rescale
  -- 3. Convolution representation `fC x = ∫ y in O, a^d * ψS (a • (x - y)) dy` and gradient bound
  let ψa : Euc d → ℂ := fun z => (a ^ d : ℂ) * ψS (a • z)
  have hfC_conv : ∀ x : Euc d, fC x = ∫ y in O, ψa (x - y) := by
    intro x
    dsimp only [fC, h]
    rw [Real.fourierInv_eq']
    have hstep1 : (∫ ξ : Euc d,
        Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I) • (mR ξ * 𝓕 g ξ)) =
        ∫ ξ : Euc d, ∫ y in O,
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ (x - y) : ℂ)) * mR ξ := by
      congr 1; ext ξ
      have hFg_eq : 𝓕 g ξ = ∫ y in O, Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ ξ y : ℂ)) := by
        rw [Real.fourier_eq, ← MeasureTheory.integral_indicator hOm]
        congr 1; ext y
        by_cases hy : y ∈ O
        · simp only [g, Set.indicator_of_mem hy, Circle.smul_def, Real.fourierChar_apply, mul_one]
          congr 1; rw [real_inner_comm]; push_cast; ring
        · simp [g, hy]
      rw [hFg_eq, smul_eq_mul, ← mul_assoc, ← integral_const_mul]
      congr 1; ext y
      rw [inner_sub_right]
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((inner ℝ ξ x - inner ℝ ξ y : ℝ) : ℂ)) =
          Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ ξ y : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hstep1]
    -- Fubini on `volume.prod (volume.restrict O)`
    have hprod_int : Integrable (Function.uncurry fun (ξ y : Euc d) =>
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ (x - y) : ℂ)) * mR ξ)
        (volume.prod (volume.restrict O)) := by
      haveI : Fact (volume O < ⊤) := ⟨hOfin⟩
      have hdom : Integrable (fun p : Euc d × Euc d => ‖mR p.1‖ * (1 : ℝ))
          (volume.prod (volume.restrict O)) :=
        (hmR_cont.norm.integrable_of_hasCompactSupport hmR_cpt.norm).mul_prod (integrable_const 1)
      have hcont : Continuous (Function.uncurry fun (ξ y : Euc d) =>
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ (x - y) : ℂ)) * mR ξ) :=
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_fst.inner (continuous_const.sub continuous_snd))))).mul
          (hmR_cont.comp continuous_fst)
      refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, mul_one]
      have hre : (2 * Real.pi * Complex.I * (inner ℝ ξ (x - y) : ℂ)) =
          ((2 * Real.pi * inner ℝ ξ (x - y) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hre, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    congr 1; ext y
    dsimp only [ψa, ψS, mR]
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    have hsub_smul : (fun ξ : Euc d =>
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ (x - y) : ℂ)) * (b (a⁻¹ • ξ) : ℂ)) =
        fun ξ =>
          (fun η : Euc d => Complex.exp ((2 * Real.pi * inner ℝ η (a • (x - y)) : ℝ) * Complex.I) •
            bS η) (a⁻¹ • ξ) := by
      ext ξ
      dsimp only
      have hinner : inner ℝ (a⁻¹ • ξ) (a • (x - y)) = inner ℝ ξ (x - y) := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp
      rw [hinner, smul_eq_mul]
      congr 1
      congr 1; push_cast; ring
    rw [hsub_smul, MeasureTheory.Measure.integral_comp_smul volume
      (fun η : Euc d => Complex.exp ((2 * Real.pi * inner ℝ η (a • (x - y)) : ℝ) * Complex.I) • bS η) a⁻¹,
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos (inv_pos.mpr ha_pos) d)),
      inv_pow, inv_inv, Complex.real_smul, Complex.ofReal_pow]
  have hf_fderiv_le : ∀ x : Euc d, ‖fderiv ℝ f x‖ ≤ (1 + (1 / (2 * Real.pi)) * I_Dψ) * R := by
    intro x
    have hfC_eq : fC = fun z => ∫ y in O, ψa (z - y) := funext hfC_conv
    have hψa_deriv : ∀ (z y : Euc d),
        HasFDerivAt (fun w : Euc d => ψa (w - y))
          ((a ^ d : ℂ) • ((fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))).comp
            (a • ContinuousLinearMap.id ℝ (Euc d)))) z := by
      intro z y
      have h1 : HasFDerivAt (fun w : Euc d => w - y) (ContinuousLinearMap.id ℝ (Euc d)) z :=
        (hasFDerivAt_id z).sub_const y
      have h2 : HasFDerivAt (fun w : Euc d => a • (w - y)) (a • ContinuousLinearMap.id ℝ (Euc d)) z :=
        h1.const_smul a
      have h3 : HasFDerivAt (ψS : Euc d → ℂ) (fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))) (a • (z - y)) :=
        (ψS.smooth 1).differentiable (by norm_num) _ |>.hasFDerivAt
      have h4 := (h3.comp z h2).const_smul (a ^ d : ℂ)
      exact h4
    let F' : Euc d → Euc d → (Euc d →L[ℝ] ℂ) := fun z y =>
      (a ^ d : ℂ) • ((fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))).comp
        (a • ContinuousLinearMap.id ℝ (Euc d)))
    have hF'_norm : ∀ (z y : Euc d),
        ‖F' z y‖ ≤ a ^ (d + 1) * ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))‖ := by
      intro z y
      dsimp only [F']
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      calc a ^ d * ‖(fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))).comp
              (a • ContinuousLinearMap.id ℝ (Euc d))‖
          ≤ a ^ d * (‖fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))‖ *
              ‖a • ContinuousLinearMap.id ℝ (Euc d)‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ a ^ d * (‖fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))‖ * a) := by
            gcongr
            rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
            exact mul_le_of_le_one_right ha_pos.le ContinuousLinearMap.norm_id_le
        _ = a ^ (d + 1) * ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (z - y))‖ := by rw [pow_succ]; ring
    haveI : Fact (volume O < ⊤) := ⟨hOfin⟩
    have h_hasFDeriv : HasFDerivAt (fun z : Euc d => ∫ y in O, ψa (z - y))
        (∫ y in O, F' x y) x := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
        (bound := fun _ => a ^ (d + 1) * M_Dψ) Filter.univ_mem
        ?_ ?_ ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun z => ?_
        have hc : Continuous (fun y : Euc d => ψa (z - y)) :=
          continuous_const.mul (ψS.continuous.comp ((continuous_const_smul a).comp (continuous_const.sub continuous_id)))
        exact hc.aestronglyMeasurable
      · obtain ⟨M0, hM0⟩ := ψS.decay' 0 0
        have hc : Continuous (fun y : Euc d => ψa (x - y)) :=
          continuous_const.mul (ψS.continuous.comp ((continuous_const_smul a).comp (continuous_const.sub continuous_id)))
        refine (integrable_const (a ^ d * M0)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        dsimp only [ψa]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        exact mul_le_mul_of_nonneg_left
          (by have h0 := hM0 (a • (x - y)); rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0; exact h0)
          (pow_nonneg ha_pos.le d)
      · have hc : Continuous (fun y : Euc d => F' x y) := by
          dsimp only [F']
          have h1 : Continuous (fun y : Euc d => fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))) :=
            DψS.continuous.comp ((continuous_const_smul a).comp (continuous_const.sub continuous_id))
          exact (continuous_const_smul (a ^ d : ℂ)).comp
            ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) ℂ).flip
              (a • ContinuousLinearMap.id ℝ (Euc d)) |>.continuous.comp h1)
        exact hc.aestronglyMeasurable
      · exact Eventually.of_forall fun y z _ =>
          (hF'_norm z y).trans (mul_le_mul_of_nonneg_left (hDψ_bdd _) (pow_nonneg ha_pos.le (d + 1)))
      · exact integrable_const (a ^ (d + 1) * M_Dψ)
      · exact Eventually.of_forall fun y z _ => hψa_deriv z y
    have hfC_fderiv : fderiv ℝ fC x = ∫ y in O, F' x y := by
      rw [hfC_eq]; exact h_hasFDeriv.fderiv
    have hf_fderiv : fderiv ℝ f x = Complex.reCLM.comp (fderiv ℝ fC x) :=
      (Complex.reCLM.hasFDerivAt.comp x (hfC_smooth.differentiable (by norm_num) x).hasFDerivAt).fderiv
    have hnorm_re : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ fC x‖ := by
      rw [hf_fderiv]
      calc ‖Complex.reCLM.comp (fderiv ℝ fC x)‖
          ≤ ‖Complex.reCLM‖ * ‖fderiv ℝ fC x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ fC x‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
              simpa [one_mul] using Complex.abs_re_le_norm z
        _ = ‖fderiv ℝ fC x‖ := one_mul _
    have hInt_scaled : Integrable (fun y : Euc d =>
        a ^ (d + 1) * ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))‖) volume := by
      have h1 : Integrable (fun z : Euc d => ‖fderiv ℝ (ψS : Euc d → ℂ) (a • z)‖) volume :=
        hDψ_int.comp_smul ha_ne
      have h2 : Integrable (fun y : Euc d => ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))‖) volume :=
        h1.comp_sub_left x
      exact h2.const_mul (a ^ (d + 1))
    have hnorm_int : ‖∫ y in O, F' x y‖ ≤ a * I_Dψ := by
      calc ‖∫ y in O, F' x y‖
          ≤ ∫ y in O, ‖F' x y‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in O, a ^ (d + 1) * ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))‖ := by
            apply setIntegral_mono_on ?_ hInt_scaled.integrableOn hOm (fun y _ => hF'_norm x y)
            refine (integrable_const (a ^ (d + 1) * M_Dψ)).mono' ?_ (Eventually.of_forall fun y => ?_)
            · have hc : Continuous (fun y : Euc d => F' x y) := by
                dsimp only [F']
                have h1 : Continuous (fun y : Euc d => fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))) :=
                  DψS.continuous.comp ((continuous_const_smul a).comp (continuous_const.sub continuous_id))
                exact (continuous_const_smul (a ^ d : ℂ)).comp
                  ((ContinuousLinearMap.compL ℝ (Euc d) (Euc d) ℂ).flip
                    (a • ContinuousLinearMap.id ℝ (Euc d)) |>.continuous.comp h1)
              exact hc.norm.aestronglyMeasurable
            · rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (hF'_norm x y).trans (mul_le_mul_of_nonneg_left (hDψ_bdd _) (pow_nonneg ha_pos.le (d + 1)))
        _ ≤ ∫ y : Euc d, a ^ (d + 1) * ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))‖ :=
            setIntegral_le_integral hInt_scaled (Eventually.of_forall fun y =>
              mul_nonneg (pow_nonneg ha_pos.le (d + 1)) (norm_nonneg _))
        _ = a ^ (d + 1) * ∫ y : Euc d, ‖fderiv ℝ (ψS : Euc d → ℂ) (a • (x - y))‖ :=
            integral_const_mul _ _
        _ = a ^ (d + 1) * ∫ z : Euc d, ‖fderiv ℝ (ψS : Euc d → ℂ) (a • z)‖ := by
            congr 1
            exact MeasureTheory.integral_sub_left_eq_self
              (fun z : Euc d => ‖fderiv ℝ (ψS : Euc d → ℂ) (a • z)‖) volume x
        _ = a ^ (d + 1) * (a ^ d)⁻¹ * I_Dψ := by
            rw [MeasureTheory.Measure.integral_comp_smul volume
              (fun u : Euc d => ‖fderiv ℝ (ψS : Euc d → ℂ) u‖) a,
              finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos ha_pos d)),
              smul_eq_mul, mul_assoc]
        _ = a * I_Dψ := by
            rw [pow_succ]
            have hmul : a ^ d * a * (a ^ d)⁻¹ * I_Dψ = (a ^ d * (a ^ d)⁻¹) * (a * I_Dψ) := by ring
            rw [hmul, mul_inv_cancel₀ (pow_ne_zero d ha_ne), one_mul]
    have ha_eq : a * I_Dψ = (1 / (2 * Real.pi)) * I_Dψ * R := by
      dsimp only [a]; ring
    calc ‖fderiv ℝ f x‖
        ≤ ‖fderiv ℝ fC x‖ := hnorm_re
      _ = ‖∫ y in O, F' x y‖ := by rw [hfC_fderiv]
      _ ≤ a * I_Dψ := hnorm_int
      _ = (1 / (2 * Real.pi)) * I_Dψ * R := ha_eq
      _ ≤ (1 + (1 / (2 * Real.pi)) * I_Dψ) * R := by nlinarith
  exact ⟨f, hf_smooth, hf_L2, hf_fderiv_le, hf_err_int, hL2_bound⟩

private lemma strip_and_symmDiff_volume_le {d : ℕ}
    {O : Set (Euc d)} (hOm : MeasurableSet O)
    {f : Euc d → ℝ} (hf_cont : Continuous f)
    (hInt : Integrable (fun x : Euc d => (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2)) :
    let r : ℝ := ∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2
    0 ≤ r ∧
    volume {x : Euc d | (1 : ℝ) / 4 < f x ∧ f x < (3 : ℝ) / 4} ≤ ENNReal.ofReal (16 * r) ∧
    (∀ s : ℝ, (1 : ℝ) / 4 < s → s < (3 : ℝ) / 4 →
      volume (symmDiff {x : Euc d | s < f x} O) ≤ ENNReal.ofReal (16 * r)) := by
  intro r
  have hr_nonneg : 0 ≤ r := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hbound : ∀ (S : Set (Euc d)), MeasurableSet S →
      (∀ x ∈ S, ((1 : ℝ) / 16) ≤ (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) →
      volume S ≤ ENNReal.ofReal (16 * r) := by
    intro S hSm hS
    have hmeas_g : Measurable (fun x : Euc d => (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) :=
      ((measurable_const.indicator hOm).sub hf_cont.measurable).pow_const 2
    have hlin := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := volume)
      (ENNReal.measurable_ofReal.comp hmeas_g).aemeasurable
      (ENNReal.ofReal ((1 : ℝ) / 16))
    have hsub : S ⊆ {x : Euc d | ENNReal.ofReal ((1 : ℝ) / 16) ≤
        ENNReal.ofReal ((O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2)} := by
      intro x hx
      exact ENNReal.ofReal_le_ofReal (hS x hx)
    have hlint : (∫⁻ x : Euc d,
        ENNReal.ofReal ((O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2)) =
        ENNReal.ofReal r := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall fun x => sq_nonneg _)]
    have h1 : ENNReal.ofReal ((1 : ℝ) / 16) * volume S ≤ ENNReal.ofReal r := by
      calc ENNReal.ofReal ((1 : ℝ) / 16) * volume S
          ≤ ENNReal.ofReal ((1 : ℝ) / 16) *
              volume {x : Euc d | ENNReal.ofReal ((1 : ℝ) / 16) ≤
                ENNReal.ofReal ((O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2)} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le'
        _ ≤ ∫⁻ x : Euc d, ENNReal.ofReal ((O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) := hlin
        _ = ENNReal.ofReal r := hlint
    have h2 : ENNReal.ofReal (16 : ℝ) * (ENNReal.ofReal ((1 : ℝ) / 16) * volume S) ≤
        ENNReal.ofReal (16 : ℝ) * ENNReal.ofReal r :=
      mul_le_mul_of_nonneg_left h1 zero_le'
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
      show (16 : ℝ) * ((1 : ℝ) / 16) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by norm_num)] at h2
    exact h2
  refine ⟨hr_nonneg, ?_, ?_⟩
  · apply hbound
    · exact (isOpen_lt continuous_const hf_cont).inter
        (isOpen_lt hf_cont continuous_const) |>.measurableSet
    · intro x ⟨hx1, hx2⟩
      by_cases hxO : x ∈ O
      · simp only [Set.indicator_of_mem hxO]
        nlinarith
      · simp only [Set.indicator_of_notMem hxO]
        nlinarith
  · intro s hs1 hs2
    apply hbound
    · exact ((isOpen_lt continuous_const hf_cont).measurableSet).symmDiff hOm
    · intro x hx
      rcases hx with ⟨hxs, hxO⟩ | ⟨hxO, hxs⟩
      · simp only [Set.mem_setOf_eq] at hxs
        simp only [Set.indicator_of_notMem hxO]
        nlinarith
      · simp only [Set.mem_setOf_eq, not_lt] at hxs
        simp only [Set.indicator_of_mem hxO]
        nlinarith

/-- **Lemma 4.1 (part 1, eq. (4.4))**: Long momentum tail for every finite-volume measurable set. -/
theorem lem_4_1_tail
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (O : Set (Euc d)), MeasurableSet O → 0 < volume O → volume O < ⊤ →
        ∀ (R : ℝ), 0 < R →
          c_d * min (vol O) ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) / R) ≤
            ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by
  obtain ⟨C₁, hC₁, happrox⟩ := lem_4_1_smooth_approx d hd
  obtain ⟨c_iso, hc_iso, hiso⟩ := P.isoperimetric
  have h2pi_pos : (0 : ℝ) < (2 * Real.pi) ^ (d : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  set exp_d : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hexp_pos : 0 < exp_d := by
    unfold exp_d
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    exact div_pos (by linarith) (by linarith)
  have hhalf_exp_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ exp_d :=
    Real.rpow_pos_of_pos (by norm_num) _
  set c_a : ℝ := (2 * Real.pi) ^ (d : ℝ) / 32
  set c_b : ℝ := (2 * Real.pi) ^ (d : ℝ) * (c_iso * ((1 : ℝ) / 2) ^ exp_d / (32 * C₁))
  have hc_a : 0 < c_a := by unfold c_a; positivity
  have hc_b : 0 < c_b := div_pos (mul_pos hc_iso hhalf_exp_pos) (mul_pos (by norm_num) hC₁) |> mul_pos h2pi_pos
  refine ⟨min c_a c_b, lt_min hc_a hc_b, ?_⟩
  intro O hOm hO0 hOfin R hR
  obtain ⟨f, hf_smooth, hf_L2, hf_grad, hInt_diff, hr_tail⟩ := happrox O hOm hOfin R hR
  set r : ℝ := ∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2
  have hf_cont : Continuous f := hf_smooth.continuous
  obtain ⟨hr_nonneg, hvol_strip, hvol_symm⟩ := strip_and_symmDiff_volume_le hOm hf_cont hInt_diff
  have hvolO_pos : 0 < vol O := ENNReal.toReal_pos hO0.ne' hOfin.ne
  have htail_ge_r :
      (2 * Real.pi) ^ (d : ℝ) * r ≤ ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hr_tail h2pi_pos.le
    have h2pi_base : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcancel : (2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add h2pi_base, add_neg_cancel, Real.rpow_zero]
    calc (2 * Real.pi) ^ (d : ℝ) * r
        ≤ (2 * Real.pi) ^ (d : ℝ) *
            ((2 * Real.pi) ^ (-(d : ℝ)) * ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2) := hmul
      _ = ((2 * Real.pi) ^ (d : ℝ) * (2 * Real.pi) ^ (-(d : ℝ))) *
            ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by ring
      _ = ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := by rw [hcancel, one_mul]
  by_cases hr_big : vol O / 32 ≤ r
  · calc min c_a c_b * min (vol O) ((vol O) ^ exp_d / R)
        ≤ c_a * vol O := by
          refine mul_le_mul (min_le_left _ _) (min_le_left _ _) ?_ hc_a.le
          exact le_min hvolO_pos.le (by positivity)
      _ = (2 * Real.pi) ^ (d : ℝ) * (vol O / 32) := by unfold c_a; ring
      _ ≤ (2 * Real.pi) ^ (d : ℝ) * r := mul_le_mul_of_nonneg_left hr_big h2pi_pos.le
      _ ≤ ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := htail_ge_r
  · push_neg at hr_big
    -- Coarea bound on the strip `(1/4, 3/4)`
    have hcoarea := P.coarea_strip f hf_smooth hf_L2
    let strip : Set (Euc d) := {x : Euc d | (1 : ℝ) / 4 < f x ∧ f x < (3 : ℝ) / 4}
    have hcoarea_upper :
        (∫⁻ x in strip, ENNReal.ofReal ‖fderiv ℝ f x‖) ≤
          ENNReal.ofReal (16 * C₁ * R * r) := by
      calc (∫⁻ x in strip, ENNReal.ofReal ‖fderiv ℝ f x‖)
          ≤ ∫⁻ _ in strip, ENNReal.ofReal (C₁ * R) := by
            refine MeasureTheory.lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf_grad x)
        _ = ENNReal.ofReal (C₁ * R) * volume strip := by
            rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (C₁ * R) * ENNReal.ofReal (16 * r) :=
            mul_le_mul_of_nonneg_left hvol_strip zero_le'
        _ = ENNReal.ofReal (16 * C₁ * R * r) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC₁.le hR.le)]
            congr 1; ring
    -- Lower bound on `P.Per {x | s < f x}` for each `s ∈ (1/4, 3/4)`
    have hPer_lower : ∀ s ∈ Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
        ENNReal.ofReal (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d) ≤
          P.Per {x : Euc d | s < f x} := by
      intro s ⟨hs1, hs2⟩
      set Es : Set (Euc d) := {x : Euc d | s < f x}
      have hEs_meas : MeasurableSet Es := (isOpen_lt continuous_const hf_cont).measurableSet
      have hsymm := hvol_symm s hs1 hs2
      have hEs_sub : Es ⊆ O ∪ symmDiff Es O := fun x hx => by
        by_cases hxO : x ∈ O
        · exact Or.inl hxO
        · exact Or.inr (Or.inl ⟨hx, hxO⟩)
      have hEs_fin : volume Es < ⊤ := by
        calc volume Es ≤ volume (O ∪ symmDiff Es O) := measure_mono hEs_sub
          _ ≤ volume O + volume (symmDiff Es O) := measure_union_le _ _
          _ ≤ volume O + ENNReal.ofReal (16 * r) := add_le_add le_rfl hsymm
          _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hOfin, ENNReal.ofReal_lt_top⟩
      have hO_sub : O ⊆ Es ∪ symmDiff Es O := fun x hxO => by
        by_cases hxs : x ∈ Es
        · exact Or.inl hxs
        · exact Or.inr (Or.inr ⟨hxO, hxs⟩)
      have hO_le : volume O ≤ volume Es + ENNReal.ofReal (16 * r) := by
        calc volume O ≤ volume (Es ∪ symmDiff Es O) := measure_mono hO_sub
          _ ≤ volume Es + volume (symmDiff Es O) := measure_union_le _ _
          _ ≤ volume Es + ENNReal.ofReal (16 * r) := add_le_add le_rfl hsymm
      have hvolEs_ge : (1 : ℝ) / 2 * vol O ≤ vol Es := by
        have htoReal := ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨hEs_fin, ENNReal.ofReal_lt_top⟩).ne hO_le
        rw [ENNReal.toReal_add hEs_fin.ne ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr_nonneg)] at htoReal
        change vol O ≤ vol Es + 16 * r at htoReal
        linarith
      calc ENNReal.ofReal (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d)
          ≤ ENNReal.ofReal (c_iso * (vol Es) ^ exp_d) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc_iso.le)
            exact Real.rpow_le_rpow (by positivity) hvolEs_ge hexp_pos.le
        _ ≤ P.Per Es := hiso Es hEs_meas hEs_fin
    have hIoo_vol : volume (Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4)) = ENNReal.ofReal ((1 : ℝ) / 2) := by
      rw [Real.volume_Ioo]
      norm_num
    have hcoarea_lower :
        ENNReal.ofReal ((1 : ℝ) / 2 * (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d)) ≤
          ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per {x : Euc d | s < f x} := by
      calc ENNReal.ofReal ((1 : ℝ) / 2 * (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d))
          = ENNReal.ofReal (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d) *
              volume (Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4)) := by
            rw [hIoo_vol, ← ENNReal.ofReal_mul (mul_nonneg hc_iso.le (Real.rpow_nonneg (mul_nonneg (by norm_num) hvolO_pos.le) _))]
            congr 1; ring
        _ = ∫⁻ _ in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
              ENNReal.ofReal (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d) := by
            rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per {x : Euc d | s < f x} := by
            exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo hPer_lower
    have hineq_enn :
        ENNReal.ofReal ((1 : ℝ) / 2 * (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d)) ≤
          ENNReal.ofReal (16 * C₁ * R * r) :=
      hcoarea_lower.trans (hcoarea.trans hcoarea_upper)
    have hineq_real :
        (1 : ℝ) / 2 * (c_iso * ((1 : ℝ) / 2 * vol O) ^ exp_d) ≤ 16 * C₁ * R * r :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁.le) hR.le) hr_nonneg)).mp hineq_enn
    have hmul_rpow : ((1 : ℝ) / 2 * vol O) ^ exp_d = ((1 : ℝ) / 2) ^ exp_d * (vol O) ^ exp_d :=
      Real.mul_rpow (by norm_num) hvolO_pos.le
    rw [hmul_rpow] at hineq_real
    have hvolO_exp_pos : 0 < (vol O) ^ exp_d := Real.rpow_pos_of_pos hvolO_pos _
    have hr_ge : (c_iso * ((1 : ℝ) / 2) ^ exp_d / (32 * C₁)) * ((vol O) ^ exp_d / R) ≤ r := by
      rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
      linarith
    calc min c_a c_b * min (vol O) ((vol O) ^ exp_d / R)
        ≤ c_b * ((vol O) ^ exp_d / R) := by
          refine mul_le_mul (min_le_right _ _) (min_le_right _ _) ?_ hc_b.le
          exact le_min hvolO_pos.le (by positivity)
      _ = (2 * Real.pi) ^ (d : ℝ) *
            ((c_iso * ((1 : ℝ) / 2) ^ exp_d / (32 * C₁)) * ((vol O) ^ exp_d / R)) := by
          unfold c_b; ring
      _ ≤ (2 * Real.pi) ^ (d : ℝ) * r := mul_le_mul_of_nonneg_left hr_ge h2pi_pos.le
      _ ≤ ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2 := htail_ge_r

/-- Every right-lower-semicontinuous function `g : ℝ → ℝ≥0∞` on `Set.Ioo a b` is a.e.-measurable
on `Set.Ioo a b`: for any `c : ℝ≥0∞`, `U = {s ∈ Ioo a b | c < g s}` satisfies
`∀ s ∈ U, ∃ δ > 0, Ico s (s + δ) ⊆ U`, so `U` is the union of the open set
`V = ⋃_{s ∈ U} Ioo s (s + δ s)` and `U \ V`, which injects into `ℚ` via `(s, s + δ s)`. -/
private lemma aemeasurable_of_right_lsc_Ioo {a b : ℝ} {g : ℝ → ℝ≥0∞}
    (hlsc : ∀ s ∈ Set.Ioo a b,
      ∀ (u : ℕ → ℝ), (∀ n, s < u n) → Tendsto u atTop (nhds s) →
        g s ≤ liminf (fun n => g (u n)) atTop) :
    AEMeasurable g (volume.restrict (Set.Ioo a b)) := by
  have hmeas_gt : ∀ c : ℝ≥0∞, MeasurableSet {s : ℝ | s ∈ Set.Ioo a b ∧ c < g s} := by
    intro c
    let U : Set ℝ := {s : ℝ | s ∈ Set.Ioo a b ∧ c < g s}
    have hright : ∀ s : U, ∃ δ : ℝ, 0 < δ ∧ Set.Ico (s : ℝ) ((s : ℝ) + δ) ⊆ U := by
      rintro ⟨s, hsIoo, hcs⟩
      by_contra! hno
      have hex : ∀ n : ℕ, ∃ t : ℝ,
          t ∈ Set.Ico s (s + (1 : ℝ) / ((n : ℝ) + 1)) ∧ t ∉ U := by
        intro n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨t, ht1, ht2⟩ := Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) hpos)
        exact ⟨t, ht1, ht2⟩
      choose u hu_mem hu_notU using hex
      have hu_gt : ∀ n : ℕ, s < u n := by
        intro n
        rcases eq_or_lt_of_le (hu_mem n).1 with heq | hlt
        · exfalso; exact hu_notU n (heq ▸ ⟨hsIoo, hcs⟩)
        · exact hlt
      have hu_tend : Tendsto u atTop (nhds s) := by
        have hupper : Tendsto (fun n : ℕ => s + (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds s) := by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds hupper (fun n => (hu_mem n).1) (fun n => (hu_mem n).2.le)
      have hlim : g s ≤ liminf (fun n => g (u n)) atTop := hlsc s hsIoo u hu_gt hu_tend
      have hfreq : ∀ᶠ n : ℕ in atTop, g (u n) ≤ c := by
        have hlt_b : ∀ᶠ n : ℕ in atTop, u n < b :=
          hu_tend.eventually (gt_mem_nhds hsIoo.2)
        filter_upwards [hlt_b] with n hub
        have huIoo : u n ∈ Set.Ioo a b := ⟨lt_trans hsIoo.1 (hu_gt n), hub⟩
        by_contra! hgt
        exact hu_notU n ⟨huIoo, hgt⟩
      have hle_c : liminf (fun n => g (u n)) atTop ≤ c :=
        liminf_le_of_frequently_le' hfreq.frequently
      exact not_le_of_gt hcs (hlim.trans hle_c)
    choose δ hδ_pos hδ_sub using hright
    let V : Set ℝ := ⋃ x : U, Set.Ioo (x : ℝ) ((x : ℝ) + δ x)
    have hV_open : IsOpen V := isOpen_iUnion (fun _ => isOpen_Ioo)
    have hV_sub : V ⊆ U := Set.iUnion_subset (fun x =>
      Set.Subset.trans Set.Ioo_subset_Ico_self (hδ_sub x))
    let W : Set ℝ := U \ V
    have hU_eq : U = V ∪ W := (Set.union_diff_cancel hV_sub).symm
    have hrat : ∀ w : W, ∃ q : ℚ, (w : ℝ) < (q : ℝ) ∧ (q : ℝ) < (w : ℝ) + δ ⟨w.1, w.2.1⟩ :=
      fun w => exists_rat_btwn (lt_add_of_pos_right (w : ℝ) (hδ_pos ⟨w.1, w.2.1⟩))
    choose q hq1 hq2 using hrat
    have hq_inj : Function.Injective q := by
      intro w₁ w₂ hqeq
      by_contra hne
      have hval_ne : (w₁ : ℝ) ≠ (w₂ : ℝ) := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hw₂_in_V : (w₂ : ℝ) ∈ V := by
          refine Set.mem_iUnion.mpr ⟨⟨w₁.1, w₁.2.1⟩, hlt, ?_⟩
          have : (w₂ : ℝ) < (q w₂ : ℝ) := hq1 w₂
          rw [← hqeq] at this
          exact lt_trans this (hq2 w₁)
        exact w₂.2.2 hw₂_in_V
      · have hw₁_in_V : (w₁ : ℝ) ∈ V := by
          refine Set.mem_iUnion.mpr ⟨⟨w₂.1, w₂.2.1⟩, hgt, ?_⟩
          have : (w₁ : ℝ) < (q w₁ : ℝ) := hq1 w₁
          rw [hqeq] at this
          exact lt_trans this (hq2 w₂)
        exact w₁.2.2 hw₁_in_V
    have hW_count : W.Countable := Set.countable_coe_iff.mp (hq_inj.countable)
    change MeasurableSet U
    rw [hU_eq]
    exact hV_open.measurableSet.union hW_count.measurableSet
  have hmeas_ind : Measurable ((Set.Ioo a b).indicator g) := by
    refine measurable_of_Ioi fun c => ?_
    have heq : ((Set.Ioo a b).indicator g) ⁻¹' Set.Ioi c =
        {s : ℝ | s ∈ Set.Ioo a b ∧ c < g s} := by
      ext s
      by_cases hs : s ∈ Set.Ioo a b
      · simp only [Set.mem_preimage, Set.indicator_of_mem hs, Set.mem_Ioi, Set.mem_setOf_eq,
          hs, true_and]
      · simp only [Set.mem_preimage, Set.indicator_of_notMem hs, Set.mem_Ioi, not_lt_zero',
          Set.mem_setOf_eq, hs, false_and]
    rw [heq]
    exact hmeas_gt c
  have hae : (Set.Ioo a b).indicator g =ᵐ[volume.restrict (Set.Ioo a b)] g :=
    Filter.eventuallyEq_of_mem (ae_restrict_mem measurableSet_Ioo)
      (fun s hs => Set.indicator_of_mem hs _)
  exact hmeas_ind.aemeasurable.congr hae

/-- **Lemma 4.1 (part 2)**: If `Per(O) = ⊤`, then `R ∫_{|K| > R} |hatInd O K|² dK → ∞` as `R → ∞`. -/
theorem lem_4_1_inf_perimeter
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd)
    (O : Set (Euc d)) (hOm : MeasurableSet O) (hO0 : 0 < volume O) (hOfin : volume O < ⊤)
    (hinf : P.Per O = ⊤) :
    Tendsto (fun R : ℝ => R * ∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2) atTop atTop := by
  obtain ⟨C₁, hC₁, happrox⟩ := lem_4_1_smooth_approx d hd
  rw [Filter.tendsto_atTop_atTop]
  intro b
  by_contra! hnot
  -- Construct a sequence `R_j ≥ j + 1` with `R_j * ∫_{‖K‖ > R_j} ‖hatInd O K‖² < max b 1`
  set M : ℝ := max b 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hex : ∀ j : ℕ, ∃ R : ℝ, ((j : ℝ) + 1) ≤ R ∧
      R * (∫ K in {K : Euc d | R < ‖K‖}, ‖hatInd O K‖ ^ 2) < M := by
    intro j
    obtain ⟨R, hRj, hRb⟩ := hnot ((j : ℝ) + 1)
    exact ⟨R, hRj, lt_of_lt_of_le hRb (le_max_left _ _)⟩
  choose Rseq hRseq_ge hRseq_lt using hex
  have hRseq_pos : ∀ j : ℕ, 0 < Rseq j := fun j =>
    lt_of_lt_of_le (by positivity) (hRseq_ge j)
  have happrox_seq : ∀ j : ℕ, ∃ f : Euc d → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      MemLp f 2 volume ∧
      (∀ x : Euc d, ‖fderiv ℝ f x‖ ≤ C₁ * Rseq j) ∧
      Integrable (fun x : Euc d => (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ∧
      (∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - f x) ^ 2) ≤
        (2 * Real.pi) ^ (-(d : ℝ)) *
          ∫ K in {K : Euc d | Rseq j < ‖K‖}, ‖hatInd O K‖ ^ 2 :=
    fun j => happrox O hOm hOfin (Rseq j) (hRseq_pos j)
  choose fseq hf_smooth hf_L2 hf_grad hInt_diff hr_tail using happrox_seq
  let rseq : ℕ → ℝ := fun j =>
    ∫ x : Euc d, (O.indicator (fun _ => (1 : ℝ)) x - fseq j x) ^ 2
  have h2pi_inv_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(d : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hRr_le : ∀ j : ℕ, Rseq j * rseq j ≤ (2 * Real.pi) ^ (-(d : ℝ)) * M := by
    intro j
    calc Rseq j * rseq j
        ≤ Rseq j * ((2 * Real.pi) ^ (-(d : ℝ)) *
            ∫ K in {K : Euc d | Rseq j < ‖K‖}, ‖hatInd O K‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hr_tail j) (hRseq_pos j).le
      _ = (2 * Real.pi) ^ (-(d : ℝ)) *
            (Rseq j * ∫ K in {K : Euc d | Rseq j < ‖K‖}, ‖hatInd O K‖ ^ 2) := by ring
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * M :=
          mul_le_mul_of_nonneg_left (hRseq_lt j).le h2pi_inv_pos.le
  have hstrip_seq : ∀ j : ℕ,
      0 ≤ rseq j ∧
      volume {x : Euc d | (1 : ℝ) / 4 < fseq j x ∧ fseq j x < (3 : ℝ) / 4} ≤
        ENNReal.ofReal (16 * rseq j) ∧
      (∀ s : ℝ, (1 : ℝ) / 4 < s → s < (3 : ℝ) / 4 →
        volume (symmDiff {x : Euc d | s < fseq j x} O) ≤ ENNReal.ofReal (16 * rseq j)) :=
    fun j => strip_and_symmDiff_volume_le hOm (hf_smooth j).continuous (hInt_diff j)
  have hrseq_tendsto : Tendsto rseq atTop (nhds 0) := by
    have hbound_tendsto :
        Tendsto (fun j : ℕ => ((2 * Real.pi) ^ (-(d : ℝ)) * M) / ((j : ℝ) + 1))
          atTop (nhds 0) :=
      Filter.Tendsto.div_atTop
        (tendsto_const_nhds (x := (2 * Real.pi) ^ (-(d : ℝ)) * M))
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop
          (tendsto_const_nhds (x := (1 : ℝ))))
    refine squeeze_zero (fun j => (hstrip_seq j).1) (fun j => ?_) hbound_tendsto
    have h1 : Rseq j * rseq j ≤ (2 * Real.pi) ^ (-(d : ℝ)) * M := hRr_le j
    have h2 : ((j : ℝ) + 1) * rseq j ≤ (2 * Real.pi) ^ (-(d : ℝ)) * M :=
      (mul_le_mul_of_nonneg_right (hRseq_ge j) (hstrip_seq j).1).trans h1
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  -- For every `s ∈ (1/4, 3/4)`, `P.Per O ≤ liminf_j P.Per {x | s < fseq j x}`
  have hPer_lsc : ∀ s ∈ Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
      P.Per O ≤ liminf (fun j : ℕ => P.Per {x : Euc d | s < fseq j x}) atTop := by
    intro s ⟨hs1, hs2⟩
    apply P.lsc_vol O (fun j => {x : Euc d | s < fseq j x}) hOm
      (fun j => (isOpen_lt continuous_const (hf_smooth j).continuous).measurableSet)
    have htend : Tendsto (fun j : ℕ => ENNReal.ofReal (16 * rseq j)) atTop (nhds 0) := by
      have : Tendsto (fun j : ℕ => 16 * rseq j) atTop (nhds 0) := by
        simpa using hrseq_tendsto.const_mul 16
      simpa using ENNReal.tendsto_ofReal this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ => zero_le') (fun j => (hstrip_seq j).2.2 s hs1 hs2)
  -- Upper bound on `∫⁻ s in Ioo (1/4) (3/4), P.Per {x | s < fseq j x}` for each `j`
  have hcoarea_j : ∀ j : ℕ,
      (∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per {x : Euc d | s < fseq j x}) ≤
        ENNReal.ofReal (16 * C₁ * ((2 * Real.pi) ^ (-(d : ℝ)) * M)) := by
    intro j
    calc (∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per {x : Euc d | s < fseq j x})
        ≤ ∫⁻ x in {x : Euc d | (1 : ℝ) / 4 < fseq j x ∧ fseq j x < (3 : ℝ) / 4},
            ENNReal.ofReal ‖fderiv ℝ (fseq j) x‖ :=
          P.coarea_strip (fseq j) (hf_smooth j) (hf_L2 j)
      _ ≤ ∫⁻ _ in {x : Euc d | (1 : ℝ) / 4 < fseq j x ∧ fseq j x < (3 : ℝ) / 4},
            ENNReal.ofReal (C₁ * Rseq j) :=
          MeasureTheory.lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf_grad j x)
      _ = ENNReal.ofReal (C₁ * Rseq j) *
            volume {x : Euc d | (1 : ℝ) / 4 < fseq j x ∧ fseq j x < (3 : ℝ) / 4} := by
          rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (C₁ * Rseq j) * ENNReal.ofReal (16 * rseq j) :=
          mul_le_mul_of_nonneg_left (hstrip_seq j).2.1 zero_le'
      _ = ENNReal.ofReal (16 * C₁ * (Rseq j * rseq j)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₁.le (hRseq_pos j).le)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (16 * C₁ * ((2 * Real.pi) ^ (-(d : ℝ)) * M)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hRr_le j) (by positivity))
  have hmeas_Per : ∀ j : ℕ, AEMeasurable (fun s : ℝ => P.Per {x : Euc d | s < fseq j x})
      (volume.restrict (Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4))) := by
    intro j
    apply aemeasurable_of_right_lsc_Ioo
    intro s hs u hu_gt hu_tend
    have hfcont : Continuous (fseq j) := (hf_smooth j).continuous
    apply P.lsc_vol {x : Euc d | s < fseq j x} (fun n => {x : Euc d | u n < fseq j x})
      (isOpen_lt continuous_const hfcont).measurableSet
      (fun n => (isOpen_lt continuous_const hfcont).measurableSet)
    -- Show `volume (symmDiff {x | u n < fseq j x} {x | s < fseq j x}) → 0`
    -- Since `s < u n`, `symmDiff = {x | s < fseq j x ∧ fseq j x ≤ u n}` and `{x | s < fseq j x}` has finite measure (`MemLp (fseq j) 2 volume` and `s > 1/4 > 0`).
    have hs_pos : 0 < s := lt_trans (by norm_num) hs.1
    have hfin_s : volume {x : Euc d | s < fseq j x} < ⊤ := by
      have hInt_sq : Integrable (fun x : Euc d => ‖fseq j x‖ ^ 2) volume :=
        (hf_L2 j).integrable_norm_pow (by norm_num)
      have hcheb := MeasureTheory.mul_meas_ge_le_lintegral₀ (μ := volume)
        (ENNReal.measurable_ofReal.comp (hfcont.norm.pow 2).measurable).aemeasurable
        (ENNReal.ofReal (s ^ 2))
      have hsub : {x : Euc d | s < fseq j x} ⊆
          {x : Euc d | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (‖fseq j x‖ ^ 2)} := by
        intro x hx
        simp only [Set.mem_setOf_eq] at hx ⊢
        apply ENNReal.ofReal_le_ofReal
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
      have hpos_s2 : ENNReal.ofReal (s ^ 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs_pos)).ne'
      have hlint_sq_lt : (∫⁻ x : Euc d, ENNReal.ofReal (‖fseq j x‖ ^ 2)) < ⊤ := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_sq
          (Eventually.of_forall fun _ => sq_nonneg _)]
        exact ENNReal.ofReal_lt_top
      have hmul_lt : ENNReal.ofReal (s ^ 2) * volume {x : Euc d | s < fseq j x} < ⊤ := by
        calc ENNReal.ofReal (s ^ 2) * volume {x : Euc d | s < fseq j x}
            ≤ ENNReal.ofReal (s ^ 2) *
                volume {x : Euc d | ENNReal.ofReal (s ^ 2) ≤ ENNReal.ofReal (‖fseq j x‖ ^ 2)} :=
              mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le'
          _ ≤ ∫⁻ x : Euc d, ENNReal.ofReal (‖fseq j x‖ ^ 2) := hcheb
          _ < ⊤ := hlint_sq_lt
      by_contra htop
      have htop_eq : volume {x : Euc d | s < fseq j x} = ⊤ := top_unique (not_lt.mp htop)
      rw [htop_eq, ENNReal.mul_top hpos_s2] at hmul_lt
      exact lt_irrefl _ hmul_lt
    -- Use monotone intersection along `t_k = s + 1/(k+1)` to avoid non-monotonicity of `u n`
    have htend_k : Tendsto
        (fun k : ℕ => volume {x : Euc d | s < fseq j x ∧ fseq j x ≤ s + 1 / ((k : ℝ) + 1)})
        atTop (nhds 0) := by
      let Ak : ℕ → Set (Euc d) :=
        fun k => {x : Euc d | s < fseq j x ∧ fseq j x ≤ s + 1 / ((k : ℝ) + 1)}
      have hAk_meas : ∀ k : ℕ, MeasurableSet (Ak k) := fun k =>
        (isOpen_lt continuous_const hfcont).measurableSet.inter
          (isClosed_le hfcont continuous_const).measurableSet
      have hAk_anti : Antitone Ak := by
        intro k₁ k₂ hk x ⟨hx1, hx2⟩
        refine ⟨hx1, hx2.trans ?_⟩
        gcongr
      have hAk_fin : ∃ k : ℕ, volume (Ak k) ≠ ⊤ :=
        ⟨0, (lt_of_le_of_lt (measure_mono fun x hx => hx.1) hfin_s).ne⟩
      have hAk_iInter : (⋂ k : ℕ, Ak k) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, Ak, Set.mem_setOf_eq]
        intro h
        have hfx_gt : s < fseq j x := (h 0).1
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hfx_gt)
        have hAk_k := (h k).2
        have : 1 / ((k : ℝ) + 1) < fseq j x - s := hk
        linarith
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => (hAk_meas k).nullMeasurableSet) hAk_anti hAk_fin
      rw [hAk_iInter, measure_empty] at ht
      exact ht
    rw [ENNReal.tendsto_atTop_zero] at htend_k ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := htend_k ε hε
    have hu_lt : ∀ᶠ n : ℕ in atTop, u n ≤ s + 1 / ((K : ℝ) + 1) :=
      (hu_tend.eventually (gt_mem_nhds (lt_add_of_pos_right s (by positivity)))).mono
        fun n hn => hn.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hu_lt
    refine ⟨N, fun n hn => ?_⟩
    have hsymm_sub : symmDiff {x : Euc d | u n < fseq j x} {x : Euc d | s < fseq j x} ⊆
        {x : Euc d | s < fseq j x ∧ fseq j x ≤ s + 1 / ((K : ℝ) + 1)} := by
      intro x hx
      rcases hx with ⟨hxu, hxs⟩ | ⟨hxs, hxu⟩
      · exfalso; exact hxs (lt_trans (hu_gt n) hxu)
      · simp only [Set.mem_setOf_eq, not_lt] at hxs hxu ⊢
        exact ⟨hxs, hxu.trans (hN n hn)⟩
    exact (measure_mono hsymm_sub).trans (hK K le_rfl)
  have hIoo_vol : volume (Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4)) = ENNReal.ofReal ((1 : ℝ) / 2) := by
    rw [Real.volume_Ioo]
    norm_num
  have hfatou :
      (∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
        liminf (fun j : ℕ => P.Per {x : Euc d | s < fseq j x}) atTop) ≤
      liminf (fun j : ℕ =>
        ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per {x : Euc d | s < fseq j x}) atTop :=
    MeasureTheory.lintegral_liminf_le' hmeas_Per
  have htop_le :
      (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (16 * C₁ * ((2 * Real.pi) ^ (-(d : ℝ)) * M)) := by
    have hhalf_ne : ENNReal.ofReal ((1 : ℝ) / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    calc (⊤ : ℝ≥0∞)
        = (⊤ : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / 2) := (ENNReal.top_mul hhalf_ne).symm
      _ = P.Per O * volume (Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4)) := by rw [hinf, hIoo_vol]
      _ = ∫⁻ _ in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), P.Per O := by
          rw [MeasureTheory.lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
            liminf (fun j : ℕ => P.Per {x : Euc d | s < fseq j x}) atTop :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioo hPer_lsc
      _ ≤ liminf (fun j : ℕ =>
            ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4),
              P.Per {x : Euc d | s < fseq j x}) atTop := hfatou
      _ ≤ ENNReal.ofReal (16 * C₁ * ((2 * Real.pi) ^ (-(d : ℝ)) * M)) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall hcoarea_j)
  exact ENNReal.ofReal_ne_top (top_unique htop_le)

private lemma thm_1_2_sigma_eq_one
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (N : NeumannRieszData d O) (Λ : ℝ), 0 < Λ →
          ENNReal.ofReal
            (L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
              c₁ * min (vol O * Λ ^ (1 + (d : ℝ) / 2))
                ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2))) ≤
            N.rieszTrace 1 Λ := by
  obtain ⟨c_d, hc_d_pos, htail⟩ := lem_4_1_tail d hd P
  have hW1 : 0 < W_N_func d 1 := W_N_func_pos d hd zero_lt_one
  have hpi : 0 < (2 * Real.pi) ^ (-(2 * (d : ℝ))) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨(2 * Real.pi) ^ (-(2 * (d : ℝ))) * W_N_func d 1 * c_d, by positivity, ?_⟩
  intro O hO N Λ hΛ
  obtain ⟨hInt, hcor⟩ := cor_2_3_neumann d hd O hO N Λ hΛ
  have hOm : MeasurableSet O := hO.1.measurableSet
  have hsqrt : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ
  have htail_app := htail O hOm hO.2.1 hO.2.2 (Real.sqrt Λ) hsqrt
  have hcont_hat : Continuous (hatInd O) := continuous_hatInd hO.2.2
  have hset_le :
      (∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2) * W_N_func d 1 ≤
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by
    have h1 :
        (∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2) * W_N_func d 1 =
          ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2 * W_N_func d 1 := by
      rw [MeasureTheory.integral_mul_const]
    rw [h1]
    have h2 :
        (∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖}, ‖hatInd O K‖ ^ 2 * W_N_func d 1) ≤
          ∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖},
            ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by
      have hInt_on : IntegrableOn
          (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ))
          {K : Euc d | Real.sqrt Λ < ‖K‖} := hInt.integrableOn
      have hmeas_const : AEStronglyMeasurable
          (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d 1)
          (volume.restrict {K : Euc d | Real.sqrt Λ < ‖K‖}) :=
        ((hcont_hat.norm.pow 2).mul continuous_const).aestronglyMeasurable
      have hInt_const : IntegrableOn
          (fun K : Euc d => ‖hatInd O K‖ ^ 2 * W_N_func d 1)
          {K : Euc d | Real.sqrt Λ < ‖K‖} := by
        refine hInt_on.mono' hmeas_const ?_
        filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet]
          with K hK
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt hW1))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        apply W_N_func_mono d zero_le_one
        have : Real.sqrt Λ < ‖K‖ := hK
        exact le_of_lt ((one_lt_div hsqrt).mpr this)
      refine MeasureTheory.setIntegral_mono_on hInt_const hInt_on
        (isOpen_lt continuous_const continuous_norm).measurableSet ?_
      intro K hK
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      apply W_N_func_mono d zero_le_one
      have : Real.sqrt Λ < ‖K‖ := hK
      exact le_of_lt ((one_lt_div hsqrt).mpr this)
    have h3 :
        (∫ K in {K : Euc d | Real.sqrt Λ < ‖K‖},
          ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) ≤
          ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by
      refine MeasureTheory.setIntegral_le_integral hInt (Eventually.of_forall ?_)
      intro K
      exact mul_nonneg (sq_nonneg _) (W_N_func_nonneg d (div_nonneg (norm_nonneg K) hsqrt.le))
    exact h2.trans h3
  have hΛ_pow : 0 < Λ ^ (1 + (d : ℝ) / 2) := Real.rpow_pos_of_pos hΛ _
  have hmin_eq :
      Λ ^ (1 + (d : ℝ) / 2) *
          min (vol O) ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) / Real.sqrt Λ) =
        min (vol O * Λ ^ (1 + (d : ℝ) / 2))
          ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2)) := by
    rw [mul_min_of_nonneg _ _ hΛ_pow.le]
    congr 1
    · ring
    · have hsq_rpow : Real.sqrt Λ = Λ ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow Λ
      rw [hsq_rpow]
      have hdiv :
          Λ ^ (1 + (d : ℝ) / 2) * ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) / Λ ^ ((1 : ℝ) / 2)) =
            (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * (Λ ^ (1 + (d : ℝ) / 2) / Λ ^ ((1 : ℝ) / 2)) := by
        ring
      rw [hdiv, ← Real.rpow_sub hΛ]
      congr 2
      ring
  have hstep1 :
      c_d * W_N_func d 1 * min (vol O) ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) / Real.sqrt Λ) ≤
        ∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ) := by
    nlinarith [htail_app, hset_le, hW1]
  have hstep2 := mul_le_mul_of_nonneg_left hstep1
    (mul_nonneg hpi.le hΛ_pow.le)
  have hstep3 :
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * W_N_func d 1 * c_d *
          min (vol O * Λ ^ (1 + (d : ℝ) / 2))
            ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2)) ≤
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
          (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
    calc
      L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
          (2 * Real.pi) ^ (-(2 * (d : ℝ))) * W_N_func d 1 * c_d *
            min (vol O * Λ ^ (1 + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2))
        = L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
            ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2)) *
              (c_d * W_N_func d 1 *
                min (vol O) ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) / Real.sqrt Λ)) := by
          rw [← hmin_eq]
          ring
      _ ≤ L_const 1 d * vol O * Λ ^ (1 + (d : ℝ) / 2) +
            (2 * Real.pi) ^ (-(2 * (d : ℝ))) * Λ ^ (1 + (d : ℝ) / 2) *
              (∫ K : Euc d, ‖hatInd O K‖ ^ 2 * W_N_func d (‖K‖ / Real.sqrt Λ)) := by
          linarith
  exact (ENNReal.ofReal_le_ofReal hstep3).trans hcor

/-- **Theorem 1.2 (`ac:thm:neumann`, eq. (1.4))**. -/
theorem thm_1_2_neumann_proof
    (d : ℕ) (hd : 2 ≤ d) (σ : ℝ) (hσ : 1 ≤ σ)
    (P : DeGiorgiPerimeterData d hd) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (N : NeumannRieszData d O) (Λ : ℝ), 0 < Λ →
          ENNReal.ofReal
            (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) +
              c * min (vol O * Λ ^ (σ + (d : ℝ) / 2))
                ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2))) ≤
            N.rieszTrace σ Λ := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_gt
  · exact thm_1_2_sigma_eq_one d hd P
  · obtain ⟨c₁, hc₁, h1⟩ := thm_1_2_sigma_eq_one d hd P
    have hpow2 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hpow_sig : (0 : ℝ) < ((1 : ℝ) / 2) ^ (σ - 1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    set c : ℝ := c₁ * σ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * ((1 : ℝ) / 2) ^ (σ - 1)
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c, hc, ?_⟩
    intro O hO N Λ hΛ
    have hAL := N.rieszTrace_aizenmanLieb σ Λ hσ_gt hΛ
    have hweyl_AL := aizenman_lieb_weyl_const (d := d) (by omega) hσ_gt hΛ
    have h_pow_int_full :
        IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume 0 Λ := by
      have h1 : IntervalIntegrable (fun u : ℝ => u ^ (σ - 2)) volume 0 Λ :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h2 := h1.comp_sub_left Λ
      simpa [sub_zero] using h2.symm
    set g_rem : ℝ → ℝ := fun μ =>
      if 0 < μ then
        c₁ * min (vol O * μ ^ (1 + (d : ℝ) / 2))
          ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2))
      else 0
    set g_low : ℝ → ℝ := fun μ =>
      L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2) + g_rem μ
    have hcont_weyl : Continuous (fun μ : ℝ => L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2)) :=
      continuous_const.mul (Real.continuous_rpow_const (by positivity))
    have hcont_rem_aux : Continuous (fun μ : ℝ =>
        c₁ * min (vol O * μ ^ (1 + (d : ℝ) / 2))
          ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2))) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      exact continuous_const.mul
        ((continuous_const.mul (Real.continuous_rpow_const (by positivity))).min
          (continuous_const.mul (Real.continuous_rpow_const (by linarith))))
    have hae_rem :
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_rem μ) =ᵐ[volume.restrict (Set.uIoc 0 Λ)]
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
            (c₁ * min (vol O * μ ^ (1 + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2)))) := by
      rw [Set.uIoc_of_le hΛ.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with μ hμ
      simp only [g_rem, if_pos hμ.1]
    have hInt_weyl : IntervalIntegrable
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2)))
        volume 0 Λ :=
      h_pow_int_full.mul_continuousOn hcont_weyl.continuousOn
    have hInt_rem_cont : IntervalIntegrable
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) *
          (c₁ * min (vol O * μ ^ (1 + (d : ℝ) / 2))
            ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2))))
        volume 0 Λ :=
      h_pow_int_full.mul_continuousOn hcont_rem_aux.continuousOn
    have hInt_rem : IntervalIntegrable
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_rem μ) volume 0 Λ :=
      hInt_rem_cont.congr_ae hae_rem.symm
    have hInt_low : IntervalIntegrable
        (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_low μ) volume 0 Λ := by
      have : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_low μ) =
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2)) +
            (Λ - μ) ^ (σ - 2) * g_rem μ) := by
        ext μ; simp only [g_low]; ring
      rw [this]
      exact hInt_weyl.add hInt_rem
    have hsplit_low :
        (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_low μ) =
          (∫ μ in (0 : ℝ)..Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2))) +
          (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_rem μ) := by
      have : (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_low μ) =
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2)) +
            (Λ - μ) ^ (σ - 2) * g_rem μ) := by
        ext μ; simp only [g_low]; ring
      rw [this, intervalIntegral.integral_add hInt_weyl hInt_rem]
    have hweyl_term :
        σ * (σ - 1) *
          (∫ μ in (0 : ℝ)..Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2))) =
          L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by
      have hfactor :
          (∫ μ in (0 : ℝ)..Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * vol O * μ ^ (1 + (d : ℝ) / 2))) =
            vol O * (∫ μ in (0 : ℝ)..Λ,
              (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext μ; ring
      rw [hfactor]
      calc σ * (σ - 1) * (vol O * ∫ μ in (0 : ℝ)..Λ,
            (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2)))
          = vol O * (σ * (σ - 1) * ∫ μ in (0 : ℝ)..Λ,
              (Λ - μ) ^ (σ - 2) * (L_const 1 d * μ ^ (1 + (d : ℝ) / 2))) := by ring
        _ = vol O * (L_const σ d * Λ ^ (σ + (d : ℝ) / 2)) := by rw [hweyl_AL]
        _ = L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) := by ring
    have hsub_left : Set.uIcc 0 (Λ / 2) ⊆ Set.uIcc 0 Λ := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hΛ.le]
      exact Set.Icc_subset_Icc le_rfl (by linarith)
    have hsub_right : Set.uIcc (Λ / 2) Λ ⊆ Set.uIcc 0 Λ := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hΛ.le]
      exact Set.Icc_subset_Icc (by linarith) le_rfl
    have hInt_rem_left :
        IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_rem μ) volume 0 (Λ / 2) :=
      hInt_rem.mono_set hsub_left
    have hInt_rem_right :
        IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_rem μ) volume (Λ / 2) Λ :=
      hInt_rem.mono_set hsub_right
    have hrem_split :=
      (intervalIntegral.integral_add_adjacent_intervals hInt_rem_left hInt_rem_right).symm
    have hrem_left_nonneg :
        0 ≤ ∫ μ in (0 : ℝ)..(Λ / 2), (Λ - μ) ^ (σ - 2) * g_rem μ := by
      apply intervalIntegral.integral_nonneg (by linarith)
      intro μ ⟨hμ0, hμ2⟩
      refine mul_nonneg (Real.rpow_nonneg (by linarith) _) ?_
      unfold g_rem
      split_ifs with hpos
      · refine mul_nonneg hc₁.le (le_min ?_ ?_)
        · exact mul_nonneg (vol_pos hO).le (Real.rpow_nonneg hpos.le _)
        · exact mul_nonneg (Real.rpow_nonneg (vol_pos hO).le _) (Real.rpow_nonneg hpos.le _)
      · exact le_rfl
    set M_Λ : ℝ := min (vol O * Λ ^ (1 + (d : ℝ) / 2))
      ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2))
    have hrem_on_half : ∀ μ ∈ Set.Icc (Λ / 2) Λ,
        c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ ≤ g_rem μ := by
      intro μ ⟨hμ_lo, hμ_hi⟩
      have hμ_pos : 0 < μ := by linarith
      simp only [g_rem, if_pos hμ_pos]
      have hvol_pos : 0 < vol O := vol_pos hO
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
      have hpow_a : ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * Λ ^ (1 + (d : ℝ) / 2) ≤
          μ ^ (1 + (d : ℝ) / 2) := by
        rw [← Real.mul_rpow (by norm_num) hΛ.le,
          show (1 : ℝ) / 2 * Λ = Λ / 2 by ring]
        exact Real.rpow_le_rpow (by positivity) hμ_lo (by positivity)
      have hpow_b : ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * Λ ^ (1 + ((d : ℝ) - 1) / 2) ≤
          μ ^ (1 + ((d : ℝ) - 1) / 2) := by
        have hhalf_le : ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) ≤
            ((1 : ℝ) / 2) ^ (1 + ((d : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        calc ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * Λ ^ (1 + ((d : ℝ) - 1) / 2)
            ≤ ((1 : ℝ) / 2) ^ (1 + ((d : ℝ) - 1) / 2) * Λ ^ (1 + ((d : ℝ) - 1) / 2) :=
              mul_le_mul_of_nonneg_right hhalf_le (Real.rpow_nonneg hΛ.le _)
          _ = (Λ / 2) ^ (1 + ((d : ℝ) - 1) / 2) := by
              rw [← Real.mul_rpow (by norm_num) hΛ.le]; congr 1; ring
          _ ≤ μ ^ (1 + ((d : ℝ) - 1) / 2) :=
              Real.rpow_le_rpow (by positivity) hμ_lo (by linarith)
      have hmin_bound :
          ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ ≤
            min (vol O * μ ^ (1 + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2)) := by
        refine le_min ?_ ?_
        · calc ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ
              ≤ ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * (vol O * Λ ^ (1 + (d : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hpow2.le
            _ = vol O * (((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * Λ ^ (1 + (d : ℝ) / 2)) := by ring
            _ ≤ vol O * μ ^ (1 + (d : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hpow_a hvol_pos.le
        · calc ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ
              ≤ ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) *
                  ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2)) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hpow2.le
            _ = (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) *
                  (((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * Λ ^ (1 + ((d : ℝ) - 1) / 2)) := by ring
            _ ≤ (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2) :=
                mul_le_mul_of_nonneg_left hpow_b (Real.rpow_nonneg hvol_pos.le _)
      calc c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ
          = c₁ * (((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) := by ring
        _ ≤ c₁ * min (vol O * μ ^ (1 + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * μ ^ (1 + ((d : ℝ) - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hmin_bound hc₁.le
    have hpow_right :
        IntervalIntegrable (fun μ : ℝ => (Λ - μ) ^ (σ - 2)) volume (Λ / 2) Λ :=
      h_pow_int_full.mono_set hsub_right
    have hrem_right_ge :
        (c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) *
            (∫ μ in (Λ / 2)..Λ, (Λ - μ) ^ (σ - 2)) ≤
          ∫ μ in (Λ / 2)..Λ, (Λ - μ) ^ (σ - 2) * g_rem μ := by
      have hconst_mul :
          (c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) *
              (∫ μ in (Λ / 2)..Λ, (Λ - μ) ^ (σ - 2)) =
            ∫ μ in (Λ / 2)..Λ,
              (Λ - μ) ^ (σ - 2) * (c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) := by
        rw [mul_comm, ← intervalIntegral.integral_mul_const]
      rw [hconst_mul]
      apply intervalIntegral.integral_mono_on (by linarith)
        (hpow_right.mul_const _) hInt_rem_right
      intro μ hμ
      rcases eq_or_lt_of_le hμ.2 with rfl | hμ_lt
      · by_cases hσ2 : σ - 2 = 0
        · simp only [sub_self, hσ2, Real.rpow_zero, one_mul]
          exact hrem_on_half μ hμ
        · rw [sub_self, Real.zero_rpow hσ2, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hrem_on_half μ hμ)
          (Real.rpow_nonneg (sub_pos.mpr hμ_lt).le _)
    have hint_pow_eval :
        (∫ μ in (Λ / 2)..Λ, (Λ - μ) ^ (σ - 2)) = (Λ / 2) ^ (σ - 1) / (σ - 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (σ - 2)) Λ,
        sub_self, show Λ - Λ / 2 = Λ / 2 by ring,
        integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, show σ - 2 + 1 = σ - 1 by ring]
    have hM_scale :
        Λ ^ (σ - 1) * M_Λ =
          min (vol O * Λ ^ (σ + (d : ℝ) / 2))
            ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2)) := by
      have hΛpow_pos : 0 ≤ Λ ^ (σ - 1) := Real.rpow_nonneg hΛ.le _
      unfold M_Λ
      rw [mul_min_of_nonneg _ _ hΛpow_pos]
      congr 1
      · calc Λ ^ (σ - 1) * (vol O * Λ ^ (1 + (d : ℝ) / 2))
            = vol O * (Λ ^ (σ - 1) * Λ ^ (1 + (d : ℝ) / 2)) := by ring
          _ = vol O * Λ ^ (σ + (d : ℝ) / 2) := by
              rw [← Real.rpow_add hΛ]; congr 2; ring
      · calc Λ ^ (σ - 1) *
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (1 + ((d : ℝ) - 1) / 2))
            = (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) *
                (Λ ^ (σ - 1) * Λ ^ (1 + ((d : ℝ) - 1) / 2)) := by ring
          _ = (vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2) := by
              rw [← Real.rpow_add hΛ]; congr 2; ring
    have hrem_scaled :
        c * min (vol O * Λ ^ (σ + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2)) ≤
          σ * (σ - 1) * (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_rem μ) := by
      have hhalf_rpow : (Λ / 2) ^ (σ - 1) = ((1 : ℝ) / 2) ^ (σ - 1) * Λ ^ (σ - 1) := by
        rw [← Real.mul_rpow (by norm_num) hΛ.le]; congr 1; ring
      have hσ1_ne : σ - 1 ≠ 0 := by linarith
      have hσ_coeff_pos : 0 ≤ σ * (σ - 1) := by nlinarith
      have h1_int :
          (c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) *
              ((Λ / 2) ^ (σ - 1) / (σ - 1)) ≤
            ∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_rem μ := by
        rw [← hint_pow_eval, hrem_split]
        linarith [hrem_left_nonneg, hrem_right_ge]
      calc c * min (vol O * Λ ^ (σ + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2))
          = c * (Λ ^ (σ - 1) * M_Λ) := by rw [hM_scale]
        _ = σ * (σ - 1) *
              ((c₁ * ((1 : ℝ) / 2) ^ (1 + (d : ℝ) / 2) * M_Λ) *
                ((Λ / 2) ^ (σ - 1) / (σ - 1))) := by
            rw [hhalf_rpow]; unfold c
            field_simp [hσ1_ne]
        _ ≤ σ * (σ - 1) * (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_rem μ) :=
            mul_le_mul_of_nonneg_left h1_int hσ_coeff_pos
    have hσ_coeff_pos : 0 ≤ σ * (σ - 1) := by nlinarith
    have hlow_real :
        L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) +
          c * min (vol O * Λ ^ (σ + (d : ℝ) / 2))
            ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2)) ≤
          σ * (σ - 1) * (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_low μ) := by
      rw [hsplit_low, mul_add, hweyl_term]
      linarith
    -- Lift to `ℝ≥0∞` via `ofReal_integral_eq_lintegral_ofReal` and `lintegral_mono_ae`!
    have hInt_low_Ioo :
        IntegrableOn (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_low μ) (Set.Ioo (0 : ℝ) Λ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hΛ.le).mp hInt_low
    have hlow_nonneg_Ioo :
        0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) Λ)]
          (fun μ : ℝ => (Λ - μ) ^ (σ - 2) * g_low μ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
      refine mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hμ.2).le _) ?_
      have hL1_nn : 0 ≤ L_const 1 d := (L_const_pos 1 (by norm_num) d).le
      have hg_rem_nn : 0 ≤ g_rem μ := by
        simp only [g_rem, if_pos hμ.1]
        refine mul_nonneg hc₁.le (le_min ?_ ?_)
        · exact mul_nonneg (vol_pos hO).le (Real.rpow_nonneg hμ.1.le _)
        · exact mul_nonneg (Real.rpow_nonneg (vol_pos hO).le _) (Real.rpow_nonneg hμ.1.le _)
      exact add_nonneg (mul_nonneg (mul_nonneg hL1_nn (vol_pos hO).le) (Real.rpow_nonneg hμ.1.le _))
        hg_rem_nn
    have hlow_eq_Ioo :
        (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_low μ) =
          ∫ μ in Set.Ioo (0 : ℝ) Λ, (Λ - μ) ^ (σ - 2) * g_low μ := by
      rw [intervalIntegral.integral_of_le hΛ.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    calc
      ENNReal.ofReal
          (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2) +
            c * min (vol O * Λ ^ (σ + (d : ℝ) / 2))
              ((vol O) ^ (((d : ℝ) - 1) / (d : ℝ)) * Λ ^ (σ + ((d : ℝ) - 1) / 2)))
        ≤ ENNReal.ofReal (σ * (σ - 1) * (∫ μ in (0 : ℝ)..Λ, (Λ - μ) ^ (σ - 2) * g_low μ)) :=
          ENNReal.ofReal_le_ofReal hlow_real
      _ = ENNReal.ofReal (σ * (σ - 1)) *
            ENNReal.ofReal (∫ μ in Set.Ioo (0 : ℝ) Λ, (Λ - μ) ^ (σ - 2) * g_low μ) := by
          rw [hlow_eq_Ioo, ENNReal.ofReal_mul hσ_coeff_pos]
      _ = ENNReal.ofReal (σ * (σ - 1)) *
            ∫⁻ μ in Set.Ioo (0 : ℝ) Λ, ENNReal.ofReal ((Λ - μ) ^ (σ - 2) * g_low μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hInt_low_Ioo hlow_nonneg_Ioo]
      _ ≤ ENNReal.ofReal (σ * (σ - 1)) *
            ∫⁻ μ in Set.Ioo (0 : ℝ) Λ,
              ENNReal.ofReal ((Λ - μ) ^ (σ - 2)) * N.rieszTrace 1 μ := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with μ hμ
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hμ.2).le _)]
          gcongr
          simpa only [g_low, g_rem, if_pos hμ.1] using h1 O hO N μ hμ.1
      _ = N.rieszTrace σ Λ := hAL.symm

end PolyaSums

end
