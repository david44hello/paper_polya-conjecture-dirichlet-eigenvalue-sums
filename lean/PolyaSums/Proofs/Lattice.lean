-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 7: Theorem 1.8 (Freericks–Lieb–Ueltschi Lattice Bound) — 100% Unconditional

Proves Theorem 1.8 completely from Lean's three standard axioms (zero external hypotheses):
- Existence of `μ ∈ (0, 4d)` with `fermiVol d μ = (2π)^d ρ` for every `d ≥ 1` and `0 < ρ < 1`
- Lattice Proposition 2.1 (eq. (7.1))
- Bond identity `(2π)^{-d} ∫_{𝕋^d} |latHatInd Ω(k)|² ε(k) dk = |∂_e Ω|`
- Existence of a strictly positive constant `α > 0` yielding the edge-boundary remainder
- Theorem 1.8 (`thm_1_8_lattice_proof`)
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Basic properties of `latSymbol`, `TorusBox`, and `fermiSet` -/

private lemma latSymbol_nonneg {d : ℕ} (k : Fin d → ℝ) : 0 ≤ latSymbol k := by
  unfold latSymbol
  apply Finset.sum_nonneg
  intro i _
  have h := Real.cos_le_one (k i)
  linarith

private lemma latSymbol_le {d : ℕ} (k : Fin d → ℝ) : latSymbol k ≤ 4 * (d : ℝ) := by
  unfold latSymbol
  calc ∑ i : Fin d, (2 - 2 * Real.cos (k i))
      ≤ ∑ _i : Fin d, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := Real.neg_one_le_cos (k i)
        linarith
    _ = 4 * (d : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

private lemma continuous_latSymbol {d : ℕ} : Continuous (latSymbol (d := d)) := by
  unfold latSymbol
  apply continuous_finset_sum
  intro i _
  exact continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_apply i)))

private lemma measurable_latSymbol {d : ℕ} : Measurable (latSymbol (d := d)) :=
  continuous_latSymbol.measurable

private lemma measurableSet_torusBox (d : ℕ) : MeasurableSet (TorusBox d) := by
  apply MeasurableSet.univ_pi
  intro _
  exact measurableSet_Ico

private lemma measurableSet_fermiSet {d : ℕ} (μ : ℝ) : MeasurableSet (fermiSet (d := d) μ) := by
  unfold fermiSet
  exact (measurableSet_torusBox d).inter (measurableSet_lt measurable_latSymbol measurable_const)

private lemma volume_univ_pi_eq {d : ℕ} (s : Fin d → Set ℝ) :
    volume (Set.univ.pi s) = ∏ i : Fin d, volume (s i) := by
  change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) (Set.univ.pi s) = _
  exact Measure.pi_pi (fun _ : Fin d => (volume : Measure ℝ)) s

private lemma volume_torusBox (d : ℕ) :
    volume (TorusBox d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  unfold TorusBox
  rw [volume_univ_pi_eq]
  simp only [Real.volume_Ico, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_torusBox_lt_top (d : ℕ) : volume (TorusBox d) < ⊤ := by
  rw [volume_torusBox]
  exact ENNReal.ofReal_lt_top

private lemma volume_fermiSet_lt_top {d : ℕ} (μ : ℝ) : volume (fermiSet (d := d) μ) < ⊤ :=
  lt_of_le_of_lt (measure_mono (fun _ hp => hp.1)) (volume_torusBox_lt_top d)

private lemma fermiVol_nonpos {d : ℕ} {μ : ℝ} (hμ : μ ≤ 0) : fermiVol d μ = 0 := by
  unfold fermiVol
  have hempty : fermiSet (d := d) μ = ∅ := by
    ext p
    simp only [fermiSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    exact le_trans hμ (latSymbol_nonneg p)
  rw [hempty, measure_empty, ENNReal.toReal_zero]

private lemma fermiVol_mono {d : ℕ} : Monotone (fermiVol d) := by
  intro μ₁ μ₂ h
  unfold fermiVol
  apply ENNReal.toReal_mono (volume_fermiSet_lt_top μ₂).ne
  apply measure_mono
  intro p hp
  exact ⟨hp.1, lt_of_lt_of_le hp.2 h⟩

private lemma fermiVol_gt_zero {d : ℕ} {μ : ℝ} (hμ : 0 < μ) : 0 < fermiVol d μ := by
  unfold fermiVol
  have h0 : latSymbol (0 : Fin d → ℝ) = 0 := by
    simp [latSymbol]
  have hcont : ContinuousAt (latSymbol (d := d)) 0 := continuous_latSymbol.continuousAt
  rcases Metric.continuousAt_iff.mp hcont μ hμ with ⟨δ, hδ, hball⟩
  let r := min (δ / 2) (Real.pi / 2)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (-r) r)
  have hB_sub : B ⊆ fermiSet (d := d) μ := by
    intro p hp
    refine ⟨?_, ?_⟩
    · intro i _
      have hpi : p i ∈ Set.Ioo (-r) r := hp i trivial
      have hr_pi : r ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
      exact ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
    · have hdist : dist p 0 < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        have hpi : p i ∈ Set.Ioo (-r) r := hp i trivial
        have hr_δ : r ≤ δ / 2 := min_le_left _ _
        simp only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt]
        exact ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
      have hlt := hball hdist
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (latSymbol_nonneg p)] at hlt
      exact hlt
  have hB_vol : volume B = ENNReal.ofReal ((2 * r) ^ d) := by
    simp only [B, volume_univ_pi_eq, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity)]
  have hB_pos : 0 < volume B := by
    rw [hB_vol]
    exact ENNReal.ofReal_pos.mpr (pow_pos (by linarith) d)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hB_pos (measure_mono hB_sub)).ne'
    (volume_fermiSet_lt_top μ).ne

private lemma fermiVol_lt_full {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : μ < 4 * (d : ℝ)) :
    fermiVol d μ < (2 * Real.pi) ^ d := by
  let p₀ : Fin d → ℝ := fun _ => -Real.pi
  have hp₀_val : latSymbol p₀ = 4 * (d : ℝ) := by
    unfold latSymbol
    simp only [p₀, Real.cos_neg, Real.cos_pi]
    norm_num
    ring
  have hcont : ContinuousAt (latSymbol (d := d)) p₀ := continuous_latSymbol.continuousAt
  have hε : 0 < 4 * (d : ℝ) - μ := sub_pos.mpr hμ
  rcases Metric.continuousAt_iff.mp hcont (4 * (d : ℝ) - μ) hε with ⟨δ, hδ, hball⟩
  let r := min (δ / 2) Real.pi
  have hr : 0 < r := lt_min (by linarith) Real.pi_pos
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Ico (-Real.pi) (-Real.pi + r))
  have hB_sub_box : B ⊆ TorusBox d := by
    intro p hp i _
    have hpi := hp i trivial
    have hr_pi : r ≤ Real.pi := min_le_right _ _
    exact ⟨hpi.1, lt_of_lt_of_le hpi.2 (by linarith)⟩
  have hB_disj : Disjoint B (fermiSet (d := d) μ) := by
    rw [Set.disjoint_left]
    intro p hpB hpF
    have hdist : dist p p₀ < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have hpi := hpB i trivial
      have hr_δ : r ≤ δ / 2 := min_le_left _ _
      simp only [p₀, Real.dist_eq, sub_neg_eq_add, abs_lt]
      exact ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
    have hlt := hball hdist
    rw [hp₀_val, Real.dist_eq, abs_lt] at hlt
    linarith [hpF.2, hlt.1]
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hB_vol : volume B = ENNReal.ofReal (r ^ d) := by
    simp only [B, volume_univ_pi_eq, Real.volume_Ico, add_sub_cancel_left,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow hr.le]
  have hB_pos : 0 < (volume B).toReal := by
    rw [hB_vol, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
    exact pow_pos hr d
  have hunion : B ∪ fermiSet (d := d) μ ⊆ TorusBox d :=
    Set.union_subset hB_sub_box (fun _ hp => hp.1)
  have hle : volume B + volume (fermiSet (d := d) μ) ≤ volume (TorusBox d) := by
    rw [← measure_union hB_disj (measurableSet_fermiSet μ)]
    exact measure_mono hunion
  have htoReal : (volume B).toReal + fermiVol d μ ≤ (2 * Real.pi) ^ d := by
    unfold fermiVol
    have h1 := ENNReal.toReal_mono (volume_torusBox_lt_top d).ne hle
    rw [ENNReal.toReal_add (lt_of_le_of_lt (measure_mono hB_sub_box) (volume_torusBox_lt_top d)).ne
      (volume_fermiSet_lt_top μ).ne, volume_torusBox,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at h1
    exact h1
  linarith

/-! ### Level sets of `latSymbol` have measure zero, continuity of `fermiVol` -/

/-- For any `c : ℝ`, `{t ∈ [-π, π) | cos t = c}` has 1D Lebesgue measure `0` (in fact at most 2 points). -/
private lemma volume_Ico_cos_eq_zero (c : ℝ) :
    volume {t : ℝ | t ∈ Set.Ico (-Real.pi) Real.pi ∧ Real.cos t = c} = 0 := by
  by_cases hc : c ∈ Set.Icc (-1 : ℝ) 1
  · let a := Real.arccos c
    have hsub : {t : ℝ | t ∈ Set.Ico (-Real.pi) Real.pi ∧ Real.cos t = c} ⊆ {-a, a} := by
      intro t ⟨ht, hcos⟩
      have ha0 : 0 ≤ a := Real.arccos_nonneg c
      have hapi : a ≤ Real.pi := Real.arccos_le_pi c
      have hcosa : Real.cos a = c := Real.cos_arccos hc.1 hc.2
      rcases le_total 0 t with ht0 | ht0
      · have heq : t = a := by
          rw [← Real.arccos_cos ht0 ht.2.le, hcos]
        simp [heq]
      · have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
        have hntpi : -t ≤ Real.pi := by linarith [ht.1]
        have heq : -t = a := by
          rw [← Real.arccos_cos hnt0 hntpi, Real.cos_neg, hcos]
        have hta : t = -a := by linarith
        simp [hta]
    have hfinite : ({-a, a} : Set ℝ).Finite := Set.toFinite _
    exact measure_mono_null hsub (hfinite.measure_zero volume)
  · have hempty : {t : ℝ | t ∈ Set.Ico (-Real.pi) Real.pi ∧ Real.cos t = c} = ∅ := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hcos
      apply hc
      rw [← hcos]
      exact ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩
    rw [hempty, measure_empty]

private lemma volume_latSymbol_eq_zero (d : ℕ) (hd : 1 ≤ d) (μ : ℝ) :
    volume {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = μ} = 0 := by
  cases d with
  | zero => omega
  | succ m =>
    let S : Set (Fin (m + 1) → ℝ) := {p | p ∈ TorusBox (m + 1) ∧ latSymbol p = μ}
    have hS_meas : MeasurableSet S :=
      (measurableSet_torusBox (m + 1)).inter (measurableSet_eq_fun measurable_latSymbol measurable_const)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hpres : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have hmap : volume S = (volume : Measure (ℝ × (Fin m → ℝ))) (e.symm ⁻¹' S) :=
      (hpres.measure_preimage hS_meas.nullMeasurableSet).symm
    rw [hmap]
    have hmeas2 : MeasurableSet (e.symm ⁻¹' S) := hS_meas.preimage e.symm.measurable
    change (volume.prod volume) (e.symm ⁻¹' S) = 0
    rw [Measure.prod_apply_symm hmeas2]
    apply (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas2)).mpr
    filter_upwards with q
    let rest := ∑ i : Fin m, (2 - 2 * Real.cos (q i))
    let c := (2 + rest - μ) / 2
    have hslice : (fun t : ℝ => (t, q)) ⁻¹' (e.symm ⁻¹' S) ⊆
        {t : ℝ | t ∈ Set.Ico (-Real.pi) Real.pi ∧ Real.cos t = c} := by
      intro t ht
      change e.symm (t, q) ∈ S at ht
      rcases ht with ⟨ht_box, ht_sym⟩
      have h0 : e.symm (t, q) 0 = t := by
        simp [e]
      have hsucc : ∀ i : Fin m, e.symm (t, q) i.succ = q i := by
        intro i
        simp [e]
      have ht_Ico : t ∈ Set.Ico (-Real.pi) Real.pi := by
        have := ht_box 0 trivial
        rwa [h0] at this
      have hsum : latSymbol (e.symm (t, q)) = (2 - 2 * Real.cos t) + rest := by
        unfold latSymbol
        rw [Fin.sum_univ_succ, h0]
        simp [rest, hsucc]
      have hcos : Real.cos t = c := by
        rw [hsum] at ht_sym
        dsimp [c]
        linarith
      exact ⟨ht_Ico, hcos⟩
    exact measure_mono_null hslice (volume_Ico_cos_eq_zero c)

private lemma fermiVol_four_mul_d (d : ℕ) (hd : 1 ≤ d) :
    fermiVol d (4 * (d : ℝ)) = (2 * Real.pi) ^ d := by
  unfold fermiVol
  have hsplit : TorusBox d = fermiSet (d := d) (4 * (d : ℝ)) ∪
      {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = 4 * (d : ℝ)} := by
    ext p
    simp only [fermiSet, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hp
      rcases lt_or_eq_of_le (latSymbol_le p) with hlt | heq
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, heq⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hmeas_le : volume (TorusBox d) ≤ volume (fermiSet (d := d) (4 * (d : ℝ))) := by
    calc volume (TorusBox d)
        ≤ volume (fermiSet (d := d) (4 * (d : ℝ))) +
            volume {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = 4 * (d : ℝ)} := by
          conv_lhs => rw [hsplit]
          exact measure_union_le _ _
      _ = volume (fermiSet (d := d) (4 * (d : ℝ))) := by
          rw [volume_latSymbol_eq_zero d hd, add_zero]
  apply le_antisymm
  · have h := ENNReal.toReal_mono (volume_torusBox_lt_top d).ne
      (measure_mono (fun _ hp => (hp : _ ∈ fermiSet (4 * (d : ℝ))).1))
    rw [volume_torusBox, ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at h
    exact h
  · have h := ENNReal.toReal_mono (volume_fermiSet_lt_top (4 * (d : ℝ))).ne hmeas_le
    rw [volume_torusBox, ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at h
    exact h

private lemma integrableOn_const_torusBox {d : ℕ} (c : ℝ) :
    IntegrableOn (fun _ : Fin d → ℝ => c) (TorusBox d) := by
  haveI : Fact (volume (TorusBox d) < ⊤) := ⟨volume_torusBox_lt_top d⟩
  exact integrable_const c

private lemma fermiVol_eq_integral (d : ℕ) (μ : ℝ) :
    fermiVol d μ = ∫ p in TorusBox d, (fermiSet (d := d) μ).indicator (fun _ => (1 : ℝ)) p := by
  unfold fermiVol
  rw [MeasureTheory.integral_indicator (measurableSet_fermiSet μ),
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hinter : fermiSet (d := d) μ ∩ TorusBox d = fermiSet (d := d) μ :=
    Set.inter_eq_left.mpr (fun _ hp => hp.1)
  rw [Measure.restrict_apply (measurableSet_fermiSet μ), hinter]

private lemma continuous_fermiVol (d : ℕ) (hd : 1 ≤ d) : Continuous (fermiVol d) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt]
  have heq : fermiVol d = fun μ =>
      ∫ p in TorusBox d, (fermiSet (d := d) μ).indicator (fun _ => (1 : ℝ)) p := by
    ext μ
    exact fermiVol_eq_integral d μ
  rw [heq]
  let μ_res : Measure (Fin d → ℝ) := volume.restrict (TorusBox d)
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Filter.Eventually.of_forall (fun μ =>
      (measurable_const.indicator (measurableSet_fermiSet μ)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro μ
    filter_upwards with p
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ fermiSet (d := d) μ <;> simp [hp]
  · exact integrableOn_const_torusBox 1
  · have hzero : μ_res {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = μ₀} = 0 := by
      have hle : μ_res {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = μ₀} ≤
          volume {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p = μ₀} :=
        Measure.restrict_apply_le _ _
      rw [volume_latSymbol_eq_zero d hd μ₀] at hle
      exact le_bot_iff.mp hle
    have hae_box : ∀ᵐ p ∂μ_res, p ∈ TorusBox d :=
      ae_restrict_mem (measurableSet_torusBox d)
    have hae_ne : ∀ᵐ p ∂μ_res, ¬(p ∈ TorusBox d ∧ latSymbol p = μ₀) :=
      compl_mem_ae_iff.mpr hzero
    filter_upwards [hae_box, hae_ne] with p hp_box hp_ne
    have hne : latSymbol p ≠ μ₀ := fun h => hp_ne ⟨hp_box, h⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp₀ : p ∈ fermiSet (d := d) μ₀ := ⟨hp_box, hlt⟩
      rw [Set.indicator_of_mem hp₀]
      apply tendsto_const_nhds.congr'
      filter_upwards [lt_mem_nhds hlt] with μ hμ
      have hpμ : p ∈ fermiSet (d := d) μ := ⟨hp_box, hμ⟩
      rw [Set.indicator_of_mem hpμ]
    · have hp₀ : p ∉ fermiSet (d := d) μ₀ := fun h => (not_lt.mpr hgt.le) h.2
      rw [Set.indicator_of_notMem hp₀]
      apply tendsto_const_nhds.congr'
      filter_upwards [gt_mem_nhds hgt] with μ hμ
      have hpμ : p ∉ fermiSet (d := d) μ := fun h => (not_lt.mpr hμ.le) h.2
      rw [Set.indicator_of_notMem hpμ]

/-- Existence of Fermi level `μ ∈ (0, 4d)` with `fermiVol d μ = (2π)^d ρ`. -/
theorem exists_fermi_level (d : ℕ) (hd : 1 ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 4 * (d : ℝ) ∧ fermiVol d μ = (2 * Real.pi) ^ d * ρ := by
  have hd_pos : (0 : ℝ) < 4 * (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    linarith
  have h0 : fermiVol d 0 = 0 := fermiVol_nonpos le_rfl
  have h4d : fermiVol d (4 * (d : ℝ)) = (2 * Real.pi) ^ d := fermiVol_four_mul_d d hd
  have htarget_mem : (2 * Real.pi) ^ d * ρ ∈ Set.Icc (fermiVol d 0) (fermiVol d (4 * (d : ℝ))) := by
    rw [h0, h4d]
    have hpow : 0 < (2 * Real.pi) ^ d := pow_pos (by positivity) d
    exact ⟨by positivity, mul_le_of_le_one_right hpow.le hρ1.le⟩
  have hcont : ContinuousOn (fermiVol d) (Set.Icc 0 (4 * (d : ℝ))) :=
    (continuous_fermiVol d hd).continuousOn
  rcases intermediate_value_Icc hd_pos.le hcont htarget_mem with ⟨μ, hμ_mem, hμ_eq⟩
  have hpow : 0 < (2 * Real.pi) ^ d := pow_pos (by positivity) d
  have hμ_pos : 0 < μ := by
    by_contra hle
    push_neg at hle
    have hfv : fermiVol d μ = 0 := fermiVol_nonpos hle
    rw [hfv] at hμ_eq
    have : 0 < (2 * Real.pi) ^ d * ρ := mul_pos hpow hρ0
    linarith
  have hμ_lt : μ < 4 * (d : ℝ) := by
    rcases lt_or_eq_of_le hμ_mem.2 with hlt | rfl
    · exact hlt
    · rw [h4d] at hμ_eq
      have : (2 * Real.pi) ^ d * ρ < (2 * Real.pi) ^ d * 1 :=
        mul_lt_mul_of_pos_left hρ1 hpow
      linarith
  exact ⟨μ, hμ_pos, hμ_lt, hμ_eq⟩

/-! ### Weight kernel `W_μ`, lattice Fourier transform, and integrability -/

/-- Discrete Fourier transform of the indicator of `Ω ⊂ ℤ^d`:
`latHatInd Ω k = ∑_{x ∈ Ω} exp(-i ∑_j k_j x_j)`. -/
private def latHatInd {d : ℕ} (Ω : Finset (Lat d)) (k : Fin d → ℝ) : ℂ :=
  ∑ x ∈ Ω, Complex.exp (-Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))

private lemma continuous_latHatInd {d : ℕ} (Ω : Finset (Lat d)) :
    Continuous (latHatInd Ω) := by
  unfold latHatInd
  apply continuous_finset_sum
  intro x _
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const

private lemma norm_latHatInd_le {d : ℕ} (Ω : Finset (Lat d)) (k : Fin d → ℝ) :
    ‖latHatInd Ω k‖ ≤ (Ω.card : ℝ) := by
  unfold latHatInd
  calc ‖∑ x ∈ Ω, Complex.exp (-Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖
      ≤ ∑ x ∈ Ω, ‖Complex.exp (-Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _x ∈ Ω, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _
        have hre : (-Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)).re = 0 := by
          have : -Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) =
              ((-(∑ i : Fin d, k i * (x i : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [this, Complex.mul_I_re]
          simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
    _ = (Ω.card : ℝ) := by simp

/-- Lattice weight kernel `W_μ(k)` on `𝕋^d` (Section 7, eq. (7.1)). -/
private def latWIntegrand {d : ℕ} (μ : ℝ) (k p : Fin d → ℝ) : ℝ :=
  if latSymbol p < μ ∧ μ < latSymbol (p + k) then
    (μ - latSymbol p) * (latSymbol (p + k) - μ) / (latSymbol (p + k) - latSymbol p)
  else 0

private lemma latWIntegrand_nonneg {d : ℕ} (μ : ℝ) (k p : Fin d → ℝ) :
    0 ≤ latWIntegrand μ k p := by
  unfold latWIntegrand
  split_ifs with h
  · have h1 : 0 < μ - latSymbol p := sub_pos.mpr h.1
    have h2 : 0 < latSymbol (p + k) - μ := sub_pos.mpr h.2
    have h3 : 0 < latSymbol (p + k) - latSymbol p := by linarith
    positivity
  · exact le_rfl

private lemma latWIntegrand_le {d : ℕ} (μ : ℝ) (k p : Fin d → ℝ) :
    latWIntegrand μ k p ≤ 4 * (d : ℝ) := by
  unfold latWIntegrand
  split_ifs with h
  · have h1 : 0 < μ - latSymbol p := sub_pos.mpr h.1
    have h2 : 0 < latSymbol (p + k) - μ := sub_pos.mpr h.2
    have h3 : 0 < latSymbol (p + k) - latSymbol p := by linarith
    have hdiv : (μ - latSymbol p) * (latSymbol (p + k) - μ) / (latSymbol (p + k) - latSymbol p) ≤
        latSymbol (p + k) - latSymbol p := by
      rw [div_le_iff₀ h3]
      nlinarith
    have h4 : latSymbol (p + k) - latSymbol p ≤ 4 * (d : ℝ) := by
      linarith [latSymbol_le (p + k), latSymbol_nonneg p]
    exact le_trans hdiv h4
  · positivity

private lemma continuous_harmonicMean_pos :
    Continuous (fun ab : ℝ × ℝ =>
      if 0 < ab.1 ∧ 0 < ab.2 then ab.1 * ab.2 / (ab.1 + ab.2) else 0) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, b₀⟩
  by_cases hpos : 0 < a₀ ∧ 0 < b₀
  · have hopen : IsOpen {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    have hcont_div : ContinuousAt (fun ab : ℝ × ℝ => ab.1 * ab.2 / (ab.1 + ab.2)) (a₀, b₀) := by
      apply ContinuousAt.div
      · exact (continuous_fst.mul continuous_snd).continuousAt
      · exact (continuous_fst.add continuous_snd).continuousAt
      · dsimp; linarith [hpos.1, hpos.2]
    apply hcont_div.congr
    filter_upwards [hopen.mem_nhds hpos] with ab hab
    exact (if_pos hab).symm
  · rw [ContinuousAt, if_neg hpos, Metric.tendsto_nhds]
    intro ε hε
    rcases le_or_gt a₀ 0 with ha | ha
    · have hlt : a₀ < ε := lt_of_le_of_lt ha hε
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with ab hab
      rw [Real.dist_eq, sub_zero]
      by_cases h : 0 < ab.1 ∧ 0 < ab.2
      · have hnn : 0 ≤ ab.1 * ab.2 / (ab.1 + ab.2) :=
          div_nonneg (mul_nonneg h.1.le h.2.le) (add_nonneg h.1.le h.2.le)
        rw [if_pos h, abs_of_nonneg hnn]
        have hle : ab.1 * ab.2 / (ab.1 + ab.2) ≤ ab.1 := by
          rw [div_le_iff₀ (by linarith [h.1, h.2])]
          nlinarith [h.1, h.2]
        exact lt_of_le_of_lt hle hab
      · rw [if_neg h, abs_zero]
        exact hε
    · have hb : b₀ ≤ 0 := by
        by_contra hb'
        push_neg at hb'
        exact hpos ⟨ha, hb'⟩
      have hlt : b₀ < ε := lt_of_le_of_lt hb hε
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with ab hab
      rw [Real.dist_eq, sub_zero]
      by_cases h : 0 < ab.1 ∧ 0 < ab.2
      · have hnn : 0 ≤ ab.1 * ab.2 / (ab.1 + ab.2) :=
          div_nonneg (mul_nonneg h.1.le h.2.le) (add_nonneg h.1.le h.2.le)
        rw [if_pos h, abs_of_nonneg hnn]
        have hle : ab.1 * ab.2 / (ab.1 + ab.2) ≤ ab.2 := by
          rw [div_le_iff₀ (by linarith [h.1, h.2])]
          nlinarith [h.1, h.2]
        exact lt_of_le_of_lt hle hab
      · rw [if_neg h, abs_zero]
        exact hε

private lemma continuous_latWIntegrand {d : ℕ} (μ : ℝ) :
    Continuous (fun kp : (Fin d → ℝ) × (Fin d → ℝ) => latWIntegrand μ kp.1 kp.2) := by
  have heq : (fun kp : (Fin d → ℝ) × (Fin d → ℝ) => latWIntegrand μ kp.1 kp.2) =
      (fun ab : ℝ × ℝ => if 0 < ab.1 ∧ 0 < ab.2 then ab.1 * ab.2 / (ab.1 + ab.2) else 0) ∘
        (fun kp : (Fin d → ℝ) × (Fin d → ℝ) =>
          (μ - latSymbol kp.2, latSymbol (kp.2 + kp.1) - μ)) := by
    ext ⟨k, p⟩
    simp only [Function.comp_apply, latWIntegrand, sub_pos]
    by_cases h : latSymbol p < μ ∧ μ < latSymbol (p + k)
    · rw [if_pos h, if_pos h]
      congr 1
      ring
    · rw [if_neg h, if_neg h]
  rw [heq]
  apply continuous_harmonicMean_pos.comp
  exact (continuous_const.sub (continuous_latSymbol.comp continuous_snd)).prodMk
    ((continuous_latSymbol.comp (continuous_snd.add continuous_fst)).sub continuous_const)

private def latW {d : ℕ} (μ : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∫ p in TorusBox d, latWIntegrand μ k p

private lemma integrableOn_of_continuous_torusBox {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E}
    (hf : Continuous f) (C : ℝ) (hC : ∀ k ∈ TorusBox d, ‖f k‖ ≤ C) :
    IntegrableOn f (TorusBox d) := by
  haveI : Fact (volume (TorusBox d) < ⊤) := ⟨volume_torusBox_lt_top d⟩
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_torusBox d)] with k hk
  exact hC k hk

private lemma continuous_latW {d : ℕ} (μ : ℝ) : Continuous (latW (d := d) μ) := by
  rw [continuous_iff_continuousAt]
  intro k₀
  rw [ContinuousAt]
  unfold latW
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * (d : ℝ))
  · exact Filter.Eventually.of_forall (fun k =>
      ((continuous_latWIntegrand μ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro k
    filter_upwards with p
    rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k p)]
    exact latWIntegrand_le μ k p
  · exact integrableOn_const_torusBox (4 * (d : ℝ))
  · filter_upwards with p
    exact (((continuous_latWIntegrand μ).comp
      (continuous_id.prodMk continuous_const)).continuousAt : ContinuousAt (fun k => latWIntegrand μ k p) k₀)

private lemma latW_nonneg {d : ℕ} (μ : ℝ) (k : Fin d → ℝ) : 0 ≤ latW μ k := by
  unfold latW
  exact MeasureTheory.setIntegral_nonneg (measurableSet_torusBox d)
    (fun p _ => latWIntegrand_nonneg μ k p)

private lemma latW_le {d : ℕ} (μ : ℝ) (k : Fin d → ℝ) :
    latW μ k ≤ 4 * (d : ℝ) * (2 * Real.pi) ^ d := by
  have hnorm : ‖latW μ k‖ ≤ (4 * (d : ℝ)) * (volume (TorusBox d)).toReal := by
    unfold latW
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (volume_torusBox_lt_top d) ?_
    intro p _
    rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k p)]
    exact latWIntegrand_le μ k p
  rw [Real.norm_of_nonneg (latW_nonneg μ k), volume_torusBox,
    ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at hnorm
  exact hnorm

private lemma integrableOn_norm_sq_latHatInd_mul_latSymbol
    {d : ℕ} (Ω : Finset (Lat d)) :
    IntegrableOn (fun k : Fin d → ℝ => ‖latHatInd Ω k‖ ^ 2 * latSymbol k) (TorusBox d) := by
  have hcont : Continuous (fun k : Fin d → ℝ => ‖latHatInd Ω k‖ ^ 2 * latSymbol k) :=
    ((continuous_latHatInd Ω).norm.pow 2).mul continuous_latSymbol
  apply integrableOn_of_continuous_torusBox hcont ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ)))
  intro k _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (latSymbol_nonneg k))]
  apply mul_le_mul
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_latHatInd_le Ω k) 2
  · exact latSymbol_le k
  · exact latSymbol_nonneg k
  · positivity

private lemma integrableOn_norm_sq_latHatInd_mul_latW
    {d : ℕ} (μ : ℝ) (Ω : Finset (Lat d)) :
    IntegrableOn (fun k : Fin d → ℝ => ‖latHatInd Ω k‖ ^ 2 * latW μ k) (TorusBox d) := by
  have hcont : Continuous (fun k : Fin d → ℝ => ‖latHatInd Ω k‖ ^ 2 * latW μ k) :=
    ((continuous_latHatInd Ω).norm.pow 2).mul (continuous_latW μ)
  apply integrableOn_of_continuous_torusBox hcont
    ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ) * (2 * Real.pi) ^ d))
  intro k _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (latW_nonneg μ k))]
  apply mul_le_mul
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_latHatInd_le Ω k) 2
  · exact latW_le μ k
  · exact latW_nonneg μ k
  · positivity

/-! ### Fourier orthogonality on `TorusBox d` and Bond Identity -/

private lemma integral_Ico_exp_int (m : ℤ) :
    ∫ t in Set.Ico (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  have hIco : ∫ t in Set.Ico (-Real.pi) Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    exact MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc
  rw [hIco]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, if_true,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
    push_cast
    rfl
  · rw [if_neg hm]
    let c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa only [mul_one] using h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := h2.cexp
      simpa only [mul_div_cancel_right₀ _ hc] using h3.div_const c
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    change (∫ t in (-Real.pi)..Real.pi, Complex.exp (c * (t : ℂ))) = 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨m, ?_⟩
      dsimp [c]
      push_cast
      ring
    rw [hper, sub_self]

private lemma integral_torusBox_exp_lat {d : ℕ} (z : Lat d) :
    ∫ k in TorusBox d, Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * (z i : ℂ)) =
      if z = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  have hprod_fn : ∀ k : Fin d → ℝ,
      (TorusBox d).indicator
        (fun k => Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * (z i : ℂ))) k =
      ∏ i : Fin d, (Set.Ico (-Real.pi) Real.pi).indicator
        (fun t : ℝ => Complex.exp (Complex.I * (z i : ℂ) * (t : ℂ))) (k i) := by
    intro k
    by_cases hk : k ∈ TorusBox d
    · rw [Set.indicator_of_mem hk]
      have h1 : ∏ i : Fin d, (Set.Ico (-Real.pi) Real.pi).indicator
          (fun t : ℝ => Complex.exp (Complex.I * (z i : ℂ) * (t : ℂ))) (k i) =
          ∏ i : Fin d, Complex.exp (Complex.I * (z i : ℂ) * (k i : ℂ)) := by
        apply Finset.prod_congr rfl
        intro i _
        exact Set.indicator_of_mem (hk i trivial) _
      rw [h1, ← Complex.exp_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Set.indicator_of_notMem hk]
      simp only [TorusBox, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hk
      rcases hk with ⟨i₀, hi₀⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i₀)
      exact Set.indicator_of_notMem hi₀ _
  rw [← MeasureTheory.integral_indicator (measurableSet_torusBox d)]
  simp_rw [hprod_fn]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  simp_rw [MeasureTheory.integral_indicator measurableSet_Ico, integral_Ico_exp_int]
  by_cases hz : z = 0
  · subst hz
    simp [Finset.prod_const]
  · rw [if_neg hz]
    have hne : ∃ i : Fin d, z i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    simp [hi₀]

private def stdBasisLat {d : ℕ} (i : Fin d) (s : ℤ) : Lat d :=
  Function.update 0 i s

private lemma latAdj_iff_exists_stdBasis {d : ℕ} (x y : Lat d) :
    latAdj x y ↔ ∃ i : Fin d, y = x + stdBasisLat i 1 ∨ y = x + stdBasisLat i (-1) := by
  unfold latAdj
  constructor
  · intro hsum
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), (0 : ℤ) ≤ |x j - y j| :=
      fun j _ => abs_nonneg _
    have hex : ∃ i : Fin d, |x i - y i| ≠ 0 := by
      by_contra hall
      push_neg at hall
      have : (∑ j : Fin d, |x j - y j|) = 0 := Finset.sum_eq_zero (fun j _ => hall j)
      omega
    rcases hex with ⟨i, hi⟩
    have hi_pos : 1 ≤ |x i - y i| := by
      have := abs_nonneg (x i - y i)
      omega
    have hrest : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => |x j - y j|) (Finset.mem_univ i)
      have hrest_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
        Finset.sum_nonneg (fun j _ => abs_nonneg _)
      omega
    have hi_eq : |x i - y i| = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => |x j - y j|) (Finset.mem_univ i)
      omega
    have hall_zero : ∀ j : Fin d, j ≠ i → x j = y j := by
      intro j hj
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      have hle : |x j - y j| ≤ ∑ k ∈ Finset.univ.erase i, |x k - y k| :=
        Finset.single_le_sum (f := fun k => |x k - y k|) (fun k _ => abs_nonneg _) hj_mem
      have : |x j - y j| = 0 := le_antisymm (hrest ▸ hle) (abs_nonneg _)
      have := abs_eq_zero.mp this
      omega
    refine ⟨i, ?_⟩
    rcases eq_or_eq_neg_of_abs_eq hi_eq with h1 | h1
    · right
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, stdBasisLat, Function.update_self]
        omega
      · simp only [Pi.add_apply, stdBasisLat, Function.update_of_ne hj, Pi.zero_apply, add_zero]
        exact (hall_zero j hj).symm
    · left
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, stdBasisLat, Function.update_self]
        omega
      · simp only [Pi.add_apply, stdBasisLat, Function.update_of_ne hj, Pi.zero_apply, add_zero]
        exact (hall_zero j hj).symm
  · rintro ⟨i, rfl | rfl⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : |x i - (x + stdBasisLat i 1) i| = 1 := by
        simp [stdBasisLat]
      have h2 : ∑ j ∈ Finset.univ.erase i, |x j - (x + stdBasisLat i 1) j| = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [stdBasisLat, Function.update_of_ne hjne]
      omega
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h1 : |x i - (x + stdBasisLat i (-1)) i| = 1 := by
        simp [stdBasisLat]
      have h2 : ∑ j ∈ Finset.univ.erase i, |x j - (x + stdBasisLat i (-1)) j| = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [stdBasisLat, Function.update_of_ne hjne]
      omega

/-! ### Periodicity on `TorusBox d`, discrete plane waves, and `lattice_prop_2_1` -/

private lemma integral_Ico_periodic_sub {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (a : ℝ) :
    ∫ t in Set.Ico (-Real.pi) Real.pi, f (t - a) =
      ∫ t in Set.Ico (-Real.pi) Real.pi, f t := by
  have h1 : ∫ t in Set.Ico (-Real.pi) Real.pi, f (t - a) =
      ∫ t in (-Real.pi)..Real.pi, f (t - a) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc
  have h2 : ∫ t in Set.Ico (-Real.pi) Real.pi, f t =
      ∫ t in (-Real.pi)..Real.pi, f t := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc
  rw [h1, h2, intervalIntegral.integral_comp_sub_right f a]
  have hper := hf_per.intervalIntegral_add_eq (-Real.pi - a) (-Real.pi)
  have heq1 : -Real.pi - a + 2 * Real.pi = Real.pi - a := by ring
  have heq2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [heq1, heq2] at hper
  exact hper

private lemma preimage_piFinSuccAbove_torusBox {m : ℕ} (i₀ : Fin (m + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm ⁻¹' TorusBox (m + 1) =
      Set.Ico (-Real.pi) Real.pi ×ˢ TorusBox m := by
  ext ⟨u₀, u_perp⟩
  simp only [Set.mem_preimage, Set.mem_prod, TorusBox, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · simpa using h i₀
    · simpa using h (i₀.succAbove j)
  · rintro ⟨h0, hperp⟩ i
    by_cases hi : i = i₀
    · subst hi; simpa using h0
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simpa using hperp j

private lemma continuous_latWIntegrand_comp {d : ℕ} {X : Type*} [TopologicalSpace X]
    (μ : ℝ) {f g : X → Fin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => latWIntegrand μ (f x) (g x)) := by
  have heq : (fun x => latWIntegrand μ (f x) (g x)) =
      (fun ab : ℝ × ℝ => if 0 < ab.1 ∧ 0 < ab.2 then ab.1 * ab.2 / (ab.1 + ab.2) else 0) ∘
        (fun x => (μ - latSymbol (g x), latSymbol (g x + f x) - μ)) := by
    ext x
    simp only [Function.comp_apply, latWIntegrand, sub_pos]
    by_cases h : latSymbol (g x) < μ ∧ μ < latSymbol (g x + f x)
    · rw [if_pos h, if_pos h]; congr 1; ring
    · rw [if_neg h, if_neg h]
  rw [heq]
  exact continuous_harmonicMean_pos.comp
    ((continuous_const.sub (continuous_latSymbol.comp hg)).prodMk
      ((continuous_latSymbol.comp (hg.add hf)).sub continuous_const))

private lemma piFinSuccAbove_symm_same {m : ℕ} (i₀ : Fin (m + 1)) (u₀ : ℝ) (u_perp : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm (u₀, u_perp) i₀ = u₀ := by
  change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i₀ u₀ u_perp i₀ = u₀
  exact Fin.insertNth_apply_same (α := fun _ : Fin (m + 1) => ℝ) i₀ u₀ u_perp

private lemma piFinSuccAbove_symm_succAbove {m : ℕ} (i₀ : Fin (m + 1)) (u₀ : ℝ)
    (u_perp : Fin m → ℝ) (j : Fin m) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm (u₀, u_perp)
      (i₀.succAbove j) = u_perp j := by
  change Fin.insertNth (α := fun _ : Fin (m + 1) => ℝ) i₀ u₀ u_perp (i₀.succAbove j) = u_perp j
  exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) i₀ u₀ u_perp j

private lemma integral_torusBox_succ_fst {m : ℕ} (i₀ : Fin (m + 1))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    ∫ p in TorusBox (m + 1), f p =
      ∫ u₀ in Set.Ico (-Real.pi) Real.pi, ∫ u_perp in TorusBox m,
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm (u₀, u_perp)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
  have hpres : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm
  have hmeas_ind : AEStronglyMeasurable ((TorusBox (m + 1)).indicator f)
      (Measure.map e.symm volume) := by
    rw [hpres.map_eq]
    exact hf.aestronglyMeasurable.indicator (measurableSet_torusBox (m + 1))
  rw [← MeasureTheory.integral_indicator (measurableSet_torusBox (m + 1)),
    ← hpres.map_eq, MeasureTheory.integral_map e.symm.measurable.aemeasurable hmeas_ind]
  have hind : ∀ x : ℝ × (Fin m → ℝ),
      (TorusBox (m + 1)).indicator f (e.symm x) =
        (Set.Ico (-Real.pi) Real.pi ×ˢ TorusBox m).indicator (fun x => f (e.symm x)) x := by
    intro x
    rw [← preimage_piFinSuccAbove_torusBox i₀]
    change (TorusBox (m + 1)).indicator f (e.symm x) =
      (e.symm ⁻¹' TorusBox (m + 1)).indicator (fun x => f (e.symm x)) x
    by_cases hx : e.symm x ∈ TorusBox (m + 1) <;> simp [Set.indicator, hx]
  simp_rw [hind]
  rw [MeasureTheory.integral_indicator (measurableSet_Ico.prod (measurableSet_torusBox m))]
  have hprod : (volume : Measure (ℝ × (Fin m → ℝ))).restrict
      (Set.Ico (-Real.pi) Real.pi ×ˢ TorusBox m) =
      (volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict (TorusBox m)) := by
    change (volume.prod volume).restrict _ = _
    exact (Measure.prod_restrict _ _).symm
  rw [hprod]
  have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) := ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : Fact (volume (TorusBox m) < ⊤) := ⟨volume_torusBox_lt_top m⟩
  have hint_prod : Integrable (fun x : ℝ × (Fin m → ℝ) => f (e.symm x))
      ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict (TorusBox m))) := by
    refine Integrable.mono' (integrable_const C)
      (hf.measurable.comp e.symm.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => hC (e.symm x))
  exact MeasureTheory.integral_prod (fun x => f (e.symm x)) hint_prod

private lemma integral_torusBox_succ_snd {m : ℕ} (i₀ : Fin (m + 1))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f) (C : ℝ) (hC : ∀ p, ‖f p‖ ≤ C) :
    ∫ p in TorusBox (m + 1), f p =
      ∫ u_perp in TorusBox m, ∫ u₀ in Set.Ico (-Real.pi) Real.pi,
        f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm (u₀, u_perp)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
  have hpres : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀).symm
  have hmeas_ind : AEStronglyMeasurable ((TorusBox (m + 1)).indicator f)
      (Measure.map e.symm volume) := by
    rw [hpres.map_eq]
    exact hf.aestronglyMeasurable.indicator (measurableSet_torusBox (m + 1))
  rw [← MeasureTheory.integral_indicator (measurableSet_torusBox (m + 1)),
    ← hpres.map_eq, MeasureTheory.integral_map e.symm.measurable.aemeasurable hmeas_ind]
  have hind : ∀ x : ℝ × (Fin m → ℝ),
      (TorusBox (m + 1)).indicator f (e.symm x) =
        (Set.Ico (-Real.pi) Real.pi ×ˢ TorusBox m).indicator (fun x => f (e.symm x)) x := by
    intro x
    rw [← preimage_piFinSuccAbove_torusBox i₀]
    change (TorusBox (m + 1)).indicator f (e.symm x) =
      (e.symm ⁻¹' TorusBox (m + 1)).indicator (fun x => f (e.symm x)) x
    by_cases hx : e.symm x ∈ TorusBox (m + 1) <;> simp [Set.indicator, hx]
  simp_rw [hind]
  rw [MeasureTheory.integral_indicator (measurableSet_Ico.prod (measurableSet_torusBox m))]
  have hprod : (volume : Measure (ℝ × (Fin m → ℝ))).restrict
      (Set.Ico (-Real.pi) Real.pi ×ˢ TorusBox m) =
      (volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict (TorusBox m)) := by
    change (volume.prod volume).restrict _ = _
    exact (Measure.prod_restrict _ _).symm
  rw [hprod]
  have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) := ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : Fact (volume (TorusBox m) < ⊤) := ⟨volume_torusBox_lt_top m⟩
  have hint_prod : Integrable (fun x : ℝ × (Fin m → ℝ) => f (e.symm x))
      ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict (TorusBox m))) := by
    refine Integrable.mono' (integrable_const C)
      (hf.measurable.comp e.symm.measurable).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun x => hC (e.symm x))
  exact MeasureTheory.integral_prod_symm (fun x => f (e.symm x)) hint_prod

private lemma integral_torusBox_periodic_sub :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ},
      Continuous f → (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) →
      (∀ (p : Fin d → ℝ) (i : Fin d), f (Function.update p i (p i + 2 * Real.pi)) = f p) →
      ∀ a : Fin d → ℝ,
        ∫ p in TorusBox d, f (p - a) = ∫ p in TorusBox d, f p
  | 0, f, _, _, _, a => by
    congr 1
    ext p
    have : p - a = p := Subsingleton.elim _ _
    rw [this]
  | m + 1, f, hf_cont, ⟨C, hC⟩, hf_per, a => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hf_sub_cont : Continuous (fun p => f (p - a)) :=
      hf_cont.comp (continuous_id.sub continuous_const)
    rw [integral_torusBox_succ_fst 0 hf_sub_cont C (fun p => hC (p - a)),
      integral_torusBox_succ_fst 0 hf_cont C hC]
    have hsplit : ∀ (u₀ : ℝ) (u_perp : Fin m → ℝ),
        e.symm (u₀, u_perp) - a = e.symm (u₀ - a 0, u_perp - fun j => a j.succ) := by
      intro u₀ u_perp
      ext i
      refine Fin.cases ?_ ?_ i
      · simp only [Pi.sub_apply, e, piFinSuccAbove_symm_same]
      · intro j
        have h1 : (0 : Fin (m + 1)).succAbove j = j.succ := congr_fun Fin.succAbove_zero j
        simp only [Pi.sub_apply, e, ← h1, piFinSuccAbove_symm_succAbove]
    change (∫ u₀ in Set.Ico (-Real.pi) Real.pi, ∫ u_perp in TorusBox m, f (e.symm (u₀, u_perp) - a)) =
      ∫ u₀ in Set.Ico (-Real.pi) Real.pi, ∫ u_perp in TorusBox m, f (e.symm (u₀, u_perp))
    simp_rw [hsplit]
    have hinner : ∀ u₀ : ℝ,
        (∫ u_perp in TorusBox m, f (e.symm (u₀ - a 0, u_perp - fun j => a j.succ))) =
          ∫ u_perp in TorusBox m, f (e.symm (u₀ - a 0, u_perp)) := by
      intro u₀
      let g : (Fin m → ℝ) → ℝ := fun v => f (e.symm (u₀ - a 0, v))
      have he_cont : Continuous (fun v : Fin m → ℝ => e.symm (u₀ - a 0, v)) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ ?_ i
        · have : (fun v : Fin m → ℝ => e.symm (u₀ - a 0, v) 0) = fun _ => u₀ - a 0 := by
            ext v; exact piFinSuccAbove_symm_same 0 (u₀ - a 0) v
          rw [this]; exact continuous_const
        · intro j
          have : (fun v : Fin m → ℝ => e.symm (u₀ - a 0, v) j.succ) = fun v => v j := by
            ext v
            have h1 : (0 : Fin (m + 1)).succAbove j = j.succ := congr_fun Fin.succAbove_zero j
            rw [← h1]
            exact piFinSuccAbove_symm_succAbove 0 (u₀ - a 0) v j
          rw [this]; exact continuous_apply j
      have hg_cont : Continuous g := hf_cont.comp he_cont
      have hg_per : ∀ (v : Fin m → ℝ) (j : Fin m),
          g (Function.update v j (v j + 2 * Real.pi)) = g v := by
        intro v j
        dsimp [g]
        have hupd : e.symm (u₀ - a 0, Function.update v j (v j + 2 * Real.pi)) =
            Function.update (e.symm (u₀ - a 0, v)) j.succ
              (e.symm (u₀ - a 0, v) j.succ + 2 * Real.pi) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            exact (piFinSuccAbove_symm_same 0 (u₀ - a 0) _).trans
              (piFinSuccAbove_symm_same 0 (u₀ - a 0) v).symm
          · intro k
            have hk : (0 : Fin (m + 1)).succAbove k = k.succ := congr_fun Fin.succAbove_zero k
            by_cases hkj : k = j
            · subst hkj
              rw [Function.update_self, ← hk, piFinSuccAbove_symm_succAbove,
                piFinSuccAbove_symm_succAbove, Function.update_self]
            · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne hkj), ← hk,
                piFinSuccAbove_symm_succAbove, piFinSuccAbove_symm_succAbove,
                Function.update_of_ne hkj]
        rw [hupd, hf_per]
      exact integral_torusBox_periodic_sub hg_cont ⟨C, fun v => hC _⟩ hg_per (fun j => a j.succ)
    simp_rw [hinner]
    let h_out : ℝ → ℝ := fun t => ∫ u_perp in TorusBox m, f (e.symm (t, u_perp))
    have hh_per : Function.Periodic h_out (2 * Real.pi) := by
      intro t
      dsimp [h_out]
      congr 1
      ext u_perp
      have hupd : e.symm (t + 2 * Real.pi, u_perp) =
          Function.update (e.symm (t, u_perp)) 0 (e.symm (t, u_perp) 0 + 2 * Real.pi) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · rw [Function.update_self, piFinSuccAbove_symm_same, piFinSuccAbove_symm_same]
        · intro k
          have hk : (0 : Fin (m + 1)).succAbove k = k.succ := congr_fun Fin.succAbove_zero k
          rw [Function.update_of_ne (Fin.succ_ne_zero k), ← hk,
            piFinSuccAbove_symm_succAbove, piFinSuccAbove_symm_succAbove]
      rw [hupd, hf_per]
    exact integral_Ico_periodic_sub hh_per (a 0)

private lemma integral_torusBox_periodic_add {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf_cont : Continuous f) (hC : ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C)
    (hf_per : ∀ (p : Fin d → ℝ) (i : Fin d), f (Function.update p i (p i + 2 * Real.pi)) = f p)
    (a : Fin d → ℝ) :
    ∫ p in TorusBox d, f (p + a) = ∫ p in TorusBox d, f p := by
  have heq : (fun p => f (p + a)) = (fun p => f (p - (-a))) := by
    ext p; rw [sub_neg_eq_add]
  rw [heq]
  exact integral_torusBox_periodic_sub hf_cont hC hf_per (-a)

private lemma latSymbol_periodic {d : ℕ} (p : Fin d → ℝ) (i : Fin d) :
    latSymbol (Function.update p i (p i + 2 * Real.pi)) = latSymbol p := by
  unfold latSymbol
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst hji; simp [Real.cos_add_two_pi]
  · simp [Function.update_of_ne hji]

private lemma latHatInd_periodic {d : ℕ} (Ω : Finset (Lat d)) (k : Fin d → ℝ) (i : Fin d) :
    latHatInd Ω (Function.update k i (k i + 2 * Real.pi)) = latHatInd Ω k := by
  unfold latHatInd
  apply Finset.sum_congr rfl
  intro x _
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-(x i), ?_⟩
  have hsum : ∑ j : Fin d, ((Function.update k i (k i + 2 * Real.pi) j : ℝ) : ℂ) * (x j : ℂ) =
      (∑ j : Fin d, (k j : ℂ) * (x j : ℂ)) + (2 * Real.pi : ℂ) * (x i : ℂ) := by
    have hdiff : (2 * Real.pi : ℂ) * (x i : ℂ) =
        ∑ j : Fin d, if j = i then (2 * Real.pi : ℂ) * (x i : ℂ) else 0 := by simp
    rw [hdiff, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp [Function.update_of_ne hji, hji]
  rw [hsum]
  push_cast
  ring

private lemma norm_latHatInd_neg {d : ℕ} (Ω : Finset (Lat d)) (k : Fin d → ℝ) :
    ‖latHatInd Ω (-k)‖ = ‖latHatInd Ω k‖ := by
  have hconj : latHatInd Ω (-k) = (starRingEnd ℂ) (latHatInd Ω k) := by
    unfold latHatInd
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, map_sum]
    congr 1
    have hneg : ∑ i : Fin d, ((-k i : ℝ) : ℂ) * (x i : ℂ) =
        -(∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      push_cast; ring
    simp_rw [Pi.neg_apply]
    rw [hneg]
    have hmap : ∑ i : Fin d, (starRingEnd ℂ) ((k i : ℂ) * (x i : ℂ)) =
        ∑ i : Fin d, (k i : ℂ) * (x i : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, Complex.conj_ofReal, map_intCast]
    rw [hmap]
    ring
  rw [hconj, Complex.norm_conj]

/-- Discrete plane wave `latWave Ω p ∈ ℓ²(Ω)`: `(latWave Ω p) x = (2π)^{-d/2} exp(i p · x)`. -/
private def latWave {d : ℕ} (Ω : Finset (Lat d)) (p : Fin d → ℝ) : EuclideanSpace ℂ Ω :=
  WithLp.toLp 2 (fun x : Ω =>
    (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)))

private lemma continuous_latWave {d : ℕ} (Ω : Finset (Lat d)) :
    Continuous (latWave Ω) := by
  unfold latWave
  refine (PiLp.continuous_toLp 2 (fun _ : Ω => ℂ)).comp ?_
  apply continuous_pi
  intro x
  apply continuous_const.mul
  apply Complex.continuous_exp.comp
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const

private lemma norm_exp_I_real_sum {d : ℕ} (p : Fin d → ℝ) (z : Lat d) :
    ‖Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (z i : ℂ))‖ = 1 := by
  have hre : (Complex.I * ∑ i : Fin d, (p i : ℂ) * (z i : ℂ)).re = 0 := by
    have : Complex.I * ∑ i : Fin d, (p i : ℂ) * (z i : ℂ) =
        ((∑ i : Fin d, p i * (z i : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.mul_I_re]; simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma norm_sq_latWave {d : ℕ} (Ω : Finset (Lat d)) (p : Fin d → ℝ) :
    ‖latWave Ω p‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ x : Ω, ‖latWave Ω p x‖ ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    intro x
    change ‖(((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ))‖ ^ 2 = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      norm_exp_I_real_sum, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

private lemma inner_latWave {d : ℕ} (Ω : Finset (Lat d)) (p q : Fin d → ℝ) :
    inner ℂ (latWave Ω p) (latWave Ω q) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * latHatInd Ω (p - q) := by
  rw [PiLp.inner_apply]
  have hmul : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  have hterm : ∀ x : Ω,
      inner ℂ (latWave Ω p x) (latWave Ω q x) =
        (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ i : Fin d, ((p - q) i : ℂ) * (x.1 i : ℂ)) := by
    intro x
    rw [RCLike.inner_apply]
    change (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (x.1 i : ℂ)) *
      (starRingEnd ℂ) ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ))) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_sum]
    have hconj_sum : ∑ i : Fin d, (starRingEnd ℂ) ((p i : ℂ) * (x.1 i : ℂ)) =
        ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ) := by
      apply Finset.sum_congr rfl; intro i _; rw [map_mul, Complex.conj_ofReal, map_intCast]
    rw [hconj_sum]
    calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (x.1 i : ℂ)) *
        ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)))
        = ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ∑ i : Fin d, (q i : ℂ) * (x.1 i : ℂ)) *
            Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ))) := by ring
      _ = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ∑ i : Fin d, ((p - q) i : ℂ) * (x.1 i : ℂ)) := by
          rw [hmul, ← Complex.exp_add]
          congr 2
          have hsub : ∑ i : Fin d, ((p - q) i : ℂ) * (x.1 i : ℂ) =
              (∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)) - (∑ i : Fin d, (q i : ℂ) * (x.1 i : ℂ)) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _; simp only [Pi.sub_apply, Complex.ofReal_sub]; ring
          rw [hsub]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  unfold latHatInd
  exact Finset.sum_coe_sort Ω (fun x => Complex.exp (-Complex.I * ∑ i : Fin d, ((p - q) i : ℂ) * (x i : ℂ)))

private lemma norm_sq_inner_latWave_coe {d : ℕ} (Ω : Finset (Lat d))
    (v : EuclideanSpace ℂ Ω) (p : Fin d → ℝ) :
    ((‖inner ℂ (latWave Ω p) v‖ ^ 2 : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ∑ x : Ω, ∑ y : Ω,
          (star (v x) * v y) *
            Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * ((x.1 i - y.1 i : ℤ) : ℂ)) := by
  have hnorm : ((‖inner ℂ (latWave Ω p) v‖ ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ) (inner ℂ (latWave Ω p) v) * inner ℂ (latWave Ω p) v := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm]
    exact (Complex.mul_conj _).symm
  rw [hnorm]
  have hinner : inner ℂ (latWave Ω p) v =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∑ y : Ω, v y * Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ)) := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [RCLike.inner_apply]
    change v y * (starRingEnd ℂ) ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ))) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_sum]
    have hconj_sum : ∑ i : Fin d, (starRingEnd ℂ) ((p i : ℂ) * (y.1 i : ℂ)) =
        ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ) := by
      apply Finset.sum_congr rfl; intro i _; rw [map_mul, Complex.conj_ofReal, map_intCast]
    rw [hconj_sum]; ring
  have hstar_inner : (starRingEnd ℂ) (inner ℂ (latWave Ω p) v) =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∑ x : Ω, star (v x) * Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)) := by
    rw [hinner, map_mul, Complex.conj_ofReal, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, map_sum]
    have hconj_sum : ∑ i : Fin d, (starRingEnd ℂ) ((p i : ℂ) * (x.1 i : ℂ)) =
        ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ) := by
      apply Finset.sum_congr rfl; intro i _; rw [map_mul, Complex.conj_ofReal, map_intCast]
    rw [hconj_sum]; rfl
  have hmul : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
    congr 2; ring
  rw [hstar_inner, hinner]
  calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (∑ x : Ω, star (v x) * Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ))) *
      ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (∑ y : Ω, v y * Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ))))
      = ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)) *
        ((∑ x : Ω, star (v x) * Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ))) *
          (∑ y : Ω, v y * Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ)))) := by ring
    _ = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        ∑ x : Ω, ∑ y : Ω, (star (v x) * v y) *
          Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * ((x.1 i - y.1 i : ℤ) : ℂ)) := by
        rw [hmul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        calc star (v x) * Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)) *
              (v y * Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ)))
            = (star (v x) * v y) *
              (Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)) *
                Complex.exp (-Complex.I * ∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ))) := by ring
          _ = (star (v x) * v y) *
              Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * ((x.1 i - y.1 i : ℤ) : ℂ)) := by
              rw [← Complex.exp_add]
              congr 2
              have hsub : ∑ i : Fin d, (p i : ℂ) * ((x.1 i - y.1 i : ℤ) : ℂ) =
                  (∑ i : Fin d, (p i : ℂ) * (x.1 i : ℂ)) -
                  (∑ i : Fin d, (p i : ℂ) * (y.1 i : ℂ)) := by
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro i _; push_cast; ring
              rw [hsub]; ring

private lemma integrableOn_exp_lat_torusBox {d : ℕ} (z : Lat d) :
    IntegrableOn
      (fun p : Fin d → ℝ => Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (z i : ℂ)))
      (TorusBox d) := by
  apply integrableOn_of_continuous_torusBox _ 1
  · intro p _; rw [norm_exp_I_real_sum]
  · apply Complex.continuous_exp.comp
    apply continuous_const.mul
    apply continuous_finset_sum
    intro i _
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const

private lemma latWave_parseval {d : ℕ} (Ω : Finset (Lat d)) (v : EuclideanSpace ℂ Ω) :
    ∫ p in TorusBox d, ‖inner ℂ (latWave Ω p) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hcont : Continuous (fun p : Fin d → ℝ => ‖inner ℂ (latWave Ω p) v‖ ^ 2) :=
    ((continuous_latWave Ω).inner continuous_const).norm.pow 2
  have hint : IntegrableOn (fun p : Fin d → ℝ => ‖inner ℂ (latWave Ω p) v‖ ^ 2) (TorusBox d) := by
    apply integrableOn_of_continuous_torusBox hcont
      ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ‖v‖ ^ 2)
    intro p _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖inner ℂ (latWave Ω p) v‖ ^ 2
        ≤ (‖latWave Ω p‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖latWave Ω p‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ‖v‖ ^ 2 := by rw [norm_sq_latWave]
  have hcomplex : ((∫ p in TorusBox d, ‖inner ℂ (latWave Ω p) v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    change Complex.ofRealCLM (∫ p in TorusBox d, ‖inner ℂ (latWave Ω p) v‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    have hfun : ∀ p : Fin d → ℝ,
        Complex.ofRealCLM (‖inner ℂ (latWave Ω p) v‖ ^ 2) =
        (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
          ∑ x : Ω, ∑ y : Ω,
            (star (v x) * v y) *
              Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (((x.1 - y.1) i : ℤ) : ℂ)) :=
      fun p => norm_sq_inner_latWave_coe Ω v p
    simp_rw [hfun]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finset_sum _ (fun x _ =>
        integrable_finset_sum _ (fun y _ => (integrableOn_exp_lat_torusBox (x.1 - y.1)).const_mul _))]
    have hinner_int : ∀ x : Ω,
        (∫ p in TorusBox d, ∑ y : Ω, (star (v x) * v y) *
          Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (((x.1 - y.1) i : ℤ) : ℂ))) =
        ((2 * Real.pi) ^ d : ℂ) * (star (v x) * v x) := by
      intro x
      rw [MeasureTheory.integral_finset_sum _ (fun y _ =>
        (integrableOn_exp_lat_torusBox (x.1 - y.1)).const_mul _)]
      have hterm : ∀ y : Ω,
          (∫ p in TorusBox d, (star (v x) * v y) *
            Complex.exp (Complex.I * ∑ i : Fin d, (p i : ℂ) * (((x.1 - y.1) i : ℤ) : ℂ))) =
          if y = x then ((2 * Real.pi) ^ d : ℂ) * (star (v x) * v x) else 0 := by
        intro y
        rw [MeasureTheory.integral_const_mul, integral_torusBox_exp_lat]
        have hcond : (x.1 - y.1 = 0) ↔ y = x := by
          rw [sub_eq_zero, eq_comm, Subtype.ext_iff]
        rw [if_congr hcond rfl rfl]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      simp
    simp_rw [hinner_int, ← Finset.mul_sum, ← mul_assoc]
    have hpow : (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * ((2 * Real.pi) ^ d : ℂ) = 1 := by
      have hreal : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
        rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add (by positivity)]
        simp
      exact_mod_cast hreal
    rw [hpow, one_mul, EuclideanSpace.norm_sq_eq]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, mul_comm]
    exact Complex.mul_conj (v x)
  exact_mod_cast hcomplex

private lemma sum_stdBasis_eq_latLaplacian {d : ℕ} (Ω : Finset (Lat d)) (x y : Ω) :
    ∑ i : Fin d,
      ((if x.1 = y.1 then (2 : ℂ) else 0) -
       (if x.1 = y.1 + stdBasisLat i (-1) then (1 : ℂ) else 0) -
       (if x.1 = y.1 + stdBasisLat i 1 then (1 : ℂ) else 0)) =
    latLaplacian Ω x y := by
  unfold latLaplacian
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    have h1 : ∀ i : Fin d, x.1 ≠ x.1 + stdBasisLat i (-1) := by
      intro i h
      have hi := congr_fun h i
      simp [stdBasisLat] at hi
    have h2 : ∀ i : Fin d, x.1 ≠ x.1 + stdBasisLat i 1 := by
      intro i h
      have hi := congr_fun h i
      simp [stdBasisLat] at hi
    simp [h1, h2]
    ring
  · have hxy1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    simp only [hxy, hxy1, ite_false, zero_sub]
    by_cases hadj : latAdj x.1 y.1
    · rw [if_pos hadj]
      have hadj' : latAdj y.1 x.1 := latAdj_symm hadj
      rw [latAdj_iff_exists_stdBasis] at hadj'
      rcases hadj' with ⟨i₀, hi₀ | hi₀⟩
      · have hother : ∀ i : Fin d, i ≠ i₀ →
            (-(if x.1 = y.1 + stdBasisLat i (-1) then (1 : ℂ) else 0) -
              (if x.1 = y.1 + stdBasisLat i 1 then (1 : ℂ) else 0)) = 0 := by
          intro i hi
          have ha : x.1 ≠ y.1 + stdBasisLat i (-1) := by
            intro h
            have := congr_fun (hi₀.symm.trans h) i₀
            simp [stdBasisLat, Function.update_of_ne hi.symm] at this
          have hb : x.1 ≠ y.1 + stdBasisLat i 1 := by
            intro h
            have := congr_fun (hi₀.symm.trans h) i₀
            simp [stdBasisLat, Function.update_of_ne hi.symm] at this
          simp [ha, hb]
        rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (fun h => absurd (Finset.mem_univ i₀) h)]
        have hne : x.1 ≠ y.1 + stdBasisLat i₀ (-1) := by
          intro h
          have := congr_fun (hi₀.symm.trans h) i₀
          simp [stdBasisLat] at this
        rw [if_neg hne, if_pos hi₀]; norm_num
      · have hother : ∀ i : Fin d, i ≠ i₀ →
            (-(if x.1 = y.1 + stdBasisLat i (-1) then (1 : ℂ) else 0) -
              (if x.1 = y.1 + stdBasisLat i 1 then (1 : ℂ) else 0)) = 0 := by
          intro i hi
          have ha : x.1 ≠ y.1 + stdBasisLat i (-1) := by
            intro h
            have := congr_fun (hi₀.symm.trans h) i₀
            simp [stdBasisLat, Function.update_of_ne hi.symm] at this
          have hb : x.1 ≠ y.1 + stdBasisLat i 1 := by
            intro h
            have := congr_fun (hi₀.symm.trans h) i₀
            simp [stdBasisLat, Function.update_of_ne hi.symm] at this
          simp [ha, hb]
        rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (fun h => absurd (Finset.mem_univ i₀) h)]
        have hne : x.1 ≠ y.1 + stdBasisLat i₀ 1 := by
          intro h
          have := congr_fun (hi₀.symm.trans h) i₀
          simp [stdBasisLat] at this
        rw [if_pos hi₀, if_neg hne]; norm_num
    · rw [if_neg hadj]
      apply Finset.sum_eq_zero
      intro i _
      have ha : x.1 ≠ y.1 + stdBasisLat i (-1) := by
        intro h
        exact hadj (latAdj_symm ((latAdj_iff_exists_stdBasis y.1 x.1).mpr ⟨i, Or.inr h⟩))
      have hb : x.1 ≠ y.1 + stdBasisLat i 1 := by
        intro h
        exact hadj (latAdj_symm ((latAdj_iff_exists_stdBasis y.1 x.1).mpr ⟨i, Or.inl h⟩))
      simp [ha, hb]

private lemma latWave_dirichlet {d : ℕ} (Ω : Finset (Lat d)) (v : EuclideanSpace ℂ Ω) :
    ∫ p in TorusBox d, latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2 =
      (dotProduct (star ⇑v) (Matrix.mulVec (latLaplacian Ω) ⇑v)).re := by
  have hcont : Continuous (fun p : Fin d → ℝ => latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2) :=
    continuous_latSymbol.mul (((continuous_latWave Ω).inner continuous_const).norm.pow 2)
  have hint : IntegrableOn
      (fun p : Fin d → ℝ => latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2) (TorusBox d) := by
    apply integrableOn_of_continuous_torusBox hcont
      (4 * (d : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ‖v‖ ^ 2))
    intro p _
    rw [Real.norm_of_nonneg (mul_nonneg (latSymbol_nonneg p) (sq_nonneg _))]
    apply mul_le_mul (latSymbol_le p) _ (sq_nonneg _) (by positivity)
    calc ‖inner ℂ (latWave Ω p) v‖ ^ 2
        ≤ (‖latWave Ω p‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖latWave Ω p‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ‖v‖ ^ 2 := by rw [norm_sq_latWave]
  have hsym_coe : ∀ p : Fin d → ℝ,
      (latSymbol p : ℂ) =
        ∑ i : Fin d, ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
          Complex.exp (-(Complex.I * (p i : ℂ)))) := by
    intro p
    unfold latSymbol
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.cos]
    have hcomm1 : (p i : ℂ) * Complex.I = Complex.I * (p i : ℂ) := mul_comm _ _
    have hcomm2 : -(p i : ℂ) * Complex.I = -(Complex.I * (p i : ℂ)) := by ring
    rw [hcomm1, hcomm2]; ring
  have hterm_val : ∀ (x y : Ω) (i : Fin d),
      IntegrableOn (fun p : Fin d → ℝ =>
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
            Complex.exp (-(Complex.I * (p i : ℂ))))) (TorusBox d) ∧
      (∫ p in TorusBox d,
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
            Complex.exp (-(Complex.I * (p i : ℂ))))) =
      ((2 * Real.pi) ^ d : ℂ) *
        ((if x.1 = y.1 then (2 : ℂ) else 0) -
         (if x.1 = y.1 + stdBasisLat i (-1) then (1 : ℂ) else 0) -
         (if x.1 = y.1 + stdBasisLat i 1 then (1 : ℂ) else 0)) := by
    intro x y i
    have hrew : ∀ p : Fin d → ℝ,
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
            Complex.exp (-(Complex.I * (p i : ℂ)))) =
        (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1) j : ℤ) : ℂ)) -
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ)) -
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i (-1)) j : ℤ) : ℂ)) := by
      intro p
      have he1 : Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          Complex.exp (Complex.I * (p i : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        have hsum : ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ) =
            (∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) + (p i : ℂ) := by
          have hsingle : (p i : ℂ) = ∑ j : Fin d, if j = i then (p i : ℂ) else 0 := by simp
          rw [hsingle, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : j = i
          · subst hj; simp [stdBasisLat]; ring
          · simp [stdBasisLat, Function.update_of_ne hj, hj]
        rw [hsum]; ring
      have he2 : Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          Complex.exp (-(Complex.I * (p i : ℂ))) =
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i (-1)) j : ℤ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        have hsum : ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i (-1)) j : ℤ) : ℂ) =
            (∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) - (p i : ℂ) := by
          have hsingle : (p i : ℂ) = ∑ j : Fin d, if j = i then (p i : ℂ) else 0 := by simp
          rw [hsingle, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          by_cases hj : j = i
          · subst hj; simp [stdBasisLat]; ring
          · simp [stdBasisLat, Function.update_of_ne hj, hj]
        rw [hsum]; ring
      calc Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
            ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) - Complex.exp (-(Complex.I * (p i : ℂ))))
          = (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
              Complex.exp (Complex.I * (p i : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
              Complex.exp (-(Complex.I * (p i : ℂ))) := by ring
        _ = _ := by rw [he1, he2]; rfl
    have hint_t : IntegrableOn (fun p : Fin d → ℝ =>
        Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
            Complex.exp (-(Complex.I * (p i : ℂ))))) (TorusBox d) := by
      simp_rw [hrew]
      exact (((integrableOn_exp_lat_torusBox (x.1 - y.1)).const_mul 2).sub
        (integrableOn_exp_lat_torusBox (x.1 - y.1 + stdBasisLat i 1))).sub
        (integrableOn_exp_lat_torusBox (x.1 - y.1 + stdBasisLat i (-1)))
    refine ⟨hint_t, ?_⟩
    simp_rw [hrew]
    have hsub1 : (∫ p in TorusBox d,
        ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i (-1)) j : ℤ) : ℂ)))) =
        (∫ p in TorusBox d,
          ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1) j : ℤ) : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ)))) -
        (∫ p in TorusBox d,
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i (-1)) j : ℤ) : ℂ))) :=
      MeasureTheory.integral_sub
        (((integrableOn_exp_lat_torusBox (x.1 - y.1)).const_mul 2).sub
          (integrableOn_exp_lat_torusBox (x.1 - y.1 + stdBasisLat i 1)))
        (integrableOn_exp_lat_torusBox (x.1 - y.1 + stdBasisLat i (-1)))
    have hsub2 : (∫ p in TorusBox d,
        ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ)))) =
        (∫ p in TorusBox d,
          (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1) j : ℤ) : ℂ))) -
        (∫ p in TorusBox d,
          Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * (((x.1 - y.1 + stdBasisLat i 1) j : ℤ) : ℂ))) :=
      MeasureTheory.integral_sub
        ((integrableOn_exp_lat_torusBox (x.1 - y.1)).const_mul 2)
        (integrableOn_exp_lat_torusBox (x.1 - y.1 + stdBasisLat i 1))
    rw [hsub1, hsub2, MeasureTheory.integral_const_mul,
      integral_torusBox_exp_lat, integral_torusBox_exp_lat, integral_torusBox_exp_lat]
    have hc1 : (x.1 - y.1 = 0) ↔ x.1 = y.1 := sub_eq_zero
    have hc2 : (x.1 - y.1 + stdBasisLat i 1 = 0) ↔ x.1 = y.1 + stdBasisLat i (-1) := by
      constructor <;> intro h <;> ext j <;> have hj := congr_fun h j
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
    have hc3 : (x.1 - y.1 + stdBasisLat i (-1) = 0) ↔ x.1 = y.1 + stdBasisLat i 1 := by
      constructor <;> intro h <;> ext j <;> have hj := congr_fun h j
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
    rw [if_congr hc1 rfl rfl, if_congr hc2 rfl rfl, if_congr hc3 rfl rfl]
    split_ifs <;> ring
  have hcomplex : ((∫ p in TorusBox d, latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2 : ℝ) : ℂ) =
      dotProduct (star ⇑v) (Matrix.mulVec (latLaplacian Ω) ⇑v) := by
    change Complex.ofRealCLM (∫ p in TorusBox d, latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint]
    have hfun : ∀ p : Fin d → ℝ,
        Complex.ofRealCLM (latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2) =
        (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
          ∑ x : Ω, ∑ y : Ω, (star (v x) * v y) *
            ∑ i : Fin d,
              Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
                ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
                  Complex.exp (-(Complex.I * (p i : ℂ)))) := by
      intro p
      change ((latSymbol p * ‖inner ℂ (latWave Ω p) v‖ ^ 2 : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, norm_sq_inner_latWave_coe, hsym_coe]
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum, mul_comm (∑ i : Fin d, _)]
      ring
    simp_rw [hfun]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finset_sum _ (fun x _ =>
        integrable_finset_sum _ (fun y _ =>
          (integrable_finset_sum _ (fun i _ => (hterm_val x y i).1)).const_mul _))]
    have hinner_xy : ∀ x : Ω,
        (∫ p in TorusBox d, ∑ y : Ω, (star (v x) * v y) *
          ∑ i : Fin d,
            Complex.exp (Complex.I * ∑ j : Fin d, (p j : ℂ) * ((x.1 j - y.1 j : ℤ) : ℂ)) *
              ((2 : ℂ) - Complex.exp (Complex.I * (p i : ℂ)) -
                Complex.exp (-(Complex.I * (p i : ℂ))))) =
        ((2 * Real.pi) ^ d : ℂ) * ∑ y : Ω, (star (v x) * v y) * latLaplacian Ω x y := by
      intro x
      rw [MeasureTheory.integral_finset_sum _ (fun y _ =>
        (integrable_finset_sum _ (fun i _ => (hterm_val x y i).1)).const_mul _), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finset_sum _ (fun i _ => (hterm_val x y i).1)]
      simp_rw [(hterm_val x y _).2, ← Finset.mul_sum, sum_stdBasis_eq_latLaplacian]
      ring
    simp_rw [hinner_xy, ← Finset.mul_sum, ← mul_assoc]
    have hpow : (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) * ((2 * Real.pi) ^ d : ℂ) = 1 := by
      have hreal : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
        rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add (by positivity)]
        simp
      exact_mod_cast hreal
    rw [hpow, one_mul]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    ring
  have hre := congr_arg Complex.re hcomplex
  simpa using hre

/-- Lattice Proposition 2.1 (eq. (7.1)). -/
private lemma lattice_prop_2_1
    {d : ℕ} (hd : 1 ≤ d) {μ ρ : ℝ}
    (hμ : fermiVol d μ = (2 * Real.pi) ^ d * ρ)
    (Ω : Finset (Lat d)) (N : ℕ)
    (hN1 : 1 ≤ N) (hN2 : N < Ω.card) (hNρ : (N : ℝ) = ρ * (Ω.card : ℝ)) :
    (Ω.card : ℝ) * fermiEnergy d μ +
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
        (∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latW μ k) ≤
      (∑ j : Fin (Fintype.card Ω) with j.1 < N, latEigs Ω j) := by
  let hA := latLaplacian_isHermitian Ω
  let eqv : Fin (Fintype.card Ω) ≃ Ω := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Ω))
  let b : OrthonormalBasis (Fin (Fintype.card Ω)) ℂ (EuclideanSpace ℂ Ω) :=
    hA.eigenvectorBasis.reindex eqv.symm
  let S : Finset (Fin (Fintype.card Ω)) := Finset.univ.filter (fun j => j.1 < N)
  let Sc : Finset (Fin (Fintype.card Ω)) := Finset.univ.filter (fun j => ¬ j.1 < N)
  let Pγ : EuclideanSpace ℂ Ω → EuclideanSpace ℂ Ω :=
    fun u => ∑ j ∈ S, inner ℂ (b j.rev) u • b j.rev
  let Pγc : EuclideanSpace ℂ Ω → EuclideanSpace ℂ Ω :=
    fun u => ∑ j ∈ Sc, inner ℂ (b j.rev) u • b j.rev
  have hb_eig : ∀ j : Fin (Fintype.card Ω),
      (dotProduct (star ⇑(b j.rev)) (Matrix.mulVec (latLaplacian Ω) ⇑(b j.rev))).re = latEigs Ω j := by
    intro j
    have hb_eq : b j.rev = hA.eigenvectorBasis (eqv j.rev) := by
      simp [b, OrthonormalBasis.reindex_apply]
    have heig_eq : hA.eigenvalues (eqv j.rev) = latEigs Ω j := by
      simp [Matrix.IsHermitian.eigenvalues, latEigs, eqv]
    rw [hb_eq, ← heig_eq]
    exact (hA.eigenvalues_eq (eqv j.rev)).symm
  have hS_card : S.card = N := by
    have hcard : Fintype.card Ω = Ω.card := Fintype.card_coe Ω
    have hbij : S = (Finset.univ : Finset (Fin N)).map
        ⟨fun k : Fin N => (⟨k.1, by omega⟩ : Fin (Fintype.card Ω)),
          fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hj; exact ⟨⟨j.1, hj⟩, by ext; rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP_add : ∀ u : EuclideanSpace ℂ Ω, Pγ u + Pγc u = u := by
    intro u
    dsimp [Pγ, Pγc, S, Sc]
    rw [Finset.sum_filter_add_sum_filter_not]
    rw [Fintype.sum_equiv Fin.revPerm (fun j => inner ℂ (b j.rev) u • b j.rev)
      (fun k => inner ℂ (b k) u • b k) (fun _ => rfl)]
    exact b.sum_repr' u
  have hP_norm_sq : ∀ (T : Finset (Fin (Fintype.card Ω))) (u : EuclideanSpace ℂ Ω),
      ‖∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev‖ ^ 2 = ∑ j ∈ T, ‖inner ℂ (b j.rev) u‖ ^ 2 := by
    intro T u
    have horth : Orthonormal ℂ (fun j : Fin (Fintype.card Ω) => b j.rev) :=
      b.orthonormal.comp Fin.rev Fin.rev_injective
    have hcomplex : ((‖∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev‖ ^ 2 : ℝ) : ℂ) =
        ((∑ j ∈ T, ‖inner ℂ (b j.rev) u‖ ^ 2 : ℝ) : ℂ) := by
      have hself : inner ℂ (∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev)
          (∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev) =
          ((‖∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← hself, sum_inner]
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      rw [inner_sum]
      rw [Finset.sum_eq_single j]
      · have hjj : inner ℂ (b j.rev) (b j.rev) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, horth.1 j]; norm_num
        rw [inner_smul_left, inner_smul_right, hjj, mul_one, mul_comm,
          ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      · intro k _ hkj
        rw [inner_smul_left, inner_smul_right, horth.2 hkj.symm, mul_zero, mul_zero]
      · intro h; exact absurd hj h
    exact_mod_cast hcomplex
  have hPγ_norm_sq : ∀ u, ‖Pγ u‖ ^ 2 = ∑ j ∈ S, ‖inner ℂ (b j.rev) u‖ ^ 2 :=
    fun u => hP_norm_sq S u
  have hPγc_norm_sq : ∀ u, ‖Pγc u‖ ^ 2 = ∑ j ∈ Sc, ‖inner ℂ (b j.rev) u‖ ^ 2 :=
    fun u => hP_norm_sq Sc u
  have hP_pythag : ∀ u : EuclideanSpace ℂ Ω, ‖Pγ u‖ ^ 2 + ‖Pγc u‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    rw [hPγ_norm_sq, hPγc_norm_sq]
    dsimp [S, Sc]
    rw [Finset.sum_filter_add_sum_filter_not,
      Fintype.sum_equiv Fin.revPerm (fun j => ‖inner ℂ (b j.rev) u‖ ^ 2)
        (fun k => ‖inner ℂ (b k) u‖ ^ 2) (fun _ => rfl)]
    exact b.sum_sq_norm_inner_right u
  have hP_symm : ∀ (T : Finset (Fin (Fintype.card Ω))) (u v : EuclideanSpace ℂ Ω),
      inner ℂ u (∑ j ∈ T, inner ℂ (b j.rev) v • b j.rev) =
        inner ℂ (∑ j ∈ T, inner ℂ (b j.rev) u • b j.rev) v := by
    intro T u v
    rw [inner_sum, sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  have hPγ_cont : Continuous (fun p => Pγ (latWave Ω p)) := by
    dsimp [Pγ]
    apply continuous_finset_sum
    intro j _
    exact Continuous.smul (f := fun p => inner ℂ (b j.rev) (latWave Ω p)) (g := fun _ => b j.rev)
      (continuous_const.inner (continuous_latWave Ω)) continuous_const
  have hPγc_cont : Continuous (fun p => Pγc (latWave Ω p)) := by
    dsimp [Pγc]
    apply continuous_finset_sum
    intro j _
    exact Continuous.smul (f := fun p => inner ℂ (b j.rev) (latWave Ω p)) (g := fun _ => b j.rev)
      (continuous_const.inner (continuous_latWave Ω)) continuous_const
  -- Step 1: Spectral trace identities for `Pγ`
  have hTr_Pγ : ∫ p in TorusBox d, ‖Pγ (latWave Ω p)‖ ^ 2 = (N : ℝ) := by
    simp_rw [hPγ_norm_sq]
    have hint_j : ∀ j ∈ S,
        IntegrableOn (fun p : Fin d → ℝ => ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) (TorusBox d) := by
      intro j _
      have hc : Continuous (fun p : Fin d → ℝ => ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) :=
        ((continuous_const.inner (continuous_latWave Ω)).norm).pow 2
      apply integrableOn_of_continuous_torusBox hc
        ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ))
      intro p _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2
          ≤ (‖b j.rev‖ * ‖latWave Ω p‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω p‖ ^ 2 := by rw [b.orthonormal.1, one_mul]
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) := norm_sq_latWave Ω p
    rw [MeasureTheory.integral_finset_sum S hint_j]
    have heach : ∀ j ∈ S,
        (∫ p in TorusBox d, ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) = 1 := by
      intro j _
      have hcomm : (fun p => ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) =
          (fun p => ‖inner ℂ (latWave Ω p) (b j.rev)‖ ^ 2) := by
        ext p; rw [norm_inner_symm]
      rw [hcomm, latWave_parseval, b.orthonormal.1, one_pow]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_one, hS_card]
  have hDir_Pγ : ∫ p in TorusBox d, latSymbol p * ‖Pγ (latWave Ω p)‖ ^ 2 =
      ∑ j ∈ S, latEigs Ω j := by
    simp_rw [hPγ_norm_sq, Finset.mul_sum]
    have hint_j : ∀ j ∈ S,
        IntegrableOn (fun p : Fin d → ℝ => latSymbol p * ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2)
          (TorusBox d) := by
      intro j _
      have hc : Continuous (fun p : Fin d → ℝ => latSymbol p * ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) :=
        continuous_latSymbol.mul (((continuous_const.inner (continuous_latWave Ω)).norm).pow 2)
      apply integrableOn_of_continuous_torusBox hc
        (4 * (d : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ)))
      intro p _
      rw [Real.norm_of_nonneg (mul_nonneg (latSymbol_nonneg p) (sq_nonneg _))]
      apply mul_le_mul (latSymbol_le p) _ (sq_nonneg _) (by positivity)
      calc ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2
          ≤ (‖b j.rev‖ * ‖latWave Ω p‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω p‖ ^ 2 := by rw [b.orthonormal.1, one_mul]
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) := norm_sq_latWave Ω p
    rw [MeasureTheory.integral_finset_sum S hint_j]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm : (fun p => latSymbol p * ‖inner ℂ (b j.rev) (latWave Ω p)‖ ^ 2) =
        (fun p => latSymbol p * ‖inner ℂ (latWave Ω p) (b j.rev)‖ ^ 2) := by
      ext p; rw [norm_inner_symm]
    rw [hcomm, latWave_dirichlet, hb_eig]
  -- Step 2: Particle-hole identity on `A = fermiSet μ` and `Ac = TorusBox d \ A`
  let A : Set (Fin d → ℝ) := fermiSet (d := d) μ
  let Ac : Set (Fin d → ℝ) := TorusBox d \ A
  have hA_meas : MeasurableSet A := measurableSet_fermiSet μ
  have hAc_meas : MeasurableSet Ac := (measurableSet_torusBox d).diff hA_meas
  have hA_sub : A ⊆ TorusBox d := fun _ hp => hp.1
  have hAc_sub : Ac ⊆ TorusBox d := Set.diff_subset
  have hT_eq : TorusBox d = A ∪ Ac := (Set.union_diff_cancel hA_sub).symm
  have hdisj : Disjoint A Ac := disjoint_sdiff_self_right
  have hPγ_bound : ∀ p : Fin d → ℝ, ‖Pγ (latWave Ω p)‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) := by
    intro p
    have := hP_pythag (latWave Ω p)
    rw [norm_sq_latWave] at this
    linarith [sq_nonneg ‖Pγc (latWave Ω p)‖]
  have hPγc_bound : ∀ p : Fin d → ℝ, ‖Pγc (latWave Ω p)‖ ^ 2 ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) := by
    intro p
    have := hP_pythag (latWave Ω p)
    rw [norm_sq_latWave] at this
    linarith [sq_nonneg ‖Pγ (latWave Ω p)‖]
  have hint_Pγ_box : IntegrableOn (fun p => ‖Pγ (latWave Ω p)‖ ^ 2) (TorusBox d) :=
    integrableOn_of_continuous_torusBox (hPγ_cont.norm.pow 2)
      ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ))
      (fun p _ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hPγ_bound p)
  have hint_sym_Pγ_box : IntegrableOn (fun p => latSymbol p * ‖Pγ (latWave Ω p)‖ ^ 2) (TorusBox d) :=
    integrableOn_of_continuous_torusBox (continuous_latSymbol.mul (hPγ_cont.norm.pow 2))
      (4 * (d : ℝ) * ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ)))
      (fun p _ => by
        rw [Real.norm_of_nonneg (mul_nonneg (latSymbol_nonneg p) (sq_nonneg _))]
        exact mul_le_mul (latSymbol_le p) (hPγ_bound p) (sq_nonneg _) (by positivity))
  have hint_diff_Pγ_box : IntegrableOn (fun p => (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2) (TorusBox d) := by
    have heq : (fun p => (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2) =
        (fun p => latSymbol p * ‖Pγ (latWave Ω p)‖ ^ 2 - μ * ‖Pγ (latWave Ω p)‖ ^ 2) := by
      ext p; ring
    rw [heq]
    exact hint_sym_Pγ_box.sub (hint_Pγ_box.const_mul μ)
  have hint_sym_A : IntegrableOn (fun p => latSymbol p) A :=
    (integrableOn_of_continuous_torusBox continuous_latSymbol (4 * (d : ℝ))
      (fun p _ => by rw [Real.norm_of_nonneg (latSymbol_nonneg p)]; exact latSymbol_le p)).mono_set hA_sub
  have hint_Pγc_A : IntegrableOn (fun p => (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2) A := by
    have hcont : Continuous (fun p => (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2) :=
      (continuous_const.sub continuous_latSymbol).mul (hPγc_cont.norm.pow 2)
    refine (integrableOn_of_continuous_torusBox hcont
      ((|μ| + 4 * (d : ℝ)) * ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ))) ?_).mono_set hA_sub
    intro p _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖Pγc (latWave Ω p)‖)]
    apply mul_le_mul _ (hPγc_bound p) (sq_nonneg _) (by positivity)
    calc |μ - latSymbol p| ≤ |μ| + |latSymbol p| := abs_sub _ _
      _ = |μ| + latSymbol p := by rw [abs_of_nonneg (latSymbol_nonneg p)]
      _ ≤ |μ| + 4 * (d : ℝ) := by linarith [latSymbol_le p]
  have hph_identity :
      (∑ j ∈ S, latEigs Ω j) - (Ω.card : ℝ) * fermiEnergy d μ =
        (∫ p in A, (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2) +
        (∫ q in Ac, (latSymbol q - μ) * ‖Pγ (latWave Ω q)‖ ^ 2) := by
    have hstep1 : (∑ j ∈ S, latEigs Ω j) - μ * (N : ℝ) =
        ∫ p in TorusBox d, (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2 := by
      have heq : (fun p => (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2) =
          (fun p => latSymbol p * ‖Pγ (latWave Ω p)‖ ^ 2 - μ * ‖Pγ (latWave Ω p)‖ ^ 2) := by
        ext p; ring
      rw [heq, MeasureTheory.integral_sub hint_sym_Pγ_box (hint_Pγ_box.const_mul μ),
        MeasureTheory.integral_const_mul, hDir_Pγ, hTr_Pγ]
    have hstep2 : ∫ p in TorusBox d, (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2 =
        (∫ p in A, (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2) +
        (∫ q in Ac, (latSymbol q - μ) * ‖Pγ (latWave Ω q)‖ ^ 2) := by
      rw [hT_eq]
      exact MeasureTheory.setIntegral_union hdisj hAc_meas
        (hint_diff_Pγ_box.mono_set hA_sub) (hint_diff_Pγ_box.mono_set hAc_sub)
    have hstep3 : ∫ p in A, (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2 =
        ((Ω.card : ℝ) * fermiEnergy d μ - μ * (N : ℝ)) +
        ∫ p in A, (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2 := by
      have hrew : ∀ p, (latSymbol p - μ) * ‖Pγ (latWave Ω p)‖ ^ 2 =
          ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ)) * (latSymbol p - μ) +
            (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2 := by
        intro p
        have hpy := hP_pythag (latWave Ω p)
        rw [norm_sq_latWave] at hpy
        have hpy' : ‖Pγ (latWave Ω p)‖ ^ 2 =
            (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) - ‖Pγc (latWave Ω p)‖ ^ 2 := by linarith
        rw [hpy']
        ring
      simp_rw [hrew]
      have hint_const_A : IntegrableOn (fun _ : Fin d → ℝ => μ) A :=
        (integrableOn_const_torusBox μ).mono_set hA_sub
      have hint_lin_A : IntegrableOn
          (fun p : Fin d → ℝ => ((2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ)) * (latSymbol p - μ)) A :=
        (hint_sym_A.sub hint_const_A).const_mul _
      rw [MeasureTheory.integral_add hint_lin_A hint_Pγc_A]
      congr 1
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint_sym_A hint_const_A,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      have hvolA : (volume A).toReal = (2 * Real.pi) ^ d * ρ := hμ
      rw [hvolA]
      unfold fermiEnergy
      have hpow : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
        rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add (by positivity)]
        simp
      have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ((2 * Real.pi) ^ d * ρ * μ) =
          μ * (N : ℝ) := by
        calc (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ) * ((2 * Real.pi) ^ d * ρ * μ)
            = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) * (ρ * (Ω.card : ℝ)) * μ := by ring
          _ = 1 * (N : ℝ) * μ := by rw [hpow, ← hNρ]
          _ = μ * (N : ℝ) := by ring
      linarith
    linarith
  -- Step 3: Parseval lower bounds + Fubini on `A × Ac`
  let C_wave : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (Ω.card : ℝ)
  have hC_wave_nn : 0 ≤ C_wave :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg _)
  have : Fact (volume A < ⊤) := ⟨volume_fermiSet_lt_top μ⟩
  have : Fact (volume Ac < ⊤) := ⟨lt_of_le_of_lt (measure_mono hAc_sub) (volume_torusBox_lt_top d)⟩
  have : Fact (volume (TorusBox d) < ⊤) := ⟨volume_torusBox_lt_top d⟩
  have hparseval_Pγc : ∀ p ∈ A,
      (∫ q in Ac, ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖ ^ 2) ≤ ‖Pγc (latWave Ω p)‖ ^ 2 := by
    intro p _
    rw [← latWave_parseval Ω (Pγc (latWave Ω p))]
    have hsymm_fn : ∀ q, ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖ ^ 2 =
        ‖inner ℂ (latWave Ω q) (Pγc (latWave Ω p))‖ ^ 2 := by
      intro q
      rw [hP_symm Sc, norm_inner_symm]
    simp_rw [hsymm_fn]
    have hint_q : IntegrableOn (fun q => ‖inner ℂ (latWave Ω q) (Pγc (latWave Ω p))‖ ^ 2) (TorusBox d) := by
      have hc : Continuous (fun q => ‖inner ℂ (latWave Ω q) (Pγc (latWave Ω p))‖ ^ 2) :=
        (((continuous_latWave Ω).inner continuous_const).norm).pow 2
      apply integrableOn_of_continuous_torusBox hc (C_wave * ‖Pγc (latWave Ω p)‖ ^ 2)
      intro q _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖inner ℂ (latWave Ω q) (Pγc (latWave Ω p))‖ ^ 2
          ≤ (‖latWave Ω q‖ * ‖Pγc (latWave Ω p)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω q‖ ^ 2 * ‖Pγc (latWave Ω p)‖ ^ 2 := mul_pow _ _ 2
        _ = C_wave * ‖Pγc (latWave Ω p)‖ ^ 2 := by rw [norm_sq_latWave]
    exact MeasureTheory.setIntegral_mono_set hint_q
      (Filter.Eventually.of_forall (fun q => sq_nonneg _)) hAc_sub.eventuallyLE
  have hparseval_Pγ : ∀ q ∈ Ac,
      (∫ p in A, ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2) ≤ ‖Pγ (latWave Ω q)‖ ^ 2 := by
    intro q _
    rw [← latWave_parseval Ω (Pγ (latWave Ω q))]
    have hint_p : IntegrableOn (fun p => ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2) (TorusBox d) := by
      have hc : Continuous (fun p => ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2) :=
        (((continuous_latWave Ω).inner continuous_const).norm).pow 2
      apply integrableOn_of_continuous_torusBox hc (C_wave * ‖Pγ (latWave Ω q)‖ ^ 2)
      intro p _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2
          ≤ (‖latWave Ω p‖ * ‖Pγ (latWave Ω q)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω p‖ ^ 2 * ‖Pγ (latWave Ω q)‖ ^ 2 := mul_pow _ _ 2
        _ = C_wave * ‖Pγ (latWave Ω q)‖ ^ 2 := by rw [norm_sq_latWave]
    exact MeasureTheory.setIntegral_mono_set hint_p
      (Filter.Eventually.of_forall (fun p => sq_nonneg _)) hA_sub.eventuallyLE
  -- Joint integrability of the two double-integral terms on `A × Ac`
  let F1 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun p q => (μ - latSymbol p) * ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖ ^ 2
  let F2 : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun p q => (latSymbol q - μ) * ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2
  have hF1_cont : Continuous (Function.uncurry F1) :=
    (continuous_const.sub (continuous_latSymbol.comp continuous_fst)).mul
      ((((continuous_latWave Ω).comp continuous_fst).inner (hPγc_cont.comp continuous_snd)).norm.pow 2)
  have hF2_cont : Continuous (Function.uncurry F2) :=
    ((continuous_latSymbol.comp continuous_snd).sub continuous_const).mul
      ((((continuous_latWave Ω).comp continuous_fst).inner (hPγ_cont.comp continuous_snd)).norm.pow 2)
  have hF1_bound : ∀ pq : (Fin d → ℝ) × (Fin d → ℝ),
      ‖Function.uncurry F1 pq‖ ≤ (|μ| + 4 * (d : ℝ)) * (C_wave * C_wave) := by
    rintro ⟨p, q⟩
    dsimp [Function.uncurry, F1]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖)]
    apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
    · calc |μ - latSymbol p| ≤ |μ| + |latSymbol p| := abs_sub _ _
        _ = |μ| + latSymbol p := by rw [abs_of_nonneg (latSymbol_nonneg p)]
        _ ≤ |μ| + 4 * (d : ℝ) := by linarith [latSymbol_le p]
    · calc ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖ ^ 2
          ≤ (‖latWave Ω p‖ * ‖Pγc (latWave Ω q)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω p‖ ^ 2 * ‖Pγc (latWave Ω q)‖ ^ 2 := mul_pow _ _ 2
        _ ≤ C_wave * C_wave := by
            rw [norm_sq_latWave]
            exact mul_le_mul_of_nonneg_left (hPγc_bound q) hC_wave_nn
  have hF2_bound : ∀ pq : (Fin d → ℝ) × (Fin d → ℝ),
      ‖Function.uncurry F2 pq‖ ≤ (4 * (d : ℝ) + |μ|) * (C_wave * C_wave) := by
    rintro ⟨p, q⟩
    dsimp [Function.uncurry, F2]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖)]
    apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
    · calc |latSymbol q - μ| ≤ |latSymbol q| + |μ| := abs_sub _ _
        _ = latSymbol q + |μ| := by rw [abs_of_nonneg (latSymbol_nonneg q)]
        _ ≤ 4 * (d : ℝ) + |μ| := by linarith [latSymbol_le q]
    · calc ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2
          ≤ (‖latWave Ω p‖ * ‖Pγ (latWave Ω q)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖latWave Ω p‖ ^ 2 * ‖Pγ (latWave Ω q)‖ ^ 2 := mul_pow _ _ 2
        _ ≤ C_wave * C_wave := by
            rw [norm_sq_latWave]
            exact mul_le_mul_of_nonneg_left (hPγ_bound q) hC_wave_nn
  have hF1_int : Integrable (Function.uncurry F1) ((volume.restrict A).prod (volume.restrict Ac)) :=
    Integrable.mono' (integrable_const _) hF1_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hF1_bound)
  have hF2_int : Integrable (Function.uncurry F2) ((volume.restrict A).prod (volume.restrict Ac)) :=
    Integrable.mono' (integrable_const _) hF2_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hF2_bound)
  have hlb1 : (∫ p in A, ∫ q in Ac, F1 p q) ≤
      ∫ p in A, (μ - latSymbol p) * ‖Pγc (latWave Ω p)‖ ^ 2 := by
    apply MeasureTheory.setIntegral_mono_on hF1_int.integral_prod_left hint_Pγc_A hA_meas
    intro p hp
    dsimp [F1]
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hparseval_Pγc p hp) (sub_nonneg.mpr hp.2.le)
  have hint_Pγ_Ac : IntegrableOn (fun q => (latSymbol q - μ) * ‖Pγ (latWave Ω q)‖ ^ 2) Ac :=
    hint_diff_Pγ_box.mono_set hAc_sub
  have hlb2 : (∫ p in A, ∫ q in Ac, F2 p q) ≤
      ∫ q in Ac, (latSymbol q - μ) * ‖Pγ (latWave Ω q)‖ ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hF2_int]
    apply MeasureTheory.setIntegral_mono_on hF2_int.integral_prod_right hint_Pγ_Ac hAc_meas
    intro q hq
    dsimp [F2]
    rw [MeasureTheory.integral_const_mul]
    have hq_ge : μ ≤ latSymbol q := by
      have hnot : ¬ (q ∈ TorusBox d ∧ latSymbol q < μ) := hq.2
      exact not_lt.mp (fun hlt => hnot ⟨hq.1, hlt⟩)
    exact mul_le_mul_of_nonneg_left (hparseval_Pγ q hq) (sub_nonneg.mpr hq_ge)
  -- Step 4: Pointwise weighted Cauchy-Schwarz on `A × Ac`
  let G : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun p q => (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
      (‖latHatInd Ω (q - p)‖ ^ 2 * latWIntegrand μ (q - p) p)
  have hG_cont : Continuous (Function.uncurry G) := by
    have h1 : Continuous (fun pq : (Fin d → ℝ) × (Fin d → ℝ) => ‖latHatInd Ω (pq.2 - pq.1)‖ ^ 2) :=
      (((continuous_latHatInd Ω).comp (continuous_snd.sub continuous_fst)).norm).pow 2
    have h2 : Continuous (fun pq : (Fin d → ℝ) × (Fin d → ℝ) => latWIntegrand μ (pq.2 - pq.1) pq.1) :=
      continuous_latWIntegrand_comp μ (continuous_snd.sub continuous_fst) continuous_fst
    exact continuous_const.mul (h1.mul h2)
  have hG_bound : ∀ pq : (Fin d → ℝ) × (Fin d → ℝ),
      ‖Function.uncurry G pq‖ ≤
        (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ))) := by
    rintro ⟨p, q⟩
    dsimp [Function.uncurry, G]
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (sq_nonneg _) (latWIntegrand_nonneg μ (q - p) p)))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_latHatInd_le Ω (q - p)) 2)
      (latWIntegrand_le μ (q - p) p) (latWIntegrand_nonneg μ (q - p) p) (sq_nonneg _)
  have hG_int_AAc : Integrable (Function.uncurry G) ((volume.restrict A).prod (volume.restrict Ac)) :=
    Integrable.mono' (integrable_const _) hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hG_bound)
  have hpointwise : ∀ p ∈ A, ∀ q ∈ Ac, G p q ≤ F1 p q + F2 p q := by
    intro p hp q hq
    dsimp [G, F1, F2, latWIntegrand]
    have hadd_pq : p + (q - p) = q := add_sub_cancel p q
    rw [hadd_pq]
    have hp_lt : latSymbol p < μ := hp.2
    split_ifs with hcond
    · have ha : 0 < μ - latSymbol p := sub_pos.mpr hcond.1
      have hb : 0 < latSymbol q - μ := sub_pos.mpr hcond.2
      have hab : 0 < (μ - latSymbol p) + (latSymbol q - μ) := add_pos ha hb
      have hdenom : latSymbol q - latSymbol p = (μ - latSymbol p) + (latSymbol q - μ) := by ring
      rw [hdenom]
      set z1 := inner ℂ (latWave Ω p) (Pγc (latWave Ω q))
      set z2 := inner ℂ (latWave Ω p) (Pγ (latWave Ω q))
      have hz_sum : z1 + z2 = inner ℂ (latWave Ω p) (latWave Ω q) := by
        dsimp [z1, z2]
        rw [← inner_add_right, add_comm (Pγc _), hP_add]
      have hnorm_sum : ‖z1 + z2‖ ^ 2 = (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖latHatInd Ω (q - p)‖ ^ 2 := by
        rw [hz_sum, inner_latWave, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), mul_pow]
        have hneg : p - q = -(q - p) := by abel
        rw [hneg, norm_latHatInd_neg, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; push_cast; ring
      have htri : ‖z1 + z2‖ ≤ ‖z1‖ + ‖z2‖ := norm_add_le z1 z2
      have htri_sq : ‖z1 + z2‖ ^ 2 ≤ (‖z1‖ + ‖z2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : ((μ - latSymbol p) * (latSymbol q - μ) /
          ((μ - latSymbol p) + (latSymbol q - μ))) * ‖z1 + z2‖ ^ 2 ≤
          (μ - latSymbol p) * ‖z1‖ ^ 2 + (latSymbol q - μ) * ‖z2‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hab]
        have h1 : (μ - latSymbol p) * (latSymbol q - μ) * ‖z1 + z2‖ ^ 2 ≤
            (μ - latSymbol p) * (latSymbol q - μ) * (‖z1‖ + ‖z2‖) ^ 2 :=
          mul_le_mul_of_nonneg_left htri_sq (mul_nonneg ha.le hb.le)
        have h2 : ((μ - latSymbol p) * ‖z1‖ ^ 2 + (latSymbol q - μ) * ‖z2‖ ^ 2) *
            ((μ - latSymbol p) + (latSymbol q - μ)) -
            (μ - latSymbol p) * (latSymbol q - μ) * (‖z1‖ + ‖z2‖) ^ 2 =
            ((μ - latSymbol p) * ‖z1‖ - (latSymbol q - μ) * ‖z2‖) ^ 2 := by ring
        linarith [h1, h2, sq_nonneg ((μ - latSymbol p) * ‖z1‖ - (latSymbol q - μ) * ‖z2‖)]
      calc (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
            (‖latHatInd Ω (q - p)‖ ^ 2 *
              ((μ - latSymbol p) * (latSymbol q - μ) / ((μ - latSymbol p) + (latSymbol q - μ))))
          = ((μ - latSymbol p) * (latSymbol q - μ) / ((μ - latSymbol p) + (latSymbol q - μ))) *
              ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ‖latHatInd Ω (q - p)‖ ^ 2) := by ring
        _ = ((μ - latSymbol p) * (latSymbol q - μ) / ((μ - latSymbol p) + (latSymbol q - μ))) *
              ‖z1 + z2‖ ^ 2 := by rw [hnorm_sum]
        _ ≤ (μ - latSymbol p) * ‖z1‖ ^ 2 + (latSymbol q - μ) * ‖z2‖ ^ 2 := hcs
    · rw [mul_zero, mul_zero]
      have hq_ge : μ ≤ latSymbol q := by
        have hnot : ¬ (q ∈ TorusBox d ∧ latSymbol q < μ) := hq.2
        exact not_lt.mp (fun hlt => hnot ⟨hq.1, hlt⟩)
      have h1 : 0 ≤ (μ - latSymbol p) * ‖inner ℂ (latWave Ω p) (Pγc (latWave Ω q))‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hp_lt.le) (sq_nonneg _)
      have h2 : 0 ≤ (latSymbol q - μ) * ‖inner ℂ (latWave Ω p) (Pγ (latWave Ω q))‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr hq_ge) (sq_nonneg _)
      linarith
  have hGp_cont : ∀ p : Fin d → ℝ, Continuous (G p) := fun p =>
    continuous_const.mul
      ((((continuous_latHatInd Ω).comp (continuous_id.sub continuous_const)).norm.pow 2).mul
        (continuous_latWIntegrand_comp μ (continuous_id.sub continuous_const) continuous_const))
  have hcombine : (∫ p in A, ∫ q in Ac, G p q) ≤
      (∫ p in A, ∫ q in Ac, F1 p q) + (∫ p in A, ∫ q in Ac, F2 p q) := by
    have hF1_left : IntegrableOn (fun p => ∫ q in Ac, F1 p q) A := hF1_int.integral_prod_left
    have hF2_left : IntegrableOn (fun p => ∫ q in Ac, F2 p q) A := hF2_int.integral_prod_left
    have hG_left : IntegrableOn (fun p => ∫ q in Ac, G p q) A := hG_int_AAc.integral_prod_left
    rw [← MeasureTheory.integral_add hF1_left hF2_left]
    apply MeasureTheory.setIntegral_mono_on hG_left (hF1_left.add hF2_left) hA_meas
    intro p hp
    have hF1p_cont : Continuous (F1 p) :=
      continuous_const.mul (((continuous_const.inner hPγc_cont).norm).pow 2)
    have hF2p_cont : Continuous (F2 p) :=
      (continuous_latSymbol.sub continuous_const).mul (((continuous_const.inner hPγ_cont).norm).pow 2)
    have hF1p : IntegrableOn (F1 p) Ac :=
      (integrableOn_of_continuous_torusBox hF1p_cont
        ((|μ| + 4 * (d : ℝ)) * (C_wave * C_wave)) (fun q _ => hF1_bound (p, q))).mono_set hAc_sub
    have hF2p : IntegrableOn (F2 p) Ac :=
      (integrableOn_of_continuous_torusBox hF2p_cont
        ((4 * (d : ℝ) + |μ|) * (C_wave * C_wave)) (fun q _ => hF2_bound (p, q))).mono_set hAc_sub
    have hGp : IntegrableOn (G p) Ac :=
      (integrableOn_of_continuous_torusBox (hGp_cont p)
        ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ))))
        (fun q _ => hG_bound (p, q))).mono_set hAc_sub
    dsimp only [Pi.add_apply]
    rw [← MeasureTheory.integral_add hF1p hF2p]
    exact MeasureTheory.setIntegral_mono_on hGp (hF1p.add hF2p) hAc_meas (fun q hq => hpointwise p hp q hq)
  -- Step 5: Extend `A × Ac` to `TorusBox d × TorusBox d`, shift `q - p ↦ k`, and Fubini
  have hext_G : (∫ p in A, ∫ q in Ac, G p q) =
      ∫ p in TorusBox d, ∫ q in TorusBox d, G p q := by
    have hG_zero_p : ∀ p ∈ Ac, (∫ q in TorusBox d, G p q) = 0 := by
      intro p hp
      have hzero : ∀ q, G p q = 0 := by
        intro q
        dsimp [G, latWIntegrand]
        have hnot : ¬ latSymbol p < μ := fun hlt => hp.2 ⟨hp.1, hlt⟩
        simp [hnot]
      simp [hzero]
    have hG_eq_q : ∀ p ∈ A, (∫ q in Ac, G p q) = ∫ q in TorusBox d, G p q := by
      intro p _
      have hGp_box : IntegrableOn (G p) (TorusBox d) :=
        integrableOn_of_continuous_torusBox (hGp_cont p)
          ((2 * Real.pi) ^ (-(2 * (d : ℝ))) * ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ))))
          (fun q _ => hG_bound (p, q))
      rw [hT_eq, MeasureTheory.setIntegral_union hdisj hAc_meas
        (hGp_box.mono_set hA_sub) (hGp_box.mono_set hAc_sub)]
      have hzero_A : (∫ q in A, G p q) = 0 := by
        apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
        intro q hq
        dsimp [G, latWIntegrand]
        rw [add_sub_cancel]
        have hnot : ¬ μ < latSymbol q := not_lt.mpr hq.2.le
        simp [hnot]
      rw [hzero_A, zero_add]
    have hG_int_TT : Integrable (Function.uncurry G)
        ((volume.restrict (TorusBox d)).prod (volume.restrict (TorusBox d))) :=
      Integrable.mono' (integrable_const _) hG_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hG_bound)
    have hG_TT_left : IntegrableOn (fun p => ∫ q in TorusBox d, G p q) (TorusBox d) :=
      hG_int_TT.integral_prod_left
    have hsplit_T : (∫ p in TorusBox d, ∫ q in TorusBox d, G p q) =
        (∫ p in A, ∫ q in TorusBox d, G p q) + (∫ p in Ac, ∫ q in TorusBox d, G p q) := by
      have hU := MeasureTheory.setIntegral_union hdisj hAc_meas
        (hG_TT_left.mono_set hA_sub) (hG_TT_left.mono_set hAc_sub)
      rwa [← hT_eq] at hU
    rw [hsplit_T]
    have hzero_Ac : (∫ p in Ac, ∫ q in TorusBox d, G p q) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hG_zero_p
    rw [hzero_Ac, add_zero]
    exact MeasureTheory.setIntegral_congr_fun hA_meas hG_eq_q
  have hshift_G : (∫ p in TorusBox d, ∫ q in TorusBox d, G p q) =
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
        ∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latW μ k := by
    let H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
      fun p k => ‖latHatInd Ω k‖ ^ 2 * latWIntegrand μ k p
    have hinner_shift : ∀ p : Fin d → ℝ,
        (∫ q in TorusBox d, G p q) =
          (2 * Real.pi) ^ (-(2 * (d : ℝ))) * ∫ k in TorusBox d, H p k := by
      intro p
      dsimp [G]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      have hHp_cont : Continuous (H p) := by
        have h1 : Continuous (fun k : Fin d → ℝ => ‖latHatInd Ω k‖ ^ 2) :=
          ((continuous_latHatInd Ω).norm).pow 2
        have h2 : Continuous (fun k : Fin d → ℝ => latWIntegrand μ k p) :=
          continuous_latWIntegrand_comp μ continuous_id continuous_const
        exact h1.mul h2
      have hHp_per : ∀ (k : Fin d → ℝ) (i : Fin d),
          H p (Function.update k i (k i + 2 * Real.pi)) = H p k := by
        intro k i
        dsimp [H, latWIntegrand]
        rw [latHatInd_periodic]
        have hadd : p + Function.update k i (k i + 2 * Real.pi) =
            Function.update (p + k) i ((p + k) i + 2 * Real.pi) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp; ring
          · simp [Function.update_of_ne hji]
        rw [hadd, latSymbol_periodic]
      have hHp_bound : ∃ C : ℝ, ∀ k, ‖H p k‖ ≤ C :=
        ⟨(Ω.card : ℝ) ^ 2 * (4 * (d : ℝ)), fun k => by
          dsimp [H]
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (latWIntegrand_nonneg μ k p))]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_latHatInd_le Ω k) 2)
            (latWIntegrand_le μ k p) (latWIntegrand_nonneg μ k p) (sq_nonneg _)⟩
      exact integral_torusBox_periodic_sub hHp_cont hHp_bound hHp_per p
    simp_rw [hinner_shift]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hH_cont : Continuous (Function.uncurry H) := by
      have h1 : Continuous (fun pk : (Fin d → ℝ) × (Fin d → ℝ) => ‖latHatInd Ω pk.2‖ ^ 2) :=
        (((continuous_latHatInd Ω).comp continuous_snd).norm).pow 2
      have h2 : Continuous (fun pk : (Fin d → ℝ) × (Fin d → ℝ) => latWIntegrand μ pk.2 pk.1) :=
        continuous_latWIntegrand_comp μ continuous_snd continuous_fst
      exact h1.mul h2
    have hH_int : Integrable (Function.uncurry H)
        ((volume.restrict (TorusBox d)).prod (volume.restrict (TorusBox d))) := by
      refine Integrable.mono' (integrable_const ((Ω.card : ℝ) ^ 2 * (4 * (d : ℝ))))
        hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun pk => ?_)
      dsimp [Function.uncurry, H]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (latWIntegrand_nonneg μ pk.2 pk.1))]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_latHatInd_le Ω pk.2) 2)
        (latWIntegrand_le μ pk.2 pk.1) (latWIntegrand_nonneg μ pk.2 pk.1) (sq_nonneg _)
    rw [MeasureTheory.integral_integral_swap hH_int]
    apply MeasureTheory.setIntegral_congr_fun (measurableSet_torusBox d)
    intro k _
    dsimp [H]
    rw [MeasureTheory.integral_const_mul]
    rfl
  linarith

private lemma latSymbol_coe_eq {d : ℕ} (k : Fin d → ℝ) :
    (latSymbol k : ℂ) =
      ∑ i : Fin d, ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
        Complex.exp (-(Complex.I * (k i : ℂ)))) := by
  unfold latSymbol
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.cos]
  have hcomm1 : (k i : ℂ) * Complex.I = Complex.I * (k i : ℂ) := mul_comm _ _
  have hcomm2 : -(k i : ℂ) * Complex.I = -(Complex.I * (k i : ℂ)) := by ring
  rw [hcomm1, hcomm2]
  ring

private lemma norm_sq_latHatInd_coe {d : ℕ} (Ω : Finset (Lat d)) (k : Fin d → ℝ) :
    ((‖latHatInd Ω k‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ Ω, ∑ y ∈ Ω,
        Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * ((y i - x i : ℤ) : ℂ)) := by
  have hnorm : ((‖latHatInd Ω k‖ ^ 2 : ℝ) : ℂ) = latHatInd Ω k * (starRingEnd ℂ) (latHatInd Ω k) := by
    rw [← Complex.normSq_eq_norm_sq]
    exact (Complex.mul_conj (latHatInd Ω k)).symm
  rw [hnorm]
  unfold latHatInd
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hstar : (starRingEnd ℂ) (Complex.exp (-Complex.I * ∑ i : Fin d, (k i : ℂ) * (y i : ℂ))) =
      Complex.exp (Complex.I * ∑ i : Fin d, (k i : ℂ) * (y i : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, map_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Complex.conj_ofReal, map_intCast]
  rw [hstar, ← Complex.exp_add]
  congr 1
  have hlin : -Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) +
      Complex.I * (∑ i : Fin d, (k i : ℂ) * (y i : ℂ)) =
      Complex.I * ((∑ i : Fin d, (k i : ℂ) * (y i : ℂ)) -
        (∑ i : Fin d, (k i : ℂ) * (x i : ℂ))) := by ring
  rw [hlin, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

private def edgeBdryFib {d : ℕ} (Ω : Finset (Lat d)) (x : Lat d) (i : Fin d) :
    Finset (Lat d × Lat d) :=
  (({x + stdBasisLat i 1, x + stdBasisLat i (-1)} : Finset (Lat d)).filter (· ∉ Ω)).image
    (fun y => (x, y))

private lemma edgeBdry_eq_biUnion {d : ℕ} (Ω : Finset (Lat d)) :
    edgeBdry Ω = Ω.biUnion (fun x => Finset.univ.biUnion (edgeBdryFib Ω x)) := by
  ext ⟨x, y⟩
  simp only [edgeBdry, edgeBdryFib, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h
    have hx : x ∈ Ω := (Finset.mem_product.mp h.1).1
    have hadj : latAdj x y := h.2.1
    have hyΩ : y ∉ Ω := h.2.2
    rw [latAdj_iff_exists_stdBasis] at hadj
    rcases hadj with ⟨i, rfl | rfl⟩
    · exact ⟨x, hx, i, x + stdBasisLat i 1, ⟨Or.inl rfl, hyΩ⟩, rfl, rfl⟩
    · exact ⟨x, hx, i, x + stdBasisLat i (-1), ⟨Or.inr rfl, hyΩ⟩, rfl, rfl⟩
  · rintro ⟨x', hx', i, y', ⟨hy', hy'Ω⟩, rfl, rfl⟩
    have hadj : latAdj x' y' := by
      rw [latAdj_iff_exists_stdBasis]
      exact ⟨i, hy'⟩
    have hupd1 : x' + stdBasisLat i 1 = Function.update x' i (x' i + 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [stdBasisLat]
      · simp [stdBasisLat, Function.update_of_ne hj]
    have hupd2 : x' + stdBasisLat i (-1) = Function.update x' i (x' i - 1) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [stdBasisLat]; ring
      · simp [stdBasisLat, Function.update_of_ne hj]
    refine ⟨Finset.mem_product.mpr ⟨hx', ?_⟩, hadj, hy'Ω⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨x', hx', i, ?_⟩
    rcases hy' with rfl | rfl
    · left; exact hupd1
    · right; exact hupd2

private lemma card_edgeBdry_eq {d : ℕ} (Ω : Finset (Lat d)) :
    ((edgeBdry Ω).card : ℝ) =
      ∑ x ∈ Ω, ∑ i : Fin d,
        ((if x + stdBasisLat i 1 ∈ Ω then (0 : ℝ) else 1) +
         (if x + stdBasisLat i (-1) ∈ Ω then (0 : ℝ) else 1)) := by
  rw [edgeBdry_eq_biUnion]
  rw [Finset.card_biUnion]
  · push_cast
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.card_biUnion]
    · push_cast
      apply Finset.sum_congr rfl
      intro i _
      unfold edgeBdryFib
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      have hne : x + stdBasisLat i 1 ≠ x + stdBasisLat i (-1) := by
        intro h
        have hi := congr_fun (add_left_cancel h) i
        simp [stdBasisLat] at hi
      rw [Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : x + stdBasisLat i 1 ∈ Ω <;> by_cases h2 : x + stdBasisLat i (-1) ∈ Ω <;>
        simp [h1, h2, hne] <;> norm_num
    · intro i _ j _ hij
      change Disjoint (edgeBdryFib Ω x i) (edgeBdryFib Ω x j)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [edgeBdryFib, Finset.mem_image, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with ⟨y1, ⟨hy1, _⟩, rfl⟩
      rcases hp2 with ⟨y2, ⟨hy2, _⟩, heq⟩
      have hy : y1 = y2 := (Prod.mk.inj heq).2.symm
      subst hy
      rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
      · have hi_val := congr_fun (add_left_cancel (h1.symm.trans h2)) i
        simp only [stdBasisLat, Function.update_self, Function.update_of_ne hij,
          Pi.zero_apply] at hi_val
        omega
      · have hi_val := congr_fun (add_left_cancel (h1.symm.trans h2)) i
        simp only [stdBasisLat, Function.update_self, Function.update_of_ne hij,
          Pi.zero_apply] at hi_val
        omega
      · have hi_val := congr_fun (add_left_cancel (h1.symm.trans h2)) i
        simp only [stdBasisLat, Function.update_self, Function.update_of_ne hij,
          Pi.zero_apply] at hi_val
        omega
      · have hi_val := congr_fun (add_left_cancel (h1.symm.trans h2)) i
        simp only [stdBasisLat, Function.update_self, Function.update_of_ne hij,
          Pi.zero_apply] at hi_val
        omega
  · intro x1 _ x2 _ hx
    change Disjoint (Finset.univ.biUnion (edgeBdryFib Ω x1)) (Finset.univ.biUnion (edgeBdryFib Ω x2))
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [edgeBdryFib, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, _, rfl⟩
    rcases hp2 with ⟨_, _, _, heq⟩
    exact hx (Prod.mk.inj heq).1.symm

/-- Bond identity: `(2π)^{-d} ∫_{[-π, π)^d} |hatΩ(k)|² ε(k) dk = |∂_e Ω|`. -/
private lemma lattice_bond_identity
    {d : ℕ} (Ω : Finset (Lat d)) :
    (2 * Real.pi) ^ (-(d : ℝ)) *
      (∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latSymbol k) =
      ((edgeBdry Ω).card : ℝ) := by
  have hint_term : ∀ (x y : Lat d) (i : Fin d),
      IntegrableOn (fun k : Fin d → ℝ =>
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
            Complex.exp (-(Complex.I * (k i : ℂ))))) (TorusBox d) := by
    intro x y i
    have hcont : Continuous (fun k : Fin d → ℝ =>
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
            Complex.exp (-(Complex.I * (k i : ℂ))))) := by
      apply Continuous.mul
      · apply Complex.continuous_exp.comp
        apply continuous_const.mul
        apply continuous_finset_sum
        intro j _
        exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
      · apply Continuous.sub
        · exact continuous_const.sub
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_apply i))))
        · exact Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply i))))
    apply integrableOn_of_continuous_torusBox hcont 4
    intro k _
    have hexp_le : ∀ z : ℂ, z.re = 0 → ‖Complex.exp z‖ = 1 := by
      intro z hz; rw [Complex.norm_exp, hz, Real.exp_zero]
    have h1 : ‖Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ))‖ = 1 := by
      apply hexp_le
      have : Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ) =
          ((∑ j : Fin d, k j * ((y j - x j : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.mul_I_re]; simp
    have h2 : ‖Complex.exp (Complex.I * (k i : ℂ))‖ = 1 := by
      apply hexp_le
      have : Complex.I * (k i : ℂ) = (k i : ℂ) * Complex.I := mul_comm _ _
      rw [this, Complex.mul_I_re]; simp
    have h3 : ‖Complex.exp (-(Complex.I * (k i : ℂ)))‖ = 1 := by
      apply hexp_le
      have : -(Complex.I * (k i : ℂ)) = ((-k i : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re]; simp
    rw [norm_mul, h1, one_mul]
    calc ‖(2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) - Complex.exp (-(Complex.I * (k i : ℂ)))‖
        ≤ ‖(2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ))‖ + ‖Complex.exp (-(Complex.I * (k i : ℂ)))‖ :=
          norm_sub_le _ _
      _ ≤ ‖(2 : ℂ)‖ + ‖Complex.exp (Complex.I * (k i : ℂ))‖ + ‖Complex.exp (-(Complex.I * (k i : ℂ)))‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 4 := by rw [h2, h3]; norm_num
  have hval_term : ∀ (x y : Lat d) (i : Fin d),
      ∫ k in TorusBox d,
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
            Complex.exp (-(Complex.I * (k i : ℂ)))) =
      ((2 * Real.pi) ^ d : ℂ) *
        ((if y = x then (2 : ℂ) else 0) -
         (if y = x + stdBasisLat i (-1) then (1 : ℂ) else 0) -
         (if y = x + stdBasisLat i 1 then (1 : ℂ) else 0)) := by
    intro x y i
    have hrew : ∀ k : Fin d → ℝ,
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
            Complex.exp (-(Complex.I * (k i : ℂ)))) =
        (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ)) -
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ)) -
        Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i (-1)) j : ℤ) : ℂ)) := by
      intro k
      have he1 : Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          Complex.exp (Complex.I * (k i : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum : ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ) =
            (∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) + (k i : ℂ) := by
          have hsingle : (k i : ℂ) = ∑ j : Fin d, if j = i then (k i : ℂ) else 0 := by simp
          rw [hsingle, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = i
          · subst hj; simp [stdBasisLat]; ring
          · simp [stdBasisLat, Function.update_of_ne hj, hj]
        rw [hsum]; ring
      have he2 : Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
          Complex.exp (-(Complex.I * (k i : ℂ))) =
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i (-1)) j : ℤ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum : ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i (-1)) j : ℤ) : ℂ) =
            (∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) - (k i : ℂ) := by
          have hsingle : (k i : ℂ) = ∑ j : Fin d, if j = i then (k i : ℂ) else 0 := by simp
          rw [hsingle, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = i
          · subst hj; simp [stdBasisLat]; ring
          · simp [stdBasisLat, Function.update_of_ne hj, hj]
        rw [hsum]; ring
      have he0 : (∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) =
          ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ) := rfl
      calc Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
            ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) - Complex.exp (-(Complex.I * (k i : ℂ))))
          = (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
              Complex.exp (Complex.I * (k i : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
              Complex.exp (-(Complex.I * (k i : ℂ))) := by ring
        _ = _ := by rw [he1, he2, he0]
    simp_rw [hrew]
    have hint_exp : ∀ z : Lat d, IntegrableOn
        (fun k : Fin d → ℝ => Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (z j : ℂ)))
        (TorusBox d) := by
      intro z
      apply integrableOn_of_continuous_torusBox _ 1
      · intro k _
        have : (Complex.I * ∑ j : Fin d, (k j : ℂ) * (z j : ℂ)).re = 0 := by
          have : Complex.I * ∑ j : Fin d, (k j : ℂ) * (z j : ℂ) =
              ((∑ j : Fin d, k j * (z j : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_re]; simp
        rw [Complex.norm_exp, this, Real.exp_zero]
      · apply Complex.continuous_exp.comp
        apply continuous_const.mul
        apply continuous_finset_sum
        intro j _
        exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const
    have hsub1 : (∫ k in TorusBox d,
        ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i (-1)) j : ℤ) : ℂ)))) =
        (∫ k in TorusBox d,
          ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ)) -
            Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ)))) -
        (∫ k in TorusBox d,
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i (-1)) j : ℤ) : ℂ))) :=
      MeasureTheory.integral_sub
        (((hint_exp (y - x)).const_mul 2).sub (hint_exp (y - x + stdBasisLat i 1)))
        (hint_exp (y - x + stdBasisLat i (-1)))
    have hsub2 : (∫ k in TorusBox d,
        ((2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ)) -
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ)))) =
        (∫ k in TorusBox d,
          (2 : ℂ) * Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x) j : ℤ) : ℂ))) -
        (∫ k in TorusBox d,
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (((y - x + stdBasisLat i 1) j : ℤ) : ℂ))) :=
      MeasureTheory.integral_sub
        ((hint_exp (y - x)).const_mul 2)
        (hint_exp (y - x + stdBasisLat i 1))
    rw [hsub1, hsub2, MeasureTheory.integral_const_mul,
      integral_torusBox_exp_lat, integral_torusBox_exp_lat, integral_torusBox_exp_lat]
    have hc1 : (y - x = 0) ↔ (y = x) := sub_eq_zero
    have hc2 : (y - x + stdBasisLat i 1 = 0) ↔ (y = x + stdBasisLat i (-1)) := by
      constructor <;> intro h <;> ext j <;> have hj := congr_fun h j
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
    have hc3 : (y - x + stdBasisLat i (-1) = 0) ↔ (y = x + stdBasisLat i 1) := by
      constructor <;> intro h <;> ext j <;> have hj := congr_fun h j
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
      · by_cases hji : j = i
        · subst hji; simp [stdBasisLat] at hj ⊢; omega
        · simp [stdBasisLat, Function.update_of_ne hji] at hj ⊢; omega
    rw [if_congr hc1 rfl rfl, if_congr hc2 rfl rfl, if_congr hc3 rfl rfl]
    split_ifs <;> ring
  have hcomplex_int : ((∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latSymbol k : ℝ) : ℂ) =
      ((2 * Real.pi) ^ d : ℂ) * (((edgeBdry Ω).card : ℝ) : ℂ) := by
    change Complex.ofRealCLM (∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latSymbol k) = _
    rw [← Complex.ofRealCLM.integral_comp_comm
      (integrableOn_norm_sq_latHatInd_mul_latSymbol Ω)]
    have hfun : ∀ k : Fin d → ℝ,
        Complex.ofRealCLM (‖latHatInd Ω k‖ ^ 2 * latSymbol k) =
        ∑ x ∈ Ω, ∑ y ∈ Ω, ∑ i : Fin d,
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
            ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
              Complex.exp (-(Complex.I * (k i : ℂ)))) := by
      intro k
      change ((‖latHatInd Ω k‖ ^ 2 * latSymbol k : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, norm_sq_latHatInd_coe, latSymbol_coe_eq, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
    simp_rw [hfun]
    rw [MeasureTheory.integral_finset_sum _ (fun x _ =>
      integrable_finset_sum _ (fun y _ => integrable_finset_sum _ (fun i _ => hint_term x y i)))]
    rw [card_edgeBdry_eq]
    suffices hmain :
        ∑ x ∈ Ω, ∫ k in TorusBox d, ∑ y ∈ Ω, ∑ i : Fin d,
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
            ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
              Complex.exp (-(Complex.I * (k i : ℂ)))) =
        ((2 * Real.pi) ^ d : ℂ) *
          ∑ x ∈ Ω, ∑ i : Fin d,
            ((if x + stdBasisLat i 1 ∉ Ω then (1 : ℂ) else 0) +
             (if x + stdBasisLat i (-1) ∉ Ω then (1 : ℂ) else 0)) by
      rw [hmain]
      congr 1
      push_cast
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro i _
      split_ifs <;> simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [MeasureTheory.integral_finset_sum _ (fun y _ =>
      integrable_finset_sum _ (fun i _ => hint_term x y i))]
    have hinner : ∀ y ∈ Ω,
        ∫ k in TorusBox d, ∑ i : Fin d,
          Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * ((y j - x j : ℤ) : ℂ)) *
            ((2 : ℂ) - Complex.exp (Complex.I * (k i : ℂ)) -
              Complex.exp (-(Complex.I * (k i : ℂ)))) =
        ∑ i : Fin d, ((2 * Real.pi) ^ d : ℂ) *
          ((if y = x then (2 : ℂ) else 0) -
           (if y = x + stdBasisLat i (-1) then (1 : ℂ) else 0) -
           (if y = x + stdBasisLat i 1 then (1 : ℂ) else 0)) := by
      intro y _
      rw [MeasureTheory.integral_finset_sum _ (fun i _ => hint_term x y i)]
      apply Finset.sum_congr rfl
      intro i _
      exact hval_term x y i
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hsum_y : (∑ y ∈ Ω, ((if y = x then (2 : ℂ) else 0) -
        (if y = x + stdBasisLat i (-1) then (1 : ℂ) else 0) -
        (if y = x + stdBasisLat i 1 then (1 : ℂ) else 0))) =
        (2 : ℂ) - (if x + stdBasisLat i (-1) ∈ Ω then 1 else 0) -
        (if x + stdBasisLat i 1 ∈ Ω then 1 else 0) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp [hx]
    rw [hsum_y]
    by_cases h1 : x + stdBasisLat i 1 ∈ Ω <;> by_cases h2 : x + stdBasisLat i (-1) ∈ Ω <;>
      simp [h1, h2] <;> ring
  have hreal_int : ∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latSymbol k =
      (2 * Real.pi) ^ d * ((edgeBdry Ω).card : ℝ) := by
    exact_mod_cast hcomplex_int
  rw [hreal_int, ← mul_assoc]
  have hpow : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
    rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add (by positivity)]
    simp
  rw [hpow, one_mul]

/-! ### Positivity of `α(ρ)` for `exists_alpha_pos_le_latW` -/

private lemma latSymbol_le_mul_norm_sq {d : ℕ} (k : Fin d → ℝ) :
    latSymbol k ≤ (d : ℝ) * ‖k‖ ^ 2 := by
  unfold latSymbol
  calc ∑ i : Fin d, (2 - 2 * Real.cos (k i))
      ≤ ∑ _i : Fin d, ‖k‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hcos : Real.cos (k i) = 1 - 2 * Real.sin (k i / 2) ^ 2 := by
          have h := Real.cos_two_mul' (k i / 2)
          have h2 : 2 * (k i / 2) = k i := by ring
          rw [h2] at h
          linarith [Real.sin_sq_add_cos_sq (k i / 2)]
        have hsin : |Real.sin (k i / 2)| ≤ |k i / 2| := Real.abs_sin_le_abs
        have hsq : Real.sin (k i / 2) ^ 2 ≤ (k i / 2) ^ 2 := by
          rw [← sq_abs (Real.sin (k i / 2)), ← sq_abs (k i / 2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
        have hki : |k i| ≤ ‖k‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
        have hki_sq : (k i) ^ 2 ≤ ‖k‖ ^ 2 := by
          rw [← sq_abs (k i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hki 2
        linarith
    _ = (d : ℝ) * ‖k‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma continuous_latWIntegrand_right {d : ℕ} (μ : ℝ) (k : Fin d → ℝ) :
    Continuous (fun p : Fin d → ℝ => latWIntegrand μ k p) := by
  have heq : (fun p : Fin d → ℝ => latWIntegrand μ k p) =
      (fun ab : ℝ × ℝ => if 0 < ab.1 ∧ 0 < ab.2 then ab.1 * ab.2 / (ab.1 + ab.2) else 0) ∘
        (fun p : Fin d → ℝ => (μ - latSymbol p, latSymbol (p + k) - μ)) := by
    ext p
    simp only [Function.comp_apply, latWIntegrand, sub_pos]
    by_cases h : latSymbol p < μ ∧ μ < latSymbol (p + k)
    · rw [if_pos h, if_pos h]; congr 1; ring
    · rw [if_neg h, if_neg h]
  rw [heq]
  exact continuous_harmonicMean_pos.comp
    ((continuous_const.sub continuous_latSymbol).prodMk
      ((continuous_latSymbol.comp (continuous_id.add continuous_const)).sub continuous_const))

private lemma latW_periodic_shift {d : ℕ} (μ : ℝ) (k p₀ : Fin d → ℝ) :
    latW μ k = ∫ p in TorusBox d, latWIntegrand μ k (p + p₀) := by
  unfold latW
  symm
  have hf_cont : Continuous (fun p => latWIntegrand μ k p) :=
    continuous_latWIntegrand_right μ k
  have hf_bound : ∃ C : ℝ, ∀ p, ‖latWIntegrand μ k p‖ ≤ C :=
    ⟨4 * (d : ℝ), fun p => by
      rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k p)]
      exact latWIntegrand_le μ k p⟩
  have hf_per : ∀ (p : Fin d → ℝ) (i : Fin d),
      latWIntegrand μ k (Function.update p i (p i + 2 * Real.pi)) = latWIntegrand μ k p := by
    intro p i
    dsimp [latWIntegrand]
    have hadd : Function.update p i (p i + 2 * Real.pi) + k =
        Function.update (p + k) i ((p + k) i + 2 * Real.pi) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [Function.update_of_ne hji]
    rw [hadd, latSymbol_periodic, latSymbol_periodic]
  exact integral_torusBox_periodic_add hf_cont hf_bound hf_per p₀

/-- For every nonzero `k ∈ [-π, π]^d` and `0 < μ < 4d`, there exists `p₀` with
`latSymbol p₀ < μ < latSymbol (p₀ + k)`. -/
private lemma exists_crossing_of_ne_zero {d : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 4 * (d : ℝ))
    {k : Fin d → ℝ} (hk_box : ∀ i, |k i| ≤ Real.pi) (hk_ne : k ≠ 0) :
    ∃ p₀ : Fin d → ℝ, latSymbol p₀ < μ ∧ μ < latSymbol (p₀ + k) := by
  have hex_i : ∃ i₀ : Fin d, k i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hk_ne (funext h)
  rcases hex_i with ⟨i₀, hi₀⟩
  let L : ℝ := ∑ i : Fin d, (2 - 2 * Real.cos (k i / 2))
  let U : ℝ := ∑ i : Fin d, (2 + 2 * Real.cos (k i / 2))
  have hcos_le : ∀ i : Fin d, Real.cos (k i) ≤ Real.cos (k i / 2) := by
    intro i
    have hhalf : |k i / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hk_box i]
    have hcos_nn : 0 ≤ Real.cos (k i / 2) := by
      rw [abs_le] at hhalf
      exact Real.cos_nonneg_of_mem_Icc hhalf
    have hcos_le1 : Real.cos (k i / 2) ≤ 1 := Real.cos_le_one _
    have hdbl : Real.cos (k i) = 2 * Real.cos (k i / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (k i / 2)
      have h2 : 2 * (k i / 2) = k i := by ring
      rwa [h2] at h
    nlinarith
  have hcos_lt : Real.cos (k i₀) < Real.cos (k i₀ / 2) := by
    have hhalf_pos : 0 < |k i₀ / 2| := by positivity
    have hhalf_le : |k i₀ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hk_box i₀]
    have hcos_nn : 0 ≤ Real.cos (k i₀ / 2) := by
      rw [abs_le] at hhalf_le
      exact Real.cos_nonneg_of_mem_Icc hhalf_le
    have hcos_lt1 : Real.cos (k i₀ / 2) < 1 := by
      have h1 : Real.cos (|k i₀ / 2|) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hhalf_pos.le, by linarith [Real.pi_pos]⟩ hhalf_pos
      rwa [Real.cos_abs, Real.cos_zero] at h1
    have hdbl : Real.cos (k i₀) = 2 * Real.cos (k i₀ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (k i₀ / 2)
      have h2 : 2 * (k i₀ / 2) = k i₀ := by ring
      rwa [h2] at h
    nlinarith
  by_cases hμL : μ ≤ L
  · refine ⟨0, ?_, ?_⟩
    · simp only [latSymbol, Pi.zero_apply, Real.cos_zero, mul_one, sub_self, Finset.sum_const_zero]
      exact hμ0
    · rw [zero_add]
      have hL_lt : L < latSymbol k := by
        unfold latSymbol
        exact Finset.sum_lt_sum (fun i _ => by linarith [hcos_le i])
          ⟨i₀, Finset.mem_univ i₀, by linarith [hcos_lt]⟩
      linarith
  · push_neg at hμL
    by_cases hUμ : U ≤ μ
    · refine ⟨(fun _ => Real.pi) - k, ?_, ?_⟩
      · have hltU : latSymbol ((fun _ => Real.pi) - k) < U := by
          unfold latSymbol
          have hterm : ∀ i : Fin d, 2 - 2 * Real.cos (Real.pi - k i) = 2 + 2 * Real.cos (k i) := by
            intro i; rw [Real.cos_pi_sub]; ring
          simp_rw [Pi.sub_apply, hterm]
          exact Finset.sum_lt_sum (fun i _ => by linarith [hcos_le i])
            ⟨i₀, Finset.mem_univ i₀, by linarith [hcos_lt]⟩
        linarith
      · rw [sub_add_cancel]
        have h4d : latSymbol (fun _ : Fin d => Real.pi) = 4 * (d : ℝ) := by
          unfold latSymbol
          simp only [Real.cos_pi, mul_neg_one, sub_neg_eq_add, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        linarith
    · push_neg at hUμ
      -- Case 3: `L < μ < U`
      let s : Fin d → ℝ := fun i => if 0 ≤ k i then 1 else -1
      let path : ℝ → Fin d → ℝ := fun θ i => s i * θ - k i / 2
      let f : ℝ → ℝ := fun θ => latSymbol (path θ)
      let g : ℝ → ℝ := fun θ => latSymbol (path θ + k)
      have hf_cont : Continuous f := by
        apply continuous_latSymbol.comp
        apply continuous_pi
        intro i
        exact (continuous_const.mul continuous_id).sub continuous_const
      have hg_cont : Continuous g := by
        apply continuous_latSymbol.comp
        apply Continuous.add _ continuous_const
        apply continuous_pi
        intro i
        exact (continuous_const.mul continuous_id).sub continuous_const
      have hf0 : f 0 = L := by
        dsimp [f, path, L, latSymbol]
        apply Finset.sum_congr rfl
        intro i _
        simp [Real.cos_neg]
      have hfpi : f Real.pi = U := by
        dsimp [f, path, U, latSymbol]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [s]
        split_ifs
        · rw [one_mul, Real.cos_pi_sub]; ring
        · have : -1 * Real.pi - k i / 2 = -(k i / 2 + Real.pi) := by ring
          rw [this, Real.cos_neg, Real.cos_add_pi]; ring
      let T : Set ℝ := {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ μ ≤ f θ}
      have hT_closed : IsClosed T :=
        isClosed_Icc.inter (isClosed_le continuous_const hf_cont)
      have hT_nonempty : T.Nonempty := ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, by rw [hfpi]; exact hUμ.le⟩
      have hT_bdd : BddBelow T := ⟨0, fun _ hθ => hθ.1.1⟩
      let θstar := sInf T
      have hθ_mem : θstar ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
      have hθ_pos : 0 < θstar := by
        rcases lt_or_eq_of_le hθ_mem.1.1 with hlt | heq
        · exact hlt
        · have : μ ≤ f 0 := by rw [heq]; exact hθ_mem.2
          linarith [hf0]
      have hlt_before : ∀ θ ∈ Set.Ico 0 θstar, f θ < μ := by
        intro θ hθ
        by_contra hge
        push_neg at hge
        have hmem : θ ∈ T := ⟨⟨hθ.1, le_trans hθ.2.le hθ_mem.1.2⟩, hge⟩
        exact not_le_of_gt hθ.2 (csInf_le hT_bdd hmem)
      have hf_eq : f θstar = μ := by
        apply le_antisymm _ hθ_mem.2
        by_contra hgt
        push_neg at hgt
        have hopen : IsOpen {θ : ℝ | μ < f θ} := isOpen_lt continuous_const hf_cont
        rcases Metric.isOpen_iff.mp hopen θstar hgt with ⟨ε, hε, hball⟩
        let θ' := max (θstar / 2) (θstar - ε / 2)
        have hθ'_mem : θ' ∈ Set.Ico 0 θstar := ⟨le_trans (by linarith) (le_max_left _ _),
          max_lt (by linarith) (by linarith)⟩
        have hdist : dist θ' θstar < ε := by
          rw [Real.dist_eq, abs_of_neg (by linarith [hθ'_mem.2])]
          have : θstar - ε / 2 ≤ θ' := le_max_right _ _
          linarith
        have hlt1 : f θ' < μ := hlt_before θ' hθ'_mem
        have hgt1 : μ < f θ' := hball hdist
        linarith
      have hθ_lt_pi : θstar < Real.pi := by
        rcases lt_or_eq_of_le hθ_mem.1.2 with hlt | heq
        · exact hlt
        · have : f Real.pi = μ := by rw [← heq]; exact hf_eq
          linarith [hfpi]
      have hsin_pos : 0 < Real.sin θstar := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
      have hg_gt : μ < g θstar := by
        rw [← hf_eq]
        have hdiff : g θstar - f θstar =
            ∑ i : Fin d, 4 * Real.sin θstar * Real.sin (|k i| / 2) := by
          dsimp [g, f, path, latSymbol]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          have hpi : s i * θstar - k i / 2 + k i = s i * θstar + k i / 2 := by ring
          rw [hpi]
          have htrig : Real.cos (s i * θstar - k i / 2) - Real.cos (s i * θstar + k i / 2) =
              2 * Real.sin (s i * θstar) * Real.sin (k i / 2) := by
            rw [Real.cos_sub, Real.cos_add]; ring
          have hsign : Real.sin (s i * θstar) * Real.sin (k i / 2) =
              Real.sin θstar * Real.sin (|k i| / 2) := by
            dsimp [s]
            split_ifs with hki
            · rw [one_mul, abs_of_nonneg hki]
            · push_neg at hki
              rw [abs_of_neg hki, neg_mul, one_mul, Real.sin_neg, neg_div, Real.sin_neg]
              ring
          linarith
        have hterm_nn : ∀ i : Fin d, 0 ≤ 4 * Real.sin θstar * Real.sin (|k i| / 2) := by
          intro i
          have hhalf_le : |k i| / 2 ≤ Real.pi / 2 := by linarith [hk_box i]
          have hsin_nn : 0 ≤ Real.sin (|k i| / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
          positivity
        have hterm_pos : 0 < 4 * Real.sin θstar * Real.sin (|k i₀| / 2) := by
          have hpos_i0 : 0 < |k i₀| / 2 := by positivity
          have hlt_pi : |k i₀| / 2 < Real.pi := by linarith [hk_box i₀, Real.pi_pos]
          have hsin_i0 : 0 < Real.sin (|k i₀| / 2) := Real.sin_pos_of_pos_of_lt_pi hpos_i0 hlt_pi
          positivity
        have hsum_pos : 0 < ∑ i : Fin d, 4 * Real.sin θstar * Real.sin (|k i| / 2) :=
          lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))
        linarith
      have hopen_g : IsOpen {θ : ℝ | μ < g θ} := isOpen_lt continuous_const hg_cont
      rcases Metric.isOpen_iff.mp hopen_g θstar hg_gt with ⟨δ, hδ, hball_g⟩
      let θ₀ := max (θstar / 2) (θstar - δ / 2)
      have hθ₀_mem : θ₀ ∈ Set.Ico 0 θstar := ⟨le_trans (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
      have hdist_g : dist θ₀ θstar < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith [hθ₀_mem.2])]
        have : θstar - δ / 2 ≤ θ₀ := le_max_right _ _
        linarith
      exact ⟨path θ₀, hlt_before θ₀ hθ₀_mem, hball_g hdist_g⟩

private lemma latW_pos_of_ne_zero {d : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 4 * (d : ℝ))
    {k : Fin d → ℝ} (hk_box : ∀ i, |k i| ≤ Real.pi) (hk_ne : k ≠ 0) :
    0 < latW μ k := by
  rcases exists_crossing_of_ne_zero hμ0 hμ1 hk_box hk_ne with ⟨p₀, hp1, hp2⟩
  rw [latW_periodic_shift μ k p₀]
  have hv_pos : 0 < latWIntegrand μ k p₀ := by
    dsimp [latWIntegrand]
    rw [if_pos ⟨hp1, hp2⟩]
    have h1 : 0 < μ - latSymbol p₀ := sub_pos.mpr hp1
    have h2 : 0 < latSymbol (p₀ + k) - μ := sub_pos.mpr hp2
    have h3 : 0 < latSymbol (p₀ + k) - latSymbol p₀ := by linarith
    positivity
  have hcont : Continuous (fun p => latWIntegrand μ k (p + p₀)) :=
    (continuous_latWIntegrand_right μ k).comp (continuous_id.add continuous_const)
  have hopen : IsOpen {p : Fin d → ℝ | latWIntegrand μ k p₀ / 2 < latWIntegrand μ k (p + p₀)} :=
    isOpen_lt continuous_const hcont
  have h0_mem : (0 : Fin d → ℝ) ∈
      {p : Fin d → ℝ | latWIntegrand μ k p₀ / 2 < latWIntegrand μ k (p + p₀)} := by
    simp only [Set.mem_setOf_eq, zero_add]
    linarith
  rcases Metric.isOpen_iff.mp hopen 0 h0_mem with ⟨δ, hδ, hball⟩
  let r := min (δ / 2) (Real.pi / 2)
  have hr : 0 < r := lt_min (by linarith) (by positivity)
  let B : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (-r) r)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hB_sub : B ⊆ TorusBox d := by
    intro p hp i _
    have hpi := hp i trivial
    have hr_pi : r ≤ Real.pi / 2 := min_le_right _ _
    exact ⟨by linarith [hpi.1, Real.pi_pos], by linarith [hpi.2, Real.pi_pos]⟩
  have hB_lb : ∀ p ∈ B, latWIntegrand μ k p₀ / 2 ≤ latWIntegrand μ k (p + p₀) := by
    intro p hp
    have hdist : dist p 0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro i
      have hpi := hp i trivial
      have hr_δ : r ≤ δ / 2 := min_le_left _ _
      simp only [Real.dist_eq, Pi.zero_apply, sub_zero, abs_lt]
      exact ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
    exact (hball hdist).le
  have hint_box : IntegrableOn (fun p => latWIntegrand μ k (p + p₀)) (TorusBox d) :=
    integrableOn_of_continuous_torusBox hcont (4 * (d : ℝ))
      (fun p _ => by
        rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k (p + p₀))]
        exact latWIntegrand_le μ k (p + p₀))
  have hB_vol : (volume B).toReal = (2 * r) ^ d := by
    simp only [B, volume_univ_pi_eq, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)]
  have hlb1 : (∫ p in B, latWIntegrand μ k p₀ / 2) ≤ ∫ p in B, latWIntegrand μ k (p + p₀) :=
    MeasureTheory.setIntegral_mono_on
      ((integrableOn_const_torusBox _).mono_set hB_sub) (hint_box.mono_set hB_sub) hB_meas hB_lb
  have hlb2 : (∫ p in B, latWIntegrand μ k (p + p₀)) ≤
      ∫ p in TorusBox d, latWIntegrand μ k (p + p₀) :=
    MeasureTheory.setIntegral_mono_set hint_box
      (Filter.Eventually.of_forall (fun p => latWIntegrand_nonneg μ k (p + p₀))) hB_sub.eventuallyLE
  have hconst_val : (∫ p in B, latWIntegrand μ k p₀ / 2) =
      (2 * r) ^ d * (latWIntegrand μ k p₀ / 2) := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hB_vol]
  have hpos_val : 0 < (2 * r) ^ d * (latWIntegrand μ k p₀ / 2) := by positivity
  linarith

/-- Near-zero quadratic lower bound: there exist `r₀ > 0` and `C_near > 0` such that
`C_near * ‖k‖ ^ 2 ≤ latW μ k` for all `k` with `‖k‖ ≤ r₀`. -/
private lemma exists_near_zero_latW_bound
    {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 4 * (d : ℝ)) :
    ∃ (r₀ C_near : ℝ), 0 < r₀ ∧ 0 < C_near ∧
      ∀ k : Fin d → ℝ, ‖k‖ ≤ r₀ → C_near * ‖k‖ ^ 2 ≤ latW μ k := by
  cases d with
  | zero => omega
  | succ m =>
    have hd_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    let y : ℝ := 1 - μ / (2 * ((m + 1 : ℕ) : ℝ))
    have hy1 : -1 < y := by
      dsimp [y]
      have : μ / (2 * ((m + 1 : ℕ) : ℝ)) < 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    have hy2 : y < 1 := by
      dsimp [y]
      have : 0 < μ / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
      linarith
    let c : ℝ := Real.arccos y
    have hc_pos : 0 < c := Real.arccos_pos.mpr hy2
    have hc_lt_pi : c < Real.pi := Real.arccos_lt_pi.mpr hy1
    have hcos_c : Real.cos c = y := Real.cos_arccos hy1.le hy2.le
    let φ : ℝ → ℝ := fun x => 2 - 2 * Real.cos x
    have hφ_c : φ c = μ / ((m + 1 : ℕ) : ℝ) := by
      dsimp [φ]; rw [hcos_c]; dsimp [y]; field_simp; ring
    have hφ_even : ∀ x, φ (-x) = φ x := fun x => by dsimp [φ]; rw [Real.cos_neg]
    have hφ_deriv : ∀ x, HasDerivAt φ (2 * Real.sin x) x := by
      intro x
      have h1 := (Real.hasDerivAt_cos x).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_const x (2 : ℝ)).sub h1
      convert h2 using 1
      ring
    let δ₀ : ℝ := min c (Real.pi - c) / 2
    have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ₀_le_c2 : δ₀ ≤ c / 2 := by dsimp [δ₀]; linarith [min_le_left c (Real.pi - c)]
    have hδ₀_le_pic2 : δ₀ ≤ (Real.pi - c) / 2 := by dsimp [δ₀]; linarith [min_le_right c (Real.pi - c)]
    have hδ₀_le_pi4 : δ₀ ≤ Real.pi / 4 := by linarith
    have hlo_pos : 0 < c - δ₀ := by linarith
    have hhi_lt_pi : c + δ₀ < Real.pi := by linarith
    let m_s : ℝ := min (Real.sin (c - δ₀)) (Real.sin (c + δ₀))
    have hms_pos : 0 < m_s :=
      lt_min (Real.sin_pos_of_pos_of_lt_pi hlo_pos (by linarith))
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) hhi_lt_pi)
    have hsin_lb : ∀ x ∈ Set.Icc (c - δ₀) (c + δ₀), m_s ≤ Real.sin x := by
      intro x hx
      rcases le_total x (Real.pi / 2) with hle | hge
      · exact le_trans (min_le_left _ _)
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hx.1)
      · have h1 : Real.sin (Real.pi - (c + δ₀)) ≤ Real.sin (Real.pi - x) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [hx.2])
        rw [Real.sin_pi_sub, Real.sin_pi_sub] at h1
        exact le_trans (min_le_right _ _) h1
    have hφ_mvt : ∀ a b : ℝ, a ∈ Set.Icc (c - δ₀) (c + δ₀) → b ∈ Set.Icc (c - δ₀) (c + δ₀) →
        a ≤ b → 2 * m_s * (b - a) ≤ φ b - φ a ∧ φ b - φ a ≤ 2 * (b - a) := by
      intro a b ha hb hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hcont : ContinuousOn φ (Set.Icc a b) :=
          (continuous_const.sub (continuous_const.mul Real.continuous_cos)).continuousOn
        have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (2 * Real.sin x) x := fun x _ => hφ_deriv x
        rcases exists_hasDerivAt_eq_slope φ (fun x => 2 * Real.sin x) hlt hcont hdiff with ⟨ξ, hξ, hslope⟩
        have hξ_mem : ξ ∈ Set.Icc (c - δ₀) (c + δ₀) := ⟨le_trans ha.1 hξ.1.le, le_trans hξ.2.le hb.2⟩
        have hba : 0 < b - a := sub_pos.mpr hlt
        have heq : φ b - φ a = 2 * Real.sin ξ * (b - a) := by
          rw [eq_div_iff hba.ne'] at hslope
          linarith
        rw [heq]
        exact ⟨by nlinarith [hsin_lb ξ hξ_mem], by nlinarith [Real.sin_le_one ξ]⟩
    let δ : ℝ := min (δ₀ / 4) (m_s * δ₀ / (4 * ((m + 1 : ℕ) : ℝ)))
    let r₀ : ℝ := δ₀ / 4
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hr₀_pos : 0 < r₀ := by positivity
    let C_near : ℝ := (2 * δ) ^ m * (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ)))
    have hC_pos : 0 < C_near := by positivity
    refine ⟨r₀, C_near, hr₀_pos, hC_pos, ?_⟩
    intro k hk_norm
    by_cases hk0 : k = 0
    · subst hk0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact latW_nonneg μ 0
    · have hh_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
      set h := ‖k‖
      have hex_i0 : ∃ i₀ : Fin (m + 1), |k i₀| = h := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) => |k i|)
          Finset.univ_nonempty
        refine ⟨i₀, le_antisymm (by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i₀) ?_⟩
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg (k i₀))]
        intro i
        simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      rcases hex_i0 with ⟨i₀, hi₀⟩
      let s : Fin (m + 1) → ℝ := fun i => if 0 ≤ k i then 1 else -1
      have hs_sq : ∀ i, s i * s i = 1 := fun i => by dsimp [s]; split_ifs <;> norm_num
      have hs_abs : ∀ i, |s i| = 1 := fun i => by dsimp [s]; split_ifs <;> norm_num
      have hs_k : ∀ i, s i * k i = |k i| := by
        intro i; dsimp [s]; split_ifs with hki
        · rw [one_mul, abs_of_nonneg hki]
        · push_neg at hki; rw [abs_of_neg hki]; ring
      let p_c : Fin (m + 1) → ℝ := fun i => s i * c
      rw [latW_periodic_shift μ k p_c]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
      have hf_cont : Continuous (fun u => latWIntegrand μ k (u + p_c)) :=
        (continuous_latWIntegrand_right μ k).comp (continuous_id.add continuous_const)
      rw [integral_torusBox_succ_snd i₀ hf_cont (4 * ((m + 1 : ℕ) : ℝ)) (fun u => by
        rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k (u + p_c))]
        exact latWIntegrand_le μ k (u + p_c))]
      let Q : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-δ) δ)
      have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
      have hQ_sub : Q ⊆ TorusBox m := by
        intro u_perp hu j _
        have hj := hu j trivial
        have hδ_lt : δ < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [hδ₀_le_pi4, Real.pi_pos])
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      have hQ_vol : (volume Q).toReal = (2 * δ) ^ m := by
        simp only [Q, volume_univ_pi_eq, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (pow_nonneg (by positivity) m)]
      -- Pointwise lower bound on the inner 1D integral for every `u_perp ∈ Q`
      have hinner_lb : ∀ u_perp ∈ Q,
          (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ))) * h ^ 2 ≤
            ∫ u₀ in Set.Ico (-Real.pi) Real.pi, latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) := by
        intro u_perp hu_perp
        let t_perp : Fin m → ℝ := fun j => s (i₀.succAbove j) * u_perp j
        have ht_perp_abs : ∀ j : Fin m, |t_perp j| ≤ δ := by
          intro j
          dsimp [t_perp]
          rw [abs_mul, hs_abs, one_mul, abs_le]
          exact hu_perp j trivial
        let R : ℝ := ∑ j : Fin m, (φ (c + t_perp j) - φ c)
        have hR_abs : |R| ≤ m_s * δ₀ / 2 := by
          calc |R| ≤ ∑ j : Fin m, |φ (c + t_perp j) - φ c| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin m, (2 * δ) := by
                apply Finset.sum_le_sum; intro j _
                have hδ_le : δ ≤ δ₀ / 4 := min_le_left _ _
                have htj : |t_perp j| ≤ δ₀ := le_trans (ht_perp_abs j) (by linarith)
                have hmem : c + t_perp j ∈ Set.Icc (c - δ₀) (c + δ₀) := by
                  rw [abs_le] at htj; exact ⟨by linarith [htj.1], by linarith [htj.2]⟩
                have hc_mem : c ∈ Set.Icc (c - δ₀) (c + δ₀) := ⟨by linarith, by linarith⟩
                rcases le_total 0 (t_perp j) with hnn | hnp
                · have hm := hφ_mvt c (c + t_perp j) hc_mem hmem (by linarith)
                  have hnn2 : 0 ≤ φ (c + t_perp j) - φ c := by
                    have : 0 ≤ 2 * m_s * (c + t_perp j - c) := mul_nonneg (by positivity) (by linarith)
                    linarith [hm.1]
                  have htj_le : t_perp j ≤ δ := by
                    have := ht_perp_abs j; rw [abs_of_nonneg hnn] at this; exact this
                  rw [abs_of_nonneg hnn2]
                  linarith [hm.2, htj_le]
                · have hm := hφ_mvt (c + t_perp j) c hmem hc_mem (by linarith)
                  have hnp2 : φ (c + t_perp j) - φ c ≤ 0 := by
                    have : 0 ≤ 2 * m_s * (c - (c + t_perp j)) := mul_nonneg (by positivity) (by linarith)
                    linarith [hm.1]
                  have htj_ge : -t_perp j ≤ δ := by
                    have := ht_perp_abs j; rw [abs_of_nonpos hnp] at this; exact this
                  rw [abs_of_nonpos hnp2]
                  linarith [hm.2, htj_ge]
            _ = (m : ℝ) * (2 * δ) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * δ) := by
                have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
                exact mul_le_mul_of_nonneg_right hm1 (by positivity)
            _ ≤ m_s * δ₀ / 2 := by
                have hδ_le2 : δ ≤ m_s * δ₀ / (4 * ((m + 1 : ℕ) : ℝ)) := min_le_right _ _
                have hmul : 2 * ((m + 1 : ℕ) : ℝ) * δ ≤ 2 * ((m + 1 : ℕ) : ℝ) * (m_s * δ₀ / (4 * ((m + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left hδ_le2 (by positivity)
                have hsimp : 2 * ((m + 1 : ℕ) : ℝ) * (m_s * δ₀ / (4 * ((m + 1 : ℕ) : ℝ))) = m_s * δ₀ / 2 := by
                  field_simp; ring
                linarith
        have hlo_val : φ (c - δ₀ / 2) - φ c ≤ -R := by
          have hm := hφ_mvt (c - δ₀ / 2) c ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          rw [abs_le] at hR_abs
          linarith [hm.1, hR_abs.2]
        have hhi_val : -R ≤ φ (c + δ₀ / 2) - φ c := by
          have hm := hφ_mvt c (c + δ₀ / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          rw [abs_le] at hR_abs
          linarith [hm.1, hR_abs.1]
        have hcont_a : ContinuousOn (fun a : ℝ => φ (c + a) - φ c) (Set.Icc (-(δ₀ / 2)) (δ₀ / 2)) :=
          ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.add continuous_id)))).sub continuous_const).continuousOn
        have htarget_mem : -R ∈ Set.Icc (φ (c + -(δ₀ / 2)) - φ c) (φ (c + δ₀ / 2) - φ c) := by
          refine ⟨?_, hhi_val⟩
          have : c + -(δ₀ / 2) = c - δ₀ / 2 := by ring
          rw [this]; exact hlo_val
        rcases intermediate_value_Icc (by linarith : -(δ₀ / 2) ≤ δ₀ / 2) hcont_a htarget_mem with
          ⟨a, ha_mem, ha_eq⟩
        -- Define the 1D interval `I₀` of length `h / 2` inside `Ico (-π) π`
        let I₀ : Set ℝ :=
          if 0 ≤ k i₀ then Set.Icc (a - 3 * h / 4) (a - h / 4)
          else Set.Icc (-a + h / 4) (-a + 3 * h / 4)
        have hI₀_meas : MeasurableSet I₀ := by
          dsimp [I₀]; split_ifs <;> exact measurableSet_Icc
        have hI₀_sub : I₀ ⊆ Set.Ico (-Real.pi) Real.pi := by
          intro u₀ hu₀
          dsimp [I₀] at hu₀
          have hh_le : h ≤ δ₀ / 4 := hk_norm
          split_ifs at hu₀
          · exact ⟨by linarith [hu₀.1, ha_mem.1, hδ₀_le_pi4, Real.pi_pos],
              by linarith [hu₀.2, ha_mem.2, hδ₀_le_pi4, Real.pi_pos]⟩
          · exact ⟨by linarith [hu₀.1, ha_mem.2, hδ₀_le_pi4, Real.pi_pos],
              by linarith [hu₀.2, ha_mem.1, hδ₀_le_pi4, Real.pi_pos]⟩
        have hI₀_vol : (volume I₀).toReal = h / 2 := by
          dsimp [I₀]
          split_ifs
          · rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
          · rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        have hI₀_lb : ∀ u₀ ∈ I₀,
            (m_s ^ 2 / (8 * ((m + 1 : ℕ) : ℝ))) * h ≤
              latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) := by
          intro u₀ hu₀
          set t₀ := s i₀ * u₀
          have ht₀_mem : t₀ ∈ Set.Icc (a - 3 * h / 4) (a - h / 4) := by
            dsimp [t₀, s, I₀] at hu₀ ⊢
            split_ifs at hu₀ ⊢
            · simpa using hu₀
            · exact ⟨by linarith [hu₀.2], by linarith [hu₀.1]⟩
          have hh_le : h ≤ δ₀ / 4 := hk_norm
          have hct₀ : c + t₀ ∈ Set.Icc (c - δ₀) (c + δ₀) :=
            ⟨by linarith [ht₀_mem.1, ha_mem.1], by linarith [ht₀_mem.2, ha_mem.2]⟩
          have hca : c + a ∈ Set.Icc (c - δ₀) (c + δ₀) :=
            ⟨by linarith [ha_mem.1], by linarith [ha_mem.2]⟩
          have hct₀h : c + t₀ + h ∈ Set.Icc (c - δ₀) (c + δ₀) :=
            ⟨by linarith [ht₀_mem.1, ha_mem.1], by linarith [ht₀_mem.2, ha_mem.2]⟩
          have hsym_p : latSymbol (e.symm (u₀, u_perp) + p_c) =
              φ (c + t₀) + ∑ j : Fin m, φ (c + t_perp j) := by
            unfold latSymbol
            rw [Fin.sum_univ_succAbove (fun i => 2 - 2 * Real.cos ((e.symm (u₀, u_perp) + p_c) i)) i₀]
            congr 1
            · have hcoord : (e.symm (u₀, u_perp) + p_c) i₀ = s i₀ * (c + t₀) := by
                simp only [Pi.add_apply, e, piFinSuccAbove_symm_same, p_c, t₀]
                calc u₀ + s i₀ * c = s i₀ * c + (s i₀ * s i₀) * u₀ := by rw [hs_sq]; ring
                  _ = s i₀ * (c + s i₀ * u₀) := by ring
              rw [hcoord]
              change φ (s i₀ * (c + t₀)) = φ (c + t₀)
              dsimp [s]; split_ifs
              · rw [one_mul]
              · rw [neg_mul, one_mul, hφ_even]
            · apply Finset.sum_congr rfl; intro j _
              have hcoord : (e.symm (u₀, u_perp) + p_c) (i₀.succAbove j) =
                  s (i₀.succAbove j) * (c + t_perp j) := by
                simp only [Pi.add_apply, e, piFinSuccAbove_symm_succAbove, p_c, t_perp]
                calc u_perp j + s (i₀.succAbove j) * c
                    = s (i₀.succAbove j) * c + (s (i₀.succAbove j) * s (i₀.succAbove j)) * u_perp j := by
                        rw [hs_sq]; ring
                  _ = s (i₀.succAbove j) * (c + s (i₀.succAbove j) * u_perp j) := by ring
              rw [hcoord]
              change φ (s (i₀.succAbove j) * (c + t_perp j)) = φ (c + t_perp j)
              dsimp [s]; split_ifs
              · rw [one_mul]
              · rw [neg_mul, one_mul, hφ_even]
          have hsym_pk : latSymbol (e.symm (u₀, u_perp) + p_c + k) =
              φ (c + t₀ + h) + ∑ j : Fin m, φ (c + t_perp j + |k (i₀.succAbove j)|) := by
            unfold latSymbol
            rw [Fin.sum_univ_succAbove (fun i => 2 - 2 * Real.cos ((e.symm (u₀, u_perp) + p_c + k) i)) i₀]
            congr 1
            · have hcoord : (e.symm (u₀, u_perp) + p_c + k) i₀ = s i₀ * (c + t₀ + h) := by
                simp only [Pi.add_apply, e, piFinSuccAbove_symm_same, p_c, t₀]
                calc u₀ + s i₀ * c + k i₀
                    = s i₀ * c + (s i₀ * s i₀) * u₀ + (s i₀ * s i₀) * k i₀ := by rw [hs_sq]; ring
                  _ = s i₀ * (c + s i₀ * u₀ + s i₀ * k i₀) := by ring
                  _ = s i₀ * (c + s i₀ * u₀ + h) := by rw [hs_k, hi₀]
              rw [hcoord]
              change φ (s i₀ * (c + t₀ + h)) = φ (c + t₀ + h)
              dsimp [s]; split_ifs
              · rw [one_mul]
              · rw [neg_mul, one_mul, hφ_even]
            · apply Finset.sum_congr rfl; intro j _
              have hcoord : (e.symm (u₀, u_perp) + p_c + k) (i₀.succAbove j) =
                  s (i₀.succAbove j) * (c + t_perp j + |k (i₀.succAbove j)|) := by
                simp only [Pi.add_apply, e, piFinSuccAbove_symm_succAbove, p_c, t_perp]
                calc u_perp j + s (i₀.succAbove j) * c + k (i₀.succAbove j)
                    = s (i₀.succAbove j) * c + (s (i₀.succAbove j) * s (i₀.succAbove j)) * u_perp j +
                        (s (i₀.succAbove j) * s (i₀.succAbove j)) * k (i₀.succAbove j) := by
                        rw [hs_sq]; ring
                  _ = s (i₀.succAbove j) * (c + s (i₀.succAbove j) * u_perp j +
                        s (i₀.succAbove j) * k (i₀.succAbove j)) := by ring
                  _ = s (i₀.succAbove j) * (c + s (i₀.succAbove j) * u_perp j +
                        |k (i₀.succAbove j)|) := by rw [hs_k]
              rw [hcoord]
              change φ (s (i₀.succAbove j) * (c + t_perp j + |k (i₀.succAbove j)|)) =
                φ (c + t_perp j + |k (i₀.succAbove j)|)
              dsimp [s]; split_ifs
              · rw [one_mul]
              · rw [neg_mul, one_mul, hφ_even]
          have hμ_eq : φ (c + a) + ∑ j : Fin m, φ (c + t_perp j) = μ := by
            have hR_def : R = (∑ j : Fin m, φ (c + t_perp j)) - (m : ℝ) * φ c := by
              dsimp [R]
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            have hsum_c : ((m + 1 : ℕ) : ℝ) * φ c = μ := by rw [hφ_c]; field_simp
            push_cast at hsum_c
            linarith [ha_eq, hR_def]
          have ha_lb : (m_s / 2) * h ≤ μ - latSymbol (e.symm (u₀, u_perp) + p_c) := by
            rw [hsym_p, ← hμ_eq]
            have hm := hφ_mvt (c + t₀) (c + a) hct₀ hca (by linarith [ht₀_mem.2])
            have hgap : h / 4 ≤ c + a - (c + t₀) := by linarith [ht₀_mem.2]
            have hmul_gap : m_s / 2 * h ≤ 2 * m_s * (c + a - (c + t₀)) := by
              calc m_s / 2 * h = 2 * m_s * (h / 4) := by ring
                _ ≤ 2 * m_s * (c + a - (c + t₀)) := mul_le_mul_of_nonneg_left hgap (by positivity)
            linarith [hm.1, hmul_gap]
          have hperp_diff : ∀ j : Fin m,
              0 ≤ φ (c + t_perp j + |k (i₀.succAbove j)|) - φ (c + t_perp j) ∧
              φ (c + t_perp j + |k (i₀.succAbove j)|) - φ (c + t_perp j) ≤ 2 * h := by
            intro j
            have hδ_le : δ ≤ δ₀ / 4 := min_le_left _ _
            have htj_abs : |t_perp j| ≤ δ₀ / 4 := le_trans (ht_perp_abs j) hδ_le
            have hkj_le : |k (i₀.succAbove j)| ≤ h := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm k (i₀.succAbove j)
            rw [abs_le] at htj_abs
            have hm := hφ_mvt (c + t_perp j) (c + t_perp j + |k (i₀.succAbove j)|)
              ⟨by linarith [htj_abs.1], by linarith [htj_abs.2]⟩
              ⟨by linarith [htj_abs.1, abs_nonneg (k (i₀.succAbove j))],
               by linarith [htj_abs.2, hkj_le, hh_le]⟩
              (by linarith [abs_nonneg (k (i₀.succAbove j))])
            have hnn_j : 0 ≤ 2 * m_s * (c + t_perp j + |k (i₀.succAbove j)| - (c + t_perp j)) :=
              mul_nonneg (by positivity) (by linarith [abs_nonneg (k (i₀.succAbove j))])
            exact ⟨by linarith [hm.1, hnn_j], by linarith [hm.2, hkj_le]⟩
          have hb_lb : (m_s / 2) * h ≤ latSymbol (e.symm (u₀, u_perp) + p_c + k) - μ := by
            rw [hsym_pk, ← hμ_eq]
            have hm := hφ_mvt (c + a) (c + t₀ + h) hca hct₀h (by linarith [ht₀_mem.1])
            have hgap : h / 4 ≤ c + t₀ + h - (c + a) := by linarith [ht₀_mem.1]
            have hmul_gap : m_s / 2 * h ≤ 2 * m_s * (c + t₀ + h - (c + a)) := by
              calc m_s / 2 * h = 2 * m_s * (h / 4) := by ring
                _ ≤ 2 * m_s * (c + t₀ + h - (c + a)) := mul_le_mul_of_nonneg_left hgap (by positivity)
            have hsum_nn : 0 ≤ ∑ j : Fin m, (φ (c + t_perp j + |k (i₀.succAbove j)|) - φ (c + t_perp j)) :=
              Finset.sum_nonneg (fun j _ => (hperp_diff j).1)
            rw [Finset.sum_sub_distrib] at hsum_nn
            linarith [hm.1, hmul_gap, hsum_nn]
          have hdenom_ub : latSymbol (e.symm (u₀, u_perp) + p_c + k) -
              latSymbol (e.symm (u₀, u_perp) + p_c) ≤ 2 * ((m + 1 : ℕ) : ℝ) * h := by
            rw [hsym_pk, hsym_p]
            have hm0 := hφ_mvt (c + t₀) (c + t₀ + h) hct₀ hct₀h (by linarith)
            have hsum_le : ∑ j : Fin m, (φ (c + t_perp j + |k (i₀.succAbove j)|) - φ (c + t_perp j)) ≤
                (m : ℝ) * (2 * h) := by
              calc ∑ j : Fin m, (φ (c + t_perp j + |k (i₀.succAbove j)|) - φ (c + t_perp j))
                  ≤ ∑ _j : Fin m, (2 * h) := Finset.sum_le_sum (fun j _ => (hperp_diff j).2)
                _ = (m : ℝ) * (2 * h) := by simp [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_sub_distrib] at hsum_le
            push_cast
            linarith [hm0.2]
          dsimp [latWIntegrand]
          have hmsh_pos : 0 < m_s / 2 * h := by positivity
          have hcond : latSymbol (e.symm (u₀, u_perp) + p_c) < μ ∧
              μ < latSymbol (e.symm (u₀, u_perp) + p_c + k) :=
            ⟨by linarith [ha_lb, hmsh_pos], by linarith [hb_lb, hmsh_pos]⟩
          rw [if_pos hcond]
          have hnum_lb : (m_s / 2 * h) * (m_s / 2 * h) ≤
              (μ - latSymbol (e.symm (u₀, u_perp) + p_c)) *
              (latSymbol (e.symm (u₀, u_perp) + p_c + k) - μ) :=
            mul_le_mul ha_lb hb_lb (by positivity) (by linarith [ha_lb, hmsh_pos])
          have hden_pos : 0 < latSymbol (e.symm (u₀, u_perp) + p_c + k) -
              latSymbol (e.symm (u₀, u_perp) + p_c) := by linarith [hcond.1, hcond.2]
          calc (m_s ^ 2 / (8 * ((m + 1 : ℕ) : ℝ))) * h
              = (m_s / 2 * h) * (m_s / 2 * h) / (2 * ((m + 1 : ℕ) : ℝ) * h) := by
                  field_simp; ring
            _ ≤ (μ - latSymbol (e.symm (u₀, u_perp) + p_c)) *
                (latSymbol (e.symm (u₀, u_perp) + p_c + k) - μ) /
                (latSymbol (e.symm (u₀, u_perp) + p_c + k) -
                  latSymbol (e.symm (u₀, u_perp) + p_c)) :=
                div_le_div₀ (mul_nonneg (by linarith [ha_lb, hmsh_pos]) (by linarith [hb_lb, hmsh_pos]))
                  hnum_lb hden_pos hdenom_ub
        have hint_u₀ : IntegrableOn
            (fun u₀ : ℝ => latWIntegrand μ k (e.symm (u₀, u_perp) + p_c))
            (Set.Ico (-Real.pi) Real.pi) := by
          have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) :=
            ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
          refine Integrable.mono' (integrable_const (4 * ((m + 1 : ℕ) : ℝ)))
            (hf_cont.measurable.comp (e.symm.measurable.comp
              (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
          exact Filter.Eventually.of_forall (fun u₀ => by
            rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k _)]
            exact latWIntegrand_le μ k _)
        have : Fact (volume I₀ < ⊤) :=
          ⟨lt_of_le_of_lt (measure_mono hI₀_sub) (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)⟩
        have hstep1 : (∫ _u₀ in I₀, (m_s ^ 2 / (8 * ((m + 1 : ℕ) : ℝ))) * h) ≤
            ∫ u₀ in I₀, latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) :=
          MeasureTheory.setIntegral_mono_on (integrable_const _)
            (hint_u₀.mono_set hI₀_sub) hI₀_meas hI₀_lb
        have hstep2 : (∫ u₀ in I₀, latWIntegrand μ k (e.symm (u₀, u_perp) + p_c)) ≤
            ∫ u₀ in Set.Ico (-Real.pi) Real.pi, latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) :=
          MeasureTheory.setIntegral_mono_set hint_u₀
            (Filter.Eventually.of_forall (fun u₀ => latWIntegrand_nonneg μ k _)) hI₀_sub.eventuallyLE
        have hval : (∫ _u₀ in I₀, (m_s ^ 2 / (8 * ((m + 1 : ℕ) : ℝ))) * h) =
            (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ))) * h ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hI₀_vol]
          ring
        linarith
      -- Integrate the 1D lower bound over `u_perp ∈ Q ⊆ TorusBox m`
      have hint_outer : IntegrableOn
          (fun u_perp : Fin m → ℝ =>
            ∫ u₀ in Set.Ico (-Real.pi) Real.pi, latWIntegrand μ k (e.symm (u₀, u_perp) + p_c))
          (TorusBox m) := by
        have : Fact (volume (Set.Ico (-Real.pi) Real.pi) < ⊤) :=
          ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
        have : Fact (volume (TorusBox m) < ⊤) := ⟨volume_torusBox_lt_top m⟩
        have hint_prod : Integrable (fun x : ℝ × (Fin m → ℝ) => latWIntegrand μ k (e.symm x + p_c))
            ((volume.restrict (Set.Ico (-Real.pi) Real.pi)).prod (volume.restrict (TorusBox m))) :=
          Integrable.mono' (integrable_const (4 * ((m + 1 : ℕ) : ℝ)))
            (hf_cont.measurable.comp e.symm.measurable).aestronglyMeasurable
            (Filter.Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (latWIntegrand_nonneg μ k _)]
              exact latWIntegrand_le μ k _)
        exact hint_prod.integral_prod_right
      have houter1 : (∫ _u_perp in Q, (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ))) * h ^ 2) ≤
          ∫ u_perp in Q, ∫ u₀ in Set.Ico (-Real.pi) Real.pi,
            latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) :=
        MeasureTheory.setIntegral_mono_on
          ((integrableOn_const_torusBox _).mono_set hQ_sub)
          (hint_outer.mono_set hQ_sub) hQ_meas hinner_lb
      have houter2 : (∫ u_perp in Q, ∫ u₀ in Set.Ico (-Real.pi) Real.pi,
            latWIntegrand μ k (e.symm (u₀, u_perp) + p_c)) ≤
          ∫ u_perp in TorusBox m, ∫ u₀ in Set.Ico (-Real.pi) Real.pi,
            latWIntegrand μ k (e.symm (u₀, u_perp) + p_c) :=
        MeasureTheory.setIntegral_mono_set hint_outer
          (Filter.Eventually.of_forall fun u_perp =>
            MeasureTheory.setIntegral_nonneg measurableSet_Ico
              (fun u₀ _ => latWIntegrand_nonneg μ k _))
          hQ_sub.eventuallyLE
      have houter_val : (∫ _u_perp in Q, (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ))) * h ^ 2) =
          C_near * h ^ 2 := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hQ_vol]
        change (2 * δ) ^ m * (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ)) * h ^ 2) =
          ((2 * δ) ^ m * (m_s ^ 2 / (16 * ((m + 1 : ℕ) : ℝ)))) * h ^ 2
        ring
      linarith

/-- Positivity of `α(ρ) > 0` such that `α * ε(k) ≤ (2π)^{-d} W_μ(k)` on `TorusBox d`. -/
private lemma exists_alpha_pos_le_latW
    {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 4 * (d : ℝ)) :
    ∃ α : ℝ, 0 < α ∧ ∀ k ∈ TorusBox d,
      α * latSymbol k ≤ (2 * Real.pi) ^ (-(d : ℝ)) * latW μ k := by
  rcases exists_near_zero_latW_bound hd hμ0 hμ1 with ⟨r₀, C_near, hr₀_pos, hC_pos, hnear⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let K_far : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi) ∩ {k : Fin d → ℝ | r₀ ≤ ‖k‖}
  have hK_compact : IsCompact K_far :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
      (isClosed_le continuous_const continuous_norm)
  let α_near : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (C_near / (d : ℝ))
  have hα_near_pos : 0 < α_near := by positivity
  by_cases hK_ne : K_far.Nonempty
  · obtain ⟨k_min, hk_min_mem, hk_min⟩ :=
      hK_compact.exists_isMinOn hK_ne (continuous_latW μ).continuousOn
    have hk_min_box : ∀ i, |k_min i| ≤ Real.pi := fun i =>
      abs_le.mpr (hk_min_mem.1 i trivial)
    have hk_min_ne : k_min ≠ 0 := by
      intro h0
      have hle : r₀ ≤ ‖k_min‖ := hk_min_mem.2
      rw [h0, norm_zero] at hle
      linarith
    have hm_pos : 0 < latW μ k_min := latW_pos_of_ne_zero hμ0 hμ1 hk_min_box hk_min_ne
    let α_far : ℝ := (2 * Real.pi) ^ (-(d : ℝ)) * (latW μ k_min / (4 * (d : ℝ)))
    have hα_far_pos : 0 < α_far := by positivity
    refine ⟨min α_near α_far, lt_min hα_near_pos hα_far_pos, ?_⟩
    intro k hk
    by_cases hsmall : ‖k‖ ≤ r₀
    · calc min α_near α_far * latSymbol k
          ≤ α_near * latSymbol k :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (latSymbol_nonneg k)
        _ ≤ α_near * ((d : ℝ) * ‖k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (latSymbol_le_mul_norm_sq k) hα_near_pos.le
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * (C_near * ‖k‖ ^ 2) := by
            dsimp [α_near]; field_simp
        _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * latW μ k :=
            mul_le_mul_of_nonneg_left (hnear k hsmall) (Real.rpow_nonneg (by positivity) _)
    · push_neg at hsmall
      have hk_far : k ∈ K_far :=
        ⟨fun i _ => ⟨(hk i trivial).1, (hk i trivial).2.le⟩, hsmall.le⟩
      have hW_ge : latW μ k_min ≤ latW μ k := hk_min hk_far
      calc min α_near α_far * latSymbol k
          ≤ α_far * latSymbol k :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (latSymbol_nonneg k)
        _ ≤ α_far * (4 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (latSymbol_le k) hα_far_pos.le
        _ = (2 * Real.pi) ^ (-(d : ℝ)) * latW μ k_min := by
            dsimp [α_far]; field_simp
        _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * latW μ k :=
            mul_le_mul_of_nonneg_left hW_ge (Real.rpow_nonneg (by positivity) _)
  · refine ⟨α_near, hα_near_pos, ?_⟩
    intro k hk
    have hsmall : ‖k‖ ≤ r₀ := by
      by_contra hgt
      push_neg at hgt
      exact hK_ne ⟨k, ⟨fun i _ => ⟨(hk i trivial).1, (hk i trivial).2.le⟩, hgt.le⟩⟩
    calc α_near * latSymbol k
        ≤ α_near * ((d : ℝ) * ‖k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (latSymbol_le_mul_norm_sq k) hα_near_pos.le
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * (C_near * ‖k‖ ^ 2) := by
          dsimp [α_near]; field_simp
      _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * latW μ k :=
          mul_le_mul_of_nonneg_left (hnear k hsmall) (Real.rpow_nonneg (by positivity) _)

/-- **Theorem 1.8 (Freericks–Lieb–Ueltschi, eq. (1.10))** — 100% unconditional. -/
theorem thm_1_8_lattice_proof
    (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (μ α : ℝ),
      fermiVol d μ = (2 * Real.pi) ^ d * ρ ∧
      0 < α ∧
      ∀ (Ω : Finset (Lat d)) (N : ℕ),
        1 ≤ N → N < Ω.card → (N : ℝ) = ρ * (Ω.card : ℝ) →
        (Ω.card : ℝ) * fermiEnergy d μ + α * ((edgeBdry Ω).card : ℝ) ≤
          (∑ j : Fin (Fintype.card Ω) with j.1 < N, latEigs Ω j) := by
  rcases exists_fermi_level d hd hρ0 hρ1 with ⟨μ, hμ0, hμ1, hμ_vol⟩
  rcases exists_alpha_pos_le_latW hd hμ0 hμ1 with ⟨α, hα_pos, hα_le⟩
  refine ⟨μ, α, hμ_vol, hα_pos, ?_⟩
  intro Ω N hN1 hN2 hNρ
  have hprop := lattice_prop_2_1 hd hμ_vol Ω N hN1 hN2 hNρ
  have hbond := lattice_bond_identity Ω
  have hint1 := integrableOn_norm_sq_latHatInd_mul_latSymbol Ω
  have hint2 := integrableOn_norm_sq_latHatInd_mul_latW μ Ω
  have hint_bound :
      α * ((2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latSymbol k) ≤
      (2 * Real.pi) ^ (-(2 * (d : ℝ))) *
        ∫ k in TorusBox d, ‖latHatInd Ω k‖ ^ 2 * latW μ k := by
    have hpow_split : (2 * Real.pi) ^ (-(2 * (d : ℝ))) =
        (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add (by positivity)]
      ring_nf
    rw [hpow_split, ← mul_left_comm ((2 * Real.pi) ^ (-(d : ℝ))) α, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_mono_on (hint1.const_mul α)
      (hint2.const_mul ((2 * Real.pi) ^ (-(d : ℝ)))) (measurableSet_torusBox d)
    intro k hk
    calc α * (‖latHatInd Ω k‖ ^ 2 * latSymbol k)
        = ‖latHatInd Ω k‖ ^ 2 * (α * latSymbol k) := by ring
      _ ≤ ‖latHatInd Ω k‖ ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * latW μ k) := by
          apply mul_le_mul_of_nonneg_left (hα_le k hk) (sq_nonneg _)
      _ = (2 * Real.pi) ^ (-(d : ℝ)) * (‖latHatInd Ω k‖ ^ 2 * latW μ k) := by ring
  rw [hbond] at hint_bound
  linarith

end PolyaSums

end
