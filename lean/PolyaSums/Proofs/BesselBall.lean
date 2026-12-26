-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.NeumannAndTail
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemmas 5.1 and 5.2: Modified Bessel Product Bound and Resolvent Form on the Ball

Proves:
- **Lemma 5.2**: For all `ν ≥ 0` and `z > 0`,
  `I_ν(z) K_ν(z) ≥ 1 / (2 √(z² + (ν + 1/2)²))`
  from the Riccati ODEs for `r = I_{ν+1}/I_ν` and `s = K_{ν+1}/K_ν` in `ModifiedBesselData`.
- **Lemma 5.1**: For every `d ≥ 2`, finite-volume open set `O ⊂ ℝ^d`, and `m > 0`, with `z = m R_O`:
  `⟨1_O, (1 - m^{-2} Δ)^{-1} 1_O⟩ ≤ ⟨1_{O^*}, (1 - m^{-2} Δ)^{-1} 1_{O^*}⟩`
  `= |O| (1 - d I_{d/2}(z) K_{d/2}(z)) ≤ |O| (1 - d / √(4 z² + (d + 1)²))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

/-! ### Private helpers for Lemma 5.2 -/

private def rFun (B : ModifiedBesselData) (ν z : ℝ) : ℝ :=
  B.besselI (ν + 1) z / B.besselI ν z

private def sFun (B : ModifiedBesselData) (ν z : ℝ) : ℝ :=
  B.besselK (ν + 1) z / B.besselK ν z

private def r0Fun (ν z : ℝ) : ℝ :=
  (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2)) / z

private def s0Fun (ν z : ℝ) : ℝ :=
  (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) / z

private lemma hasDerivAt_rFun (B : ModifiedBesselData) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    HasDerivAt (rFun B ν)
      (1 - (2 * (ν + 1 / 2) / z) * rFun B ν z - (rFun B ν z) ^ 2) z := by
  have hI_pos : 0 < B.besselI ν z := B.besselI_pos ν z hν hz
  have hI_ne : B.besselI ν z ≠ 0 := ne_of_gt hI_pos
  have hd1 := B.hasDerivAt_besselI_succ ν z hν hz
  have hd0 := B.hasDerivAt_besselI ν z hν hz
  have hdiv : HasDerivAt (fun t => B.besselI (ν + 1) t / B.besselI ν t)
      (((B.besselI ν z - ((ν + 1) / z) * B.besselI (ν + 1) z) * B.besselI ν z -
        B.besselI (ν + 1) z * (B.besselI (ν + 1) z + (ν / z) * B.besselI ν z)) /
        (B.besselI ν z) ^ 2) z :=
    hd1.div hd0 hI_ne
  have heq : 1 - (2 * (ν + 1 / 2) / z) * rFun B ν z - (rFun B ν z) ^ 2 =
      (((B.besselI ν z - ((ν + 1) / z) * B.besselI (ν + 1) z) * B.besselI ν z -
        B.besselI (ν + 1) z * (B.besselI (ν + 1) z + (ν / z) * B.besselI ν z)) /
        (B.besselI ν z) ^ 2) := by
    unfold rFun
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp [hI_ne, hz_ne]
    ring
  rw [heq]
  exact hdiv

private lemma hasDerivAt_sFun (B : ModifiedBesselData) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    HasDerivAt (sFun B ν)
      ((sFun B ν z) ^ 2 - (2 * (ν + 1 / 2) / z) * sFun B ν z - 1) z := by
  have hK_pos : 0 < B.besselK ν z := B.besselK_pos ν z hν hz
  have hK_ne : B.besselK ν z ≠ 0 := ne_of_gt hK_pos
  have hd1 := B.hasDerivAt_besselK_succ ν z hν hz
  have hd0 := B.hasDerivAt_besselK ν z hν hz
  have hdiv : HasDerivAt (fun t => B.besselK (ν + 1) t / B.besselK ν t)
      (((-B.besselK ν z - ((ν + 1) / z) * B.besselK (ν + 1) z) * B.besselK ν z -
        B.besselK (ν + 1) z * (-B.besselK (ν + 1) z + (ν / z) * B.besselK ν z)) /
        (B.besselK ν z) ^ 2) z :=
    hd1.div hd0 hK_ne
  have heq : (sFun B ν z) ^ 2 - (2 * (ν + 1 / 2) / z) * sFun B ν z - 1 =
      (((-B.besselK ν z - ((ν + 1) / z) * B.besselK (ν + 1) z) * B.besselK ν z -
        B.besselK (ν + 1) z * (-B.besselK (ν + 1) z + (ν / z) * B.besselK ν z)) /
        (B.besselK ν z) ^ 2) := by
    unfold sFun
    have hz_ne : z ≠ 0 := ne_of_gt hz
    field_simp [hK_ne, hz_ne]
    ring
  rw [heq]
  exact hdiv

private lemma r0Fun_riccati {ν z : ℝ} (hz : 0 < z) :
    1 - (2 * (ν + 1 / 2) / z) * r0Fun ν z - (r0Fun ν z) ^ 2 = 0 := by
  unfold r0Fun
  set a : ℝ := ν + 1 / 2 with ha_def
  set s : ℝ := Real.sqrt (z ^ 2 + a ^ 2)
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hsq : s ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  change 1 - (2 * a / z) * ((s - a) / z) - ((s - a) / z) ^ 2 = 0
  have hnum : z ^ 2 - 2 * a * (s - a) - (s - a) ^ 2 = 0 := by
    nlinarith [hsq]
  have : 1 - (2 * a / z) * ((s - a) / z) - ((s - a) / z) ^ 2 =
      (z ^ 2 - 2 * a * (s - a) - (s - a) ^ 2) / z ^ 2 := by
    field_simp [hz_ne]
  rw [this, hnum, zero_div]

private lemma s0Fun_riccati {ν z : ℝ} (hz : 0 < z) :
    (s0Fun ν z) ^ 2 - (2 * (ν + 1 / 2) / z) * s0Fun ν z - 1 = 0 := by
  unfold s0Fun
  set a : ℝ := ν + 1 / 2 with ha_def
  set s : ℝ := Real.sqrt (z ^ 2 + a ^ 2)
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hsq : s ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  change ((s + a) / z) ^ 2 - (2 * a / z) * ((s + a) / z) - 1 = 0
  have hnum : (s + a) ^ 2 - 2 * a * (s + a) - z ^ 2 = 0 := by
    nlinarith [hsq]
  have : ((s + a) / z) ^ 2 - (2 * a / z) * ((s + a) / z) - 1 =
      ((s + a) ^ 2 - 2 * a * (s + a) - z ^ 2) / z ^ 2 := by
    field_simp [hz_ne]
  rw [this, hnum, zero_div]

private lemma hasDerivAt_r0Fun {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    HasDerivAt (r0Fun ν)
      ((ν + 1 / 2) * (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2)) /
        (z ^ 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2))) z := by
  have ha : 0 < ν + 1 / 2 := by linarith
  set a : ℝ := ν + 1 / 2 with ha_def
  have hrad : 0 < z ^ 2 + a ^ 2 := by positivity
  set s : ℝ := Real.sqrt (z ^ 2 + a ^ 2)
  have hsqrt_pos : 0 < s := Real.sqrt_pos.mpr hrad
  have hsqrt_ne : s ≠ 0 := ne_of_gt hsqrt_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hd_inner : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (a ^ 2)
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2))
      ((2 * z) / (2 * s)) z :=
    HasDerivAt.sqrt hd_inner (ne_of_gt hrad)
  have hd_num : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2) - a)
      ((2 * z) / (2 * s)) z :=
    hd_sqrt.sub_const a
  have hd_div : HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + a ^ 2) - a) / t)
      (((2 * z / (2 * s)) * z - (s - a) * 1) / z ^ 2) z :=
    hd_num.div (hasDerivAt_id z) hz_ne
  have hsq : s ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (le_of_lt hrad)
  have heq : a * (s - a) / (z ^ 2 * s) = (((2 * z / (2 * s)) * z - (s - a) * 1) / z ^ 2) := by
    field_simp [hz_ne, hsqrt_ne]
    nlinarith [hsq]
  change HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + a ^ 2) - a) / t)
    (a * (s - a) / (z ^ 2 * s)) z
  rw [heq]
  exact hd_div

private lemma hasDerivAt_s0Fun {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    HasDerivAt (s0Fun ν)
      (-(ν + 1 / 2) * (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
        (z ^ 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2))) z := by
  have ha : 0 < ν + 1 / 2 := by linarith
  set a : ℝ := ν + 1 / 2 with ha_def
  have hrad : 0 < z ^ 2 + a ^ 2 := by positivity
  set s : ℝ := Real.sqrt (z ^ 2 + a ^ 2)
  have hsqrt_pos : 0 < s := Real.sqrt_pos.mpr hrad
  have hsqrt_ne : s ≠ 0 := ne_of_gt hsqrt_pos
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hd_inner : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (a ^ 2)
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2))
      ((2 * z) / (2 * s)) z :=
    HasDerivAt.sqrt hd_inner (ne_of_gt hrad)
  have hd_num : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + a ^ 2) + a)
      ((2 * z) / (2 * s)) z :=
    hd_sqrt.add_const a
  have hd_div : HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + a ^ 2) + a) / t)
      (((2 * z / (2 * s)) * z - (s + a) * 1) / z ^ 2) z :=
    hd_num.div (hasDerivAt_id z) hz_ne
  have hsq : s ^ 2 = z ^ 2 + a ^ 2 := Real.sq_sqrt (le_of_lt hrad)
  have heq : -a * (s + a) / (z ^ 2 * s) = (((2 * z / (2 * s)) * z - (s + a) * 1) / z ^ 2) := by
    field_simp [hz_ne, hsqrt_ne]
    nlinarith [hsq]
  change HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + a ^ 2) + a) / t)
    (-a * (s + a) / (z ^ 2 * s)) z
  rw [heq]
  exact hd_div

private lemma deriv_r0Fun_pos {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    0 < (ν + 1 / 2) * (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2)) /
      (z ^ 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2)) := by
  have ha : 0 < ν + 1 / 2 := by linarith
  set a := ν + 1 / 2
  have hrad : a ^ 2 < z ^ 2 + a ^ 2 := by nlinarith
  have hlt : a < Real.sqrt (z ^ 2 + a ^ 2) := by
    have h1 : Real.sqrt (a ^ 2) < Real.sqrt (z ^ 2 + a ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hrad
    rwa [Real.sqrt_sq (le_of_lt ha)] at h1
  have hsub : 0 < Real.sqrt (z ^ 2 + a ^ 2) - a := sub_pos.mpr hlt
  have hsqrt_pos : 0 < Real.sqrt (z ^ 2 + a ^ 2) := lt_trans ha hlt
  positivity

private lemma deriv_s0Fun_neg {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    -(ν + 1 / 2) * (Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
      (z ^ 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2)) < 0 := by
  have ha : 0 < ν + 1 / 2 := by linarith
  set a := ν + 1 / 2
  have hrad : 0 < z ^ 2 + a ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (z ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hrad
  have hnum : -a * (Real.sqrt (z ^ 2 + a ^ 2) + a) < 0 := by nlinarith
  have hden : 0 < z ^ 2 * Real.sqrt (z ^ 2 + a ^ 2) := by positivity
  exact div_neg_of_neg_of_pos hnum hden

private lemma rFun_lt_r0Fun_near_zero (B : ModifiedBesselData) {ν : ℝ} (hν : 0 ≤ ν) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, rFun B ν t < r0Fun ν t := by
  have ha : 0 < ν + 1 / 2 := by linarith
  set a := ν + 1 / 2 with ha_def
  have hlim1 : Tendsto (fun t : ℝ => rFun B ν t / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * ν + 2))) := by
    have h := B.ratioI_small ν hν
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold rFun
    rw [div_div, mul_comm (B.besselI ν t) t]
  have hcont : Continuous (fun t : ℝ => 1 / (Real.sqrt (t ^ 2 + a ^ 2) + a)) := by
    refine continuous_const.div ?_ (fun t => ?_)
    · exact ((continuous_pow 2).add continuous_const).sqrt.add continuous_const
    · have : 0 ≤ Real.sqrt (t ^ 2 + a ^ 2) := Real.sqrt_nonneg _
      linarith
  have hlim2_val : 1 / (Real.sqrt ((0 : ℝ) ^ 2 + a ^ 2) + a) = 1 / (2 * ν + 1) := by
    have h0 : (0 : ℝ) ^ 2 + a ^ 2 = a ^ 2 := by ring
    rw [h0, Real.sqrt_sq (le_of_lt ha)]
    have : a + a = 2 * ν + 1 := by rw [ha_def]; ring
    rw [this]
  have hlim2 : Tendsto (fun t : ℝ => r0Fun ν t / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * ν + 1))) := by
    have hc : Tendsto (fun t : ℝ => 1 / (Real.sqrt (t ^ 2 + a ^ 2) + a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * ν + 1))) := by
      rw [← hlim2_val]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    unfold r0Fun
    rw [← ha_def]
    set s := Real.sqrt (t ^ 2 + a ^ 2)
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hpos : 0 < s + a := by
      have : 0 ≤ s := Real.sqrt_nonneg _
      linarith
    have hsq : s ^ 2 = t ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [ht_ne, ne_of_gt hpos]
    nlinarith [hsq]
  have hlt_lim : 1 / (2 * ν + 2) < 1 / (2 * ν + 1) := by
    apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), rFun B ν t / t < r0Fun ν t / t :=
    Tendsto.eventually_lt hlim1 hlim2 hlt_lim
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hdiv_lt := hδ hdist ht.1
  exact (div_lt_div_iff_of_pos_right ht.1).mp hdiv_lt

private lemma rFun_le_r0Fun (B : ModifiedBesselData) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    rFun B ν z ≤ r0Fun ν z := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := rFun_lt_r0Fun_near_zero B hν
  set δ' := min (δ / 2) (z / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hz)
  have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hδ'_lt_z : δ' < z := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hz)
  set g : ℝ → ℝ := fun t => rFun B ν t - r0Fun ν t
  have hg_cont : ContinuousOn g (Set.Icc δ' z) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hδ'_pos ht.1
    exact ((hasDerivAt_rFun B hν ht_pos).sub (hasDerivAt_r0Fun hν ht_pos)).continuousAt.continuousWithinAt
  set S := {t ∈ Set.Icc δ' z | 0 ≤ g t}
  have hS_nonempty : S.Nonempty := ⟨z, ⟨le_of_lt hδ'_lt_z, le_refl z⟩, sub_nonneg.mpr (le_of_lt hlt)⟩
  have hS_bdd : BddBelow S := ⟨δ', fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S := by
    have hEq : S = (Subtype.val : Set.Icc δ' z → ℝ) '' ((Set.Icc δ' z).restrict g ⁻¹' Set.Ici 0) := by
      ext t
      constructor
      · rintro ⟨ht_mem, hgt⟩
        exact ⟨⟨t, ht_mem⟩, hgt, rfl⟩
      · rintro ⟨⟨x, hx_mem⟩, hgx, rfl⟩
        exact ⟨hx_mem, hgx⟩
    have hSubClosed : IsClosed ((Set.Icc δ' z).restrict g ⁻¹' Set.Ici 0) :=
      isClosed_Ici.preimage (continuousOn_iff_continuous_restrict.mp hg_cont)
    haveI : CompactSpace (Set.Icc δ' z) := isCompact_iff_compactSpace.mp isCompact_Icc
    rw [hEq]
    exact (hSubClosed.isCompact.image continuous_subtype_val).isClosed
  set z0 := sInf S
  have hz0_mem : z0 ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have hz0_ge : δ' ≤ z0 := hz0_mem.1.1
  have hz0_le : z0 ≤ z := hz0_mem.1.2
  have hg_z0_nonneg : 0 ≤ g z0 := hz0_mem.2
  have hg_δ'_neg : g δ' < 0 := sub_neg.mpr (hδ δ' ⟨hδ'_pos, hδ'_lt_δ⟩)
  have hz0_gt_δ' : δ' < z0 := lt_of_le_of_ne hz0_ge (fun h => by linarith [h ▸ hg_z0_nonneg])
  have hz0_pos : 0 < z0 := lt_trans hδ'_pos hz0_gt_δ'
  have hg_z0_zero : g z0 = 0 := by
    by_contra hne
    have hpos : 0 < g z0 := lt_of_le_of_ne hg_z0_nonneg (Ne.symm hne)
    have hcont_at : ContinuousAt g z0 :=
      ((hasDerivAt_rFun B hν hz0_pos).sub (hasDerivAt_r0Fun hν hz0_pos)).continuousAt
    have hev : ∀ᶠ t in nhds z0, 0 < g t := hcont_at.eventually (lt_mem_nhds hpos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    set t1 := max δ' (z0 - ε / 2)
    have ht1_lt : t1 < z0 := max_lt hz0_gt_δ' (by linarith)
    have ht1_ge : δ' ≤ t1 := le_max_left _ _
    have ht1_le : t1 ≤ z := le_trans (le_of_lt ht1_lt) hz0_le
    have hdist : dist t1 z0 < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
      have : z0 - ε / 2 ≤ t1 := le_max_right _ _
      linarith
    have ht1_mem : t1 ∈ S := ⟨⟨ht1_ge, ht1_le⟩, le_of_lt (hε hdist)⟩
    have : z0 ≤ t1 := csInf_le hS_bdd ht1_mem
    linarith
  have hr_eq : rFun B ν z0 = r0Fun ν z0 := sub_eq_zero.mp hg_z0_zero
  -- Derivative of g at z0
  set d_r0 := (ν + 1 / 2) * (Real.sqrt (z0 ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2)) /
      (z0 ^ 2 * Real.sqrt (z0 ^ 2 + (ν + 1 / 2) ^ 2))
  have hdr : HasDerivAt (rFun B ν) 0 z0 := by
    have h1 := hasDerivAt_rFun B hν hz0_pos
    have h2 : 1 - (2 * (ν + 1 / 2) / z0) * rFun B ν z0 - (rFun B ν z0) ^ 2 = 0 := by
      rw [hr_eq]
      exact r0Fun_riccati hz0_pos
    rwa [h2] at h1
  have hdg : HasDerivAt g (-d_r0) z0 := by
    have hsub := hdr.sub (hasDerivAt_r0Fun hν hz0_pos)
    rw [zero_sub] at hsub
    exact hsub
  have hd_neg : -d_r0 < 0 := neg_neg_of_pos (deriv_r0Fun_pos hν hz0_pos)
  -- Left slope of g at z0 is ≥ 0 since g(t) < 0 for t ∈ [δ', z0) and g(z0) = 0
  have hslope_tendsto : Tendsto (fun t => (g t - g z0) / (t - z0))
      (nhdsWithin z0 (Set.Iio z0)) (nhds (-d_r0)) := by
    have h := hdg.tendsto_slope
    have hsub : nhdsWithin z0 (Set.Iio z0) ≤ nhdsWithin z0 ({z0}ᶜ) :=
      nhdsWithin_mono z0 (fun t (ht : t < z0) => ne_of_lt ht)
    refine (h.mono_left hsub).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field]
  have hev_neg : ∀ᶠ t in nhdsWithin z0 (Set.Iio z0), (g t - g z0) / (t - z0) < 0 :=
    hslope_tendsto.eventually (gt_mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨ε, hε_pos, hε⟩ := hev_neg
  set t1 := max δ' (z0 - ε / 2)
  have ht1_lt : t1 < z0 := max_lt hz0_gt_δ' (by linarith)
  have ht1_ge : δ' ≤ t1 := le_max_left _ _
  have hdist : dist t1 z0 < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
    have : z0 - ε / 2 ≤ t1 := le_max_right _ _
    linarith
  have hslope_lt : (g t1 - g z0) / (t1 - z0) < 0 := hε hdist ht1_lt
  have ht1_not_S : t1 ∉ S := fun hm => not_le_of_gt ht1_lt (csInf_le hS_bdd hm)
  have hg_t1_neg : g t1 < 0 := by
    by_contra hge
    push_neg at hge
    exact ht1_not_S ⟨⟨ht1_ge, le_trans (le_of_lt ht1_lt) hz0_le⟩, hge⟩
  have hslope_pos : 0 < (g t1 - g z0) / (t1 - z0) := by
    rw [hg_z0_zero, sub_zero]
    exact div_pos_of_neg_of_neg hg_t1_neg (sub_neg.mpr ht1_lt)
  linarith

private lemma s0Fun_gt_one {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    1 < s0Fun ν z := by
  unfold s0Fun
  have ha : 0 < ν + 1 / 2 := by linarith
  have hsqrt_gt : z < Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) := by
    have h1 : Real.sqrt (z ^ 2) < Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    rwa [Real.sqrt_sq (le_of_lt hz)] at h1
  rw [one_lt_div hz]
  linarith

private lemma sFun_sub_s0Fun_deriv_pos (B : ModifiedBesselData) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (hgt : s0Fun ν t < sFun B ν t) :
    0 < ((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
      (-(ν + 1 / 2) * (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
        (t ^ 2 * Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2))) := by
  have hric := s0Fun_riccati (ν := ν) ht
  have hs_ric_pos : 0 < (sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1 := by
    have hdiff : ((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
        ((s0Fun ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * s0Fun ν t - 1) =
        (sFun B ν t - s0Fun ν t) * (sFun B ν t + s0Fun ν t - 2 * (ν + 1 / 2) / t) := by
      ring
    have hsum : s0Fun ν t - 2 * (ν + 1 / 2) / t =
        (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2)) / t := by
      unfold s0Fun
      have ht_ne : t ≠ 0 := ne_of_gt ht
      field_simp [ht_ne]
      ring
    have hrad_pos : 0 < Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) - (ν + 1 / 2) := by
      have ha : 0 < ν + 1 / 2 := by linarith
      have h1 : Real.sqrt ((ν + 1 / 2) ^ 2) < Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      rw [Real.sqrt_sq (le_of_lt ha)] at h1
      linarith
    have hs_pos : 0 < sFun B ν t := by
      unfold sFun
      exact div_pos (B.besselK_pos (ν + 1) t (by linarith) ht) (B.besselK_pos ν t hν ht)
    have hfactor2 : 0 < sFun B ν t + s0Fun ν t - 2 * (ν + 1 / 2) / t := by
      have : sFun B ν t + s0Fun ν t - 2 * (ν + 1 / 2) / t =
          sFun B ν t + (s0Fun ν t - 2 * (ν + 1 / 2) / t) := by ring
      rw [this, hsum]
      exact add_pos hs_pos (div_pos hrad_pos ht)
    have hfactor1 : 0 < sFun B ν t - s0Fun ν t := sub_pos.mpr hgt
    rw [hric, sub_zero] at hdiff
    rw [hdiff]
    exact mul_pos hfactor1 hfactor2
  have hd_s0_neg := deriv_s0Fun_neg hν ht
  linarith

private lemma sFun_le_s0Fun (B : ModifiedBesselData) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    sFun B ν z ≤ s0Fun ν z := by
  by_contra hlt
  push_neg at hlt
  set h : ℝ → ℝ := fun t => sFun B ν t - s0Fun ν t
  set ε := h z
  have hε_pos : 0 < ε := sub_pos.mpr hlt
  -- First show that for all Z > z, h Z ≥ ε (in fact h > 0 on [z, Z], hence strictly increasing)
  have h_all_gt : ∀ Z : ℝ, z ≤ Z → ε ≤ h Z := by
    intro Z hZ
    rcases eq_or_lt_of_le hZ with rfl | hZ_gt
    · exact le_refl ε
    · -- First show h t > 0 for all t ∈ [z, Z]
      have hh_cont : ContinuousOn h (Set.Icc z Z) := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hz ht.1
        exact ((hasDerivAt_sFun B hν ht_pos).sub (hasDerivAt_s0Fun hν ht_pos)).continuousAt.continuousWithinAt
      have hh_pos_on : ∀ t ∈ Set.Icc z Z, 0 < h t := by
        by_contra hnot
        push_neg at hnot
        obtain ⟨t_bad, ht_bad_mem, ht_bad_le⟩ := hnot
        set T := {t ∈ Set.Icc z Z | h t ≤ 0}
        have hT_nonempty : T.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_le⟩
        have hT_bdd : BddBelow T := ⟨z, fun t ht => ht.1.1⟩
        have hT_closed : IsClosed T := by
          have hEq : T = (Subtype.val : Set.Icc z Z → ℝ) '' ((Set.Icc z Z).restrict h ⁻¹' Set.Iic 0) := by
            ext t
            constructor
            · rintro ⟨ht_mem, hht⟩
              exact ⟨⟨t, ht_mem⟩, hht, rfl⟩
            · rintro ⟨⟨x, hx_mem⟩, hhx, rfl⟩
              exact ⟨hx_mem, hhx⟩
          have hSubClosed : IsClosed ((Set.Icc z Z).restrict h ⁻¹' Set.Iic 0) :=
            isClosed_Iic.preimage (continuousOn_iff_continuous_restrict.mp hh_cont)
          haveI : CompactSpace (Set.Icc z Z) := isCompact_iff_compactSpace.mp isCompact_Icc
          rw [hEq]
          exact (hSubClosed.isCompact.image continuous_subtype_val).isClosed
        set z1 := sInf T
        have hz1_mem : z1 ∈ T := hT_closed.csInf_mem hT_nonempty hT_bdd
        have hz1_ge : z ≤ z1 := hz1_mem.1.1
        have hz1_le_Z : z1 ≤ Z := hz1_mem.1.2
        have hh_z1_le : h z1 ≤ 0 := hz1_mem.2
        have hz1_gt_z : z < z1 := lt_of_le_of_ne hz1_ge (fun heq => by linarith [heq ▸ hh_z1_le])
        -- For every t ∈ (z, z1), t ∉ T so h t > 0
        have hh_pos_Ioo : ∀ t ∈ Set.Ioo z z1, 0 < h t := by
          intro t ht
          by_contra hle
          push_neg at hle
          have ht_mem : t ∈ T := ⟨⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hz1_le_Z⟩, hle⟩
          exact not_le_of_gt ht.2 (csInf_le hT_bdd ht_mem)
        -- Apply MVT to h on [z, z1]
        have hh_cont_z1 : ContinuousOn h (Set.Icc z z1) :=
          hh_cont.mono (Set.Icc_subset_Icc_right hz1_le_Z)
        have hh_deriv_Ioo : ∀ t ∈ Set.Ioo z z1, HasDerivAt h
            (((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
              (-(ν + 1 / 2) * (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
                (t ^ 2 * Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2)))) t := by
          intro t ht
          have ht_pos : 0 < t := lt_trans hz ht.1
          exact (hasDerivAt_sFun B hν ht_pos).sub (hasDerivAt_s0Fun hν ht_pos)
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h
          (fun t => ((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
            (-(ν + 1 / 2) * (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
              (t ^ 2 * Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2))))
          hz1_gt_z hh_cont_z1 hh_deriv_Ioo
        have hc_pos : 0 < c := lt_trans hz hc_mem.1
        have hc_gt : s0Fun ν c < sFun B ν c := sub_pos.mp (hh_pos_Ioo c hc_mem)
        have hderiv_pos := sFun_sub_s0Fun_deriv_pos B hν hc_pos hc_gt
        rw [hc_eq] at hderiv_pos
        have hslope_neg : (h z1 - h z) / (z1 - z) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hz1_gt_z)
        linarith
      -- Now h > 0 on [z, Z], so by MVT on [z, Z], h Z - h z > 0
      have hh_deriv_Ioo : ∀ t ∈ Set.Ioo z Z, HasDerivAt h
          (((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
            (-(ν + 1 / 2) * (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
              (t ^ 2 * Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2)))) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hz ht.1
        exact (hasDerivAt_sFun B hν ht_pos).sub (hasDerivAt_s0Fun hν ht_pos)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h
        (fun t => ((sFun B ν t) ^ 2 - (2 * (ν + 1 / 2) / t) * sFun B ν t - 1) -
          (-(ν + 1 / 2) * (Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2) + (ν + 1 / 2)) /
            (t ^ 2 * Real.sqrt (t ^ 2 + (ν + 1 / 2) ^ 2))))
        hZ_gt hh_cont hh_deriv_Ioo
      have hc_pos : 0 < c := lt_trans hz hc_mem.1
      have hc_gt : s0Fun ν c < sFun B ν c :=
        sub_pos.mp (hh_pos_on c ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩)
      have hderiv_pos := sFun_sub_s0Fun_deriv_pos B hν hc_pos hc_gt
      rw [hc_eq] at hderiv_pos
      have hdiff_pos : 0 < h Z - h z :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hZ_gt)).mp hderiv_pos
      linarith
  -- From h Z ≥ ε and s0Fun ν Z > 1 for all Z ≥ z, we get sFun B ν Z > 1 + ε, contradicting ratioK_large!
  have hlim := B.ratioK_large ν hν
  have hev : ∀ᶠ Z in atTop, sFun B ν Z < 1 + ε / 2 :=
    hlim.eventually (gt_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set Z := max z M
  have hZ_ge_z : z ≤ Z := le_max_left _ _
  have hZ_ge_M : M ≤ Z := le_max_right _ _
  have hZ_pos : 0 < Z := lt_of_lt_of_le hz hZ_ge_z
  have h1 : ε ≤ sFun B ν Z - s0Fun ν Z := h_all_gt Z hZ_ge_z
  have h2 : 1 < s0Fun ν Z := s0Fun_gt_one hν hZ_pos
  have h3 : sFun B ν Z < 1 + ε / 2 := hM Z hZ_ge_M
  linarith

/-- **Lemma 5.2**: Segura-type product bound `I_ν(z) K_ν(z) ≥ 1 / (2 √(z² + (ν + 1/2)²))`. -/
theorem lem_5_2_bessel (B : ModifiedBesselData) {ν z : ℝ} (hν : 0 ≤ ν) (hz : 0 < z) :
    1 / (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2)) ≤ B.besselI ν z * B.besselK ν z := by
  have hI : 0 < B.besselI ν z := B.besselI_pos ν z hν hz
  have hK : 0 < B.besselK ν z := B.besselK_pos ν z hν hz
  have hr : rFun B ν z ≤ r0Fun ν z := rFun_le_r0Fun B hν hz
  have hs : sFun B ν z ≤ s0Fun ν z := sFun_le_s0Fun B hν hz
  have hw := B.wronskian ν z hν hz
  have hw_eq : 1 / z = (B.besselI ν z * B.besselK ν z) * (sFun B ν z + rFun B ν z) := by
    rw [← hw]
    unfold rFun sFun
    have hI_ne : B.besselI ν z ≠ 0 := ne_of_gt hI
    have hK_ne : B.besselK ν z ≠ 0 := ne_of_gt hK
    field_simp [hI_ne, hK_ne]
  have hsum_eq : s0Fun ν z + r0Fun ν z = 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) / z := by
    unfold r0Fun s0Fun
    ring
  have hprod_pos : 0 < B.besselI ν z * B.besselK ν z := mul_pos hI hK
  have hineq1 : 1 / z ≤ (B.besselI ν z * B.besselK ν z) *
      (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) / z) := by
    rw [hw_eq, ← hsum_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add hs hr) (le_of_lt hprod_pos)
  have hmul_z : 1 ≤ (B.besselI ν z * B.besselK ν z) *
      (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2)) := by
    have hz_ne : z ≠ 0 := ne_of_gt hz
    have h1 : (1 / z) * z ≤ ((B.besselI ν z * B.besselK ν z) *
        (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) / z)) * z :=
      mul_le_mul_of_nonneg_right hineq1 (le_of_lt hz)
    have lhs : (1 / z) * z = 1 := one_div_mul_cancel hz_ne
    have rhs : ((B.besselI ν z * B.besselK ν z) *
        (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) / z)) * z =
        (B.besselI ν z * B.besselK ν z) * (2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2)) := by
      field_simp [hz_ne]
    rwa [lhs, rhs] at h1
  have hsqrt_pos : 0 < 2 * Real.sqrt (z ^ 2 + (ν + 1 / 2) ^ 2) := by
    have : 0 < z ^ 2 + (ν + 1 / 2) ^ 2 := by positivity
    positivity
  rwa [div_le_iff₀ hsqrt_pos]

/-! ### Private helpers for Lemma 5.1 -/

private lemma vol_ball_eq (d : ℕ) {R : ℝ} (hR : 0 < R) :
    vol (Metric.ball (0 : Euc d) R) = unitBallVol d * R ^ d := by
  unfold vol unitBallVol
  rw [Measure.addHaar_ball_of_pos volume (0 : Euc d) hR]
  have hfin : Module.finrank ℝ (Euc d) = d := by simp [Euc]
  rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hR) d), mul_comm]

private lemma vol_ball_equivRadius {d : ℕ} (hd : 2 ≤ d) {O : Set (Euc d)} (hO : IsFiniteVolOpen O) :
    vol (Metric.ball (0 : Euc d) (equivRadius O)) = vol O := by
  have hR_pos : 0 < equivRadius O := equivRadius_pos (by omega) hO
  rw [vol_ball_eq d hR_pos]
  unfold equivRadius
  have hvol_nonneg : 0 ≤ vol O := ENNReal.toReal_nonneg
  have hunit_pos : 0 < unitBallVol d := unitBallVol_pos d
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : ((vol O / unitBallVol d) ^ (1 / (d : ℝ))) ^ d = vol O / unitBallVol d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hvol_nonneg (le_of_lt hunit_pos))]
    have : 1 / (d : ℝ) * (d : ℝ) = 1 := one_div_mul_cancel hd_ne
    rw [this, Real.rpow_one]
  rw [hpow, mul_div_cancel₀ _ (ne_of_gt hunit_pos)]

/-- Exact ball formula in Lemma 5.1, proved directly in Fourier space from Plancherel,
the Fourier transform of the Euclidean ball indicator (`hatInd_ball_besselJ`, Grafakos
Appendix B.5 / Stein–Weiss Ch. IV §3), polar coordinates (`integral_fun_norm_addHaar`),
and Watson's Bessel-product integral (`watson_13_53_integral`, Watson §13.53 p. 429 /
Gradshteyn–Ryzhik 6.541.1):
`⟨1_{B_R}, (1 - m^{-2} Δ)^{-1} 1_{B_R}⟩ = |B_R| (1 - d I_{d/2}(mR) K_{d/2}(mR))`. -/
theorem lem_5_1_ball_exact (B : ModifiedBesselData) (d : ℕ) (hd : 2 ≤ d)
    {R m : ℝ} (hR : 0 < R) (hm : 0 < m) :
    resolventForm (Metric.ball (0 : Euc d) R) (m⁻¹ ^ 2) =
      vol (Metric.ball (0 : Euc d) R) *
        (1 - (d : ℝ) * B.besselI ((d : ℝ) / 2) (m * R) * B.besselK ((d : ℝ) / 2) (m * R)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set B_R : Set (Euc d) := Metric.ball (0 : Euc d) R
  have hBm : MeasurableSet B_R := Metric.isOpen_ball.measurableSet
  have hBfin : volume B_R < ⊤ :=
    (ProperSpace.isCompact_closedBall (0 : Euc d) R).measure_lt_top |>
      lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
  obtain ⟨hInt_sq, hPlanch⟩ := integrable_and_plancherel_hatInd hBm hBfin
  have hm_ne : m ≠ 0 := ne_of_gt hm
  have hsplit : ∀ K : Euc d,
      ‖hatInd B_R K‖ ^ 2 / (1 + m⁻¹ ^ 2 * ‖K‖ ^ 2) =
        ‖hatInd B_R K‖ ^ 2 - (‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) * ‖hatInd B_R K‖ ^ 2 := by
    intro K
    have hden1 : 0 < 1 + m⁻¹ ^ 2 * ‖K‖ ^ 2 := by positivity
    have hden2 : 0 < ‖K‖ ^ 2 + m ^ 2 := by positivity
    field_simp [ne_of_gt hden1, ne_of_gt hden2, hm_ne]
    ring
  have hInt_tail : Integrable (fun K : Euc d => (‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) * ‖hatInd B_R K‖ ^ 2) := by
    refine hInt_sq.mono' ?_ (Eventually.of_forall fun K => ?_)
    · have hmeas_ratio : AEStronglyMeasurable (fun K : Euc d => ‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) volume :=
        ((continuous_norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
          fun K => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hm 2))).aestronglyMeasurable
      exact hmeas_ratio.mul hInt_sq.aestronglyMeasurable
    · have hratio_nn : 0 ≤ ‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2) := by positivity
      have hratio_le : ‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [sq_nonneg m]
      rw [Real.norm_of_nonneg (mul_nonneg hratio_nn (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) hratio_le
  have hres_split : resolventForm B_R (m⁻¹ ^ 2) =
      vol B_R - (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ K : Euc d, (‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) * ‖hatInd B_R K‖ ^ 2 := by
    unfold resolventForm
    simp_rw [hsplit]
    rw [integral_sub hInt_sq hInt_tail, mul_sub, hPlanch]
  -- Evaluate the tail integral via hatInd_ball_besselJ + polar coordinates + Watson §13.53
  let g : ℝ → ℝ := fun r => r ^ 2 * (B.besselJ ((d : ℝ) / 2) (R * r)) ^ 2 / (r ^ d * (r ^ 2 + m ^ 2))
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hae_ne : ∀ᵐ K : Euc d ∂volume, K ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have hnt : Nontrivial (Euc d) := by
      refine ⟨0, EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1, ?_⟩
      intro h
      have h0 := congrArg (fun v : Euc d => v (⟨0, by omega⟩ : Fin d)) h
      simp at h0
    exact measure_singleton (0 : Euc d)
  have hae_eq :
      (fun K : Euc d => (2 * Real.pi) ^ (-(d : ℝ)) * ((‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) * ‖hatInd B_R K‖ ^ 2)) =ᵐ[volume]
      (fun K : Euc d => R ^ d * g ‖K‖) := by
    filter_upwards [hae_ne] with K hK
    have hKpos : 0 < ‖K‖ := norm_pos_iff.mpr hK
    have hhat := B.hatInd_ball_besselJ d hd R hR K hK
    have hnorm_sq : ‖hatInd B_R K‖ ^ 2 =
        (2 * Real.pi) ^ d * R ^ d / ‖K‖ ^ d * (B.besselJ ((d : ℝ) / 2) (R * ‖K‖)) ^ 2 := by
      rw [hhat, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hbase_pos : 0 < 2 * Real.pi * R / ‖K‖ := by positivity
      have hpow2 : ((2 * Real.pi * R / ‖K‖) ^ ((d : ℝ) / 2)) ^ 2 = (2 * Real.pi * R / ‖K‖) ^ d := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hbase_pos),
            show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [hpow2, div_pow, mul_pow]
    have h2pi_cancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
      rw [← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add h2pi_pos, neg_add_cancel, Real.rpow_zero]
    rw [hnorm_sq]
    dsimp [g]
    have hKd_ne : ‖K‖ ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hKpos)
    have hden_ne : ‖K‖ ^ 2 + m ^ 2 ≠ 0 := ne_of_gt (by positivity)
    calc (2 * Real.pi) ^ (-(d : ℝ)) *
          (‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2) *
            ((2 * Real.pi) ^ d * R ^ d / ‖K‖ ^ d * (B.besselJ ((d : ℝ) / 2) (R * ‖K‖)) ^ 2))
        = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) *
          (R ^ d * (‖K‖ ^ 2 * (B.besselJ ((d : ℝ) / 2) (R * ‖K‖)) ^ 2 / (‖K‖ ^ d * (‖K‖ ^ 2 + m ^ 2)))) := by
            field_simp [hKd_ne, hden_ne]
      _ = R ^ d * (‖K‖ ^ 2 * (B.besselJ ((d : ℝ) / 2) (R * ‖K‖)) ^ 2 / (‖K‖ ^ d * (‖K‖ ^ 2 + m ^ 2))) := by
            rw [h2pi_cancel, one_mul]
  have htail_eq :
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ K : Euc d, (‖K‖ ^ 2 / (‖K‖ ^ 2 + m ^ 2)) * ‖hatInd B_R K‖ ^ 2 =
      R ^ d * ∫ K : Euc d, g ‖K‖ := by
    rw [← integral_const_mul, integral_congr_ae hae_eq, integral_const_mul]
  have hpolar := integral_fun_norm_addHaar (volume : Measure (Euc d)) g
  have hfr : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have huvol : (volume : Measure (Euc d)).real (Metric.ball 0 1) = unitBallVol d := rfl
  rw [hfr, huvol, nsmul_eq_mul, smul_eq_mul] at hpolar
  have hrad_eq :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) • g r) =
      ∫ r in Set.Ioi (0 : ℝ), r * (B.besselJ ((d : ℝ) / 2) (R * r)) ^ 2 / (r ^ 2 + m ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr_pos : 0 < r := hr
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hrd_ne : r ^ d ≠ 0 := pow_ne_zero d hr_ne
    have hden_ne : r ^ 2 + m ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hpow_d : r ^ (d - 1) * r = r ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [smul_eq_mul]
    dsimp [g]
    have hnum : r ^ (d - 1) * (r ^ 2 * B.besselJ ((d : ℝ) / 2) (R * r) ^ 2) =
        r ^ d * (r * B.besselJ ((d : ℝ) / 2) (R * r) ^ 2) := by
      calc r ^ (d - 1) * (r ^ 2 * B.besselJ ((d : ℝ) / 2) (R * r) ^ 2)
          = (r ^ (d - 1) * r) * (r * B.besselJ ((d : ℝ) / 2) (R * r) ^ 2) := by ring
        _ = r ^ d * (r * B.besselJ ((d : ℝ) / 2) (R * r) ^ 2) := by rw [hpow_d]
    rw [← mul_div_assoc, hnum, mul_div_mul_left _ _ hrd_ne]
  have hwatson := B.watson_13_53_integral ((d : ℝ) / 2) R m (by positivity) hR hm
  rw [hres_split, htail_eq, hpolar, hrad_eq, hwatson, vol_ball_eq d hR]
  have hRm : R * m = m * R := mul_comm R m
  rw [hRm]
  ring

/-- **Lemma 5.1**: Full rearrangement + ball resolvent upper bound. -/
theorem lem_5_1_ball (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (hRiesz : RieszResolventRearrangement d)
    (B : ModifiedBesselData)
    {m : ℝ} (hm : 0 < m) :
    resolventForm O (m⁻¹ ^ 2) ≤
      vol O * (1 - (d : ℝ) / Real.sqrt (4 * (m * equivRadius O) ^ 2 + ((d : ℝ) + 1) ^ 2)) := by
  have hR_pos : 0 < equivRadius O := equivRadius_pos (by omega) hO
  have hstep1 := hRiesz O hO m hm
  have hstep2 := lem_5_1_ball_exact B d hd hR_pos hm
  have hvol_eq := vol_ball_equivRadius hd hO
  set z := m * equivRadius O
  have hz : 0 < z := mul_pos hm hR_pos
  have hν : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hbessel := lem_5_2_bessel B hν hz
  have hsqrt_eq : 2 * Real.sqrt (z ^ 2 + ((d : ℝ) / 2 + 1 / 2) ^ 2) =
      Real.sqrt (4 * z ^ 2 + ((d : ℝ) + 1) ^ 2) := by
    have h1 : 4 * (z ^ 2 + ((d : ℝ) / 2 + 1 / 2) ^ 2) = 4 * z ^ 2 + ((d : ℝ) + 1) ^ 2 := by
      ring
    rw [← h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  rw [hsqrt_eq] at hbessel
  have hvol_nonneg : 0 ≤ vol O := ENNReal.toReal_nonneg
  calc resolventForm O (m⁻¹ ^ 2)
      ≤ resolventForm (Metric.ball (0 : Euc d) (equivRadius O)) (m⁻¹ ^ 2) := hstep1
    _ = vol (Metric.ball (0 : Euc d) (equivRadius O)) *
          (1 - (d : ℝ) * B.besselI ((d : ℝ) / 2) z * B.besselK ((d : ℝ) / 2) z) := hstep2
    _ = vol O * (1 - (d : ℝ) * (B.besselI ((d : ℝ) / 2) z * B.besselK ((d : ℝ) / 2) z)) := by
          rw [hvol_eq]; ring
    _ ≤ vol O * (1 - (d : ℝ) * (1 / Real.sqrt (4 * z ^ 2 + ((d : ℝ) + 1) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ hvol_nonneg
          apply sub_le_sub_left
          exact mul_le_mul_of_nonneg_left hbessel (by positivity)
    _ = vol O * (1 - (d : ℝ) / Real.sqrt (4 * z ^ 2 + ((d : ℝ) + 1) ^ 2)) := by
          ring

end PolyaSums

end
