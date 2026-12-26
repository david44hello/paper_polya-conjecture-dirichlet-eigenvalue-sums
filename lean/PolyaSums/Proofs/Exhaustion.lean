-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.DirichletPair
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Algebra.Support

/-!
# Domain Monotonicity and Bounded / Smooth Exhaustion (Lemmas 5.4 & 5.5)

Proves the three domain-exhaustion extensions from bounded / smooth-bounded open sets to
arbitrary finite-volume open sets `O ⊂ ℝ^d`:
- `faber_krahn_general`: Faber–Krahn inequality on every finite-volume open set `O ⊂ ℝ^d` (`d ≥ 2`),
  derived from `LowEigenvalueClassicalData.faber_krahn` on bounded open sets `U = O ∩ B_R`.
- `krahn_szego_general`: Krahn–Szegő inequality on every finite-volume open set `O ⊂ ℝ^d` (`d ≥ 2`),
  derived from `LowEigenvalueClassicalData.krahn_szego` on bounded open sets `U = O ∩ B_R`.
- `luttinger_heat_trace_general`: Luttinger's heat-trace inequality on every finite-volume open set
  `O ⊂ ℝ²`, derived from `LowEigenvalueClassicalData.luttinger_heat_trace` on smooth bounded
  exhaustions `U = {x | t < g(x)} ⋐ O` via an elementary 2D Sard regular-value theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology LineDeriv
open scoped ENNReal FourierTransform ContDiff Classical

namespace PolyaSums

/-! ### 1. Polarization, Schwartz Laplacian Fourier multiplier, and Rayleigh–Ritz domain monotonicity -/

/-- Shorthand for the plane-wave transform `û_g(p) = ∫ x, star (planeWave O p x) * g x`. -/
private abbrev pwTransform {d : ℕ} (O : Set (Euc d)) (g : Euc d → ℂ) (p : Euc d) : ℂ :=
  ∫ x : Euc d, star (planeWave O p x) * g x

private lemma pwTransform_congr_set {d : ℕ} {U O : Set (Euc d)} (hUO : U ⊆ O)
    {g : Euc d → ℂ} (hsupp : ∀ x, x ∉ U → g x = 0) (p : Euc d) :
    pwTransform U g p = pwTransform O g p := by
  unfold pwTransform
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · have hxO : x ∈ O := hUO hx
    simp [planeWave, hx, hxO]
  · simp [hsupp x hx]

private lemma pwTransform_eq_fourier {d : ℕ} {O : Set (Euc d)} {g : Euc d → ℂ}
    (hsupp : ∀ x, x ∉ O → g x = 0) (p : Euc d) :
    pwTransform O g p =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • p) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold pwTransform
  rw [Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ O
  · simp only [planeWave, Set.indicator_of_mem hx, mul_one, star_mul', Complex.star_def,
      Complex.conj_ofReal, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    rw [← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (Complex.I * (inner ℝ p x : ℂ)) =
        ↑(2 * Real.pi * (-inner ℝ x ((2 * Real.pi)⁻¹ • p))) * Complex.I := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_smul_right, real_inner_comm]
      push_cast; field_simp [h2pi_ne]
    rw [hconj]; ring
  · simp [hsupp x hx]

private lemma star_planeWave_memLp {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O) (p : Euc d) :
    MemLp (fun x => star (planeWave O p x)) 2 volume := by
  have h1 : MemLp (O.indicator (fun _ => (1 : ℂ))) 2 volume :=
    memLp_indicator_const 2 hO.1.measurableSet.nullMeasurableSet (1 : ℂ) (Or.inr hO.2.2.ne)
  have hcont : Continuous (fun x : Euc d =>
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (inner ℝ p x : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  refine (h1.const_mul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)).mono ?_ (Eventually.of_forall fun x => ?_)
  · refine (hcont.aestronglyMeasurable.mul h1.aestronglyMeasurable).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ O
    · simp [planeWave, hx, star_mul', Complex.conj_ofReal, ← Complex.exp_conj]
    · simp [planeWave, hx]
  · by_cases hx : x ∈ O
    · simp only [planeWave, Set.indicator_of_mem hx, mul_one, norm_star, norm_mul,
        Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 * Real.pi by positivity) _)]
      have hexp : Complex.I * (inner ℝ p x : ℂ) = ((inner ℝ p x : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    · simp [planeWave, hx]

private lemma complex_polar_id (a b : ℂ) :
    4 * (star a * b) =
      ((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖a + Complex.I * b‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖a - Complex.I * b‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, hsq, hsq, hsq]
  simp only [star_add, star_sub, star_mul', Complex.star_def, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

private lemma hasSum_polarized {α : Type*} {f g : α → ℂ} {A B C D : ℝ}
    (h1 : HasSum (fun k => ‖f k + g k‖ ^ 2) A)
    (h2 : HasSum (fun k => ‖f k - g k‖ ^ 2) B)
    (h3 : HasSum (fun k => ‖f k + Complex.I * g k‖ ^ 2) C)
    (h4 : HasSum (fun k => ‖f k - Complex.I * g k‖ ^ 2) D) :
    HasSum (fun k => star (f k) * g k)
      ((((A : ℂ) - (B : ℂ) - Complex.I * (C : ℂ) + Complex.I * (D : ℂ)) / 4)) := by
  have hc1 : HasSum (fun k => ((‖f k + g k‖ ^ 2 : ℝ) : ℂ)) (A : ℂ) :=
    Complex.hasSum_ofReal.mpr h1
  have hc2 : HasSum (fun k => ((‖f k - g k‖ ^ 2 : ℝ) : ℂ)) (B : ℂ) :=
    Complex.hasSum_ofReal.mpr h2
  have hc3 : HasSum (fun k => Complex.I * ((‖f k + Complex.I * g k‖ ^ 2 : ℝ) : ℂ))
      (Complex.I * (C : ℂ)) := (Complex.hasSum_ofReal.mpr h3).mul_left Complex.I
  have hc4 : HasSum (fun k => Complex.I * ((‖f k - Complex.I * g k‖ ^ 2 : ℝ) : ℂ))
      (Complex.I * (D : ℂ)) := (Complex.hasSum_ofReal.mpr h4).mul_left Complex.I
  have hcomb := (((hc1.sub hc2).sub hc3).add hc4).div_const 4
  refine hcomb.congr_fun fun k => ?_
  have hpol := complex_polar_id (f k) (g k)
  rw [← hpol]; ring

/-- Polarized Plancherel identity on `L²(O)`. -/
private lemma plancherel_polarized {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {v w : Euc d → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hv_supp : ∀ x, x ∉ O → v x = 0) (hw_supp : ∀ x, x ∉ O → w x = 0) :
    Integrable (fun p : Euc d => star (pwTransform O v p) * pwTransform O w p) ∧
    (∫ p : Euc d, star (pwTransform O v p) * pwTransform O w p) =
      ∫ x : Euc d, star (v x) * w x := by
  have hp_lin : ∀ (a b : ℂ) (p : Euc d),
      pwTransform O (fun x => a * v x + b * w x) p =
        a * pwTransform O v p + b * pwTransform O w p := by
    intro a b p
    have hpw := star_planeWave_memLp hO p
    have h1 : Integrable (fun x => star (planeWave O p x) * (a * v x)) volume :=
      hpw.integrable_mul (hv.const_mul a)
    have h2 : Integrable (fun x => star (planeWave O p x) * (b * w x)) volume :=
      hpw.integrable_mul (hw.const_mul b)
    unfold pwTransform
    simp_rw [mul_add]
    rw [integral_add h1 h2]
    have h1' : (∫ x, star (planeWave O p x) * (a * v x)) = a * ∫ x, star (planeWave O p x) * v x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    have h2' : (∫ x, star (planeWave O p x) * (b * w x)) = b * ∫ x, star (planeWave O p x) * w x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [h1', h2']
  obtain ⟨hi1, he1⟩ := plancherel_L2_support_O hO (hv.add hw) (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  obtain ⟨hi2, he2⟩ := plancherel_L2_support_O hO (hv.sub hw) (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  obtain ⟨hi3, he3⟩ := plancherel_L2_support_O hO (hv.add (hw.const_mul Complex.I))
    (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  obtain ⟨hi4, he4⟩ := plancherel_L2_support_O hO (hv.sub (hw.const_mul Complex.I))
    (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  have hp1 : ∀ p, pwTransform O (v + w) p = pwTransform O v p + pwTransform O w p := fun p => by
    have h : v + w = fun x => 1 * v x + 1 * w x := by ext x; simp
    rw [h, hp_lin]; ring
  have hp2 : ∀ p, pwTransform O (v - w) p = pwTransform O v p - pwTransform O w p := fun p => by
    have h : v - w = fun x => 1 * v x + (-1) * w x := by ext x; simp [sub_eq_add_neg]
    rw [h, hp_lin]; ring
  have hp3 : ∀ p, pwTransform O (v + fun x => Complex.I * w x) p =
      pwTransform O v p + Complex.I * pwTransform O w p := fun p => by
    have h : (v + fun x => Complex.I * w x) = fun x => 1 * v x + Complex.I * w x := by ext x; simp
    rw [h, hp_lin]; ring
  have hp4 : ∀ p, pwTransform O (v - fun x => Complex.I * w x) p =
      pwTransform O v p - Complex.I * pwTransform O w p := fun p => by
    have h : (v - fun x => Complex.I * w x) = fun x => 1 * v x + (-Complex.I) * w x := by ext x; simp [sub_eq_add_neg]
    rw [h, hp_lin]; ring
  have hrew_p : (fun p : Euc d => star (pwTransform O v p) * pwTransform O w p) =
      fun p => ((((‖pwTransform O (v + w) p‖ ^ 2 : ℝ) : ℂ) -
        ((‖pwTransform O (v - w) p‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖pwTransform O (v + fun x => Complex.I * w x) p‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖pwTransform O (v - fun x => Complex.I * w x) p‖ ^ 2 : ℝ) : ℂ)) / 4) := by
    ext p; rw [hp1, hp2, hp3, hp4, ← complex_polar_id]; ring
  have hrew_x : (fun x : Euc d => star (v x) * w x) =
      fun x => ((((‖(v + w) x‖ ^ 2 : ℝ) : ℂ) -
        ((‖(v - w) x‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖(v + fun y => Complex.I * w y) x‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖(v - fun y => Complex.I * w y) x‖ ^ 2 : ℝ) : ℂ)) / 4) := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply, ← complex_polar_id]; ring
  have hc_int : ∀ {f : Euc d → ℝ}, Integrable f volume →
      Integrable (fun p : Euc d => (f p : ℂ)) volume := fun hf =>
    Complex.ofRealCLM.integrable_comp hf
  have hcomb_int : ∀ {f1 f2 f3 f4 : Euc d → ℝ}
      (hf1 : Integrable f1 volume) (hf2 : Integrable f2 volume)
      (hf3 : Integrable f3 volume) (hf4 : Integrable f4 volume),
      Integrable (fun z => (((f1 z : ℂ) - (f2 z : ℂ) - Complex.I * (f3 z : ℂ) + Complex.I * (f4 z : ℂ)) / 4)) volume ∧
      (∫ z, (((f1 z : ℂ) - (f2 z : ℂ) - Complex.I * (f3 z : ℂ) + Complex.I * (f4 z : ℂ)) / 4)) =
        (((∫ z, f1 z : ℝ) : ℂ) - ((∫ z, f2 z : ℝ) : ℂ) -
          Complex.I * ((∫ z, f3 z : ℝ) : ℂ) + Complex.I * ((∫ z, f4 z : ℝ) : ℂ)) / 4 := by
    intro f1 f2 f3 f4 hf1 hf2 hf3 hf4
    have h1 := hc_int hf1; have h2 := hc_int hf2
    have h3 := (hc_int hf3).const_mul Complex.I; have h4 := (hc_int hf4).const_mul Complex.I
    have h12 : Integrable (fun z => (f1 z : ℂ) - (f2 z : ℂ)) volume := h1.sub h2
    have h123 : Integrable (fun z => (f1 z : ℂ) - (f2 z : ℂ) - Complex.I * (f3 z : ℂ)) volume := h12.sub h3
    have h1234 : Integrable (fun z => (f1 z : ℂ) - (f2 z : ℂ) - Complex.I * (f3 z : ℂ) + Complex.I * (f4 z : ℂ)) volume :=
      h123.add h4
    refine ⟨h1234.div_const 4, ?_⟩
    rw [integral_div, integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul]
    have hof : ∀ {f : Euc d → ℝ} (hf : Integrable f volume),
        (∫ z, (f z : ℂ)) = ((∫ z, f z : ℝ) : ℂ) := fun hf => Complex.ofRealCLM.integral_comp_comm hf
    rw [hof hf1, hof hf2, hof hf3, hof hf4]
  have hix1 : Integrable (fun x : Euc d => ‖(v + w) x‖ ^ 2) volume := (hv.add hw).integrable_norm_pow (by norm_num)
  have hix2 : Integrable (fun x : Euc d => ‖(v - w) x‖ ^ 2) volume := (hv.sub hw).integrable_norm_pow (by norm_num)
  have hix3 : Integrable (fun x : Euc d => ‖(v + fun y => Complex.I * w y) x‖ ^ 2) volume :=
    (hv.add (hw.const_mul Complex.I)).integrable_norm_pow (by norm_num)
  have hix4 : Integrable (fun x : Euc d => ‖(v - fun y => Complex.I * w y) x‖ ^ 2) volume :=
    (hv.sub (hw.const_mul Complex.I)).integrable_norm_pow (by norm_num)
  obtain ⟨hInt_p, hEq_p⟩ := hcomb_int hi1 hi2 hi3 hi4
  obtain ⟨_, hEq_x⟩ := hcomb_int hix1 hix2 hix3 hix4
  rw [hrew_p, hrew_x]
  refine ⟨hInt_p, ?_⟩
  rw [hEq_p, hEq_x, he1, he2, he3, he4]

/-- Polarized Parseval identity for `D.efunc_complete`. -/
private lemma dirichlet_complete_polarized {d : ℕ} {O : Set (Euc d)} (D : DirichletSpectrumData d O)
    {v w : Euc d → ℂ} (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hv_supp : ∀ x, x ∉ O → v x = 0) (hw_supp : ∀ x, x ∉ O → w x = 0) :
    HasSum (fun j : ℕ =>
      star (∫ x : Euc d, star (D.efunc j x) * v x) * (∫ x : Euc d, star (D.efunc j x) * w x))
      (∫ x : Euc d, star (v x) * w x) := by
  have he_star : ∀ j, MemLp (fun x => star (D.efunc j x)) 2 volume := fun j =>
    (D.efunc_memLp j).mono (continuous_star.comp_aestronglyMeasurable (D.efunc_memLp j).aestronglyMeasurable)
      (Eventually.of_forall fun _ => by simp)
  have hlin : ∀ (j : ℕ) (a b : ℂ),
      (∫ x, star (D.efunc j x) * (a * v x + b * w x)) =
        a * (∫ x, star (D.efunc j x) * v x) + b * (∫ x, star (D.efunc j x) * w x) := by
    intro j a b
    have h1 : Integrable (fun x => star (D.efunc j x) * (a * v x)) volume :=
      (he_star j).integrable_mul (hv.const_mul a)
    have h2 : Integrable (fun x => star (D.efunc j x) * (b * w x)) volume :=
      (he_star j).integrable_mul (hw.const_mul b)
    simp_rw [mul_add, integral_add h1 h2]
    have h1' : (∫ x, star (D.efunc j x) * (a * v x)) = a * ∫ x, star (D.efunc j x) * v x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    have h2' : (∫ x, star (D.efunc j x) * (b * w x)) = b * ∫ x, star (D.efunc j x) * w x := by
      rw [← integral_const_mul]; congr 1; ext x; ring
    rw [h1', h2']
  have h1 := D.efunc_complete (v + w) (hv.add hw) (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  have h2 := D.efunc_complete (v - w) (hv.sub hw) (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  have h3 := D.efunc_complete (v + fun x => Complex.I * w x) (hv.add (hw.const_mul Complex.I))
    (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  have h4 := D.efunc_complete (v - fun x => Complex.I * w x) (hv.sub (hw.const_mul Complex.I))
    (fun x hx => by simp [hv_supp x hx, hw_supp x hx])
  have h1' : HasSum (fun j => ‖(∫ x, star (D.efunc j x) * v x) + (∫ x, star (D.efunc j x) * w x)‖ ^ 2)
      (∫ x, ‖(v + w) x‖ ^ 2) :=
    h1.congr_fun fun j => by
      congr 2
      have h := hlin j 1 1
      simp only [one_mul] at h
      exact h.symm
  have h2' : HasSum (fun j => ‖(∫ x, star (D.efunc j x) * v x) - (∫ x, star (D.efunc j x) * w x)‖ ^ 2)
      (∫ x, ‖(v - w) x‖ ^ 2) :=
    h2.congr_fun fun j => by
      congr 2
      have h := hlin j 1 (-1)
      have heq : (fun x => star (D.efunc j x) * (v - w) x) =
          fun x => star (D.efunc j x) * (1 * v x + (-1) * w x) := by ext x; simp [sub_eq_add_neg]
      rw [heq, h]; ring
  have h3' : HasSum (fun j => ‖(∫ x, star (D.efunc j x) * v x) + Complex.I * (∫ x, star (D.efunc j x) * w x)‖ ^ 2)
      (∫ x, ‖(v + fun y => Complex.I * w y) x‖ ^ 2) :=
    h3.congr_fun fun j => by
      congr 2
      have h := hlin j 1 Complex.I
      have heq : (fun x => star (D.efunc j x) * (v + fun y => Complex.I * w y) x) =
          fun x => star (D.efunc j x) * (1 * v x + Complex.I * w x) := by ext x; simp
      rw [heq, h]; ring
  have h4' : HasSum (fun j => ‖(∫ x, star (D.efunc j x) * v x) - Complex.I * (∫ x, star (D.efunc j x) * w x)‖ ^ 2)
      (∫ x, ‖(v - fun y => Complex.I * w y) x‖ ^ 2) :=
    h4.congr_fun fun j => by
      congr 2
      have h := hlin j 1 (-Complex.I)
      have heq : (fun x => star (D.efunc j x) * (v - fun y => Complex.I * w y) x) =
          fun x => star (D.efunc j x) * (1 * v x + (-Complex.I) * w x) := by ext x; simp [sub_eq_add_neg]
      rw [heq, h]; ring
  have hpol := hasSum_polarized h1' h2' h3' h4'
  have hrhs : ((((∫ x, ‖(v + w) x‖ ^ 2 : ℝ) : ℂ) - ((∫ x, ‖(v - w) x‖ ^ 2 : ℝ) : ℂ) -
      Complex.I * ((∫ x, ‖(v + fun y => Complex.I * w y) x‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((∫ x, ‖(v - fun y => Complex.I * w y) x‖ ^ 2 : ℝ) : ℂ)) / 4) =
      ∫ x, star (v x) * w x := by
    have hix1 : Integrable (fun x : Euc d => ‖(v + w) x‖ ^ 2) volume := (hv.add hw).integrable_norm_pow (by norm_num)
    have hix2 : Integrable (fun x : Euc d => ‖(v - w) x‖ ^ 2) volume := (hv.sub hw).integrable_norm_pow (by norm_num)
    have hix3 : Integrable (fun x : Euc d => ‖(v + fun y => Complex.I * w y) x‖ ^ 2) volume :=
      (hv.add (hw.const_mul Complex.I)).integrable_norm_pow (by norm_num)
    have hix4 : Integrable (fun x : Euc d => ‖(v - fun y => Complex.I * w y) x‖ ^ 2) volume :=
      (hv.sub (hw.const_mul Complex.I)).integrable_norm_pow (by norm_num)
    have hc : ∀ {f : Euc d → ℝ}, Integrable f volume → Integrable (fun x => (f x : ℂ)) volume :=
      fun hf => Complex.ofRealCLM.integrable_comp hf
    have h1 := hc hix1; have h2 := hc hix2
    have h3 := (hc hix3).const_mul Complex.I; have h4 := (hc hix4).const_mul Complex.I
    have h12 : Integrable (fun x => ((‖(v + w) x‖ ^ 2 : ℝ) : ℂ) - ((‖(v - w) x‖ ^ 2 : ℝ) : ℂ)) volume := h1.sub h2
    have h123 : Integrable (fun x => ((‖(v + w) x‖ ^ 2 : ℝ) : ℂ) - ((‖(v - w) x‖ ^ 2 : ℝ) : ℂ) -
        Complex.I * ((‖(v + fun y => Complex.I * w y) x‖ ^ 2 : ℝ) : ℂ)) volume := h12.sub h3
    have hof : ∀ {f : Euc d → ℝ} (hf : Integrable f volume),
        ((∫ x, f x : ℝ) : ℂ) = ∫ x, (f x : ℂ) := fun hf =>
      (Complex.ofRealCLM.integral_comp_comm hf).symm
    rw [hof hix1, hof hix2, hof hix3, hof hix4, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub h1 h2, ← integral_sub h12 h3, ← integral_add h123 h4, ← integral_div]
    congr 1; ext x; simp only [Pi.add_apply, Pi.sub_apply, ← complex_polar_id]; ring
  rwa [hrhs] at hpol

/-- Spectral kinetic-energy Parseval identity for `φ ∈ C_c^∞(U)`:
`HasSum (fun j => DU.eig j * ‖⟨ψ_j^U, φ⟩‖²) (∫ p, ‖p‖² * ‖pwTransform U φ p‖²)`. -/
private lemma dirichlet_kinetic_parseval_smooth {d : ℕ} {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (DU : DirichletSpectrumData d U) {φ : Euc d → ℂ}
    (hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφ_cpt : HasCompactSupport φ)
    (hφ_supp : tsupport φ ⊆ U) :
    Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖pwTransform U φ p‖ ^ 2) ∧
    HasSum (fun j : ℕ => DU.eig j * ‖∫ x : Euc d, star (DU.efunc j x) * φ x‖ ^ 2)
      (∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform U φ p‖ ^ 2) := by
  let Sφ : SchwartzMap (Euc d) ℂ := hφ_cpt.toSchwartzMap hφ_cd
  let ddS : Fin d → SchwartzMap (Euc d) ℂ := fun m =>
    ∂_{EuclideanSpace.single m (1 : ℝ)} (∂_{EuclideanSpace.single m (1 : ℝ)} Sφ)
  let negLapS : SchwartzMap (Euc d) ℂ := - ∑ m : Fin d, ddS m
  have hφ_supp' : ∀ x, x ∉ U → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))
  have hnegLap_supp : ∀ x, x ∉ U → (negLapS : Euc d → ℂ) x = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] (0 : Euc d → ℂ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ_supp h))
    have hterm : ∀ m : Fin d, (ddS m : Euc d → ℂ) x = 0 := by
      intro m
      let dSφ : SchwartzMap (Euc d) ℂ := ∂_{EuclideanSpace.single m (1 : ℝ)} Sφ
      have h1 : (dSφ : Euc d → ℂ) =ᶠ[𝓝 x] (0 : Euc d → ℂ) := by
        have hfd : fderiv ℝ φ =ᶠ[𝓝 x] fderiv ℝ (0 : Euc d → ℂ) := hev.fderiv
        filter_upwards [hfd] with y hy
        change fderiv ℝ φ y (EuclideanSpace.single m (1 : ℝ)) = 0
        rw [hy]; simp
      have h2 : fderiv ℝ (dSφ : Euc d → ℂ) =ᶠ[𝓝 x] fderiv ℝ (0 : Euc d → ℂ) := h1.fderiv
      change fderiv ℝ (dSφ : Euc d → ℂ) x (EuclideanSpace.single m (1 : ℝ)) = 0
      rw [h2.eq_of_nhds]; simp
    simp [negLapS, hterm]
  -- Fourier multiplier identity: `pwTransform U negLapS p = ‖p‖² * pwTransform U φ p`.
  have hpw_lap : ∀ p : Euc d,
      pwTransform U (negLapS : Euc d → ℂ) p = ((‖p‖ ^ 2 : ℝ) : ℂ) * pwTransform U φ p := by
    intro p
    rw [pwTransform_eq_fourier hnegLap_supp, pwTransform_eq_fourier hφ_supp']
    have hfourier_lap : 𝓕 (negLapS : Euc d → ℂ) ((2 * Real.pi)⁻¹ • p) =
        ((‖p‖ ^ 2 : ℝ) : ℂ) * 𝓕 φ ((2 * Real.pi)⁻¹ • p) := by
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h1 : 𝓕 (negLapS : Euc d → ℂ) ((2 * Real.pi)⁻¹ • p) =
          (𝓕 negLapS) ((2 * Real.pi)⁻¹ • p) := rfl
      rw [h1]
      have h2 : 𝓕 negLapS = - ∑ m : Fin d, 𝓕 (ddS m) := by simp [negLapS]
      rw [h2]
      have hterm : ∀ m : Fin d,
          (𝓕 (ddS m)) ((2 * Real.pi)⁻¹ • p) =
            -(((p m) ^ 2 : ℝ) : ℂ) * (𝓕 Sφ) ((2 * Real.pi)⁻¹ • p) := by
        intro m
        dsimp only [ddS]
        rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.fourier_lineDerivOp_eq]
        have htemp : Function.HasTemperateGrowth (inner ℝ · (EuclideanSpace.single m (1 : ℝ))) :=
          ((innerSL ℝ).flip (EuclideanSpace.single m (1 : ℝ))).hasTemperateGrowth
        rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
          smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp]
        simp only [smul_eq_mul, Complex.real_smul,
          EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
        have hc : (2 * (Real.pi : ℂ) * Complex.I) * (((2 * Real.pi)⁻¹ * p m : ℝ) : ℂ) =
            Complex.I * (p m : ℂ) := by
          push_cast; field_simp [h2pi_ne]
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((((2 * Real.pi)⁻¹ * p m : ℝ) : ℂ) *
              ((2 * (Real.pi : ℂ) * Complex.I) * ((((2 * Real.pi)⁻¹ * p m : ℝ) : ℂ) *
                (𝓕 Sφ) ((2 * Real.pi)⁻¹ • p))))
            = ((2 * (Real.pi : ℂ) * Complex.I) * (((2 * Real.pi)⁻¹ * p m : ℝ) : ℂ)) *
              ((2 * (Real.pi : ℂ) * Complex.I) * (((2 * Real.pi)⁻¹ * p m : ℝ) : ℂ)) *
              (𝓕 Sφ) ((2 * Real.pi)⁻¹ • p) := by ring
          _ = (Complex.I * (p m : ℂ)) * (Complex.I * (p m : ℂ)) * (𝓕 Sφ) ((2 * Real.pi)⁻¹ • p) := by
              rw [hc]
          _ = -(((p m) ^ 2 : ℝ) : ℂ) * (𝓕 Sφ) ((2 * Real.pi)⁻¹ • p) := by
              push_cast; rw [show Complex.I * (p m : ℂ) * (Complex.I * (p m : ℂ)) =
                Complex.I ^ 2 * (p m : ℂ) ^ 2 by ring, Complex.I_sq]; ring
      simp only [neg_apply, sum_apply, hterm, ← Finset.sum_mul, Finset.sum_neg_distrib]
      have hnorm_sum : (∑ m : Fin d, (((p m) ^ 2 : ℝ) : ℂ)) = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sum]
      change -(-((‖p‖ ^ 2 : ℝ) : ℂ) * 𝓕 φ ((2 * Real.pi)⁻¹ • p)) = _
      ring
    rw [hfourier_lap]; ring
  have hφ_L2 : MemLp φ 2 volume := Sφ.memLp 2 volume
  have hnegLap_L2 : MemLp (negLapS : Euc d → ℂ) 2 volume := negLapS.memLp 2 volume
  obtain ⟨hInt_pl, hEq_pl⟩ := plancherel_polarized hU hφ_L2 hnegLap_L2 hφ_supp' hnegLap_supp
  have hInt_kin : Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖pwTransform U φ p‖ ^ 2) volume := by
    have hre := Complex.reCLM.integrable_comp hInt_pl
    refine hre.congr (Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_def, Complex.reCLM_apply]
    rw [hpw_lap p, ← mul_assoc, mul_comm (star (pwTransform U φ p)), mul_assoc,
      mul_comm (star (pwTransform U φ p)), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hEq_kin : (∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform U φ p‖ ^ 2) =
      (∫ x : Euc d, star (φ x) * (negLapS : Euc d → ℂ) x).re := by
    have h1 := congrArg Complex.re hEq_pl
    have hre_comm : (∫ p, (star (pwTransform U φ p) * pwTransform U (negLapS : Euc d → ℂ) p).re) =
        (∫ p, star (pwTransform U φ p) * pwTransform U (negLapS : Euc d → ℂ) p).re :=
      Complex.reCLM.integral_comp_comm hInt_pl
    rw [← hre_comm] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [hpw_lap p, ← mul_assoc, mul_comm (star (pwTransform U φ p)), mul_assoc,
      mul_comm (star (pwTransform U φ p)), Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have heig_coeff : ∀ j : ℕ,
      (∫ x : Euc d, star (DU.efunc j x) * (negLapS : Euc d → ℂ) x) =
        (DU.eig j : ℂ) * (∫ x : Euc d, star (DU.efunc j x) * φ x) := by
    intro j
    obtain ⟨_, hpl_j⟩ := plancherel_polarized hU (DU.efunc_memLp j) hnegLap_L2
      (DU.efunc_support j) hnegLap_supp
    rw [← hpl_j, ← (DU.efunc_weak_eigen j φ hφ_cd hφ_cpt hφ_supp).2]
    congr 1; ext p
    rw [hpw_lap p]; push_cast; ring
  have hsum_c := dirichlet_complete_polarized DU hφ_L2 hnegLap_L2 hφ_supp' hnegLap_supp
  have hsum_re : HasSum (fun j : ℕ =>
      (star (∫ x, star (DU.efunc j x) * φ x) * (∫ x, star (DU.efunc j x) * (negLapS : Euc d → ℂ) x)).re)
      (∫ x, star (φ x) * (negLapS : Euc d → ℂ) x).re :=
    Complex.reCLM.hasSum hsum_c
  rw [← hEq_kin] at hsum_re
  refine ⟨hInt_kin, hsum_re.congr_fun fun j => ?_⟩
  rw [heig_coeff j, ← mul_assoc, mul_comm (star _), mul_assoc,
    mul_comm (star _), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Weighted `L²(‖p‖² dp)` orthogonality of the Dirichlet eigenfunctions `D.efunc i`, proved
directly from `D.efunc_weak_eigen` and `D.efunc_mem_H10`. -/
private lemma dirichlet_kinetic_inner_efunc {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O) (i j : ℕ) :
    Integrable (fun p : Euc d =>
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) ∧
    (∫ p : Euc d,
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) =
      if i = j then (D.eig i : ℂ) else 0 := by
  have hi_kin := D.efunc_kinetic i
  have hj_kin := D.efunc_kinetic j
  have hInt : Integrable (fun p : Euc d =>
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) volume := by
    have hdom : Integrable (fun p : Euc d =>
        (‖p‖ ^ 2 * ‖pwTransform O (D.efunc i) p‖ ^ 2 + ‖p‖ ^ 2 * ‖pwTransform O (D.efunc j) p‖ ^ 2) / 2) volume :=
      (hi_kin.1.add hj_kin.1).div_const 2
    have hmeas : AEStronglyMeasurable (fun p : Euc d =>
        ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) volume := by
      have hm : ∀ k, AEStronglyMeasurable (pwTransform O (D.efunc k)) volume := fun k => by
        have hcont : Continuous (pwTransform O (D.efunc k)) := by
          have hg1 : Integrable (D.efunc k) volume := by
            have : IsFiniteMeasure (volume.restrict O) := ⟨by simpa using hO.2.2⟩
            have hres : IntegrableOn (D.efunc k) O volume :=
              ((D.efunc_memLp k).restrict O).integrable one_le_two
            have hind : O.indicator (D.efunc k) = D.efunc k := by
              ext x; by_cases hx : x ∈ O <;> simp [hx, D.efunc_support k]
            rw [← hind]; exact hres.integrable_indicator hO.1.measurableSet
          refine MeasureTheory.continuous_of_dominated
            (bound := fun x => (2 * Real.pi) ^ (-(d : ℝ) / 2) * ‖D.efunc k x‖) ?_ ?_ ?_ ?_
          · intro p
            exact (star_planeWave_memLp hO p).aestronglyMeasurable.mul (D.efunc_memLp k).aestronglyMeasurable
          · intro p; refine Eventually.of_forall fun x => ?_
            rw [norm_mul, norm_star]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            unfold planeWave
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
              show Complex.I * (inner ℝ p x : ℂ) = ((inner ℝ p x : ℝ) : ℂ) * Complex.I from mul_comm _ _,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            by_cases hx : x ∈ O
            · simp [hx]
            · simp [hx]; exact Real.rpow_nonneg (by positivity) _
          · exact hg1.norm.const_mul _
          · refine Eventually.of_forall fun x => ?_
            by_cases hx : x ∈ O
            · have heq : (fun p => star (planeWave O p x) * D.efunc k x) =
                  fun p => star ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (inner ℝ p x : ℂ))) * D.efunc k x := by
                ext p; simp [planeWave, hx]
              rw [heq]
              exact (continuous_star.comp (continuous_const.mul (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const)))))).mul continuous_const
            · have heq : (fun p => star (planeWave O p x) * D.efunc k x) = fun _ => 0 := by
                ext p; simp [planeWave, hx]
              rw [heq]; exact continuous_const
        exact hcont.aestronglyMeasurable
      exact ((Complex.continuous_ofReal.comp (continuous_norm.pow 2)).aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (hm i))).mul (hm j)
    refine hdom.mono' hmeas (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
    nlinarith [sq_nonneg (‖pwTransform O (D.efunc i) p‖ - ‖pwTransform O (D.efunc j) p‖),
      sq_nonneg ‖p‖]
  refine ⟨hInt, ?_⟩
  apply eq_of_forall_dist_le
  intro ε hε
  have hEi_pos : 0 < D.eig i := D.eig_pos i
  let M : ℝ := Real.sqrt (D.eig i) + D.eig i + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := (ε / M) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (div_pos hε hM_pos)
  obtain ⟨φ, hφ_cd, hφ_cpt, hφ_supp, hφ_int, hφ_lt⟩ := D.efunc_mem_H10 j δ hδ_pos
  have hweak := D.efunc_weak_eigen i φ hφ_cd hφ_cpt hφ_supp
  have hweak_int : Integrable (fun p : Euc d =>
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O φ p) volume := by
    simpa only [Complex.ofReal_pow] using hweak.1
  have hweak_eq : (∫ p : Euc d,
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O φ p) =
      (D.eig i : ℂ) * ∫ x : Euc d, star (D.efunc i x) * φ x := by
    simpa only [Complex.ofReal_pow] using hweak.2
  have hdiff_int : Integrable (fun p : Euc d =>
      ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) *
        (pwTransform O (D.efunc j) p - pwTransform O φ p)) volume := by
    refine (hInt.sub hweak_int).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  have hdiff_norm : ‖(∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) *
      pwTransform O (D.efunc j) p) -
      (∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O φ p)‖ ≤
      Real.sqrt (D.eig i) * Real.sqrt δ := by
    have hsub_eq : (∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) *
        pwTransform O (D.efunc j) p) -
        (∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O φ p) =
        ∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) *
          (pwTransform O (D.efunc j) p - pwTransform O φ p) := by
      rw [← integral_sub hInt hweak_int]; congr 1; ext p; ring
    rw [hsub_eq]
    have hInt_p2_diff : Integrable (fun p => ‖p‖ ^ 2 * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2) volume := by
      have hrat : Continuous (fun p : Euc d => ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) :=
        (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) (fun p => by positivity)
      refine hφ_int.mono'
        ((hrat.aestronglyMeasurable.mul hφ_int.aestronglyMeasurable).congr (Eventually.of_forall fun p => by
          simp only [Pi.mul_apply, pwTransform]
          have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
          field_simp [hpos.ne']))
        (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖])
    have hle_diff : (∫ p, ‖p‖ ^ 2 * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2) ≤ δ :=
      le_trans (integral_mono hInt_p2_diff hφ_int fun p => by
        nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖]) hφ_lt.le
    let a : ℝ := Real.sqrt δ / Real.sqrt (D.eig i)
    have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hδ_pos) (Real.sqrt_pos.mpr hEi_pos)
    have hdom_a : Integrable (fun p =>
        (a / 2) * (‖p‖ ^ 2 * ‖pwTransform O (D.efunc i) p‖ ^ 2) +
          (1 / (2 * a)) * (‖p‖ ^ 2 * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2)) volume :=
      (hi_kin.1.const_mul (a / 2)).add (hInt_p2_diff.const_mul (1 / (2 * a)))
    have hnorm_int : Integrable (fun p => ‖p‖ ^ 2 * ‖pwTransform O (D.efunc i) p‖ *
        ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖) volume := by
      refine hdiff_int.norm.congr (Eventually.of_forall fun p => ?_)
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
    have hmono := integral_mono hnorm_int hdom_a fun p => by
      have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
      have hsq : 0 ≤ (Real.sqrt a * ‖pwTransform O (D.efunc i) p‖ -
          (1 / Real.sqrt a) * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt a * ‖pwTransform O (D.efunc i) p‖ -
          (1 / Real.sqrt a) * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖) ^ 2 =
          a * ‖pwTransform O (D.efunc i) p‖ ^ 2 +
            (1 / a) * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2 -
            2 * (‖pwTransform O (D.efunc i) p‖ * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖) := by
        field_simp [hsa]; rw [Real.sq_sqrt ha.le]; ring
      have hmul : ‖pwTransform O (D.efunc i) p‖ * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ≤
          (a / 2) * ‖pwTransform O (D.efunc i) p‖ ^ 2 +
            (1 / (2 * a)) * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2 := by
        have h1 : (1 / a) / 2 = 1 / (2 * a) := by field_simp [ha.ne']
        rw [← h1]; linarith
      nlinarith [sq_nonneg ‖p‖]
    rw [integral_add (hi_kin.1.const_mul (a / 2)) (hInt_p2_diff.const_mul (1 / (2 * a))),
      integral_const_mul, integral_const_mul, hi_kin.2] at hmono
    have hnorm_le : ‖∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) *
        (pwTransform O (D.efunc j) p - pwTransform O φ p)‖ ≤
        ∫ p, ‖p‖ ^ 2 * ‖pwTransform O (D.efunc i) p‖ *
          ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      congr 1; ext p
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_star]
    have h1 : (1 / (2 * a)) * ∫ p, ‖p‖ ^ 2 * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2 ≤
        (1 / (2 * a)) * δ := mul_le_mul_of_nonneg_left hle_diff (by positivity)
    have heq_a : (a / 2) * D.eig i + (1 / (2 * a)) * δ = Real.sqrt (D.eig i) * Real.sqrt δ := by
      dsimp only [a]
      have hse : Real.sqrt (D.eig i) ≠ 0 := (Real.sqrt_pos.mpr hEi_pos).ne'
      have hsd : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      field_simp [hse, hsd]
      rw [Real.sq_sqrt hEi_pos.le, Real.sq_sqrt hδ_pos.le]; ring
    linarith
  have hφ_L2 : MemLp φ 2 volume := (hφ_cpt.toSchwartzMap hφ_cd).memLp 2 volume
  have hφ_supp' : ∀ x, x ∉ O → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφ_supp h))
  have hL2_diff : ∫ x : Euc d, ‖D.efunc j x - φ x‖ ^ 2 ≤ δ := by
    obtain ⟨hInt_d, hEq_d⟩ := plancherel_L2_support_O hO ((D.efunc_memLp j).sub hφ_L2)
      (fun x hx => by simp [D.efunc_support j x hx, hφ_supp' x hx])
    change ∫ x, ‖(D.efunc j - φ) x‖ ^ 2 ≤ δ
    rw [← hEq_d]
    have hsub_pw : ∀ p, pwTransform O (D.efunc j - φ) p =
        pwTransform O (D.efunc j) p - pwTransform O φ p := fun p => by
      unfold pwTransform
      simp_rw [Pi.sub_apply, mul_sub]
      exact integral_sub ((star_planeWave_memLp hO p).integrable_mul (D.efunc_memLp j))
        ((star_planeWave_memLp hO p).integrable_mul hφ_L2)
    have hInt_d' : Integrable (fun p => ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2) volume := by
      simpa only [hsub_pw] using hInt_d
    calc (∫ p, ‖pwTransform O (D.efunc j - φ) p‖ ^ 2)
        = ∫ p, ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2 := by congr 1; ext p; rw [hsub_pw]
      _ ≤ ∫ p, (1 + ‖p‖ ^ 2) * ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖ ^ 2 :=
            integral_mono hInt_d' hφ_int fun p => by nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O (D.efunc j) p - pwTransform O φ p‖]
      _ ≤ δ := hφ_lt.le
  have hrhs_diff : ‖(D.eig i : ℂ) * (∫ x, star (D.efunc i x) * φ x) -
      (if i = j then (D.eig i : ℂ) else 0)‖ ≤ D.eig i * Real.sqrt δ := by
    have horth : (if i = j then (D.eig i : ℂ) else 0) =
        (D.eig i : ℂ) * (∫ x, star (D.efunc i x) * D.efunc j x) := by
      rw [D.efunc_orthonormal i j]; split_ifs <;> simp
    rw [horth, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hEi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hEi_pos.le
    have hstar_ei : MemLp (fun x => star (D.efunc i x)) 2 volume :=
      (D.efunc_memLp i).mono (continuous_star.comp_aestronglyMeasurable (D.efunc_memLp i).aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp)
    have hsub_int : (∫ x, star (D.efunc i x) * φ x) - (∫ x, star (D.efunc i x) * D.efunc j x) =
        - ∫ x, star (D.efunc i x) * (D.efunc j x - φ x) := by
      have h1 : Integrable (fun x => star (D.efunc i x) * φ x) volume := hstar_ei.integrable_mul hφ_L2
      have h2 : Integrable (fun x => star (D.efunc i x) * D.efunc j x) volume := hstar_ei.integrable_mul (D.efunc_memLp j)
      rw [← integral_sub h1 h2, ← integral_neg]; congr 1; ext x; ring
    rw [hsub_int, norm_neg]
    have he1 : ∫ x, ‖D.efunc i x‖ ^ 2 = 1 := by
      have ho := D.efunc_orthonormal i i
      simp only [ite_true] at ho
      have hsq_int : Integrable (fun x => ‖D.efunc i x‖ ^ 2) volume :=
        (D.efunc_memLp i).integrable_norm_pow (by norm_num)
      have hcast : ((∫ x, ‖D.efunc i x‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [show ((∫ x, ‖D.efunc i x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖D.efunc i x‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hsq_int).symm, ← ho]
        congr 1; ext x
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective (by simpa using hcast)
    have hprod_int : Integrable (fun x => ‖D.efunc i x‖ * ‖D.efunc j x - φ x‖) volume := by
      refine (hstar_ei.integrable_mul ((D.efunc_memLp j).sub hφ_L2)).norm.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply, norm_mul, norm_star]
    have hcs_L2 : (∫ x, ‖D.efunc i x‖ * ‖D.efunc j x - φ x‖) ≤ Real.sqrt δ := by
      have ha : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
      have hI1 : Integrable (fun x => (Real.sqrt δ / 2) * ‖D.efunc i x‖ ^ 2) volume :=
        ((D.efunc_memLp i).integrable_norm_pow (by norm_num)).const_mul _
      have hI2 : Integrable (fun x => (1 / (2 * Real.sqrt δ)) * ‖D.efunc j x - φ x‖ ^ 2) volume :=
        (((D.efunc_memLp j).sub hφ_L2).integrable_norm_pow (by norm_num)).const_mul _
      have hmono := integral_mono hprod_int (hI1.add hI2) fun x => by
        simp only [Pi.add_apply]
        have hsr : Real.sqrt (Real.sqrt δ) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
        have hsq : 0 ≤ (Real.sqrt (Real.sqrt δ) * ‖D.efunc i x‖ -
            (1 / Real.sqrt (Real.sqrt δ)) * ‖D.efunc j x - φ x‖) ^ 2 := sq_nonneg _
        have h2 : (Real.sqrt (Real.sqrt δ) * ‖D.efunc i x‖ -
            (1 / Real.sqrt (Real.sqrt δ)) * ‖D.efunc j x - φ x‖) ^ 2 =
          Real.sqrt δ * ‖D.efunc i x‖ ^ 2 + (1 / Real.sqrt δ) * ‖D.efunc j x - φ x‖ ^ 2 -
          2 * (‖D.efunc i x‖ * ‖D.efunc j x - φ x‖) := by
          field_simp [hsr]; rw [Real.sq_sqrt ha.le]; ring
        have h1 : (1 / Real.sqrt δ) / 2 = 1 / (2 * Real.sqrt δ) := by field_simp [ha.ne']
        rw [← h1]; linarith
      change _ ≤ ∫ x, ((Real.sqrt δ / 2) * ‖D.efunc i x‖ ^ 2 + (1 / (2 * Real.sqrt δ)) * ‖D.efunc j x - φ x‖ ^ 2) at hmono
      rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, he1, mul_one] at hmono
      have h2 : (1 / (2 * Real.sqrt δ)) * ∫ x, ‖D.efunc j x - φ x‖ ^ 2 ≤ (1 / (2 * Real.sqrt δ)) * δ :=
        mul_le_mul_of_nonneg_left hL2_diff (by positivity)
      have h3 : Real.sqrt δ / 2 + (1 / (2 * Real.sqrt δ)) * δ = Real.sqrt δ := by
        field_simp [ha.ne']; rw [Real.sq_sqrt hδ_pos.le]; ring
      linarith
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (le_of_eq (by congr 1; ext x; rw [norm_mul, norm_star])).trans hcs_L2
  rw [dist_eq_norm]
  have htri : (∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) -
      (if i = j then (D.eig i : ℂ) else 0) =
      ((∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O (D.efunc j) p) -
        (∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i) p) * pwTransform O φ p)) +
      ((D.eig i : ℂ) * (∫ x, star (D.efunc i x) * φ x) - (if i = j then (D.eig i : ℂ) else 0)) := by
    rw [hweak_eq]; ring
  rw [htri]
  calc ‖_ + _‖ ≤ Real.sqrt (D.eig i) * Real.sqrt δ + D.eig i * Real.sqrt δ :=
        (norm_add_le _ _).trans (add_le_add hdiff_norm hrhs_diff)
    _ ≤ M * Real.sqrt δ := by
        have hsd : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
        dsimp only [M]; nlinarith
    _ = ε := by
        dsimp only [δ]
        rw [Real.sqrt_sq (div_pos hε hM_pos).le, mul_div_cancel₀ _ hM_pos.ne']

/-- Unit-norm coefficient vector orthogonal to `k` linear constraints (for Rayleigh–Ritz approximation). -/
private lemma exists_orth_unit_comb {k : ℕ} (M : Fin k → Fin (k + 1) → ℂ) :
    ∃ c : Fin (k + 1) → ℂ, (∑ i : Fin (k + 1), ‖c i‖ ^ 2 = 1) ∧
      ∀ j : Fin k, ∑ i : Fin (k + 1), c i * M j i = 0 := by
  let T : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    { toFun := fun c j => ∑ i : Fin (k + 1), c i * M j i
      map_add' := fun c₁ c₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hrk := LinearMap.finrank_range_add_finrank_ker T
    rw [hbot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
    have hle : Module.finrank ℂ (LinearMap.range T) ≤ k := by
      have := Submodule.finrank_le (LinearMap.range T)
      simpa [Module.finrank_pi, Fintype.card_fin] using this
    omega
  obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let S₀ : ℝ := ∑ i : Fin (k + 1), ‖c₀ i‖ ^ 2
  have hS₀_pos : 0 < S₀ := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), c₀ i₀ ≠ 0 := Function.ne_iff.mp hc₀_ne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
      (Finset.single_le_sum (f := fun i : Fin (k + 1) => ‖c₀ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
  let c : Fin (k + 1) → ℂ := fun i => ((1 / Real.sqrt S₀ : ℝ) : ℂ) * c₀ i
  refine ⟨c, ?_, ?_⟩
  · have hsq : (1 / Real.sqrt S₀) ^ 2 * S₀ = 1 := by
      have hne : Real.sqrt S₀ ≠ 0 := (Real.sqrt_pos.mpr hS₀_pos).ne'
      field_simp [hne]; exact (Real.sq_sqrt hS₀_pos.le).symm
    calc ∑ i : Fin (k + 1), ‖c i‖ ^ 2
        = ∑ i : Fin (k + 1), (1 / Real.sqrt S₀) ^ 2 * ‖c₀ i‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [c, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
      _ = (1 / Real.sqrt S₀) ^ 2 * S₀ := by rw [← Finset.mul_sum]
      _ = 1 := hsq
  · intro j
    have h0 : T c₀ j = 0 := congrFun (LinearMap.mem_ker.mp hc₀_mem) j
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at h0
    simp only [c, mul_assoc, ← Finset.mul_sum, h0, mul_zero]

/-- Linearity of `pwTransform` over finite linear combinations. -/
private lemma pwTransform_finset_comb {d k : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (c : Fin (k + 1) → ℂ) (g : Fin (k + 1) → Euc d → ℂ) (hg : ∀ i, MemLp (g i) 2 volume) (p : Euc d) :
    pwTransform O (fun x => ∑ i : Fin (k + 1), c i * g i x) p =
      ∑ i : Fin (k + 1), c i * pwTransform O (g i) p := by
  have hInt_i : ∀ i : Fin (k + 1), Integrable (fun x => star (planeWave O p x) * (c i * g i x)) volume :=
    fun i => (star_planeWave_memLp hO p).integrable_mul ((hg i).const_mul (c i))
  unfold pwTransform
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hInt_i i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]; congr 1; ext x; ring

/-- `L²` norm and kinetic energy of a unit combination
`Ψ = ∑_{i ≤ k} c_i ψ_i` of the first `k + 1` eigenfunctions of `D`. -/
private lemma comb_efunc_norm_and_kinetic {d k : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O) (c : Fin (k + 1) → ℂ) (hc_norm : ∑ i : Fin (k + 1), ‖c i‖ ^ 2 = 1) :
    let Ψ : Euc d → ℂ := fun x => ∑ i : Fin (k + 1), c i * D.efunc i.1 x
    (∫ x : Euc d, ‖Ψ x‖ ^ 2 = 1) ∧
    Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) volume ∧
    (∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) ≤ D.eig k := by
  intro Ψ
  have hΨ_L2 : MemLp Ψ 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => (D.efunc_memLp i.1).const_mul (c i)
  have hΨ_norm_sq : ∫ x : Euc d, ‖Ψ x‖ ^ 2 = 1 := by
    have hsq_int : Integrable (fun x => ‖Ψ x‖ ^ 2) volume := hΨ_L2.integrable_norm_pow (by norm_num)
    have hcast : ((∫ x, ‖Ψ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [show ((∫ x, ‖Ψ x‖ ^ 2 : ℝ) : ℂ) = ∫ x, star (Ψ x) * Ψ x from by
        rw [show ((∫ x, ‖Ψ x‖ ^ 2 : ℝ) : ℂ) = ∫ x, ((‖Ψ x‖ ^ 2 : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hsq_int).symm]
        congr 1; ext x; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      have hexp : (fun x => star (Ψ x) * Ψ x) =
          fun x => ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            (star (c i) * c j) * (star (D.efunc i.1 x) * D.efunc j.1 x) := by
        ext x
        dsimp only [Ψ]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul']; ring
      have hint_ij : ∀ (i j : Fin (k + 1)),
          Integrable (fun x => (star (c i) * c j) * (star (D.efunc i.1 x) * D.efunc j.1 x)) volume := fun i j =>
        (((D.efunc_memLp i.1).mono (continuous_star.comp_aestronglyMeasurable
          (D.efunc_memLp i.1).aestronglyMeasurable) (Eventually.of_forall fun _ => by simp)).integrable_mul
          (D.efunc_memLp j.1)).const_mul _
      rw [hexp, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_ij i j))]
      calc ∑ i : Fin (k + 1), ∫ x, ∑ j : Fin (k + 1), (star (c i) * c j) * (star (D.efunc i.1 x) * D.efunc j.1 x)
          = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
              (star (c i) * c j) * ∫ x, star (D.efunc i.1 x) * D.efunc j.1 x := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finsetSum _ (fun j _ => hint_ij i j)]
              refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
        _ = ∑ i : Fin (k + 1), ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · rw [D.efunc_orthonormal i.1 i.1]
                simp only [↓reduceIte, mul_one]
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              · intro j _ hji
                have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm
                rw [D.efunc_orthonormal i.1 j.1, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ = ((∑ i : Fin (k + 1), ‖c i‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
        _ = 1 := by rw [hc_norm, Complex.ofReal_one]
    exact Complex.ofReal_injective (by simpa using hcast)
  have hpw_Ψ : ∀ p, pwTransform O Ψ p = ∑ i : Fin (k + 1), c i * pwTransform O (D.efunc i.1) p :=
    fun p => pwTransform_finset_comb hO c (fun i => D.efunc i.1) (fun i => D.efunc_memLp i.1) p
  have hexp_c : ∀ p, (((‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        (star (c i) * c j) *
          (((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i.1) p) * pwTransform O (D.efunc j.1) p) := by
    intro p
    rw [Complex.ofReal_mul, show ((‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ) =
        star (pwTransform O Ψ p) * pwTransform O Ψ p from by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      hpw_Ψ p, star_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']; ring
  have hint_ij : ∀ i j : Fin (k + 1),
      Integrable (fun p => (star (c i) * c j) *
        (((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i.1) p) * pwTransform O (D.efunc j.1) p)) volume :=
    fun i j => (dirichlet_kinetic_inner_efunc hO D i.1 j.1).1.const_mul _
  have hInt_c : Integrable (fun p => ((‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ)) volume := by
    simp_rw [hexp_c]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
  have hInt_r : Integrable (fun p => ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) volume := by
    have := Complex.reCLM.integrable_comp hInt_c
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  refine ⟨hΨ_norm_sq, hInt_r, ?_⟩
  have heq_c : ((∫ p, ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin (k + 1), ‖c i‖ ^ 2 * D.eig i.1 : ℝ) : ℂ) := by
    rw [show ((∫ p, ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ) =
        ∫ p, ((‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm hInt_r).symm]
    simp_rw [hexp_c]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_ij i j))]
    calc ∑ i : Fin (k + 1), ∫ p, ∑ j : Fin (k + 1), (star (c i) * c j) *
            (((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i.1) p) * pwTransform O (D.efunc j.1) p)
        = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), (star (c i) * c j) *
            ∫ p, ((‖p‖ ^ 2 : ℝ) : ℂ) * star (pwTransform O (D.efunc i.1) p) * pwTransform O (D.efunc j.1) p := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finsetSum _ (fun j _ => hint_ij i j)]
            refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      _ = ∑ i : Fin (k + 1), (((‖c i‖ ^ 2 * D.eig i.1 : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [(dirichlet_kinetic_inner_efunc hO D i.1 i.1).2]
              simp only [↓reduceIte]
              rw [Complex.ofReal_mul, mul_comm (star (c i)), Complex.star_def, Complex.mul_conj,
                Complex.normSq_eq_norm_sq]
            · intro j _ hji
              have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h).symm
              rw [(dirichlet_kinetic_inner_efunc hO D i.1 j.1).2,
                ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
      _ = _ := (Complex.ofReal_sum _ _).symm
  have heq_r : ∫ p, ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2 = ∑ i : Fin (k + 1), ‖c i‖ ^ 2 * D.eig i.1 :=
    Complex.ofReal_injective heq_c
  rw [heq_r]
  calc ∑ i : Fin (k + 1), ‖c i‖ ^ 2 * D.eig i.1
      ≤ ∑ i : Fin (k + 1), ‖c i‖ ^ 2 * D.eig k :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (D.eig_mono (Nat.lt_succ_iff.mp i.2)) (sq_nonneg _)
    _ = (∑ i : Fin (k + 1), ‖c i‖ ^ 2) * D.eig k := (Finset.sum_mul _ _ _).symm
    _ = D.eig k := by rw [hc_norm, one_mul]

/-- Perturbation of `L²` norm and kinetic energy under
an `H¹` approximation error `≤ η²`. -/
private lemma rayleigh_perturb_bounds {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    {Ψ Φ : Euc d → ℂ} (hΨ_L2 : MemLp Ψ 2 volume) (hΦ_L2 : MemLp Φ 2 volume)
    (hΨ_supp_O : ∀ x, x ∉ O → Ψ x = 0) (hΦ_supp_O : ∀ x, x ∉ O → Φ x = 0)
    {E η : ℝ} (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hΨ_norm_sq : ∫ x : Euc d, ‖Ψ x‖ ^ 2 = 1)
    (hΨ_kin_int : Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) volume)
    (hΨ_kin_le : (∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) ≤ E)
    (hΦ_kin_int : Integrable (fun p : Euc d => ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2) volume)
    (hH1_diff_int : Integrable (fun p : Euc d =>
      (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) volume)
    (hH1_diff_le : (∫ p : Euc d, (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) ≤ η ^ 2) :
    ((1 - η) ^ 2 ≤ ∫ x : Euc d, ‖Φ x‖ ^ 2) ∧
    ((∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2) ≤ (1 + η) * E + (1 + 1 / η) * η ^ 2) := by
  have hsub_pw_ΨΦ : ∀ p, pwTransform O (Ψ - Φ) p = pwTransform O Ψ p - pwTransform O Φ p := fun p => by
    unfold pwTransform
    simp_rw [Pi.sub_apply, mul_sub]
    exact integral_sub ((star_planeWave_memLp hO p).integrable_mul hΨ_L2)
      ((star_planeWave_memLp hO p).integrable_mul hΦ_L2)
  constructor
  · have hdiff_L2 : ∫ x : Euc d, ‖Ψ x - Φ x‖ ^ 2 ≤ η ^ 2 := by
      obtain ⟨hInt_d, hEq_d⟩ := plancherel_L2_support_O hO (hΨ_L2.sub hΦ_L2)
        (fun x hx => by simp [hΨ_supp_O x hx, hΦ_supp_O x hx])
      change ∫ x, ‖(Ψ - Φ) x‖ ^ 2 ≤ η ^ 2
      rw [← hEq_d]
      have hInt_d' : Integrable (fun p => ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) volume := by
        simpa only [hsub_pw_ΨΦ] using hInt_d
      calc (∫ p, ‖pwTransform O (Ψ - Φ) p‖ ^ 2)
          = ∫ p, ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2 := by congr 1; ext p; rw [hsub_pw_ΨΦ]
        _ ≤ ∫ p, (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2 :=
            integral_mono hInt_d' hH1_diff_int fun p => by
              nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O Ψ p - pwTransform O Φ p‖]
        _ ≤ η ^ 2 := hH1_diff_le
    have hyoung : ∀ x : Euc d, ‖Ψ x‖ ^ 2 ≤ (1 / (1 - η)) * ‖Φ x‖ ^ 2 + (1 / η) * ‖Ψ x - Φ x‖ ^ 2 := by
      intro x
      have htri : ‖Ψ x‖ ≤ ‖Φ x‖ + ‖Ψ x - Φ x‖ := by
        have : Ψ x = Φ x + (Ψ x - Φ x) := by ring
        calc ‖Ψ x‖ = ‖Φ x + (Ψ x - Φ x)‖ := by rw [← this]
          _ ≤ ‖Φ x‖ + ‖Ψ x - Φ x‖ := norm_add_le _ _
      have hsq : ‖Ψ x‖ ^ 2 ≤ (‖Φ x‖ + ‖Ψ x - Φ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h1η : 0 < 1 - η := by linarith
      have halg : (1 / (1 - η)) * ‖Φ x‖ ^ 2 + (1 / η) * ‖Ψ x - Φ x‖ ^ 2 - (‖Φ x‖ + ‖Ψ x - Φ x‖) ^ 2 =
          (η * ‖Φ x‖ - (1 - η) * ‖Ψ x - Φ x‖) ^ 2 / (η * (1 - η)) := by
        field_simp [hη_pos.ne', h1η.ne']; ring
      have hnn : 0 ≤ (η * ‖Φ x‖ - (1 - η) * ‖Ψ x - Φ x‖) ^ 2 / (η * (1 - η)) :=
        div_nonneg (sq_nonneg _) (mul_pos hη_pos h1η).le
      linarith
    have hInt_Φ2 : Integrable (fun x => (1 / (1 - η)) * ‖Φ x‖ ^ 2) volume :=
      (hΦ_L2.integrable_norm_pow (by norm_num)).const_mul _
    have hInt_D2 : Integrable (fun x => (1 / η) * ‖Ψ x - Φ x‖ ^ 2) volume :=
      ((hΨ_L2.sub hΦ_L2).integrable_norm_pow (by norm_num)).const_mul _
    have hInt_Ψ2 : Integrable (fun x => ‖Ψ x‖ ^ 2) volume := hΨ_L2.integrable_norm_pow (by norm_num)
    have hmono := integral_mono hInt_Ψ2 (hInt_Φ2.add hInt_D2) hyoung
    change ∫ x, ‖Ψ x‖ ^ 2 ≤ ∫ x, ((1 / (1 - η)) * ‖Φ x‖ ^ 2 + (1 / η) * ‖Ψ x - Φ x‖ ^ 2) at hmono
    rw [hΨ_norm_sq, integral_add hInt_Φ2 hInt_D2, integral_const_mul, integral_const_mul] at hmono
    have h1 : (1 / η) * ∫ x, ‖Ψ x - Φ x‖ ^ 2 ≤ (1 / η) * η ^ 2 :=
      mul_le_mul_of_nonneg_left hdiff_L2 (by positivity)
    have h2 : (1 / η) * η ^ 2 = η := by field_simp [hη_pos.ne']
    have h1η : 0 < 1 - η := by linarith
    have h3 : 1 - η ≤ (1 / (1 - η)) * ∫ x, ‖Φ x‖ ^ 2 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 h1η.le
    have h5 : (1 - η) * ((1 / (1 - η)) * ∫ x, ‖Φ x‖ ^ 2) = ∫ x, ‖Φ x‖ ^ 2 := by
      field_simp [h1η.ne']
    linarith
  · have hdiff_kin : Integrable (fun p => ‖p‖ ^ 2 * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) volume := by
      have hrat : Continuous (fun p : Euc d => ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) :=
        (continuous_norm.pow 2).div (continuous_const.add (continuous_norm.pow 2)) (fun p => by positivity)
      refine hH1_diff_int.mono'
        ((hrat.aestronglyMeasurable.mul hH1_diff_int.aestronglyMeasurable).congr
          (Eventually.of_forall fun p => by
            simp only [Pi.mul_apply]
            have hp : 0 < 1 + ‖p‖ ^ 2 := by positivity
            field_simp [hp.ne']))
        (Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O Ψ p - pwTransform O Φ p‖])
    have hdiff_kin_le : (∫ p, ‖p‖ ^ 2 * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) ≤ η ^ 2 :=
      le_trans (integral_mono hdiff_kin hH1_diff_int fun p => by
        nlinarith [sq_nonneg ‖p‖, sq_nonneg ‖pwTransform O Ψ p - pwTransform O Φ p‖]) hH1_diff_le
    have hyoung : ∀ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2 ≤
        (1 + η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) +
          (1 + 1 / η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) := by
      intro p
      have htri : ‖pwTransform O Φ p‖ ≤ ‖pwTransform O Ψ p‖ + ‖pwTransform O Ψ p - pwTransform O Φ p‖ := by
        have : pwTransform O Φ p = pwTransform O Ψ p - (pwTransform O Ψ p - pwTransform O Φ p) := by ring
        calc ‖pwTransform O Φ p‖ = ‖pwTransform O Ψ p - (pwTransform O Ψ p - pwTransform O Φ p)‖ := by rw [← this]
          _ ≤ ‖pwTransform O Ψ p‖ + ‖pwTransform O Ψ p - pwTransform O Φ p‖ := norm_sub_le _ _
      have hsq : ‖pwTransform O Φ p‖ ^ 2 ≤ (‖pwTransform O Ψ p‖ + ‖pwTransform O Ψ p - pwTransform O Φ p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have halg : (1 + η) * ‖pwTransform O Ψ p‖ ^ 2 +
          (1 + 1 / η) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2 -
          (‖pwTransform O Ψ p‖ + ‖pwTransform O Ψ p - pwTransform O Φ p‖) ^ 2 =
          (η * ‖pwTransform O Ψ p‖ - ‖pwTransform O Ψ p - pwTransform O Φ p‖) ^ 2 / η := by
        field_simp [hη_pos.ne']; ring
      have hnn : 0 ≤ (η * ‖pwTransform O Ψ p‖ - ‖pwTransform O Ψ p - pwTransform O Φ p‖) ^ 2 / η :=
        div_nonneg (sq_nonneg _) hη_pos.le
      nlinarith [sq_nonneg ‖p‖]
    have hI1 : Integrable (fun p => (1 + η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2)) volume :=
      hΨ_kin_int.const_mul (1 + η)
    have hI2 : Integrable (fun p => (1 + 1 / η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2)) volume :=
      hdiff_kin.const_mul (1 + 1 / η)
    have hmono := integral_mono hΦ_kin_int (hI1.add hI2) hyoung
    change _ ≤ ∫ p, ((1 + η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p‖ ^ 2) +
        (1 + 1 / η) * (‖p‖ ^ 2 * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2)) at hmono
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left hΨ_kin_le (by positivity : 0 ≤ 1 + η)
    have h2 := mul_le_mul_of_nonneg_left hdiff_kin_le (by positivity : 0 ≤ 1 + 1 / η)
    linarith

/-- **Rayleigh–Ritz domain-monotonicity approximation lemma**:
Given `D : DirichletSpectrumData d O`, `N : ℕ`, and `δ > 0`, there is a compact subset `K ⊆ O`
such that for EVERY finite-volume open set `U` with `K ⊆ U ⊆ O` and EVERY
`DU : DirichletSpectrumData d U`, `DU.eig k ≤ D.eig k + δ` for all `k < N`. -/
private lemma exists_compact_eig_approx {d : ℕ} {O : Set (Euc d)} (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O) (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (Euc d), IsCompact K ∧ K ⊆ O ∧
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U → K ⊆ U → U ⊆ O →
        ∀ (DU : DirichletSpectrumData d U) (k : ℕ), k < N →
          DU.eig k ≤ D.eig k + δ := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · exact ⟨∅, isCompact_empty, Set.empty_subset _, fun _ _ _ _ _ _ hk => (Nat.not_lt_zero _ hk).elim⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
  let E_max : ℝ := ∑ i ∈ Finset.range N, D.eig i
  have hE_max_ge : ∀ k < N, D.eig k ≤ E_max := fun k hk =>
    Finset.single_le_sum (fun i _ => (D.eig_pos i).le) (Finset.mem_range.mpr hk)
  have hE_max_nn : 0 ≤ E_max := Finset.sum_nonneg fun i _ => (D.eig_pos i).le
  let Cη : ℝ := 2 * Real.sqrt E_max + 4 * E_max + 2
  have hCη_pos : 0 < Cη := by positivity
  let η : ℝ := min (1 / 4) (δ / (4 * Cη))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_δ : η ≤ δ / (4 * Cη) := min_le_right _ _
  let ε : ℝ := (η / (N : ℝ)) ^ 2
  have hε_pos : 0 < ε := sq_pos_of_pos (div_pos hη_pos hN_pos)
  have hex : ∀ i : Fin N, ∃ φ : Euc d → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      Integrable (fun p : Euc d => (1 + ‖p‖ ^ 2) *
        ‖pwTransform O (D.efunc i.1) p - pwTransform O φ p‖ ^ 2) ∧
      (∫ p : Euc d, (1 + ‖p‖ ^ 2) *
        ‖pwTransform O (D.efunc i.1) p - pwTransform O φ p‖ ^ 2) < ε :=
    fun i => D.efunc_mem_H10 i.1 ε hε_pos
  choose φ hφ_cd hφ_cpt hφ_supp hφ_int hφ_lt using hex
  let K : Set (Euc d) := ⋃ i : Fin N, tsupport (φ i)
  have hK_cpt : IsCompact K := isCompact_iUnion fun i => hφ_cpt i
  have hK_sub : K ⊆ O := Set.iUnion_subset fun i => hφ_supp i
  refine ⟨K, hK_cpt, hK_sub, fun U hU hKU hUO DU k hk => ?_⟩
  obtain ⟨c, hc_norm, hc_orth⟩ := exists_orth_unit_comb
    (fun (j : Fin k) (i : Fin (k + 1)) => ∫ x : Euc d, star (DU.efunc j.1 x) * φ ⟨i.1, by omega⟩ x)
  let Φ : Euc d → ℂ := fun x => ∑ i : Fin (k + 1), c i * φ ⟨i.1, by omega⟩ x
  let Ψ : Euc d → ℂ := fun x => ∑ i : Fin (k + 1), c i * D.efunc i.1 x
  have hΦ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ :=
    ContDiff.sum fun i _ => contDiff_const.mul (hφ_cd ⟨i.1, by omega⟩)
  have hΦ_cpt : HasCompactSupport Φ := by
    have hΦ_eq : Φ = ∑ i : Fin (k + 1), fun x => c i * φ ⟨i.1, by omega⟩ x := by
      ext x; simp [Φ]
    rw [hΦ_eq]
    exact HasCompactSupport.finset_sum fun i _ => (hφ_cpt ⟨i.1, by omega⟩).mul_left
  have hΦ_tsupp_sub : tsupport Φ ⊆ U := by
    refine Set.Subset.trans ?_ hKU
    have hsub : Function.support Φ ⊆ K := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : x ∉ tsupport (φ ⟨i.1, by omega⟩) := fun h => hnot (Set.mem_iUnion.mpr ⟨⟨i.1, by omega⟩, h⟩)
      rw [image_eq_zero_of_notMem_tsupport hi, mul_zero]
    exact closure_minimal hsub hK_cpt.isClosed
  have hΦ_supp_U : ∀ x, x ∉ U → Φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hΦ_tsupp_sub h))
  have hΦ_supp_O : ∀ x, x ∉ O → Φ x = 0 := fun x hx => hΦ_supp_U x (fun h => hx (hUO h))
  have hΦ_L2 : MemLp Φ 2 volume := (hΦ_cpt.toSchwartzMap hΦ_cd).memLp 2 volume
  have hΨ_L2 : MemLp Ψ 2 volume :=
    memLp_finsetSum Finset.univ fun i _ => (D.efunc_memLp i.1).const_mul (c i)
  have hΨ_supp_O : ∀ x, x ∉ O → Ψ x = 0 := fun x hx =>
    Finset.sum_eq_zero fun i _ => by rw [D.efunc_support i.1 x hx, mul_zero]
  have hΦ_orth : ∀ j < k, (∫ x : Euc d, star (DU.efunc j x) * Φ x) = 0 := by
    intro j hj
    have hstar : MemLp (fun x => star (DU.efunc j x)) 2 volume :=
      (DU.efunc_memLp j).mono (continuous_star.comp_aestronglyMeasurable (DU.efunc_memLp j).aestronglyMeasurable)
        (Eventually.of_forall fun _ => by simp)
    have hInt_i : ∀ i : Fin (k + 1), Integrable (fun x => star (DU.efunc j x) * (c i * φ ⟨i.1, by omega⟩ x)) volume :=
      fun i => hstar.integrable_mul (((hφ_cpt ⟨i.1, by omega⟩).toSchwartzMap (hφ_cd ⟨i.1, by omega⟩)).memLp 2 volume |>.const_mul (c i))
    have heq : (fun x => star (DU.efunc j x) * Φ x) =
        fun x => ∑ i : Fin (k + 1), star (DU.efunc j x) * (c i * φ ⟨i.1, by omega⟩ x) := by
      ext x; simp only [Φ, Finset.mul_sum]
    rw [heq, integral_finsetSum _ (fun i _ => hInt_i i)]
    have hrew : ∀ i : Fin (k + 1),
        (∫ x, star (DU.efunc j x) * (c i * φ ⟨i.1, by omega⟩ x)) =
          c i * ∫ x, star (DU.efunc j x) * φ ⟨i.1, by omega⟩ x := fun i => by
      rw [← integral_const_mul]; congr 1; ext x; ring
    simp_rw [hrew]
    exact hc_orth ⟨j, hj⟩
  obtain ⟨hInt_Φ_kin_U, hSum_DU⟩ := dirichlet_kinetic_parseval_smooth hU DU hΦ_cd hΦ_cpt hΦ_tsupp_sub
  have hpw_UO : ∀ p, pwTransform U Φ p = pwTransform O Φ p := fun p => pwTransform_congr_set hUO hΦ_supp_U p
  have hInt_Φ_kin : Integrable (fun p => ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2) volume := by
    simpa only [hpw_UO] using hInt_Φ_kin_U
  have hRQ_lb : DU.eig k * (∫ x : Euc d, ‖Φ x‖ ^ 2) ≤
      ∫ p : Euc d, ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2 := by
    have hcomp := (DU.efunc_complete Φ hΦ_L2 hΦ_supp_U).mul_left (DU.eig k)
    have hSum_DU' : HasSum (fun j => DU.eig j * ‖∫ x, star (DU.efunc j x) * Φ x‖ ^ 2)
        (∫ p, ‖p‖ ^ 2 * ‖pwTransform O Φ p‖ ^ 2) := by
      simpa only [hpw_UO] using hSum_DU
    refine hasSum_le (fun j => ?_) hcomp hSum_DU'
    by_cases hjk : j < k
    · rw [hΦ_orth j hjk]; simp
    · exact mul_le_mul_of_nonneg_right (DU.eig_mono (Nat.le_of_not_lt hjk)) (sq_nonneg _)
  have hpw_diff_lin : ∀ p : Euc d,
      pwTransform O Ψ p - pwTransform O Φ p =
        ∑ i : Fin (k + 1), c i * (pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p) := by
    intro p
    rw [pwTransform_finset_comb hO c (fun i => D.efunc i.1) (fun i => D.efunc_memLp i.1) p,
      pwTransform_finset_comb hO c (fun i => φ ⟨i.1, by omega⟩)
        (fun i => ((hφ_cpt ⟨i.1, by omega⟩).toSchwartzMap (hφ_cd ⟨i.1, by omega⟩)).memLp 2 volume) p,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpw_cs : ∀ p : Euc d,
      ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2 ≤
        ∑ i : Fin (k + 1), ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ ^ 2 := by
    intro p
    rw [hpw_diff_lin p]
    have h1 : ‖∑ i : Fin (k + 1), c i * (pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p)‖ ≤
        ∑ i : Fin (k + 1), ‖c i‖ * ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1)))
      (fun i => ‖c i‖) (fun i => ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖)
    rw [hc_norm, one_mul] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
  have hsub_pw_ΨΦ : ∀ p, pwTransform O (Ψ - Φ) p = pwTransform O Ψ p - pwTransform O Φ p := fun p => by
    unfold pwTransform
    simp_rw [Pi.sub_apply, mul_sub]
    exact integral_sub ((star_planeWave_memLp hO p).integrable_mul hΨ_L2)
      ((star_planeWave_memLp hO p).integrable_mul hΦ_L2)
  have hH1_diff_int : Integrable (fun p : Euc d =>
      (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) volume := by
    have hsum_int : Integrable (fun p : Euc d =>
        ∑ i : Fin (k + 1), (1 + ‖p‖ ^ 2) *
          ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ ^ 2) volume :=
      integrable_finsetSum _ fun i _ => hφ_int ⟨i.1, by omega⟩
    have hpl := (plancherel_L2_support_O hO (hΨ_L2.sub hΦ_L2)
      (fun x hx => by simp [hΨ_supp_O x hx, hΦ_supp_O x hx])).1
    have hpl' : Integrable (fun p => ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) volume := by
      simpa only [hsub_pw_ΨΦ] using hpl
    refine hsum_int.mono'
      ((continuous_const.add (continuous_norm.pow 2)).aestronglyMeasurable.mul hpl'.aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (by positivity), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpw_cs p) (by positivity)
  have hH1_diff_le : (∫ p : Euc d, (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2) ≤ η ^ 2 := by
    have hsum_int : Integrable (fun p : Euc d =>
        ∑ i : Fin (k + 1), (1 + ‖p‖ ^ 2) *
          ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ ^ 2) volume :=
      integrable_finsetSum _ fun i _ => hφ_int ⟨i.1, by omega⟩
    calc (∫ p, (1 + ‖p‖ ^ 2) * ‖pwTransform O Ψ p - pwTransform O Φ p‖ ^ 2)
        ≤ ∫ p, ∑ i : Fin (k + 1), (1 + ‖p‖ ^ 2) *
            ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ ^ 2 :=
          integral_mono hH1_diff_int hsum_int fun p => by
            rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hpw_cs p) (by positivity)
      _ = ∑ i : Fin (k + 1), ∫ p, (1 + ‖p‖ ^ 2) *
            ‖pwTransform O (D.efunc i.1) p - pwTransform O (φ ⟨i.1, by omega⟩) p‖ ^ 2 :=
          integral_finsetSum _ fun i _ => hφ_int ⟨i.1, by omega⟩
      _ ≤ ∑ _i : Fin (k + 1), ε := Finset.sum_le_sum fun i _ => (hφ_lt ⟨i.1, by omega⟩).le
      _ = ((k + 1 : ℕ) : ℝ) * ε := by simp
      _ ≤ (N : ℝ) * ((η / (N : ℝ)) ^ 2) := by
          have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
          exact mul_le_mul_of_nonneg_right hkN hε_pos.le
      _ ≤ η ^ 2 := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN_ne
          have hrew : (N : ℝ) * (η / (N : ℝ)) ^ 2 = η ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']
          rw [hrew]; exact div_le_self (sq_nonneg _) hN1
  obtain ⟨hΨ_norm_sq, hΨ_kin_int, hΨ_kin_le⟩ := comb_efunc_norm_and_kinetic hO D c hc_norm
  obtain ⟨hΦ_L2_ge, hΦ_kin_le⟩ := rayleigh_perturb_bounds hO hΨ_L2 hΦ_L2 hΨ_supp_O hΦ_supp_O
    hη_pos (by linarith) hΨ_norm_sq hΨ_kin_int hΨ_kin_le hInt_Φ_kin hH1_diff_int hH1_diff_le
  have hden_pos : 0 < (1 - η) ^ 2 := sq_pos_of_pos (by linarith)
  have h1 : DU.eig k * (1 - η) ^ 2 ≤ (1 + η) * D.eig k + (1 + 1 / η) * η ^ 2 := by
    have hmul : DU.eig k * (1 - η) ^ 2 ≤ DU.eig k * ∫ x, ‖Φ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hΦ_L2_ge (DU.eig_pos k).le
    linarith
  have hsimp : (1 + 1 / η) * η ^ 2 = η ^ 2 + η := by field_simp [hη_pos.ne']
  rw [hsimp] at h1
  have hbound_num : (1 + η) * D.eig k + (η ^ 2 + η) ≤ (D.eig k + δ) * (1 - η) ^ 2 := by
    have hEk : D.eig k ≤ E_max := hE_max_ge k hk
    have hEk_nn : 0 ≤ D.eig k := (D.eig_pos k).le
    have h1η_sq : (9 / 16 : ℝ) ≤ (1 - η) ^ 2 := by nlinarith
    have hC_ge : 3 * D.eig k + 2 ≤ Cη := by dsimp only [Cη]; linarith [Real.sqrt_nonneg E_max]
    have hη_C : η * Cη ≤ δ / 4 := by
      have := mul_le_mul_of_nonneg_right hη_le_δ hCη_pos.le
      have hcancel : δ / (4 * Cη) * Cη = δ / 4 := by field_simp [hCη_pos.ne']
      linarith
    have hdiff : (D.eig k + δ) * (1 - η) ^ 2 - ((1 + η) * D.eig k + (η ^ 2 + η)) =
        δ * (1 - η) ^ 2 - η * (3 * D.eig k + 1 + η - η * D.eig k) := by ring
    have hterm1 : δ * (9 / 16 : ℝ) ≤ δ * (1 - η) ^ 2 := mul_le_mul_of_nonneg_left h1η_sq hδ.le
    have hterm2 : η * (3 * D.eig k + 1 + η - η * D.eig k) ≤ η * Cη :=
      mul_le_mul_of_nonneg_left (by nlinarith) hη_pos.le
    linarith
  exact le_of_mul_le_mul_right (le_trans h1 hbound_num) hden_pos

/-! ### 2. Bounded exhaustion: Faber–Krahn and Krahn–Szegő on all finite-volume open sets -/

private lemma equivRadius_mono {d : ℕ} (_hd : 1 ≤ d) {U O : Set (Euc d)}
    (_hU : IsFiniteVolOpen U) (hO : IsFiniteVolOpen O) (hUO : U ⊆ O) :
    equivRadius U ≤ equivRadius O := by
  unfold equivRadius
  have hub : 0 < unitBallVol d := unitBallVol_pos d
  have hvol_le : vol U ≤ vol O := ENNReal.toReal_mono hO.2.2.ne (measure_mono hUO)
  have hvolU_nn : 0 ≤ vol U := ENNReal.toReal_nonneg
  exact Real.rpow_le_rpow (div_nonneg hvolU_nn hub.le)
    (div_le_div_of_nonneg_right hvol_le hub.le) (by positivity)

/-- **Faber–Krahn inequality on every finite-volume open set `O ⊂ ℝ^d` (`d ≥ 2`)**,
proved by bounded exhaustion `U_R = O ∩ B_R` from `LowEigenvalueClassicalData.faber_krahn`. -/
theorem faber_krahn_general (L : LowEigenvalueClassicalData) (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O) (D : DirichletSpectrumData d O) :
    (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤ D.eig 0 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨K, hK_cpt, hKO, hK_approx⟩ := exists_compact_eig_approx hO D 1 δ hδ
  have hO_ne : O.Nonempty := nonempty_of_measure_ne_zero hO.2.1.ne'
  obtain ⟨x₀, hx₀⟩ := hO_ne
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO.1 x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_ball (0 : Euc d)
  let R : ℝ := max (max R₀ 1) (‖x₀‖ + ρ + 1)
  let U : Set (Euc d) := O ∩ Metric.ball (0 : Euc d) R
  have hU_sub : U ⊆ O := Set.inter_subset_left
  have hKU : K ⊆ U := fun x hx =>
    ⟨hKO hx, Metric.ball_subset_ball (le_trans (le_max_left _ _) (le_max_left _ _)) (hR₀ hx)⟩
  have hball_U : Metric.ball x₀ ρ ⊆ U := fun x hx => by
    refine ⟨hρ_sub hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      have : x = (x - x₀) + x₀ := by abel
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [← this]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    have h3 : ‖x₀‖ + ρ + 1 ≤ R := le_max_right _ _
    linarith
  have hU_open : IsFiniteVolOpen U :=
    ⟨hO.1.inter Metric.isOpen_ball,
      lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hρ_pos) (measure_mono hball_U),
      lt_of_le_of_lt (measure_mono hU_sub) hO.2.2⟩
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  obtain ⟨DU⟩ := L.dirichlet_spectrum_exists d hd U hU_open hU_bdd
  have hfk_U := L.faber_krahn d hd U hU_open hU_bdd DU
  have hR_mono : equivRadius U ≤ equivRadius O := equivRadius_mono (by omega) hU_open hO hU_sub
  have hRU_pos : 0 < equivRadius U := equivRadius_pos (by omega) hU_open
  have hfrac_le : (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤
      (L.besselJFirstZero d) ^ 2 / (equivRadius U) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hRU_pos)
      (pow_le_pow_left₀ hRU_pos.le hR_mono 2)
  exact le_trans hfrac_le (le_trans hfk_U (hK_approx U hU_open hKU hU_sub DU 0 Nat.zero_lt_one))

/-- **Krahn–Szegő inequality on every finite-volume open set `O ⊂ ℝ^d` (`d ≥ 2`)**,
proved by bounded exhaustion `U_R = O ∩ B_R` from `LowEigenvalueClassicalData.krahn_szego`. -/
theorem krahn_szego_general (L : LowEigenvalueClassicalData) (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O) (D : DirichletSpectrumData d O) :
    (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤ D.eig 1 := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨K, hK_cpt, hKO, hK_approx⟩ := exists_compact_eig_approx hO D 2 δ hδ
  have hO_ne : O.Nonempty := nonempty_of_measure_ne_zero hO.2.1.ne'
  obtain ⟨x₀, hx₀⟩ := hO_ne
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO.1 x₀ hx₀
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_ball (0 : Euc d)
  let R : ℝ := max (max R₀ 1) (‖x₀‖ + ρ + 1)
  let U : Set (Euc d) := O ∩ Metric.ball (0 : Euc d) R
  have hU_sub : U ⊆ O := Set.inter_subset_left
  have hKU : K ⊆ U := fun x hx =>
    ⟨hKO hx, Metric.ball_subset_ball (le_trans (le_max_left _ _) (le_max_left _ _)) (hR₀ hx)⟩
  have hball_U : Metric.ball x₀ ρ ⊆ U := fun x hx => by
    refine ⟨hρ_sub hx, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x - x₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
      have : x = (x - x₀) + x₀ := by abel
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [← this]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
    have h3 : ‖x₀‖ + ρ + 1 ≤ R := le_max_right _ _
    linarith
  have hU_open : IsFiniteVolOpen U :=
    ⟨hO.1.inter Metric.isOpen_ball,
      lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ hρ_pos) (measure_mono hball_U),
      lt_of_le_of_lt (measure_mono hU_sub) hO.2.2⟩
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  obtain ⟨DU⟩ := L.dirichlet_spectrum_exists d hd U hU_open hU_bdd
  have hks_U := L.krahn_szego d hd U hU_open hU_bdd DU
  have hR_mono : equivRadius U ≤ equivRadius O := equivRadius_mono (by omega) hU_open hO hU_sub
  have hRU_pos : 0 < equivRadius U := equivRadius_pos (by omega) hU_open
  have hfrac_le : (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (L.besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤
      (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (L.besselJFirstZero d) ^ 2 / (equivRadius U) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hRU_pos)
      (pow_le_pow_left₀ hRU_pos.le hR_mono 2)
  exact le_trans hfrac_le (le_trans hks_U (hK_approx U hU_open hKU hU_sub DU 1 (by omega)))

/-! ### 3. Elementary 2D Sard theorem and smooth bounded exhaustion for Luttinger's inequality -/

private def pderiv2 (g : Euc 2 → ℝ) (a : Fin 2) (x : Euc 2) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single a (1 : ℝ))

private lemma pderiv2_contDiff {g : Euc 2 → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (a : Fin 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pderiv2 g a) := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).contDiff.comp hfd

private lemma euc2_expand (v : Euc 2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 + v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext j; fin_cases j <;> simp [EuclideanSpace.single]

private lemma hasDerivAt_line_euc2 {g : Euc 2 → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (x v : Euc 2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => g (x + t • v))
      (∑ a : Fin 2, v a * pderiv2 g a (x + s • v)) s := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using (hasDerivAt_id s).smul_const v |>.const_add x
  have h2 := (hg.differentiable (by simp) (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1
  have heq : fderiv ℝ g (x + s • v) v = ∑ a : Fin 2, v a * pderiv2 g a (x + s • v) := by
    calc fderiv ℝ g (x + s • v) v
        = fderiv ℝ g (x + s • v)
            (v 0 • EuclideanSpace.single (0 : Fin 2) 1 + v 1 • EuclideanSpace.single (1 : Fin 2) 1) :=
          congrArg (fderiv ℝ g (x + s • v)) (euc2_expand v)
      _ = v 0 • fderiv ℝ g (x + s • v) (EuclideanSpace.single (0 : Fin 2) 1) +
          v 1 • fderiv ℝ g (x + s • v) (EuclideanSpace.single (1 : Fin 2) 1) := by
          rw [map_add, map_smul, map_smul]
      _ = ∑ a : Fin 2, v a * pderiv2 g a (x + s • v) := by rw [Fin.sum_univ_two]; rfl
  rwa [heq] at h2

/-- Order-2 MVT bound in `ℝ²` at a critical point `fderiv ℝ g x = 0`, using coordinate partials. -/
private lemma taylor2_bound_euc2 {g : Euc 2 → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {B : Set (Euc 2)} (hB_conv : Convex ℝ B)
    {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂)
    (hM₂ : ∀ (a b : Fin 2), ∀ z ∈ B, |pderiv2 (pderiv2 g a) b z| ≤ M₂)
    {x y : Euc 2} (hx : x ∈ B) (hy : y ∈ B) (hcrit : fderiv ℝ g x = 0) :
    |g y - g x| ≤ 4 * M₂ * ‖y - x‖ ^ 2 := by
  let v := y - x
  have hv_coord : ∀ a : Fin 2, |v a| ≤ ‖v‖ := fun a => by simpa using PiLp.norm_apply_le v a
  let h : ℝ → ℝ := fun t => g (x + t • v)
  let h' : ℝ → ℝ := fun t => ∑ a : Fin 2, v a * pderiv2 g a (x + t • v)
  let h'' : ℝ → ℝ := fun t => ∑ a : Fin 2, ∑ b : Fin 2, v a * (v b * pderiv2 (pderiv2 g a) b (x + t • v))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ B := fun t ht => by
    have heq : x + t • v = (1 - t) • x + t • y := by simp only [v]; module
    rw [heq]; exact hB_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hh1 : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => hasDerivAt_line_euc2 hg x v t
  have hh2 : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t => by
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun a _ =>
      (hasDerivAt_line_euc2 (pderiv2_contDiff hg a) x v t).const_mul (v a)
    convert hsum using 1
    · ext s; simp [h']
    · simp only [h'', Finset.mul_sum]
  have hb2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h'' s‖ ≤ 4 * M₂ * ‖v‖ ^ 2 := fun s hs => by
    have h1 : ‖h'' s‖ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖v a * (v b * pderiv2 (pderiv2 g a) b (x + s • v))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    have hterm : ∀ a b : Fin 2, ‖v a * (v b * pderiv2 (pderiv2 g a) b (x + s • v))‖ ≤ M₂ * ‖v‖ ^ 2 := fun a b => by
      simp only [Real.norm_eq_abs, abs_mul]
      calc |v a| * (|v b| * |pderiv2 (pderiv2 g a) b (x + s • v)|)
          ≤ ‖v‖ * (‖v‖ * M₂) := mul_le_mul (hv_coord a)
              (mul_le_mul (hv_coord b) (hM₂ a b _ (hseg s hs)) (abs_nonneg _) (norm_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _)
        _ = M₂ * ‖v‖ ^ 2 := by ring
    exact h1.trans ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b).trans_eq (by
      simp; ring))
  have hb1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h' t‖ ≤ 4 * M₂ * ‖v‖ ^ 2 := fun t ht => by
    have h0 : h' 0 = 0 := by simp [h', pderiv2, hcrit]
    rw [← sub_zero (h' t), ← h0]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := h'') (s := Set.Icc (0 : ℝ) 1) (C := 4 * M₂ * ‖v‖ ^ 2)
      (fun s _ => (hh2 s).hasDerivWithinAt) hb2
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    have ht_norm : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
    exact hm.trans (by nlinarith [mul_nonneg hM₂_nn (sq_nonneg ‖v‖)])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (s := Set.Icc (0 : ℝ) 1) (C := 4 * M₂ * ‖v‖ ^ 2)
    (fun s _ => (hh1 s).hasDerivWithinAt) hb1
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : h 1 = g y := by simp [h, v]
  have h0 : h 0 = g x := by simp [h]
  rw [h1, h0, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hm
  exact hm

/-- Order-3 MVT bound in `ℝ²` at a degenerate critical point (`Df = 0` and all `∂_b ∂_a g = 0`). -/
private lemma taylor3_bound_euc2 {g : Euc 2 → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {B : Set (Euc 2)} (hB_conv : Convex ℝ B)
    {M₃ : ℝ} (hM₃_nn : 0 ≤ M₃)
    (hM₃ : ∀ (a b c : Fin 2), ∀ z ∈ B, |pderiv2 (pderiv2 (pderiv2 g a) b) c z| ≤ M₃)
    {x y : Euc 2} (hx : x ∈ B) (hy : y ∈ B)
    (hcrit1 : fderiv ℝ g x = 0)
    (hcrit2 : ∀ a b : Fin 2, pderiv2 (pderiv2 g a) b x = 0) :
    |g y - g x| ≤ 8 * M₃ * ‖y - x‖ ^ 3 := by
  let v := y - x
  have hv_coord : ∀ a : Fin 2, |v a| ≤ ‖v‖ := fun a => by simpa using PiLp.norm_apply_le v a
  let h : ℝ → ℝ := fun t => g (x + t • v)
  let h' : ℝ → ℝ := fun t => ∑ a : Fin 2, v a * pderiv2 g a (x + t • v)
  let h'' : ℝ → ℝ := fun t => ∑ a : Fin 2, ∑ b : Fin 2, v a * (v b * pderiv2 (pderiv2 g a) b (x + t • v))
  let h''' : ℝ → ℝ := fun t => ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
    v a * (v b * (v c * pderiv2 (pderiv2 (pderiv2 g a) b) c (x + t • v)))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • v ∈ B := fun t ht => by
    have heq : x + t • v = (1 - t) • x + t • y := by simp only [v]; module
    rw [heq]; exact hB_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hh1 : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => hasDerivAt_line_euc2 hg x v t
  have hh2 : ∀ t : ℝ, HasDerivAt h' (h'' t) t := fun t => by
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun a _ =>
      (hasDerivAt_line_euc2 (pderiv2_contDiff hg a) x v t).const_mul (v a)
    convert hsum using 1
    · ext s; simp [h']
    · simp only [h'', Finset.mul_sum]
  have hh3 : ∀ t : ℝ, HasDerivAt h'' (h''' t) t := fun t => by
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun a _ =>
      HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun b _ =>
        ((hasDerivAt_line_euc2 (pderiv2_contDiff (pderiv2_contDiff hg a) b) x v t).const_mul (v b)).const_mul (v a)
    convert hsum using 1
    · ext s; simp [h'']
    · simp only [h''', Finset.mul_sum]
  have hb3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖h''' s‖ ≤ 8 * M₃ * ‖v‖ ^ 3 := fun s hs => by
    have h1 : ‖h''' s‖ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        ‖v a * (v b * (v c * pderiv2 (pderiv2 (pderiv2 g a) b) c (x + s • v)))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _))
    have hterm : ∀ a b c : Fin 2,
        ‖v a * (v b * (v c * pderiv2 (pderiv2 (pderiv2 g a) b) c (x + s • v)))‖ ≤ M₃ * ‖v‖ ^ 3 := fun a b c => by
      simp only [Real.norm_eq_abs, abs_mul]
      calc |v a| * (|v b| * (|v c| * |pderiv2 (pderiv2 (pderiv2 g a) b) c (x + s • v)|))
          ≤ ‖v‖ * (‖v‖ * (‖v‖ * M₃)) := mul_le_mul (hv_coord a)
              (mul_le_mul (hv_coord b)
                (mul_le_mul (hv_coord c) (hM₃ a b c _ (hseg s hs)) (abs_nonneg _) (norm_nonneg _))
                (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg _))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _)
        _ = M₃ * ‖v‖ ^ 3 := by ring
    exact h1.trans ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => hterm a b c).trans_eq (by simp; ring))
  have hb2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h'' t‖ ≤ 8 * M₃ * ‖v‖ ^ 3 := fun t ht => by
    have h0 : h'' 0 = 0 := by simp [h'', hcrit2]
    rw [← sub_zero (h'' t), ← h0]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h'') (f' := h''') (s := Set.Icc (0 : ℝ) 1) (C := 8 * M₃ * ‖v‖ ^ 3)
      (fun s _ => (hh3 s).hasDerivWithinAt) hb3
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    have ht_norm : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
    exact hm.trans (by nlinarith [mul_nonneg hM₃_nn (pow_nonneg (norm_nonneg v) 3)])
  have hb1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h' t‖ ≤ 8 * M₃ * ‖v‖ ^ 3 := fun t ht => by
    have h0 : h' 0 = 0 := by simp [h', pderiv2, hcrit1]
    rw [← sub_zero (h' t), ← h0]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h') (f' := h'') (s := Set.Icc (0 : ℝ) 1) (C := 8 * M₃ * ‖v‖ ^ 3)
      (fun s _ => (hh2 s).hasDerivWithinAt) hb2
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ht
    have ht_norm : ‖t - 0‖ ≤ 1 := by rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
    exact hm.trans (by nlinarith [mul_nonneg hM₃_nn (pow_nonneg (norm_nonneg v) 3)])
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := h) (f' := h') (s := Set.Icc (0 : ℝ) 1) (C := 8 * M₃ * ‖v‖ ^ 3)
    (fun s _ => (hh1 s).hasDerivWithinAt) hb1
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : h 1 = g y := by simp [h, v]
  have h0 : h 0 = g x := by simp [h]
  rw [h1, h0, Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hm
  exact hm

/-- Helper: volume of `g '' S` is bounded by `ENNReal.ofReal (2 * r)` if `S` has diameter bound `|g y - g x| ≤ r`. -/
private lemma volume_image_le_of_diam {α : Type*} (g : α → ℝ) (S : Set α) {r : ℝ} (_hr : 0 ≤ r)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |g y - g x| ≤ r) :
    volume (g '' S) ≤ ENNReal.ofReal (2 * r) := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hsub : g '' S ⊆ Set.Icc (g x₀ - r) (g x₀ + r) := by
      rintro _ ⟨y, hy, rfl⟩
      have h := abs_le.mp (hdiam x₀ hx₀ y hy)
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Real.volume_Icc]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
    exact bot_le

/-- Elementary **2D Sard theorem** on a compact box `Q = [-R, R]²`: the critical values of a
smooth function `g : ℝ² → ℝ` inside `Q` have 1D Lebesgue measure zero! -/
private lemma sard_2d_box {g : Euc 2 → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    {R : ℝ} (hR : 0 < R) :
    volume (g '' {x : Euc 2 | x 0 ∈ Set.Icc (-R) R ∧ x 1 ∈ Set.Icc (-R) R ∧ fderiv ℝ g x = 0}) = 0 := by
  let Q : Set (Euc 2) := {x : Euc 2 | x 0 ∈ Set.Icc (-R) R ∧ x 1 ∈ Set.Icc (-R) R}
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy s t hs ht hst
    have hcoord : ∀ j : Fin 2, (s • x + t • y) j ∈ Set.Icc (-R) R := fun j => by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hxj : x j ∈ Set.Icc (-R) R := by fin_cases j <;> [exact hx.1; exact hx.2]
      have hyj : y j ∈ Set.Icc (-R) R := by fin_cases j <;> [exact hy.1; exact hy.2]
      exact ⟨by nlinarith [hxj.1, hyj.1], by nlinarith [hxj.2, hyj.2]⟩
    exact ⟨hcoord 0, hcoord 1⟩
  have hQ_cpt : IsCompact Q := by
    have hsub : Q ⊆ Metric.closedBall (0 : Euc 2) (2 * R) := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |x 0| ≤ R := abs_le.mpr hx.1
      have h1 : |x 1| ≤ R := abs_le.mpr hx.2
      have hsq0 : (x 0) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have hsq1 : (x 1) ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hsq : ‖x‖ ^ 2 ≤ (2 * R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith
      nlinarith [norm_nonneg x]
    have hclosed : IsClosed Q :=
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
    exact (isCompact_closedBall (0 : Euc 2) (2 * R)).of_isClosed_subset hclosed hsub
  let C₂ : Set (Euc 2) := {x ∈ Q | fderiv ℝ g x = 0 ∧ ∀ a b : Fin 2, pderiv2 (pderiv2 g a) b x = 0}
  let C₁ : Set (Euc 2) := {x ∈ Q | fderiv ℝ g x = 0 ∧ ∃ a b : Fin 2, pderiv2 (pderiv2 g a) b x ≠ 0}
  have hsplit : {x : Euc 2 | x 0 ∈ Set.Icc (-R) R ∧ x 1 ∈ Set.Icc (-R) R ∧ fderiv ℝ g x = 0} = C₂ ∪ C₁ := by
    ext x; simp only [C₂, C₁, Q, Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : ∀ a b : Fin 2, pderiv2 (pderiv2 g a) b x = 0
    · tauto
    · push Not at h; tauto
  rw [hsplit, Set.image_union]
  -- Part 1: `volume (g '' C₂) = 0` via order-3 Taylor bound on `N × N` grid!
  have hvol_C₂ : volume (g '' C₂) = 0 := by
    have hex_M : ∀ abc : Fin 2 × Fin 2 × Fin 2, ∃ M : ℝ, ∀ z ∈ Q,
        |pderiv2 (pderiv2 (pderiv2 g abc.1) abc.2.1) abc.2.2 z| ≤ M := fun abc => by
      obtain ⟨M, hM⟩ := hQ_cpt.exists_bound_of_continuousOn
        (pderiv2_contDiff (pderiv2_contDiff (pderiv2_contDiff hg abc.1) abc.2.1) abc.2.2).continuous.continuousOn
      exact ⟨M, fun z hz => by simpa [Real.norm_eq_abs] using hM z hz⟩
    choose M_abc hM_abc using hex_M
    let M₃ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty M_abc)
    have hM₃_pos : 0 < M₃ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM₃ : ∀ (a b c : Fin 2), ∀ z ∈ Q, |pderiv2 (pderiv2 (pderiv2 g a) b) c z| ≤ M₃ := fun a b c z hz =>
      (hM_abc (a, b, c) z hz).trans ((Finset.le_sup' M_abc (Finset.mem_univ (a, b, c))).trans (le_max_right _ _))
    have hbound_N : ∀ N : ℕ, 1 ≤ N →
        volume (g '' C₂) ≤ ENNReal.ofReal (1024 * M₃ * R ^ 3 / (N : ℝ)) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      let cell : Fin N × Fin N → Set (Euc 2) := fun ij =>
        {x ∈ C₂ |
          -R + (ij.1.1 : ℝ) * (2 * R / N) ≤ x 0 ∧ x 0 ≤ -R + ((ij.1.1 : ℝ) + 1) * (2 * R / N) ∧
          -R + (ij.2.1 : ℝ) * (2 * R / N) ≤ x 1 ∧ x 1 ≤ -R + ((ij.2.1 : ℝ) + 1) * (2 * R / N)}
      have hcov : C₂ ⊆ ⋃ ij : Fin N × Fin N, cell ij := by
        intro x hx
        have hloc : ∀ t ∈ Set.Icc (-R) R, ∃ i : Fin N,
            -R + (i.1 : ℝ) * (2 * R / N) ≤ t ∧ t ≤ -R + ((i.1 : ℝ) + 1) * (2 * R / N) := by
          intro t ht
          let k : ℕ := min (N - 1) ⌊(t + R) * (N : ℝ) / (2 * R)⌋₊
          have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
          refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
          · have hle : (k : ℝ) ≤ (t + R) * (N : ℝ) / (2 * R) :=
              (by exact_mod_cast min_le_right _ _ : (k : ℝ) ≤ _).trans
                (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [ht.1]) hN_pos.le) (by positivity)))
            have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * R / N)
            have hcancel : (t + R) * (N : ℝ) / (2 * R) * (2 * R / (N : ℝ)) = t + R := by
              field_simp [hR.ne', hN_pos.ne']
            linarith
          · by_cases hmin : ⌊(t + R) * (N : ℝ) / (2 * R)⌋₊ ≤ N - 1
            · have hk_eq : k = ⌊(t + R) * (N : ℝ) / (2 * R)⌋₊ := min_eq_right hmin
              have hlt : (t + R) * (N : ℝ) / (2 * R) < (k : ℝ) + 1 := by
                rw [hk_eq]; exact Nat.lt_floor_add_one _
              have hmul := mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ 2 * R / N)
              have hcancel : (t + R) * (N : ℝ) / (2 * R) * (2 * R / (N : ℝ)) = t + R := by
                field_simp [hR.ne', hN_pos.ne']
              linarith
            · have hk_eq : k = N - 1 := min_eq_left (by omega)
              have hk1 : ((k : ℝ) + 1) = (N : ℝ) := by
                rw [hk_eq]; exact_mod_cast Nat.sub_add_cancel hN
              rw [hk1]
              have hcancel : (N : ℝ) * (2 * R / (N : ℝ)) = 2 * R := by field_simp [hN_pos.ne']
              linarith [ht.2]
        obtain ⟨i, hi1, hi2⟩ := hloc (x 0) hx.1.1
        obtain ⟨j, hj1, hj2⟩ := hloc (x 1) hx.1.2
        exact Set.mem_iUnion.mpr ⟨(i, j), hx, hi1, hi2, hj1, hj2⟩
      have hcell_vol : ∀ ij : Fin N × Fin N,
          volume (g '' cell ij) ≤ ENNReal.ofReal (2 * (8 * M₃ * (4 * R / (N : ℝ)) ^ 3)) := by
        intro ij
        refine volume_image_le_of_diam g (cell ij) (by positivity) fun x hx y hy => ?_
        have hdist : ‖y - x‖ ≤ 4 * R / (N : ℝ) := by
          have hd0 : |y 0 - x 0| ≤ 2 * R / (N : ℝ) := abs_le.mpr
            ⟨by linarith [hx.2.1, hx.2.2.1, hy.2.1, hy.2.2.1], by linarith [hx.2.1, hx.2.2.1, hy.2.1, hy.2.2.1]⟩
          have hd1 : |y 1 - x 1| ≤ 2 * R / (N : ℝ) := abs_le.mpr
            ⟨by linarith [hx.2.2.2.1, hx.2.2.2.2, hy.2.2.2.1, hy.2.2.2.2],
             by linarith [hx.2.2.2.1, hx.2.2.2.2, hy.2.2.2.1, hy.2.2.2.2]⟩
          have hsq0 : (y 0 - x 0) ^ 2 ≤ (2 * R / (N : ℝ)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
          have hsq1 : (y 1 - x 1) ^ 2 ≤ (2 * R / (N : ℝ)) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
          have hsq : ‖y - x‖ ^ 2 ≤ (4 * R / (N : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hdiff : (4 * R / (N : ℝ)) ^ 2 - ((2 * R / (N : ℝ)) ^ 2 + (2 * R / (N : ℝ)) ^ 2) =
                8 * (R / (N : ℝ)) ^ 2 := by ring
            nlinarith [sq_nonneg (R / (N : ℝ))]
          nlinarith [norm_nonneg (y - x), div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hR.le) hN_pos.le]
        exact (taylor3_bound_euc2 hg hQ_conv hM₃_pos.le hM₃ hx.1.1 hy.1.1 hx.1.2.1 hx.1.2.2).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 3) (by positivity))
      calc volume (g '' C₂)
          ≤ volume (⋃ ij : Fin N × Fin N, g '' cell ij) := by
              rw [← Set.image_iUnion]; exact measure_mono (Set.image_mono hcov)
        _ ≤ ∑ ij : Fin N × Fin N, volume (g '' cell ij) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ij : Fin N × Fin N, ENNReal.ofReal (2 * (8 * M₃ * (4 * R / (N : ℝ)) ^ 3)) :=
            Finset.sum_le_sum fun ij _ => hcell_vol ij
        _ = ENNReal.ofReal (1024 * M₃ * R ^ 3 / (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; field_simp [hN_pos.ne']; ring
    have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (1024 * M₃ * R ^ 3 / (N : ℝ))) atTop (𝓝 (ENNReal.ofReal 0)) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun N : ℕ => (1024 * M₃ * R ^ 3) * ((N : ℝ)⁻¹)) atTop (𝓝 ((1024 * M₃ * R ^ 3) * 0)) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul _
      simpa only [mul_zero, div_eq_mul_inv] using h0
    rw [ENNReal.ofReal_zero] at hlim
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_atTop.mpr ⟨1, hbound_N⟩)) bot_le
  -- Part 2: `volume (g '' C₁) = 0` via countable cover by rational boxes + 1D MVT!
  have hvol_C₁ : volume (g '' C₁) = 0 := by
    have hbox_null : ∀ (a b : Fin 2) (c : Euc 2) (δ c₀ : ℝ), 0 < δ → 0 < c₀ →
        (∀ x ∈ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ},
          c₀ ≤ |pderiv2 (pderiv2 g a) b x|) →
        volume (g '' (C₁ ∩ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ})) = 0 := by
      intro a b c δ c₀ hδ_pos hc₀_pos hlb
      let B : Set (Euc 2) := {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ}
      have hB_conv : Convex ℝ B := by
        intro x hx y hy s t hs ht hst
        have hcoord : ∀ j : Fin 2, |(s • x + t • y) j - c j| ≤ δ := fun j => by
          have heq : (s • x + t • y) j - c j = s * (x j - c j) + t * (y j - c j) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            calc s * x j + t * y j - c j = s * x j + t * y j - (s + t) * c j := by rw [hst, one_mul]
              _ = s * (x j - c j) + t * (y j - c j) := by ring
          rw [heq]
          calc |s * (x j - c j) + t * (y j - c j)|
              ≤ |s * (x j - c j)| + |t * (y j - c j)| := abs_add_le _ _
            _ = s * |x j - c j| + t * |y j - c j| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
            _ ≤ s * δ + t * δ := add_le_add
                (mul_le_mul_of_nonneg_left (by fin_cases j <;> [exact hx.1; exact hx.2]) hs)
                (mul_le_mul_of_nonneg_left (by fin_cases j <;> [exact hy.1; exact hy.2]) ht)
            _ = δ := by rw [← add_mul, hst, one_mul]
        exact ⟨hcoord 0, hcoord 1⟩
      have hB_cpt : IsCompact B := by
        have hsub : B ⊆ Metric.closedBall c (2 * δ) := fun x hx => by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsq0 : (x 0 - c 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.1 2
          have hsq1 : (x 1 - c 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.2 2
          have hsq : ‖x - c‖ ^ 2 ≤ (2 * δ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; nlinarith
          nlinarith [norm_nonneg (x - c)]
        have hclosed : IsClosed B :=
          (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).sub continuous_const).abs continuous_const).inter
            (isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).sub continuous_const).abs continuous_const)
        exact (isCompact_closedBall c (2 * δ)).of_isClosed_subset hclosed hsub
      let hfn : Euc 2 → ℝ := pderiv2 g a
      have hhfn_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) hfn := pderiv2_contDiff hg a
      let b' : Fin 2 := if b = 0 then 1 else 0
      have hb_ne : b ≠ b' := by fin_cases b <;> decide
      have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
      have hfin2_eq : ∀ u : Euc 2, ‖u‖ ≤ |u b| + |u b'| := fun u => by
        have hsq : ‖u‖ ^ 2 ≤ (|u b| + |u b'|) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          rcases hfin2 b with rfl | rfl
          · simp only [b', ite_true]
            nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), sq_abs (u 0), sq_abs (u 1)]
          · simp only [b', one_ne_zero, ite_false]
            nlinarith [abs_nonneg (u 0), abs_nonneg (u 1), sq_abs (u 0), sq_abs (u 1)]
        nlinarith [norm_nonneg u, abs_nonneg (u b), abs_nonneg (u b')]
      have hex_M2 : ∀ ab : Fin 2 × Fin 2, ∃ M : ℝ, ∀ z ∈ B, |pderiv2 (pderiv2 g ab.1) ab.2 z| ≤ M := fun ab => by
        obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn
          (pderiv2_contDiff (pderiv2_contDiff hg ab.1) ab.2).continuous.continuousOn
        exact ⟨M, fun z hz => by simpa [Real.norm_eq_abs] using hM z hz⟩
      choose M2_ab hM2_ab using hex_M2
      let M₂ : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty M2_ab)
      have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM₂ : ∀ (a₁ b₁ : Fin 2), ∀ z ∈ B, |pderiv2 (pderiv2 g a₁) b₁ z| ≤ M₂ := fun a₁ b₁ z hz =>
        (hM2_ab (a₁, b₁) z hz).trans ((Finset.le_sup' M2_ab (Finset.mem_univ (a₁, b₁))).trans (le_max_right _ _))
      have hL : ∀ z ∈ B, |pderiv2 hfn b' z| ≤ M₂ := fun z hz => hM₂ a b' z hz
      have hlip : ∀ x ∈ C₁ ∩ B, ∀ y ∈ C₁ ∩ B, ‖y - x‖ ≤ (1 + M₂ / c₀) * |y b' - x b'| := by
        intro x hx y hy
        let z : Euc 2 := x + (y b - x b) • EuclideanSpace.single b (1 : ℝ)
        have hz_b : z b = y b := by simp [z]
        have hz_b' : z b' = x b' := by simp [z, hb_ne.symm]
        have hz_B : z ∈ B := by
          have hc_j : ∀ j : Fin 2, |z j - c j| ≤ δ := fun j => by
            by_cases hj : j = b
            · rw [hj, hz_b]; rcases hfin2 b with rfl | rfl <;> [exact hy.2.1; exact hy.2.2]
            · have hjb' : j = b' := by fin_cases b <;> fin_cases j <;> simp_all [b']
              rw [hjb', hz_b']
              rcases hfin2 b with rfl | rfl <;> simp only [b', ite_true, ite_false, one_ne_zero]
              · exact hx.2.2
              · exact hx.2.1
          exact ⟨hc_j 0, hc_j 1⟩
        have hy_eq : y = z + (y b' - x b') • EuclideanSpace.single b' (1 : ℝ) := by
          ext j
          by_cases hj : j = b
          · subst hj; simp [hz_b, hb_ne]
          · have hjb' : j = b' := by fin_cases b <;> fin_cases j <;> simp_all [b']
            subst hjb'; simp [hz_b']
        have hhx : hfn x = 0 := by simp [hfn, pderiv2, hx.1.2.1]
        have hhy : hfn y = 0 := by simp [hfn, pderiv2, hy.1.2.1]
        have hstep1 : c₀ * |y b - x b| ≤ |hfn z - hfn x| := by
          rcases eq_or_ne (y b - x b) 0 with h0 | _
          · simp [h0]
          · let φ₁ : ℝ → ℝ := fun t => hfn (x + t • (y b - x b) • EuclideanSpace.single b (1 : ℝ))
            have hφ₁_d : ∀ t : ℝ, HasDerivAt φ₁
                ((y b - x b) * pderiv2 hfn b (x + t • (y b - x b) • EuclideanSpace.single b (1 : ℝ))) t := fun t => by
              have h1 := hasDerivAt_line_euc2 hhfn_cd x ((y b - x b) • EuclideanSpace.single b (1 : ℝ)) t
              convert h1 using 1
              rw [Fin.sum_univ_two]; fin_cases b <;> simp
            obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope φ₁
              (fun t => (y b - x b) * pderiv2 hfn b (x + t • (y b - x b) • EuclideanSpace.single b (1 : ℝ)))
              zero_lt_one (fun t _ => (hφ₁_d t).continuousAt.continuousWithinAt) (fun t _ => hφ₁_d t)
            have hpt : x + t₀ • (y b - x b) • EuclideanSpace.single b (1 : ℝ) ∈ B := by
              have heq : x + t₀ • (y b - x b) • EuclideanSpace.single b (1 : ℝ) = (1 - t₀) • x + t₀ • z := by
                simp only [z]; module
              rw [heq]; exact hB_conv hx.2 hz_B (by linarith [ht₀.2]) ht₀.1.le (by ring)
            have h1 : φ₁ 1 = hfn z := by simp [φ₁, z]
            have h0 : φ₁ 0 = hfn x := by simp [φ₁]
            rw [h1, h0, sub_zero, div_one] at hslope
            have habs := congrArg abs hslope
            rw [abs_mul] at habs
            calc c₀ * |y b - x b| = |y b - x b| * c₀ := mul_comm _ _
              _ ≤ |y b - x b| * |pderiv2 hfn b _| := mul_le_mul_of_nonneg_left (hlb _ hpt) (abs_nonneg _)
              _ = |hfn z - hfn x| := habs
        have hstep2 : |hfn y - hfn z| ≤ M₂ * |y b' - x b'| := by
          let φ₂ : ℝ → ℝ := fun t => hfn (z + t • (y b' - x b') • EuclideanSpace.single b' (1 : ℝ))
          have hφ₂_d : ∀ t : ℝ, HasDerivAt φ₂
              ((y b' - x b') * pderiv2 hfn b' (z + t • (y b' - x b') • EuclideanSpace.single b' (1 : ℝ))) t := fun t => by
            have h1 := hasDerivAt_line_euc2 hhfn_cd z ((y b' - x b') • EuclideanSpace.single b' (1 : ℝ)) t
            convert h1 using 1
            rw [Fin.sum_univ_two]; fin_cases b <;> simp [b']
          obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope φ₂
            (fun t => (y b' - x b') * pderiv2 hfn b' (z + t • (y b' - x b') • EuclideanSpace.single b' (1 : ℝ)))
            zero_lt_one (fun t _ => (hφ₂_d t).continuousAt.continuousWithinAt) (fun t _ => hφ₂_d t)
          have hpt : z + t₀ • (y b' - x b') • EuclideanSpace.single b' (1 : ℝ) ∈ B := by
            have heq : z + t₀ • (y b' - x b') • EuclideanSpace.single b' (1 : ℝ) = (1 - t₀) • z + t₀ • y := by
              conv_rhs => rw [hy_eq]
              module
            rw [heq]; exact hB_conv hz_B hy.2 (by linarith [ht₀.2]) ht₀.1.le (by ring)
          have h1 : φ₂ 1 = hfn y := by simp [φ₂, ← hy_eq]
          have h0 : φ₂ 0 = hfn z := by simp [φ₂]
          rw [h1, h0, sub_zero, div_one] at hslope
          have habs := congrArg abs hslope
          rw [abs_mul] at habs
          rw [← habs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hL _ hpt) (abs_nonneg _)
        have heq_abs : |hfn z - hfn x| = |hfn y - hfn z| := by
          rw [hhx, hhy, sub_zero, zero_sub, abs_neg]
        have hb_le : |y b - x b| ≤ (M₂ / c₀) * |y b' - x b'| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos, mul_comm]; linarith
        have hnorm_le := hfin2_eq (y - x)
        simp only [PiLp.sub_apply] at hnorm_le
        linarith
      let K_lip : ℝ := 1 + M₂ / c₀
      have hK_lip_pos : 0 < K_lip := by positivity
      have hbound_N : ∀ N : ℕ, 1 ≤ N →
          volume (g '' (C₁ ∩ B)) ≤ ENNReal.ofReal (32 * M₂ * K_lip ^ 2 * δ ^ 2 / (N : ℝ)) := by
        intro N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        let slice : Fin N → Set (Euc 2) := fun j =>
          {x ∈ C₁ ∩ B |
            (c b' - δ) + (j.1 : ℝ) * (2 * δ / N) ≤ x b' ∧
            x b' ≤ (c b' - δ) + ((j.1 : ℝ) + 1) * (2 * δ / N)}
        have hcov : C₁ ∩ B ⊆ ⋃ j : Fin N, slice j := by
          intro x hx
          have hmem_Icc : x b' ∈ Set.Icc (c b' - δ) (c b' + δ) := by
            have habs : |x b' - c b'| ≤ δ := by fin_cases b <;> [exact hx.2.2; exact hx.2.1]
            have h := abs_le.mp habs
            exact ⟨by linarith, by linarith⟩
          let k : ℕ := min (N - 1) ⌊(x b' - (c b' - δ)) * (N : ℝ) / (2 * δ)⌋₊
          have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (by omega)
          refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, hx, ?_, ?_⟩
          · have hle : (k : ℝ) ≤ (x b' - (c b' - δ)) * (N : ℝ) / (2 * δ) :=
              (by exact_mod_cast min_le_right _ _ : (k : ℝ) ≤ _).trans
                (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hmem_Icc.1]) hN_pos.le) (by positivity)))
            have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * δ / N)
            have hcancel : (x b' - (c b' - δ)) * (N : ℝ) / (2 * δ) * (2 * δ / (N : ℝ)) = x b' - (c b' - δ) := by
              field_simp [hδ_pos.ne', hN_pos.ne']
            linarith
          · by_cases hmin : ⌊(x b' - (c b' - δ)) * (N : ℝ) / (2 * δ)⌋₊ ≤ N - 1
            · have hk_eq : k = ⌊(x b' - (c b' - δ)) * (N : ℝ) / (2 * δ)⌋₊ := min_eq_right hmin
              have hlt : (x b' - (c b' - δ)) * (N : ℝ) / (2 * δ) < (k : ℝ) + 1 := by
                rw [hk_eq]; exact Nat.lt_floor_add_one _
              have hmul := mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ 2 * δ / N)
              have hcancel : (x b' - (c b' - δ)) * (N : ℝ) / (2 * δ) * (2 * δ / (N : ℝ)) = x b' - (c b' - δ) := by
                field_simp [hδ_pos.ne', hN_pos.ne']
              linarith
            · have hk_eq : k = N - 1 := min_eq_left (by omega)
              have hk1 : ((k : ℝ) + 1) = (N : ℝ) := by
                rw [hk_eq]; exact_mod_cast Nat.sub_add_cancel hN
              rw [hk1]
              have hcancel : (N : ℝ) * (2 * δ / (N : ℝ)) = 2 * δ := by field_simp [hN_pos.ne']
              linarith [hmem_Icc.2]
        have hslice_vol : ∀ j : Fin N,
            volume (g '' slice j) ≤ ENNReal.ofReal (2 * (4 * M₂ * (K_lip * (2 * δ / (N : ℝ))) ^ 2)) := by
          intro j
          refine volume_image_le_of_diam g (slice j) (by positivity) fun x hx y hy => ?_
          have hdb' : |y b' - x b'| ≤ 2 * δ / (N : ℝ) :=
            abs_le.mpr ⟨by linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2],
              by linarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]⟩
          have hdist : ‖y - x‖ ≤ K_lip * (2 * δ / (N : ℝ)) :=
            (hlip x hx.1 y hy.1).trans (mul_le_mul_of_nonneg_left hdb' hK_lip_pos.le)
          exact (taylor2_bound_euc2 hg hB_conv hM₂_pos.le hM₂ hx.1.2 hy.1.2 hx.1.1.2.1).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (by positivity))
        calc volume (g '' (C₁ ∩ B))
            ≤ volume (⋃ j : Fin N, g '' slice j) := by
                rw [← Set.image_iUnion]; exact measure_mono (Set.image_mono hcov)
          _ ≤ ∑ j : Fin N, volume (g '' slice j) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _j : Fin N, ENNReal.ofReal (2 * (4 * M₂ * (K_lip * (2 * δ / (N : ℝ))) ^ 2)) :=
              Finset.sum_le_sum fun j _ => hslice_vol j
          _ = ENNReal.ofReal (32 * M₂ * K_lip ^ 2 * δ ^ 2 / (N : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; field_simp [hN_pos.ne']; ring
      have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (32 * M₂ * K_lip ^ 2 * δ ^ 2 / (N : ℝ)))
          atTop (𝓝 (ENNReal.ofReal 0)) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h0 : Tendsto (fun N : ℕ => (32 * M₂ * K_lip ^ 2 * δ ^ 2) * ((N : ℝ)⁻¹)) atTop
            (𝓝 ((32 * M₂ * K_lip ^ 2 * δ ^ 2) * 0)) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul _
        simpa only [mul_zero, div_eq_mul_inv] using h0
      rw [ENNReal.ofReal_zero] at hlim
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (eventually_atTop.mpr ⟨1, hbound_N⟩)) bot_le
    let Idx := Fin 2 × Fin 2 × ℚ × ℚ × ℕ × ℕ
    let boxOf : Idx → Set (Euc 2) := fun ⟨a, b, q₀, q₁, m, k⟩ =>
      let c : Euc 2 := WithLp.toLp 2 ![((q₀ : ℝ)), ((q₁ : ℝ))]
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      let c₀ : ℝ := 1 / ((k : ℝ) + 1)
      if ∀ x ∈ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ}, c₀ ≤ |pderiv2 (pderiv2 g a) b x|
      then C₁ ∩ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ}
      else ∅
    have hcov_C₁ : C₁ ⊆ ⋃ idx : Idx, boxOf idx := by
      intro x hx
      obtain ⟨a, b, hab⟩ := hx.2.2
      have hpos : 0 < |pderiv2 (pderiv2 g a) b x| := abs_pos.mpr hab
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hpos)
      let c₀ : ℝ := 1 / ((k : ℝ) + 1)
      have hcont_ab : Continuous (fun z => |pderiv2 (pderiv2 g a) b z|) :=
        (pderiv2_contDiff (pderiv2_contDiff hg a) b).continuous.abs
      have hopen : IsOpen {z : Euc 2 | c₀ < |pderiv2 (pderiv2 g a) b z|} := isOpen_lt continuous_const hcont_ab
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen x
        (show c₀ < |pderiv2 (pderiv2 g a) b x| by dsimp only [c₀]; linarith)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ρ / 4 by positivity)
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      have hδ_pos' : 0 < δ := by positivity
      obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn (show x 0 - δ / 2 < x 0 + δ / 2 by linarith)
      obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (show x 1 - δ / 2 < x 1 + δ / 2 by linarith)
      refine Set.mem_iUnion.mpr ⟨(a, b, q₀, q₁, m, k), ?_⟩
      let c : Euc 2 := WithLp.toLp 2 ![((q₀ : ℝ)), ((q₁ : ℝ))]
      have hcond : ∀ z ∈ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ},
          c₀ ≤ |pderiv2 (pderiv2 g a) b z| := by
        intro z hz
        have hzx : z ∈ Metric.ball x ρ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hd0 : |z 0 - x 0| ≤ 3 * δ / 2 := by
            have h1 := abs_le.mp hz.1
            have hc0 : c 0 = (q₀ : ℝ) := rfl
            rw [hc0] at h1
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hd1 : |z 1 - x 1| ≤ 3 * δ / 2 := by
            have h1 := abs_le.mp hz.2
            have hc1 : c 1 = (q₁ : ℝ) := rfl
            rw [hc1] at h1
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hsq0 : (z 0 - x 0) ^ 2 ≤ (3 * δ / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
          have hsq1 : (z 1 - x 1) ^ 2 ≤ (3 * δ / 2) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
          have hsq : ‖z - x‖ ^ 2 < ρ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            have hδ_lt : δ < ρ / 4 := hm
            have hδ_nn : 0 ≤ δ := by positivity
            nlinarith
          nlinarith [norm_nonneg (z - x)]
        exact (hρ_sub hzx).le
      have hx_in : x ∈ {z : Euc 2 | |z 0 - c 0| ≤ δ ∧ |z 1 - c 1| ≤ δ} := by
        have hc0 : c 0 = (q₀ : ℝ) := rfl
        have hc1 : c 1 = (q₁ : ℝ) := rfl
        refine ⟨abs_le.mpr ⟨by rw [hc0]; linarith, by rw [hc0]; linarith⟩,
          abs_le.mpr ⟨by rw [hc1]; linarith, by rw [hc1]; linarith⟩⟩
      simp only [boxOf]
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      exact ⟨hx, hx_in⟩
    have hnull_each : ∀ idx : Idx, volume (g '' boxOf idx) = 0 := by
      rintro ⟨a, b, q₀, q₁, m, k⟩
      simp only [boxOf]
      split_ifs with h
      · exact hbox_null a b (WithLp.toLp 2 ![((q₀ : ℝ)), ((q₁ : ℝ))])
          (1 / ((m : ℝ) + 1)) (1 / ((k : ℝ) + 1)) (by positivity) (by positivity) h
      · simp
    exact measure_mono_null (Set.image_mono hcov_C₁)
      (by rw [Set.image_iUnion]; exact measure_iUnion_null hnull_each)
  exact le_antisymm ((measure_union_le _ _).trans (by rw [hvol_C₂, hvol_C₁, add_zero])) bot_le

/-- Helper for smooth bounded exhaustion in `ℝ²`: smooth compactly supported bump sum `g`
supported inside `O` with `g ≥ 1` on compact `K' ⊆ O`. -/
private lemma exists_smooth_bump_sum_2d {O : Set (Euc 2)} (hO_open : IsOpen O)
    {K' : Set (Euc 2)} (hK'_cpt : IsCompact K') (hK'O : K' ⊆ O) :
    ∃ g : Euc 2 → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      HasCompactSupport g ∧
      tsupport g ⊆ O ∧
      ∀ y ∈ K', 1 ≤ g y := by
  have hex_bump : ∀ x : K', ∃ b : ContDiffBump x.1, Metric.closedBall x.1 b.rOut ⊆ O := by
    intro x
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO_open x.1 (hK'O x.2)
    refine ⟨⟨ρ / 4, ρ / 2, by positivity, by linarith⟩, ?_⟩
    exact (Metric.closedBall_subset_ball (by linarith)).trans hρ_sub
  choose b hb_sub using hex_bump
  have hcov_open : K' ⊆ ⋃ x : K', Metric.ball x.1 (b x).rIn := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩
  obtain ⟨F, hF_cov⟩ := hK'_cpt.elim_finite_subcover
    (fun x : K' => Metric.ball x.1 (b x).rIn) (fun _ => Metric.isOpen_ball) hcov_open
  let g : Euc 2 → ℝ := fun y => ∑ x ∈ F, (b x) y
  have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
    ContDiff.sum fun x _ => (b x).contDiff
  have hg_cpt : HasCompactSupport g := by
    have hg_eq : g = ∑ x ∈ F, (fun y => (b x) y) := by ext y; simp [g]
    rw [hg_eq]
    exact HasCompactSupport.finset_sum fun x _ => (b x).hasCompactSupport
  have hg_tsupp : tsupport g ⊆ O := by
    have hsupp_sub : Function.support g ⊆ ⋃ x ∈ F, Metric.closedBall x.1 (b x).rOut := by
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hnot
      apply hy
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnot_ball : y ∉ Metric.closedBall x.1 (b x).rOut := fun h => hnot (Set.mem_biUnion hx h)
      have hnot_ts : y ∉ tsupport (b x) := by rwa [(b x).tsupport_eq]
      exact image_eq_zero_of_notMem_tsupport hnot_ts
    have hclosed : IsClosed (⋃ x ∈ F, Metric.closedBall x.1 (b x).rOut) :=
      F.finite_toSet.isClosed_biUnion fun x _ => Metric.isClosed_closedBall
    exact (closure_minimal hsupp_sub hclosed).trans (Set.iUnion₂_subset fun x _ => hb_sub x)
  have hg_ge1 : ∀ y ∈ K', 1 ≤ g y := by
    intro y hy
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
    have h1 : (b x) y = 1 := (b x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    calc (1 : ℝ) = (b x) y := h1.symm
      _ ≤ ∑ z ∈ F, (b z) y := Finset.single_le_sum (fun z _ => (b z).nonneg) hxF
  exact ⟨g, hg_cd, hg_cpt, hg_tsupp, hg_ge1⟩

/-- **Smooth bounded exhaustion in `ℝ²`**: for any open set `O ⊂ ℝ²` of positive finite volume
and any compact subset `K ⊆ O`, there exists a smooth bounded open set `U` (`IsSmoothBoundedOpen U`)
with `K ⊆ U ⊆ O`. -/
private lemma exists_smooth_bounded_exhaustion_2d {O : Set (Euc 2)} (hO : IsFiniteVolOpen O)
    {K : Set (Euc 2)} (hK_cpt : IsCompact K) (hKO : K ⊆ O) :
    ∃ U : Set (Euc 2), IsSmoothBoundedOpen U ∧ K ⊆ U ∧ U ⊆ O := by
  have hO_ne : O.Nonempty := nonempty_of_measure_ne_zero hO.2.1.ne'
  obtain ⟨x₀, hx₀⟩ := hO_ne
  let K' : Set (Euc 2) := insert x₀ K
  have hK'_cpt : IsCompact K' := hK_cpt.insert x₀
  have hK'O : K' ⊆ O := Set.insert_subset hx₀ hKO
  obtain ⟨g, hg_cd, hg_cpt, hg_tsupp, hg_ge1⟩ := exists_smooth_bump_sum_2d hO.1 hK'_cpt hK'O
  obtain ⟨R₀, hR₀⟩ := hg_cpt.isBounded.subset_ball (0 : Euc 2)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htsupp_box : ∀ x ∈ tsupport g, x 0 ∈ Set.Icc (-R) R ∧ x 1 ∈ Set.Icc (-R) R := by
    intro x hx
    have hnorm : ‖x‖ < R := by
      have h1 : ‖x‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hx
      exact lt_of_lt_of_le h1 (le_max_left _ _)
    have h0 : |x 0| ≤ R := (by simpa using PiLp.norm_apply_le x (0 : Fin 2) : |x 0| ≤ ‖x‖).trans hnorm.le
    have h1 : |x 1| ≤ R := (by simpa using PiLp.norm_apply_le x (1 : Fin 2) : |x 1| ≤ ‖x‖).trans hnorm.le
    exact ⟨abs_le.mp h0, abs_le.mp h1⟩
  have hnull := sard_2d_box hg_cd hR_pos
  have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      t ∉ g '' {x : Euc 2 | x 0 ∈ Set.Icc (-R) R ∧ x 1 ∈ Set.Icc (-R) R ∧ fderiv ℝ g x = 0} := by
    by_contra hall
    push Not at hall
    have hvol : volume (Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null hall hnull
    rw [Real.volume_Ioo] at hvol
    norm_num at hvol
  obtain ⟨t, ht_Ioo, ht_reg⟩ := hex_t
  let f : Euc 2 → ℝ := fun x => g x - t
  let U : Set (Euc 2) := {x : Euc 2 | 0 < f x}
  have hf_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := hg_cd.sub contDiff_const
  have hU_open : IsOpen U := isOpen_lt continuous_const hf_cd.continuous
  have hK'_U : K' ⊆ U := fun x hx => by
    show 0 < g x - t; linarith [hg_ge1 x hx, ht_Ioo.2]
  have hU_sub_tsupp : U ⊆ tsupport g := fun x hx => by
    have hgx : g x ≠ 0 := by
      have : 0 < g x - t := hx
      linarith [ht_Ioo.1]
    exact subset_tsupport g hgx
  have hU_sub_O : U ⊆ O := hU_sub_tsupp.trans hg_tsupp
  have hU_fvo : IsFiniteVolOpen U :=
    ⟨hU_open, hU_open.measure_pos volume ⟨x₀, hK'_U (Set.mem_insert x₀ K)⟩,
      lt_of_le_of_lt (measure_mono hU_sub_O) hO.2.2⟩
  have hU_bdd : Bornology.IsBounded U := hg_cpt.isBounded.subset hU_sub_tsupp
  have hU_reg : ∀ x : Euc 2, f x = 0 → fderiv ℝ f x ≠ 0 := by
    intro x hfx hfd
    have hgx : g x = t := sub_eq_zero.mp hfx
    have hx_tsupp : x ∈ tsupport g := subset_tsupport g (show g x ≠ 0 by linarith [ht_Ioo.1])
    have hbox := htsupp_box x hx_tsupp
    have hdg : fderiv ℝ g x = 0 := by
      have heq : fderiv ℝ f x = fderiv ℝ g x := by
        simpa [f] using ((hg_cd.differentiable (by simp) x).hasFDerivAt.sub_const t).fderiv
      rwa [heq] at hfd
    exact ht_reg ⟨x, ⟨hbox.1, hbox.2, hdg⟩, hgx⟩
  exact ⟨U, ⟨hU_fvo, hU_bdd, f, hf_cd, fun _ => Iff.rfl, hU_reg⟩,
    (Set.subset_insert x₀ K).trans hK'_U, hU_sub_O⟩

/-- **Luttinger's heat-trace inequality on every finite-volume open set `O ⊂ ℝ²`** (Lemma 5.5),
proved by smooth bounded exhaustion `U ⋐ O` from `LowEigenvalueClassicalData.luttinger_heat_trace`. -/
theorem luttinger_heat_trace_general (L : LowEigenvalueClassicalData)
    (O : Set (Euc 2)) (hO : IsFiniteVolOpen O) (D : DirichletSpectrumData 2 O)
    (t : ℝ) (ht : 0 < t) :
    (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * (vol O / Real.pi) * D.eig k))) ≤
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * L.unitDiscEigs.eig k))) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-t * (vol O / Real.pi) * (D.eig k + δ))) ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * L.unitDiscEigs.eig k)) := by
    intro δ hδ
    obtain ⟨K, hK_cpt, hKO, hK_approx⟩ := exists_compact_eig_approx hO D N δ hδ
    obtain ⟨U, hU_sm, hKU, hUO⟩ := exists_smooth_bounded_exhaustion_2d hO hK_cpt hKO
    obtain ⟨DU⟩ := L.dirichlet_spectrum_exists 2 le_rfl U hU_sm.1 hU_sm.2.1
    have hlutt_U := L.luttinger_heat_trace U hU_sm DU t ht
    have hvol_le : vol U ≤ vol O := ENNReal.toReal_mono hO.2.2.ne (measure_mono hUO)
    have hsum_le : (∑ k ∈ Finset.range N, Real.exp (-t * (vol O / Real.pi) * (D.eig k + δ))) ≤
        ∑ k ∈ Finset.range N, Real.exp (-t * (vol U / Real.pi) * DU.eig k) := by
      refine Finset.sum_le_sum fun k hk => Real.exp_le_exp.mpr ?_
      have heig := hK_approx U hU_sm.1 hKU hUO DU k (Finset.mem_range.mp hk)
      have hmul1 : vol U * DU.eig k ≤ vol O * (D.eig k + δ) :=
        mul_le_mul hvol_le heig (DU.eig_pos k).le ENNReal.toReal_nonneg
      have hmul2 := mul_le_mul_of_nonneg_left hmul1 (div_pos ht Real.pi_pos).le
      have hL : (t / Real.pi) * (vol U * DU.eig k) = t * (vol U / Real.pi) * DU.eig k := by ring
      have hR : (t / Real.pi) * (vol O * (D.eig k + δ)) = t * (vol O / Real.pi) * (D.eig k + δ) := by ring
      linarith
    calc ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-t * (vol O / Real.pi) * (D.eig k + δ)))
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-t * (vol U / Real.pi) * DU.eig k)) :=
            ENNReal.ofReal_le_ofReal hsum_le
      _ = ∑ k ∈ Finset.range N, ENNReal.ofReal (Real.exp (-t * (vol U / Real.pi) * DU.eig k)) :=
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * (vol U / Real.pi) * DU.eig k)) :=
            ENNReal.sum_le_tsum (Finset.range N)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * L.unitDiscEigs.eig k)) := hlutt_U
  have hcont : Continuous (fun δ : ℝ =>
      ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-t * (vol O / Real.pi) * (D.eig k + δ)))) :=
    ENNReal.continuous_ofReal.comp (continuous_finsetSum _ fun k _ => Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id)))
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (∑ k ∈ Finset.range N,
      Real.exp (-t * (vol O / Real.pi) * (D.eig k + 1 / ((n : ℝ) + 1))))) atTop
      (𝓝 (ENNReal.ofReal (∑ k ∈ Finset.range N, Real.exp (-t * (vol O / Real.pi) * D.eig k)))) := by
    have h1 := (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, add_zero] using h1
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hδ_bound (1 / ((n : ℝ) + 1)) (by positivity))

end PolyaSums

end
