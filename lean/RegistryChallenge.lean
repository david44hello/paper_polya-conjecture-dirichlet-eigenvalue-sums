-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Support

/-!
# Registry Challenge: Pólya's Conjecture for Sums of Dirichlet Eigenvalues

Self-contained challenge statements for the seven compared headline results of
*Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set*
(Version 1): Theorems 1.1–1.5, Corollary 1.6, and Theorem 1.8. (Corollary 1.7 and Theorem 6.1
are also proved in `PolyaSums/Paper/Statements.lean` and are omitted from this comparison.)
All compared definitions appear verbatim in the same order as in `PolyaSums/Defs/Basic.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

namespace PolyaSums

/-! ## Euclidean geometry, Weyl constants, and Fourier quantities -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the unit ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Lebesgue measure `|O|` of a set `O ⊂ ℝ^d`, as a real number. -/
def vol {d : ℕ} (O : Set (Euc d)) : ℝ :=
  (volume O).toReal

/-- An open set `O ⊂ ℝ^d` of positive finite volume `0 < |O| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (O : Set (Euc d)) : Prop :=
  IsOpen O ∧ 0 < volume O ∧ volume O < ⊤

/-- A bounded open set `U ⊂ ℝ^d` of positive finite volume with smooth boundary,
given as `{x | 0 < f x}` for a smooth function `f : ℝ^d → ℝ` with `fderiv ℝ f x ≠ 0`
whenever `f x = 0`. -/
def IsSmoothBoundedOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsFiniteVolOpen U ∧ Bornology.IsBounded U ∧
  ∃ f : Euc d → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    (∀ x : Euc d, x ∈ U ↔ 0 < f x) ∧
    (∀ x : Euc d, f x = 0 → fderiv ℝ f x ≠ 0)

/-- Squared Euclidean gradient norm `|∇f(x)|² = ∑_m |∂_m f(x)|²` of `f : ℝ^d → ℂ`. -/
def gradNormSq {d : ℕ} (f : Euc d → ℂ) (x : Euc d) : ℝ :=
  ∑ m : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single m 1)‖ ^ 2

/-- Radius `R_O` of the Euclidean ball with volume `|O|`, so `ω_d R_O^d = |O|`. -/
def equivRadius {d : ℕ} (O : Set (Euc d)) : ℝ :=
  (vol O / unitBallVol d) ^ (1 / (d : ℝ))

/-- Semiclassical Lieb–Thirring / Weyl constant `L_{σ,d} = Γ(σ+1) / ((4π)^{d/2} Γ(σ+1+d/2))`. -/
def L_const (σ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (σ + 1) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (σ + 1 + (d : ℝ) / 2))

/-- Leading Weyl / Pólya number `P_s = 4π² (s / (ω_d |O|))^{2/d}` for `s ≥ 0`. -/
def polyaNum {d : ℕ} (O : Set (Euc d)) (s : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (s / (unitBallVol d * vol O)) ^ (2 / (d : ℝ))

/-- Positive part `x_+ = max(x, 0)`. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

/-- Plane wave `u_p(x) = (2π)^{-d/2} e^{i p · x} 1_O(x)` on `ℝ^d`. -/
def planeWave {d : ℕ} (O : Set (Euc d)) (p x : Euc d) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
    Complex.exp (Complex.I * (inner ℝ p x : ℂ)) *
    O.indicator (fun _ => (1 : ℂ)) x

/-- Fourier transform of the indicator function: `hatInd O K = ∫_O e^{-i K · x} dx`. -/
def hatInd {d : ℕ} (O : Set (Euc d)) (K : Euc d) : ℂ :=
  ∫ x in O, Complex.exp (-Complex.I * (inner ℝ K x : ℂ))

/-- Plane-wave overlap `P(p, q) = ⟨u_p, u_q⟩ = (2π)^{-d} hatInd O (p - q)`. -/
def overlapP {d : ℕ} (O : Set (Euc d)) (p q : Euc d) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) * hatInd O (p - q)

/-- Resolvent quadratic form `⟨1_O, (1 - c Δ)^{-1} 1_O⟩ = (2π)^{-d} ∫ |hatInd O K|² / (1 + c |K|²) dK`. -/
def resolventForm {d : ℕ} (O : Set (Euc d)) (c : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ K : Euc d, ‖hatInd O K‖ ^ 2 / (1 + c * ‖K‖ ^ 2)

/-- Threshold `n_d` in Theorem 1.5: `n_2 = 50`, `n_d = 5d` for `d ≥ 3`. -/
def neumannThreshold (d : ℕ) : ℕ :=
  if d = 2 then 50 else 5 * d

/-! ## Typed continuum input interfaces -/

/-- Classical Dirichlet Laplacian spectral data on a finite-volume open set `O ⊂ ℝ^d`:
discrete positive eigenvalues `0 < λ_1 ≤ λ_2 ≤ ... → ∞` (0-indexed: `eig k = λ_{k+1}`) and
a complete orthonormal `H¹₀(O)` weak eigenbasis satisfying the Fourier Plancherel kinetic
energy identity. -/
structure DirichletSpectrumData (d : ℕ) (O : Set (Euc d)) where
  eig : ℕ → ℝ
  eig_pos : ∀ k : ℕ, 0 < eig k
  eig_mono : Monotone eig
  eig_tendsto : Tendsto eig atTop atTop
  efunc : ℕ → Euc d → ℂ
  efunc_memLp : ∀ k : ℕ, MemLp (efunc k) 2 volume
  efunc_support : ∀ (k : ℕ) (x : Euc d), x ∉ O → efunc k x = 0
  efunc_orthonormal : ∀ j k : ℕ,
    ∫ x : Euc d, star (efunc j x) * efunc k x = if j = k then 1 else 0
  efunc_complete : ∀ v : Euc d → ℂ,
    MemLp v 2 volume → (∀ x : Euc d, x ∉ O → v x = 0) →
    HasSum (fun k : ℕ => ‖∫ x : Euc d, star (efunc k x) * v x‖ ^ 2)
      (∫ x : Euc d, ‖v x‖ ^ 2)
  efunc_mem_H10 : ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ φ : Euc d → ℂ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O ∧
      Integrable (fun p : Euc d => (1 + ‖p‖ ^ 2) *
        ‖(∫ x : Euc d, star (planeWave O p x) * efunc k x) -
          (∫ x : Euc d, star (planeWave O p x) * φ x)‖ ^ 2) ∧
      (∫ p : Euc d, (1 + ‖p‖ ^ 2) *
        ‖(∫ x : Euc d, star (planeWave O p x) * efunc k x) -
          (∫ x : Euc d, star (planeWave O p x) * φ x)‖ ^ 2) < ε
  efunc_weak_eigen : ∀ (k : ℕ) (φ : Euc d → ℂ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    Integrable (fun p : Euc d =>
      (‖p‖ ^ 2 : ℂ) * star (∫ x : Euc d, star (planeWave O p x) * efunc k x) *
        (∫ x : Euc d, star (planeWave O p x) * φ x)) ∧
    (∫ p : Euc d,
      (‖p‖ ^ 2 : ℂ) * star (∫ x : Euc d, star (planeWave O p x) * efunc k x) *
        (∫ x : Euc d, star (planeWave O p x) * φ x)) =
      (eig k : ℂ) * ∫ x : Euc d, star (efunc k x) * φ x
  efunc_kinetic : ∀ k : ℕ,
    Integrable (fun p : Euc d =>
      ‖p‖ ^ 2 * ‖∫ x : Euc d, star (planeWave O p x) * efunc k x‖ ^ 2) ∧
    (∫ p : Euc d,
      ‖p‖ ^ 2 * ‖∫ x : Euc d, star (planeWave O p x) * efunc k x‖ ^ 2) = eig k

/-- Abstract extended-real Neumann Riesz-mean trace `Tr(Λ - H)_+^σ ∈ [0, ∞]` and
min-max numbers `0 ≤ μ_1 ≤ μ_2 ≤ ...` (0-indexed: `mu k = μ_{k+1}`) on an arbitrary
finite-volume open set `O ⊂ ℝ^d` (spectrum need not be discrete; traces may be `∞`):
classical min-max spectral trace representation in `[0, ∞]` (Reed–Simon IV Thm. XIII.1 /
Frank–Laptev–Weidl 2023 §1.1), and classical Berezin–Lieb variational principle for
trace-class trial operators `0 ≤ γ = ∑_j β_j |f_j⟩⟨f_j| ≤ 1` with orthonormal
`f_j ∈ C¹(O) ∩ H¹(O)` (Frank–Laptev–Weidl 2023 Prop. 1.24 / Berezin 1972). -/
structure NeumannRieszData (d : ℕ) (O : Set (Euc d)) where
  rieszTrace : ℝ → ℝ → ℝ≥0∞
  mu : ℕ → ℝ
  mu_nonneg : ∀ k : ℕ, 0 ≤ mu k
  mu_mono : Monotone mu
  rieszTrace_eq_tsum : ∀ (σ Λ : ℝ), 1 ≤ σ → 0 < Λ →
    rieszTrace σ Λ = ∑' k : ℕ, ENNReal.ofReal (posPart (Λ - mu k) ^ σ)
  berezin_lieb_var : ∀ (Λ : ℝ), 0 < Λ →
    ∀ (f : ℕ → Euc d → ℂ) (β : ℕ → ℝ),
      (∀ j : ℕ, 0 ≤ β j ∧ β j ≤ 1) →
      Summable β →
      (∀ j : ℕ, β j ≠ 0 → MemLp (f j) 2 (volume.restrict O)) →
      (∀ j k : ℕ, β j ≠ 0 → β k ≠ 0 →
        ∫ x in O, star (f j x) * f k x = if j = k then 1 else 0) →
      (∀ j : ℕ, β j ≠ 0 → ContDiffOn ℝ 1 (f j) O) →
      (∀ j : ℕ, β j ≠ 0 → IntegrableOn (fun x : Euc d => gradNormSq (f j) x) O) →
      Summable (fun j : ℕ => β j * ∫ x in O, gradNormSq (f j) x) →
      ENNReal.ofReal
        (∑' j : ℕ, β j * (Λ - ∫ x in O, gradNormSq (f j) x)) ≤
        rieszTrace 1 Λ

/-- Classical Yukawa resolvent kernel and Riesz symmetric-decreasing rearrangement inequality
on `ℝ^d` (Lieb–Loss 2001, Thm. 6.23 and Thm. 3.7): for every `m > 0`, the Yukawa kernel `G_m`
of `(1 - m^{-2} Δ)^{-1}` is integrable, nonnegative, and radially decreasing on `ℝ^d \ {0}`
(it is singular at the origin for `d ≥ 2`, a null set), with Plancherel quadratic-form identity
`resolventForm O (m⁻¹ ^ 2) = ∫_{O} ∫_{O} G_m(x - y) dy dx`; and Riesz rearrangement maximizes
`∫_{O} ∫_{O} G(x - y) dy dx` on the equal-volume ball `Metric.ball 0 (equivRadius O)` for every
integrable nonnegative kernel `G` that is radially decreasing on `ℝ^d \ {0}`. -/
structure YukawaRieszData (d : ℕ) where
  yukawaKernel : ℝ → Euc d → ℝ
  yukawa_integrable : ∀ m : ℝ, 0 < m → Integrable (yukawaKernel m) volume
  yukawa_nonneg : ∀ m : ℝ, 0 < m → ∀ x : Euc d, 0 ≤ yukawaKernel m x
  yukawa_radial_antitone : ∀ m : ℝ, 0 < m → ∀ x y : Euc d,
    0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → yukawaKernel m y ≤ yukawaKernel m x
  yukawa_plancherel : ∀ (m : ℝ), 0 < m → ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
    resolventForm O (m⁻¹ ^ 2) = ∫ x in O, ∫ y in O, yukawaKernel m (x - y)
  riesz_rearrangement : ∀ (G : Euc d → ℝ),
    Integrable G volume →
    (∀ x : Euc d, 0 ≤ G x) →
    (∀ x y : Euc d, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → G y ≤ G x) →
    ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
      (∫ x in O, ∫ y in O, G (x - y)) ≤
        ∫ x in Metric.ball (0 : Euc d) (equivRadius O),
          ∫ y in Metric.ball (0 : Euc d) (equivRadius O), G (x - y)

/-- Watson's classical Bessel and modified Bessel function identities (`J_ν, I_ν, K_ν`,
`ν ≥ 0, z > 0`): derivative recurrences, Wronskian, and asymptotics (Watson 1944 Ch. III
§3.7–3.71, Ch. VII §7.23), the Fourier transform of the Euclidean ball indicator
(Stein–Weiss 1971 Ch. IV Thm. 4.15, p. 158; Grafakos 2014 Appendix B.5, pp. 577–578), and
Watson's Bessel-product integral (Watson 1944 Ch. XIII §13.53 eq. (4), pp. 429–430;
Gradshteyn–Ryzhik 2007 formula 6.541(1), p. 667; NIST DLMF 10.22.69). -/
structure ModifiedBesselData where
  besselJ : ℝ → ℝ → ℝ
  besselI : ℝ → ℝ → ℝ
  besselK : ℝ → ℝ → ℝ
  besselI_pos : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z → 0 < besselI ν z
  besselK_pos : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z → 0 < besselK ν z
  hasDerivAt_besselI : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z →
    HasDerivAt (besselI ν) (besselI (ν + 1) z + (ν / z) * besselI ν z) z
  hasDerivAt_besselI_succ : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z →
    HasDerivAt (besselI (ν + 1)) (besselI ν z - ((ν + 1) / z) * besselI (ν + 1) z) z
  hasDerivAt_besselK : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z →
    HasDerivAt (besselK ν) (-besselK (ν + 1) z + (ν / z) * besselK ν z) z
  hasDerivAt_besselK_succ : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z →
    HasDerivAt (besselK (ν + 1)) (-besselK ν z - ((ν + 1) / z) * besselK (ν + 1) z) z
  wronskian : ∀ (ν z : ℝ), 0 ≤ ν → 0 < z →
    besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z = 1 / z
  ratioI_small : ∀ (ν : ℝ), 0 ≤ ν →
    Tendsto (fun z : ℝ => besselI (ν + 1) z / (z * besselI ν z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (2 * ν + 2)))
  ratioK_large : ∀ (ν : ℝ), 0 ≤ ν →
    Tendsto (fun z : ℝ => besselK (ν + 1) z / besselK ν z) atTop (nhds 1)
  hatInd_ball_besselJ : ∀ (d : ℕ), 2 ≤ d → ∀ (R : ℝ), 0 < R → ∀ (K : Euc d), K ≠ 0 →
    hatInd (Metric.ball (0 : Euc d) R) K =
      (((2 * Real.pi * R / ‖K‖) ^ ((d : ℝ) / 2) * besselJ ((d : ℝ) / 2) (R * ‖K‖) : ℝ) : ℂ)
  watson_13_53_integral : ∀ (ν a c : ℝ), 0 ≤ ν → 0 < a → 0 < c →
    (∫ r in Set.Ioi (0 : ℝ), r * (besselJ ν (a * r)) ^ 2 / (r ^ 2 + c ^ 2)) =
      besselI ν (a * c) * besselK ν (a * c)

/-- De Giorgi perimeter `Per(O) ∈ [0, ∞]` on `ℝ^d` (`d ≥ 2`) with the classical Ambrosio–Fusco–Pallara
and Galerne properties: coarea on smooth level sets, Euclidean isoperimetric inequality,
`L¹` lower semicontinuity, and finite-perimeter covariogram bound and directional derivative. -/
structure DeGiorgiPerimeterData (d : ℕ) (hd : 2 ≤ d) where
  Per : Set (Euc d) → ℝ≥0∞
  coarea_strip : ∀ (f : Euc d → ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → MemLp f 2 volume →
    ∫⁻ s in Set.Ioo ((1 : ℝ) / 4) ((3 : ℝ) / 4), Per {x : Euc d | s < f x} ≤
      ∫⁻ x in {x : Euc d | (1 : ℝ) / 4 < f x ∧ f x < (3 : ℝ) / 4},
        ENNReal.ofReal ‖fderiv ℝ f x‖
  isoperimetric : ∃ c_iso : ℝ, 0 < c_iso ∧
    ∀ (E : Set (Euc d)), MeasurableSet E → volume E < ⊤ →
      ENNReal.ofReal (c_iso * (vol E) ^ (((d : ℝ) - 1) / (d : ℝ))) ≤ Per E
  lsc_vol : ∀ (O : Set (Euc d)) (Es : ℕ → Set (Euc d)),
    MeasurableSet O → (∀ j : ℕ, MeasurableSet (Es j)) →
    Tendsto (fun j : ℕ => volume (symmDiff (Es j) O)) atTop (nhds 0) →
    Per O ≤ liminf (fun j : ℕ => Per (Es j)) atTop
  covariogram_le : ∀ (O : Set (Euc d)),
    MeasurableSet O → volume O < ⊤ → Per O < ⊤ →
    ∀ (h : Euc d),
      vol O - vol (O ∩ ((fun x : Euc d => x + h) '' O)) ≤
        ((1 : ℝ) / 2) * ‖h‖ * (Per O).toReal
  reducedBdryLimit : ∀ (O : Set (Euc d)),
    MeasurableSet O → volume O < ⊤ → Per O < ⊤ →
    ∃ (g : Euc d → ℝ) (σ_bdry : Measure (Euc d)),
      IsFiniteMeasure σ_bdry ∧
      (∀ᵐ u ∂σ_bdry, ‖u‖ = 1) ∧
      σ_bdry Set.univ = Per O ∧
      (∀ z : Euc d, g z = ((1 : ℝ) / 2) * ∫ u : Euc d, |inner ℝ u z| ∂σ_bdry) ∧
      (∀ z : Euc d,
        Tendsto (fun t : ℝ =>
          (vol O - vol (O ∩ ((fun x : Euc d => x + t • z) '' O))) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (g z)))

/-- Rounded-down lower bounds for the first 40 Dirichlet eigenvalues of the unit disc in `ℝ²`
(22 distinct squared positive Bessel `J_m` zeros below `180`, with exact multiplicities 1 for
`J_0` and 2 for `J_m, m ≥ 1`; Courant–Hilbert Vol. I Ch. V §5.5; Henrot 2006 §1.2.5;
F. W. J. Olver (ed.), Royal Society Math. Tables Vol. 7, 1960, Table I (`0 ≤ n ≤ 20`);
Abramowitz–Stegun Table 9.5 (`0 ≤ n ≤ 8`), p. 409; NIST DLMF §10.21). -/
def unitDiscEigLower40 : Fin 40 → ℝ :=
  ![5.78,
    14.68, 14.68,
    26.37, 26.37,
    30.47,
    40.70, 40.70,
    49.21, 49.21,
    57.58, 57.58,
    70.84, 70.84,
    74.88,
    76.93, 76.93,
    95.27, 95.27,
    98.72, 98.72,
    103.49, 103.49,
    122.42, 122.42,
    122.90, 122.90,
    135.02, 135.02,
    139.04,
    149.45, 149.45,
    152.24, 152.24,
    169.39, 169.39,
    177.52, 177.52,
    178.33, 178.33]

/-- Classical low-eigenvalue theorems used in Lemmas 5.4 and 5.5 (existence of discrete
Dirichlet Laplacian spectrum on bounded open sets, Faber–Krahn and Krahn–Szegő on bounded
open sets, Watson Bessel-`J` zero bounds §15.3 and §15.51, Luttinger heat-trace inequality
on smooth bounded open sets in `ℝ²`, and the 40 rounded-down squared Bessel zeros of the
unit disc below `180`). -/
structure LowEigenvalueClassicalData where
  besselJFirstZero : ℕ → ℝ
  besselJFirstZero_pos : ∀ d : ℕ, 2 ≤ d → 0 < besselJFirstZero d
  besselJFirstZero_d3 : besselJFirstZero 3 = Real.pi
  besselJZeros : ℕ → ℕ → ℝ
  besselJZeros_zero : ∀ d : ℕ, 2 ≤ d → besselJZeros d 0 = besselJFirstZero d
  besselJZeros_pos : ∀ d k : ℕ, 2 ≤ d → 0 < besselJZeros d k
  watson_15_51_sum : ∀ d : ℕ, 2 ≤ d →
    HasSum (fun k : ℕ => (besselJZeros d k) ^ (-4 : ℝ))
      (1 / (16 * ((d : ℝ) / 2) ^ 2 * ((d : ℝ) / 2 + 1)))
  dirichlet_spectrum_exists : ∀ (d : ℕ), 2 ≤ d →
    ∀ (U : Set (Euc d)), IsFiniteVolOpen U → Bornology.IsBounded U →
      Nonempty (DirichletSpectrumData d U)
  faber_krahn : ∀ (d : ℕ), 2 ≤ d → ∀ (O : Set (Euc d)),
    IsFiniteVolOpen O → Bornology.IsBounded O →
    ∀ (D : DirichletSpectrumData d O),
      (besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤ D.eig 0
  krahn_szego : ∀ (d : ℕ), 2 ≤ d → ∀ (O : Set (Euc d)),
    IsFiniteVolOpen O → Bornology.IsBounded O →
    ∀ (D : DirichletSpectrumData d O),
      (2 : ℝ) ^ ((2 : ℝ) / (d : ℝ)) * (besselJFirstZero d) ^ 2 / (equivRadius O) ^ 2 ≤ D.eig 1
  watson_15_3 : ∀ d : ℕ, 2 ≤ d →
    ((d : ℝ) / 2 - 1) * ((d : ℝ) / 2 + 1) < (besselJFirstZero d) ^ 2
  unitDiscEigs : DirichletSpectrumData 2 (Metric.ball (0 : Euc 2) 1)
  unitDisc_first40 : ∀ k : Fin 40, unitDiscEigLower40 k ≤ unitDiscEigs.eig k.1
  unitDisc_eig40_ge : (180 : ℝ) ≤ unitDiscEigs.eig 40
  luttinger_heat_trace : ∀ (O : Set (Euc 2)), IsSmoothBoundedOpen O →
    ∀ (D : DirichletSpectrumData 2 O) (t : ℝ), 0 < t →
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * (vol O / Real.pi) * D.eig k))) ≤
        (∑' k : ℕ, ENNReal.ofReal (Real.exp (-t * unitDiscEigs.eig k)))

/-! ## Discrete lattice `ℤ^d` (100% unconditional, zero classical input structures) -/

/-- Integer lattice `ℤ^d`. -/
abbrev Lat (d : ℕ) := Fin d → ℤ

/-- Nearest-neighbor adjacency `|x - y|_1 = 1` on `ℤ^d`. -/
def latAdj {d : ℕ} (x y : Lat d) : Prop :=
  (∑ i : Fin d, |x i - y i|) = 1

instance instDecidableLatAdj {d : ℕ} (x y : Lat d) : Decidable (latAdj x y) :=
  inferInstanceAs (Decidable ((∑ i : Fin d, |x i - y i|) = 1))

theorem latAdj_symm {d : ℕ} {x y : Lat d} (h : latAdj x y) : latAdj y x :=
  (Finset.sum_congr rfl fun i _ => abs_sub_comm (y i) (x i)).trans h

/-- Edge boundary `∂_e Ω` of a finite lattice set `Ω ⊂ ℤ^d`: directed bonds `(x, y)` with
`x ∈ Ω`, `y ∉ Ω`, and `|x - y|_1 = 1` (in bijection with undirected exiting bonds `{x, y}`). -/
def edgeBdry {d : ℕ} (Ω : Finset (Lat d)) : Finset (Lat d × Lat d) :=
  (Ω.product (Ω.biUnion fun x =>
    Finset.univ.biUnion fun i : Fin d =>
      {Function.update x i (x i + 1), Function.update x i (x i - 1)})).filter
    (fun p => latAdj p.1 p.2 ∧ p.2 ∉ Ω)

/-- Discrete Dirichlet Laplacian matrix `h_Ω` on `Ω ⊂ ℤ^d`:
`(h_Ω f)(x) = 2d f(x) - ∑_{y ∈ Ω, |y-x|=1} f(y)`. -/
def latLaplacian {d : ℕ} (Ω : Finset (Lat d)) : Matrix Ω Ω ℂ :=
  fun x y =>
    if x = y then (2 * (d : ℂ))
    else if latAdj x.1 y.1 then (-1 : ℂ)
    else 0

theorem latLaplacian_isHermitian {d : ℕ} (Ω : Finset (Lat d)) :
    (latLaplacian Ω).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, latLaplacian, latLaplacian]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hyx : y ≠ x := Ne.symm hxy
    by_cases hadj : latAdj x.1 y.1
    · have hadj' : latAdj y.1 x.1 := latAdj_symm hadj
      simp [hxy, hyx, hadj, hadj']
    · have hadj' : ¬ latAdj y.1 x.1 := fun h => hadj (latAdj_symm h)
      simp [hxy, hyx, hadj, hadj']

/-- Eigenvalues `e_1 ≤ e_2 ≤ ... ≤ e_{|Ω|}` of the discrete Dirichlet Laplacian `h_Ω`,
sorted in nondecreasing order (0-indexed: `latEigs Ω 0 = e_1`). -/
def latEigs {d : ℕ} (Ω : Finset (Lat d)) : Fin (Fintype.card Ω) → ℝ :=
  fun j => (latLaplacian_isHermitian Ω).eigenvalues₀ j.rev

/-- Dispersion symbol `ε(k) = ∑_{i=1}^d (2 - 2 cos k_i)` of the discrete Laplacian on `𝕋^d`. -/
def latSymbol {d : ℕ} (k : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (2 - 2 * Real.cos (k i))

/-- Fundamental domain `[-π, π)^d` representing the `d`-torus `𝕋^d = (ℝ / 2πℤ)^d`. -/
abbrev TorusBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ico (-Real.pi) Real.pi)

/-- Fermi sea `A(μ) = {p ∈ [-π, π)^d : ε(p) < μ}` at chemical potential `μ`. -/
def fermiSet {d : ℕ} (μ : ℝ) : Set (Fin d → ℝ) :=
  {p : Fin d → ℝ | p ∈ TorusBox d ∧ latSymbol p < μ}

/-- Volume of the Fermi sea `A(μ)` inside `[-π, π)^d`. -/
def fermiVol (d : ℕ) (μ : ℝ) : ℝ :=
  (volume (fermiSet (d := d) μ)).toReal

/-- Free-fermion ground-state energy per site `e(ρ) = (2π)^{-d} ∫_{A(μ)} ε(p) dp`. -/
def fermiEnergy (d : ℕ) (μ : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) * ∫ p in fermiSet (d := d) μ, latSymbol p


/-! ## Compared Headline Statements (7 compared theorems) -/

/-- **Theorem 1.1 (Dirichlet, eq. (1.3))**.
Assumes `d ≥ 2`, finite-volume open set `O ⊂ ℝ^d` (`0 < |O| < ∞`), `σ ≥ 1`, `Λ > 0`,
classical Dirichlet spectral data `D`, Yukawa/Riesz rearrangement data `Y`, and Watson's modified
Bessel data `B`. Concludes both inequalities of eq. (1.3):
`∑_k (Λ - λ_k)_+^σ ≤ L_{σ,d} Λ^{σ+d/2} ⟨1_O, (1 - (d+2)/(12Λ) Δ)^{-1} 1_O⟩`
`≤ L_{σ,d} |O| Λ^{σ+d/2} (1 - d / √((d+1)² + (48/(d+2)) Λ R_O²))`. -/
theorem thm_1_1_dirichlet
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (Y : YukawaRieszData d)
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
  sorry

/-- **Theorem 1.2 (Neumann, eq. (1.4))**.
Assumes `d ≥ 2`, `σ ≥ 1`, and classical De Giorgi perimeter data `P` on `ℝ^d`.
Concludes that there exists `c > 0` (quantified after `d, σ, P`, independent of `O, N, Λ`) such
that for every non-empty finite-volume open set `O ⊂ ℝ^d` (`0 < |O| < ∞`), every abstract
extended-real Neumann Riesz-mean data `N` (including domains with non-discrete spectrum / infinite
trace), and every `Λ > 0`,
`Tr(Λ - H)_+^σ ≥ L_{σ,d} |O| Λ^{σ+d/2} + c min(|O| Λ^{σ+d/2}, |O|^{(d-1)/d} Λ^{σ+(d-1)/2})`. -/
theorem thm_1_2_neumann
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
  sorry

/-- **Theorem 1.3 (Perimeter, eqs. (1.5) and (1.6))**.
Assumes `d ≥ 2`, non-empty finite-volume open set `O ⊂ ℝ^d` (`0 < |O| < ∞`), `σ ≥ 1`, classical
Dirichlet spectral data `D`, abstract extended-real Neumann Riesz data `N`, and classical
De Giorgi perimeter data `P`.
(Both eq. (1.5) and eq. (1.6) are bundled into one combined theorem taking both `D` and `N`;
inside the library the Dirichlet bound uses only `D, P` and the Neumann bound uses only `N, P`.)
Concludes both asymptotic perimeter liminf inequalities in `ℝ≥0∞` (capturing `Per(O) < ∞`,
`Per(O) = ∞`, and non-discrete Neumann operators with `Tr(Λ - H)_+^σ = ∞`):
- Dirichlet (1.5): `liminf_{Λ→∞} Λ^{-σ-(d-1)/2} (L_{σ,d}|O|Λ^{σ+d/2} - ∑ (Λ - λ_k)_+^σ) ≥ (1/16) L_{σ,d-1} Per(O)`
- Neumann (1.6): `liminf_{Λ→∞} Λ^{-σ-(d-1)/2} (Tr(Λ - H)_+^σ - L_{σ,d}|O|Λ^{σ+d/2}) ≥ (1/(2π²)) L_{σ,d-1} Per(O)`. -/
theorem thm_1_3_perimeter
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
  sorry

/-- **Theorem 1.4 (Pólya's bound for sums of Dirichlet eigenvalues)**.
Assumes `d ≥ 2`, non-empty finite-volume open set `O ⊂ ℝ^d` (`0 < |O| < ∞`), `n ≥ 1`, classical
Dirichlet spectral data `D`, Yukawa/Riesz rearrangement data `Y`, modified Bessel data `B`, and
classical low-eigenvalue inputs `L` (Faber–Krahn and Krahn–Szegő on bounded open sets, Watson
Bessel-`J` bounds, Luttinger heat trace on smooth bounded open sets in `ℝ²`, and 40 rounded-down
disc eigenvalue lower bounds).
Concludes `∑_{k=1}^n λ_k ≥ ∑_{k=1}^n P_k`. -/
theorem thm_1_4_dirichlet_sums
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (Y : YukawaRieszData d)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData)
    (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range n, polyaNum O ((k + 1 : ℕ) : ℝ)) ≤
      (∑ k ∈ Finset.range n, D.eig k) := by
  sorry

/-- **Theorem 1.5 (Pólya's bound for sums of Neumann min-max numbers, eqs. (1.7) and (1.8))**.
Assumes `d ≥ 2`, classical De Giorgi perimeter data `P`, Yukawa/Riesz rearrangement data `Y`, and
modified Bessel data `B`. Concludes that there exists `c_d > 0` (quantified after `d, P, Y, B`,
independent of `O, N, n`) such that for every non-empty finite-volume open set `O ⊂ ℝ^d`
(`0 < |O| < ∞`) and every abstract Neumann data `N`:
- (1.7): for all `n ≥ 1`, `∑_{k=1}^n μ_k ≤ (d/(d+2)) n P_n - c_d |O|^{-2/d} n^{1+1/d}`,
- (1.8): for all `n ≥ n_d` (`n_2 = 50`, `n_d = 5d` for `d ≥ 3`),
  `∑_{k=1}^n μ_k ≤ ∑_{k=0}^{n-1} P_k`. -/
theorem thm_1_5_neumann_sums
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd)
    (Y : YukawaRieszData d)
    (B : ModifiedBesselData) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        ∀ (N : NeumannRieszData d O),
          (∀ n : ℕ, 1 ≤ n →
            (∑ k ∈ Finset.range n, N.mu k) ≤
              ((d : ℝ) / ((d : ℝ) + 2)) * (n : ℝ) * polyaNum O (n : ℝ) -
                c_d * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ (1 + 1 / (d : ℝ))) ∧
          (∀ n : ℕ, neumannThreshold d ≤ n →
            (∑ k ∈ Finset.range n, N.mu k) ≤
              (∑ k ∈ Finset.range n, polyaNum O (k : ℝ))) := by
  sorry

/-- **Corollary 1.6 (Infinitely many eigenvalues satisfy Pólya's bound)**.
Assumes `d ≥ 2`, classical De Giorgi perimeter data `P`, Yukawa/Riesz rearrangement data `Y`, and
modified Bessel data `B`. Concludes that there exists `c > 0` (quantified after `d, P, Y, B`,
independent of `O, D, N`) such that for every non-empty finite-volume open set `O ⊂ ℝ^d`
(`0 < |O| < ∞`), every Dirichlet data `D`, and every abstract Neumann data `N`:
- `λ_k ≥ P_k + c |O|^{-2/d} k^{1/d}` for infinitely many `k` (`k+1` in 0-indexed `D.eig k`),
- `μ_{k+1} ≤ P_k - c |O|^{-2/d} k^{1/d}` for infinitely many `k` (0-indexed `N.mu k` vs `P_k`). -/
theorem cor_1_6_infinite
    (d : ℕ) (hd : 2 ≤ d)
    (P : DeGiorgiPerimeterData d hd)
    (Y : YukawaRieszData d)
    (B : ModifiedBesselData) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (O : Set (Euc d)), IsFiniteVolOpen O →
        (∀ (D : DirichletSpectrumData d O),
          ∃ᶠ (k : ℕ) in atTop,
            polyaNum O ((k + 1 : ℕ) : ℝ) +
              c * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) ≤
              D.eig k) ∧
        (∀ (N : NeumannRieszData d O),
          ∃ᶠ (k : ℕ) in atTop,
            N.mu k ≤
              polyaNum O (k : ℝ) -
                c * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (k : ℝ) ^ (1 / (d : ℝ))) := by
  sorry

/-- **Theorem 1.8 (Freericks–Lieb–Ueltschi lattice bound, eq. (1.10)) — 100% UNCONDITIONAL**.
Assumes only `d ≥ 1` and `0 < ρ < 1` (zero external hypotheses; proved from Lean's three standard
axioms only). Concludes that there exist a Fermi level `μ` with `fermiVol d μ = (2π)^d ρ` and a
constant `α > 0` such that for every finite lattice domain `Ω ⊂ ℤ^d` and every `1 ≤ N < |Ω|`
with `N = ρ |Ω|`,
`e_1 + ... + e_N ≥ |Ω| * fermiEnergy d μ + α * |∂_e Ω|` (where `fermiEnergy d μ` represents `e(ρ)`
at chemical potential `μ` for `(h_Ω f)(x) = 2d f(x) - ∑_{y ∈ Ω, |y-x|_1 = 1} f(y)`). -/
theorem thm_1_8_lattice
    (d : ℕ) (hd : 1 ≤ d) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ (μ α : ℝ),
      fermiVol d μ = (2 * Real.pi) ^ d * ρ ∧
      0 < α ∧
      ∀ (Ω : Finset (Lat d)) (N : ℕ),
        1 ≤ N → N < Ω.card → (N : ℝ) = ρ * (Ω.card : ℝ) →
        (Ω.card : ℝ) * fermiEnergy d μ + α * ((edgeBdry Ω).card : ℝ) ≤
          (∑ j : Fin (Fintype.card Ω) with j.1 < N, latEigs Ω j) := by
  sorry

end PolyaSums

end
