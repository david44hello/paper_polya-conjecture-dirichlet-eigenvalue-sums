-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PolyaSums.Defs.Basic
public import PolyaSums.Proofs.ElemCalculus
public import PolyaSums.Proofs.DirichletPair
public import PolyaSums.Proofs.SmallNDirichlet
public import PolyaSums.Proofs.NeumannAndTail
public import PolyaSums.Proofs.Perimeter
public import PolyaSums.Proofs.NeumannSums
public import PolyaSums.Proofs.Magnetic
public import PolyaSums.Proofs.Lattice

/-!
# Headline Statements of the Paper

All 9 headline results from *Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set* (Version 1):
- Theorem 1.1 (`ac:thm:dirichlet`): Dirichlet Riesz-mean bound with resolvent & ball remainder
- Theorem 1.2 (`ac:thm:neumann`): Neumann Riesz-mean lower bound with explicit Weyl-order remainder
- Theorem 1.3 (`ac:thm:perimeter`): Asymptotic perimeter-law liminf bounds (Dirichlet and Neumann)
- Theorem 1.4 (`ac:thm:mean`): Pólya's conjecture for sums of Dirichlet eigenvalues
- Theorem 1.5 (`ac:thm:meanN`): Pólya-type bounds for sums of Neumann min-max numbers (1.7)-(1.8)
- Corollary 1.6 (`ac:cor:infinite`): Infinitely many Dirichlet & Neumann eigenvalues satisfy Pólya
- Corollary 1.7 (`ac:cor:convex`): Nonincreasing convex functions, Riesz means (1.9), and zeta bound
- Theorem 1.8 (`ac:thm:lattice`): Freericks–Lieb–Ueltschi lattice bound (100% unconditional)
- Theorem 6.1 (`ac:thm:magnetic`): Constant magnetic field in `ℝ²` Riesz-mean remainder bound
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PolyaSums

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
          (48 / ((d : ℝ) + 2)) * Λ * (equivRadius O) ^ 2)) :=
  thm_1_1_dirichlet_proof d hd O hO D (Y.resolvent_rearrangement (by omega)) B σ Λ hσ hΛ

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
            N.rieszTrace σ Λ :=
  thm_1_2_neumann_proof d hd σ hσ P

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
            ENNReal.ofReal (L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2)))) atTop :=
  thm_1_3_perimeter_proof d hd O hO D N P σ hσ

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
      (∑ k ∈ Finset.range n, D.eig k) :=
  thm_1_4_dirichlet_sums_proof d hd O hO D (Y.resolvent_rearrangement (by omega)) B L n hn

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
  obtain ⟨c_d, hc_d, hpart1⟩ := thm_1_5_part1_proof d hd P
  exact ⟨c_d, hc_d, fun O hO N =>
    ⟨fun n hn => hpart1 O hO N n hn,
     fun n hn => thm_1_5_part2_proof d hd O hO N (Y.resolvent_rearrangement (by omega)) B n hn⟩⟩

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
  obtain ⟨c₁, hc₁, hD⟩ := cor_1_6_dirichlet_of_bound d hd
  obtain ⟨c_d, hc_d, hpart1⟩ := thm_1_5_part1_proof d hd P
  obtain ⟨c₂, hc₂, hN⟩ := cor_1_6_neumann_of_bound d hd c_d hc_d
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun O hO => ⟨?_, ?_⟩⟩
  · intro D
    have hD' := hD O hO D.eig (fun Λ hΛ => by
      obtain ⟨hs, h1, h2⟩ := thm_1_1_dirichlet_proof d hd O hO D
        (Y.resolvent_rearrangement (by omega)) B 1 Λ le_rfl hΛ
      refine ⟨?_, ?_⟩
      · simpa [Real.rpow_one] using hs
      · simpa [Real.rpow_one] using h1.trans h2)
    refine hD'.mono fun k hk => le_trans ?_ hk
    have hvol : 0 ≤ (vol O) ^ (-(2 : ℝ) / (d : ℝ)) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hk_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul : min c₁ c₂ * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) ≤
        c₁ * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hvol) hk_nn
    linarith
  · intro N
    have hN' := hN O hO N.mu (fun n hn => hpart1 O hO N n hn)
    refine hN'.mono fun k hk => le_trans hk ?_
    have hvol : 0 ≤ (vol O) ^ (-(2 : ℝ) / (d : ℝ)) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hk_nn : 0 ≤ (k : ℝ) ^ (1 / (d : ℝ)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul : min c₁ c₂ * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (k : ℝ) ^ (1 / (d : ℝ)) ≤
        c₂ * (vol O) ^ (-(2 : ℝ) / (d : ℝ)) * (k : ℝ) ^ (1 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hvol) hk_nn
    linarith

/-- **Corollary 1.7 (Convex nonincreasing functions, Riesz means eq. (1.9), and zeta bound)**.
Assumes `d ≥ 2`, finite-volume open set `O ⊂ ℝ^d`, Dirichlet data `D`, Yukawa/Riesz rearrangement
data `Y`, modified Bessel data `B`, and low-eigenvalue data `L`. Concludes:
1. For every convex nonincreasing `f : ℝ → ℝ` with `f ≥ 0` on `(0, ∞)`:
   - finite partial sums satisfy `∑_{k=1}^n f(λ_k) ≤ ∑_{k=1}^n f(P_k)` (i.e., `∑_{k<n} f(λ_{k+1}) ≤ ∑_{k<n} f(P_{k+1})`) for all `n`,
   - unconditionally in `[0, ∞]`, `∑' k, ENNReal.ofReal (f(λ_{k+1})) ≤ ∑' k, ENNReal.ofReal (f(P_{k+1}))`.
2. Eq. (1.9): for all `σ ≥ 1` and `Λ > 0`,
   `∑_k (Λ - λ_k)_+^σ ≤ ∑_k (Λ - P_k)_+^σ ≤ L_{σ,d} |O| Λ^{σ+d/2}`.
3. Zeta bound: for all `s > d/2`, `k ↦ λ_{k+1}^{-s}` is summable and
   `∑' k, λ_{k+1}^{-s} ≤ (4π²)^{-s} (ω_d |O|)^{2s/d} Re(ζ(2s/d))`. -/
theorem cor_1_7_convex
    (d : ℕ) (hd : 2 ≤ d)
    (O : Set (Euc d)) (hO : IsFiniteVolOpen O)
    (D : DirichletSpectrumData d O)
    (Y : YukawaRieszData d)
    (B : ModifiedBesselData)
    (L : LowEigenvalueClassicalData) :
    (∀ (f : ℝ → ℝ),
      ConvexOn ℝ (Set.Ioi 0) f →
      AntitoneOn f (Set.Ioi 0) →
      (∀ x : ℝ, 0 < x → 0 ≤ f x) →
      (∀ n : ℕ,
        (∑ k ∈ Finset.range n, f (D.eig k)) ≤
          (∑ k ∈ Finset.range n, f (polyaNum O ((k + 1 : ℕ) : ℝ)))) ∧
      (∑' k : ℕ, ENNReal.ofReal (f (D.eig k))) ≤
        (∑' k : ℕ, ENNReal.ofReal (f (polyaNum O ((k + 1 : ℕ) : ℝ))))) ∧
    (∀ (σ Λ : ℝ), 1 ≤ σ → 0 < Λ →
      Summable (fun k : ℕ => posPart (Λ - D.eig k) ^ σ) ∧
      Summable (fun k : ℕ => posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ∧
      (∑' k : ℕ, posPart (Λ - D.eig k) ^ σ) ≤
        (∑' k : ℕ, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ∧
      (∑' k : ℕ, posPart (Λ - polyaNum O ((k + 1 : ℕ) : ℝ)) ^ σ) ≤
        L_const σ d * vol O * Λ ^ (σ + (d : ℝ) / 2)) ∧
    (∀ (s : ℝ), (d : ℝ) / 2 < s →
      Summable (fun k : ℕ => (D.eig k) ^ (-s)) ∧
      (∑' k : ℕ, (D.eig k) ^ (-s)) ≤
        (4 * Real.pi ^ 2) ^ (-s) * (unitBallVol d * vol O) ^ (2 * s / (d : ℝ)) *
          (riemannZeta ((2 * s / (d : ℝ) : ℝ) : ℂ)).re) :=
  cor_1_7_of_dirichlet_sums d hd O hO D.eig D.eig_pos D.eig_mono D.eig_tendsto
    (fun n hn => thm_1_4_dirichlet_sums_proof d hd O hO D
      (Y.resolvent_rearrangement (by omega)) B L n hn)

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
          (∑ j : Fin (Fintype.card Ω) with j.1 < N, latEigs Ω j) :=
  thm_1_8_lattice_proof d hd ρ hρ0 hρ1

/-- **Theorem 6.1 (Constant magnetic field in `ℝ²`)**.
Assumes `σ ≥ 1` and classical De Giorgi perimeter data `P` on `ℝ²`.
Concludes that there exists `c_σ > 0` (independent of `B` and `O`) such that for every
finite-volume open set `O ⊂ ℝ²`, every `B > 0`, every `Λ > 0`, and every classical magnetic
Landau data `M` on `(O, B)`:
`∑_k (Λ - λ_k(B))_+^σ ≤ (B |O| / (2π)) (∑_{n ≥ 0} (Λ - (2n+1)B)_+^σ) (1 - c_σ min(1, (Λ |O|)^{-1/2}))`. -/
theorem thm_6_1_magnetic
    (σ : ℝ) (hσ : 1 ≤ σ)
    (P : DeGiorgiPerimeterData 2 (le_refl 2)) :
    ∃ c_σ : ℝ, 0 < c_σ ∧
      ∀ (O : Set (Euc 2)), IsFiniteVolOpen O →
        ∀ (B Λ : ℝ), 0 < B → 0 < Λ →
          ∀ (M : MagneticLandauData O B),
            Summable (fun k : ℕ => posPart (Λ - M.eig k) ^ σ) ∧
            Summable (fun n : ℕ => posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) ∧
            (∑' k : ℕ, posPart (Λ - M.eig k) ^ σ) ≤
              (B * vol O / (2 * Real.pi)) *
                (∑' n : ℕ, posPart (Λ - (2 * (n : ℝ) + 1) * B) ^ σ) *
                (1 - c_σ * min 1 ((Λ * vol O) ^ (-(1 : ℝ) / 2))) :=
  thm_6_1_magnetic_proof σ hσ P

end PolyaSums

end
