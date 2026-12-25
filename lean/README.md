<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All nine main results of the paper are proved in the Lean library (seven compared with Comparator in `RegistryChallenge.lean`; Corollary 1.7 and Theorem 6.1 are proved in `PolyaSums` and omitted from the `RegistryChallenge.lean` comparison), given the spectral decomposition of the Dirichlet Laplacian, cited theorems from the literature (Berezin–Lieb, Reed–Simon, Frank–Laptev–Weidl, Aizenman–Lieb, Lieb–Loss, Stein–Weiss, Grafakos, Watson, Gradshteyn–Ryzhik, Ambrosio–Fusco–Pallara, Galerne, Faber–Krahn, Krahn–Szegő, Luttinger, Courant–Hilbert, Olver, Abramowitz–Stegun, Folland, Erdős–Loss–Vougalter), and — for the Neumann and magnetic results — abstract trace/sequence and Landau-basis interfaces satisfying the listed classical properties (that the Neumann and magnetic operators satisfy them is not proved in Lean; zero custom Lean axioms, with Theorem 1.8 proved unconditionally without external hypothesis structures). Each theorem uses only the inputs in its statement.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the seven compared theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya-conjecture-dirichlet-eigenvalue-sums/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set

Theorem numbers as in version 1 of the paper.

1 of 9 main results (`PolyaSums.thm_1_8_lattice`, Theorem 1.8) is proved unconditionally without external hypothesis structures, and 8 (`thm_1_1_dirichlet`, `thm_1_2_neumann`, `thm_1_3_perimeter`, `thm_1_4_dirichlet_sums`, `thm_1_5_neumann_sums`, `cor_1_6_infinite`, `cor_1_7_convex`, `thm_6_1_magnetic`) are proved from the spectral decomposition of the Dirichlet Laplacian, abstract Neumann trace/sequence and magnetic Landau-basis interfaces, and cited theorems of Berezin–Lieb, Reed–Simon, Frank–Laptev–Weidl, Aizenman–Lieb, Lieb–Loss, Stein–Weiss, Grafakos, Watson, Gradshteyn–Ryzhik, Ambrosio–Fusco–Pallara, Galerne, Faber–Krahn, Krahn–Szegő, Luttinger, Courant–Hilbert, Olver, Abramowitz–Stegun, Folland, and Erdős–Loss–Vougalter, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Short setup and exhaustion reductions packaged inside those inputs are disclosed explicitly under "What is assumed" below. Seven of the nine main results (`thm_1_1_dirichlet`, `thm_1_2_neumann`, `thm_1_3_perimeter`, `thm_1_4_dirichlet_sums`, `thm_1_5_neumann_sums`, `cor_1_6_infinite`, `thm_1_8_lattice`) are compared by Comparator in `RegistryChallenge.lean` / `comparator.json`; Corollary 1.7 (`PolyaSums.cor_1_7_convex`) and Theorem 6.1 (`PolyaSums.thm_6_1_magnetic`) are proved in `PolyaSums/Paper/Statements.lean` and omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums).

## What is proved

All nine main theorems are proved in `PolyaSums/Paper/Statements.lean` (exported through `RegistrySolution.lean`), with zero `sorry` in `PolyaSums` and zero custom `axiom` declarations. Throughout, the Dirichlet continuum theorems are for $`-\Delta`$ (kinetic symbol $`|p|^2`$), with Pólya numbers $`P_s = 4\pi^2 (s / (\omega_d |O|))^{2/d}`$ where $`\omega_d`$ is the volume of the unit ball in $`\mathbb{R}^d`$; the Neumann theorems hold for any abstract `NeumannRieszData` given `DeGiorgiPerimeterData` (and, for Theorem 1.3, also `DirichletSpectrumData` because both halves are bundled into one statement; for Theorem 1.5 and Corollary 1.6, also `RieszResolventRearrangement` and `ModifiedBesselData`; the Neumann operator $`H`$ is not constructed in Lean); and library-only Theorem 6.1 holds for any abstract `MagneticLandauData` given `DeGiorgiPerimeterData` for $`d = 2`$ (the magnetic operator is not constructed in Lean).

### Compared with Comparator (7 theorems in `RegistryChallenge.lean` / `comparator.json`)

1. **`PolyaSums.thm_1_1_dirichlet`** — Theorem 1.1, eq. (1.3): given `DirichletSpectrumData`, `RieszResolventRearrangement`, and `ModifiedBesselData`, proves the Dirichlet Riesz-mean bound with the Fourier resolvent form `resolventForm O c` ($`(2\pi)^{-d}\int |\widehat{\mathbf{1}_O}(K)|^2/(1+c|K|^2)\,dK`$; its equality with $`\langle \mathbf{1}_O, (1-c\Delta)^{-1}\mathbf{1}_O\rangle`$ is not proved in Lean) and the explicit ball remainder, for all $`d \ge 2`$, every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$, $`\sigma \ge 1`$, and $`\Lambda > 0`$.
2. **`PolyaSums.thm_1_2_neumann`** — Theorem 1.2, eq. (1.4): for each $`d \ge 2`$, $`\sigma \ge 1`$, and `DeGiorgiPerimeterData` $`P`$, gives a constant $`c > 0`$ (independent of $`O, N, \Lambda`$) such that the Neumann Riesz-mean lower bound with Weyl-order remainder holds for every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$, every abstract extended-real `NeumannRieszData` $`N`$ (allowing non-discrete spectrum and infinite extended-real trace), and every $`\Lambda > 0`$.
3. **`PolyaSums.thm_1_3_perimeter`** — Theorem 1.3, eqs. (1.5) and (1.6): combined theorem taking `DirichletSpectrumData`, abstract extended-real `NeumannRieszData`, and `DeGiorgiPerimeterData` $`P`$, bundling the asymptotic De Giorgi perimeter-law liminf bounds (covering both finite and infinite perimeter; differences are truncated at zero in $`\mathbb{R}_{\ge 0}^\infty`$, equivalent to the paper since $`\mathrm{Per}(O) > 0`$) for all $`d \ge 2`$, every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$, and $`\sigma \ge 1`$ (inside the library the Dirichlet and Neumann proofs each use only their own spectral structure).
4. **`PolyaSums.thm_1_4_dirichlet_sums`** — Theorem 1.4: given `DirichletSpectrumData`, `RieszResolventRearrangement`, `ModifiedBesselData`, and `LowEigenvalueClassicalData`, proves Pólya's bound for sums of Dirichlet eigenvalues $`\sum_{k=1}^n \lambda_k \ge \sum_{k=1}^n P_k`$ for all $`d \ge 2`$, every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$, and all $`n \ge 1`$.
5. **`PolyaSums.thm_1_5_neumann_sums`** — Theorem 1.5, eqs. (1.7) and (1.8): for each $`d \ge 2`$ and each `DeGiorgiPerimeterData` $`P`$, `RieszResolventRearrangement`, and `ModifiedBesselData`, gives a constant $`c_d > 0`$ (independent of $`O, N, n`$) such that for every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$ and every abstract `NeumannRieszData` $`N`$, the second-term bound eq. (1.7) holds for all $`n \ge 1`$, and $`\sum_{k=1}^n \mu_k \le \sum_{k=0}^{n-1} P_k`$ holds for all $`n \ge n_d`$ ($`n_2 = 50`$, $`n_d = 5d`$ for $`d \ge 3`$).
6. **`PolyaSums.cor_1_6_infinite`** — Corollary 1.6: for each $`d \ge 2`$ and each `DeGiorgiPerimeterData` $`P`$, `RieszResolventRearrangement`, and `ModifiedBesselData`, gives a constant $`c > 0`$ (independent of $`O, D, N`$) such that for every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$, every `DirichletSpectrumData` $`D`$, and every abstract `NeumannRieszData` $`N`$, infinitely many Dirichlet eigenvalues and infinitely many abstract Neumann min-max numbers satisfy Pólya's bound with a gain $`c |O|^{-2/d} k^{1/d}`$.
7. **`PolyaSums.thm_1_8_lattice`** — Theorem 1.8, eq. (1.10) (**unconditional**, zero hypothesis structures): Freericks–Lieb–Ueltschi lattice eigenvalue-sum bound with edge-boundary remainder for the lattice Laplacian $`(h_\Omega f)(x) = 2d f(x) - \sum_{y \in \Omega,\, |y-x|_1 = 1} f(y)`$ (dispersion $`\sum_{i=1}^d (2 - 2\cos k_i)`$, bottom of band at $`0`$) and $`|\partial_e \Omega| = |\{(x,y) \in \Omega \times \Omega^c : |x-y|_1 = 1\}|`$, for all $`d \ge 1`$, $`0 < \rho < 1`$, finite $`\Omega \subset \mathbb{Z}^d`$, and $`1 \le N < \lvert \Omega \rvert`$ with $`N = \rho \lvert \Omega \rvert`$.

### Also proved in `PolyaSums` (not compared in `RegistryChallenge.lean`)

8. **`PolyaSums.cor_1_7_convex`** — Corollary 1.7: given `DirichletSpectrumData`, `RieszResolventRearrangement`, `ModifiedBesselData`, and `LowEigenvalueClassicalData`, proves comparison of finite partial sums (and of infinite sums when $`\sum_k f(P_k) < \infty`$) for all nonincreasing convex functions $`f : (0, \infty) \to [0, \infty)`$, Riesz-mean inequality eq. (1.9) for $`\sigma \ge 1`$ and $`\Lambda > 0`$, and the Riemann zeta bound for $`s > d/2`$, for all $`d \ge 2`$ and every open $`O \subset \mathbb{R}^d`$ with $`0 < |O| < \infty`$.
9. **`PolyaSums.thm_6_1_magnetic`** — Theorem 6.1: for each $`\sigma \ge 1`$ and each `DeGiorgiPerimeterData` $`P`$ on $`\mathbb{R}^2`$, gives a constant $`c_\sigma > 0`$ (independent of $`B, O, \Lambda, M`$) such that the constant-magnetic-field Riesz-mean bound holds for every open $`O \subset \mathbb{R}^2`$ with $`0 < |O| < \infty`$, every $`B > 0`$, every $`\Lambda > 0`$, and every abstract `MagneticLandauData` $`M`$ with Landau levels $`(2n+1)B`$ ($`n \ge 0`$).

The analytic steps proved in Lean (from the hypothesis structures above where noted: Dirichlet pair inequality from `DirichletSpectrumData`; Proposition 2.2 polynomial step, Neumann Corollary 2.3, and Fourier form of Lemma 5.6 from `NeumannRieszData`, with Lemma 5.6's final bound also from `RieszResolventRearrangement` and `ModifiedBesselData`; Lemma 4.1 from `DeGiorgiPerimeterData`, and Section 4.4 eqs. (1.5)–(1.6) from `DeGiorgiPerimeterData` together with `DirichletSpectrumData` and `NeumannRieszData`; exact ball resolvent identity and Lemma 5.2 from `ModifiedBesselData`; Lemma 5.3 from `DirichletSpectrumData`, `RieszResolventRearrangement`, and `ModifiedBesselData`; Lemma 5.4 from `DirichletSpectrumData` and `LowEigenvalueClassicalData`; Lemma 5.5 from those inputs together; and `magnetic_landau_splitting` for eq. (6.2) from `MagneticLandauData`) include Plancherel for $`\widehat{\mathbf{1}_O}`$, the Dirichlet pair inequality for the spectral projection below $`\Lambda`$ (`DirichletPair.lean`), the polynomial step $`2A_r - A_r^2`$ and $`c_1 A_r + c_2 A_r^2`$ for Proposition 2.2 and Lemma 5.6 (`neumann_variational_poly` from `berezin_lieb_var` in `NeumannAndTail.lean`), the closed-form analysis and differential equation for the weight kernel $`W(k)`$ (Section 3, Lemma 3.1), the spherical-lens identity $`W_\infty - F(k) = W_N(k)`$ and the Fourier form of the trial-operator bounds (Corollary 2.3 and Lemma 5.6), the momentum-tail bound (Lemma 4.1), the radial integrals for $`W`$ and $`W_N`$ (Lemma 4.2), the perimeter-law Fourier inversion and Fatou/Aizenman–Lieb lift (Section 4.4), the exact ball resolvent identity (second half of Lemma 5.1, proved directly in Fourier space from Plancherel, Stein–Weiss / Grafakos, polar coordinates, and Watson §13.53) and the Segura/Watson Riccati bound Lemma 5.2 (`BesselBall.lean`), the large- and small-$`n`$ Dirichlet eigenvalue-sum bounds including the 10-row rational Taylor certificates for Luttinger's heat trace (Lemmas 5.3–5.5), the Fock displacement transition moments (`landauTransW_mean`, `landauTransW_variance`), the Hilbert–Schmidt operator splitting (`magnetic_landau_splitting`) used for eq. (6.2), the Chebyshev bound, and magnetic momentum-tail estimate (`FockLandau.lean` and `Magnetic.lean`), and a complete unconditional proof of Theorem 1.8 (showing some $`\alpha > 0`$ exists; formula (7.2) and identity (7.3) are not stated).

## What is assumed (explicit theorem parameters; zero custom axioms)

Theorem 1.8 assumes **nothing** beyond Lean's standard axioms. The eight continuum theorems take explicit Lean hypothesis structures (defined in `PolyaSums/Defs/Basic.lean`; the structures used by the seven compared theorems are repeated verbatim in `RegistryChallenge.lean`) as theorem parameters; these external inputs are not formalized in Lean because Mathlib v4.35.0 does not yet provide unbounded self-adjoint elliptic operators on open domains $`O`$, domain Sobolev spaces $`H^1_0(O)`$/$`H^1(O)`$, modified Bessel functions $`I_\nu, K_\nu`$ (Mathlib v4.35.0 defines `Complex.besselJ`, but lacks $`I_\nu, K_\nu`$ and the Bessel integral/zero identities used here, and `ModifiedBesselData.besselJ` is an abstract parameter not linked to `Complex.besselJ`), certified Bessel-$`J`$ zero tables, or De Giorgi perimeter. Specifically, the continuum setup inputs, cited literature theorems, and short setup/exhaustion reductions packaged in these structures are:

- **`DirichletSpectrumData d O`**: classical spectral decomposition of the Dirichlet Laplacian on an arbitrary finite-volume open set $`O \subset \mathbb{R}^d`$ (Frank–Laptev–Weidl 2023 Ch. 3 §3.1 / Prop. 3.1: discrete positive nondecreasing eigenvalues tending to $`\infty`$, complete orthonormal $`H^1_0(O)`$ weak eigenbasis, and Fourier kinetic energy identity).
- **`NeumannRieszData d O`**: abstract extended-real ($`\mathbb{R}_{\ge 0}^\infty`$) trace `rieszTrace` and min-max sequence `mu` satisfying the Aizenman–Lieb identity (`rieszTrace_aizenmanLieb`, Aizenman–Lieb 1978), `berezin_lieb_var` (packaging the Berezin–Lieb variational principle of Frank–Laptev–Weidl 2023 Prop. 1.24 / Berezin 1972 together with the spectral diagonalization of $`A_r`$ with eigenvalues in $`[0, 1]`$, eigenfunctions in $`H^1(O)`$, and the two trace formulas for $`\mathrm{Tr}(\Lambda - H)A_r`$ and $`\mathrm{Tr}(\Lambda - H)A_r^2`$ derived in the proof of Proposition 2.2; Lean derives the polynomial step to $`2A_r - A_r^2`$ and $`c_1 A_r + c_2 A_r^2`$ from `berezin_lieb_var`), and `minmax_duality` (only the first equality of eq. (5.4), for $`n \ge 1`$ with $`\mu_n > 0`$; the upper bound by a supremum in printed (5.4) is not assumed; Reed–Simon IV Thm. XIII.1 / Frank–Laptev–Weidl 2023 §1.1 / Prop. 1.24). The structure does not contain the Neumann Laplacian operator; that the actual Neumann trace and min-max numbers satisfy these properties is outside Lean.
- **`RieszResolventRearrangement d`**: directly states the first inequality of Lemma 5.1 between `resolventForm O (m⁻¹ ^ 2)` and the equal-volume ball `Metric.ball 0 (equivRadius O)` (the positivity and radial monotonicity of the Yukawa kernel, Lieb–Loss 2001 Thm. 6.23, and its derivation from Riesz symmetric-decreasing rearrangement, Lieb–Loss 2001 Thm. 3.7, are outside Lean).
- **`ModifiedBesselData`**: classical properties of abstract Bessel functions `besselJ`, `besselI`, and `besselK` from published references: Watson's derivative recurrences, positivity, Wronskian, and asymptotics (Watson 1944 Ch. III §3.7–3.71 and Ch. VII §7.23), the Fourier transform of the indicator function of a Euclidean ball (`hatInd_ball_besselJ`, Stein–Weiss 1971 Ch. IV Thm. 4.15, p. 158; Grafakos 2014 Appendix B.5, pp. 577–578), and Watson's Bessel-product integral (`watson_13_53_integral`, Watson 1944 Ch. XIII §13.53 eq. (4), pp. 429–430; Gradshteyn–Ryzhik 2007 formula 6.541(1), p. 667; NIST DLMF 10.22.69). The exact ball resolvent identity (second half of Lemma 5.1) and the Segura/Watson Riccati bound (Lemma 5.2) are proved in Lean (`BesselBall.lean`).
- **`DeGiorgiPerimeterData d hd`**: Ambrosio–Fusco–Pallara (2000 Thm. 3.36, Prop. 3.38, and Thms. 3.40, 3.46) and Galerne (2011 Prop. 5, Thm. 14) properties for an abstract function `Per` (one-sided smooth-level-set coarea inequality on levels in $`(1/4, 3/4)`$, Euclidean isoperimetric inequality with some positive constant $`c > 0`$ rather than the sharp constant, $`L^1`$ lower semicontinuity, finite-perimeter covariogram bound, and directional derivative via the reduced-boundary normal measure). `besselJ`, `besselI`, `besselK`, and `Per` are abstract functions with the listed properties; that the classical Bessel functions and De Giorgi perimeter satisfy them is outside Lean.
- **`LowEigenvalueClassicalData`**: Faber–Krahn and Krahn–Szegő (Henrot 2006 Thms. 3.2.1, 4.1.1) and Luttinger's 2D heat-trace isoperimetric inequality (Luttinger 1973 §III), each assumed directly for every open set of finite volume (the paper's exhaustion extension from bounded open sets is not formalized in Lean), together with Watson's §15.3 lower bound and the exact §15.51 inverse-fourth-power sum (`HasSum`) for abstract numbers `besselJFirstZero` and `besselJZeros` (with the value $`\pi`$ for $`d = 3`$), a `DirichletSpectrumData` instance for the unit disc, and the rounded-down lower bounds for its first 40 Dirichlet eigenvalues (22 distinct squared Bessel-$`J_m`$ zeros below 180 with exact multiplicities, and the 41st $`\ge 180`$: Courant–Hilbert Vol. I Ch. V §5.5; Henrot 2006 §1.2.5; F. W. J. Olver (ed.), *Royal Society Mathematical Tables, Vol. 7: Bessel Functions, Part III*, 1960, Table I for $`0 \le n \le 20`$; Abramowitz–Stegun Table 9.5 for $`0 \le n \le 8`$, p. 409; NIST DLMF §10.21; packaged in `unitDisc_first40` and `unitDisc_eig40_ge`).
- **`MagneticLandauData O B`** (used only by `PolyaSums.thm_6_1_magnetic`, which is proved in `PolyaSums` and not in `RegistryChallenge.lean`): classical Landau-level orthonormal basis `landauBasis` on $`L^2(\mathbb{R}^2)`$, an orthonormal system `efunc` supported in $`O`$ whose magnetic kinetic energy in `landauBasis` is `eig k` (the magnetic operator $`(-i\nabla - A)^2`$ itself, the eigenvalue equation, and completeness of `efunc` are not in Lean), local Landau density $`B|O|/(2\pi)`$, and the Moyal / Weyl–Plancherel Hilbert–Schmidt formula eq. (6.3) for $`u = \mathbf{1}_O`$ (`landau_weyl_plancherel`, Folland 1989 Thm. 1.30; Erdős–Loss–Vougalter 2000 §2) for the explicitly defined Fock-space transition probabilities `landauTransW`. The transition moments (`landauTransW_mean`, `landauTransW_variance`) and the Hilbert–Schmidt operator splitting (`magnetic_landau_splitting`) used for eq. (6.2) are proved in Lean (`PolyaSums/Proofs/FockLandau.lean`).

## What is not formalized

- Proposition 2.1 in its general form for every finite-rank operator $`0 \le \gamma \le 1`$ with range in $`H^1_0(O)`$ (only the spectral-projection case needed for Corollary 2.3 and Theorem 1.1 is proved in Lean).
- Remark 2.4.
- The remark in Corollary 1.6 that the Neumann min-max numbers $`\mu_k`$ are eigenvalues when the Neumann spectrum is discrete (Lean proves the inequality for the sequence `mu` of any `NeumannRieszData`; that the min-max numbers of $`H`$ form such a sequence is not proved in Lean).
- The discussion of $`n \le 3`$ Neumann sums at the end of Section 5.4 (Weinberger and Bucur–Henrot remarks).
- Remark 6.2 (the fractional Laplacian remark).
- Formula (7.2), identity (7.3), and Remark 7.1 (asymptotic low-density behavior, the numerical value $`0.02958\dots`$ at $`d=2, \rho=1/2`$, and the explicit lower bound eq. (7.4) for $`\alpha(\rho)`$; Theorem 1.8 itself is proved unconditionally, showing some $`\alpha > 0`$ exists).

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, and full discussion of inputs and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.35.0`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves the exact seven statements in `RegistryChallenge` (running Lean's kernel and `nanoda`):

```bash
lake comparator --config comparator.json
```

Expected final line:

```text
Your solution is okay!
```

To inspect axioms directly for all nine main results in `PolyaSums`:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
