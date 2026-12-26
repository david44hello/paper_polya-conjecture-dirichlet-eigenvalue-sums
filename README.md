# Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/ZKVKP.CFLVJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25643703  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25628497

## Abstract

In 1954 Pólya conjectured that the k-th Dirichlet eigenvalue λ_k of the Laplacian in an open set O ⊂ R^d is not smaller than the number P_k that the leading term of Weyl's law gives for it. We prove this for the sums: λ_1 + ... + λ_n ≥ P_1 + ... + P_n for every n, every d ≥ 2 and every open set O of finite volume. This is stronger than the inequality of Li and Yau. For the sums of the first n Neumann eigenvalues (the numbers of the min-max principle, if the spectrum is not discrete) we prove the opposite inequality for all n ≥ 5d if d ≥ 3, and for all n ≥ 50 if d = 2. The proof gives more than the sums: for every such set infinitely many Dirichlet eigenvalues satisfy the bound in Pólya's conjecture, and also infinitely many Neumann eigenvalues, if the Neumann spectrum is discrete. The reason is a second term. We improve the inequality of Berezin, Li and Yau, and the one of Kröger for the Neumann problem, by a term of the order of the second term in Weyl's law, for all Riesz means of the order σ ≥ 1 and without any condition on the boundary. Such a term was known for convex sets, and for Dirichlet conditions and σ ≥ 3/2; for general sets the range 1 ≤ σ < 3/2 had remained open until our companion preprint established a non-explicit optimal-order Dirichlet remainder, while the present paper gives explicit resolvent and volume constants, Pólya's conjecture for sums for all n ≥ 1, and the corresponding Neumann, perimeter, magnetic, and lattice bounds. As the energy goes to infinity, the new term contains the perimeter of O, with one quarter (Dirichlet) and the part 2/π^2 (Neumann) of Weyl's constant, in every dimension. The proofs are short: the plane waves inside and outside of the Fermi ball are not orthogonal in L^2(O), and this costs energy. The same argument gives a term of the right order in the inequality of Erdős, Loss and Vougalter for a constant magnetic field in the plane, and a proof of one page for a theorem of Freericks, Lieb and Ueltschi on sums of eigenvalues on the lattice, with a much better constant.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/main/lean (7 of 9 main results are checked with lake comparator and nanoda 0.4.32). Theorem 1.8 (PolyaSums.thm_1_8_lattice) is proved unconditionally from Lean's three standard axioms with no external hypothesis structures, no custom axioms, and no native_decide. The six other compared theorems (Theorems 1.1–1.5 and Corollary 1.6 in RegistryChallenge.lean and comparator.json) and two additional library main results proved in PolyaSums/Paper/Statements.lean outside comparator.json (Corollary 1.7 and Theorem 6.1) are proved from published theorems, classical operator interfaces, and short bridge derivations from this paper passed as theorem inputs (not formalized in Lean, and no custom axioms): DirichletSpectrumData (spectral decomposition of the Dirichlet Laplacian), abstract extended-real NeumannRieszData (Aizenman–Lieb identity, Berezin–Lieb variational principle with the Proposition 2.2 trace formulas for A_r and A_r^2, and nonnegative nondecreasing min-max sequence mu satisfying min-max duality for eq. (5.4), where the short derivation in the paper is outside Lean; the Neumann operator itself is not constructed in Lean), RieszResolventRearrangement (first inequality of Lemma 5.1 via Yukawa rearrangement), ModifiedBesselData (Watson recurrences, Stein–Weiss/Grafakos ball Fourier transform, Watson §13.53 integral), DeGiorgiPerimeterData (Ambrosio–Fusco–Pallara and Galerne properties for an abstract Per), LowEigenvalueClassicalData (Faber–Krahn, Krahn–Szego, Luttinger 2D heat-trace bound for finite-volume open sets without exhaustion, abstract positive Bessel-zero bounds with besselJZeros d 0 = besselJFirstZero d and value pi for d = 3, and the first 40 rounded-down unit-disc eigenvalues), and (for Theorem 6.1 only) abstract MagneticLandauData (positive, nondecreasing magnetic eigenvalues tending to infinity — discrete spectrum, assumed — with Landau basis and Moyal/Weyl–Plancherel formula eq. (6.3) for u = 1_O, where the short derivation in the paper is outside Lean; the magnetic operator is not constructed in Lean). Not formalized: equality of the Fourier resolvent form with <1_O, (1 - c Delta)^{-1} 1_O>; Proposition 2.1 for general 0 <= gamma <= 1; Remark 2.4; the Corollary 1.6 remark on discrete Neumann spectrum; the Section 5.4 n <= 3 Neumann discussion; Remark 6.2 (fractional Laplacian); and formula (7.2), identity (7.3), eq. (7.4), and Remark 7.1 on lattice constant asymptotics and numerics.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya-conjecture-dirichlet-eigenvalue-sums/

## Contents

- `paper/polya_eigenvalue_sums_v2.pdf`: the paper (v2, 21 pages).
- `paper/polya_eigenvalue_sums_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:55:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 01:20:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981628** (`2026-12-26 01:58:56 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
