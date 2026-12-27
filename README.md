# Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/ZKVKP.CFLVJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25678838  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25628497  
**Hexagon Math:** https://hexagonmath.org/2612.08079

## Abstract

In 1954 Pólya conjectured that the k-th Dirichlet eigenvalue λ_k of the Laplacian in a nonempty open set O ⊂ R^d (d ≥ 2) of finite volume is not smaller than the number P_k that the leading term of Weyl's law gives for it. We prove this for the sums: λ_1 + ... + λ_n ≥ P_1 + ... + P_n for every n ≥ 1, every d ≥ 2 and every nonempty open set O of finite volume. This is stronger than the inequality of Li and Yau. For the sums of the first n Neumann eigenvalues (the numbers of the min-max principle, if the spectrum is not discrete) we prove μ_1 + ... + μ_n ≤ P_0 + ... + P_{n-1} for all n ≥ 5d if d ≥ 3, and for all n ≥ 50 if d = 2. The proof gives more than the sums: for every such set infinitely many Dirichlet eigenvalues satisfy the bound in Pólya's conjecture, and also infinitely many Neumann eigenvalues, if the Neumann spectrum is discrete. The reason is a second term. We improve the inequality of Berezin, Li and Yau, and the one of Kröger for the Neumann problem, by a term of the order of the second term in Weyl's law, for all Riesz means of the order σ ≥ 1 and without any condition on the boundary. Such a term was known for convex sets, and for Dirichlet conditions and σ ≥ 3/2; for general sets with Dirichlet conditions the range 1 ≤ σ < 3/2 had remained open until our companion preprint established a non-explicit optimal-order Dirichlet remainder, while the present paper gives explicit Dirichlet resolvent and volume constants, Pólya's conjecture for Dirichlet sums for all n ≥ 1, and the corresponding Neumann, perimeter, magnetic, and lattice bounds. As the energy goes to infinity, the new term yields a liminf lower bound containing the De Giorgi perimeter of O, with at least one quarter (Dirichlet) and the part 2/π^2 (Neumann) of Weyl's second coefficient, in every dimension d ≥ 2. The idea is simple: the families of plane waves inside and outside the Fermi ball are not mutually orthogonal in L^2(O), and this costs energy. The same argument gives a term of the right order in the inequality of Erdős, Loss and Vougalter for a constant magnetic field in the plane, and a proof of about one page for a theorem of Freericks, Lieb and Ueltschi on sums of eigenvalues on the lattice, with a much better constant (for example 0.0296 numerically versus 10^{-13} at d = 2, ρ = 1/2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/main/lean

Lean 4 checks the proofs of nine main results. For seven of them, `lake comparator` checks the proofs against `RegistryChallenge.lean` (Theorems 1.1–1.5, Corollary 1.6 and Theorem 1.8). The independent checker nanoda 0.4.32 checks the exported proofs. The library also proves Corollary 1.7 and Theorem 6.1. The lattice bound in Theorem 1.8 uses only Lean’s three standard axioms. The other eight results are conditional on explicit inputs. No custom axioms are declared.

The [Lean guide](lean/README.md) lists the hypotheses of each result, including spectral data, classical variational and rearrangement inequalities, Bessel identities and bounds, and properties of the De Giorgi perimeter. Lean takes short steps of the paper as hypotheses. These include the sign and radial decrease of the resolvent kernel away from zero, the spectral trace representation used for the Neumann min-max numbers and, in Theorem 6.1, discreteness of the magnetic spectrum and the factorization into two Weyl operators. Lean proves the two-level identity (6.3) including its normalization.

The identification of the Fourier resolvent form with the operator expression and verification of the abstract Neumann and magnetic data for the corresponding operators are outside Lean. The general form of Proposition 2.1, Remarks 2.4, 6.2 and 7.1, the discrete-spectrum observation in Corollary 1.6, the discussion of the first three Neumann numbers in Section 5.4 and the additional lattice formulas (7.2)–(7.4) are not formalized.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya-conjecture-dirichlet-eigenvalue-sums/

## Contents

- `paper/polya_eigenvalue_sums_v3.pdf`: the paper (v3, 25 pages).
- `paper/polya_eigenvalue_sums_v3.tex`: its LaTeX source.
- `paper/figures/fig1_polya_sums.pdf, paper/figures/fig2_riesz_landscape.pdf, paper/figures/fig3_weights_W.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:45:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981811** (`2026-12-27 07:59:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
