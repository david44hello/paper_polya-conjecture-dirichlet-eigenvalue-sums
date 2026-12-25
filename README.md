# Pólya's (1954) Conjecture Holds for Sums of Dirichlet Eigenvalues on Every Finite-Volume Open Set

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-25)  
**Permanent record:** https://mathpreprints.org/ZKVKP.CFLVJ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25628498  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25628497

## Abstract

In 1954 Pólya conjectured that the k-th Dirichlet eigenvalue λ_k of the Laplacian in an open set O ⊂ R^d is not smaller than the number P_k that the leading term of Weyl's law gives for it. We prove this for the sums: λ_1 + ... + λ_n ≥ P_1 + ... + P_n for every n, every d ≥ 2 and every open set O of finite volume. This is stronger than the inequality of Li and Yau. For the sums of the first n Neumann eigenvalues (the numbers of the min-max principle, if the spectrum is not discrete) we prove the opposite inequality for all n ≥ 5d if d ≥ 3, and for all n ≥ 50 if d = 2. The proof gives more than the sums: for every such set infinitely many Dirichlet eigenvalues satisfy the bound in Pólya's conjecture, and also infinitely many Neumann eigenvalues, if the Neumann spectrum is discrete. The reason is a second term. We improve the inequality of Berezin, Li and Yau, and the one of Kröger for the Neumann problem, by a term of the order of the second term in Weyl's law, for all Riesz means of the order σ ≥ 1 and without any condition on the boundary. Such a term was known for convex sets, and for Dirichlet conditions and σ ≥ 3/2. For general sets the range 1 ≤ σ < 3/2 was an open question. As the energy goes to infinity, the new term contains the perimeter of O, with one quarter (Dirichlet) and the part 2/π^2 (Neumann) of Weyl's constant, in every dimension. The proofs are short: the plane waves inside and outside of the Fermi ball are not orthogonal in L^2(O), and this costs energy. The same argument gives a term of the right order in the inequality of Erdős, Loss and Vougalter for a constant magnetic field in the plane, and a proof of one page for a theorem of Freericks, Lieb and Ueltschi on sums of eigenvalues on the lattice, with a much better constant.

## Contents

- `paper/polya_eigenvalue_sums_v1.pdf`: the paper (v1, 21 pages).
- `paper/polya_eigenvalue_sums_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 11:55:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981555** (`2026-12-25 13:26:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
