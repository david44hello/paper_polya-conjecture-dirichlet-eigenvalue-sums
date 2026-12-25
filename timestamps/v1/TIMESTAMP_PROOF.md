# Cryptographic Timestamp Proof — paper_polya-conjecture-dirichlet-eigenvalue-sums (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_polya-conjecture-dirichlet-eigenvalue-sums (v1)`
- **Proof Package Generated:** `2026-12-25 11:55:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `83c68bd9a18da10b61b35e2832c8806012e0c40e5106b98702072bb36ff5e3cf`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-25 11:55:20 UTC** (signed by DigiCert, serial `0x232AE3F45BBFF7E9B14481D0D0E28C85`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `polya_eigenvalue_sums_v1.pdf` | 539,182 | `95ee58bf68a3d058670db5fa09ae8c358dfcf95f5f593661b081e4acb910c2f1` |
| `polya_eigenvalue_sums_v1.tex` | 88,879 | `659c30d3959b81816ebb4e37455d9b88914e97fc060f7bbb6b684e7d8cbee8e1` |
| `polya_eigenvalue_sums_v1_source.zip` | 29,449 | `04e97ae2a488373cfabdbf21fdd718825208ed7fb844c9d67ec5929832ca3f61` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `83c68bd9a18da10b61b35e2832c8806012e0c40e5106b98702072bb36ff5e3cf`) at **`2026-12-25 11:55:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `polya_eigenvalue_sums_v1.pdf.tsr` certifies `polya_eigenvalue_sums_v1.pdf` (SHA-256 `95ee58bf68a3d058670db5fa09ae8c358dfcf95f5f593661b081e4acb910c2f1`) at **`2026-12-25 11:55:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `83c68bd9a18da10b61b35e2832c8806012e0c40e5106b98702072bb36ff5e3cf`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `polya_eigenvalue_sums_v1.pdf.ots` certifies `polya_eigenvalue_sums_v1.pdf` (SHA-256 `95ee58bf68a3d058670db5fa09ae8c358dfcf95f5f593661b081e4acb910c2f1`) — **Pending Bitcoin confirmation — submitted 2026-12-25 11:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25628498
- **GitHub:** https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25628498`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_polya-conjecture-dirichlet-eigenvalue-sums (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `polya_eigenvalue_sums_v1.pdf` and `polya_eigenvalue_sums_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
