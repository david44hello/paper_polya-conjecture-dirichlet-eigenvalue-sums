# Cryptographic Timestamp Proof — paper_polya-conjecture-dirichlet-eigenvalue-sums (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_polya-conjecture-dirichlet-eigenvalue-sums (v3)`
- **Proof Package Generated:** `2026-12-27 07:45:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8f9b37a160c6a7e2ad1f7a9ff58c1fe5e19ed2d4b22da0f3472eb927d5c398e8`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 07:45:25 UTC** (signed by DigiCert, serial `0xCB27303B19B4F80508549C6D47CF283F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `polya_eigenvalue_sums_v3.pdf` | 754,600 | `cf68c99b312714425f84cd39f0ba97e8c69715c30e15e92aac1ce85823ea9873` |
| `polya_eigenvalue_sums_v3.tex` | 101,943 | `ea1d474856b8ef80e4ce4120173c7137c4d1e9930d246d4466fd7fbf93d63436` |
| `polya_eigenvalue_sums_v3_source.zip` | 195,492 | `0da70dce012efbb4476998f3f67d0f5e2e19afbb4204d48dccf70444124bad36` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8f9b37a160c6a7e2ad1f7a9ff58c1fe5e19ed2d4b22da0f3472eb927d5c398e8`) at **`2026-12-27 07:45:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `polya_eigenvalue_sums_v3.pdf.tsr` certifies `polya_eigenvalue_sums_v3.pdf` (SHA-256 `cf68c99b312714425f84cd39f0ba97e8c69715c30e15e92aac1ce85823ea9873`) at **`2026-12-27 07:45:25 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8f9b37a160c6a7e2ad1f7a9ff58c1fe5e19ed2d4b22da0f3472eb927d5c398e8`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `polya_eigenvalue_sums_v3.pdf.ots` certifies `polya_eigenvalue_sums_v3.pdf` (SHA-256 `cf68c99b312714425f84cd39f0ba97e8c69715c30e15e92aac1ce85823ea9873`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25678838
- **GitHub:** https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25678838`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_polya-conjecture-dirichlet-eigenvalue-sums (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `polya_eigenvalue_sums_v3.pdf` and `polya_eigenvalue_sums_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
