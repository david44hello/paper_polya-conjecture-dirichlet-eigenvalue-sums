# Cryptographic Timestamp Proof — paper_polya-conjecture-dirichlet-eigenvalue-sums (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_polya-conjecture-dirichlet-eigenvalue-sums (v2)`
- **Proof Package Generated:** `2026-12-26 01:20:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `877ccac60ae26b6ea8ef287758bc256910faa80d5ca11268e51569d5edf230b6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 01:20:24 UTC** (signed by DigiCert, serial `0x796166137E6539612EA3D9B83DA55799`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 01:20 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `polya_eigenvalue_sums_v2.pdf` | 543,841 | `20a0190d9dd5a1a4005ffe9dca1f9ecea2043f7cb0fbfa997c7c25681d877207` |
| `polya_eigenvalue_sums_v2.tex` | 90,604 | `ae1cc68d696d8547a21151c938d4a62fb9f4f5e7354f68a5ea9cf2ebcb0aaff5` |
| `polya_eigenvalue_sums_v2_source.zip` | 29,895 | `59e3b04b0f5055e8bcd39cb97ab24da2616dfce6fc461e54432d4ede39bf6e9d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `877ccac60ae26b6ea8ef287758bc256910faa80d5ca11268e51569d5edf230b6`) at **`2026-12-26 01:20:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `polya_eigenvalue_sums_v2.pdf.tsr` certifies `polya_eigenvalue_sums_v2.pdf` (SHA-256 `20a0190d9dd5a1a4005ffe9dca1f9ecea2043f7cb0fbfa997c7c25681d877207`) at **`2026-12-26 01:20:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `877ccac60ae26b6ea8ef287758bc256910faa80d5ca11268e51569d5edf230b6`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `polya_eigenvalue_sums_v2.pdf.ots` certifies `polya_eigenvalue_sums_v2.pdf` (SHA-256 `20a0190d9dd5a1a4005ffe9dca1f9ecea2043f7cb0fbfa997c7c25681d877207`) — **Pending Bitcoin confirmation — submitted 2026-12-26 01:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25643703
- **GitHub:** https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25643703`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_polya-conjecture-dirichlet-eigenvalue-sums (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `polya_eigenvalue_sums_v2.pdf` and `polya_eigenvalue_sums_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
