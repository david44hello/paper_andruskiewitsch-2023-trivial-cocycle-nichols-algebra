# Cryptographic Timestamp Proof — paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra (v3)`
- **Proof Package Generated:** `2026-12-23 03:40:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `afb35b7989e535d782d75201203a41151b38830b3823a935d69726607aea27b5`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:40:03 UTC** (signed by DigiCert, serial `0xC11600116AAB0A5E7371BC917C6DFCE9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `andruskiewitsch_072_v3_frozen.pdf` | 759,412 | `7be0e6b640284e131efd41d8bff1807d6f63655a9339c38affdb98ab7e7f8971` |
| `andruskiewitsch_072_v3.tex` | 93,876 | `60714cd5d4e41261d440c74d0dc863eabc2a6c84566acdaece53b268487dff99` |
| `andruskiewitsch_072_v3_source.zip` | 28,812 | `1df6eb414ac913e3c5002dc6238926171ad9facd027f58f1310f1a4c975a49be` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `afb35b7989e535d782d75201203a41151b38830b3823a935d69726607aea27b5`) at **`2026-12-23 03:40:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `andruskiewitsch_072_v3_frozen.pdf.tsr` certifies `andruskiewitsch_072_v3_frozen.pdf` (SHA-256 `7be0e6b640284e131efd41d8bff1807d6f63655a9339c38affdb98ab7e7f8971`) at **`2026-12-23 03:40:03 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `afb35b7989e535d782d75201203a41151b38830b3823a935d69726607aea27b5`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `andruskiewitsch_072_v3_frozen.pdf.ots` certifies `andruskiewitsch_072_v3_frozen.pdf` (SHA-256 `7be0e6b640284e131efd41d8bff1807d6f63655a9339c38affdb98ab7e7f8971`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531344
- **GitHub:** https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531344`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_andruskiewitsch-2023-trivial-cocycle-nichols-algebra`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `andruskiewitsch_072_v3_frozen.pdf` and `andruskiewitsch_072_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
