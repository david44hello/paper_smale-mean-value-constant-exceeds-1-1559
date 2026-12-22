# Cryptographic Timestamp Proof — paper_smale-mean-value-constant-exceeds-1-1559 (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-mean-value-constant-exceeds-1-1559 (v4)`
- **Proof Package Generated:** `2026-12-22 17:05:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `494ba03463caa0022917dc8cdf35aa38c6efbfbe067db824fd1d8723fca36ca1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 17:05:22 UTC** (signed by DigiCert, serial `0x99F21CCDB62A401B3B42B77ED55D58B9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 17:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf` | 486,356 | `3e744f396994c866dcfdb6522b220ec88a266606ed747a4787c892f6eeb7451f` |
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.tex` | 39,070 | `f739a9af00f303addba7927d327d1a26cfa7d5613ec9bf226c904360370519fb` |
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4_source.zip` | 141,514 | `f9fa2c6f3e049fecef9dff9ace77d0dfb623b54f882f64fd5737e52c90a173c5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `494ba03463caa0022917dc8cdf35aa38c6efbfbe067db824fd1d8723fca36ca1`) at **`2026-12-22 17:05:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf.tsr` certifies `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf` (SHA-256 `3e744f396994c866dcfdb6522b220ec88a266606ed747a4787c892f6eeb7451f`) at **`2026-12-22 17:05:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `494ba03463caa0022917dc8cdf35aa38c6efbfbe067db824fd1d8723fca36ca1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 17:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf.ots` certifies `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf` (SHA-256 `3e744f396994c866dcfdb6522b220ec88a266606ed747a4787c892f6eeb7451f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 17:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25536221
- **GitHub:** https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25536221`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_smale-mean-value-constant-exceeds-1-1559 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf` and `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
