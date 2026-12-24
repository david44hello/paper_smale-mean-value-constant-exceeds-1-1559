# Cryptographic Timestamp Proof — paper_smale-mean-value-constant-exceeds-1-1559 (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_smale-mean-value-constant-exceeds-1-1559 (v5)`
- **Proof Package Generated:** `2026-12-24 04:18:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `45616e08030e4f8e734b863a3f4e55e4289409ebfcca4bbde6957c2f0fc2d4fe`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:18:12 UTC** (signed by DigiCert, serial `0xC5AFD7D4F42C24D599545302CF2907A2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf` | 487,237 | `ba40248a1a466bd8e755b39632e3285cb37b0501c614ed4277da6df03b9feeda` |
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.tex` | 40,842 | `60ddbe83f83e32001f53d548f30532f7a503fc048392d34c78db7c592ba44fd6` |
| `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5_source.zip` | 141,947 | `7067d5c4c40a3b399030a7f6244afa0c5f6f9b4261a9ac6fb0705ec61a2a5e7d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `45616e08030e4f8e734b863a3f4e55e4289409ebfcca4bbde6957c2f0fc2d4fe`) at **`2026-12-24 04:18:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf.tsr` certifies `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf` (SHA-256 `ba40248a1a466bd8e755b39632e3285cb37b0501c614ed4277da6df03b9feeda`) at **`2026-12-24 04:18:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `45616e08030e4f8e734b863a3f4e55e4289409ebfcca4bbde6957c2f0fc2d4fe`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf.ots` certifies `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf` (SHA-256 `ba40248a1a466bd8e755b39632e3285cb37b0501c614ed4277da6df03b9feeda`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:18 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25586775
- **GitHub:** https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/v5
- **Wayback Machine** (`https://zenodo.org/records/25586775`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_smale-mean-value-constant-exceeds-1-1559 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf` and `Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
