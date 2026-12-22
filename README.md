# Smale's mean value constant (1981) exceeds 1.1559

**Author:** Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/UQPGO.WFRKR  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25536221  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23731800  
**Hexagon:** https://hexagonmath.org/2611.00258  
**Expanded version (with further results):** https://doi.org/10.5281/zenodo.23597020

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/papers_supporting_materials/tree/smale-mean-value-constant-v2.90/smale-mean-value-constant/lean (checked with `lake comparator` using Lean's own kernel). 84 of 90 checked statements are proved unconditionally (all numbered theorems, lemmas, and corollaries, the resultant condition of Theorem 5.1 by a method other than the printed one, and steps and remarks from the text, of which four start from that resultant condition and six concern an earlier text), and 6 are proved from three inputs (the last step of the printed resultant check and second versions of Theorems 1.1 and 5.1 and Corollary 5.4 from the computer check in the proof of Theorem 5.1, and two remarks in Section 1 from Smale's theorem with K = 4 and from the polynomial of Adamczewski and Colbrook) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Contents

- `paper/Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.pdf` - preprint PDF (v4, 9 pages).
- `paper/Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v4.tex` and `paper/figures/` - complete LaTeX source and the two PDF figures.
- `SHA256SUMS` - SHA-256 checksums of the files in this repository.

The programs and the exact data of Section 5 are in the shared repository, next to the Lean proof: https://github.com/david44hello/papers_supporting_materials/tree/smale-mean-value-constant-v2.90/smale-mean-value-constant

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.

## Timestamp Proofs

Cryptographic timestamp proofs for each release live in [`timestamps/`](https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/main/timestamps).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 17:05:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
