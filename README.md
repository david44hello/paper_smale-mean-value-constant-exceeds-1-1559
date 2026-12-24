# Smale's mean value constant (1981) exceeds 1.1559

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/UQPGO.WFRKR  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25586775  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.23731800  
**Hexagon Math:** https://hexagonmath.org/2611.00258

## Abstract

Smale's mean value constant K* is the smallest number K such that, for every complex polynomial P of degree at least 2 and every point z with P′(z) ≠ 0, some critical point ζ of P satisfies |P(z) − P(ζ)| ≤ K |z − ζ| |P′(z)|. We prove that K* > 1.1559837; the best bound proved before, K* > 1.1018, is due to Jatar and Ng. The best constant for polynomials of degree d also exceeds 1.1559837, for all large d. We use the criterion of Jatar and Ng: K* ≥ 1/B(0) whenever W is an injective holomorphic function on the unit disk with W(0) = 0, B is a finite product of automorphisms of the disk with B(0) > 0, and the derivative of WB has no zero in the disk. We construct such a pair explicitly, with two factors in B, from a polynomial of degree 18, and we verify the required properties in exact arithmetic. In a later paper, the author proved that K* equals 4 exactly.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 4 checked statements (Theorems 1.1, 2.2 and 5.1 and the equality K* = sup_k σ_k in Remark 2.3) are proved unconditionally using only Lean's three standard axioms. All other numbered lemmas and corollaries are proved in Lean as well, and so are the facts (D), (C), (R) and (S) of Theorem 5.1, the last three by a method other than the printed one. Not formalized here, besides smaller remarks: the numerical margins in Remark 5.2, and in Section 1 the bounds and examples of other authors and the later result K* = 4.

Theorem numbers as in version 5 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000285&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_smale-mean-value-constant-exceeds-1-1559/

## Contents

- `paper/Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.pdf`: the paper (v5, 10 pages).
- `paper/Goel_Smale_mean_value_constant_1981_exceeds_1.1559_v5.tex`: its LaTeX source.
- `paper/figures/fig_image.pdf, paper/figures/fig_margin.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- The programs and the exact data of Section 5 are in our shared repository: https://github.com/david44hello/papers_supporting_materials/tree/smale-mean-value-constant-v2.90/smale-mean-value-constant
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 17:05:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-mean-value-constant-exceeds-1-1559/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:18:12 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
