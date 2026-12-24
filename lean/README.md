<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_smale-mean-value-constant-exceeds-1-1559/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Smale's mean value constant (1981) exceeds 1.1559

This folder proves Theorems 1.1, 2.2 and 5.1 and Remark 2.3 of the paper, and the other numbered results: Lemmas 3.1, 4.1, 4.2, 4.3 and 5.3 and Corollary 5.4.

- **Hypotheses:** none. The theorems of others that the paper uses are proved here, too.
- **Computation:** the four facts (D), (C), (R) and (S) in Theorem 5.1 are checked by Lean's kernel in exact arithmetic.
- **Foreign code:** `Smale/Vendor/RiemannMap.lean` is a modified copy of a proof of the Riemann mapping theorem by Yury Kudryashov, from an open pull request to Mathlib. The file lists every change.

All proofs use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`. It states the four compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). The scope of each statement is in `CLAIM_MAP.tsv` and [AUDIT_NOTES.md](AUDIT_NOTES.md).

## How to check it

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The script scans the sources, builds the library and `RegistrySolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `RegistryChallenge`. The comparator checks that file separately.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
