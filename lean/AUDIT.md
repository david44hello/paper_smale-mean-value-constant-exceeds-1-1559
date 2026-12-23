# Kernel axiom audit

Lean reported dependencies for 23 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Smale.Curve.curve_simple` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.condC_V` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.condR_proved` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.condS_proved` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.cor_5_4` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_3_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_4_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_4_2_a` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_4_2_b` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_4_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.lem_5_3` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.rem_5_2_zeros_outside` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.remark_2_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec1_best_constant` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec1_normalize` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec4_dieudonne_any` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec5_G_unique` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec5_Q` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.sec5_crit_points` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.theorem_2_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.theorem_5_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Smale.thm_5_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
