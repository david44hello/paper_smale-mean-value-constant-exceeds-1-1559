# Smale's mean value constant (1981) exceeds 1.1559

Lean 4 formalization of the paper with this title by Dave Goel ([doi:10.5281/zenodo.23731800](https://doi.org/10.5281/zenodo.23731800)).

Smale proved in 1981 that for every complex polynomial $`P`$ of degree at least 2 and every $`z`$ with $`P'(z)\ne0`$ some critical point $`\zeta`$ of $`P`$ satisfies $`|P(z)-P(\zeta)|\le K\,|z-\zeta|\,|P'(z)|`$ with $`K=4`$. He conjectured that $`K=1`$ is enough. The best constant $`K^*`$ is *Smale's mean value constant*. The conjecture is false, and the best lower bound before this paper was $`1.1018`$, by Jatar and Ng. The paper proves $`K^*>1.1559837`$.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and four theorems. It imports Mathlib only. The library in `lean/Smale/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them.

| Paper | Lean | Result | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | $`K^*\ge\sqrt\Lambda=1.15598372919\ldots`$ for an explicit rational number $`\Lambda`$. So $`K^*>1.1559837`$, and the best constant $`K(d)`$ for degree $`d`$ is larger than $`1.1559837`$ for all large $`d`$ | none |
| | | $`K^*`$ is the best constant in Smale's inequality for all polynomials $`P`$ of degree at least 2 and all points $`z`$ with $`P'(z)\ne0`$ | none |
| Theorem 5.1 | `theorem_5_1` | the explicit pair $`(W,B)`$: it comes from a polynomial $`Q`$ of degree 18 with the thirteen printed numbers, it is admissible, $`B`$ has degree 2, and $`1/B(0)^2=\Lambda`$ | none |
| Theorem 2.2 (Jatar and Ng) | `theorem_2_2` | every admissible pair $`(W,B)`$ gives $`K^*\ge1/B(0)`$ | none |
| Remark 2.3 (Jatar and Ng) | `remark_2_3` | $`K^*`$ is the supremum of $`1/B(0)`$ over all admissible pairs | none |

An *admissible pair* is an injective holomorphic function $`W`$ on the unit disk with $`W(0)=0`$, $`W'(0)=1`$, and a finite Blaschke product $`B`$ with $`B(0)>0`$, such that $`(WB)'`$ has no zero in the disk.

**Nothing is assumed.** The library proves each theorem in full. That includes the theorems of others that the paper uses: the theorem of Jatar and Ng, Dieudonné's criterion for injectivity, and Crane's theorem that $`K(d)`$ does not decrease in $`d`$.

**The computation of the paper.** The proof of Theorem 5.1 checks four facts about the pair, (D), (C), (R) and (S), by computer in exact arithmetic. All four are proved in Lean, and Lean's kernel does the arithmetic. For (C), (R) and (S) the proof in Lean is another one than in the paper. For (R) and (S) Lean's kernel checks with integers that the image of the unit circle under a polynomial is a simple curve. (C) follows from the ten numbers $`\rho_j`$ and the two zeros of $`G`$.

The guide in the folder [`lean`](lean/README.md) explains the definitions, how the proofs go and where they differ from the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The file `lean/Smale/Vendor/RiemannMap.lean` is a modified copy of work by Yury Kudryashov; see `NOTICE`.
