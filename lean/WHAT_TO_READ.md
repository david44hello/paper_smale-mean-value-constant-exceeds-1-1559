# What to read

This guide explains what the Lean files prove about *Smale's mean value constant (1981) exceeds 1.1559* and where to look.

## The short version

1. All definitions of the compared theorems are in `Smale/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the four theorems with open proofs.
3. `Smale/MainTheorems.lean` has these theorems with their proofs. `Smale/Paper/Statements.lean` has all numbered results of the paper, in its order. The other files of the library have the steps.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **Smale's constant.** `IsPd d p` says that p is a polynomial of degree d with $p(0)=0$ and $p'(0)=1$. `mval p` is $m(p)$, for $d\ge2$ the smallest $\lvert p(\beta)\rvert/\lvert\beta\rvert$ over the critical points β of p. `Kd d` is $K(d)$, the supremum of $m(p)$ over these p, and `Kstar` is $K^*$, the supremum of $K(d)$ over $d\ge2$.
- **Without these definitions.** The first part of `theorem_1_1` says that a real number K satisfies Smale's inequality for all polynomials P of degree at least 2 and all points z with $P'(z)\ne0$ if and only if $K^*\le K$. So `Kstar` can be checked by this part alone.
- **Admissible pairs.** `IsAdmissible W B k` says that $(W,B)$ is an admissible pair and B has degree k: W is holomorphic and injective on the unit disk with $W(0)=0$ and $W'(0)=1$, B is a finite Blaschke product with $B(0)>0$, and $(WB)'$ has no zero in the disk. `sigmaSup k` is $\sigma_k$, the supremum of $1/B(0)$ over the admissible pairs of degree at most k.
- **The explicit pair.** `bD`, `a1D`, `a2D` and `rho` are the thirteen printed numbers $b,a_1,a_2,\rho_1,\dots,\rho_{10}$. `WOf Q as b` and `BOf as b` are the functions W and B that Lemma 3.1 builds from a polynomial Q and the points $a_j$ and b. `Jab a b` is $J(a,b)=1+(1-|a|^2)(1-|b|^2)/|a-b|^2$ and `LambdaQ` is Λ.

## The theorems and their conditions

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | none. "For all large d" is stated without a number: the paper says that its proof gives none |
| Theorem 2.2 | `theorem_2_2` | any admissible pair. The theorem is by Jatar and Ng, the proof in Lean is ours |
| Remark 2.3 | `remark_2_3` | none. By Jatar and Ng, too |
| Theorem 5.1 | `theorem_5_1` | none. The paper computes the coefficients of G and Q from the thirteen numbers. The theorem says that such polynomials exist, and the library has their coefficients (`g0D`, `g1D`, `QcoeffData`). The paper states the four facts (D), (C), (R) and (S) with it. They are proved in the library (`thm_5_1`) |

## How the proofs go

1. **From pairs to polynomials (`Proofs/JN*.lean`, `Proofs/Sec2.lean`).** Theorem 2.2 follows the proof of Jatar and Ng and gives for every $A<1/B(0)$ a polynomial p with $m(p)>A$. Runge's theorem is proved in the form that is needed. Polynomials with zeros at Fekete points take the place of Hilbert's lemniscate theorem. Remark 2.3 needs the Riemann mapping theorem, which Mathlib does not have yet. `Vendor/RiemannMap.lean` is a modified copy of the proof by Yury Kudryashov from an open pull request to Mathlib.
2. **From a polynomial to a pair (`Proofs/Lemma31.lean`).** Lemma 3.1, as in the paper.
3. **H is injective on the disk (`Curve/`).** This is the main computation. The paper proves it with Dieudonné's criterion and a resultant of degree 578. Lean goes another way:
   - **The boundary curve is simple.** The unit circle is the set of the points $\pm(1+it)/(1-it)$ with $\lvert t\rvert\le1$. It is cut into arcs over dyadic intervals of t. The files `Quarter1.lean` to `Quarter4.lean` hold a value of H, a tangent and an error bound for each of 970 arcs, and the same for the derivative on 79 arcs, all integers. The kernel checks these numbers with exact integer arithmetic (`CheckArcs.lean`).
   - **Pairs of arcs.** Two arcs that do not touch are separated by a line. On two neighbouring arcs the curve moves forward in one fixed direction. The kernel checks this for all pairs (`CheckPairs.lean`), about 4,000 comparisons.
   - **From the curve to H (`Facts.lean`).** The Dieudonné polynomials $P_c$ then have no zero on the circle. The number of zeros in the disk does not depend on c, and it is 0 for $c=0$ (`Center.lean`). So H is injective in the disk by Dieudonné's criterion, which is proved in `Proofs/DieudonneIf.lean`.
4. **The facts of Theorem 5.1.** (D) is checked by the kernel with the exact coefficients. (R) and (S) follow from step 3: no $P_c$ has a zero in the closed disk. (C) follows from the ten numbers $\rho_j$ and from the two zeros of G, whose places are known up to a distance of $10^{-30}$ (`Proofs/DataRoots.lean`).
5. **All large degrees (`Proofs/Lemma53.lean`).** Lemma 5.3 is by Crane: $K(d)$ does not decrease in d.

## What is not covered

- **The computation of the paper for (C), (R) and (S)**: the Schur–Cohn numbers $\delta_j$ and the resultant as a polynomial of degree 578. The facts themselves are proved.
- **Remark 5.2**: that all zeros of V, of $H'$ and of the $P_c$ lie outside the closed disk is proved. The numerical margins are not.
- **The introduction**: the upper bounds and the history of the problem, the bound 1.1018 of Jatar and Ng, and the polynomial of Adamczewski and Colbrook.
- **Section 5**: the number of digits of the coefficients of G.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
