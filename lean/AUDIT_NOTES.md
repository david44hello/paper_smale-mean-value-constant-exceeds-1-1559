# Notes on scope

## Assumptions

No file declares an axiom, and no compared theorem has a hypothesis from the literature or from a computation.

**Is a step of the paper hidden in a hypothesis?** No. The only condition is in `theorem_2_2`: the pair is admissible. That is the condition of the theorem in the paper.

**Theorems of others that are proved here:** Theorem 2.2 and Remark 2.3 (Jatar and Ng, arXiv:2610.21472), Dieudonné's criterion (1931), the Schur–Cohn test (Lemma 4.2) and Lemma 5.3 (Crane 2006).

## The computation in Theorem 5.1

The paper checks four facts with a program in exact arithmetic. Lean takes no result of a program on trust. The exact coefficients in `Defs/Data.lean` and `Proofs/DataGQ.lean` are numbers that Lean checks.

| Fact | The paper | Lean |
| --- | --- | --- |
| (D) the points $b,a_1,a_2$ lie in the disk, are distinct, and are zeros of Q | exact arithmetic | the same, in the kernel (`Exact.data_D`) |
| (C) V has no zero in the closed disk | twelve Schur–Cohn numbers | the zeros themselves: $\rho_1,\dots,\rho_{10}$ and the two zeros of G (`condC_V`) |
| (R) the resultant of $P_c$ and $P_c^*$ is not 0 for $c\in[-1,1]$ | the resultant as a polynomial of degree 578, and Descartes' rule of signs | all zeros of $P_c$ lie outside the closed disk, all zeros of $P_c^*$ inside, so there is no common zero (`condR_proved`) |
| (S) $H'$ has no zero in the closed disk | seventeen Schur–Cohn numbers | the case $c=1$ of the same statement (`condS_proved`) |

**How Lean proves that all zeros of $P_c$ lie outside.** The curve $\alpha\mapsto H(e^{i\alpha})$ is simple and its derivative is not 0. The coefficients of H are rounded to multiples of $2^{-64}$, and this error is part of every bound. `Curve/Checker.lean` has the functions that check the arcs, `Curve/Arc.lean` and `Curve/Tree.lean` prove that the checks imply the statement about the curve, and the kernel evaluates them with `decide +kernel` in `Curve/CheckArcs.lean` and `Curve/CheckPairs.lean`. No compiled code is trusted. A program outside Lean has proposed the numbers in `Curve/Quarter1.lean` to `Curve/Quarter4.lean`. Nothing is assumed about them, because each one is checked.

## Conventions

- **Extended real numbers.** `Kd`, `Kstar` and `sigmaSup` are suprema in the extended real numbers, where every set has a supremum. So the statements do not use that $K^*$ is finite, which is Smale's theorem.
- **Functions on the disk.** W and B are functions $\mathbb C\to\mathbb C$ of which only the values on the open unit disk matter.
- **Degree of B.** `IsAdmissible W B k` fixes the degree k of the Blaschke product. `sigmaSup k` allows all degrees up to k, as in the paper.
- **Theorem 5.1.** The paper defines G as the solution of a linear system. The compared theorem says that monic polynomials G and Q with the properties of the paper exist. That the system has exactly one solution, and that the coefficients in the library are this solution, is `sec5_G_unique`.

## Default values

Lean gives a value to every expression, for example 0 to $x/0$. The statements avoid these cases:

- **Quotients.** In `mval` the critical points β of p are not 0, because $p'(0)=1$. In `blaschkeFactor` and `diskAut` the denominators $1-\bar aw$ and $1+\bar bw$ are not 0 for points of the disk. $B(0)>0$ for an admissible pair. In `theorem_1_1` a critical point ζ is different from z, because $P'(z)\ne0$.
- **Infimum.** `mval` is an infimum over the critical points. For $d\ge2$ there is at least one, and there are finitely many, so it is a minimum. `Kstar` uses $d\ge2$ only, and "for all large d" lets the values for small d play no role.
- **Division of polynomials.** `Hpoly` is the quotient in the division with remainder. In `theorem_5_1` the points $a_1,a_2$ are distinct zeros of Q, so the remainder is 0.
- **Derivatives.** `deriv` is used for W at 0 and for WB at points of the disk, where these functions are holomorphic.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
