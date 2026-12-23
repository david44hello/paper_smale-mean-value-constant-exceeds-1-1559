/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Core

/-!
# Further definitions

The closed disk, the normalized polynomial of Section 1, the Dieudonné polynomials, the polynomial `f*` and
the Schur transform of Section 4, and integrals of polynomials. The definitions that the main theorems need
are in `Smale.Core`.
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric ComplexConjugate

/-! ### Smale's mean value constant -/

/-- The closed unit disk `{w : |w| ≤ 1}` (Section 4). -/
abbrev closedDisk : Set ℂ := closedBall (0 : ℂ) 1

/-- The normalized polynomial `p(u) = (P(z + u) - P(z))/P'(z)` of `P` at the point `z` (Section 1). -/
noncomputable def normalizeAt (P : ℂ[X]) (z : ℂ) : ℂ[X] :=
  C (P.derivative.eval z)⁻¹ * (P.comp (X + C z) - C (P.eval z))

/-! ### Section 4: Dieudonné polynomials, f*, Schur–Cohn -/

/-- The Dieudonné polynomial `P_c(w) = Σ_{l=1}^n h_l U_{l-1}(c) w^{l-1}` of `H(z) = Σ_l h_l z^l` at formal degree `n`
(Section 4), where `U_l` is the Chebyshev polynomial of the second kind. -/
noncomputable def dieudonne (H : ℂ[X]) (n : ℕ) (c : ℝ) : ℂ[X] :=
  ∑ l ∈ Finset.range n, C (H.coeff (l + 1) * (((Chebyshev.U ℝ (l : ℤ)).eval c : ℝ) : ℂ)) * X ^ l

/-- The polynomial `P_c*(w) = Σ_{l=1}^n h̄_l U_{l-1}(c) w^{n-l}` of Lemma 4.3. -/
noncomputable def dieudonneStar (H : ℂ[X]) (n : ℕ) (c : ℝ) : ℂ[X] :=
  ∑ l ∈ Finset.range n, C (conj (H.coeff (l + 1)) * (((Chebyshev.U ℝ (l : ℤ)).eval c : ℝ) : ℂ)) * X ^ (n - 1 - l)

/-- The polynomial `f*(w) = Σ_{l=0}^n ē_{n-l} w^l` for `f(w) = Σ_l e_l w^l` of formal degree `n` (Section 4). -/
noncomputable def conjRev (f : ℂ[X]) (n : ℕ) : ℂ[X] :=
  ∑ l ∈ Finset.range (n + 1), C (conj (f.coeff (n - l))) * X ^ l

/-- The Schur transform `Tf = ē₀ f - e_n f*` for `f` of formal degree `n` (Lemma 4.2). -/
noncomputable def schurT (f : ℂ[X]) (n : ℕ) : ℂ[X] := C (conj (f.coeff 0)) * f - C (f.coeff n) * conjRev f n

/-- The polynomials `f₀ = f` and `f_j = T f_{j-1}` of Lemma 4.2, where `f_{j-1}` has the formal degree `n - j + 1`. -/
noncomputable def schurSeq (f : ℂ[X]) (n : ℕ) : ℕ → ℂ[X]
  | 0 => f
  | j + 1 => schurT (schurSeq f n j) (n - j)

/-- The number `δ_j` of Lemma 4.2, the constant term of `f_j`. -/
noncomputable def schurDelta (f : ℂ[X]) (n : ℕ) (j : ℕ) : ℂ := (schurSeq f n j).coeff 0

/-- The number of zeros of `f` in the open disk `|w - z₀| < r`, counted with multiplicity. -/
noncomputable def zerosInBall (f : ℂ[X]) (z₀ : ℂ) (r : ℝ) : ℕ := (f.roots.filter fun w => ‖w - z₀‖ < r).card

/-- The number of zeros of `f` in `𝔻`, counted with multiplicity. -/
noncomputable def zerosInDisk (f : ℂ[X]) : ℕ := zerosInBall f 0 1

/-! ### Section 5: integrals of polynomials -/

/-- The antiderivative `∫_0^z P(t) dt = Σ_k p_k z^{k+1}/(k + 1)` of the polynomial `P(t) = Σ_k p_k t^k`. -/
noncomputable def antideriv (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (P.natDegree + 1), C (P.coeff k / ((k : ℂ) + 1)) * X ^ (k + 1)

/-- The integral `∫_u^v P(t) dt` of a polynomial `P`. It does not depend on the path. -/
noncomputable def polyInt (P : ℂ[X]) (u v : ℂ) : ℂ := (antideriv P).eval v - (antideriv P).eval u

end Smale
