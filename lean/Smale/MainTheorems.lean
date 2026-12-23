/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Paper.Statements

/-!
# The main theorems

The four theorems of `RegistryChallenge.lean`, with their proofs. The steps are in the module
`Smale.Paper.Statements`.
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric ComplexConjugate

/-- **Theorem 1.1.** Smale's mean value constant `K*` is the best constant in his inequality
`|(P(z) - P(ζ))/(z - ζ)| ≤ K |P'(z)|`: a real number `K` satisfies it for every polynomial `P` of
degree at least `2`, every `z` with `P'(z) ≠ 0` and some critical point `ζ` of `P`, if and only if
`K* ≤ K` (Section 1). And `K* ≥ √Λ` for the rational number `Λ` of `LambdaQ`, where
`√Λ = 1.15598372919…`. In particular `K* > 1.1559837`, and `K(d) > 1.1559837` for all sufficiently
large `d`. No hypothesis. -/
theorem theorem_1_1 :
    (∀ K : ℝ, (∀ P : ℂ[X], 2 ≤ P.natDegree → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
        ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧
          ‖(P.eval z - P.eval ζ) / (z - ζ)‖ ≤ K * ‖P.derivative.eval z‖) ↔ Kstar ≤ (K : EReal)) ∧
      ((Real.sqrt LambdaQ : ℝ) : EReal) ≤ Kstar ∧
      (1.15598372919 : ℝ) ≤ Real.sqrt LambdaQ ∧ Real.sqrt LambdaQ < 1.1559837292 ∧
      ((1.1559837 : ℝ) : EReal) < Kstar ∧
      ∃ d₀ : ℕ, ∀ d ≥ d₀, ((1.1559837 : ℝ) : EReal) < Kd d := by
  exact ⟨fun K => ⟨fun h => (sec1_best_constant_all K).1 fun d hd P hP => h P (hP ▸ hd),
    fun h P hd => (sec1_best_constant_all K).2 h P.natDegree hd P rfl⟩, thm_1_1⟩

/-- **Theorem 2.2** (Jatar and Ng). For every admissible pair `(W, B)` and every real number
`A < 1/B(0)` there is a polynomial `p ∈ 𝓟_d`, for some `d ≥ 2`, with `m(p) > A`. Hence
`K* ≥ 1/B(0)` for every admissible pair. No hypothesis. -/
theorem theorem_2_2 (W B : ℂ → ℂ) (k : ℕ) (hWB : IsAdmissible W B k) :
    (∀ A : ℝ, A < 1 / (B 0).re → ∃ d : ℕ, 2 ≤ d ∧ ∃ p : ℂ[X], IsPd d p ∧ A < mval p) ∧
      ((1 / (B 0).re : ℝ) : EReal) ≤ Kstar := by
  exact ⟨fun A hA => thm_2_2_first W B k hWB A hA, thm_2_2_hence W B k hWB⟩

/-- **Remark 2.3** (Jatar and Ng). `K* = sup_k σ_k`: Smale's mean value constant is the supremum
of `1/B(0)` over all admissible pairs `(W, B)`. No hypothesis. -/
theorem remark_2_3 : Kstar = ⨆ k : ℕ, sigmaSup k := by
  exact thm_2_2_moreover

/-- **Theorem 5.1**, the explicit pair. For the printed numbers `b`, `a₁`, `a₂`, `ρ₁, …, ρ₁₀` there
are a monic quadratic polynomial `G` and a monic polynomial `Q` of degree `18` with
`Q' = 18 (z - 1)⁵ G(z) ∏ (z - ρ_j)` and `Q(b) = Q(a₁) = Q(a₂) = 0`, such that the pair `(W, B)`
that Lemma 3.1 builds from `Q`, `a₁`, `a₂` and `b` is admissible with `deg B = 2`, and
`1/B(0)² = J(a₁, b) J(a₂, b) = Λ`. The paper states the four facts (D), (C), (R)
and (S) with it. They are proved in the library. No hypothesis. -/
theorem theorem_5_1 :
    ∃ G Q : ℂ[X], G.Monic ∧ G.natDegree = 2 ∧ Q.Monic ∧ Q.natDegree = 18 ∧
      Q.derivative = 18 * (X - 1) ^ 5 * G * ∏ j : Fin 10, (X - C (rho j)) ∧
      Q.eval bD = 0 ∧ Q.eval a1D = 0 ∧ Q.eval a2D = 0 ∧
      IsAdmissible (WOf Q [a1D, a2D] bD) (BOf [a1D, a2D] bD) 2 ∧
      1 / (BOf [a1D, a2D] bD 0).re ^ 2 = Jab a1D bD * Jab a2D bD ∧
      Jab a1D bD * Jab a2D bD = (LambdaQ : ℝ) := by
  obtain ⟨-, hderiv, hmonic, hdeg, hb, ha1, ha2, -⟩ := sec5_Q
  obtain ⟨-, -, -, -, hadm, hB0, hJ, -⟩ := thm_5_1
  exact ⟨Gpoly, Qdata, Exact.Gpoly_monic_deg.1, Exact.Gpoly_monic_deg.2, hmonic, hdeg, hderiv,
    hb, ha1, ha2, hadm, hB0, hJ⟩

end Smale
