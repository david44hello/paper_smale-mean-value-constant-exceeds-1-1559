/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Smale's mean value constant (1981) exceeds 1.1559

The definitions and the four compared theorems of the formalization of the paper
https://doi.org/10.5281/zenodo.23731800, with the numbers of version 4. The proofs are open here and
complete in the library `Smale`, which has the same definitions.

**The question.** Smale proved in 1981 that every complex polynomial `P` of degree at least `2` and
every `z` with `P'(z) ≠ 0` have a critical point `ζ` with `|P(z) - P(ζ)| ≤ K |z - ζ| |P'(z)|`, for
`K = 4`. He conjectured `K = 1`. The best constant is `K*`, `Kstar` below.

**The answer of the paper.** `K* ≥ √Λ = 1.15598372919…` for an explicit rational number `Λ`
(Theorem 1.1). It comes from one explicit pair of functions on the unit disk (Theorem 5.1) and from
the theorem of Jatar and Ng that such pairs give lower bounds (Theorem 2.2).

**What is a hypothesis.** Nothing. The library proves each theorem in full.
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric ComplexConjugate

/-! ## 1. Smale's mean value constant (Section 1) -/

/-- `p ∈ 𝓟_d` (Section 1): `p` is a complex polynomial of degree `d` with `p(0) = 0` and
`p'(0) = 1`. -/
def IsPd (d : ℕ) (p : ℂ[X]) : Prop :=
  p.natDegree = d ∧ p.eval 0 = 0 ∧ p.derivative.eval 0 = 1

/-- The set of the numbers `|p(β)|/|β|`, where `β` runs over the critical points of `p`, the zeros
of `p'` (Section 1). -/
def critRatios (p : ℂ[X]) : Set ℝ :=
  {r | ∃ β : ℂ, p.derivative.eval β = 0 ∧ r = ‖p.eval β‖ / ‖β‖}

/-- The number `m(p) = min |p(β)|/|β|` over the critical points `β` of `p` (Section 1), written as
an infimum. For `p ∈ 𝓟_d` with `d ≥ 2` the set `critRatios p` is finite and not empty, so the
infimum is a minimum. -/
noncomputable def mval (p : ℂ[X]) : ℝ := sInf (critRatios p)

/-- The number `K(d) = sup m(p)` over all `p ∈ 𝓟_d` (Section 1), as an extended real number. -/
noncomputable def Kd (d : ℕ) : EReal := ⨆ p : {p : ℂ[X] // IsPd d p}, ((mval p.1 : ℝ) : EReal)

/-- **Smale's mean value constant** `K* = sup K(d)` over all `d ≥ 2` (Section 1), as an extended
real number. -/
noncomputable def Kstar : EReal := ⨆ d : {d : ℕ // 2 ≤ d}, Kd d.1

/-- The rational number `Λ` of Theorem 1.1. -/
def LambdaQ : ℚ := 2679525219362263370274816001747955444675871769085742015997 /
  2005184811347697816912979513414954793585480256604979855360

/-! ## 2. Admissible pairs (Section 2) -/

/-- The open unit disk `𝔻 = {w : |w| < 1}` (Section 2). -/
abbrev disk : Set ℂ := ball (0 : ℂ) 1

/-- `W` is complex differentiable on the set `S` and injective on `S`. For an open set `S` this says
that `W` is univalent in `S` (Section 2). -/
def IsUnivalentOn (W : ℂ → ℂ) (S : Set ℂ) : Prop := DifferentiableOn ℂ W S ∧ Set.InjOn W S

/-- `W ∈ 𝒮` (Section 2): `W` is univalent in `𝔻`, with `W(0) = 0` and `W'(0) = 1`. -/
def InClassS (W : ℂ → ℂ) : Prop := IsUnivalentOn W disk ∧ W 0 = 0 ∧ deriv W 0 = 1

/-- The Blaschke factor `B_a(w) = (w - a)/(1 - ā w)` (Section 2). -/
noncomputable def blaschkeFactor (a w : ℂ) : ℂ := (w - a) / (1 - conj a * w)

/-- The product `λ B_{a₁}(w) ⋯ B_{a_k}(w)` for a number `λ` and a list `a₁, …, a_k` (Section 2). -/
noncomputable def blaschkeProd (lam : ℂ) (as : List ℂ) (w : ℂ) : ℂ :=
  lam * (as.map fun a => blaschkeFactor a w).prod

/-- `B` is a finite Blaschke product of degree `k` (Section 2): `B = λ B_{a₁} ⋯ B_{a_k}` on `𝔻`,
with `|λ| = 1` and `a₁, …, a_k ∈ 𝔻`. The points `a_j` need not be distinct. -/
def IsFiniteBlaschke (B : ℂ → ℂ) (k : ℕ) : Prop :=
  ∃ lam : ℂ, ∃ as : List ℂ, ‖lam‖ = 1 ∧ as.length = k ∧ (∀ a ∈ as, a ∈ disk) ∧
    Set.EqOn B (blaschkeProd lam as) disk

/-- `B(0) > 0`: the complex number `B(0)` is real and positive. -/
def PosAtZero (B : ℂ → ℂ) : Prop := (B 0).im = 0 ∧ 0 < (B 0).re

/-- `(W, B)` is an **admissible pair** with `deg B = k` (Definition 2.1): `W ∈ 𝒮`, `B` is a finite
Blaschke product of degree `k` with `B(0) > 0`, and the derivative `(WB)'` has no zero in the open
disk `𝔻`. -/
def IsAdmissible (W B : ℂ → ℂ) (k : ℕ) : Prop :=
  InClassS W ∧ IsFiniteBlaschke B k ∧ PosAtZero B ∧ ∀ w ∈ disk, deriv (fun z => W z * B z) w ≠ 0

/-- The number `σ_k` (Definition 2.1): the supremum of `1/B(0)` over the admissible pairs `(W, B)`
with `deg B ≤ k`, as an extended real number. -/
noncomputable def sigmaSup (k : ℕ) : EReal :=
  sSup {x : EReal | ∃ (W B : ℂ → ℂ) (j : ℕ), j ≤ k ∧ IsAdmissible W B j ∧
    x = ((1 / (B 0).re : ℝ) : EReal)}

/-! ## 3. The construction of Lemma 3.1 and the numbers of Section 5 -/

/-- `J(a, b) = 1 + (1 - |a|²)(1 - |b|²)/|a - b|²` (Section 3). -/
noncomputable def Jab (a b : ℂ) : ℝ := 1 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2

/-- The map `φ(w) = (w + b)/(1 + b̄ w)` (Section 3). For `b ∈ 𝔻` it maps `𝔻` onto `𝔻`, and
`φ(0) = b`. -/
noncomputable def diskAut (b w : ℂ) : ℂ := (w + b) / (1 + conj b * w)

/-- The polynomial `(z - a₁) ⋯ (z - a_k)` for a list `a₁, …, a_k`. -/
noncomputable def zerosPoly (as : List ℂ) : ℂ[X] := (as.map fun a => X - C a).prod

/-- The polynomial `(1 - ā₁ z) ⋯ (1 - ā_k z)` for a list `a₁, …, a_k`. -/
noncomputable def reflPoly (as : List ℂ) : ℂ[X] := (as.map fun a => 1 - C (conj a) * X).prod

/-- The polynomial `H(z) = Q(z) ∏_j (1 - ā_j z)/(z - a_j)` of Lemma 3.1: the quotient of
`Q(z) ∏_j (1 - ā_j z)` by `∏_j (z - a_j)` in the division with remainder. The remainder is `0` if
the `a_j` are distinct zeros of `Q`. -/
noncomputable def Hpoly (Q : ℂ[X]) (as : List ℂ) : ℂ[X] := (Q * reflPoly as) /ₘ zerosPoly as

/-- The number `η = ∏_j B_{a_j}(b)` of Lemma 3.1. -/
noncomputable def etaOf (as : List ℂ) (b : ℂ) : ℂ := (as.map fun a => blaschkeFactor a b).prod

/-- The number `N = (1 - |b|²) H'(b)` of Lemma 3.1. -/
noncomputable def NOf (Q : ℂ[X]) (as : List ℂ) (b : ℂ) : ℂ :=
  (1 - (‖b‖ : ℂ) ^ 2) * (Hpoly Q as).derivative.eval b

/-- The function `W(w) = H(φ(w))/N` of Lemma 3.1. -/
noncomputable def WOf (Q : ℂ[X]) (as : List ℂ) (b : ℂ) (w : ℂ) : ℂ :=
  (Hpoly Q as).eval (diskAut b w) / NOf Q as b

/-- The function `B(w) = (|η|/η) ∏_j B_{a_j}(φ(w))` of Lemma 3.1. -/
noncomputable def BOf (as : List ℂ) (b : ℂ) (w : ℂ) : ℂ :=
  ((‖etaOf as b‖ : ℂ) / etaOf as b) * (as.map fun a => blaschkeFactor a (diskAut b w)).prod

/-- The complex number `x + y i` for rational numbers `x` and `y`. -/
noncomputable def gq (x y : ℚ) : ℂ := (x : ℂ) + (y : ℂ) * I

/-- The number `b` of Section 5. -/
noncomputable def bD : ℂ := gq (-3238273/16777216 : ℚ) (6869081/8388608 : ℚ)

/-- The number `a₁` of Section 5. -/
noncomputable def a1D : ℂ := gq (-4425427/16777216 : ℚ) (-256269/2097152 : ℚ)

/-- The number `a₂` of Section 5. -/
noncomputable def a2D : ℂ := gq (2126359/8388608 : ℚ) (-6838355/8388608 : ℚ)

/-- The numbers `ρ₁, …, ρ₁₀` of Section 5. Lean counts from `0`: `rho 0` is `ρ₁`, and `rho 9` is
`ρ₁₀`. -/
noncomputable def rho : Fin 10 → ℂ :=
  ![gq (524767/524288 : ℚ) (3303/1048576 : ℚ),
    gq (262319/262144 : ℚ) (3785/1048576 : ℚ),
    gq (510667/1048576 : ℚ) (596603/524288 : ℚ),
    gq (140827/1048576 : ℚ) (1177373/1048576 : ℚ),
    gq (-20639/32768 : ℚ) (439225/524288 : ℚ),
    gq (-105435/131072 : ℚ) (-652651/1048576 : ℚ),
    gq (-291711/524288 : ℚ) (-113639/131072 : ℚ),
    gq (-96673/524288 : ℚ) (-1084035/1048576 : ℚ),
    gq (524719/524288 : ℚ) (-3195/262144 : ℚ),
    gq (262337/262144 : ℚ) (-4087/1048576 : ℚ)]

/-! ## 4. The compared theorems -/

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
  sorry

/-- **Theorem 2.2** (Jatar and Ng). For every admissible pair `(W, B)` and every real number
`A < 1/B(0)` there is a polynomial `p ∈ 𝓟_d`, for some `d ≥ 2`, with `m(p) > A`. Hence
`K* ≥ 1/B(0)` for every admissible pair. No hypothesis. -/
theorem theorem_2_2 (W B : ℂ → ℂ) (k : ℕ) (hWB : IsAdmissible W B k) :
    (∀ A : ℝ, A < 1 / (B 0).re → ∃ d : ℕ, 2 ≤ d ∧ ∃ p : ℂ[X], IsPd d p ∧ A < mval p) ∧
      ((1 / (B 0).re : ℝ) : EReal) ≤ Kstar := by
  sorry

/-- **Remark 2.3** (Jatar and Ng). `K* = sup_k σ_k`: Smale's mean value constant is the supremum
of `1/B(0)` over all admissible pairs `(W, B)`. No hypothesis. -/
theorem remark_2_3 : Kstar = ⨆ k : ℕ, sigmaSup k := by
  sorry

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
  sorry

end Smale
