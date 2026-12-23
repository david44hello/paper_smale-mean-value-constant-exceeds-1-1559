/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Defs.Data
public import Smale.Defs.Conditions
public import Smale.Proofs.Sec1Best
public import Smale.Proofs.Lemma31
public import Smale.Proofs.Sec2
public import Smale.Proofs.Sec1Exact
public import Smale.Proofs.DataCrit
public import Smale.Proofs.Parity
public import Smale.Proofs.Lem43
public import Smale.Proofs.Lemma53
public import Smale.Proofs.Sec4More
public import Smale.Proofs.DataOrder5
public import Smale.Proofs.DataRoots
public import Smale.Proofs.DataGUnique
public import Smale.Proofs.DataSec5
public import Smale.Proofs.DataFacts
public import Smale.Proofs.Star
public import Smale.Proofs.Count
public import Smale.Proofs.Schur
public import Smale.Proofs.Dieudonne
public import Smale.Proofs.Hpoly
public import Smale.Proofs.Disk
public import Smale.Proofs.TextClaims
public import Smale.Proofs.ResDegree
public import Smale.Proofs.Lemma53More
public import Smale.Proofs.Rem23More
public import Smale.Proofs.Hurwitz
public import Smale.Curve.Facts

/-!
# The statements of the paper

The theorems and lemmas of the paper "Smale's mean value constant (1981) exceeds 1.1559", and single steps of
its proofs and remarks, in the order of the sections. Nothing is assumed: no theorem has an unproved statement
as a hypothesis. The proofs are in the modules `Smale.Proofs`, and the proof of condition (R) of Theorem 5.1
is in the modules `Smale.Curve`.

[JN] is A. Jatar and T. W. Ng, Smale's mean value constant and admissible univalent Blaschke pairs,
arXiv:2610.21472v2. The two propositions of [JN] that the paper cites are proved here too.
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric Filter Topology ComplexConjugate

/-! ## Section 1: Smale's mean value problem -/

/-- Section 1: every critical point of `p ∈ 𝓟_d` is nonzero, since `p'(0) = 1`. -/
theorem sec1_crit_ne_zero (d : ℕ) (p : ℂ[X]) (hp : IsPd d p) (β : ℂ) (hβ : p.derivative.eval β = 0) : β ≠ 0 :=
  crit_ne_zero hp hβ

/-- Section 1: for `p ∈ 𝓟_d` with `d ≥ 2`, the set of the numbers `|p(β)|/|β|` is finite and not empty, and `m(p)` is
its least element. -/
theorem sec1_m_attained (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) :
    (critRatios p).Finite ∧ mval p ∈ critRatios p ∧ ∀ r ∈ critRatios p, mval p ≤ r :=
  sec1_m_attained_proved d hd p hp

/-- Section 1: for a polynomial `P` of degree `d ≥ 2` and `P'(z) ≠ 0`, the polynomial `p(u) = (P(z + u) - P(z))/P'(z)`
lies in `𝓟_d`, and its critical points are the points `ζ - z` with `ζ` a critical point of `P`. -/
theorem sec1_normalize (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : P.natDegree = d) (z : ℂ)
    (hz : P.derivative.eval z ≠ 0) :
    IsPd d (normalizeAt P z) ∧ ∀ β : ℂ, (normalizeAt P z).derivative.eval β = 0 ↔ P.derivative.eval (z + β) = 0 :=
  Sec1.sec1_normalize_proved d hd P hP z hz

/-- Section 1: `K(d)` is the best constant in Smale's inequality (1.1) for the degree `d ≥ 2`. A real number `K`
satisfies (1.1) for all polynomials `P` of degree `d` and all `z` with `P'(z) ≠ 0` if and only if `K(d) ≤ K`. -/
theorem sec1_best_constant (d : ℕ) (hd : 2 ≤ d) (K : ℝ) :
    (∀ P : ℂ[X], P.natDegree = d → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
      ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧ ‖(P.eval z - P.eval ζ) / (z - ζ)‖ ≤ K * ‖P.derivative.eval z‖) ↔
    Kd d ≤ (K : EReal) :=
  Sec1.sec1_best_constant_proved d hd K

/-- Section 1: `K*` is the best constant in Smale's inequality (1.1) over all degrees. A real number `K` satisfies (1.1)
for all polynomials `P` of all degrees `d ≥ 2` and all `z` with `P'(z) ≠ 0` if and only if `K* ≤ K`. (A polynomial of
degree `1` has no critical point.) -/
theorem sec1_best_constant_all (K : ℝ) :
    (∀ d : ℕ, 2 ≤ d → ∀ P : ℂ[X], P.natDegree = d → ∀ z : ℂ, P.derivative.eval z ≠ 0 →
      ∃ ζ : ℂ, P.derivative.eval ζ = 0 ∧ ‖(P.eval z - P.eval ζ) / (z - ζ)‖ ≤ K * ‖P.derivative.eval z‖) ↔
    Kstar ≤ (K : EReal) := by
  rw [Kstar, iSup_le_iff]
  exact ⟨fun h d => (sec1_best_constant d.1 d.2 K).1 (h d.1 d.2),
    fun h d hd => (sec1_best_constant d hd K).2 (h ⟨d, hd⟩)⟩

/-- Section 1: `p = z - z^d/d` lies in `𝓟_d` and has `m(p) = (d-1)/d`, so `K(d) ≥ (d-1)/d`. -/
theorem sec1_example (d : ℕ) (hd : 2 ≤ d) :
    IsPd d (X - C (1 / (d : ℂ)) * X ^ d) ∧ mval (X - C (1 / (d : ℂ)) * X ^ d) = ((d : ℝ) - 1) / d ∧
      ((((d : ℝ) - 1) / d : ℝ) : EReal) ≤ Kd d := by
  apply Exact.sec1_example_proved <;> assumption

/-- Section 1: the critical points `β` of `p = z - z^d/d` are the `(d-1)`-st roots of unity, and
`p(β)/β = 1 - β^{d-1}/d = (d-1)/d` at each of them. -/
theorem sec1_example_crit (d : ℕ) (hd : 2 ≤ d) (β : ℂ) :
    ((X - C (1 / (d : ℂ)) * X ^ d).derivative.eval β = 0 ↔ β ^ (d - 1) = 1) ∧
      (β ^ (d - 1) = 1 → (X - C (1 / (d : ℂ)) * X ^ d).eval β / β = 1 - β ^ (d - 1) / d ∧
        1 - β ^ (d - 1) / (d : ℂ) = ((d : ℂ) - 1) / d) :=
  sec1_example_crit_proved d hd β

/-- Section 1: the three upper bounds `4^{(d-2)/(d-1)}`, `4(d-1)/(d+1)` and `4 - 2.263/√d` that the paper quotes for
`K(d)` tend to `4` as `d → ∞`. Only the limits are proved here, not the bounds. -/
theorem intro_bounds_tend_to_4 :
    Tendsto (fun d : ℕ => (4 : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1))) atTop (𝓝 4) ∧
      Tendsto (fun d : ℕ => 4 * ((d : ℝ) - 1) / ((d : ℝ) + 1)) atTop (𝓝 4) ∧
      Tendsto (fun d : ℕ => 4 - 2.263 / Real.sqrt d) atTop (𝓝 4) :=
  intro_bounds_tend_to_4_proved

/-! ## Section 2: admissible pairs -/

/-- **Theorem 2.2**, first sentence ([JN, Prop. 4.2]): for every admissible pair `(W, B)` and every real number
`A < 1/B(0)` there is a polynomial `p ∈ 𝓟_d`, for some `d ≥ 2`, with `m(p) > A`. The case `A > 0` is
`jatarNg_prop_4_2_proved`. For `A ≤ 0` the polynomial `z - z²/2` is enough. -/
theorem thm_2_2_first (W B : ℂ → ℂ) (k : ℕ) (hWB : IsAdmissible W B k) (A : ℝ) (hA : A < 1 / (B 0).re) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ p : ℂ[X], IsPd d p ∧ A < mval p :=
  thm_2_2_first_proved W B k hWB A hA

/-- **Theorem 2.2**, second sentence: `K* ≥ 1/B(0)` for every admissible pair `(W, B)`. -/
theorem thm_2_2_hence (W B : ℂ → ℂ) (k : ℕ) (hWB : IsAdmissible W B k) :
    ((1 / (B 0).re : ℝ) : EReal) ≤ Kstar :=
  thm_2_2_hence_proved W B k hWB

/-- Remark 2.3 ([JN, Prop. 3.1]): for `p ∈ 𝓟_d` with `m(p) > 1` and `1 < R < m(p)` there is an admissible pair with
`1/B(0) = R`. In the paper it is the pair `W = ψ/κ`, `B = (q ∘ ψ)/R`. The statement here says only that a pair
exists. -/
theorem rem_2_3_pair (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (hm : 1 < mval p) (R : ℝ) (hR1 : 1 < R)
    (hRm : R < mval p) : ∃ (W B : ℂ → ℂ) (k : ℕ), IsAdmissible W B k ∧ 1 / (B 0).re = R :=
  rem_2_3_pair_proved d hd p hp hm R hR1 hRm

/-- Remark 2.3: `q(w) = p(w)/w` is a polynomial with `q(0) = 1`, and `|q(β)| ≥ m(p)` for every critical point `β` of
`p`. -/
theorem rem_2_3_q (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) :
    p = X * (p /ₘ X) ∧ (p /ₘ X).eval 0 = 1 ∧ ∀ β : ℂ, p.derivative.eval β = 0 → mval p ≤ ‖(p /ₘ X).eval β‖ :=
  rem_2_3_q_proved d hd p hp

/-- Remark 2.3: the set `{|q| < R}` is bounded, where `q(w) = p(w)/w`. So its component `Ω` that contains `0` is bounded
too. -/
theorem rem_2_3_bounded (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (R : ℝ) :
    Bornology.IsBounded {w : ℂ | ‖(p /ₘ X).eval w‖ < R} :=
  rem_2_3_bounded_proved d hd p hp R

/-- Remark 2.3: for `R < m(p)`, every critical point of `p` lies outside the set `{|q| < R}`, where `q(w) = p(w)/w`. So
it lies outside the component `Ω`. -/
theorem rem_2_3_crit_outside (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (R : ℝ) (hR : R < mval p)
    (β : ℂ) (hβ : p.derivative.eval β = 0) : β ∉ {w : ℂ | ‖(p /ₘ X).eval w‖ < R} :=
  rem_2_3_crit_outside_proved d hd p hp R hR β hβ

/-- Remark 2.3, the formulas for the pair. Here `ψ` is any function with `ψ(0) = 0` and `ψ'(0) = κ ≠ 0`. Then `W = ψ/κ`
and `B = (q ∘ ψ)/R` satisfy `W(0) = 0`, `W'(0) = 1`, `B(0) = 1/R`, and `(WB)' = p'(ψ) ψ'/(κR)` wherever `ψ` is
differentiable. -/
theorem rem_2_3_formulas (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (ψ : ℂ → ℂ) (κ R : ℝ)
    (hκ : κ ≠ 0) (hψ0 : ψ 0 = 0) (hψ' : HasDerivAt ψ κ 0) :
    (fun z => ψ z / κ) 0 = 0 ∧ deriv (fun z => ψ z / κ) 0 = 1 ∧ (fun z => (p /ₘ X).eval (ψ z) / R) 0 = 1 / R ∧
      ∀ w : ℂ, DifferentiableAt ℂ ψ w →
        deriv (fun z => ψ z / κ * ((p /ₘ X).eval (ψ z) / R)) w = p.derivative.eval (ψ w) * deriv ψ w / (κ * R) :=
  rem_2_3_formulas_proved d hd p hp ψ κ R hκ hψ0 hψ'

/-- Remark 2.3: `W(w) = w`, `B = 1` is an admissible pair with `deg B = 0`, so `σ_k ≥ 1` for every `k`. -/
theorem rem_2_3_trivial : IsAdmissible (fun w => w) (fun _ => 1) 0 ∧ ∀ k : ℕ, (1 : EReal) ≤ sigmaSup k := by
  apply rem_2_3_trivial_proved <;> assumption

/-- Remark 2.3: `m(p) ≤ sup_k σ_k` for every `p ∈ 𝓟_d` with `d ≥ 2`, hence `K* ≤ sup_k σ_k`. -/
theorem rem_2_3_Kstar_le :
    (∀ d : ℕ, 2 ≤ d → ∀ p : ℂ[X], IsPd d p → ((mval p : ℝ) : EReal) ≤ ⨆ k : ℕ, sigmaSup k) ∧
      Kstar ≤ ⨆ k : ℕ, sigmaSup k := by
  apply rem_2_3_Kstar_le_proved <;> assumption

/-- **Remark 2.3** ([JN, Thm. 1.2]): `K* = sup_k σ_k`. It follows from Theorem 2.2 and `rem_2_3_Kstar_le`. -/
theorem thm_2_2_moreover : Kstar = ⨆ d : ℕ, sigmaSup d := by
  apply thm_2_2_moreover_proved <;> assumption

/-! ## Section 3: a construction of admissible pairs -/

/-- Section 3: `|1 - āb|² - |a - b|² = (1 - |a|²)(1 - |b|²)` for all complex numbers `a` and `b`. -/
theorem sec3_J_identity (a b : ℂ) :
    ‖1 - conj a * b‖ ^ 2 - ‖a - b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
  sec3_J_identity_proved a b

/-- Section 3: `1/|B_a(b)|² = J(a, b)` for `a ≠ b` in `𝔻`. -/
theorem sec3_J (a b : ℂ) (ha : a ∈ disk) (hb : b ∈ disk) (hab : a ≠ b) :
    1 / ‖blaschkeFactor a b‖ ^ 2 = Jab a b :=
  sec3_J_proved a b ha hb hab

/-- Section 3: for `b ∈ 𝔻`, the map `φ(w) = (w + b)/(1 + b̄w)` maps `𝔻` one-to-one onto `𝔻`, with `φ(0) = b` and
`φ'(0) = 1 - |b|²`. -/
theorem sec3_phi (b : ℂ) (hb : b ∈ disk) :
    Set.BijOn (diskAut b) disk disk ∧ diskAut b 0 = b ∧ deriv (diskAut b) 0 = 1 - (‖b‖ : ℂ) ^ 2 :=
  sec3_phi_proved b hb

/-- Lemma 3.1, a step of the proof: if `a₁, …, a_k` are distinct zeros of `Q`, then `H` is a polynomial with
`H ∏_j (z - a_j) = Q ∏_j (1 - ā_j z)`. -/
theorem lem_3_1_H_poly (Q : ℂ[X]) (as : List ℂ) (hnd : as.Nodup) (hz : ∀ a ∈ as, Q.eval a = 0) :
    Hpoly Q as * zerosPoly as = Q * reflPoly as :=
  lem_3_1_H_poly_proved Q as hnd hz

/-- Lemma 3.1, a step of the proof: for `a, b ∈ 𝔻`, the function `B_a ∘ φ` is `λ B_γ` on `𝔻` with `|λ| = 1` and `γ ∈
𝔻`. -/
theorem lem_3_1_aut (a b : ℂ) (ha : a ∈ disk) (hb : b ∈ disk) :
    ∃ lam γ : ℂ, ‖lam‖ = 1 ∧ γ ∈ disk ∧ ∀ w ∈ disk, blaschkeFactor a (diskAut b w) = lam * blaschkeFactor γ w :=
  lem_3_1_aut_proved a b ha hb

/-- **Lemma 3.1.** Let `k ≥ 1`. Suppose that `Q'` has no zero in `𝔻`, that `b, a₁, …, a_k` are `k + 1` distinct zeros of
`Q` in `𝔻`, and that `H` is univalent in `𝔻`. Then `(W, B)` is an admissible pair with `deg B = k`, and
`1/B(0)² = ∏_j J(a_j, b)`. -/
theorem lem_3_1 (k : ℕ) (hk : 1 ≤ k) (Q : ℂ[X]) (b : ℂ) (as : List ℂ) (hlen : as.length = k)
    (hQ' : ∀ w ∈ disk, Q.derivative.eval w ≠ 0) (hnd : (b :: as).Nodup) (hin : ∀ a ∈ b :: as, a ∈ disk)
    (hzero : ∀ a ∈ b :: as, Q.eval a = 0) (huniv : IsUnivalentOn (fun z => (Hpoly Q as).eval z) disk) :
    IsAdmissible (WOf Q as b) (BOf as b) k ∧ 1 / (BOf as b 0).re ^ 2 = (as.map fun a => Jab a b).prod :=
  Lem31.lem_3_1_proved k hk Q b as hlen hQ' hnd hin hzero huniv

/-- Lemma 3.1, the formulas of the proof, under the hypotheses of the lemma: `B(0) = |η|`, and on `𝔻`
`WB = (|η|/(ηN)) Q ∘ φ` and `(WB)' = (|η|/(ηN)) Q'(φ) φ'`. -/
theorem lem_3_1_WB (k : ℕ) (hk : 1 ≤ k) (Q : ℂ[X]) (b : ℂ) (as : List ℂ) (hlen : as.length = k)
    (hQ' : ∀ w ∈ disk, Q.derivative.eval w ≠ 0) (hnd : (b :: as).Nodup) (hin : ∀ a ∈ b :: as, a ∈ disk)
    (hzero : ∀ a ∈ b :: as, Q.eval a = 0) (huniv : IsUnivalentOn (fun z => (Hpoly Q as).eval z) disk) :
    BOf as b 0 = (‖etaOf as b‖ : ℂ) ∧
      (∀ w ∈ disk, WOf Q as b w * BOf as b w =
        (‖etaOf as b‖ : ℂ) / (etaOf as b * NOf Q as b) * Q.eval (diskAut b w)) ∧
      ∀ w ∈ disk, deriv (fun z => WOf Q as b z * BOf as b z) w =
        (‖etaOf as b‖ : ℂ) / (etaOf as b * NOf Q as b) * Q.derivative.eval (diskAut b w) * deriv (diskAut b) w :=
  Lem31.lem_3_1_WB_proved k hk Q b as hlen hQ' hnd hin hzero huniv

/-! ## Section 4: reduction to finite checks -/

/-- Section 4: `H(ze^{iθ}) - H(ze^{-iθ}) = 2i sin θ · z P_c(z)` for `c = cos θ`, where `P_c` is the Dieudonné polynomial
of `H` at formal degree `n ≥ deg H`. Remark 5.2 uses it too. -/
theorem sec4_dieudonne_identity (H : ℂ[X]) (n : ℕ) (hn : H.natDegree ≤ n) (θ : ℝ) (z : ℂ) :
    H.eval (z * exp (θ * I)) - H.eval (z * exp (-(θ * I))) =
      2 * I * Real.sin θ * z * (dieudonne H n (Real.cos θ)).eval z :=
  sec4_dieudonne_identity_proved H n hn θ z

/-- Section 4: `P₁ = H'`, and `P_c(0) = h₁` for every `c`. Here `n ≥ deg H` and `n ≥ 1`. -/
theorem sec4_P_one (H : ℂ[X]) (n : ℕ) (hn : H.natDegree ≤ n) (hn1 : 1 ≤ n) :
    dieudonne H n 1 = H.derivative ∧ ∀ c : ℝ, (dieudonne H n c).eval 0 = H.coeff 1 :=
  sec4_P_one_proved H n hn hn1

/-- Section 4: `U_l(-c) = (-1)^l U_l(c)` for the Chebyshev polynomials of the second kind, hence `P_{-c}(w) =
P_c(-w)`. -/
theorem sec4_P_neg (H : ℂ[X]) (n : ℕ) (c : ℝ) (w : ℂ) :
    (∀ l : ℕ, (Chebyshev.U ℝ (l : ℤ)).eval (-c) = (-1) ^ l * (Chebyshev.U ℝ (l : ℤ)).eval c) ∧
      (dieudonne H n (-c)).eval w = (dieudonne H n c).eval (-w) :=
  sec4_P_neg_proved H n c w

/-- Section 4: if `-1 < c < 1` and `P_c(z) = 0` with `0 < |z| < 1`, then `H` takes the same value at the two distinct
points `ze^{iθ}` and `ze^{-iθ}` of `𝔻`, and `H` is not univalent in `𝔻`. Here `θ = arccos c`. -/
theorem sec4_P_zero_not_univalent (H : ℂ[X]) (n : ℕ) (hn : H.natDegree ≤ n) (c : ℝ) (hc1 : -1 < c) (hc2 : c < 1)
    (z : ℂ) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (h0 : (dieudonne H n c).eval z = 0) :
    Real.cos (Real.arccos c) = c ∧ 0 < Real.arccos c ∧ Real.arccos c < Real.pi ∧
      z * exp (Real.arccos c * I) ≠ z * exp (-(Real.arccos c * I)) ∧
      z * exp (Real.arccos c * I) ∈ disk ∧ z * exp (-(Real.arccos c * I)) ∈ disk ∧
      H.eval (z * exp (Real.arccos c * I)) = H.eval (z * exp (-(Real.arccos c * I))) ∧
      ¬ IsUnivalentOn (fun w => H.eval w) disk :=
  sec4_P_zero_not_univalent_proved H n hn c hc1 hc2 z hz0 hz1 h0

/-- Section 4: if no `P_c` with `c ∈ [-1, 1]` has a zero in `𝔻`, then `h₁ = P_c(0) ≠ 0`. -/
theorem sec4_dieudonne_h1 (H : ℂ[X])
    (hP : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w ∈ disk, (dieudonne H H.natDegree c).eval w ≠ 0) :
    H.coeff 1 ≠ 0 :=
  sec4_dieudonne_h1_proved H hP

/-- Section 4, Dieudonné's criterion for every polynomial `H`: if no `P_c` with `c ∈ [-1, 1]` has a zero in `𝔻`, then
`H` is univalent in `𝔻`. The criterion is usually stated for `H(0) = 0` and `H'(0) = 1`. -/
theorem sec4_dieudonne_any (H : ℂ[X])
    (hP : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w ∈ disk, (dieudonne H H.natDegree c).eval w ≠ 0) :
    IsUnivalentOn (fun z => H.eval z) disk :=
  sec4_dieudonne_any_proved H hP

/-- Lemma 4.1, a step of the proof: if `H'` has no zero in the closed disk and no `P_c` with `c ∈ [-1, 1]` has a zero on
the unit circle, then the number of zeros of `P_c` in `𝔻` is the same for all `c ∈ [-1, 1]`. -/
theorem lem_4_1_count (H : ℂ[X]) (hH' : ∀ w ∈ closedDisk, H.derivative.eval w ≠ 0)
    (hcirc : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w : ℂ, ‖w‖ = 1 → (dieudonne H H.natDegree c).eval w ≠ 0) :
    ∀ c ∈ Set.Icc (-1 : ℝ) 1, zerosInDisk (dieudonne H H.natDegree c) = zerosInDisk (dieudonne H H.natDegree 1) :=
  lem_4_1_count_proved H hH' hcirc

/-- **Lemma 4.1.** Suppose that `H'` has no zero in the closed unit disk and that no `P_c` with `c ∈ [-1, 1]` has a zero
on the unit circle. Then `H` is univalent in `𝔻`. -/
theorem lem_4_1 (H : ℂ[X]) (hH' : ∀ w ∈ closedDisk, H.derivative.eval w ≠ 0)
    (hcirc : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w : ℂ, ‖w‖ = 1 → (dieudonne H H.natDegree c).eval w ≠ 0) :
    IsUnivalentOn (fun z => H.eval z) disk :=
  lem_4_1_of sec4_dieudonne_any H hH' hcirc

/-- Section 4: on the unit circle `|f*| = |f|`, for a polynomial `f` of formal degree `n ≥ deg f`. -/
theorem sec4_conjRev_circle (f : ℂ[X]) (n : ℕ) (hn : f.natDegree ≤ n) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖(conjRev f n).eval w‖ = ‖f.eval w‖ :=
  sec4_conjRev_circle_proved f n hn w hw

/-- Lemma 4.2 (Schur–Cohn): `Tf` has formal degree `n - 1` and constant term `|e₀|² - |e_n|²`. -/
theorem lem_4_2_T (f : ℂ[X]) (n : ℕ) (hn1 : 1 ≤ n) (hn : f.natDegree ≤ n) :
    (schurT f n).natDegree ≤ n - 1 ∧ (schurT f n).coeff 0 = ((‖f.coeff 0‖ ^ 2 - ‖f.coeff n‖ ^ 2 : ℝ) : ℂ) :=
  lem_4_2_T_proved f n hn1 hn

/-- **Lemma 4.2** (Schur–Cohn), first part: if `|e₀| > |e_n|`, then `f` and `Tf` have the same zeros on the unit circle,
and if `f` has none there, the same number of zeros in `𝔻`. -/
theorem lem_4_2_a (f : ℂ[X]) (n : ℕ) (hn1 : 1 ≤ n) (hn : f.natDegree ≤ n) (hlt : ‖f.coeff n‖ < ‖f.coeff 0‖) :
    (∀ w : ℂ, ‖w‖ = 1 → (f.eval w = 0 ↔ (schurT f n).eval w = 0)) ∧
      ((∀ w : ℂ, ‖w‖ = 1 → f.eval w ≠ 0) → zerosInDisk (schurT f n) = zerosInDisk f) :=
  lem_4_2_a_proved f n hn1 hn hlt

/-- **Lemma 4.2** (Schur–Cohn), second part: if the constant terms `δ₁, …, δ_n` are all positive, then `f` has no zero
in the closed unit disk. -/
theorem lem_4_2_b (f : ℂ[X]) (n : ℕ) (hn1 : 1 ≤ n) (hn : f.natDegree ≤ n)
    (hδ : ∀ j, 1 ≤ j → j ≤ n → (schurDelta f n j).im = 0 ∧ 0 < (schurDelta f n j).re) :
    ∀ w ∈ closedDisk, f.eval w ≠ 0 :=
  lem_4_2_b_proved f n hn1 hn hδ

/-- Lemma 4.3, a step of the proof: a zero `w` of `P_c` on the unit circle is also a zero of `P_c*`, and then the
resultant at the formal degrees `(n - 1, n - 1)` is `0`. -/
theorem lem_4_3_common_zero (H : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (h0 : (dieudonne H n c).eval w = 0) :
    (dieudonneStar H n c).eval w = 0 ∧ resultant (dieudonne H n c) (dieudonneStar H n c) (n - 1) (n - 1) = 0 :=
  lem_4_3_common_zero_proved H n hn c w hw h0

/-- Lemma 4.3, a step of the proof: a common zero of `f` and `g` makes the resultant vanish at any formal degrees
`m ≥ deg f` and `k ≥ deg g` that are not both `0`. -/
theorem lem_4_3_common_zero_any (f g : ℂ[X]) (m k : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ k)
    (hmk : m ≠ 0 ∨ k ≠ 0) (w : ℂ) (h1 : f.eval w = 0) (h2 : g.eval w = 0) : resultant f g m k = 0 :=
  resultant_eq_zero_of_common_zero f g m k hf hg hmk w h1 h2

/-- Lemma 4.3, condition (R): for real `c` the polynomial `P_c*` is `(P_c)*`, with `P_c` taken at formal degree `n -
1`. -/
theorem lem_4_3_Pstar (H : ℂ[X]) (n : ℕ) (c : ℝ) :
    dieudonneStar H n c = conjRev (dieudonne H n c) (n - 1) :=
  lem_4_3_Pstar_proved H n c

/-- Lemma 4.3: under (D), `H` is a polynomial of degree at most `n = deg Q`. -/
theorem lem_4_3_H_deg (Q : ℂ[X]) (n : ℕ) (hQ : Q.natDegree = n) (b : ℂ) (as : List ℂ)
    (hnd : (b :: as).Nodup) (hin : ∀ a ∈ b :: as, a ∈ disk) (hzero : ∀ a ∈ b :: as, Q.eval a = 0) :
    (Hpoly Q as).natDegree ≤ n :=
  lem_4_3_H_deg_proved Q n hQ b as hnd hin hzero

/-- **Lemma 4.3.** Under the four conditions (D), (C), (R) and (S), the pair `(W, B)` of Lemma 3.1 is admissible with
`deg B = k` and `1/B(0)² = ∏_j J(a_j, b)`. Hence `K* ≥ (∏_j J(a_j, b))^{1/2}`. -/
theorem lem_4_3 (k : ℕ) (hk : 1 ≤ k) (Q : ℂ[X]) (n : ℕ) (hn : 2 ≤ n) (hQ : Q.natDegree = n) (b : ℂ) (as : List ℂ)
    (hlen : as.length = k)
    (hD : (∀ a ∈ b :: as, ‖a‖ < 1) ∧ (b :: as).Nodup ∧ ∀ a ∈ b :: as, Q.eval a = 0)
    (hC : CondC Q)
    (hR : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 →
      resultant (dieudonne (Hpoly Q as) n c) (dieudonneStar (Hpoly Q as) n c) (n - 1) (n - 1) ≠ 0)
    (hS : ∀ w ∈ closedDisk, (Hpoly Q as).derivative.eval w ≠ 0) :
    IsAdmissible (WOf Q as b) (BOf as b) k ∧ 1 / (BOf as b 0).re ^ 2 = (as.map fun a => Jab a b).prod ∧
      ((Real.sqrt (as.map fun a => Jab a b).prod : ℝ) : EReal) ≤ Kstar := by
  obtain ⟨hlt, hnd, hzero⟩ := hD
  have hin : ∀ a ∈ b :: as, a ∈ disk := fun a ha => mem_ball_zero_iff.2 (hlt a ha)
  -- (C) ⇒ Q' has no zero in 𝔻
  have hQ' : ∀ w ∈ disk, Q.derivative.eval w ≠ 0 := by
    obtain ⟨V, κ, hκ, zs, hzs, hV, hQeq⟩ := hC
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [hQeq, eval_mul, eval_mul, eval_C, eval_list_prod]
    refine mul_ne_zero (mul_ne_zero hκ ?_) (hV w (ball_subset_closedBall hw))
    apply List.prod_ne_zero
    intro hmem
    obtain ⟨p, hp, hp0⟩ := List.mem_map.1 hmem
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
    simp only [eval_pow, eval_sub, eval_X, eval_C] at hp0
    have hwz : w = z.1 := sub_eq_zero.1 (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 (hzs z hz).2) |>.1 hp0)
    have h1 := (hzs z hz).1
    rw [← hwz] at h1
    linarith
  -- (R), (S) ⇒ H univalent in 𝔻 (Lemma 4.1)
  have hHn : (Hpoly Q as).natDegree ≤ n := lem_4_3_H_deg Q n hQ b as hnd hin hzero
  have hcirc : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w : ℂ, ‖w‖ = 1 →
      (dieudonne (Hpoly Q as) (Hpoly Q as).natDegree c).eval w ≠ 0 := by
    intro c hc w hw h0
    rw [← dieudonne_eq_natDegree _ n hHn c] at h0
    exact hR c hc (lem_4_3_common_zero _ n hn c w hw h0).2
  have huniv : IsUnivalentOn (fun z => (Hpoly Q as).eval z) disk := lem_4_1 _ hS hcirc
  -- Lemma 3.1, then Theorem 2.2
  obtain ⟨hadm, hB⟩ := lem_3_1 k hk Q b as hlen hQ' hnd hin hzero huniv
  have hB0 : (BOf as b 0).re = ‖etaOf as b‖ := by
    rw [(lem_3_1_WB k hk Q b as hlen hQ' hnd hin hzero huniv).1, Complex.ofReal_re]
  have hsq : Real.sqrt (as.map fun a => Jab a b).prod = 1 / (BOf as b 0).re := by
    rw [← hB, ← one_div_pow, Real.sqrt_sq (one_div_nonneg.2 (hB0 ▸ norm_nonneg _))]
  refine ⟨hadm, hB, ?_⟩
  rw [hsq]
  exact thm_2_2_hence _ _ k hadm

/-- Sections 4 and 5: the Sylvester matrix of `P_c` and `P_c*` is `M(c)` for one matrix `M` whose entries are
polynomials in `c` of degree at most `n - 1`. So the resultant is `F(c)` with `F = det M`, a polynomial of degree at
most `2(n - 1)²`. For `n = 18` this is a `34 × 34` matrix, entries of degree at most `17`, and the degree bound
`578`. -/
theorem sec4_res_poly (H : ℂ[X]) (n : ℕ) :
    ∃ (M : Matrix (Fin (n - 1 + (n - 1))) (Fin (n - 1 + (n - 1))) ℂ[X]) (F : ℂ[X]),
      (∀ i j, (M i j).natDegree ≤ n - 1) ∧
      (∀ c : ℝ, sylvester (dieudonne H n c) (dieudonneStar H n c) (n - 1) (n - 1) = M.map (eval (c : ℂ))) ∧
      F = M.det ∧ F.natDegree ≤ 2 * (n - 1) ^ 2 ∧
      ∀ c : ℝ, resultant (dieudonne H n c) (dieudonneStar H n c) (n - 1) (n - 1) = F.eval (c : ℂ) :=
  sec4_res_poly_matrix_proved H n

/-! ## Section 5: the explicit pair and the proof of Theorem 1.1 -/

/-- Section 5: `(g₀, g₁)` is the only pair of complex numbers with `∫_b^{a₁} G L = ∫_b^{a₂} G L = 0`, where
`G = t² + g₁ t + g₀`. This is a linear system, and its determinant is not `0`. -/
theorem sec5_G_unique :
    (∀ g : ℂ × ℂ, (polyInt ((X ^ 2 + C g.2 * X + C g.1) * Lpoly) bD a1D = 0 ∧
        polyInt ((X ^ 2 + C g.2 * X + C g.1) * Lpoly) bD a2D = 0) ↔ g = (g0D, g1D)) ∧
      polyInt (1 * Lpoly) bD a1D * polyInt (X * Lpoly) bD a2D - polyInt (X * Lpoly) bD a1D * polyInt (1 * Lpoly) bD a2D
        ≠ 0 := by
  apply Exact.sec5_G_unique_proved <;> assumption

/-- Section 5: `GL` is monic of degree `17`. -/
theorem sec5_GL_monic : (Gpoly * Lpoly).Monic ∧ (Gpoly * Lpoly).natDegree = 17 :=
  Exact.sec5_GL_monic_proved

/-- Section 5: `Q(z) = 18 ∫_b^z G L`, so `Q' = 18 (z - 1)⁵ G ∏_j (z - ρ_j)`. The polynomial `Q` is monic of degree `18`
with `Q(b) = Q(a₁) = Q(a₂) = 0`, `V` has degree `12`, `H (z - a₁)(z - a₂) = Q (1 - ā₁z)(1 - ā₂z)`, and `H` has degree
`18`. -/
theorem sec5_Q :
    (∀ z : ℂ, Qdata.eval z = 18 * polyInt (Gpoly * Lpoly) bD z) ∧
      Qdata.derivative = 18 * (X - 1) ^ 5 * Gpoly * ∏ j : Fin 10, (X - C (rho j)) ∧
      Qdata.Monic ∧ Qdata.natDegree = 18 ∧ Qdata.eval bD = 0 ∧ Qdata.eval a1D = 0 ∧ Qdata.eval a2D = 0 ∧
      Vdata.natDegree = 12 ∧ Hdata * zerosPoly [a1D, a2D] = Qdata * reflPoly [a1D, a2D] ∧ Hdata.natDegree = 18 := by
  apply Exact.sec5_Q_proved <;> assumption

/-- Section 5: the zeros of `G` are `1.00000688… - 0.00152261… i` and `-0.41009053… + 1.04265219… i`. All printed digits
are proved. -/
theorem sec5_G_zeros :
    ∃ z₁ z₂ : ℂ, Gpoly = (X - C z₁) * (X - C z₂) ∧
      1.00000688 ≤ z₁.re ∧ z₁.re < 1.00000689 ∧ -0.00152262 < z₁.im ∧ z₁.im ≤ -0.00152261 ∧
      -0.41009054 < z₂.re ∧ z₂.re ≤ -0.41009053 ∧ 1.04265219 ≤ z₂.im ∧ z₂.im < 1.0426522 := by
  apply Exact.sec5_G_zeros_proved <;> assumption

/-- Section 5: ten of the seventeen critical points of `Q`, counted with multiplicity, lie within `0.0123` of `z = 1`.
They are the zero of order `5` at `1`, the first zero `z₁` of `G`, and `ρ₁`, `ρ₂`, `ρ₉`, `ρ₁₀` (Lean counts from `0`:
`rho j` is `ρ_{j+1}`). The other seven have moduli between `1.017` and `1.238`. None lies in `𝔻`. -/
theorem sec5_crit_points :
    ∃ z₁ z₂ : ℂ, Gpoly = (X - C z₁) * (X - C z₂) ∧
      Qdata.derivative.roots = 5 • {1} + {z₁, z₂} + Finset.univ.val.map rho ∧
      ‖z₁ - 1‖ < 0.0123 ∧ (∀ j : Fin 10, j ∈ ({0, 1, 8, 9} : Finset (Fin 10)) → ‖rho j - 1‖ < 0.0123) ∧
      (1.017 < ‖z₂‖ ∧ ‖z₂‖ < 1.238) ∧
      (∀ j : Fin 10, j ∉ ({0, 1, 8, 9} : Finset (Fin 10)) → 1.017 < ‖rho j‖ ∧ ‖rho j‖ < 1.238) ∧
      Multiset.card Qdata.derivative.roots = 17 ∧
      Multiset.card (Qdata.derivative.roots.filter fun z => ‖z - 1‖ < 0.0123) = 10 ∧
      ∀ z ∈ Qdata.derivative.roots, 1 ≤ ‖z‖ :=
  Exact.sec5_crit_points_proved

/-- Section 5: `J(a₁, b) = 1.30038…` and `J(a₂, b) = 1.02761…`. -/
theorem sec5_J_values :
    1.30038 ≤ Jab a1D bD ∧ Jab a1D bD < 1.30039 ∧ 1.02761 ≤ Jab a2D bD ∧ Jab a2D bD < 1.02762 :=
  Exact.sec5_J_values_proved

/-- Sections 2 and 5: `Q'` has a zero of order `5` at `z = 1`, and the derivative `(WB)'` of the pair of Section 5 has a
zero of order `5` at the point `φ_{-b}(1)` of the unit circle, which `φ_b` maps to `1`. -/
theorem sec5_order5 :
    Qdata.derivative.rootMultiplicity 1 = 5 ∧ ‖diskAut (-bD) 1‖ = 1 ∧ diskAut bD (diskAut (-bD) 1) = 1 ∧
      deriv (fun z => WOf Qdata [a1D, a2D] bD z * BOf [a1D, a2D] bD z) (diskAut (-bD) 1) = 0 ∧
      analyticOrderAt (deriv (fun z => WOf Qdata [a1D, a2D] bD z * BOf [a1D, a2D] bD z)) (diskAut (-bD) 1) = 5 := by
  apply Exact.sec5_order5_proved <;> assumption

/-- Theorem 5.1, condition (C): `V` has no zero in the closed unit disk. The paper shows it with the `12` numbers `δ_j`
of Lemma 4.2. The proof here takes the zeros themselves: the ten `ρ_j` and the two zeros of `G`. -/
theorem condC_V : ∀ w ∈ closedDisk, Vdata.eval w ≠ 0 := Curve.Vdata_closedDisk

/-- Theorem 5.1, condition (S): `H'` has no zero in the closed unit disk. The paper shows it with the `17` numbers `δ_j`
of Lemma 4.2. Here it is the case `c = 1` of `Curve.dieudonne_closedDisk`, because `P_1 = H'`. -/
theorem condS_proved : ∀ w ∈ closedDisk, Hdata.derivative.eval w ≠ 0 := Curve.Hder_closedDisk

/-- Theorem 5.1, condition (R): the resultant of `P_c` and `P_c*` is not `0` for any `c ∈ [-1, 1]`. The paper computes
the resultant as a polynomial in `c`. The proof here takes another way. Lean's kernel checks that the curve
`α ↦ H(e^{iα})` is simple: it cuts the circle into arcs, separates arcs by lines, and on neighbouring arcs one
coordinate of the curve grows. So no `P_c` has a zero on the circle. The number of zeros of `P_c` in the disk then does
not depend on `c`, and it is `0` for `c = 0`. So all zeros of `P_c` lie outside the closed disk, all zeros of `P_c*` lie
inside, and the two have no common zero. -/
theorem condR_proved : CondRdata := Curve.condR

/-- **Theorem 5.1.** For the data of Section 5, the conditions (D), (C) with `Z = (z - 1)⁵`, (R) and (S) of Lemma 4.3
hold with `k = 2` and `n = 18`. The pair `(W, B)` is admissible with `deg B = 2`, `1/B(0)² = J(a₁, b) J(a₂, b) = Λ`, and
`K* ≥ √Λ > 1.1559837`. -/
theorem thm_5_1 :
    ((∀ a ∈ [bD, a1D, a2D], ‖a‖ < 1) ∧ [bD, a1D, a2D].Nodup ∧ ∀ a ∈ [bD, a1D, a2D], Qdata.eval a = 0) ∧
    (Qdata.derivative = (X - 1) ^ 5 * Vdata ∧ ∀ w ∈ closedDisk, Vdata.eval w ≠ 0) ∧
    (∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → resultant (dieudonne Hdata 18 c) (dieudonneStar Hdata 18 c) 17 17 ≠ 0) ∧
    (∀ w ∈ closedDisk, Hdata.derivative.eval w ≠ 0) ∧
    IsAdmissible (WOf Qdata [a1D, a2D] bD) (BOf [a1D, a2D] bD) 2 ∧
    1 / (BOf [a1D, a2D] bD 0).re ^ 2 = Jab a1D bD * Jab a2D bD ∧ Jab a1D bD * Jab a2D bD = (LambdaQ : ℝ) ∧
    ((Real.sqrt LambdaQ : ℝ) : EReal) ≤ Kstar ∧ (1.1559837 : ℝ) < Real.sqrt LambdaQ := by
  have hR := condR_proved
  obtain ⟨-, -, -, hdeg, -, -, -, -, -, -⟩ := sec5_Q
  have hQV : Qdata.derivative = (X - 1) ^ 5 * Vdata := Exact.Qdata_derivative_eq_V
  have hV := condC_V
  have hS := condS_proved
  have hC : CondC Qdata := ⟨Vdata, 1, one_ne_zero, [(1, 5)], by simp, hV, by rw [hQV]; simp⟩
  have hprod : ([a1D, a2D].map fun a => Jab a bD).prod = Jab a1D bD * Jab a2D bD := by simp
  obtain ⟨hadm, hB0, hK⟩ := lem_4_3 2 (by norm_num) Qdata 18 (by norm_num) hdeg bD [a1D, a2D] rfl Exact.data_D hC
    hR hS
  rw [hprod, Exact.data_Jab] at hK
  exact ⟨Exact.data_D, ⟨hQV, hV⟩, hR, hS, hadm, hB0.trans hprod, Exact.data_Jab, hK, Exact.data_sqrt_gt⟩

/-- Theorem 5.1, the last step of the proof: `Λ - 1.1559837² = 6.75… · 10⁻⁸ > 0`. -/
theorem thm_5_1_margin :
    (6.75e-8 : ℝ) ≤ (LambdaQ : ℝ) - 1.1559837 ^ 2 ∧ (LambdaQ : ℝ) - 1.1559837 ^ 2 < 6.76e-8 := by
  apply Exact.data_margin <;> assumption

/-- Remark 5.2: the zeros of `V`, of `H'` and of all `P_c` with `c ∈ [-1, 1]` lie outside the closed unit disk. -/
theorem rem_5_2_zeros_outside :
    (∀ w ∈ closedDisk, Vdata.eval w ≠ 0) ∧ (∀ w ∈ closedDisk, Hdata.derivative.eval w ≠ 0) ∧
      ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w ∈ closedDisk, (dieudonne Hdata 18 c).eval w ≠ 0 :=
  ⟨condC_V, condS_proved, fun c hc w hw => Curve.dieudonne_closedDisk c hc w (mem_closedBall_zero_iff.1 hw)⟩

/-- **Lemma 5.3** (Crane): `K(d + 1) ≥ K(d)` for every `d ≥ 2`. -/
theorem lem_5_3 (d : ℕ) (hd : 2 ≤ d) : Kd d ≤ Kd (d + 1) :=
  lem_5_3_proved d hd

/-- Lemma 5.3, steps of the proof: for `p ∈ 𝓟_d` and `ε ≠ 0` the polynomial `p_ε = p + εz^{d+1}` lies in `𝓟_{d+1}`, and
`m(p_ε) → m(p)` as `ε → 0`. -/
theorem lem_5_3_limit (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) :
    (∀ ε : ℂ, ε ≠ 0 → IsPd (d + 1) (p + C ε * X ^ (d + 1))) ∧
      Tendsto (fun ε : ℂ => mval (p + C ε * X ^ (d + 1))) (𝓝[≠] 0) (𝓝 (mval p)) :=
  lem_5_3_limit_proved d hd p hp

/-- Lemma 5.3, a step of the proof: for `ε ≠ 0`, `p_ε` has `d` critical points, counted with multiplicity, and their
product has modulus `1/((d + 1)|ε|)`. -/
theorem lem_5_3_prod (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (ε : ℂ) (hε : ε ≠ 0) :
    (p + C ε * X ^ (d + 1)).derivative.roots.card = d ∧
      ‖(p + C ε * X ^ (d + 1)).derivative.roots.prod‖ = 1 / ((d + 1) * ‖ε‖) :=
  lem_5_3_prod_proved d hd p hp ε hε

/-- Lemma 5.3, a step of the proof (Hurwitz): as `ε → 0`, `d - 1` of the `d` critical points of `p_ε`, counted with
multiplicity, tend to those of `p`. The first part says that a disk `|w| < R₀` that contains all critical points of `p`
contains exactly `d - 1` critical points of `p_ε` for small `ε`. The second part says that every small disk around a
critical point `β` of `p` contains exactly as many critical points of `p_ε`, for small `ε`, as the multiplicity of
`β`. -/
theorem lem_5_3_hurwitz (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) :
    (∀ R₀ : ℝ, (∀ β : ℂ, p.derivative.eval β = 0 → ‖β‖ < R₀) → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℂ, ‖ε‖ < δ →
      zerosInBall (p + C ε * X ^ (d + 1)).derivative 0 R₀ = d - 1) ∧
    (∀ β : ℂ, p.derivative.eval β = 0 → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℂ, ‖ε‖ < δ → zerosInBall (p + C ε * X ^ (d + 1)).derivative β r = p.derivative.rootMultiplicity β) :=
  lem_5_3_hurwitz_proved d hd p hp

/-- Lemma 5.3, a step of the proof: as `ε → 0`, one critical point of `p_ε` tends to `∞`. For every `M > 0` there is
`δ > 0` such that for `0 < |ε| < δ` some critical point `β` of `p_ε` has `|β| ≥ M`. -/
theorem lem_5_3_escape (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (M : ℝ) (hM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < δ →
      ∃ β : ℂ, (p + C ε * X ^ (d + 1)).derivative.eval β = 0 ∧ M ≤ ‖β‖ :=
  lem_5_3_escape_proved d hd p hp M hM

/-- Lemma 5.3, a step of the proof: `p_ε(β)/β = p(β)/β - p'(β)/(d + 1)` at every critical point `β` of `p_ε`. -/
theorem lem_5_3_identity (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (ε β : ℂ) (hε : ε ≠ 0)
    (hβ : (p + C ε * X ^ (d + 1)).derivative.eval β = 0) :
    (p + C ε * X ^ (d + 1)).eval β / β = p.eval β / β - p.derivative.eval β / ((d : ℂ) + 1) :=
  lem_5_3_identity_proved d hd p hp ε β hε hβ

/-- Lemma 5.3, a step of the proof: at the critical points `β` of `p_ε`, `|p_ε(β)/β|` tends to `∞` as `|β| → ∞`,
uniformly in `ε ≠ 0`. -/
theorem lem_5_3_far_ratio (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε β : ℂ, ε ≠ 0 → (p + C ε * X ^ (d + 1)).derivative.eval β = 0 → R ≤ ‖β‖ →
      B ≤ ‖(p + C ε * X ^ (d + 1)).eval β / β‖ :=
  lem_5_3_far_ratio_proved d hd p hp B

/-- **Corollary 5.4.** `K(d) > 1.1559837` for all sufficiently large `d`. -/
theorem cor_5_4 : ∃ d₀ : ℕ, ∀ d ≥ d₀, ((1.1559837 : ℝ) : EReal) < Kd d := by
  obtain ⟨-, -, -, -, -, -, -, hK, hgt⟩ := thm_5_1
  have hlt : ((1.1559837 : ℝ) : EReal) < ⨆ d : {d : ℕ // 2 ≤ d}, Kd d.1 :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hgt) hK
  obtain ⟨⟨d₀, hd₀⟩, h₀⟩ := lt_iSup_iff.1 hlt
  refine ⟨d₀, fun d (hd : d₀ ≤ d) => lt_of_lt_of_le h₀ ?_⟩
  induction d, hd using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (lem_5_3 n (hd₀.trans hn))

/-- **Theorem 1.1.** `K* ≥ √Λ` with `√Λ = 1.15598372919…`. In particular `K* > 1.1559837`, and `K(d) > 1.1559837` for
all sufficiently large `d`. -/
theorem thm_1_1 :
    ((Real.sqrt LambdaQ : ℝ) : EReal) ≤ Kstar ∧
      (1.15598372919 : ℝ) ≤ Real.sqrt LambdaQ ∧ Real.sqrt LambdaQ < 1.1559837292 ∧
      ((1.1559837 : ℝ) : EReal) < Kstar ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ((1.1559837 : ℝ) : EReal) < Kd d := by
  obtain ⟨-, -, -, -, -, -, -, hK, hgt⟩ := thm_5_1
  exact ⟨hK, Exact.data_sqrt_digits.1, Exact.data_sqrt_digits.2,
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hgt) hK, cor_5_4⟩

end Smale
