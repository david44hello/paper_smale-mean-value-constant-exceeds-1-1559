/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib
public import Smale.Curve.Checker

/-!
# The boundary curve is simple: one arc

The data of an arc that pass `arcCheck` describe the polynomial on the whole arc: value plus a real multiple of the
tangent, up to the error bound.
-/

@[expose] public section

namespace Smale.Curve

open Complex ComplexConjugate

/-! ### The small functions -/

@[simp] theorem forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

@[simp] theorem force_eq {α : Type} (i : ℤ) (k : ℤ → α) : force i k = k i := by
  cases i with
  | ofNat n => exact forceNat_eq n fun m => k (.ofNat m)
  | negSucc n => exact forceNat_eq n fun m => k (.negSucc m)

@[simp] theorem ile_iff {a b : ℤ} : ile a b = true ↔ a ≤ b := by
  unfold ile
  split
  · rename_i n h
    simp only [Int.ofNat_eq_natCast] at h
    simp only [true_iff]
    omega
  · rename_i n h
    simp only [Bool.false_eq_true, false_iff, not_le]
    omega

@[simp] theorem iabs_eq (a : ℤ) : iabs a = |a| := by
  rw [Int.abs_eq_natAbs]
  rfl

/-- A Gaussian integer as a complex number. -/
noncomputable def toC (g : Gauss) : ℂ := (g.1 : ℂ) + (g.2 : ℂ) * I

theorem toC_re (g : Gauss) : (toC g).re = g.1 := by simp [toC]
theorem toC_im (g : Gauss) : (toC g).im = g.2 := by simp [toC]

theorem norm_toC_le (g : Gauss) : ‖toC g‖ ≤ |(g.1 : ℝ)| + |(g.2 : ℝ)| := by
  have h := norm_le_abs_re_add_abs_im (toC g)
  rwa [toC_re, toC_im] at h

/-- The value at `z` of the polynomial with the coefficients `L`, from the top. -/
noncomputable def val (z : ℂ) : List Gauss → ℂ
  | [] => 0
  | c :: cs => toC c * z ^ cs.length + val z cs

/-! ### Division -/

/-- The quotient that `divide` finds. -/
def quo (x y : ℤ) : List Gauss → ℤ → ℤ → List Gauss
  | [], _, _ => []
  | c :: cs, a, b => (a, b) :: quo x y cs (c.1 + (a * x - b * y)) (c.2 + (a * y + b * x))

/-- The remainder that `divide` finds. -/
def rmd (x y : ℤ) : List Gauss → ℤ → ℤ → Gauss
  | [], a, b => (a, b)
  | c :: cs, a, b => rmd x y cs (c.1 + (a * x - b * y)) (c.2 + (a * y + b * x))

theorem divide_eq {α : Type} (x y : ℤ) : ∀ (cs : List Gauss) (a b : ℤ) (k : List Gauss → ℤ → ℤ → α),
    divide x y cs a b k = k (quo x y cs a b) (rmd x y cs a b).1 (rmd x y cs a b).2
  | [], _, _, _ => rfl
  | c :: cs, a, b, k => by
    simp only [divide, force_eq, quo, rmd]
    rw [divide_eq x y cs]

theorem length_quo (x y : ℤ) : ∀ (cs : List Gauss) (a b : ℤ), (quo x y cs a b).length = cs.length
  | [], _, _ => rfl
  | c :: cs, a, b => by simp [quo, length_quo x y cs]

theorem val_divide (z : ℂ) (x y : ℤ) : ∀ (cs : List Gauss) (a b : ℤ),
    val z ((a, b) :: cs) = (z - toC (x, y)) * val z (quo x y cs a b) + toC (rmd x y cs a b)
  | [], a, b => by simp [val, quo, rmd]
  | c :: cs, a, b => by
    have ih := val_divide z x y cs (c.1 + (a * x - b * y)) (c.2 + (a * y + b * x))
    have hstep : toC (c.1 + (a * x - b * y), c.2 + (a * y + b * x)) = toC c + toC (a, b) * toC (x, y) := by
      simp only [toC]
      push_cast
      linear_combination (-(b : ℂ) * y) * I_sq
    simp only [val, quo, rmd, length_quo, List.length_cons] at ih ⊢
    rw [hstep] at ih
    rw [mul_add, add_assoc, ← ih, pow_succ]
    ring

/-! ### The tail -/

theorem scaleQ_pos : (0 : ℝ) < (scaleQ : ℝ) := by norm_num [scaleQ]

theorem unitD_eq : unitD = 2 ^ 608 := by
  simp only [unitD, Int.ofNat_eq_natCast]
  push_cast
  rfl

theorem unitD_pos : (0 : ℝ) < (unitD : ℝ) := by
  rw [unitD_eq]
  push_cast
  positivity

attribute [local irreducible] unitD

theorem norm_val_le_tail (z : ℂ) (hz : ‖z‖ = scaleQ) : ∀ (cs : List Gauss) (acc : ℤ),
    ‖val z cs‖ + acc * (scaleQ : ℝ) ^ cs.length ≤ tail cs acc
  | [], acc => by simp [val, tail]
  | c :: cs, acc => by
    simp only [val, tail, force_eq, iabs_eq, List.length_cons]
    refine le_trans ?_ (norm_val_le_tail z hz cs _)
    have h1 : ‖toC c * z ^ cs.length + val z cs‖ ≤
        (|(c.1 : ℝ)| + |(c.2 : ℝ)|) * (scaleQ : ℝ) ^ cs.length + ‖val z cs‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, norm_pow, hz]
      exact mul_le_mul_of_nonneg_right (norm_toC_le c) (pow_nonneg scaleQ_pos.le _)
    push_cast
    rw [pow_succ]
    linarith

/-! ### The circle -/

/-- The point `±(1 + it)/(1 - it)` of the unit circle. -/
noncomputable def circlePoint (s : Bool) (t : ℝ) : ℂ :=
  (if s then -1 else 1) * ((1 + t * I) / (1 - t * I))

/-- The arc `|2^l t - m| ≤ 1`. -/
def Arc (s : Bool) (m : ℤ) (l : ℕ) : Set ℂ := {z | ∃ t : ℝ, |2 ^ l * t - m| ≤ 1 ∧ z = circlePoint s t}

theorem one_sub_ne (t : ℝ) : (1 : ℂ) - t * I ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this

/-- The sign of a half circle. -/
def sgn (s : Bool) : ℝ := if s then -1 else 1

theorem sgn_sq (s : Bool) : sgn s ^ 2 = 1 := by cases s <;> simp [sgn]

theorem abs_sgn (s : Bool) : |sgn s| = 1 := by cases s <;> simp [sgn]

theorem circlePoint_eq (s : Bool) (t : ℝ) :
    circlePoint s t =
      ((sgn s * ((1 - t ^ 2) / (1 + t ^ 2)) : ℝ) : ℂ) + ((sgn s * (2 * t / (1 + t ^ 2)) : ℝ) : ℂ) * I := by
  have h1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h2 := one_sub_ne t
  have h3 : circlePoint s t = (sgn s : ℂ) * ((1 + t * I) / (1 - t * I)) := by cases s <;> simp [circlePoint, sgn]
  have h4 : (1 + (t : ℂ) * I) / (1 - t * I) = ((1 - (t : ℂ) ^ 2) + 2 * t * I) / (1 + (t : ℂ) ^ 2) := by
    rw [div_eq_div_iff h2 h1]
    linear_combination (2 * (t : ℂ) ^ 2) * I_sq
  rw [h3, h4]
  push_cast
  field_simp

theorem circlePoint_re (s : Bool) (t : ℝ) : (circlePoint s t).re = sgn s * ((1 - t ^ 2) / (1 + t ^ 2)) := by
  have h : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).re = a := fun a b => by simp
  rw [circlePoint_eq, h]

theorem circlePoint_im (s : Bool) (t : ℝ) : (circlePoint s t).im = sgn s * (2 * t / (1 + t ^ 2)) := by
  have h : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).im = b := fun a b => by simp
  rw [circlePoint_eq, h]

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  ring

theorem norm_circlePoint (s : Bool) (t : ℝ) : ‖circlePoint s t‖ = 1 := by
  have h : ‖circlePoint s t‖ ^ 2 = 1 := by
    rw [norm_sq_eq, circlePoint_re, circlePoint_im]
    have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h2 := sgn_sq s
    field_simp
    linear_combination (1 + t ^ 2) ^ 2 * h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The chord between two points of a half circle. -/
theorem chord_sq (s : Bool) (t u : ℝ) :
    ‖circlePoint s t - circlePoint s u‖ ^ 2 * ((1 + t ^ 2) * (1 + u ^ 2)) = 4 * (t - u) ^ 2 := by
  rw [norm_sq_eq, sub_re, sub_im, circlePoint_re, circlePoint_im, circlePoint_re, circlePoint_im]
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 := sgn_sq s
  field_simp
  linear_combination (4 * (t - u) ^ 2 * (1 + t ^ 2) * (1 + u ^ 2)) * h3

/-- The derivative along the circle. -/
theorem hasDerivAt_circlePoint (s : Bool) (t : ℝ) :
    HasDerivAt (circlePoint s) (((2 / (1 + t ^ 2) : ℝ) : ℂ) * (I * circlePoint s t)) t := by
  have h1 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    have : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h2 := one_sub_ne t
  have hid : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
  have hq := ((hid.const_add 1).div (hid.const_sub 1) h2).const_mul (if s then (-1 : ℂ) else 1)
  refine hq.congr_deriv ?_
  simp only [circlePoint]
  generalize (if s = true then (-1 : ℂ) else 1) = c
  have h3 : (1 : ℂ) + (t : ℂ) ^ 2 = (1 - t * I) * (1 + t * I) := by linear_combination ((t : ℂ) ^ 2) * I_sq
  have h4 : (1 : ℂ) + t * I ≠ 0 := by
    intro h
    rw [h3, h, mul_zero] at h1
    exact h1 rfl
  have h5 : I * (1 - (t : ℂ) * I) - (1 + (t : ℂ) * I) * -I = 2 * I := by ring
  rw [h5]
  push_cast
  rw [h3]
  generalize 1 - (t : ℂ) * I = A at h2
  generalize 1 + (t : ℂ) * I = B at h4
  field_simp

/-! ### One step along the tangent -/

/-- A chord of the circle is a real multiple of the tangent, up to a quadratic error. -/
theorem tangent_step (A Z Z0 : ℂ) (Q K r : ℝ) (hZ : ‖Z‖ = Q) (hK : ‖Z0‖ ^ 2 = K) (hK0 : 0 < K) (hr : 1 ≤ r)
    (hQ : 0 < Q) (hd : ‖Z - Z0‖ ≤ r - 1) (hc : (r - 1) ^ 2 * Q ^ 2 ≤ K * r ^ 2) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ ‖A * (Z - Z0) - ((σ * (r / Q) : ℝ) : ℂ) * (I * A * Z0)‖ ≤
      ‖I * A * Z0‖ * (|Q ^ 2 - K| + r ^ 2) / (2 * K) := by
  set τ : ℂ := (Z - Z0) * conj Z0 with hτ
  have hr0 : 0 < r := by linarith
  have hre : τ.re = (Q ^ 2 - K - ‖Z - Z0‖ ^ 2) / 2 := by
    rw [← hZ, ← hK, norm_sq_eq, norm_sq_eq, norm_sq_eq, hτ]
    simp only [mul_re, sub_re, sub_im, conj_re, conj_im]
    ring
  have hτn : ‖τ‖ ^ 2 = ‖Z - Z0‖ ^ 2 * K := by
    rw [hτ, norm_mul, norm_conj, mul_pow, hK]
  have hd2 : ‖Z - Z0‖ ^ 2 ≤ (r - 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hKC : (Z0 * conj Z0 : ℂ) = (K : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq, hK]
  have hKC0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK0.ne'
  refine ⟨τ.im * Q / (K * r), ?_, ?_⟩
  · rw [← sq_le_one_iff_abs_le_one, div_pow, div_le_one (by positivity)]
    have him : τ.im ^ 2 ≤ ‖Z - Z0‖ ^ 2 * K := by
      rw [← hτn, norm_sq_eq]
      nlinarith [sq_nonneg τ.re]
    calc (τ.im * Q) ^ 2 = τ.im ^ 2 * Q ^ 2 := by ring
      _ ≤ (r - 1) ^ 2 * K * Q ^ 2 := by gcongr; exact him.trans (by gcongr)
      _ = K * ((r - 1) ^ 2 * Q ^ 2) := by ring
      _ ≤ K * (K * r ^ 2) := by gcongr
      _ = (K * r) ^ 2 := by ring
  · have hσ : (τ.im * Q / (K * r) * (r / Q) : ℝ) = τ.im / K := by
      field_simp
    have heq : A * (Z - Z0) - ((τ.im / K : ℝ) : ℂ) * (I * A * Z0) = ((τ.re / K : ℝ) : ℂ) * (A * Z0) := by
      have h1 : (Z - Z0) * (K : ℂ) = τ * Z0 := by rw [hτ, ← hKC]; ring
      have h2 : τ = (τ.re : ℂ) + (τ.im : ℂ) * I := (re_add_im τ).symm
      have h3 : (Z - Z0) = ((τ.re : ℂ) + (τ.im : ℂ) * I) * Z0 / K := by
        rw [eq_div_iff hKC0, h1, ← h2]
      rw [h3]
      push_cast
      field_simp
      ring
    rw [hσ, heq, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hK0]
    have hn : ‖I * A * Z0‖ = ‖A * Z0‖ := by rw [mul_assoc, norm_mul, norm_I, one_mul]
    rw [hn, hre]
    have h4 : |(Q ^ 2 - K - ‖Z - Z0‖ ^ 2) / 2| ≤ (|Q ^ 2 - K| + r ^ 2) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h5 := abs_sub (Q ^ 2 - K) (‖Z - Z0‖ ^ 2)
      have h6 : |‖Z - Z0‖ ^ 2| ≤ r ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      linarith
    calc |(Q ^ 2 - K - ‖Z - Z0‖ ^ 2) / 2| / K * ‖A * Z0‖ ≤ (|Q ^ 2 - K| + r ^ 2) / 2 / K * ‖A * Z0‖ := by gcongr
      _ = ‖A * Z0‖ * (|Q ^ 2 - K| + r ^ 2) / (2 * K) := by field_simp

/-! ### The data of an arc -/

/-- On the set `S` the function `φ` is the value plus a real multiple, at most `1`, of the tangent, up to the error. -/
def Valid (φ : ℂ → ℂ) (d : ArcData) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ σ : ℝ, |σ| ≤ 1 ∧ ‖φ z - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti))‖ ≤ d.e

theorem toC_smul (c : ℤ) (g : Gauss) : toC (c * g.1, c * g.2) = c * toC g := by
  simp only [toC]
  push_cast
  ring

/-- Two Gaussian integers whose parts differ by at most `D`. -/
theorem norm_toC_sub_le (g h : Gauss) (D : ℤ) (h1 : |g.1 - h.1| ≤ D) (h2 : |g.2 - h.2| ≤ D) :
    ‖toC g - toC h‖ ≤ 2 * D := by
  have h3 : toC g - toC h = toC (g.1 - h.1, g.2 - h.2) := by
    simp only [toC]
    push_cast
    ring
  rw [h3]
  refine (norm_toC_le _).trans ?_
  have h1' : |((g.1 - h.1 : ℤ) : ℝ)| ≤ D := by exact_mod_cast h1
  have h2' : |((g.2 - h.2 : ℤ) : ℝ)| ≤ D := by exact_mod_cast h2
  linarith

/-- What `expansionCheck` proves. -/
theorem expansion_sound (d : ArcData) (x y k2 a0 b0 a1 b1 a2 b2 : ℤ) (q : List Gauss) (Z F : ℂ)
    (hF : F = toC (a0, b0) + (Z - toC (x, y)) * (toC (a1, b1) + (Z - toC (x, y)) *
      (toC (a2, b2) + (Z - toC (x, y)) * val Z q)))
    (hZ : ‖Z‖ = scaleQ) (hk : ‖toC (x, y)‖ ^ 2 = k2) (hk0 : 1 ≤ k2) (hr : 3 ≤ d.r)
    (hd : ‖Z - toC (x, y)‖ ≤ d.r - 1) (hc : (d.r - 1) * (d.r - 1) * (scaleQ * scaleQ) ≤ k2 * (d.r * d.r))
    (h : expansionCheck d x y k2 a0 b0 a1 b1 a2 b2 q = true) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ ‖F / unitD - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti))‖ ≤ d.e - 1 := by
  simp only [expansionCheck, force_eq, Bool.and_eq_true, ile_iff, iabs_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hr' : (3 : ℝ) ≤ d.r := by exact_mod_cast hr
  have hk0' : (1 : ℝ) ≤ k2 := by exact_mod_cast hk0
  have hQ := scaleQ_pos
  have hD := unitD_pos
  have hc' : ((d.r : ℝ) - 1) ^ 2 * (scaleQ : ℝ) ^ 2 ≤ k2 * (d.r : ℝ) ^ 2 := by
    have : (((d.r - 1) * (d.r - 1) * (scaleQ * scaleQ) : ℤ) : ℝ) ≤ ((k2 * (d.r * d.r) : ℤ) : ℝ) := by exact_mod_cast hc
    push_cast at this
    nlinarith
  obtain ⟨σ, hσ, hstep⟩ := tangent_step (toC (a1, b1)) Z (toC (x, y)) scaleQ k2 d.r hZ hk (by linarith) (by linarith)
    hQ hd hc'
  refine ⟨σ, hσ, ?_⟩
  set Δ : ℂ := Z - toC (x, y) with hΔ
  have hT : I * toC (a1, b1) * toC (x, y) = toC (-(a1 * y + b1 * x), a1 * x - b1 * y) := by
    simp only [toC]
    push_cast
    linear_combination ((a1 : ℂ) * y + (b1 : ℂ) * x + (b1 : ℂ) * y * I) * I_sq
  rw [hT] at hstep
  set p : Gauss := (-(a1 * y + b1 * x), a1 * x - b1 * y) with hp
  have hΔr : ‖Δ‖ ≤ d.r := by linarith
  -- the three rounding errors
  have e1 : ‖toC (a0, b0) - unitD * toC (d.vr, d.vi)‖ ≤ 2 * unitD := by
    have := norm_toC_sub_le (a0, b0) (unitD * d.vr, unitD * d.vi) unitD
      (by
        show |a0 - unitD * d.vr| ≤ _
        rw [mul_comm unitD]
        exact h1)
      (by
        show |b0 - unitD * d.vi| ≤ _
        rw [mul_comm unitD]
        exact h2)
    rwa [toC_smul unitD (d.vr, d.vi)] at this
  have e2 : ‖(d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti)‖ ≤ 2 * (scaleQ * unitD) := by
    have := norm_toC_sub_le (d.r * p.1, d.r * p.2) (scaleQ * unitD * d.tr, scaleQ * unitD * d.ti) (scaleQ * unitD)
      (by
        show |d.r * p.1 - scaleQ * unitD * d.tr| ≤ _
        rw [mul_comm d.r, mul_comm _ d.tr]
        exact h3)
      (by
        show |d.r * p.2 - scaleQ * unitD * d.ti| ≤ _
        rw [mul_comm d.r, mul_comm _ d.ti]
        exact h4)
    rw [toC_smul d.r p, toC_smul (scaleQ * unitD) (d.tr, d.ti)] at this
    exact_mod_cast this
  -- the error of the expansion
  have h5' : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (|(scaleQ : ℝ) ^ 2 - k2| + (d.r : ℝ) ^ 2) +
      2 * k2 * ((|(a2 : ℝ)| + |(b2 : ℝ)|) * (d.r : ℝ) ^ 2 + tail q 0 * (d.r : ℝ) ^ 3) ≤
      2 * k2 * ((d.e - 5) * unitD) := by
    have : (((|p.1| + |p.2|) * (|scaleQ * scaleQ - k2| + d.r * d.r) +
          2 * k2 * ((|a2| + |b2|) * (d.r * d.r) + tail q 0 * (d.r * d.r * d.r)) : ℤ) : ℝ) ≤
        ((2 * k2 * ((d.e - 5) * unitD) : ℤ) : ℝ) := by exact_mod_cast h5
    push_cast at this
    rw [pow_two, pow_two, show (d.r : ℝ) ^ 3 = d.r * d.r * d.r by ring]
    exact this
  have hq : ‖val Z q‖ ≤ tail q 0 := by
    have := norm_val_le_tail Z hZ q 0
    simpa using this
  have e3 : ‖Δ ^ 2 * toC (a2, b2)‖ ≤ (|(a2 : ℝ)| + |(b2 : ℝ)|) * (d.r : ℝ) ^ 2 := by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul (norm_toC_le (a2, b2)) (pow_le_pow_left₀ (norm_nonneg _) hΔr 2) (by positivity) (by positivity)
  have e4 : ‖Δ ^ 3 * val Z q‖ ≤ tail q 0 * (d.r : ℝ) ^ 3 := by
    rw [norm_mul, norm_pow, mul_comm]
    exact mul_le_mul hq (pow_le_pow_left₀ (norm_nonneg _) hΔr 3) (by positivity) ((norm_nonneg _).trans hq)
  have e5 : ‖toC p‖ * (|(scaleQ : ℝ) ^ 2 - k2| + (d.r : ℝ) ^ 2) / (2 * k2) ≤
      (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (|(scaleQ : ℝ) ^ 2 - k2| + (d.r : ℝ) ^ 2) / (2 * k2) := by
    gcongr
    exact norm_toC_le p
  have hk2 : (0 : ℝ) < 2 * k2 := by linarith
  have e6 : (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (|(scaleQ : ℝ) ^ 2 - k2| + (d.r : ℝ) ^ 2) / (2 * k2) +
      ((|(a2 : ℝ)| + |(b2 : ℝ)|) * (d.r : ℝ) ^ 2 + tail q 0 * (d.r : ℝ) ^ 3) ≤ (d.e - 5) * unitD := by
    rw [div_add' _ _ _ hk2.ne', div_le_iff₀ hk2]
    linarith
  have hQ0 : (scaleQ : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hD0 : (unitD : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  -- the difference as a sum of five small terms
  have hsum : F / unitD - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti)) =
      ((toC (a0, b0) - unitD * toC (d.vr, d.vi)) +
        (σ / scaleQ) * ((d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti)) +
        (toC (a1, b1) * Δ - ((σ * (d.r / scaleQ) : ℝ) : ℂ) * toC p) + Δ ^ 2 * toC (a2, b2) +
        Δ ^ 3 * val Z q) / unitD := by
    rw [hF]
    push_cast
    field_simp
    ring
  rw [hsum, norm_div, div_le_iff₀ (by simpa using hD.ne')]
  have hDn : ‖(unitD : ℂ)‖ = unitD := by
    rw [norm_intCast, abs_of_pos hD]
  rw [hDn]
  have e7 : ‖((σ : ℂ) / scaleQ) * ((d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti))‖ ≤ 2 * unitD := by
    rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, norm_intCast, abs_of_pos hQ]
    calc |σ| / scaleQ * _ ≤ 1 / scaleQ * (2 * (scaleQ * unitD)) := by gcongr
      _ = 2 * unitD := by field_simp
  refine (norm_add_le _ _).trans ?_
  have g1 := norm_add_le ((toC (a0, b0) - unitD * toC (d.vr, d.vi)) +
        (σ / scaleQ) * ((d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti)) +
        (toC (a1, b1) * Δ - ((σ * (d.r / scaleQ) : ℝ) : ℂ) * toC p)) (Δ ^ 2 * toC (a2, b2))
  have g2 := norm_add_le ((toC (a0, b0) - unitD * toC (d.vr, d.vi)) +
        (σ / scaleQ) * ((d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti)))
        (toC (a1, b1) * Δ - ((σ * (d.r / scaleQ) : ℝ) : ℂ) * toC p)
  have g3 := norm_add_le (toC (a0, b0) - unitD * toC (d.vr, d.vi))
        ((σ / scaleQ) * ((d.r : ℂ) * toC p - ((scaleQ * unitD : ℤ) : ℂ) * toC (d.tr, d.ti)))
  linarith

theorem signed_eq (s : Bool) (a : ℤ) : ((signed s a : ℤ) : ℝ) = sgn s * a := by
  cases s <;> simp [signed, sgn]

/-- A floor quotient, with the sign of the half circle, is within `1`. -/
theorem floor_close (s : Bool) (a den : ℤ) (hden : 0 < den) :
    |sgn s * ((a : ℝ) / den) - ((signed s (a / den) : ℤ) : ℝ)| ≤ 1 := by
  rw [signed_eq, ← mul_sub, abs_mul, abs_sgn, one_mul]
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 : 0 ≤ a % den := Int.emod_nonneg a hden.ne'
  have h2 : a % den < den := Int.emod_lt_of_pos a hden
  have h3 : a % den = a - den * (a / den) := Int.emod_def a den
  have h4 : (a : ℝ) / den - ((a / den : ℤ) : ℝ) = ((a % den : ℤ) : ℝ) / den := by
    rw [h3]
    push_cast
    field_simp
  rw [h4, abs_of_nonneg (div_nonneg (by exact_mod_cast h1) hden'.le), div_le_one hden']
  exact_mod_cast h2.le

/-- The data that pass `arcCheck` are valid on the arc. -/
theorem arcCheck_sound (cs : List Gauss) (s : Bool) (m : ℤ) (l : ℕ) (d : ArcData)
    (h : arcCheck cs s m l d = true) (z : ℂ) (hz : z ∈ Arc s m l) :
    ∃ σ : ℝ, |σ| ≤ 1 ∧ ‖val (scaleQ * z) cs / unitD - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti))‖ ≤ d.e - 1 := by
  obtain ⟨t, ht, rfl⟩ := hz
  simp only [arcCheck, force_eq, Bool.and_eq_true, ile_iff, iabs_eq] at h
  set w : ℤ := Int.ofNat (4 ^ l) with hw
  set den : ℤ := w + m * m with hden
  set x : ℤ := signed s (scaleQ * (w - m * m) / den) with hx
  set y : ℤ := signed s (scaleQ * (2 * m * Int.ofNat (2 ^ l)) / den) with hy
  obtain ⟨⟨⟨⟨⟨hlo, hr⟩, hk⟩, hrad⟩, hkr⟩, hcs⟩ := h
  have hwR : (w : ℝ) = (2 ^ l) ^ 2 := by
    rw [hw]
    simp only [Int.ofNat_eq_natCast]
    push_cast
    rw [← pow_mul, mul_comm l 2, pow_mul]
    norm_num
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  have hw0 : (0 : ℝ) < w := by rw [hwR]; positivity
  have hdenR : (den : ℝ) = (2 ^ l) ^ 2 + (m : ℝ) ^ 2 := by
    rw [hden]
    push_cast
    rw [hwR]
    ring
  have hden0 : (0 : ℝ) < den := by rw [hdenR]; positivity
  have hden0' : 0 < den := by exact_mod_cast hden0
  set u : ℝ := (m : ℝ) / 2 ^ l with hu
  have hQ := scaleQ_pos
  have hu2 : 1 + u ^ 2 = den / w := by
    rw [hu, hdenR, hwR]
    field_simp
  -- the centre
  have hcx : |scaleQ * (circlePoint s u).re - x| ≤ 1 := by
    have h1 := floor_close s (scaleQ * (w - m * m)) den hden0'
    have h2 : (scaleQ : ℝ) * (circlePoint s u).re = sgn s * (((scaleQ * (w - m * m) : ℤ) : ℝ) / den) := by
      rw [circlePoint_re, hu]
      push_cast
      rw [hdenR, hwR]
      field_simp
    rwa [h2]
  have hcy : |scaleQ * (circlePoint s u).im - y| ≤ 1 := by
    have h1 := floor_close s (scaleQ * (2 * m * Int.ofNat (2 ^ l))) den hden0'
    have h2 : (scaleQ : ℝ) * (circlePoint s u).im =
        sgn s * (((scaleQ * (2 * m * Int.ofNat (2 ^ l)) : ℤ) : ℝ) / den) := by
      rw [circlePoint_im, hu]
      simp only [Int.ofNat_eq_natCast]
      push_cast
      rw [hdenR]
      field_simp
    rwa [h2]
  have hcentre : ‖(scaleQ : ℂ) * circlePoint s u - toC (x, y)‖ ≤ 2 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : ((scaleQ : ℂ) * circlePoint s u - toC (x, y)).re = scaleQ * (circlePoint s u).re - x := by
      rw [sub_re, toC_re, ← ofReal_intCast, re_ofReal_mul]
    have h2 : ((scaleQ : ℂ) * circlePoint s u - toC (x, y)).im = scaleQ * (circlePoint s u).im - y := by
      rw [sub_im, toC_im, ← ofReal_intCast, im_ofReal_mul]
    rw [h1, h2]
    linarith
  -- the radius
  have hrR : (3 : ℝ) ≤ d.r := by exact_mod_cast hr
  have hchord : scaleQ * ‖circlePoint s t - circlePoint s u‖ ≤ d.r - 3 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    have h1 := chord_sq s t u
    have htu : (t - u) ^ 2 * w ≤ 1 := by
      have h2 : (t - u) ^ 2 * w = (2 ^ l * t - m) ^ 2 := by
        rw [hu, hwR]
        field_simp
      rw [h2, sq_le_one_iff_abs_le_one]
      exact ht
    have hlow : (w : ℝ) + ((|m| - 1 : ℤ) : ℝ) * ((|m| - 1 : ℤ) : ℝ) ≤ (1 + t ^ 2) * w := by
      have h2 : (((|m| - 1 : ℤ) : ℝ)) ≤ |2 ^ l * t| := by
        push_cast
        have h3 := abs_sub_abs_le_abs_sub (m : ℝ) (2 ^ l * t)
        rw [abs_sub_comm] at h3
        linarith
      have h3 : (0 : ℝ) ≤ ((|m| - 1 : ℤ) : ℝ) := by exact_mod_cast hlo
      have h4 : (((|m| - 1 : ℤ) : ℝ)) ^ 2 ≤ (2 ^ l * t) ^ 2 := by
        rw [← sq_abs (2 ^ l * t)]
        exact pow_le_pow_left₀ h3 h2 2
      rw [hwR]
      nlinarith
    have hradR : 4 * ((scaleQ : ℝ) * scaleQ) * w ≤ ((d.r : ℝ) - 3) * (d.r - 3) *
        (den * (w + ((|m| - 1 : ℤ) : ℝ) * ((|m| - 1 : ℤ) : ℝ))) := by exact_mod_cast hrad
    set c : ℝ := ‖circlePoint s t - circlePoint s u‖ with hc
    have hpos : 0 < (1 + t ^ 2) * w * (den : ℝ) := by positivity
    have h5 : c ^ 2 * ((1 + t ^ 2) * w * den) ≤ 4 * w := by
      have h6 : c ^ 2 * ((1 + t ^ 2) * w * den) = 4 * ((t - u) ^ 2 * w) * w := by
        have h7 : (den : ℝ) = (1 + u ^ 2) * w := by rw [hu2]; field_simp
        rw [h7]
        linear_combination w ^ 2 * h1
      rw [h6]
      nlinarith
    have h8 : (scaleQ * c) ^ 2 * ((1 + t ^ 2) * w * den) ≤ (d.r - 3) ^ 2 * ((1 + t ^ 2) * w * den) := by
      calc (scaleQ * c) ^ 2 * ((1 + t ^ 2) * w * den) =
            (scaleQ : ℝ) ^ 2 * (c ^ 2 * ((1 + t ^ 2) * w * den)) := by ring
        _ ≤ (scaleQ : ℝ) ^ 2 * (4 * w) := by gcongr
        _ = 4 * ((scaleQ : ℝ) * scaleQ) * w := by ring
        _ ≤ _ := hradR
        _ ≤ ((d.r : ℝ) - 3) * (d.r - 3) * (den * ((1 + t ^ 2) * w)) := by
          have : (0 : ℝ) ≤ ((d.r : ℝ) - 3) * (d.r - 3) := mul_self_nonneg _
          gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h8 hpos
  have hdist : ‖(scaleQ : ℂ) * circlePoint s t - toC (x, y)‖ ≤ d.r - 1 := by
    have h1 : (scaleQ : ℂ) * circlePoint s t - toC (x, y) = scaleQ * (circlePoint s t - circlePoint s u) +
        (scaleQ * circlePoint s u - toC (x, y)) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_intCast, abs_of_pos hQ]
    linarith
  have hZ : ‖(scaleQ : ℂ) * circlePoint s t‖ = scaleQ := by
    rw [norm_mul, norm_circlePoint, mul_one, norm_intCast, abs_of_pos hQ]
  have hk2 : ‖toC (x, y)‖ ^ 2 = ((x * x + y * y : ℤ) : ℝ) := by
    rw [norm_sq_eq, toC_re, toC_im]
    push_cast
    ring
  -- three divisions
  rcases cs with _ | ⟨c, cs⟩
  · simp at hcs
  simp only [divide_eq] at hcs
  rcases h1 : quo x y cs c.1 c.2 with _ | ⟨c1, q1⟩
  · rw [h1] at hcs
    simp at hcs
  rw [h1] at hcs
  dsimp only at hcs
  rcases h2 : quo x y q1 c1.1 c1.2 with _ | ⟨c2, q2⟩
  · rw [h2] at hcs
    simp at hcs
  rw [h2] at hcs
  dsimp only at hcs
  refine expansion_sound d x y _ _ _ _ _ _ _ _ _ _ ?_ hZ hk2 hk hr hdist hkr hcs
  have v0 := val_divide (scaleQ * circlePoint s t) x y cs c.1 c.2
  have v1 := val_divide (scaleQ * circlePoint s t) x y q1 c1.1 c1.2
  have v2 := val_divide (scaleQ * circlePoint s t) x y q2 c2.1 c2.2
  simp only [Prod.mk.eta] at v0 v1 v2 ⊢
  rw [h1] at v0
  rw [h2] at v1
  rw [v0, v1, v2]
  ring

end Smale.Curve
