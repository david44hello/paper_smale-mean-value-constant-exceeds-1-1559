/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Curve.Arc
public import Smale.Curve.Coefficients
public import Smale.Proofs.DataPoly
public import Smale.Proofs.Dieudonne

/-!
# The Dieudonné polynomial `P₀` has no zero in the closed unit disk

`P₀(w)` is a polynomial of degree `8` in `v = w²`. Its product with a second polynomial, an approximate inverse, is
close to a constant. So it has no zero with `|v| ≤ 1`. Lean's kernel checks the product.
-/

@[expose] public section

namespace Smale.Curve

open Complex Polynomial Finset

/-- The coefficients `(-1)^j h_(2j+1)`, `j = 0, …, 8`, of `P₀` as a polynomial in `w²`, times `2^64` and rounded. -/
def coeffP : List Gauss :=
  [(840159866580550222753, -5135273144927926365892), (456718961761253606340, 11009222512170904232613),
  (1334572611824954955746, -13791282006687000655900), (-3136648786189771891102, 12770373348542943843200),
  (3795264742014487011624, -8864490604586456341180), (-2680141941965809204276, 4415471273834634801120),
  (1078379031738929882444, -1531702591857340697774), (-136092538490513771402, 146125524789238105208),
  (17402409113316328814, 19748132114235380798)]

/-- An approximate inverse of `coeffP`: the product is close to the constant `2^94`. -/
def inverseP : List Gauss :=
  [(614586, 3756507), (2883132, 7527007), (6912560, 4501182), (8088490, -3535020), (2439862, -9041432),
  (-5832512, -7412031), (-9275535, -208316), (-5832637, 6635110), (969861, 8054785), (6259037, 3961680),
  (6819138, -2035796), (2780519, -6029894), (-2676472, -5724993), (-5755932, -1567142), (-4582159, 3281880),
  (-324379, 5295841), (3695386, 3350365), (4607229, -704192), (2164418, -3749534), (-1448813, -3773044),
  (-3573321, -1162163), (-2949019, 1909822), (-355383, 3263588), (2167184, 2185102), (2870719, -289195),
  (1480085, -2269636), (-785461, -2419070), (-2230369, -847054), (-1931079, 1131547), (-307922, 2074470),
  (1333491, 1444807), (1838115, -122953), (992496, -1413653), (-446545, -1556570), (-1399355, -591248),
  (-1256397, 672842), (-249003, 1313983), (812783, 956241), (1177119, -30296), (671307, -877453),
  (-245304, -1006893), (-879596, -413963), (-820222, 398229), (-192468, 833297), (494814, 631381), (752381, 10791),
  (451171, -542827), (-130442, -649161), (-550740, -287246), (-534148, 232825), (-144711, 527100),
  (299535, 416145), (480235, 26485), (302229, -334955), (-66468, -417935), (-344229, -197686), (-347088, 134816),
  (-106063, 332782), (180438, 273468), (305923, 29389), (201674, -206004), (-31572, -268577)]

/-! ### Polynomials with Gaussian coefficients from the constant term -/

/-- The sum of two coefficient lists. -/
def gaussAdd : List Gauss → List Gauss → List Gauss
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a.1 + b.1, a.2 + b.2) :: gaussAdd as bs

/-- The product of a coefficient list with a constant. -/
def gaussScale (c : Gauss) : List Gauss → List Gauss
  | [] => []
  | a :: as => (c.1 * a.1 - c.2 * a.2, c.1 * a.2 + c.2 * a.1) :: gaussScale c as

/-- The product of two coefficient lists. -/
def gaussMul : List Gauss → List Gauss → List Gauss
  | [], _ => []
  | a :: as, b => gaussAdd (gaussScale a b) ((0, 0) :: gaussMul as b)

/-- The sum of `|re| + |im|` over the coefficients. -/
def size : List Gauss → Int
  | [] => 0
  | a :: as => iabs a.1 + iabs a.2 + size as

/-- The product of `p` and `q` is close to the constant `M`. -/
def inverseCheck (p q : List Gauss) (M : Int) : Bool :=
  match gaussMul p q with
  | [] => false
  | c :: cs => ile (iabs (c.1 - M) + iabs c.2 + size cs + 18 * size q + 1) M

/-- The value at `v`, with the coefficients from the constant term. -/
noncomputable def value (v : ℂ) : List Gauss → ℂ
  | [] => 0
  | c :: cs => toC c + v * value v cs

theorem value_add (v : ℂ) : ∀ a b : List Gauss, value v (gaussAdd a b) = value v a + value v b
  | [], b => by simp [gaussAdd, value]
  | a :: as, [] => by simp [gaussAdd, value]
  | a :: as, b :: bs => by
    simp only [gaussAdd, value, value_add v as bs, toC]
    push_cast
    ring

theorem value_scale (v : ℂ) (c : Gauss) : ∀ a : List Gauss, value v (gaussScale c a) = toC c * value v a
  | [] => by simp [gaussScale, value]
  | a :: as => by
    simp only [gaussScale, value, value_scale v c as, toC]
    push_cast
    linear_combination (-(c.2 : ℂ) * a.2) * I_sq

theorem value_mul (v : ℂ) (b : List Gauss) : ∀ a : List Gauss, value v (gaussMul a b) = value v a * value v b
  | [] => by simp [gaussMul, value]
  | a :: as => by
    simp only [gaussMul, value_add, value_scale, value, value_mul v b as, toC]
    push_cast
    ring

theorem size_nonneg : ∀ a : List Gauss, 0 ≤ size a
  | [] => le_rfl
  | a :: as => by
    have := size_nonneg as
    simp only [size, iabs_eq]
    positivity

theorem norm_value_le {v : ℂ} (hv : ‖v‖ ≤ 1) : ∀ a : List Gauss, ‖value v a‖ ≤ size a
  | [] => by simp [value, size]
  | a :: as => by
    have ih := norm_value_le hv as
    simp only [value, size, iabs_eq]
    push_cast
    calc ‖toC a + v * value v as‖ ≤ ‖toC a‖ + ‖v‖ * ‖value v as‖ := by
          rw [← norm_mul]
          exact norm_add_le _ _
      _ ≤ (|(a.1 : ℝ)| + |(a.2 : ℝ)|) + 1 * size as := by
          gcongr
          exact norm_toC_le a
      _ = _ := by ring

/-- A polynomial whose coefficients are close to a list has a value close to that of the list. -/
theorem norm_sum_sub_value_le {v : ℂ} (hv : ‖v‖ ≤ 1) (ε : ℝ) : ∀ (L : List Gauss) (f : ℕ → ℂ),
    (∀ i < L.length, ‖f i - toC (L.getD i (0, 0))‖ ≤ ε) →
    ‖∑ i ∈ range L.length, f i * v ^ i - value v L‖ ≤ L.length * ε
  | [], f, _ => by simp [value]
  | c :: cs, f, h => by
    have h0 := h 0 (by simp)
    have ih := norm_sum_sub_value_le hv ε cs (fun i => f (i + 1)) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa using this
    simp only [List.length_cons, value]
    have hsum : ∑ i ∈ range (cs.length + 1), f i * v ^ i - (toC c + v * value v cs) =
        v * (∑ i ∈ range cs.length, f (i + 1) * v ^ i - value v cs) + (f 0 - toC c) := by
      rw [sum_range_succ', mul_sub, mul_sum]
      have : ∀ i, f (i + 1) * v ^ (i + 1) = v * (f (i + 1) * v ^ i) := fun i => by ring
      simp only [this]
      ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 : ‖v‖ * ‖∑ i ∈ range cs.length, f (i + 1) * v ^ i - value v cs‖ ≤ 1 * (cs.length * ε) := by gcongr
    have h2 : ‖f 0 - toC c‖ ≤ ε := by simpa using h0
    push_cast
    linarith

/-- Close to a list with an approximate inverse, a polynomial has no zero in the closed disk. -/
theorem no_zero_of_inverse {p q : List Gauss} {M : ℤ} (h : inverseCheck p q M = true) {v : ℂ} (hv : ‖v‖ ≤ 1)
    (hp : ‖value v p‖ ≤ 18) : False := by
  unfold inverseCheck at h
  rcases hpq : gaussMul p q with _ | ⟨c, cs⟩
  · rw [hpq] at h
    simp at h
  · rw [hpq] at h
    simp only [ile_iff, iabs_eq] at h
    have h1 : value v p * value v q = toC c + v * value v cs := by
      rw [← value_mul, hpq, value]
    have h2 : (M : ℂ) = value v p * value v q - toC (c.1 - M, c.2) - v * value v cs := by
      rw [h1]
      simp only [toC]
      push_cast
      ring
    have h3 : ‖(M : ℂ)‖ ≤ 18 * size q + (|((c.1 - M : ℤ) : ℝ)| + |(c.2 : ℝ)|) + size cs := by
      rw [h2]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul]
        exact mul_le_mul hp (norm_value_le hv q) (norm_nonneg _) (by norm_num)
      · exact norm_toC_le (c.1 - M, c.2)
      · rw [norm_mul]
        calc ‖v‖ * ‖value v cs‖ ≤ 1 * size cs := by
              gcongr
              exact norm_value_le hv cs
          _ = _ := one_mul _
    have h4 : (M : ℝ) ≤ ‖(M : ℂ)‖ := by
      rw [norm_intCast]
      exact le_abs_self _
    have h5 : ((|c.1 - M| + |c.2| + size cs + 18 * size q + 1 : ℤ) : ℝ) ≤ M := by exact_mod_cast h
    push_cast at h3 h5
    linarith

/-! ### The rounded coefficients of `H` -/

/-- `coeffH` holds the exact coefficients of `2^64 H`, each part rounded to an integer. -/
def roundingCheck : Bool :=
  (List.range 18).all fun l =>
    let g := Exact.hGQ.getD (l + 1) Exact.GQ.zero
    let e := coeffH.getD (17 - l) (0, 0)
    decide (|g.re * 2 ^ 64 - (e.1 : ℚ)| ≤ 1) && decide (|g.im * 2 ^ 64 - (e.2 : ℚ)| ≤ 1)

theorem rounding_ok : roundingCheck = true := by decide +kernel

theorem coeff_close (l : ℕ) (hl : l < 18) :
    ‖(2 ^ 64 : ℂ) * Hdata.coeff (l + 1) - toC (coeffH.getD (17 - l) (0, 0))‖ ≤ 2 := by
  have h := rounding_ok
  simp only [roundingCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hre, him⟩ := h l hl
  rw [Exact.Hdata_eq, Exact.coeff_toPoly]
  set g := Exact.hGQ.getD (l + 1) Exact.GQ.zero with hg
  set e := coeffH.getD (17 - l) (0, 0) with he
  have hreR : |(g.re : ℝ) * 2 ^ 64 - (e.1 : ℝ)| ≤ 1 := by exact_mod_cast hre
  have himR : |(g.im : ℝ) * 2 ^ 64 - (e.2 : ℝ)| ≤ 1 := by exact_mod_cast him
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h64 : (2 ^ 64 : ℂ) = (((2 : ℝ) ^ 64 : ℝ) : ℂ) := by push_cast; rfl
  have h1 : ((2 ^ 64 : ℂ) * g.toC - toC e).re = (g.re : ℝ) * 2 ^ 64 - (e.1 : ℝ) := by
    rw [Complex.sub_re, toC_re, h64, Complex.re_ofReal_mul, Exact.GQ.toC_re]
    ring
  have h2 : ((2 ^ 64 : ℂ) * g.toC - toC e).im = (g.im : ℝ) * 2 ^ 64 - (e.2 : ℝ) := by
    rw [Complex.sub_im, toC_im, h64, Complex.im_ofReal_mul, Exact.GQ.toC_im]
    ring
  rw [h1, h2]
  linarith

/-! ### `P₀` -/

theorem coeffP_eq : ∀ j < 9, coeffP.getD j (0, 0) =
    ((-1) ^ j * (coeffH.getD (17 - 2 * j) (0, 0)).1, (-1) ^ j * (coeffH.getD (17 - 2 * j) (0, 0)).2) := by
  decide +kernel

theorem inverse_ok : inverseCheck coeffP inverseP (2 ^ 94) = true := by decide +kernel

theorem sum_range_two_mul (f : ℕ → ℂ) : ∀ n : ℕ, ∑ l ∈ range (2 * n), f l = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_two_mul f n, sum_range_succ,
      add_assoc]

theorem U_zero_even (j : ℕ) : (Chebyshev.U ℝ ((2 * j : ℕ) : ℤ)).eval 0 = (-1) ^ j := by
  rw [Chebyshev.U_eval_zero_of_even ℝ ⟨(j : ℤ), by push_cast; ring⟩]
  have h : (((2 * j : ℕ) : ℤ) / 2) = (j : ℤ) := by
    push_cast
    omega
  rw [h, Int.cast_negOnePow_natCast]

theorem U_zero_odd (j : ℕ) : (Chebyshev.U ℝ ((2 * j + 1 : ℕ) : ℤ)).eval 0 = 0 :=
  Chebyshev.U_eval_zero_of_odd ℝ ⟨(j : ℤ), by push_cast; ring⟩

/-- `P₀` has no zero in the closed unit disk. -/
theorem center_no_zero (w : ℂ) (hw : ‖w‖ ≤ 1) : (dieudonne Hdata 18 0).eval w ≠ 0 := by
  intro h0
  have hsum : (dieudonne Hdata 18 0).eval w =
      ∑ j ∈ range 9, (Hdata.coeff (2 * j + 1) * (-1) ^ j) * (w ^ 2) ^ j := by
    rw [eval_dieudonne, show 18 = 2 * 9 from rfl, sum_range_two_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [U_zero_even, U_zero_odd]
    push_cast
    rw [pow_mul]
    ring
  have hv : ‖w ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hw
  have hclose := norm_sum_sub_value_le hv 2 coeffP
    (fun j => (2 ^ 64 : ℂ) * (Hdata.coeff (2 * j + 1) * (-1) ^ j)) fun j hj => by
      have hj9 : j < 9 := hj
      have h1 := coeff_close (2 * j) (by omega)
      rw [coeffP_eq j hj9]
      have h2 : toC ((-1) ^ j * (coeffH.getD (17 - 2 * j) (0, 0)).1, (-1) ^ j * (coeffH.getD (17 - 2 * j) (0, 0)).2) =
          (-1) ^ j * toC (coeffH.getD (17 - 2 * j) (0, 0)) := by
        simp only [toC]
        push_cast
        ring
      rw [h2, show (2 ^ 64 : ℂ) * (Hdata.coeff (2 * j + 1) * (-1) ^ j) -
          (-1) ^ j * toC (coeffH.getD (17 - 2 * j) (0, 0)) =
          (-1) ^ j * ((2 ^ 64 : ℂ) * Hdata.coeff (2 * j + 1) - toC (coeffH.getD (17 - 2 * j) (0, 0))) by ring,
        norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact h1
  have hlen : coeffP.length = 9 := rfl
  have hzero : ∑ j ∈ range coeffP.length, (2 ^ 64 : ℂ) * (Hdata.coeff (2 * j + 1) * (-1) ^ j) * (w ^ 2) ^ j = 0 := by
    rw [hlen]
    simp only [mul_assoc (2 ^ 64 : ℂ)]
    rw [← mul_sum, ← hsum, h0, mul_zero]
  rw [hzero, zero_sub, norm_neg, hlen] at hclose
  exact no_zero_of_inverse inverse_ok hv (hclose.trans (by norm_num))

end Smale.Curve
