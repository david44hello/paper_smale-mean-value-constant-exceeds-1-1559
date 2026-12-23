/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Curve.Tree
public import Smale.Curve.Center
public import Smale.Curve.CheckArcs
public import Smale.Curve.CheckPairs
public import Smale.Proofs.Count
public import Smale.Proofs.DataCrit
public import Smale.Proofs.DataSec5
public import Smale.Curve.Resultant

/-!
# Facts (R), (S) and (C) of Theorem 5.1

The boundary curve of `H` is simple and `H'` has no zero on the unit circle. So no Dieudonné polynomial `P_c` has a zero
on the circle. Then the number of zeros of `P_c` in the disk does not depend on `c`, and it is `0` for `c = 0`.
-/

@[expose] public section

namespace Smale.Curve

open Complex Polynomial Finset ComplexConjugate

/-! ### The scaled coefficients -/

/-- The coefficients times `f`, `f Q`, `f Q²`, …, from the top. -/
def scaleUp : List Gauss → Int → List Gauss
  | [], _ => []
  | c :: cs, f => (c.1 * f, c.2 * f) :: scaleUp cs (f * scaleQ)

/-- The coefficients of `i z p'(z)` from those of `p`, from the top. -/
def derList : List Gauss → List Gauss
  | [] => []
  | c :: cs => (-((cs.length : Int) * c.2), (cs.length : Int) * c.1) :: derList cs

theorem scaledH_eq : scaledH = scaleUp coeffH 1 := by decide +kernel
theorem scaledDer_eq : scaledDer = scaleUp (derList coeffH) 1 := by decide +kernel

theorem length_derList : ∀ L : List Gauss, (derList L).length = L.length
  | [] => rfl
  | c :: cs => by simp [derList, length_derList cs]

theorem length_scaleUp : ∀ (L : List Gauss) (f : ℤ), (scaleUp L f).length = L.length
  | [], _ => rfl
  | c :: cs, f => by simp [scaleUp, length_scaleUp cs]

theorem val_scaleUp (z : ℂ) : ∀ (L : List Gauss) (f : ℤ),
    (scaleQ : ℂ) * val (scaleQ * z) (scaleUp L f) = f * (scaleQ : ℂ) ^ L.length * val z L
  | [], f => by simp [scaleUp, val]
  | c :: cs, f => by
    have ih := val_scaleUp z cs (f * scaleQ)
    simp only [scaleUp, val, length_scaleUp, List.length_cons, mul_add]
    rw [ih]
    simp only [toC]
    push_cast
    rw [mul_pow, pow_succ]
    ring

theorem toC_derList : ∀ (L : List Gauss) (j : ℕ), j < L.length →
    toC ((derList L).getD j (0, 0)) = I * ((L.length - 1 - j : ℕ) : ℂ) * toC (L.getD j (0, 0))
  | [], j, h => by simp at h
  | c :: cs, 0, _ => by
    simp only [derList, List.getD_cons_zero, List.length_cons, toC]
    push_cast
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    linear_combination (-((cs.length : ℕ) : ℂ) * c.2) * I_sq
  | c :: cs, j + 1, h => by
    simp only [derList, List.getD_cons_succ, List.length_cons]
    rw [toC_derList cs j (by simpa using h)]
    congr 3
    omega

/-- A polynomial whose coefficients are close to a list from the top has a value close to that of the list. -/
theorem norm_sum_sub_val_le {z : ℂ} (hz : ‖z‖ ≤ 1) (ε : ℝ) (f : ℕ → ℂ) : ∀ (L : List Gauss),
    (∀ i < L.length, ‖f i - toC (L.getD (L.length - 1 - i) (0, 0))‖ ≤ ε) →
    ‖∑ i ∈ range L.length, f i * z ^ i - val z L‖ ≤ L.length * ε
  | [], _ => by simp [val]
  | c :: cs, h => by
    have h0 := h cs.length (by simp)
    have ih := norm_sum_sub_val_le hz ε f cs fun i hi => by
      have := h i (by simp only [List.length_cons]; omega)
      rw [show (c :: cs).length - 1 - i = (cs.length - 1 - i) + 1 by simp only [List.length_cons]; omega,
        List.getD_cons_succ] at this
      exact this
    simp only [List.length_cons, val, sum_range_succ]
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero] at h0
    have hsum : ∑ i ∈ range cs.length, f i * z ^ i + f cs.length * z ^ cs.length - (toC c * z ^ cs.length + val z cs) =
        (∑ i ∈ range cs.length, f i * z ^ i - val z cs) + (f cs.length - toC c) * z ^ cs.length := by ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(f cs.length - toC c) * z ^ cs.length‖ ≤ ε := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans h0
    push_cast
    linarith

/-! ### The curve -/

/-- The curve, moved and scaled. -/
noncomputable def curve (z : ℂ) : ℂ := 2 ^ 32 * (Hdata.eval z - Hdata.coeff 0)

/-- The derivative of the curve along the circle, scaled. -/
noncomputable def curveDer (z : ℂ) : ℂ := 2 ^ 32 * (I * (z * Hdata.derivative.eval z))

theorem isDerivative : IsDerivative curve curveDer := by
  intro s t
  have h1 := ((Hdata.hasDerivAt (circlePoint s t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
    (hasDerivAt_circlePoint s t)
  have h2 := (h1.sub_const (Hdata.coeff 0)).const_mul (2 ^ 32 : ℂ)
  refine h2.congr_deriv ?_
  simp only [curveDer, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

theorem Hdata_degree : Hdata.natDegree < 19 := by
  rw [Exact.sec5_Q_proved.2.2.2.2.2.2.2.2.2]
  norm_num

theorem curve_sum (z : ℂ) : (2 ^ 32 : ℂ) * curve z =
    ∑ i ∈ range coeffH.length, (if i = 0 then 0 else (2 ^ 64 : ℂ) * Hdata.coeff i) * z ^ i := by
  rw [show coeffH.length = 18 + 1 from rfl, sum_range_succ', curve, eval_eq_sum_range' Hdata_degree, sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, add_zero, pow_zero, mul_one, add_sub_cancel_right, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem curveDer_sum (z : ℂ) : (2 ^ 32 : ℂ) * curveDer z =
    ∑ i ∈ range (derList coeffH).length, (I * (i : ℂ) * ((2 ^ 64 : ℂ) * Hdata.coeff i)) * z ^ i := by
  have hd : Hdata.derivative.natDegree < 18 := by
    have h1 := natDegree_derivative_le Hdata
    have h2 := Hdata_degree
    omega
  rw [length_derList, show coeffH.length = 18 + 1 from rfl, sum_range_succ', curveDer, eval_eq_sum_range' hd]
  simp only [coeff_derivative, Nat.cast_zero, mul_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem coeffH_zero : coeffH.getD 18 (0, 0) = (0, 0) := rfl

theorem curve_close (z : ℂ) (hz : ‖z‖ = 1) : ‖curve z - val (scaleQ * z) scaledH / unitD‖ ≤ 1 := by
  have h := norm_sum_sub_val_le hz.le 2 (fun i => if i = 0 then 0 else (2 ^ 64 : ℂ) * Hdata.coeff i) coeffH
    fun i hi => by
      have hi19 : i < 19 := hi
      rw [show coeffH.length - 1 - i = 18 - i from rfl]
      cases i with
      | zero =>
        rw [show 18 - 0 = 18 from rfl, coeffH_zero]
        simp [toC]
      | succ l =>
        have h1 := coeff_close l (by omega)
        rw [show 18 - (l + 1) = 17 - l by omega]
        simpa using h1
  rw [← curve_sum] at h
  exact close_of_scaled _ _ _ scaledH_eq rfl (h.trans (by rw [show coeffH.length = 19 from rfl]; norm_num))
where
  close_of_scaled (w : ℂ) (S L : List Gauss) (hS : S = scaleUp L 1) (hL : L.length = 19)
      (h : ‖(2 ^ 32 : ℂ) * w - val z L‖ ≤ 2 ^ 32) : ‖w - val (scaleQ * z) S / unitD‖ ≤ 1 := by
    have hQ : (scaleQ : ℂ) = 2 ^ 32 := by norm_num [scaleQ]
    have hU : (unitD : ℂ) = (2 ^ 32) ^ 19 := by
      rw [unitD_eq]
      push_cast
      rw [← pow_mul]
    have h1 := val_scaleUp z L 1
    rw [← hS, hL, hQ] at h1
    have h0 : (2 ^ 32 : ℂ) ≠ 0 := by norm_num
    have h2 : val (scaleQ * z) S / unitD = val z L / 2 ^ 32 := by
      rw [hU, hQ, div_eq_div_iff (pow_ne_zero _ h0) h0]
      push_cast at h1
      linear_combination h1
    have h3 : w - val (scaleQ * z) S / unitD = ((2 ^ 32 : ℂ) * w - val z L) / 2 ^ 32 := by
      rw [h2]
      field_simp
    rw [h3, norm_div, div_le_one (by positivity)]
    simpa using h

theorem curveDer_close (z : ℂ) (hz : ‖z‖ = 1) : ‖curveDer z - val (scaleQ * z) scaledDer / unitD‖ ≤ 1 := by
  have h := norm_sum_sub_val_le hz.le 36 (fun i => I * (i : ℂ) * ((2 ^ 64 : ℂ) * Hdata.coeff i)) (derList coeffH)
    fun i hi => by
      have hi19 : i < 19 := by
        rw [length_derList] at hi
        exact hi
      rw [toC_derList coeffH _ (by rw [length_derList]; show 18 - i < 19; omega), length_derList,
        show coeffH.length - 1 - (coeffH.length - 1 - i) = i by show 18 - (18 - i) = i; omega,
        show coeffH.length - 1 - i = 18 - i from rfl, ← mul_sub, norm_mul, norm_mul, norm_I, one_mul,
        Complex.norm_natCast]
      cases i with
      | zero => simp
      | succ l =>
        have h1 := coeff_close l (by omega)
        rw [show 18 - (l + 1) = 17 - l by omega]
        have h2 : ((l + 1 : ℕ) : ℝ) ≤ 18 := by exact_mod_cast (by omega : l + 1 ≤ 18)
        calc ((l + 1 : ℕ) : ℝ) * _ ≤ 18 * 2 := by gcongr
          _ = 36 := by norm_num
  rw [← curveDer_sum] at h
  refine curve_close.close_of_scaled z _ _ _ scaledDer_eq (length_derList _) (h.trans ?_)
  rw [length_derList, show coeffH.length = 19 from rfl]
  norm_num

theorem valid_of_close {φ : ℂ → ℂ} {cs : List Gauss}
    (hφ : ∀ z : ℂ, ‖z‖ = 1 → ‖φ z - val (scaleQ * z) cs / unitD‖ ≤ 1) (s : Bool) (m : ℤ) (l : ℕ) (d : ArcData)
    (h : arcCheck cs s m l d = true) : Valid φ d (Arc s m l) := by
  intro z hz
  obtain ⟨σ, hσ, he⟩ := arcCheck_sound cs s m l d h z hz
  have hz1 : ‖z‖ = 1 := by
    obtain ⟨t, -, rfl⟩ := hz
    exact norm_circlePoint s t
  refine ⟨σ, hσ, ?_⟩
  have h1 := norm_add_le (φ z - val (scaleQ * z) cs / unitD)
    (val (scaleQ * z) cs / unitD - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti)))
  rw [sub_add_sub_cancel] at h1
  linarith [hφ z hz1]

/-- The boundary curve of `H` is simple, and `H'` has no zero on the unit circle. -/
theorem curve_simple : (∀ z ζ : ℂ, ‖z‖ = 1 → ‖ζ‖ = 1 → curve z = curve ζ → z = ζ) ∧
    ∀ z : ℂ, ‖z‖ = 1 → curveDer z ≠ 0 := by
  have g1 := treeCheck_sound (valid_of_close curve_close false) _ _ _ arcs1_ok
  have g2 := treeCheck_sound (valid_of_close curve_close false) _ _ _ arcs2_ok
  have g3 := treeCheck_sound (valid_of_close curve_close true) _ _ _ arcs3_ok
  have g4 := treeCheck_sound (valid_of_close curve_close true) _ _ _ arcs4_ok
  have q1 := monoCheck_sound (valid_of_close curveDer_close false) _ _ _ mono1_ok
  have q2 := monoCheck_sound (valid_of_close curveDer_close false) _ _ _ mono2_ok
  have q3 := monoCheck_sound (valid_of_close curveDer_close true) _ _ _ mono3_ok
  have q4 := monoCheck_sound (valid_of_close curveDer_close true) _ _ _ mono4_ok
  have i1 := simpleOn_sound isDerivative _ _ _ _ _ g1 q1 simple1
  have i2 := simpleOn_sound isDerivative _ _ _ _ _ g2 q2 simple2
  have i3 := simpleOn_sound isDerivative _ _ _ _ _ g3 q3 simple3
  have i4 := simpleOn_sound isDerivative _ _ _ _ _ g4 q4 simple4
  have j12 := neighbours_sound isDerivative _ _ _ _ _ _ _ _ _ _ _ g1 q1 g2 q2 (by norm_num) joint12
  have j23 := neighbours_sound isDerivative _ _ _ _ _ _ _ _ _ _ _ g2 q2 g3 q3
    (by rw [circlePoint_eq, circlePoint_eq]; norm_num [sgn]) joint23
  have j34 := neighbours_sound isDerivative _ _ _ _ _ _ _ _ _ _ _ g3 q3 g4 q4 (by norm_num) joint34
  have j41 := neighbours_sound isDerivative _ _ _ _ _ _ _ _ _ _ _ g4 q4 g1 q1
    (by rw [circlePoint_eq, circlePoint_eq]; norm_num [sgn]) joint41
  have a13 := treesApart_sound _ _ _ _ _ _ _ _ _ g1 g3 apart13
  have a24 := treesApart_sound _ _ _ _ _ _ _ _ _ g2 g4 apart24
  constructor
  · intro z ζ hz hζ heq
    rcases circle_cover hz with h | h | h | h <;> rcases circle_cover hζ with h' | h' | h' | h'
    · exact i1.1 z h ζ h' heq
    · exact j12 z h ζ h' heq
    · exact absurd heq (a13 z h ζ h')
    · exact (j41 ζ h' z h heq.symm).symm
    · exact (j12 ζ h' z h heq.symm).symm
    · exact i2.1 z h ζ h' heq
    · exact j23 z h ζ h' heq
    · exact absurd heq (a24 z h ζ h')
    · exact absurd heq.symm (a13 ζ h' z h)
    · exact (j23 ζ h' z h heq.symm).symm
    · exact i3.1 z h ζ h' heq
    · exact j34 z h ζ h' heq
    · exact j41 z h ζ h' heq
    · exact absurd heq.symm (a24 ζ h' z h)
    · exact (j34 ζ h' z h heq.symm).symm
    · exact i4.1 z h ζ h' heq
  · intro z hz
    rcases circle_cover hz with h | h | h | h
    · exact i1.2 z h
    · exact i2.2 z h
    · exact i3.2 z h
    · exact i4.2 z h

/-! ### The Dieudonné polynomials -/

theorem Hdata_natDegree : Hdata.natDegree = 18 := Exact.sec5_Q_proved.2.2.2.2.2.2.2.2.2

theorem Hder_circle (w : ℂ) (hw : ‖w‖ = 1) : Hdata.derivative.eval w ≠ 0 := by
  intro h0
  apply curve_simple.2 w hw
  rw [curveDer, h0]
  simp

/-- `P_1(w) = H'(w)`. -/
theorem dieudonne_at_one (w : ℂ) : (dieudonne Hdata 18 1).eval w = Hdata.derivative.eval w := by
  rw [dieudonne_one Hdata 18 Hdata_natDegree.le]

/-- `P_{-1}(w) = H'(-w)`. -/
theorem dieudonne_at_neg_one (w : ℂ) : (dieudonne Hdata 18 (-1)).eval w = Hdata.derivative.eval (-w) := by
  rw [← dieudonne_at_one, eval_dieudonne, eval_dieudonne]
  refine sum_congr rfl fun l _ => ?_
  rw [Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast, neg_pow w l]
  push_cast
  ring

/-- No Dieudonné polynomial of `H` has a zero on the unit circle. -/
theorem dieudonne_circle (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) (w : ℂ) (hw : ‖w‖ = 1) :
    (dieudonne Hdata 18 c).eval w ≠ 0 := by
  rcases eq_or_lt_of_le hc.1 with h1 | h1
  · rw [← h1, dieudonne_at_neg_one]
    exact Hder_circle (-w) (by rwa [norm_neg])
  rcases eq_or_lt_of_le hc.2 with h2 | h2
  · rw [h2, dieudonne_at_one]
    exact Hder_circle w hw
  intro h0
  set θ : ℝ := Real.arccos c with hθ
  have hcos : Real.cos θ = c := Real.cos_arccos hc.1 hc.2
  have hsin : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact Real.arccos_pos.2 h2
    · rw [hθ, ← Real.arccos_neg_one]
      exact Real.arccos_lt_arccos le_rfl h1 hc.2
  have hid := sec4_dieudonne_identity_proved Hdata 18 Hdata_natDegree.le θ w
  rw [hcos, h0, mul_zero, sub_eq_zero] at hid
  have hexp : ∀ x : ℝ, ‖exp ((x : ℂ) * I)‖ = 1 := fun x => norm_exp_ofReal_mul_I x
  have hn1 : ‖w * exp (θ * I)‖ = 1 := by rw [norm_mul, hw, hexp, one_mul]
  have hn2 : ‖w * exp (-(θ * I))‖ = 1 := by
    have h3 : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, hw, h3, hexp, one_mul]
  have heq := curve_simple.1 _ _ hn1 hn2 (by simp only [curve]; rw [hid])
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  have h4 := mul_left_cancel₀ hw0 heq
  have h5 := congrArg im h4
  have h6 : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [h6, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg] at h5
  linarith

/-- No Dieudonné polynomial of `H` has a zero in the closed unit disk. -/
theorem dieudonne_closedDisk (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (dieudonne Hdata 18 c).eval w ≠ 0 := by
  rcases hw.lt_or_eq with hlt | heq
  · have hcirc : ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → ∀ w : ℂ, ‖w‖ = 1 →
        (dieudonne Hdata Hdata.natDegree c).eval w ≠ 0 := by
      rw [Hdata_natDegree]
      exact dieudonne_circle
    have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hcount := (count_const Hdata hcirc c hc).trans (count_const Hdata hcirc 0 hzero).symm
    have h0 : zerosInDisk (dieudonne Hdata Hdata.natDegree 0) = 0 := by
      rw [zerosInDisk_eq, Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro x hx hxlt
      have := (mem_roots'.1 hx).2
      rw [Hdata_natDegree] at this
      exact center_no_zero x hxlt.le this
    rw [h0, zerosInDisk_eq, Multiset.card_eq_zero, Multiset.filter_eq_nil] at hcount
    intro hw0
    refine hcount w ((mem_roots (ne_zero_of_circle (hcirc c hc))).2 ?_) hlt
    rw [Hdata_natDegree]
    exact hw0
  · exact dieudonne_circle c hc w heq

/-- Fact (S) of Theorem 5.1: `H'` has no zero in the closed unit disk. -/
theorem Hder_closedDisk : ∀ w ∈ closedDisk, Hdata.derivative.eval w ≠ 0 := by
  intro w hw
  rw [← dieudonne_at_one]
  exact dieudonne_closedDisk 1 ⟨by norm_num, le_rfl⟩ w (mem_closedBall_zero_iff.1 hw)

/-- Fact (R) of Theorem 5.1: the resultant of `P_c` and `P_c*` is not zero for `c ∈ [-1, 1]`. -/
theorem condR : CondRdata := by
  intro c hc
  apply res_ne_of_no_common_zero
  intro w h1 h2
  have hw : 1 < ‖w‖ := by
    by_contra h
    exact dieudonne_closedDisk c hc w (not_lt.1 h) h1
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  -- `P_c*(w) = w^17 conj (P_c (1 / conj w))`
  have hstar : (dieudonneStar Hdata 18 c).eval w = w ^ 17 * conj ((dieudonne Hdata 18 c).eval (conj w)⁻¹) := by
    rw [eval_Pstar, eval_P, map_sum, mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl' := mem_range.1 hl
    rw [map_mul, map_pow, map_inv₀, conj_conj, inv_pow, show 17 = (17 - l) + l by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    field_simp
  rw [hstar] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hw0)
  refine dieudonne_closedDisk c hc (conj w)⁻¹ ?_ ((map_eq_zero _).1 h3)
  rw [norm_inv, norm_conj]
  exact inv_le_one_of_one_le₀ hw.le

theorem rho_outside : ∀ j : Fin 10, (1 : ℚ) ^ 2 < Exact.nsq (Exact.rhoGQ.getD j Exact.GQ.zero) := by decide +kernel

/-- Fact (C) of Theorem 5.1: `V` has no zero in the closed unit disk. -/
theorem Vdata_closedDisk : ∀ w ∈ closedDisk, Vdata.eval w ≠ 0 := by
  obtain ⟨z₁, z₂, hG, h1, -, -, -, -, -, h2, -⟩ := Exact.sec5_G_zeros_proved
  intro w hw
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have hz1 : 1 < ‖z₁‖ := lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (abs_re_le_norm z₁))
  have hz2 : 1 < ‖z₂‖ := lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (abs_im_le_norm z₂))
  have hrho : ∀ j : Fin 10, 1 < ‖rho j‖ := by
    intro j
    have h := (Exact.lt_norm_iff_nsq (Exact.rhoGQ.getD j Exact.GQ.zero) zero_le_one).2 (rho_outside j)
    rw [← Exact.rho_eq] at h
    simpa using h
  have hne : ∀ a : ℂ, 1 < ‖a‖ → w - a ≠ 0 := by
    intro a ha h
    rw [sub_eq_zero] at h
    rw [h] at hw1
    linarith
  rw [Vdata, hG]
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_prod, eval_ofNat]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (hne _ hz1) (hne _ hz2)))
    (prod_ne_zero_iff.2 fun j _ => hne _ (hrho j))

end Smale.Curve
