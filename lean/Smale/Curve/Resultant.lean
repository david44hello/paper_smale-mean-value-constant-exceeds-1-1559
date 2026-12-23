/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Defs.Conditions
public import Smale.Proofs.DataPoly

/-!
# From the zeros to the resultant

If `P_c` and `P_c*` have no common zero, their resultant at the formal degrees `(17, 17)` is not `0`.
-/

@[expose] public section

namespace Smale.Curve

open Polynomial Complex ComplexConjugate Finset

/-- The coefficients of `P_c` for our data. -/
noncomputable def pData (c : ℝ) (l : ℕ) : ℂ :=
  Hdata.coeff (l + 1) * (((Chebyshev.U ℝ (l : ℤ)).eval c : ℝ) : ℂ)

theorem eval_P (c : ℝ) (w : ℂ) :
    (dieudonne Hdata 18 c).eval w = ∑ l ∈ range 18, pData c l * w ^ l := by
  simp [dieudonne, pData, eval_finsetSum]

theorem eval_Pstar (c : ℝ) (w : ℂ) :
    (dieudonneStar Hdata 18 c).eval w = ∑ l ∈ range 18, conj (pData c l) * w ^ (17 - l) := by
  simp only [dieudonneStar, pData, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_mul, Complex.conj_ofReal]

theorem Hdata_coeff_one_ne : Hdata.coeff 1 ≠ 0 := by
  rw [Exact.Hdata_eq, Exact.coeff_toPoly]
  intro h
  rw [Exact.GQ.toC_eq_zero_iff] at h
  revert h
  decide +kernel

theorem Pstar_coeff17 (c : ℝ) : (dieudonneStar Hdata 18 c).coeff 17 = conj (Hdata.coeff 1) := by
  rw [dieudonneStar, finsetSum_coeff, sum_eq_single 0]
  · simp
  · intro b hb hb0
    have hb' := mem_range.1 hb
    rw [coeff_C_mul_X_pow, ite_eq_right_iff]
    intro hcontra
    omega
  · intro h
    exact absurd (mem_range.2 (by norm_num)) h

theorem P_natDegree_le (c : ℝ) : (dieudonne Hdata 18 c).natDegree ≤ 17 := by
  refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hl))

theorem Pstar_natDegree (c : ℝ) : (dieudonneStar Hdata 18 c).natDegree = 17 := by
  apply le_antisymm
  · refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · apply le_natDegree_of_ne_zero
    rw [Pstar_coeff17]
    exact (_root_.map_ne_zero (starRingEnd ℂ)).2 Hdata_coeff_one_ne

/-- No common zero means a nonzero resultant, at the formal degrees `(17, 17)`. -/
theorem res_ne_of_no_common_zero (c : ℝ)
    (hno : ∀ w : ℂ, (dieudonne Hdata 18 c).eval w = 0 → (dieudonneStar Hdata 18 c).eval w = 0 → False) :
    resultant (dieudonne Hdata 18 c) (dieudonneStar Hdata 18 c) 17 17 ≠ 0 := by
  have hPdeg := P_natDegree_le c
  have hQdeg := Pstar_natDegree c
  have hQc : (dieudonneStar Hdata 18 c).coeff 17 ≠ 0 := by
    rw [Pstar_coeff17]
    exact (_root_.map_ne_zero (starRingEnd ℂ)).2 Hdata_coeff_one_ne
  intro hres
  obtain ⟨k, hk⟩ : ∃ k, 17 = (dieudonne Hdata 18 c).natDegree + k :=
    ⟨17 - (dieudonne Hdata 18 c).natDegree, by omega⟩
  have hstep := resultant_add_left_deg (f := dieudonne Hdata 18 c) (g := dieudonneStar Hdata 18 c)
    (m := (dieudonne Hdata 18 c).natDegree) (n := 17) (k := k) le_rfl
  rw [← hk, hres] at hstep
  have hne : (-1 : ℂ) ^ (17 * k) * (dieudonneStar Hdata 18 c).coeff 17 ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hQc)
  have hres' : resultant (dieudonne Hdata 18 c) (dieudonneStar Hdata 18 c) = 0 := by
    rw [hQdeg]
    exact (mul_eq_zero.1 hstep.symm).resolve_left hne
  obtain ⟨-, hnc⟩ := resultant_eq_zero_iff.1 hres'
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ] at hnc
  obtain ⟨a, ha⟩ := not_forall.1 hnc
  rw [not_or, not_not, not_not] at ha
  exact hno a (by simpa using ha.1) (by simpa using ha.2)

end Smale.Curve
