/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Defs.Basic

/-!
# The polynomial `z - z^d/d` (Section 1)

It lies in `𝓟_d` and has `m(p) = (d - 1)/d`, so `K(d) ≥ (d - 1)/d`.
-/

@[expose] public section

namespace Smale.Exact

open Polynomial Complex

/-- `p = z - z^d/d`. -/
noncomputable def pEx (d : ℕ) : ℂ[X] := X - C (1 / (d : ℂ)) * X ^ d

theorem pEx_derivative (d : ℕ) (hd : 2 ≤ d) : (pEx d).derivative = 1 - X ^ (d - 1) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [pEx, derivative_sub, derivative_X, derivative_C_mul_X_pow,
    show (1 / (d : ℂ)) * (d : ℂ) = 1 by field_simp, map_one, one_mul]

theorem pEx_isPd (d : ℕ) (hd : 2 ≤ d) : IsPd d (pEx d) := by
  have hc : (1 / (d : ℂ)) ≠ 0 := one_div_ne_zero (by exact_mod_cast (show d ≠ 0 by omega))
  have hq : (C (1 / (d : ℂ)) * X ^ d).natDegree = d := natDegree_C_mul_X_pow d _ hc
  have hlt : (X : ℂ[X]).natDegree < (C (1 / (d : ℂ)) * X ^ d).natDegree := by rw [hq, natDegree_X]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [pEx, natDegree_sub_eq_right_of_natDegree_lt hlt, hq]
  · simp [pEx, zero_pow (show d ≠ 0 by omega)]
  · rw [pEx_derivative d hd]; simp [zero_pow (show d - 1 ≠ 0 by omega)]

/-- At a critical point `β` (`β^{d-1} = 1`), `|p(β)|/|β| = (d-1)/d`. -/
theorem pEx_ratio (d : ℕ) (hd : 2 ≤ d) (β : ℂ) (hβ : β ^ (d - 1) = 1) :
    ‖(pEx d).eval β‖ / ‖β‖ = ((d : ℝ) - 1) / d := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow (show d - 1 ≠ 0 by omega)] at hβ
    exact zero_ne_one hβ
  have hpow : β ^ d = β * β ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have he : (pEx d).eval β = β * (((1 - 1 / (d : ℝ) : ℝ)) : ℂ) := by
    simp only [pEx, eval_sub, eval_X, eval_mul, eval_C, eval_pow, hpow, hβ]
    push_cast; ring
  have hnn : (0 : ℝ) ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hdpos]; exact_mod_cast (show 1 ≤ d by omega)
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn,
    mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hβ0)]
  field_simp

theorem pEx_critRatios (d : ℕ) (hd : 2 ≤ d) : critRatios (pEx d) = {((d : ℝ) - 1) / d} := by
  ext r
  rw [critRatios, Set.mem_ofPred_eq, Set.mem_singleton_iff, pEx_derivative d hd]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hβ
    exact pEx_ratio d hd β hβ.symm
  · rintro rfl
    exact ⟨1, by simp, (pEx_ratio d hd 1 (one_pow _)).symm⟩

/-- Proof of `sec1_example`. -/
theorem sec1_example_proved (d : ℕ) (hd : 2 ≤ d) :
    IsPd d (X - C (1 / (d : ℂ)) * X ^ d) ∧ mval (X - C (1 / (d : ℂ)) * X ^ d) = ((d : ℝ) - 1) / d ∧
      ((((d : ℝ) - 1) / d : ℝ) : EReal) ≤ Kd d := by
  have hm : mval (pEx d) = ((d : ℝ) - 1) / d := by rw [mval, pEx_critRatios d hd, csInf_singleton]
  refine ⟨pEx_isPd d hd, hm, ?_⟩
  rw [← hm]
  exact le_iSup (fun p : {p : ℂ[X] // IsPd d p} => ((mval p.1 : ℝ) : EReal)) ⟨pEx d, pEx_isPd d hd⟩

end Smale.Exact
