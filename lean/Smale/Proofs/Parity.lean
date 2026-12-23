/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Defs.Basic

/-!
# The symmetry `P_{-c}(w) = P_c(-w)` (Section 4)

It follows from `U_l(-c) = (-1)^l U_l(c)` for the Chebyshev polynomials of the second kind.
-/

@[expose] public section

namespace Smale

open Polynomial

/-- `U_ℓ(-c) = (-1)^ℓ U_ℓ(c)` for the real Chebyshev polynomials of the second kind. -/
theorem U_eval_neg_real (l : ℕ) (c : ℝ) :
    (Chebyshev.U ℝ (l : ℤ)).eval (-c) = (-1) ^ l * (Chebyshev.U ℝ (l : ℤ)).eval c := by
  rw [Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast]

/-- Proof of `sec4_P_neg`. -/
theorem sec4_P_neg_proved (H : ℂ[X]) (n : ℕ) (c : ℝ) (w : ℂ) :
    (∀ l : ℕ, (Chebyshev.U ℝ (l : ℤ)).eval (-c) = (-1) ^ l * (Chebyshev.U ℝ (l : ℤ)).eval c) ∧
      (dieudonne H n (-c)).eval w = (dieudonne H n c).eval (-w) := by
  refine ⟨fun l => U_eval_neg_real l c, ?_⟩
  simp only [dieudonne, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [U_eval_neg_real, neg_pow w l]
  push_cast
  ring

end Smale
