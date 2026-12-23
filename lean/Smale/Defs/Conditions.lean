/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Defs.Data

/-!
# The conditions (C) and (R) of Lemma 4.3
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric ComplexConjugate

/-- Condition (C) of Lemma 4.3: `Q' = ZV`, where `V` is a polynomial without zeros in the closed unit disk, and `Z` is a
nonzero constant times `∏_ν (z - ζ_ν)^{μ_ν}` with all `|ζ_ν| = 1` and all `μ_ν` positive integers. The product may be
empty. -/
def CondC (Q : ℂ[X]) : Prop :=
  ∃ V : ℂ[X], ∃ κ : ℂ, κ ≠ 0 ∧ ∃ zs : List (ℂ × ℕ), (∀ z ∈ zs, ‖z.1‖ = 1 ∧ 0 < z.2) ∧
    (∀ w ∈ closedDisk, V.eval w ≠ 0) ∧ Q.derivative = C κ * (zs.map fun z => (X - C z.1) ^ z.2).prod * V

/-- Condition (R) of Lemma 4.3 for the data of Section 5: the resultant of `P_c` and `P_c*` is not `0` for any
`c ∈ [-1, 1]`. It is the determinant of the `34 × 34` Sylvester matrix at the formal degrees `(17, 17)`. The theorem
`condR_proved` proves this condition. -/
def CondRdata : Prop :=
  ∀ c : ℝ, c ∈ Set.Icc (-1 : ℝ) 1 → resultant (dieudonne Hdata 18 c) (dieudonneStar Hdata 18 c) 17 17 ≠ 0

end Smale
