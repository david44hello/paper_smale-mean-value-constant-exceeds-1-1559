/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Proofs.Sec2

/-!
# Steps of Remark 2.3 that need no Riemann map

The set `{|q| < R}` is bounded, and for `R < m(p)` every critical point of `p` lies outside it. For every
function `ψ` with `ψ(0) = 0` and `ψ'(0) = κ`, the pair `W = ψ/κ`, `B = (q ∘ ψ)/R` has `W(0) = 0`, `W'(0) = 1`,
`B(0) = 1/R` and `(WB)' = p'(ψ) ψ'/(κR)`.
-/

@[expose] public section

namespace Smale

open Polynomial Complex Metric Filter Topology

theorem degree_divX_pos (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) : 0 < (p /ₘ X).degree := by
  have h : (p /ₘ X).natDegree = d - 1 := by rw [natDegree_divByMonic _ monic_X, natDegree_X, hp.1]
  exact natDegree_pos_iff_degree_pos.1 (by omega)

/-- Proof of `rem_2_3_bounded`: `q` has degree `d - 1 ≥ 1`. -/
theorem rem_2_3_bounded_proved (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (R : ℝ) :
    Bornology.IsBounded {w : ℂ | ‖(p /ₘ X).eval w‖ < R} := by
  have ht := (p /ₘ X).tendsto_norm_atTop (degree_divX_pos d hd p hp) (l := comap norm atTop) (z := id)
    tendsto_comap
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_comap.1 (ht.eventually_ge_atTop R))
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := max M 0)).subset fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  by_contra h
  have hge := hM ‖w‖ (le_of_max_le_left (not_le.1 h).le) w rfl
  exact absurd hw (not_lt.2 hge)

/-- Proof of `rem_2_3_crit_outside`: `|q(β)| ≥ m(p)`. -/
theorem rem_2_3_crit_outside_proved (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (R : ℝ) (hR : R < mval p)
    (β : ℂ) (hβ : p.derivative.eval β = 0) : β ∉ {w : ℂ | ‖(p /ₘ X).eval w‖ < R} := by
  have h := (rem_2_3_q_proved d hd p hp).2.2 β hβ
  intro hmem
  have hlt : ‖(p /ₘ X).eval β‖ < R := hmem
  linarith

/-- Proof of `rem_2_3_formulas`. -/
theorem rem_2_3_formulas_proved (d : ℕ) (hd : 2 ≤ d) (p : ℂ[X]) (hp : IsPd d p) (ψ : ℂ → ℂ) (κ R : ℝ)
    (hκ : κ ≠ 0) (hψ0 : ψ 0 = 0) (hψ' : HasDerivAt ψ κ 0) :
    (fun z => ψ z / κ) 0 = 0 ∧ deriv (fun z => ψ z / κ) 0 = 1 ∧ (fun z => (p /ₘ X).eval (ψ z) / R) 0 = 1 / R ∧
      ∀ w : ℂ, DifferentiableAt ℂ ψ w →
        deriv (fun z => ψ z / κ * ((p /ₘ X).eval (ψ z) / R)) w = p.derivative.eval (ψ w) * deriv ψ w / (κ * R) := by
  obtain ⟨hpq, hq0, -⟩ := rem_2_3_q_proved d hd p hp
  have hκC : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  refine ⟨by simp [hψ0], ?_, by simp [hψ0, hq0], fun w hw => ?_⟩
  · rw [(hψ'.div_const (κ : ℂ)).deriv, div_self hκC]
  · have hfun : (fun z => ψ z / κ * ((p /ₘ X).eval (ψ z) / R)) = fun z => p.eval (ψ z) / (κ * R) := by
      funext z
      conv_rhs => rw [hpq]
      rw [eval_mul, eval_X]
      ring
    rw [hfun]
    exact (((p.hasDerivAt (ψ w)).comp w hw.hasDerivAt).div_const ((κ : ℂ) * R)).deriv

end Smale
