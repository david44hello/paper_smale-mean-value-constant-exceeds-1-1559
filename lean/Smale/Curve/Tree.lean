/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Curve.Arc

/-!
# The boundary curve is simple: from the arcs to the curve

`φ` is the curve as a function on the unit circle, `ψ` its derivative along the circle. If the checks of the trees
pass, two different points of the arcs have different values, and `ψ` has no zero.
-/

@[expose] public section

namespace Smale.Curve

open Complex Set

theorem dot_abs_le (a b : ℝ) (w : ℂ) : |a * w.re + b * w.im| ≤ (|a| + |b|) * ‖w‖ := by
  calc |a * w.re + b * w.im| ≤ |a * w.re| + |b * w.im| := abs_add_le _ _
    _ = |a| * |w.re| + |b| * |w.im| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖w‖ + |b| * ‖w‖ := by gcongr <;> [exact abs_re_le_norm w; exact abs_im_le_norm w]
    _ = _ := by ring

/-- The part of a valid value in the direction `a + ib`. -/
theorem valid_dot {φ : ℂ → ℂ} {d : ArcData} {S : Set ℂ} (h : Valid φ d S) {z : ℂ} (hz : z ∈ S) (a b : ℤ) :
    |(a * (φ z).re + b * (φ z).im) - ((a * d.vr + b * d.vi : ℤ) : ℝ)| ≤
      ((|a * d.tr + b * d.ti| + (|a| + |b|) * d.e : ℤ) : ℝ) := by
  obtain ⟨σ, hσ, he⟩ := h z hz
  set w : ℂ := φ z - (toC (d.vr, d.vi) + σ * toC (d.tr, d.ti)) with hw
  have h1 := (dot_abs_le a b w).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hre : w.re = (φ z).re - (d.vr + σ * d.tr) := by simp [hw, toC]
  have him : w.im = (φ z).im - (d.vi + σ * d.ti) := by simp [hw, toC]
  rw [hre, him] at h1
  have h2 : |σ * (a * d.tr + b * d.ti)| ≤ |(a : ℝ) * d.tr + b * d.ti| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hσ
  push_cast
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem positive_sound {ψ : ℂ → ℂ} {d : ArcData} {S : Set ℂ} (h : Valid ψ d S) {a b : ℤ}
    (hp : positive a b d = true) {z : ℂ} (hz : z ∈ S) : 0 < a * (ψ z).re + b * (ψ z).im := by
  simp only [positive, ile_iff, iabs_eq] at hp
  have h1 := valid_dot h hz a b
  have h2 : ((|a * d.tr + b * d.ti| + (|a| + |b|) * d.e + 1 : ℤ) : ℝ) ≤ ((a * d.vr + b * d.vi : ℤ) : ℝ) := by
    exact_mod_cast hp
  rw [Int.cast_add, Int.cast_one] at h2
  rw [abs_le] at h1
  linarith [h1.1]

theorem apart_sound {φ : ℂ → ℂ} {d1 d2 : ArcData} {S1 S2 : Set ℂ} (h1 : Valid φ d1 S1) (h2 : Valid φ d2 S2)
    {a b : ℤ} (hp : apart d1 d2 (d1.vr - d2.vr) (d1.vi - d2.vi) a b = true) {z ζ : ℂ} (hz : z ∈ S1) (hζ : ζ ∈ S2) :
    φ z ≠ φ ζ := by
  simp only [apart, ile_iff, iabs_eq] at hp
  intro heq
  have g1 := valid_dot h1 hz a b
  have g2 := valid_dot h2 hζ a b
  rw [heq] at g1
  have g3 : ((|a * d1.tr + b * d1.ti| + |a * d2.tr + b * d2.ti| + (|a| + |b|) * (d1.e + d2.e) + 1 : ℤ) : ℝ) ≤
      |((a * d1.vr + b * d1.vi : ℤ) : ℝ) - ((a * d2.vr + b * d2.vi : ℤ) : ℝ)| := by
    have : a * (d1.vr - d2.vr) + b * (d1.vi - d2.vi) = (a * d1.vr + b * d1.vi) - (a * d2.vr + b * d2.vi) := by ring
    rw [this] at hp
    exact_mod_cast hp
  have g4 := abs_sub_le ((a * d1.vr + b * d1.vi : ℤ) : ℝ) (a * (φ ζ).re + b * (φ ζ).im)
    ((a * d2.vr + b * d2.vi : ℤ) : ℝ)
  have g5 := abs_sub_comm ((a * d1.vr + b * d1.vi : ℤ) : ℝ) (a * (φ ζ).re + b * (φ ζ).im)
  push_cast at g1 g2 g3 g4 g5
  linarith

theorem separated_sound {φ : ℂ → ℂ} {d1 d2 : ArcData} {S1 S2 : Set ℂ} (h1 : Valid φ d1 S1) (h2 : Valid φ d2 S2)
    (hp : separated d1 d2 = true) {z ζ : ℂ} (hz : z ∈ S1) (hζ : ζ ∈ S2) : φ z ≠ φ ζ := by
  simp only [separated, force_eq, Bool.or_eq_true] at hp
  rcases hp with (hp | hp) | hp <;> exact apart_sound h1 h2 hp hz hζ

/-! ### Trees with valid data -/

/-- All data of the tree are valid for `φ`. -/
def GoodArcs (φ : ℂ → ℂ) (s : Bool) : ArcTree → ℤ → ℕ → Prop
  | .leaf d, m, l => Valid φ d (Arc s m l)
  | .node d a b, m, l => Valid φ d (Arc s m l) ∧ GoodArcs φ s a (2 * m - 1) (l + 1) ∧ GoodArcs φ s b (2 * m + 1) (l + 1)

/-- All data of the partition are valid for `ψ`. -/
def GoodMono (ψ : ℂ → ℂ) (s : Bool) : MonoTree → ℤ → ℕ → Prop
  | .mark d _ _, m, l => Valid ψ d (Arc s m l)
  | .split a b, m, l => GoodMono ψ s a (2 * m - 1) (l + 1) ∧ GoodMono ψ s b (2 * m + 1) (l + 1)

theorem GoodArcs.root_valid {φ : ℂ → ℂ} {s : Bool} : ∀ {t : ArcTree} {m : ℤ} {l : ℕ}, GoodArcs φ s t m l →
    Valid φ t.root (Arc s m l)
  | .leaf _, _, _, h => h
  | .node _ _ _, _, _, h => h.1

theorem treeCheck_sound {φ : ℂ → ℂ} {cs : List Gauss} {s : Bool}
    (hφ : ∀ m l d, arcCheck cs s m l d = true → Valid φ d (Arc s m l)) :
    ∀ (t : ArcTree) (m : ℤ) (l : ℕ), treeCheck cs s t m l = true → GoodArcs φ s t m l
  | .leaf d, m, l, h => hφ m l d h
  | .node d a b, m, l, h => by
    simp only [treeCheck, force_eq, Bool.and_eq_true] at h
    exact ⟨hφ m l d h.1.1, treeCheck_sound hφ a _ _ h.1.2, treeCheck_sound hφ b _ _ h.2⟩

theorem monoCheck_sound {ψ : ℂ → ℂ} {cs : List Gauss} {s : Bool}
    (hψ : ∀ m l d, arcCheck cs s m l d = true → Valid ψ d (Arc s m l)) :
    ∀ (t : MonoTree) (m : ℤ) (l : ℕ), monoCheck cs s t m l = true → GoodMono ψ s t m l
  | .mark d _ _, m, l, h => hψ m l d h
  | .split a b, m, l, h => by
    simp only [monoCheck, force_eq, Bool.and_eq_true] at h
    exact ⟨monoCheck_sound hψ a _ _ h.1, monoCheck_sound hψ b _ _ h.2⟩

/-- An arc is the union of its two halves. -/
theorem arc_halves {s : Bool} {m : ℤ} {l : ℕ} {z : ℂ} (hz : z ∈ Arc s m l) :
    z ∈ Arc s (2 * m - 1) (l + 1) ∨ z ∈ Arc s (2 * m + 1) (l + 1) := by
  obtain ⟨t, ht, rfl⟩ := hz
  rw [abs_le] at ht
  rcases le_total (2 ^ l * t) m with h | h
  · refine Or.inl ⟨t, ?_, rfl⟩
    rw [abs_le, pow_succ]
    push_cast
    constructor <;> nlinarith [ht.1, ht.2]
  · refine Or.inr ⟨t, ?_, rfl⟩
    rw [abs_le, pow_succ]
    push_cast
    constructor <;> nlinarith [ht.1, ht.2]

theorem treesApart_sound {φ : ℂ → ℂ} {s1 s2 : Bool} : ∀ (n k1 k2 : ℕ) (t1 t2 : ArcTree) (m1 m2 : ℤ) (l1 l2 : ℕ),
    GoodArcs φ s1 t1 m1 l1 → GoodArcs φ s2 t2 m2 l2 → treesApart n k1 k2 t1 t2 = true →
    ∀ z ∈ Arc s1 m1 l1, ∀ ζ ∈ Arc s2 m2 l2, φ z ≠ φ ζ
  | 0, _, _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [treesApart] at h
  | n + 1, k1, k2, t1, t2, m1, m2, l1, l2, g1, g2, h, z, hz, ζ, hζ => by
    unfold treesApart at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact separated_sound g1.root_valid g2.root_valid h hz hζ
    · cases hk : Nat.ble k1 k2 with
      | true =>
        rw [hk, cond_true] at h
        cases t1 with
        | leaf d => simp at h
        | node d a b =>
          simp only [Bool.and_eq_true] at h
          rcases arc_halves hz with hz' | hz'
          · exact treesApart_sound n _ _ a t2 _ _ _ _ g1.2.1 g2 h.1 z hz' ζ hζ
          · exact treesApart_sound n _ _ b t2 _ _ _ _ g1.2.2 g2 h.2 z hz' ζ hζ
      | false =>
        rw [hk, cond_false] at h
        cases t2 with
        | leaf d => simp at h
        | node d a b =>
          simp only [Bool.and_eq_true] at h
          rcases arc_halves hζ with hζ' | hζ'
          · exact treesApart_sound n _ _ t1 a _ _ _ _ g1 g2.2.1 h.1 z hz ζ hζ'
          · exact treesApart_sound n _ _ t1 b _ _ _ _ g1 g2.2.2 h.2 z hz ζ hζ'

/-! ### Monotone arcs -/

/-- `ψ` is the derivative of `φ` along the circle. -/
def IsDerivative (φ ψ : ℂ → ℂ) : Prop :=
  ∀ (s : Bool) (t : ℝ),
    HasDerivAt (fun u : ℝ => φ (circlePoint s u)) (((2 / (1 + t ^ 2) : ℝ) : ℂ) * ψ (circlePoint s t)) t

/-- The coordinate of the curve in the direction `a + ib`. -/
noncomputable def coordinate (φ : ℂ → ℂ) (s : Bool) (a b : ℤ) (t : ℝ) : ℝ :=
  a * (φ (circlePoint s t)).re + b * (φ (circlePoint s t)).im

/-- The parameters of an arc. -/
def params (m : ℤ) (l : ℕ) : Set ℝ := {t | |2 ^ l * t - m| ≤ 1}

theorem params_eq (m : ℤ) (l : ℕ) : params m l = Icc (((m : ℝ) - 1) / 2 ^ l) (((m : ℝ) + 1) / 2 ^ l) := by
  have hp : (0 : ℝ) < 2 ^ l := by positivity
  ext t
  simp only [params, mem_ofPred_eq, abs_le, mem_Icc, div_le_iff₀ hp, le_div_iff₀ hp]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem coordinate_strictMono {φ ψ : ℂ → ℂ} (hd : IsDerivative φ ψ) {s : Bool} {m : ℤ} {l : ℕ} {d : ArcData} {a b : ℤ}
    (h : Valid ψ d (Arc s m l)) (hp : positive a b d = true) : StrictMonoOn (coordinate φ s a b) (params m l) := by
  have hder : ∀ t : ℝ, HasDerivAt (coordinate φ s a b)
      (2 / (1 + t ^ 2) * (a * (ψ (circlePoint s t)).re + b * (ψ (circlePoint s t)).im)) t := by
    intro t
    have h1 := hd s t
    have hre := (reCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul (a : ℝ)
    have him := (imCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul (b : ℝ)
    refine (hre.add him).congr_deriv ?_
    simp only [reCLM_apply, imCLM_apply, re_ofReal_mul, im_ofReal_mul]
    ring
  refine strictMonoOn_of_deriv_pos (by rw [params_eq]; exact convex_Icc _ _)
    (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [(hder t).deriv]
  have ht' : t ∈ params m l := interior_subset ht
  have h2 := positive_sound h hp (z := circlePoint s t) ⟨t, ht', rfl⟩
  positivity

/-- Two arcs with a common end point on which the same coordinate of the curve grows. -/
theorem neighbours_mark {φ ψ : ℂ → ℂ} (hd : IsDerivative φ ψ) {s1 s2 : Bool} {m1 m2 : ℤ} {l1 l2 : ℕ}
    {d1 d2 : ArcData} {a b : ℤ} (g1 : Valid ψ d1 (Arc s1 m1 l1)) (g2 : Valid ψ d2 (Arc s2 m2 l2))
    (p1 : positive a b d1 = true) (p2 : positive a b d2 = true)
    (hj : circlePoint s1 (((m1 : ℝ) + 1) / 2 ^ l1) = circlePoint s2 (((m2 : ℝ) - 1) / 2 ^ l2)) :
    ∀ z ∈ Arc s1 m1 l1, ∀ ζ ∈ Arc s2 m2 l2, φ z = φ ζ → z = ζ := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ heq
  have c1 := coordinate_strictMono hd g1 p1
  have c2 := coordinate_strictMono hd g2 p2
  have ht' : t ∈ params m1 l1 := ht
  have hu' : u ∈ params m2 l2 := hu
  have hp1 : (0 : ℝ) < 2 ^ l1 := by positivity
  have hp2 : (0 : ℝ) < 2 ^ l2 := by positivity
  have he1 : ((m1 : ℝ) + 1) / 2 ^ l1 ∈ params m1 l1 := by
    rw [params_eq]
    exact right_mem_Icc.2 (by gcongr; linarith)
  have he2 : ((m2 : ℝ) - 1) / 2 ^ l2 ∈ params m2 l2 := by
    rw [params_eq]
    exact left_mem_Icc.2 (by gcongr; linarith)
  have hle1 : t ≤ ((m1 : ℝ) + 1) / 2 ^ l1 := by
    rw [params_eq] at ht'
    exact ht'.2
  have hle2 : ((m2 : ℝ) - 1) / 2 ^ l2 ≤ u := by
    rw [params_eq] at hu'
    exact hu'.1
  have h1 : coordinate φ s1 a b t = coordinate φ s2 a b u := by
    simp only [coordinate]
    rw [heq]
  have h2 : coordinate φ s1 a b (((m1 : ℝ) + 1) / 2 ^ l1) = coordinate φ s2 a b (((m2 : ℝ) - 1) / 2 ^ l2) := by
    simp only [coordinate]
    rw [hj]
  have h3 := c1.monotoneOn ht' he1 hle1
  have h4 := c2.monotoneOn he2 hu' hle2
  have h5 : t = ((m1 : ℝ) + 1) / 2 ^ l1 := c1.injOn ht' he1 (by linarith)
  have h6 : ((m2 : ℝ) - 1) / 2 ^ l2 = u := c2.injOn he2 hu' (by linarith)
  rw [h5, hj, h6]

theorem neighbours_sound {φ ψ : ℂ → ℂ} (hd : IsDerivative φ ψ) {s1 s2 : Bool} :
    ∀ (n k1 k2 : ℕ) (t1 : ArcTree) (p1 : MonoTree) (t2 : ArcTree) (p2 : MonoTree) (m1 m2 : ℤ) (l1 l2 : ℕ),
    GoodArcs φ s1 t1 m1 l1 → GoodMono ψ s1 p1 m1 l1 → GoodArcs φ s2 t2 m2 l2 → GoodMono ψ s2 p2 m2 l2 →
    circlePoint s1 (((m1 : ℝ) + 1) / 2 ^ l1) = circlePoint s2 (((m2 : ℝ) - 1) / 2 ^ l2) →
    neighbours n k1 k2 t1 p1 t2 p2 = true → ∀ z ∈ Arc s1 m1 l1, ∀ ζ ∈ Arc s2 m2 l2, φ z = φ ζ → z = ζ := by
  have half1 : ∀ (m : ℤ) (l : ℕ), (((2 * m + 1 : ℤ) : ℝ) + 1) / 2 ^ (l + 1) = ((m : ℝ) + 1) / 2 ^ l := by
    intro m l
    rw [pow_succ]
    push_cast
    field_simp
    ring
  have half2 : ∀ (m : ℤ) (l : ℕ), (((2 * m - 1 : ℤ) : ℝ) - 1) / 2 ^ (l + 1) = ((m : ℝ) - 1) / 2 ^ l := by
    intro m l
    rw [pow_succ]
    push_cast
    field_simp
    ring
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [neighbours] at h
  | succ n ih =>
    intro k1 k2 t1 p1 t2 p2 m1 m2 l1 l2 g1 q1 g2 q2 hj h z hz ζ hζ heq
    cases p1 with
    | mark d1 a b =>
      cases p2 with
      | mark d2 a' b' =>
        simp only [neighbours, Bool.and_eq_true] at h
        exact neighbours_mark hd q1 q2 h.1 h.2 hj z hz ζ hζ heq
      | split c e =>
        cases t2 with
        | leaf d => simp [neighbours] at h
        | node d l2' r2 =>
          simp only [neighbours, Bool.and_eq_true] at h
          rcases arc_halves hζ with hζ' | hζ'
          · exact ih _ _ _ _ _ _ _ _ _ _ g1 q1 g2.2.1 q2.1 (by rw [half2]; exact hj) h.1 z hz ζ hζ' heq
          · exact absurd heq (treesApart_sound _ _ _ _ _ _ _ _ _ g1 g2.2.2 h.2 z hz ζ hζ')
    | split a b =>
      cases p2 with
      | mark d2 a' b' =>
        cases t1 with
        | leaf d => simp [neighbours] at h
        | node d l1' r1 =>
          simp only [neighbours, Bool.and_eq_true] at h
          rcases arc_halves hz with hz' | hz'
          · exact absurd heq (treesApart_sound _ _ _ _ _ _ _ _ _ g1.2.1 g2 h.2 z hz' ζ hζ)
          · exact ih _ _ _ _ _ _ _ _ _ _ g1.2.2 q1.2 g2 q2 (by rw [half1]; exact hj) h.1 z hz' ζ hζ heq
      | split c e =>
        cases t1 with
        | leaf d => simp [neighbours] at h
        | node d l1' r1 =>
          cases t2 with
          | leaf d => simp [neighbours] at h
          | node d' l2' r2 =>
            simp only [neighbours, Bool.and_eq_true] at h
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
            rcases arc_halves hz with hz' | hz' <;> rcases arc_halves hζ with hζ' | hζ'
            · exact absurd heq (treesApart_sound _ _ _ _ _ _ _ _ _ g1.2.1 g2.2.1 h2 z hz' ζ hζ')
            · exact absurd heq (treesApart_sound _ _ _ _ _ _ _ _ _ g1.2.1 g2.2.2 h3 z hz' ζ hζ')
            · exact ih _ _ _ _ _ _ _ _ _ _ g1.2.2 q1.2 g2.2.1 q2.1 (by rw [half1, half2]; exact hj) h1 z hz' ζ hζ' heq
            · exact absurd heq (treesApart_sound _ _ _ _ _ _ _ _ _ g1.2.2 g2.2.2 h4 z hz' ζ hζ')

/-- The curve is simple on an arc whose trees pass `simpleOn`, and its derivative has no zero there. -/
theorem simpleOn_sound {φ ψ : ℂ → ℂ} (hd : IsDerivative φ ψ) {s : Bool} :
    ∀ (p : MonoTree) (t : ArcTree) (k : ℕ) (m : ℤ) (l : ℕ), GoodArcs φ s t m l → GoodMono ψ s p m l →
    simpleOn t p k = true →
    (∀ z ∈ Arc s m l, ∀ ζ ∈ Arc s m l, φ z = φ ζ → z = ζ) ∧ ∀ z ∈ Arc s m l, ψ z ≠ 0
  | .mark d a b, t, k, m, l, _, q, h => by
    have hp : positive a b d = true := by cases t <;> simpa [simpleOn] using h
    constructor
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ heq
      have h1 : coordinate φ s a b t = coordinate φ s a b u := by
        simp only [coordinate]
        rw [heq]
      rw [(coordinate_strictMono hd q hp).injOn ht hu h1]
    · intro z hz h0
      have := positive_sound q hp hz
      rw [h0] at this
      simp at this
  | .split a b, .leaf _, _, _, _, _, _, h => by simp [simpleOn] at h
  | .split a b, .node d t1 t2, k, m, l, g, q, h => by
    simp only [simpleOn, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have i1 := simpleOn_sound hd a t1 _ _ _ g.2.1 q.1 h1
    have i2 := simpleOn_sound hd b t2 _ _ _ g.2.2 q.2 h2
    have hj : circlePoint s ((((2 * m - 1 : ℤ) : ℝ) + 1) / 2 ^ (l + 1)) =
        circlePoint s ((((2 * m + 1 : ℤ) : ℝ) - 1) / 2 ^ (l + 1)) := by
      congr 1
      push_cast
      ring
    have i3 := neighbours_sound hd _ _ _ _ _ _ _ _ _ _ _ g.2.1 q.1 g.2.2 q.2 hj h3
    constructor
    · intro z hz ζ hζ heq
      rcases arc_halves hz with hz' | hz' <;> rcases arc_halves hζ with hζ' | hζ'
      · exact i1.1 z hz' ζ hζ' heq
      · exact i3 z hz' ζ hζ' heq
      · exact (i3 ζ hζ' z hz' heq.symm).symm
      · exact i2.1 z hz' ζ hζ' heq
    · intro z hz
      rcases arc_halves hz with hz' | hz'
      · exact i1.2 z hz'
      · exact i2.2 z hz'

/-! ### The whole circle -/

/-- Every point of the unit circle lies on one of four arcs. -/
theorem circle_cover {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ Arc false (-1) 1 ∨ z ∈ Arc false 1 1 ∨ z ∈ Arc true (-1) 1 ∨ z ∈ Arc true 1 1 := by
  have key : ∀ (s : Bool) (x y : ℝ), x ^ 2 + y ^ 2 = 1 → 0 ≤ x → z = sgn s * ((x : ℂ) + y * I) →
      z ∈ Arc s (-1) 1 ∨ z ∈ Arc s 1 1 := by
    intro s x y hxy hx hzz
    have h1 : (0 : ℝ) < 1 + x := by linarith
    set t : ℝ := y / (1 + x) with ht
    have ht1 : 1 + t ^ 2 = 2 / (1 + x) := by
      rw [ht]
      field_simp
      nlinarith
    have hzt : z = circlePoint s t := by
      rw [circlePoint_eq, hzz, ht1]
      have e1 : (1 - t ^ 2) / (2 / (1 + x)) = x := by
        rw [ht]
        field_simp
        nlinarith
      have e2 : 2 * t / (2 / (1 + x)) = y := by
        rw [ht]
        field_simp
      rw [e1, e2]
      push_cast
      ring
    have hy : |t| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      have : 2 / (1 + x) ≤ 2 := by
        rw [div_le_iff₀ h1]
        linarith
      linarith
    rw [abs_le] at hy
    rcases le_total t 0 with h | h
    · exact Or.inl ⟨t, by rw [abs_le]; push_cast; constructor <;> linarith [hy.1], hzt⟩
    · exact Or.inr ⟨t, by rw [abs_le]; push_cast; constructor <;> linarith [hy.2], hzt⟩
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by rw [← norm_sq_eq, hz, one_pow]
  rcases le_total 0 z.re with h | h
  · rcases key false z.re z.im hn h (by simp [sgn, re_add_im]) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases key true (-z.re) (-z.im) (by nlinarith) (by linarith) (by
      apply Complex.ext <;> simp [sgn]) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

end Smale.Curve
