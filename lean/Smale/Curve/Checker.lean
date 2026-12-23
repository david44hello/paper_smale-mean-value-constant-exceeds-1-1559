/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Data.Int.Notation

/-!
# The boundary curve is simple: the computation

The curve `t ↦ H(±(1 + it)/(1 - it))` is cut into dyadic arcs. For every arc a tree holds a value, a tangent and an
error bound, all integers. This file has the functions that check the trees. It states no theorem about curves.
-/

@[expose] public section

namespace Smale.Curve

/-- A Gaussian integer, real and imaginary part. -/
abbrev Gauss := Int × Int

/-- `k n`, with `n` evaluated first. It keeps the terms of the kernel small. -/
def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- `k i`, with `i` evaluated first. -/
def force {α : Type} (i : Int) (k : Int → α) : α :=
  match i with
  | .ofNat n => forceNat n fun m => k (.ofNat m)
  | .negSucc n => forceNat n fun m => k (.negSucc m)

/-- `a ≤ b`. -/
def ile (a b : Int) : Bool :=
  match b - a with
  | .ofNat _ => true
  | .negSucc _ => false

/-- `|a|`. -/
def iabs (a : Int) : Int := .ofNat a.natAbs

/-- `-a` or `a`. -/
def signed (s : Bool) (a : Int) : Int := bif s then -a else a

/-- The scale `Q = 2^32` of points on the unit circle. -/
def scaleQ : Int := 4294967296

/-- `2^608 = 2^32 Q^18`: one unit of the values in the trees. -/
def unitD : Int := .ofNat (2 ^ 608)

/-- Division of the polynomial `(a + ib) Z^n + ...` by `Z - (x + iy)`, coefficients from the top. The quotient and
the remainder go to `k`. -/
def divide {α : Type} (x y : Int) : List Gauss → Int → Int → (List Gauss → Int → Int → α) → α
  | [], a, b, k => k [] a b
  | c :: cs, a, b, k =>
    force (c.1 + (a * x - b * y)) fun a' => force (c.2 + (a * y + b * x)) fun b' =>
      divide x y cs a' b' fun q u v => k ((a, b) :: q) u v

/-- `acc Q^n + Σ_k (|re q_k| + |im q_k|) Q^k`. -/
def tail : List Gauss → Int → Int
  | [], acc => acc
  | c :: cs, acc => force (acc * scaleQ + (iabs c.1 + iabs c.2)) fun next => tail cs next

/-- The data of one arc: value `vr + i vi`, tangent `tr + i ti`, error `e`, radius `r`. -/
structure ArcData where
  vr : Int
  vi : Int
  tr : Int
  ti : Int
  e : Int
  r : Int

/-- The data against the expansion `A₀ + A₁ Δ + A₂ Δ² + q Δ³` at `Z₀ = x + iy`, with `k2 = |Z₀|²` and `|Δ| ≤ r`. -/
def expansionCheck (d : ArcData) (x y k2 a0 b0 a1 b1 a2 b2 : Int) (q : List Gauss) : Bool :=
  force (-(a1 * y + b1 * x)) fun p1 => force (a1 * x - b1 * y) fun p2 => force (d.r * d.r) fun r2 =>
    force (scaleQ * unitD) fun qd =>
      ile (iabs (a0 - d.vr * unitD)) unitD && ile (iabs (b0 - d.vi * unitD)) unitD &&
      ile (iabs (p1 * d.r - d.tr * qd)) qd && ile (iabs (p2 * d.r - d.ti * qd)) qd &&
      ile ((iabs p1 + iabs p2) * (iabs (scaleQ * scaleQ - k2) + r2) +
          2 * k2 * ((iabs a2 + iabs b2) * r2 + tail q 0 * (r2 * d.r)))
        (2 * k2 * ((d.e - 5) * unitD))

/-- The data `d` describe the polynomial `cs` on the arc `|2^l t - m| ≤ 1` of the half circle `s`. -/
def arcCheck (cs : List Gauss) (s : Bool) (m : Int) (l : Nat) (d : ArcData) : Bool :=
  force (.ofNat (4 ^ l)) fun w => force (m * m) fun mm => force (w + mm) fun den =>
  force (signed s (scaleQ * (w - mm) / den)) fun x =>
  force (signed s (scaleQ * (2 * m * .ofNat (2 ^ l)) / den)) fun y =>
  force (x * x + y * y) fun k2 => force (iabs m - 1) fun lo =>
    ile 0 lo && ile 3 d.r && ile 1 k2 &&
    ile (4 * (scaleQ * scaleQ) * w) ((d.r - 3) * (d.r - 3) * (den * (w + lo * lo))) &&
    ile ((d.r - 1) * (d.r - 1) * (scaleQ * scaleQ)) (k2 * (d.r * d.r)) &&
    match cs with
    | [] => false
    | c :: cs => divide x y cs c.1 c.2 fun q1 a0 b0 =>
      match q1 with
      | [] => false
      | c :: cs => divide x y cs c.1 c.2 fun q2 a1 b1 =>
        match q2 with
        | [] => false
        | c :: cs => divide x y cs c.1 c.2 fun q3 a2 b2 => expansionCheck d x y k2 a0 b0 a1 b1 a2 b2 q3

/-- A tree of arcs. The two parts of a node are the two halves of its arc. -/
inductive ArcTree where
  | leaf (d : ArcData) : ArcTree
  | node (d : ArcData) (a b : ArcTree) : ArcTree

/-- The data at the root. -/
def ArcTree.root : ArcTree → ArcData
  | .leaf d => d
  | .node d _ _ => d

/-- All data of a tree are right. -/
def treeCheck (cs : List Gauss) (s : Bool) : ArcTree → Int → Nat → Bool
  | .leaf d, m, l => arcCheck cs s m l d
  | .node d a b, m, l =>
    arcCheck cs s m l d && force (2 * m - 1) (fun m1 => treeCheck cs s a m1 (l + 1)) &&
      force (2 * m + 1) (fun m2 => treeCheck cs s b m2 (l + 1))

/-- A partition of an arc into arcs on which one coordinate of the curve grows. `mark d a b` has the data `d` of the
derivative and a direction `a + ib` that is good for this arc and for the next one. -/
inductive MonoTree where
  | mark (d : ArcData) (a b : Int) : MonoTree
  | split (a b : MonoTree) : MonoTree

/-- All data of a partition are right. -/
def monoCheck (cs : List Gauss) (s : Bool) : MonoTree → Int → Nat → Bool
  | .mark d _ _, m, l => arcCheck cs s m l d
  | .split a b, m, l =>
    force (2 * m - 1) (fun m1 => monoCheck cs s a m1 (l + 1)) &&
      force (2 * m + 1) (fun m2 => monoCheck cs s b m2 (l + 1))

/-- The values of `d` have a positive part in the direction `a + ib`. -/
def positive (a b : Int) (d : ArcData) : Bool :=
  ile (iabs (a * d.tr + b * d.ti) + (iabs a + iabs b) * d.e + 1) (a * d.vr + b * d.vi)

/-- The values of `d1` and `d2` are apart in the direction `a + ib`; `p + iq` is the difference of the centres. -/
def apart (d1 d2 : ArcData) (p q a b : Int) : Bool :=
  ile (iabs (a * d1.tr + b * d1.ti) + iabs (a * d2.tr + b * d2.ti) + (iabs a + iabs b) * (d1.e + d2.e) + 1)
    (iabs (a * p + b * q))

/-- Two arcs are apart in one of three directions. -/
def separated (d1 d2 : ArcData) : Bool :=
  force (d1.vr - d2.vr) fun p => force (d1.vi - d2.vi) fun q =>
    apart d1 d2 p q p q || apart d1 d2 p q (-d1.ti) d1.tr || apart d1 d2 p q (-d2.ti) d2.tr

/-- Two trees are apart: by the data at their roots, or after a cut of the arc with the lower level. -/
def treesApart : Nat → Nat → Nat → ArcTree → ArcTree → Bool
  | 0, _, _, _, _ => false
  | n + 1, k1, k2, t1, t2 =>
    separated t1.root t2.root ||
      bif Nat.ble k1 k2 then
        match t1 with
        | .leaf _ => false
        | .node _ a b => treesApart n (k1 + 1) k2 a t2 && treesApart n (k1 + 1) k2 b t2
      else
        match t2 with
        | .leaf _ => false
        | .node _ a b => treesApart n k1 (k2 + 1) t1 a && treesApart n k1 (k2 + 1) t1 b

/-- Two trees that follow each other on the circle have only the common end point in common. -/
def neighbours : Nat → Nat → Nat → ArcTree → MonoTree → ArcTree → MonoTree → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, k1, k2, t1, m1, t2, m2 =>
    match m1, m2 with
    | .mark d1 a b, .mark d2 _ _ => positive a b d1 && positive a b d2
    | .mark d1 a b, .split c _ =>
      match t2 with
      | .leaf _ => false
      | .node _ l2 r2 => neighbours n k1 (k2 + 1) t1 (.mark d1 a b) l2 c && treesApart 40 k1 (k2 + 1) t1 r2
    | .split _ b, .mark d2 a' b' =>
      match t1 with
      | .leaf _ => false
      | .node _ l1 r1 => neighbours n (k1 + 1) k2 r1 b t2 (.mark d2 a' b') && treesApart 40 (k1 + 1) k2 l1 t2
    | .split _ b, .split c _ =>
      match t1, t2 with
      | .node _ l1 r1, .node _ l2 r2 =>
        neighbours n (k1 + 1) (k2 + 1) r1 b l2 c && treesApart 40 (k1 + 1) (k2 + 1) l1 l2 &&
          treesApart 40 (k1 + 1) (k2 + 1) l1 r2 && treesApart 40 (k1 + 1) (k2 + 1) r1 r2
      | _, _ => false

/-- The curve is simple on the arc of a tree. -/
def simpleOn : ArcTree → MonoTree → Nat → Bool
  | _, .mark d a b, _ => positive a b d
  | .leaf _, .split _ _, _ => false
  | .node _ l r, .split a b, k =>
    simpleOn l a (k + 1) && simpleOn r b (k + 1) && neighbours 40 (k + 1) (k + 1) l a r b

end Smale.Curve
