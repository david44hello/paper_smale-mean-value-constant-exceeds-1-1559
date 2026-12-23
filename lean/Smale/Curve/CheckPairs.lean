/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Curve.Quarter1
public import Smale.Curve.Quarter2
public import Smale.Curve.Quarter3
public import Smale.Curve.Quarter4

/-!
# The boundary curve is simple: the kernel checks the pairs of arcs

Within each quarter of the circle, for neighbouring quarters and for opposite quarters: two arcs are separated by a
line, or one coordinate of the curve grows on both.
-/

@[expose] public section

namespace Smale.Curve

theorem simple1 : simpleOn arcs1 mono1 1 = true := by decide +kernel
theorem simple2 : simpleOn arcs2 mono2 1 = true := by decide +kernel
theorem simple3 : simpleOn arcs3 mono3 1 = true := by decide +kernel
theorem simple4 : simpleOn arcs4 mono4 1 = true := by decide +kernel
theorem joint12 : neighbours 40 1 1 arcs1 mono1 arcs2 mono2 = true := by decide +kernel
theorem joint23 : neighbours 40 1 1 arcs2 mono2 arcs3 mono3 = true := by decide +kernel
theorem joint34 : neighbours 40 1 1 arcs3 mono3 arcs4 mono4 = true := by decide +kernel
theorem joint41 : neighbours 40 1 1 arcs4 mono4 arcs1 mono1 = true := by decide +kernel
theorem apart13 : treesApart 40 1 1 arcs1 arcs3 = true := by decide +kernel
theorem apart24 : treesApart 40 1 1 arcs2 arcs4 = true := by decide +kernel

end Smale.Curve
