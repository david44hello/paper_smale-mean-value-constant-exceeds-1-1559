/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Curve.Coefficients
public import Smale.Curve.Quarter1
public import Smale.Curve.Quarter2
public import Smale.Curve.Quarter3
public import Smale.Curve.Quarter4

/-!
# The boundary curve is simple: the kernel checks the data

Values, tangents and error bounds of all arcs, for the curve and for its derivative, in exact integer arithmetic.
-/

@[expose] public section

namespace Smale.Curve

theorem arcs1_ok : treeCheck scaledH false arcs1 (-1) 1 = true := by decide +kernel
theorem arcs2_ok : treeCheck scaledH false arcs2 1 1 = true := by decide +kernel
theorem arcs3_ok : treeCheck scaledH true arcs3 (-1) 1 = true := by decide +kernel
theorem arcs4_ok : treeCheck scaledH true arcs4 1 1 = true := by decide +kernel
theorem mono1_ok : monoCheck scaledDer false mono1 (-1) 1 = true := by decide +kernel
theorem mono2_ok : monoCheck scaledDer false mono2 1 1 = true := by decide +kernel
theorem mono3_ok : monoCheck scaledDer true mono3 (-1) 1 = true := by decide +kernel
theorem mono4_ok : monoCheck scaledDer true mono4 1 1 = true := by decide +kernel

end Smale.Curve
