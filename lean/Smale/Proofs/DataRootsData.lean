/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Smale.Proofs.DataGQ

/-!
# An approximate zero of `G`

The rational point `rG` lies within `10⁻³⁰` of the zero `1.0000068… - 0.0015226… i` of `G`. Lean's kernel
checks this in `Smale.Proofs.DataRoots`.
-/

@[expose] public section

namespace Smale.Exact

def rG : GQ := ⟨(1250008608081235981010256909105555380453/1250000000000000000000000000000000000000 : ℚ), (-15226183280165838563007769260350297199/10000000000000000000000000000000000000000 : ℚ)⟩

end Smale.Exact
