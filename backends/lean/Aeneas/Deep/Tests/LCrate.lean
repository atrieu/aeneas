module
public import Aeneas.Deep.Tests
public import Aeneas.Deep.LDriver
public meta import Aeneas.Deep.Tests
public meta import Aeneas.Deep.LDriver
@[expose] public section

/-! # The crate theorem of the test crate (phase L.6)

`#deep_l_theorem` on the crate of `Tests.lean`: its closed functions compiled to L and not
recursive (`mul2_add1`, the loop body and the loop of `sum`), callees first, are correct in
their program (`Aeneas.Deep.Tests.l_correct`); the recursive ones (`i32_id`, `is_even`,
`is_odd`) are left out, their theorems are `Tests/LRec.lean`'s. The body of the loop compares
with `<` (an order comparison): it brings the proof of its instance (`SDef.ownStd`). -/

#deep_l_theorem Aeneas.Deep.Tests

namespace Aeneas.Deep.Tests.LCrate

open Aeneas.Deep.CompileLCorrect

-- the definitions, callees first
#guard Aeneas.Deep.Tests.lDefs.map SDef.name == ["mul2_add1", "sum_loop_body", "sum_loop"]
#guard Aeneas.Deep.Tests.lDefs.map SDef.ownStd == [false, true, false]
-- the program computes: the three functions and the three routines, in con-agua's text
#guard Aeneas.Deep.Tests.lProg.length == 6
#guard Aeneas.Deep.LPrint.roundTrip Aeneas.Deep.Tests.lProg

end Aeneas.Deep.Tests.LCrate
