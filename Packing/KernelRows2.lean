module

public import Packing.Checks

/-! Section 13, rows 5–8. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row5 : group 8 8 = some (63, 278) := by decide +kernel

theorem row6 : group 9 9 = some (101, 3) := by decide +kernel

theorem row7 : group 10 10 = some (115, 8) := by decide +kernel

theorem row8 : group 11 11 = some (144, 38) := by decide +kernel

end Liu.Checks.Rows
