module

public import Packing.Checks

/-! Section 13, rows 1–4. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row1 : group 4 4 = some (9, 893) := by decide +kernel

theorem row2 : group 5 5 = some (21, 76) := by decide +kernel

theorem row3 : group 6 6 = some (28, 180) := by decide +kernel

theorem row4 : group 7 7 = some (40, 220) := by decide +kernel

end Liu.Checks.Rows
