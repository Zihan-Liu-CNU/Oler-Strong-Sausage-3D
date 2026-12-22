module

public import Packing.Checks

/-! Section 13, rows 21–24. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row21 : group 100 199 = some (125, 8001) := by decide +kernel

theorem row22 : group 200 499 = some (127, 8000) := by decide +kernel

theorem row23 : group 500 999 = some (120, 8018) := by decide +kernel

theorem row24 : group 1000 0 = some (121, 8002) := by decide +kernel

end Liu.Checks.Rows
