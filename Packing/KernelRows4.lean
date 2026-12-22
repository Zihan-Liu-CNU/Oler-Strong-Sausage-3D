module

public import Packing.Checks

/-! Section 13, rows 13–16. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row13 : group 16 16 = some (138, 3015) := by decide +kernel

theorem row14 : group 17 17 = some (159, 6020) := by decide +kernel

theorem row15 : group 18 19 = some (190, 8017) := by decide +kernel

theorem row16 : group 20 24 = some (173, 8017) := by decide +kernel

end Liu.Checks.Rows
