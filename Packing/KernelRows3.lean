module

public import Packing.Checks

/-! Section 13, rows 9–12. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row9 : group 12 12 = some (152, 135) := by decide +kernel

theorem row10 : group 13 13 = some (186, 3008) := by decide +kernel

theorem row11 : group 14 14 = some (156, 3001) := by decide +kernel

theorem row12 : group 15 15 = some (144, 3071) := by decide +kernel

end Liu.Checks.Rows
