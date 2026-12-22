module

public import Packing.Checks

/-! Section 13, rows 17–20. Each row reduces independently. Sequential checks within the group limit memory use. -/
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 64000
namespace Liu.Checks.Rows

theorem row17 : group 25 29 = some (146, 8068) := by decide +kernel

theorem row18 : group 30 39 = some (142, 8039) := by decide +kernel

theorem row19 : group 40 59 = some (136, 8044) := by decide +kernel

theorem row20 : group 60 99 = some (128, 8006) := by decide +kernel

end Liu.Checks.Rows
