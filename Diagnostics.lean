module

public import Packing.Checks
meta import Packing.Checks

/-!
Five standalone computational regression tests. Neither main proof imports this file. The
global_table result reports statistics. A separate integer certificate proves the global
inequality.
-/
@[expose] public section
namespace Liu.Checks
theorem flux_ok : flux = true := by native_decide
theorem geometry_ok : geometry = true ∧ geometryExtra = true := by native_decide
theorem common_ok : common = true := by native_decide
theorem large_ok : largeN = true := by native_decide
theorem global_table : globalRows = some (17697,1300,20,6) := by native_decide
end Liu.Checks
