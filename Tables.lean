module

import Packing.Checks
meta import Packing.Checks

/-! Print the numerical tables. Each floor is in millionths. -/
open Liu.Checks

#eval show IO Unit from do
  IO.println s!"flux {flux}, geometry {geometry}, extra {geometryExtra}, common {common}, large {largeN}"
  let some rows := localRows | throw (IO.userError "local calculation failed")
  for ((n,last),(count,low)) in groups.zip rows do
    IO.println s!"local {n} {last} leaves {count} floor {low}"
  let some (count,low,n,j) := globalRows | throw (IO.userError "global calculation failed")
  IO.println s!"global cases {count} minimum in millionths and n, j ({low}, {n}, {j})"
