import Lean.Replay

open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let lib ← importModules #[{module := `LevyIntegration}] {}
  let mut parents := #[]
  for m in lib.header.moduleNames, md in lib.header.moduleData do
    unless (`LevyIntegration).isPrefixOf m do continue
    for dependency in md.imports do
      unless (`LevyIntegration).isPrefixOf dependency.module do
        parents := parents.push ({module := dependency.module} : Import)
  let base ← importModules parents {}
  let mut ds : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in lib.constants.toList do
    let some idx := lib.getModuleIdxFor? n | continue
    let m := lib.header.moduleNames[idx.toNat]!
    unless (`LevyIntegration).isPrefixOf m do continue
    if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom {n}"
    if ci.isUnsafe || ci.isPartial then
      unless [`LevyIntegration.Noise.upper._unsafe_rec, `LevyIntegration.pastGrid._unsafe_rec].contains n do
        throw <| IO.userError s!"unexpected helper {n}"
      IO.println s!"Excluded compiler helper {n}"
      continue
    if (base.find? n).isSome then throw <| IO.userError s!"already defined {n}"
    ds := ds.insert n ci
  let _ ← base.toKernelEnv.replay ds
  IO.println s!"Replayed {ds.size} declarations into a kernel without project declarations"
