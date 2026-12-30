import LevyIntegration
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`LevyIntegration).isPrefixOf m do continue
    IO.println s!"MODULE {m}"
    for ci in md.constants do
      if let .axiomInfo _ := ci then throwError "project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"HELPER {m} {ci.name}"
        continue
      let kind := if ci.isTheorem then "THEOREM" else "OTHER"
      IO.println s!"{kind} {m} {ci.name}"
