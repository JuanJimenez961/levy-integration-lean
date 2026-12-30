import LevyIntegration
import Lean.DeclarationRange
import Lean.Elab.Command
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless (`LevyIntegration).isPrefixOf m do continue
    for ci in md.constants do
      let some r ← findDeclarationRanges? ci.name | continue
      let n := privateToUserName ci.name
      let kind := if ci.isTheorem then "thm" else "other"
      let vis := if isPrivateName ci.name then "private" else "public"
      IO.println s!"{m}\t{r.range.pos.line}\t{r.selectionRange.pos.line}\t{n}\t{kind}\t{vis}"
      seen := seen + 1
  logInfo m!"Found {seen} declarations with ranges"
