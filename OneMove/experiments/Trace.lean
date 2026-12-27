import Lean
open Lean

/- Read-only inspection of project dependencies in the compiled proof.
   Read only the final entry and the base used in Replay.lean. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init},{module := `Std}] {} 0
  let source ← importModules #[{module := `Joint}] {} 0
  for (n,ci) in source.constants do
    if (base.find? n).isSome then continue
    let mut deps := #[]
    for k in ci.getUsedConstantsAsSet do
      if (base.find? k).isNone then deps := deps.push k
    let names := (deps.qsort Name.lt).toList.map (fun k => toString k)
    IO.println s!"{n}\t{String.intercalate "\t" names}"
