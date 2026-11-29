/- File-based proof feedback for mathproof lean try. No verification result is recorded.
   lake env lean --run lean_try.lean FILE OUT.json -/
import Lean

open Lean Lean.Elab

namespace LeanTry

def goalJson (fileMap : FileMap) (stx : Syntax) (goal : String) : Json :=
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  Json.mkObj [("line", toJson pos.line), ("column", toJson pos.column), ("goal", toJson goal)]

def goalsAt (ctx : ContextInfo) (info : Info) : IO (Array (Nat × Json)) := do
  match info with
  | .ofTacticInfo i =>
    unless i.stx matches `(tactic| sorry) do return #[]
    let before := { ctx with mctx := i.mctxBefore }
    -- `sorry` closes only the main goal, so that is the goal it marks.
    let goal ← before.ppGoals (i.goalsBefore.take 1)
    return #[(i.stx.getPos?.getD 0 |>.byteIdx, goalJson ctx.fileMap i.stx (toString goal))]
  | .ofTermInfo i =>
    if i.stx.getKind != ``Parser.Term.sorry then return #[]
    let some expected := i.expectedType? | return #[]
    let goal ← ctx.runMetaM i.lctx do
      let mvar ← Meta.mkFreshExprMVar expected
      return toString (← Meta.ppGoal mvar.mvarId!)
    return #[(i.stx.getPos?.getD 0 |>.byteIdx, goalJson ctx.fileMap i.stx goal)]
  | _ => return #[]

unsafe def run (file out : String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let options := ({} : Options).setBool `autoImplicit false
    |>.setBool `relaxedAutoImplicit false
    |>.setBool `Elab.async false
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header options messages inputCtx
  let state ← IO.processCommands inputCtx parserState (Command.mkState env messages options)
  let mut messages := #[]
  for message in state.commandState.messages.toList do
    messages := messages.push (← message.toJson)
  let mut goals : Array (Nat × Json) := #[]
  for tree in state.commandState.infoState.trees do
    let found ← tree.collectNodesBottomUpM fun ctx info _ children => do
      return (← goalsAt ctx info).toList ++ children
    goals := goals ++ found.toArray
  goals := goals.qsort fun a b => a.1 < b.1
  -- A syntax node may have several elaboration records; report each source marker once.
  let mut unique : Array Json := #[]
  let mut previous : Option Nat := none
  for (pos, goal) in goals do
    if previous != some pos then unique := unique.push goal
    previous := some pos
  IO.FS.writeFile out (Json.mkObj [("messages", toJson messages), ("goals", toJson unique)]).compress

end LeanTry

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [file, out] => LeanTry.run file out; return 0
  | _ => IO.eprintln "usage: lean_try.lean FILE OUT.json"; return 2
