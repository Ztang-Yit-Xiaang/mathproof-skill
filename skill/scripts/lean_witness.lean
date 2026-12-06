/-
Satisfiability goal for a frozen statement, and the check of a witness for it (S2.4.T1).

    lean --run lean_witness.lean goal NAME OUT.json
    lean --run lean_witness.lean check NAME DECL MODE OUT.json

The goal is generated from the claim theorem's type, never written by hand. Take the binders of
`NAME : ∀ (x₁ : A₁) … (xₙ : Aₙ), C` up to the first type that is not a `∀`, without unfolding
anything. The goal is `∃ (x₁ : A₁), … ∃ (xₙ : Aₙ), True`: some choice of every variable,
instance, and hypothesis exists, so the hypotheses can all hold at once. Universe parameters are
set to 0, so the witness is found among small types. A statement whose conclusion `C` is `False`
has no goal: its last hypothesis is the claim's real content, and it should be stated with `¬`.

`goal` loads the compiled Challenge, with its extensions on so the goal prints with Mathlib's
notation, and writes the goal and the binders. Each binder has its name, printed type, binder kind
(`explicit`, `implicit`, `strict-implicit`, `instance`), whether its type is a `Prop`, and
`local_head`: whether its type is headed by a constant the Challenge defines, such as a class
standing for a cited theorem. The printed goal is for the person or agent that
writes the witness; nothing trusts it.

`check` loads the compiled `Witness` module with extensions off, so nothing it defines can change
how this file runs. It checks:

- `NAME` is a theorem declared by the `Challenge` module;
- `Witness` imports only `Challenge` and modules under `Mathlib` (and Lean's own `Init`);
- `DECL` is a theorem declared by `Witness`, with no universe parameters;
- with `MODE` `satisfiable`, the type of `DECL` is definitionally the generated goal, and with
  `vacuous`, its negation;
- every axiom `DECL` uses is `propext`, `Classical.choice`, or `Quot.sound`, from core Lean, so a
  `sorry` or a new axiom fails.

It writes `{"result": "pass" | "fail", "problem", "goal", "axioms"}` and exits 0, or exits 2 if it
could not run. A witness shows the hypotheses are consistent. It does not show the theorem is
non-trivial, or that its proof is not circular.
-/
import Lean

open Lean Meta

namespace LeanWitness

def coreAxioms : List (Name × String) :=
  [(`propext, "forall {a : Prop} {b : Prop}, (Iff a b) -> (Eq.{1} Prop a b)"),
   (`Classical.choice, "forall {α : Sort.{u}}, (Nonempty.{u} α) -> α"),
   (`Quot.sound, "forall {α : Sort.{u}} {r : α -> α -> Prop} {a : α} {b : α}, (r a b) -> (Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b))")]

def coreContext : Core.Context := { fileName := "<lean_witness>", fileMap := default, maxHeartbeats := 0 }

def runMeta (env : Environment) (m : MetaM α) (options : Options := {}) : IO α := do
  let core : CoreM α := m.run' {}
  return (← core.toIO { coreContext with options } { env := env }).1

partial def stripMData (e : Expr) : Expr :=
  e.replace fun e => if e.isMData then some (stripMData e.consumeMData) else none

/-- The claim's type with universe parameters set to 0. -/
def claimType (ci : ConstantInfo) : Expr :=
  stripMData (ci.type.instantiateLevelParams ci.levelParams (ci.levelParams.map fun _ => Level.zero))

/-- The same term with every binder explicit, so `∃ (x : A), _` prints as it is written. -/
partial def explicitBinders (e : Expr) : Expr :=
  e.replace fun
    | .lam n t b _ => some (.lam n (explicitBinders t) (explicitBinders b) .default)
    | _ => none

/-- `∃ x₁, … ∃ xₙ, True` over the binders of `type`, and the binders as JSON.
Fails if the conclusion is `False`. -/
def goalOf (type : Expr) : MetaM (Expr × Array Json) :=
  forallTelescope type fun xs body => do
    if body.consumeMData.isConstOf ``False then
      throwError "the statement concludes False; state it with ¬ so its last hypothesis is not taken for a hypothesis"
    let env ← getEnv
    let challenge := env.getModuleIdx? `Challenge
    let mut binders := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      -- The binder's type is headed by a constant the statement itself defines (a class or a
      -- predicate of its preamble), not one from a pinned library.
      let head := decl.type.consumeMData.getAppFn
      let localHead := head.isConst && challenge.isSome && env.getModuleIdxFor? head.constName! == challenge
      let info := match decl.binderInfo with
        | .default => "explicit" | .implicit => "implicit"
        | .strictImplicit => "strict-implicit" | .instImplicit => "instance"
      binders := binders.push (Json.mkObj
        [("name", toJson (toString decl.userName.eraseMacroScopes)), ("type", toJson (toString (← ppExpr decl.type))),
         ("binder", toJson info), ("prop", toJson (← isProp decl.type)), ("local_head", toJson localHead)])
    let goal ← xs.foldrM (init := mkConst ``True) fun x acc => do
      mkAppM ``Exists #[← mkLambdaFVars #[x] acc]
    return (explicitBinders goal, binders)

def challengeClaim (env : Environment) (name : Name) : Except String ConstantInfo := do
  let some idx := env.getModuleIdx? `Challenge | throw "the Challenge module did not load"
  let some ci := env.find? name | throw s!"{name} is not declared"
  unless ci matches .thmInfo _ do throw s!"{name} is not a theorem"
  unless env.getModuleIdxFor? name == some idx do throw s!"{name} is not declared by the Challenge"
  return ci

def writeReport (out : String) (fields : List (String × Json)) : IO Unit :=
  IO.FS.writeFile out (Json.mkObj fields).compress

unsafe def runGoal (name : Name) (out : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Challenge }] {} (trustLevel := 0) (loadExts := true)
  match challengeClaim env name with
  | .error problem => writeReport out [("problem", toJson problem)]; return 1
  | .ok ci =>
    try
      let (text, binders) ← runMeta env (options := ({} : Options).setBool `pp.funBinderTypes true) do
        let (goal, binders) ← goalOf (claimType ci)
        return (toString (← ppExpr goal), binders)
      writeReport out [("goal", toJson text), ("binders", toJson binders)]
      return 0
    catch err =>
      writeReport out [("problem", toJson (toString err))]
      return 1

/-- The first problem with the witness, or none. -/
def witnessProblem (env : Environment) (goal : Expr) (decl : Name) (mode : String) : MetaM (Option String) := do
  let some widx := env.getModuleIdx? `Witness | return some "the Witness module did not load"
  let mod := env.header.moduleData[widx.toNat]!
  for imp in mod.imports do
    unless imp.module == `Challenge || imp.module.getRoot == `Mathlib || imp.module.getRoot == `Init do
      return some s!"the witness imports {imp.module}; only Challenge and Mathlib are allowed"
  let some wi := env.find? decl | return some s!"{decl} is not declared"
  unless wi matches .thmInfo _ do return some s!"{decl} is not a theorem"
  unless env.getModuleIdxFor? decl == some widx do return some s!"{decl} is not declared by the witness file"
  unless wi.levelParams.isEmpty do return some s!"{decl} has universe parameters; state the witness at universe 0"
  let expected ← match mode with
    | "satisfiable" => pure goal
    | "vacuous" => pure (mkNot goal)
    | _ => return some s!"unknown mode {mode}"
  unless ← withTransparency .default (isDefEq (stripMData wi.type) expected) do
    return some s!"the type of {decl} is not the generated {if mode == "vacuous" then "negated goal" else "goal"}"
  for ax in ← collectAxioms decl do
    let allowed := coreAxioms.any fun (n, want) => n == ax &&
      match env.find? ax with
      | some (.axiomInfo v) => toString v.type == want
          && env.getModuleIdxFor? ax != some widx && env.getModuleIdxFor? ax != env.getModuleIdx? `Challenge
      | _ => false
    unless allowed do
      return some s!"{decl} uses the axiom {ax}"
  return none

def checkWitness (env : Environment) (name decl : Name) (mode : String) : MetaM (Option String × String × Array Name) := do
  match challengeClaim env name with
  | .error problem => return (some problem, "", #[])
  | .ok ci =>
    let (goal, _) ← goalOf (claimType ci)
    let goalText := toString (← ppExpr goal)
    let problem ← witnessProblem env goal decl mode
    let axioms ← if (env.find? decl).isSome then collectAxioms decl else pure #[]
    return (problem, goalText, axioms)

unsafe def runCheck (name decl : Name) (mode out : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Witness }] {} (trustLevel := 0) (loadExts := false)
  try
    let (problem, goal, axioms) ← runMeta env (checkWitness env name decl mode)
    writeReport out
      [("result", toJson (if problem.isNone then "pass" else "fail")), ("problem", toJson problem),
       ("goal", toJson goal), ("axioms", toJson (axioms.map toString))]
    return 0
  catch err =>
    writeReport out [("result", toJson "fail"), ("problem", toJson (toString err)), ("goal", toJson ""),
                     ("axioms", toJson ([] : List String))]
    return 0

end LeanWitness

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["goal", name, out] => LeanWitness.runGoal name.toName out
  | ["check", name, decl, mode, out] => LeanWitness.runCheck name.toName decl.toName mode out
  | _ =>
    IO.eprintln "usage: see the comment at the top of lean_witness.lean"
    return 2
