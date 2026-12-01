module

public import Lean
open Lean

/-!
Local stand-in for the comparison step of `lake comparator`, which needs Linux.

    lake env lean --run scripts/palomar/CompareConstants.lean <Challenge> <Solution> <theorem>...

Checks that each named theorem has the same statement in both modules, and that every constant
the challenge module declares and a statement reaches (through types and values) is the same
constant in the solution module's environment.  Constants the challenge only imports come from the
same Mathlib and are not compared.  It does not check axioms or replay proofs.
-/

def load (m : Name) : IO Environment :=
  importModules #[{module := m, importAll := true}] {} (loadExts := false)

def sameConst (a b : ConstantInfo) : Bool :=
  a.type == b.type && a.levelParams == b.levelParams &&
  a.value? (allowOpaque := true) == b.value? (allowOpaque := true) &&
  (match a, b with
   | .defnInfo _, .defnInfo _ | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _
   | .opaqueInfo _, .opaqueInfo _ | .quotInfo _, .quotInfo _ | .recInfo _, .recInfo _ => true
   | .inductInfo x, .inductInfo y => x.ctors == y.ctors && x.numParams == y.numParams
   | .ctorInfo x, .ctorInfo y => x.induct == y.induct && x.numFields == y.numFields
   | _, _ => false)

public def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let chalMod := args[0]!.toName
  let solMod := args[1]!.toName
  let targets := (args.drop 2).map String.toName
  let chal ← load chalMod
  let sol ← load solMod
  let some chalIdx := chal.getModuleIdx? chalMod | throw <| .userError "challenge module not loaded"
  let mut work : Array Name := #[]
  let mut bad := 0
  for t in targets do
    let some c := chal.find? t | throw <| .userError s!"missing in challenge: {t}"
    match sol.find? t with
    | none => IO.println s!"NOT IN SOLUTION: {t}"; bad := bad + 1
    | some s =>
      if c.type != s.type || c.levelParams != s.levelParams || !s.isTheorem then
        IO.println s!"STATEMENT MISMATCH: {t}"; bad := bad + 1
    work := work ++ c.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut reached := 0
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := chal.find? n | throw <| .userError s!"missing in challenge: {n}"
    if chal.getModuleIdxFor? n != some chalIdx then continue
    reached := reached + 1
    match sol.find? n with
    | none => IO.println s!"NOT IN SOLUTION: {n}"; bad := bad + 1
    | some s => if !sameConst c s then IO.println s!"MISMATCH: {n}"; bad := bad + 1
    work := work ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then work := work ++ v.getUsedConstants
    if let .inductInfo x := c then work := work ++ x.ctors.toArray
  IO.println s!"{chalMod} vs {solMod}: {targets.length} theorems, {reached} challenge constants compared, {bad} problems"
  return if bad == 0 then 0 else 1
