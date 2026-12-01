module

public import Lean
open Lean

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"

/-- usage: declclosure <module> <projectPrefix> <target>...
Prints one line per project constant reached from the targets' types, following types and values
of project constants transitively. -/
public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mod := args[0]!.toName
  let pre := args[1]!.toName
  let targets := (args.drop 2).map String.toName
  let env ← importModules #[{module := mod, importAll := true}] {} (loadExts := true)
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => mod
  let isProj (m : Name) : Bool := pre.isPrefixOf m || m == mod
  let mut work : Array Name := #[]
  for t in targets do
    match env.find? t with
    | none => throw <| .userError s!"missing target {t}"
    | some c => work := work ++ c.type.getUsedConstants
  let mut seen : NameSet := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => IO.println s!"MISSING\t{n}"
    | some c =>
      let m := modOf n
      if !isProj m then
        if (`TauCeti).isPrefixOf m then IO.println s!"TAUCETI\t{n}\t{m}"
        continue
      let rng := match declRangeExt.find? (level := .server) env n with
        | some r => s!"{r.range.pos.line}\t{r.range.endPos.line}"
        | none => "-\t-"
      let vis := if isPrivateName n then "private" else "public"
      IO.println s!"C\t{n}\t{m}\t{kindOf c}\t{rng}\t{vis}"
      work := work ++ c.type.getUsedConstants
      if let some v := c.value? (allowOpaque := true) then work := work ++ v.getUsedConstants
      match c with
      | .inductInfo x => work := work ++ x.ctors.toArray
      | _ => pure ()
  return 0
