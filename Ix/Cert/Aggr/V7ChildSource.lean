import Ix.Cert.Aggr.V7ChildDecls

set_option autoImplicit false

namespace Ix.Cert.Aggr.V7Child
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)

/-- Match by lookup, checking complete function bodies including parameter and result types. -/
def checkFns (s : Source F) (p : Generic.Program F) : Bool :=
  p.functions.all fun f => s.program.findFunction? f.name == some f

/-- The shared decoder and one of the two deployed dispatchers must match. -/
def check (s : Source F) : Bool :=
  checkFns s Decls.program && (checkFns s Dynamic.program || checkFns s Fixed.program)

/-- The actual world in which the evaluations take place. -/
structure Checked where
  src : Source F
  valid : check src = true

abbrev W (s : Checked) := s.src.world

theorem common (s : Checked) : checkFns s.src Decls.program = true := by
  have h := s.valid
  simp only [check, Bool.and_eq_true] at h
  exact h.1

theorem variants (s : Checked) :
    checkFns s.src Dynamic.program = true ∨ checkFns s.src Fixed.program = true := by
  have h := s.valid
  simp only [check, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.2

/-- A closure resolved in the selected declarations is exactly the closure that the
actual source prepares. -/
theorem checkedLookup {s : Checked} {name : String} {sf : SourceFunction F}
    {p : Generic.Program F} (valid : checkFns s.src p = true)
    (h : p.sourceFunction? name = some sf) :
    s.src.program.sourceFunction? name = some sf := by
  unfold Program.sourceFunction? at h ⊢
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => simp [hsym] at h
  | some sym =>
    cases hf : p.findFunction? sym.name with
    | none => simp [hsym, hf] at h
    | some f =>
      have mem : f ∈ p.functions := List.mem_of_find?_eq_some hf
      have hname : f.name = sym.name := by
        have ok := List.find?_some hf
        exact eq_of_beq ok
      have actual := eq_of_beq (List.all_eq_true.mp valid f mem)
      rw [hname] at actual
      simpa only [hsym, hf, actual, bind, Option.bind] using h

theorem checkedFunctionInv {s : Checked} {name : String} {sf : SourceFunction F}
    {p : Generic.Program F} (valid : checkFns s.src p = true)
    (hfn : p.sourceFunction? name = some sf)
    (free : ControlLower.hasControl sf.body = false)
    {args : List (SourceValue F)} {calls : List (Call F)} {h h' : Heap F} {r : SourceValue F}
    (ob : ObsFn (W s) name args h r h' calls) :
    ObsExpr (W s) sf.types ((sf.params.map Prod.fst).zip args) sf.body h r h' calls :=
  ObsFn.function_inv (s := s.src) (checkedLookup (s := s) valid hfn) free ob

/-- Renderer for the existing kernel-checked Aiur inversion lemmas. -/
@[instance_reducible] def target (group : String) : Derive.Target F where
  toNat x := x.val
  fieldNamespace := "MultiStark"
  program := "Ix.Cert.Aggr.V7Child." ++ group
  source := "Ix.Cert.Aggr.V7Child." ++ group
  functionName symbol := (MultiStarkSource.Elab.functionName .anonymous symbol).toString
  mirrors := "Ix.Cert.Aggr.V7Child.Mirrors"
  obs := "Ix.Cert.Aggr.V7Child." ++ (if group == "Decls" then "Obs" else group ++ "Obs")
  obsGenerous := selected ++ fixedNames

/-- Only the syntax of the selected declarations is supplied to the renderer.
The proof of each path inverts `ObsFn` in the actual source using `checkedFunctionInv`. -/
def renderPaths (group : String) (p : Generic.Program F) : Except String (String × String) :=
  -- All expressions here come from explicitly selected functions, including
  -- controllers whose four sets of variable lookups exceed the default bound.
  letI : Derive.Target F := { target group with obsGenerous := p.functions.map (·.name) }
  let input : Generic.Source F := ⟨p, { functions := [] }, by decide⟩
  let paths := Derive.ObsExt.run ∅ input (fun _ => true)
  let ns := "Ix.Cert.Aggr.V7Child." ++ group
  let shared := (paths.sharedText F).replace
    ("/-- The prepared source's world. -/\nabbrev W : World F := " ++ ns ++ ".world") ""
  let accept := if group == "Decls" then "(common ctx)" else "branch"
  let text := ((paths.text F).replace
    ("ObsFn.function_inv (s := " ++ ns ++ ")") ("checkedFunctionInv " ++ accept)).replace
      "open MultiStark (F)" "open MultiStark (F)\nvariable {ctx : Checked}"
  let text := if group == "Decls" then text else text.replace "(ev : ObsFn W "
    ("(branch : checkFns ctx.src " ++ ns ++ ".program = true) (ev : ObsFn W ")
  let text := (text.replace "ObsFn W " "ObsFn (W ctx) ").replace "ObsExpr W " "ObsExpr (W ctx) "
  let text := text.replace "W.typed " "(W ctx).typed "
  -- Index both path and nested segment predicates by the checked source.
  let predicates := (text.splitOn "\n").filterMap fun line =>
    if line.startsWith "inductive " then (line.splitOn " ")[1]? else none
  let text := predicates.foldl (fun (code : String) name =>
    let path := name ++ " "
    ((code.replace ("inductive " ++ path) ("inductive " ++ path ++ "(ctx : Checked) ")).replace
      ("    " ++ path) ("    " ++ path ++ "ctx ")).replace
      (" : " ++ path) (" : " ++ path ++ "ctx ")) text
  if paths.skipped.isEmpty && paths.failures.isEmpty then
    .ok (shared, text)
  else
    .error s!"v7 paths: {paths.report}, {paths.failures}"

end Ix.Cert.Aggr.V7Child

open Ix.Cert.Aggr.V7Child in
run_cmd do
  for (group, prog) in [("Decls", Decls.program), ("Dynamic", Dynamic.program), ("Fixed", Fixed.program)] do
    letI : Aiur.Generic.Derive.Target MultiStark.F := target group
    Aiur.Generic.Derive.deriveLookup prog
    let (shared, text) ← Lean.ofExcept (renderPaths group prog)
    Aiur.Generic.Derive.elabText "v7 names" shared
    Aiur.Generic.Derive.elabText "v7 paths" text
