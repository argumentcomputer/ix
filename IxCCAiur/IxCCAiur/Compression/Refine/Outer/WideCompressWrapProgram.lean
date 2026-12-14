import Ix.Cert.MultiStarkSource.Source
import IxCCAiur.Compression.Refine.Outer.ExtraFunctionsTransfer

/-! # The prepared wide statement-root wrapper (`Refine.Outer.WideCW`)

`MultiStark.compressWrapProgram` is the recursive verifier's program with the module
`CompressWrap` appended (`MultiStark/MultiStark/Program.lean`); its entry point
`CompressWrap::verify_root` is hop 1 of the shipped `lean-tiling2-v1` ladder.

`#wide_cw_program` prepares it as `Aiur.Modules.prepare` does
(`MultiStarkSource.Elab.prepareProgram`), **checks** that the prepared program is the prepared
recursive verifier (`MultiStarkSource.Recursion.program`) with exactly two functions appended,
`CompressWrap::statement_bytes` and `CompressWrap::verify_root`, and no other declaration
changed, and emits those two functions as the constants
`Refine.Outer.WideCW.CompressWrap.{statement_bytes, verify_root}`. The command fails if the
prepared program has another shape, so `WideCW.program` below is the prepared program by
construction and not a transcription of it.

* `WideCW.program`, `WideCW.source`, `WideCW.W`, `WideCW.Matches`: the prepared program, its
  checked source and world, and the deployed preparation (as `MultiStarkSource.Recursion.Matches`).
* `WideCW.CompressWrap.{statement_bytes, verify_root}.lookup`: the two functions resolve.
* `wcw_to_rec_agree`, `wcw_to_rec_obs`: every derivation in `WideCW.W` of a symbol other than the
  two added functions is a derivation in `MultiStarkSource.Recursion.W` with the same call
  trace (`ExtraFns.agree_of_extraFunctions`, one evaluated check over the verifier's bodies). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.WideCWElab
open Lean Elab Command
open Aiur

/-- The prepared wide statement-root wrapper, and the tables its assembly carries. -/
def compressWrap :
    Except String (Generic.Source MultiStark.F × List (Generic.Table MultiStark.F)) :=
  MultiStarkSource.Elab.prepareProgram MultiStark.compressWrapProgram "CompressWrap::verify_root"

/-- **The two functions the wrapper adds to the recursive verifier.** Fails unless the prepared
wrapper is the prepared recursive verifier with `CompressWrap::statement_bytes` and
`CompressWrap::verify_root` appended, in this order, every other declaration unchanged, and its
static tables the byte-table generator's. -/
def addedFunctions :
    Except String (Generic.Function MultiStark.F × Generic.Function MultiStark.F) := do
  let (source, tables) ← compressWrap
  MultiStarkSource.Elab.checkTables source.program.tables tables
  let (recSource, _) ← MultiStarkSource.Elab.recursion
  let fs := source.program.functions
  let recFs := recSource.program.functions
  let n := recFs.length
  let isAdded (f : Generic.Function MultiStark.F) : Bool :=
    f.name == "CompressWrap::statement_bytes" || f.name == "CompressWrap::verify_root"
  unless fs.length == n + 2 && fs.take n == recFs do
    let names := fs.map (·.name)
    let stmtAt := names.findIdx (· == "CompressWrap::statement_bytes")
    let rootAt := names.findIdx (· == "CompressWrap::verify_root")
    let othersInOrder := fs.filter (fun f => !isAdded f) == recFs
    let missing := (recFs.filter fun f => !fs.contains f).map (·.name)
    let extra := (fs.filter fun f => !isAdded f && !recFs.contains f).map (·.name)
    throw ("the prepared wrapper is not the recursive verifier with two functions appended: " ++
      s!"{fs.length} functions against {n}; statement_bytes at {stmtAt}, verify_root at " ++
      s!"{rootAt}; the other functions are the verifier's in order: {othersInOrder}; " ++
      s!"verifier functions missing from the wrapper: {missing}; other wrapper functions " ++
      s!"missing from the verifier: {extra}")
  unless ({ source.program with functions := [] } : Generic.Program MultiStark.F) ==
      { recSource.program with functions := [] } do
    throw ("the prepared wrapper's declarations other than functions are not the " ++
      "recursive verifier's")
  match fs.drop n with
  | [stmt, root] =>
    unless stmt.name == "CompressWrap::statement_bytes" &&
        root.name == "CompressWrap::verify_root" do
      throw s!"the prepared wrapper appends {stmt.name} and {root.name}"
    return (stmt, root)
  | _ => throw "the prepared wrapper does not append two functions"

private def emit (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
  liftCoreM <| addAndCompile (.defnDecl {
    name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
  liftCoreM <| enableRealizationsForConst name

private def emitAdded [ToExpr MultiStark.F] (ns : Name)
    (stmt root : Generic.Function MultiStark.F) : CommandElabM Unit := do
  let functionType := mkApp (mkConst ``Generic.Function) (mkConst ``MultiStark.F)
  emit (MultiStarkSource.Elab.functionName ns stmt.name) functionType (toExpr stmt)
  emit (MultiStarkSource.Elab.functionName ns root.name) functionType (toExpr root)

/-- `#wide_cw_program` emits the two functions of `addedFunctions` under `Refine.Outer.WideCW`. -/
elab "#wide_cw_program" : command => Modules.Frontend.uncounted do
  let (stmt, root) ← ofExcept addedFunctions
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : MultiStark.F => x.val))
  @emitAdded quoteField `Refine.Outer.WideCW stmt root

end Refine.Outer.WideCWElab

#wide_cw_program

namespace Refine.Outer.WideCW
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)

/-- The functions the wrapper adds to the recursive verifier. -/
def added : List (Generic.Function F) := [CompressWrap.statement_bytes, CompressWrap.verify_root]

theorem stmt_name : CompressWrap.statement_bytes.name = "CompressWrap::statement_bytes" := rfl

theorem root_name : CompressWrap.verify_root.name = "CompressWrap::verify_root" := rfl

theorem added_names :
    added.map (·.name) = ["CompressWrap::statement_bytes", "CompressWrap::verify_root"] := by
  simp only [added, List.map_cons, List.map_nil, stmt_name, root_name]

/-- **The prepared `MultiStark.compressWrapProgram`**: the prepared recursive verifier with the
two functions of the module `CompressWrap` appended (checked by `#wide_cw_program`). -/
def program : Generic.Program F :=
  ConstIndep.withFunctions MultiStarkSource.Recursion.program
    (MultiStarkSource.Recursion.program.functions ++ added)

/-- The prepared wrapper's source. -/
def source : Generic.Source F := ⟨program, IxVM_A.coreTables, IxVM_A.tablesChecked⟩

/-- The world of the prepared wrapper's source semantics. -/
abbrev W : SourceSemantics.World F := source.world

/-- **The deployed preparation** of the wide statement-root wrapper: its prepared program is
`program` and its static tables are the byte tables. -/
def Matches (prepared : Modules.Prepared MultiStark.compressWrapProgram) : Prop :=
  prepared.environment.source.program = program ∧
    prepared.environment.source.tables = IxVM_A.coreTables

/-- **A matching preparation's source is `source`.** -/
theorem Matches.source_eq {prepared : Modules.Prepared MultiStark.compressWrapProgram}
    (m : Matches prepared) : prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq {prepared : Modules.Prepared MultiStark.compressWrapProgram}
    (m : Matches prepared) : prepared.environment.source.world = W := by
  rw [m.source_eq]

/-! ## The two added functions resolve -/

private theorem rec_no_stmt :
    MultiStarkSource.Recursion.program.functions.all
      (fun g => g.name != "CompressWrap::statement_bytes") = true := by
  decide +kernel

private theorem rec_no_root :
    MultiStarkSource.Recursion.program.functions.all
      (fun g => g.name != "CompressWrap::verify_root") = true := by
  decide +kernel

private theorem findFunction?_added {f : Generic.Function F} {name : String}
    (hrec : MultiStarkSource.Recursion.program.functions.all (fun g => g.name != name) = true)
    (hf : added.find? (·.name == name) = some f) :
    program.findFunction? name = some f := by
  show (MultiStarkSource.Recursion.program.functions ++ added).find? (·.name == name) = some f
  have hnone : MultiStarkSource.Recursion.program.functions.find? (·.name == name) = none := by
    rw [List.find?_eq_none]
    intro g hg hb
    have hne := List.all_eq_true.mp hrec g hg
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (beq_iff_eq.mp hb)
  rw [List.find?_append, hnone, Option.none_or]
  exact hf

private theorem find_stmt :
    added.find? (·.name == "CompressWrap::statement_bytes") =
      some CompressWrap.statement_bytes := by
  simp only [added, List.find?_cons, stmt_name, beq_self_eq_true]

private theorem find_root :
    added.find? (·.name == "CompressWrap::verify_root") = some CompressWrap.verify_root := by
  have hne : ("CompressWrap::statement_bytes" == "CompressWrap::verify_root") = false := by
    decide
  simp only [added, List.find?_cons, stmt_name, root_name, hne, beq_self_eq_true]

private theorem sourceFunction?_of_find {p : Generic.Program F} {f : Generic.Function F}
    {name : String} (hfind : p.findFunction? name = some f)
    (hplain : name.toByteArray.data.toList.head? ≠ some 36) (htypes : f.typeParams = []) :
    p.sourceFunction? name =
      some { types := [], params := f.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := f.body } := by
  have hsym : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    have := Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => Aiur.Generic.head_ne_of_bytes hplain)
    simpa [Instance.symbol] using this
  simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hfind, htypes, arguments, pure,
    Except.pure, bind, Except.bind]

theorem CompressWrap.statement_bytes.lookup :
    program.sourceFunction? "CompressWrap::statement_bytes" =
      some { types := [],
             params := CompressWrap.statement_bytes.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := CompressWrap.statement_bytes.body } :=
  sourceFunction?_of_find (findFunction?_added rec_no_stmt find_stmt) (by decide +kernel) rfl

theorem CompressWrap.verify_root.lookup :
    program.sourceFunction? "CompressWrap::verify_root" =
      some { types := [],
             params := CompressWrap.verify_root.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := CompressWrap.verify_root.body } :=
  sourceFunction?_of_find (findFunction?_added rec_no_root find_root) (by decide +kernel) rfl

end Refine.Outer.WideCW

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (Agree)

/-- The callee symbols other than the wrapper's two functions. -/
def IsNotWideCW (name : String) : Prop :=
  ExtraFns.NotAmong (WideCW.added.map (·.name)) name

/-- A plain symbol other than `CompressWrap::{statement_bytes, verify_root}`. -/
theorem isNotWideCW_plain {name : String}
    (h1 : name ≠ "CompressWrap::statement_bytes") (h2 : name ≠ "CompressWrap::verify_root")
    (hd : name.toByteArray.data.toList.head? ≠ some 36) : IsNotWideCW name := by
  refine ExtraFns.notAmong_plain ?_ hd
  rw [WideCW.added_names]
  simp [h1, h2]

private theorem rec_byteConsts_ok :
    ExtraFns.byteConstsLiteral MultiStarkSource.Recursion.source.program.consts = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem rec_bodies_ok :
    MultiStarkSource.Recursion.source.program.functions.all
      (fun f => ExtraFns.exprOk MultiStarkSource.Recursion.source.world
        (WideCW.added.map (·.name)) f.body) = true := by
  decide +kernel

/-- **The wide wrapper's world agrees with the recursive verifier's** on every symbol other
than the wrapper's two functions. -/
theorem wcw_to_rec_agree : Agree WideCW.W MultiStarkSource.Recursion.W IsNotWideCW :=
  ExtraFns.agree_of_extraFunctions (s₁ := WideCW.source) (s₂ := MultiStarkSource.Recursion.source)
    (extra := WideCW.added) rfl rfl rec_byteConsts_ok rec_bodies_ok

/-- A derivation in `WideCW.W` of a symbol other than the wrapper's two functions is one in
`MultiStarkSource.Recursion.W`, with the same call trace. -/
theorem wcw_to_rec_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn WideCW.W name args h r h' cs) (hnc : IsNotWideCW name) :
    ObsFn MultiStarkSource.Recursion.W name args h r h' cs :=
  MultiStarkSource.Transfer.ObsFn.transfer wcw_to_rec_agree ob hnc

/-- info: 'Refine.Outer.wcw_to_rec_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wcw_to_rec_obs

end Refine.Outer
