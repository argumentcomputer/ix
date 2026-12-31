import Ix.Cert.MultiStarkSource.Source
import Aiur.Generic.LookupFacts

/-! # The prepared wide statement-root wrapper (`MultiStarkSource.WideCW`)

`MultiStark.compressWrapProgram` is the recursive verifier's program with the module
`CompressWrap` appended (`MultiStark/MultiStark/Program.lean`); its entry point
`CompressWrap::verify_root` is hop 1 of the shipped `lean-tiling2-v1` ladder.

`#wide_cw_program` prepares it as `Aiur.Modules.prepare` does
(`MultiStarkSource.Elab.prepareProgram`), **checks** that the prepared program is the prepared
recursive verifier (`MultiStarkSource.Elab.recursion`, which `#multistark_program recursion`
emits as `MultiStarkSource.Recursion.program`) with exactly two functions appended,
`CompressWrap::statement_bytes` and `CompressWrap::verify_root`, and no other declaration
changed, and emits those two functions as the constants
`MultiStarkSource.WideCW.CompressWrap.{statement_bytes, verify_root}`. The command fails if the
prepared program has another shape.

* `WideCW.program`, `WideCW.source`, `WideCW.W`: the prepared program
  (`MultiStarkSource.Recursion.program` with the two functions appended), its checked source and
  its world.
* `WideCW.Matches`: the deployed preparation, as `MultiStarkSource.Recursion.Matches`. It is a
  hypothesis of the theorems that use it; `Scripts/CheckWideHopPins.lean` evaluates it (`matches`)
  on `Aiur.Modules.prepare MultiStark.compressWrapProgram`.
* `WideCW.CompressWrap.{statement_bytes, verify_root}.lookup`: the two functions resolve.

The refinement of the entry is in `IxCCAiur.Compression.Refine.Outer.WideCompressWrapTransfer`
and `…WideCompressWrapRefines`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace MultiStarkSource.WideCWElab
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

private def emitAdded (quoteField : ToExpr MultiStark.F) (ns : Name)
    (stmt root : Generic.Function MultiStark.F) : CommandElabM Unit := do
  let quoteFn : Generic.Function MultiStark.F → Lean.Expr :=
    letI : ToExpr MultiStark.F := quoteField
    toExpr
  let functionType := mkApp (mkConst ``Generic.Function) (mkConst ``MultiStark.F)
  emit (MultiStarkSource.Elab.functionName ns stmt.name) functionType (quoteFn stmt)
  emit (MultiStarkSource.Elab.functionName ns root.name) functionType (quoteFn root)

/-- `#wide_cw_program` emits the two functions of `addedFunctions` under `MultiStarkSource.WideCW`. -/
elab "#wide_cw_program" : command => Modules.Frontend.uncounted do
  let (stmt, root) ← ofExcept addedFunctions
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : MultiStark.F => x.val))
  emitAdded quoteField `MultiStarkSource.WideCW stmt root

end MultiStarkSource.WideCWElab

#wide_cw_program

namespace MultiStarkSource.WideCW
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
  { MultiStarkSource.Recursion.program with
    functions := MultiStarkSource.Recursion.program.functions ++ added }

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

end MultiStarkSource.WideCW
