import MultiStark.StarkShrinkNarrow
import Ix.Cert.MultiStarkSource.Elab
import Ix.Cert.MultiStarkSource.Source
import Ix.Cert.MultiStarkSource.Lookup
import Aiur.Generic.Derive.Elab
import Aiur.Generic.Derive.Obs
import Aiur.Generic.Refinement.Obs
import Aiur.Generic.Derive.MirrorOverrides
import Aiur.Library.U8.StaticTables

/-! # Prepared `StarkShrinkNarrow.recursionProgram`, lookup facts, and shared `Obs` names

Core shard of `IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowProgram`.

Emits `Refine.Outer.NarrowRec` from `MultiStark.StarkShrinkNarrow.recursionProgram` sharing all
unchanged function definitions with `MultiStarkSource.Aggregate` (sharing `Blake3::g_function`
modulo `isInline := false`, with factored `Blake3::{take_u32,take4_u32,take_block}` and
tail-recursive `Blake3::{compress_rounds,compress}`) and all enums/structs/tables/maps/aliases/consts
definitionally with `MultiStarkSource.Recursion`.

Provides:
* `Refine.Outer.NarrowRec.{functions, program, source, W, Matches}` — prepared source world and
  deployment predicate (all 435 `defnInfo` constants verbatim identical to the monolith).
* `Refine.Outer.NarrowRec.{functionNames_nodup, <fn>.lookup}` — O(N) `mem_step`-backed lookup facts
  for all 24 targeted functions.
* `Refine.Outer.NarrowRec.Obs.{W, Names}` — shared world and instance-name normalization lemmas
  consumed by the 3 parallel `.obs` shard modules (`StarkShrinkNarrowObsPcsHelpers`,
  `StarkShrinkNarrowObsPcsEntry`, `StarkShrinkNarrowObsSv`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer.NarrowRecElab
open Lean Elab Command
open Aiur

def narrowObsPcsHelpers : List String := [
  "Pcs::fri_fold2_list",
  "Pcs::fri_fold4_list",
  "Pcs::fri_fold8",
  "Pcs::insert_at",
  "Pcs::flatten_ext_list",
  "Pcs::eval_final_poly",
  "Pcs::extract_log_arities",
  "Pcs::obs_log_arities",
  "Pcs::rollin",
  "Pcs::verify_query",
  "Pcs::verify_one_query",
  "Pcs::query_loop",
  "Pcs::verify_commit_multi"
]

def narrowObsPcsEntry : List String := [
  "Pcs::pcs_fri_verify"
]

def narrowObsSvNames : List String := [
  "StarkVerifier::rows_budget_le_8",
  "StarkVerifier::rows_budget_le_10",
  "StarkVerifier::rows_budget_le_preset",
  "StarkVerifier::assert_row_budget",
  "StarkVerifier::verify_shard",
  "StarkVerifier::verify_shards",
  "StarkVerifier::verify_batch",
  "StarkVerifier::verify_batch_at"
]

def narrowObsNames : List String :=
  narrowObsPcsHelpers ++ narrowObsPcsEntry ++ narrowObsSvNames

def narrowLookupNames : List String :=
  ["MultiStark::verify_multi_stark_proof",
   "Blake3::take_u32", "Blake3::take4_u32", "Blake3::take_block",
   "Blake3::compress_rounds", "Blake3::compress",
   "Blake3::finish", "Blake3::compress_chunks", "Blake3::compress_block",
   "Blake3::hash_blocks", "Blake3::hash"] ++ narrowObsNames

/-- The 2 functions (`Blake3::take_block`, `Blake3::compress`) whose bodies are refactored in
`Blake3Narrow` (`take_u32` / `take4_u32` and tail-recursive `compress_rounds`) and bridged
into `MultiStarkSource.Aggregate.W` by semantic override lemmas (with `cs' ⊆ cs`) rather than
syntactic body equality. -/
def blake3Overrides : List String :=
  ["Blake3::take_block", "Blake3::compress"]

/-- The 30 functions excluded from direct `SubWorld` transfer `NarrowRec.W → Aggregate.W`:
the modified/new functions (`Blake3Narrow` + `PcsMultiArity` + `StarkVerifierOuterHop`) plus
their transitive callers (`Blake3::{compress_chunks,compress_block,hash_blocks,hash,
verify_bytes_against,bytes_to_addr}`, `StarkVerifier::{verify_shards,verify_batch,verify_batch_at}`,
`MultiStark::verify_multi_stark_proof`). `Blake3::{take_block,compress}` are in `blake3Overrides`
rather than `narrowExcluded` so their callers (`StarkHash`, `Mmcs`, `Transcript`, `Pcs`) transfer
directly via semantic override with `cs' ⊆ cs`. -/
def narrowExcluded : List String :=
  ["MultiStark::verify_multi_stark_proof",
   "Blake3::take_u32", "Blake3::take4_u32", "Blake3::compress_rounds",
   "Blake3::g_channel_carrier", "Blake3::compress_channel_carrier", "Blake3::finish",
   "Blake3::compress_chunks", "Blake3::compress_block",
   "Blake3::hash_blocks", "Blake3::hash",
   "Blake3::verify_bytes_against", "Blake3::bytes_to_addr"] ++ narrowObsNames

private def emitNarrowWith [ToExpr MultiStark.F] (ns : Name) (program : Generic.Program MultiStark.F)
    (shared : List (Generic.Function MultiStark.F)) (sharedNs : Name) : CommandElabM Unit := do
  unless program.enums == MultiStarkSource.Recursion.enums &&
      program.structs == MultiStarkSource.Recursion.structs &&
      program.maps == MultiStarkSource.Recursion.maps &&
      program.aliases == MultiStarkSource.Recursion.aliases &&
      program.consts == MultiStarkSource.Recursion.consts do
    throwError "NarrowRec metadata differs from MultiStarkSource.Recursion"
  let mut sharedMap : Std.HashMap String (Generic.Function MultiStark.F) := {}
  for g in shared do
    if !sharedMap.contains g.name then
      sharedMap := sharedMap.insert g.name g
  let mut obsSet : Std.HashSet String := {}
  for n in narrowObsNames do
    obsSet := obsSet.insert n
  let fieldType := mkConst ``MultiStark.F
  let functionType := mkApp (mkConst ``Generic.Function) fieldType
  let emit1 (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
    liftCoreM <| addAndCompile (.defnDecl {
      name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
    liftCoreM <| enableRealizationsForConst name
  let mut functions : Array Lean.Expr := #[]
  for func in program.functions do
    let name := MultiStarkSource.Elab.functionName ns func.name
    let value := if obsSet.contains func.name then toExpr func
      else match sharedMap[func.name]? with
      | some g =>
        if g == func then
          mkConst (MultiStarkSource.Elab.functionName sharedNs func.name)
        else if g.typeParams == func.typeParams && g.params == func.params &&
            g.result == func.result && g.body == func.body then
          let gc := mkConst (MultiStarkSource.Elab.functionName sharedNs func.name)
          mkAppN (mkConst ``Generic.Function.mk) #[fieldType,
            mkProj ``Generic.Function 0 gc,
            mkProj ``Generic.Function 1 gc,
            mkProj ``Generic.Function 2 gc,
            mkProj ``Generic.Function 3 gc,
            mkProj ``Generic.Function 4 gc,
            toExpr func.isInline]
        else toExpr func
      | none => toExpr func
    emit1 name functionType value
    functions := functions.push (mkConst name)
  let functionList := functions.foldr
    (fun f tail => mkApp3 (mkConst ``List.cons [0]) functionType f tail)
    (mkApp (mkConst ``List.nil [0]) functionType)
  emit1 (ns.str "functions") (mkApp (mkConst ``List [0]) functionType) functionList
  let value := mkAppN (mkConst ``Generic.Program.mk) #[fieldType,
    mkConst (ns.str "functions"),
    mkConst ``MultiStarkSource.Recursion.enums,
    mkConst ``MultiStarkSource.Recursion.structs,
    mkConst ``Aiur.Library.U8.StaticTables.genericTables,
    mkConst ``MultiStarkSource.Recursion.maps,
    mkConst ``MultiStarkSource.Recursion.aliases,
    mkConst ``MultiStarkSource.Recursion.consts]
  emit1 (ns.str "program") (mkApp (mkConst ``Generic.Program) fieldType) value

private def emitNarrow (ns : Name) (program : Generic.Program MultiStark.F)
    (shared : List (Generic.Function MultiStark.F)) (sharedNs : Name) : CommandElabM Unit := do
  let quoteField ← liftTermElabM
    (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : MultiStark.F => x.val))
  @emitNarrowWith quoteField ns program shared sharedNs

elab "#narrow_recursion_program" : command => Modules.Frontend.uncounted do
  let (source, tables) ← ofExcept (MultiStarkSource.Elab.prepareProgram
    MultiStark.StarkShrinkNarrow.recursionProgram
    MultiStark.StarkShrinkNarrow.recursionEntry)
  ofExcept (MultiStarkSource.Elab.checkTables source.program.tables tables)
  emitNarrow `Refine.Outer.NarrowRec source.program
    MultiStarkSource.Aggregate.program.functions `MultiStarkSource.Aggregate

end Refine.Outer.NarrowRecElab

#narrow_recursion_program

namespace Refine.Outer.NarrowRec
open Aiur Aiur.Generic
open MultiStark (F)

/-- Prepared source of `MultiStark.StarkShrinkNarrow.recursionProgram`. -/
def source : Generic.Source F := ⟨program, IxVM.coreTables, IxVM.tablesChecked⟩

/-- Source semantics world of `MultiStark.StarkShrinkNarrow.recursionProgram`. -/
abbrev W : SourceSemantics.World F := source.world

/-- Deployed preparation matching `Refine.Outer.NarrowRec.program` and `IxVM.coreTables`. -/
def Matches (prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram) : Prop :=
  prepared.environment.source.program = program ∧
    prepared.environment.source.tables = IxVM.coreTables

theorem Matches.source_eq
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (m : Matches prepared) : prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (m : Matches prepared) : prepared.environment.source.world = W := by
  rw [m.source_eq]

theorem Matches.evalFn
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} (ev : prepared.EvalFn name args value heap) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.EvalFn W entry.resolved.name args [] value heap := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

theorem Matches.obsFn
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} {calls : List (SourceSemantics.Call F)}
    (ev : prepared.ObsFn name args value heap calls) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.ObsFn W entry.resolved.name args [] value heap calls := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

theorem tables_eq_aggr : source.tables = MultiStarkSource.Aggregate.source.tables := rfl
theorem tables_eq_rec : source.tables = MultiStarkSource.Recursion.source.tables := rfl
theorem enum_eq_rec : program.enum? = MultiStarkSource.Recursion.program.enum? := rfl
theorem world_constDepth_eq_rec : W.constDepth = MultiStarkSource.Recursion.W.constDepth := rfl
theorem world_typed_eq_rec : W.typed = MultiStarkSource.Recursion.W.typed := rfl

end Refine.Outer.NarrowRec

namespace Refine.Outer

theorem mem_step {α : Type} {a : α} {l l₀ : List α}
    (h : ∀ x ∈ a :: l, x ∈ l₀) : a ∈ l₀ ∧ ∀ x ∈ l, x ∈ l₀ :=
  ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem forall_mem_cons_intro {α : Type} {p : α → Prop} {a : α} {l : List α}
    (ha : p a) (hl : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl _)

theorem forall_mem_nil_intro {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ hx => nomatch hx

end Refine.Outer

namespace Refine.Outer.NarrowRecDerive
open Lean Elab Command
open Aiur.Generic

@[instance_reducible]
def narrowTarget : Derive.Target MultiStark.F where
  toNat x := x.val
  fieldNamespace := "MultiStark"
  program := "Refine.Outer.NarrowRec"
  source := "Refine.Outer.NarrowRec.source"
  functionName symbol := (MultiStarkSource.Elab.functionName .anonymous symbol).toString
  mirrors := "Refine.Outer.NarrowRec.Mirrors"
  obs := "Refine.Outer.NarrowRec.Obs"
  mirrorOverrides := Aiur.Generic.Derive.mirrorOverrides
  mirrorPairBind := ["UInt64::mul", "Goldilocks::eg_mul"]
  obsGenerous := NarrowRecElab.narrowObsNames

/-- Emits `Refine.Outer.NarrowRec.lookupMems` proving `f ∈ NarrowRec.functions` for every selected
function in a single O(N) `let`-shared suffix peel (zero `List.getElem_mem` WHNF reduction). -/
private def emitNarrowLookupMems (selected : List String) : CommandElabM (Array String) := do
  let nFns := Refine.Outer.NarrowRec.functions
  let fieldType := mkConst ``MultiStark.F
  let fnType := mkApp (mkConst ``Aiur.Generic.Function) fieldType
  let fnListType := mkApp (mkConst ``List [0]) fnType
  let fnsConst := mkConst ``Refine.Outer.NarrowRec.functions
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[fnType, fnListType, mkApp (mkConst ``List.instMembership [0]) fnType, fnsConst, x]
  let mkAllMem (curList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x fnType
      (mkArr
        (mkAppN (mkConst ``Membership.mem [0, 0])
          #[fnType, fnListType, mkApp (mkConst ``List.instMembership [0]) fnType, curList, mkBVar 0])
        (mkMem (mkBVar 1)))
      .default
  let fConsts : Array Lean.Expr := nFns.toArray.map fun f =>
    mkConst (MultiStarkSource.Elab.functionName `Refine.Outer.NarrowRec f.name)
  let mut fSuf : Array Lean.Expr :=
    Array.replicate (fConsts.size + 1) (mkApp (mkConst ``List.nil [0]) fnType)
  for i in [0:fConsts.size] do
    let j := fConsts.size - 1 - i
    fSuf := fSuf.set! j (mkApp3 (mkConst ``List.cons [0]) fnType fConsts[j]! fSuf[j + 1]!)
  let mut pickedIdx : Array Nat := #[]
  let mut pickedNames : Array String := #[]
  let mut idx := 0
  for f in nFns do
    if selected.contains f.name && f.typeParams.isEmpty && f.name.toList.head? != some '$' then
      pickedIdx := pickedIdx.push idx
      pickedNames := pickedNames.push f.name
    idx := idx + 1
  let thmType : Lean.Expr := pickedIdx.foldr
    (fun k tail => mkApp2 (mkConst ``And) (mkMem fConsts[k]!) tail)
    (mkConst ``True)
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildLets (i : Nat) (curH : Lean.Expr) (mems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < fConsts.size then
        let a := fConsts[i]
        let tail := fSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
          #[fnType, a, tail, fnsConst, curH]
        let stepTy := mkApp2 (mkConst ``And) (mkMem a) (mkAllMem tail)
        Meta.withLetDecl (`np ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left) #[mkMem a, mkAllMem tail, p]
          let nextH := mkAppN (mkConst ``And.right) #[mkMem a, mkAllMem tail, p]
          let body ← buildLets (i + 1) nextH (mems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let mut accProof : Lean.Expr := mkConst ``True.intro
        let mut accTy : Lean.Expr := mkConst ``True
        for k in pickedIdx.reverse do
          let mTy := mkMem fConsts[k]!
          accProof := mkAppN (mkConst ``And.intro) #[mTy, accTy, mems[k]!, accProof]
          accTy := mkApp2 (mkConst ``And) mTy accTy
        return accProof
    let idH := Lean.Expr.lam `x fnType
      (Lean.Expr.lam `hx (mkMem (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildLets 0 idH #[]
  liftCoreM <| addDecl (.thmDecl {
    name := `Refine.Outer.NarrowRec.lookupMems
    levelParams := []
    type := thmType
    value := proofVal
  })
  return pickedNames

private def narrowLookupText [Derive.Target MultiStark.F] (prog : Program MultiStark.F)
    (pickedNames : Array String) : String := Id.run do
  let fnNames := prog.functions.map (·.name)
  let mut facts : List String := []
  let mut proj := "lookupMems"
  for name in pickedNames do
    let leanName := Derive.functionName MultiStark.F name
    facts := facts ++ [s!"theorem {leanName}.lookup : program.sourceFunction? {Derive.q name} =\n" ++
      s!"    some \{ types := [], params := {leanName}.params.map fun (n, t) => (n, (t.subst []).toCore),\n" ++
      s!"           body := {leanName}.body } :=\n" ++
      s!"  Program.sourceFunction?_of_mem (f := {leanName}) functionNames_nodup\n" ++
      s!"    {proj}.1 (head_ne_of_bytes (by decide +kernel)) rfl\n"]
    proj := proj ++ ".2"
  let opening :=
    s!"namespace {Derive.Target.program MultiStark.F}\nopen Aiur.Generic\n\nset_option maxRecDepth 100000\nset_option cbv.maxSteps 1000000\n\n"
  let closing := "\n".intercalate facts ++ s!"\nend {Derive.Target.program MultiStark.F}\n"
  return opening ++
    s!"def functionKeys : List Nat := {Derive.listLines (fnNames.map fun n => toString (Aiur.Generic.nameKey n))}\n\n" ++
    "theorem functionKeys_eq : functions.map (fun f => nameKey f.name) = functionKeys := by decide +kernel\n\n" ++
    "theorem functionKeys_nodup : functionKeys.Nodup :=\n" ++
    "  nodup_of_sortedKeys (by cbv; decide +kernel)\n\n" ++
    "theorem functionNames_nodup : (functions.map (·.name)).Nodup :=\n" ++
    "  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, functionKeys_eq] using functionKeys_nodup)\n\n" ++
    closing

def elabNarrowObsBucket [Derive.Target MultiStark.F] (label : String)
    (names : List String) : CommandElabM Unit := do
  let table ← match Derive.Obs.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "narrow obs ({label}): {e}"
  let run := Derive.Obs.run table Refine.Outer.NarrowRec.source (fun n => names.contains n)
  unless run.failures.isEmpty && run.skipped.isEmpty &&
      run.derived.size == names.length do
    throwError "narrow obs ({label}): incomplete derivation (derived={run.derived.size}/{names.length}, skipped={run.skipped.toList}, failures={run.failures.toList})"
  Derive.elabText s!"narrow obs ({label})" (run.text MultiStark.F)

private def elabNarrowLookupAndObsShared [Derive.Target MultiStark.F] : CommandElabM Unit := do
  let picked ← emitNarrowLookupMems NarrowRecElab.narrowLookupNames
  let table ← match Derive.Obs.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "narrow obs (shared): {e}"
  let run := Derive.Obs.run table Refine.Outer.NarrowRec.source
    (fun n => NarrowRecElab.narrowObsNames.contains n)
  unless run.failures.isEmpty && run.skipped.isEmpty &&
      run.derived.size == NarrowRecElab.narrowObsNames.length do
    throwError "narrow obs (shared): incomplete derivation (derived={run.derived.size}/{NarrowRecElab.narrowObsNames.length}, skipped={run.skipped.toList}, failures={run.failures.toList})"
  Derive.elabText "narrow lookup"
    (narrowLookupText Refine.Outer.NarrowRec.program picked)
  Derive.elabText "narrow obs (names)" (run.sharedText MultiStark.F)

elab "#narrow_lookup_and_obs_shared" : command => @elabNarrowLookupAndObsShared narrowTarget

end Refine.Outer.NarrowRecDerive

#narrow_lookup_and_obs_shared
