import MultiStark.StarkShrinkNarrow
import Ix.Cert.MultiStarkSource.Elab
import Ix.Cert.MultiStarkSource.Source
import Ix.Cert.MultiStarkSource.Lookup
import Aiur.Generic.Derive.Elab
import Aiur.Generic.Derive.Obs
import IxVM.Derive
import IxCCAiur.Compression.Refine.Outer.Transfer

/-! # Prepared `StarkShrinkNarrow.recursionProgram`, world transfer, and `Blake3Narrow` delta

Emits `Refine.Outer.NarrowRec` from `MultiStark.StarkShrinkNarrow.recursionProgram` sharing all
unchanged function definitions with `MultiStarkSource.Aggregate` (and sharing `Blake3::g_function`
modulo `isInline := false`) and all enums/structs/tables/maps/aliases/consts definitionally with
`MultiStarkSource.Recursion`.

Provides:
* `Refine.Outer.NarrowRec.{source, W, Matches}` — prepared source world and deployment predicate.
* `Refine.Outer.narrow_to_aggr_subWorld` / `narrow_to_aggr_obs` — one-way `SubWorld` embedding of
  `NarrowRec.W` into `MultiStarkSource.Aggregate.W` on all 404 shared functions (`IsNarrowShared`),
  preserving call traces identically.
* `Refine.Outer.obsExpr_transferSub` / `obsArgs_transferSub` — expression/argument transfer along
  any `SubWorld`.
* `Refine.Outer.narrow_blake3_hash_to_aggr` — transfers any `ObsFn NarrowRec.W "Blake3::hash"` to
  `ObsFn MultiStarkSource.Aggregate.W "Blake3::hash"` with identical call trace `cs`, proving that
  the unreachable `(255, _) => g_channel_carrier()` arm in `Blake3Narrow::finish` is never entered
  (`block_index ≤ 63 < 255` invariant). -/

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
  "StarkVerifier::verify_shard",
  "StarkVerifier::verify_shards",
  "StarkVerifier::verify_batch",
  "StarkVerifier::verify_batch_at"
]

def narrowObsNames : List String :=
  narrowObsPcsHelpers ++ narrowObsPcsEntry ++ narrowObsSvNames

def narrowLookupNames : List String :=
  ["MultiStark::verify_multi_stark_proof",
   "Blake3::finish", "Blake3::compress_chunks", "Blake3::compress_block",
   "Blake3::hash_blocks", "Blake3::hash"] ++ narrowObsNames

/-- The 28 functions excluded from direct `SubWorld` transfer `NarrowRec.W → Aggregate.W`:
the 18 modified/new functions (`Blake3Narrow` + `PcsMultiArity` + `StarkVerifierOuterHop`) plus
their 10 transitive callers (`Blake3::{compress_chunks,compress_block,hash_blocks,hash,
verify_bytes_against,bytes_to_addr}`, `StarkVerifier::{verify_shards,verify_batch,verify_batch_at}`,
`MultiStark::verify_multi_stark_proof`). -/
def narrowExcluded : List String :=
  ["MultiStark::verify_multi_stark_proof",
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
  let fieldType := mkConst ``MultiStark.F
  let functionType := mkApp (mkConst ``Generic.Function) fieldType
  let emit1 (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
    liftCoreM <| addAndCompile (.defnDecl {
      name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
    liftCoreM <| enableRealizationsForConst name
  let mut functions : Array Lean.Expr := #[]
  for func in program.functions do
    let name := MultiStarkSource.Elab.functionName ns func.name
    let value := if narrowObsNames.contains func.name then toExpr func
      else match shared.find? (·.name == func.name) with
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
    mkConst ``IxVM.genericTables,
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
  mirrorOverrides := IxVM.Derive.mirrorOverrides
  mirrorPairBind := ["UInt64::mul", "Goldilocks::eg_mul"]
  obsGenerous := NarrowRecElab.narrowObsNames

private def narrowLookupText [Derive.Target MultiStark.F] (prog : Program MultiStark.F)
    (selected : List String) : String := Id.run do
  let fnNames := prog.functions.map (·.name)
  let mut facts : List String := []
  let mut index := 0
  for name in fnNames do
    if selected.contains name then
      if let some f := prog.functions.find? (·.name == name) then
        if f.typeParams.isEmpty && name.toList.head? != some '$' then
          let leanName := Derive.functionName MultiStark.F name
          facts := facts ++ [s!"theorem {leanName}.lookup : program.sourceFunction? {Derive.q name} =\n" ++
            s!"    some \{ types := [], params := {leanName}.params.map fun (n, t) => (n, (t.subst []).toCore),\n" ++
            s!"           body := {leanName}.body } :=\n" ++
            s!"  Program.sourceFunction?_of_mem (f := {leanName}) functionNames_nodup\n" ++
            s!"    (List.getElem_mem (l := functions) (n := {index}) (by decide +kernel))\n" ++
            s!"    (head_ne_of_bytes (by decide +kernel)) rfl\n"]
    index := index + 1
  let opening :=
    s!"namespace {Derive.Target.program MultiStark.F}\nopen Aiur.Generic\n\nset_option maxRecDepth 100000\n\n"
  let closing := "\n".intercalate facts ++ s!"\nend {Derive.Target.program MultiStark.F}\n"
  return opening ++
    s!"def functionKeys : List Nat := {Derive.listLines (fnNames.map fun n => toString (Aiur.Generic.nameKey n))}\n\n" ++
    "theorem functionKeys_eq : functions.map (fun f => nameKey f.name) = functionKeys := by decide +kernel\n\n" ++
    "set_option cbv.maxSteps 1000000 in\n" ++
    "theorem functionKeys_nodup : functionKeys.Nodup :=\n" ++
    "  nodup_of_sortedKeys (by cbv; decide +kernel)\n\n" ++
    "theorem functionNames_nodup : (functions.map (·.name)).Nodup :=\n" ++
    "  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, functionKeys_eq] using functionKeys_nodup)\n\n" ++
    closing

private def recursionNodupText (prog : Program MultiStark.F) : String := Id.run do
  let fnNames := prog.functions.map (·.name)
  let b3Targets : List (String × String) := [
    ("Blake3::finish", "MultiStarkSource.Aggregate.Blake3.finish"),
    ("Blake3::compress_chunks", "MultiStarkSource.Aggregate.Blake3.compress_chunks"),
    ("Blake3::compress_block", "MultiStarkSource.Aggregate.Blake3.compress_block"),
    ("Blake3::hash_blocks", "MultiStarkSource.Aggregate.Blake3.hash_blocks"),
    ("Blake3::hash", "MultiStarkSource.Aggregate.Blake3.hash")
  ]
  let mut facts : List String := []
  let mut idx := 0
  for name in fnNames do
    if let some (_, aggrName) := b3Targets.find? (·.1 == name) then
      let shortName := (MultiStarkSource.Elab.functionName .anonymous name).toString
      facts := facts ++ [
        s!"theorem rec_{shortName.replace "." "_"}_lookup :\n" ++
        s!"    MultiStarkSource.Recursion.program.sourceFunction? {Derive.q name} =\n" ++
        s!"      some \{ types := [], params := {aggrName}.params.map fun (n, t) => (n, (t.subst []).toCore),\n" ++
        s!"             body := {aggrName}.body } :=\n" ++
        s!"  Program.sourceFunction?_of_mem (f := {aggrName}) recFunctionNames_nodup\n" ++
        s!"    (List.getElem_mem (l := MultiStarkSource.Recursion.functions) (n := {idx}) (by decide +kernel))\n" ++
        s!"    (head_ne_of_bytes (by decide +kernel)) rfl\n"]
    idx := idx + 1
  return "namespace Refine.Outer.NarrowRec\nopen Aiur.Generic\n\nset_option maxRecDepth 100000\n\n" ++
    s!"def recFunctionKeys : List Nat := {Derive.listLines (fnNames.map fun n => toString (Aiur.Generic.nameKey n))}\n\n" ++
    "theorem recFunctionKeys_eq : MultiStarkSource.Recursion.functions.map (fun f => nameKey f.name) = recFunctionKeys := by decide +kernel\n\n" ++
    "set_option cbv.maxSteps 1000000 in\n" ++
    "theorem recFunctionKeys_nodup : recFunctionKeys.Nodup :=\n" ++
    "  nodup_of_sortedKeys (by cbv; decide +kernel)\n\n" ++
    "theorem recFunctionNames_nodup : (MultiStarkSource.Recursion.functions.map (·.name)).Nodup :=\n" ++
    "  nodup_of_nameKeys (by simpa only [List.map_map, Function.comp_def, recFunctionKeys_eq] using recFunctionKeys_nodup)\n\n" ++
    "\n".intercalate facts ++
    "\nend Refine.Outer.NarrowRec\n"

elab "#narrow_lookup" : command => do
  Derive.elabText "narrow lookup"
    (@narrowLookupText narrowTarget Refine.Outer.NarrowRec.program NarrowRecElab.narrowLookupNames)

elab "#recursion_nodup" : command => do
  Derive.elabText "recursion nodup"
    (recursionNodupText MultiStarkSource.Recursion.program)

end Refine.Outer.NarrowRecDerive

#narrow_lookup
#recursion_nodup

/-! ## Global constant table agreement `NarrowRec.W ↔ MultiStarkSource.Recursion.W`

Rather than re-evaluating `elaborateConst` at every call site across 404 functions, we collect the
deduplicated list `narrowGlobals` of every concrete `(name, ty)` global referenced anywhere in
`NarrowRec.program.functions` (and transitively inside their elaborated constant patterns), verify
`NarrowRec.W.constant = MultiStarkSource.Recursion.W.constant` once per distinct global, and then
check function bodies purely syntactically. -/

namespace Refine.Outer.NarrowRecElab
open Lean Elab Command
open Aiur.Generic

mutual
private def collectPatGlobals (acc : Array (String × Aiur.Generic.Ty)) :
    Aiur.Generic.Pattern MultiStark.F → Array (String × Aiur.Generic.Ty)
  | .global n (some t) => if acc.contains (n, t) then acc else acc.push (n, t)
  | .load p | .repeat p _ => collectPatGlobals acc p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
      collectPatListGlobals acc ps
  | .orElse l r _ => collectPatGlobals (collectPatGlobals acc l) r
  | _ => acc

private def collectPatListGlobals (acc : Array (String × Aiur.Generic.Ty)) :
    List (Aiur.Generic.Pattern MultiStark.F) → Array (String × Aiur.Generic.Ty)
  | [] => acc
  | p :: ps => collectPatListGlobals (collectPatGlobals acc p) ps
end

mutual
private def collectExprGlobals (acc : Array (String × Aiur.Generic.Ty)) :
    Aiur.Generic.Expr MultiStark.F → Array (String × Aiur.Generic.Ty)
  | .global n (some t) => if acc.contains (n, t) then acc else acc.push (n, t)
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es | .call _ _ es => collectExprListGlobals acc es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => collectExprGlobals acc e
  | .letValue p e b => collectExprGlobals (collectExprGlobals (collectPatGlobals acc p) e) b
  | .binary _ l r => collectExprGlobals (collectExprGlobals acc l) r
  | .matchValue e arms => collectArmGlobals (collectExprGlobals acc e) arms
  | _ => acc

private def collectExprListGlobals (acc : Array (String × Aiur.Generic.Ty)) :
    List (Aiur.Generic.Expr MultiStark.F) → Array (String × Aiur.Generic.Ty)
  | [] => acc
  | e :: es => collectExprListGlobals (collectExprGlobals acc e) es

private def collectArmGlobals (acc : Array (String × Aiur.Generic.Ty)) :
    List (Aiur.Generic.Pattern MultiStark.F × Aiur.Generic.Expr MultiStark.F) →
      Array (String × Aiur.Generic.Ty)
  | [] => acc
  | (p, b) :: arms => collectArmGlobals (collectExprGlobals (collectPatGlobals acc p) b) arms
end

elab "#narrow_globals" : command => do
  let mut gs : Array (String × Aiur.Generic.Ty) := #[]
  for f in Refine.Outer.NarrowRec.functions do
    gs := collectExprGlobals gs f.body
  -- Close transitively under elaborated constant bodies
  let mut i := 0
  while i < gs.size do
    let (n, t) := gs[i]!
    if let .ok pat := Refine.Outer.NarrowRec.W.constant n t then
      gs := collectPatGlobals gs pat
    i := i + 1
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Aiur.Generic.Ty)
  let listTy := mkApp (mkConst ``List [0]) pairTy
  let val := toExpr gs.toList
  liftCoreM <| addAndCompile (.defnDecl {
    name := `Refine.Outer.NarrowRec.narrowGlobals
    levelParams := []
    type := listTy
    value := val
    hints := .regular 0
    safety := .safe
  })

end Refine.Outer.NarrowRecElab

#narrow_globals

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem)

/-! ## Callee predicate, pattern/expression checks, and `SubClosed` lift -/

/-- A callee symbol whose underlying function name is not in `NarrowRecElab.narrowExcluded`. -/
def IsNarrowShared (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some k => k.name ∉ NarrowRecElab.narrowExcluded
  | none => True

theorem isNarrowShared_instanceName {name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ∉ NarrowRecElab.narrowExcluded) (hhead : name.toList.head? ≠ some '$') :
    IsNarrowShared (instanceName types name typeArgs) := by
  unfold IsNarrowShared instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  exact hne

theorem isNarrowShared_plain {name : String}
    (hne : name ∉ NarrowRecElab.narrowExcluded)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared name := by
  have h := isNarrowShared_instanceName (types := []) (typeArgs := none) hne (head_ne_of_bytes hh)
  simpa [instanceName, Instance.symbol] using h

theorem isNarrowShared_of_contains (name : String)
    (hne : NarrowRecElab.narrowExcluded.contains name = false)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared name :=
  isNarrowShared_plain (fun hm => Bool.noConfusion (hne.symm.trans (List.contains_iff_mem.mpr hm))) hh

theorem isNarrowShared_generic (name : String) (args : List Generic.Ty)
    (hne : NarrowRecElab.narrowExcluded.contains name = false)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNarrowShared (Instance.mk name args).symbol := by
  unfold IsNarrowShared
  have hsym := Instance.ofSymbol_symbol ⟨name, args⟩ (fun _ => head_ne_of_bytes hh)
  rw [hsym]
  exact fun hm => Bool.noConfusion (hne.symm.trans (List.contains_iff_mem.mpr hm))

theorem isRecCallee_of_isNarrowShared {name : String} (h : IsNarrowShared name) :
    IsRecCallee name := by
  unfold IsNarrowShared at h
  unfold IsRecCallee NotExcluded
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => trivial
  | some k =>
    rw [hsym] at h
    intro heq
    apply h
    rw [heq]
    decide +kernel

attribute [irreducible] IsNarrowShared

private theorem list_map_congr_id' {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_congr_id' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ty_subst_of_concrete' (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete' env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target _, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact ty_subst_of_concrete' env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id' fun x hx =>
      ty_subst_of_concrete' env x (by simp [Generic.Ty.concrete, h x hx])
  | .named _ args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact list_map_congr_id' fun x hx =>
      ty_subst_of_concrete' env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

mutual
/-- Pure syntactic check that every global constant in a pattern is concrete and in `gs`. -/
def patGlobalsOk (gs : List (String × Generic.Ty)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some type) => type.concrete && gs.contains (name, type)
  | .global _ none => false
  | .load p | .repeat p _ => patGlobalsOk gs p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps | .record _ ps =>
      patGlobalsOkList gs ps
  | .orElse l r _ => patGlobalsOk gs l && patGlobalsOk gs r

def patGlobalsOkList (gs : List (String × Generic.Ty)) : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patGlobalsOk gs p && patGlobalsOkList gs ps
end

private theorem patGlobalsOkList_iff {gs : List (String × Generic.Ty)}
    {ps : List (Generic.Pattern F)} :
    patGlobalsOkList gs ps = true ↔ ∀ p ∈ ps, patGlobalsOk gs p = true := by
  induction ps with
  | nil => simp [patGlobalsOkList]
  | cons p ps ih =>
    simp only [patGlobalsOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

/-- One-shot check that every global in `NarrowRec.narrowGlobals` is concrete, elaborates to the
exact same pattern in `NarrowRec.W` and `MultiStarkSource.Recursion.W`, and its elaborated pattern
only references globals in `NarrowRec.narrowGlobals`. -/
private def globalEntryOk (gs : List (String × Generic.Ty)) (e : String × Generic.Ty) : Bool :=
  e.2.concrete &&
  match NarrowRec.W.constant e.1 e.2, MultiStarkSource.Recursion.W.constant e.1 e.2 with
  | .ok p, .ok q => p == q && patGlobalsOk gs p
  | _, _ => false

set_option maxHeartbeats 2000000 in
private theorem narrow_globals_ok :
    NarrowRec.narrowGlobals.all (globalEntryOk NarrowRec.narrowGlobals) = true := by
  decide +kernel

private theorem narrow_constant_eq_rec {name : String} {type : Generic.Ty} {types : Types}
    (hmem : (name, type) ∈ NarrowRec.narrowGlobals) :
    type.subst types = type ∧
    ∃ pat, NarrowRec.W.constant name type = .ok pat ∧
      MultiStarkSource.Recursion.W.constant name type = .ok pat ∧
      patGlobalsOk NarrowRec.narrowGlobals pat = true := by
  have h := List.all_eq_true.mp narrow_globals_ok (name, type) hmem
  simp only [globalEntryOk, Bool.and_eq_true] at h
  obtain ⟨hconc, hmatch⟩ := h
  refine ⟨ty_subst_of_concrete' types type hconc, ?_⟩
  cases h1 : NarrowRec.W.constant name type with
  | error _ => simp [h1] at hmatch
  | ok p =>
    cases h2 : MultiStarkSource.Recursion.W.constant name type with
    | error _ => simp [h1, h2] at hmatch
    | ok q =>
      simp only [h1, h2, Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨rfl, hpat⟩ := hmatch
      exact ⟨p, rfl, rfl, hpat⟩

private theorem matchListWith_congr' {α : Type}
    {f₁ f₂ : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (xs : List α) (ys : List (SourceValue F)),
      matchListWith f₁ xs ys = matchListWith f₂ xs ys
  | [], [] => rfl
  | a :: xs, b :: ys => by simp only [matchListWith, hf a b, matchListWith_congr' hf xs ys]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem matchPatternWith_narrow_eq_rec :
    ∀ (d : Nat) (types : Types) (p : Generic.Pattern F),
      patGlobalsOk NarrowRec.narrowGlobals p = true → ∀ heap v,
      matchPatternWith NarrowRec.W.constant d types heap p v =
        matchPatternWith MultiStarkSource.Recursion.W.constant d types heap p v
  | _, _, .literal _, _, _, _ => by simp only [matchPatternWith]
  | _, _, .wildcard, _, _, _ => by simp only [matchPatternWith]
  | _, _, .bind _, _, _, _ => by simp only [matchPatternWith]
  | d, types, .global name (some type), h, heap, v => by
    simp only [patGlobalsOk, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨hsub, pat, h1, h2, hpat⟩ := narrow_constant_eq_rec (types := types) h.2
    cases d with
    | zero => simp only [matchPatternWith]
    | succ d' =>
      simp only [matchPatternWith, hsub, h1, h2, bind, Except.bind]
      exact matchPatternWith_narrow_eq_rec d' [] pat hpat heap v
  | _, _, .global _ none, h, _, _ => by simp [patGlobalsOk] at h
  | d, types, .load p, h, heap, v => by
    simp only [patGlobalsOk] at h
    simp only [matchPatternWith, matchPatternWith_narrow_eq_rec d types p h]
  | d, types, .repeat p _, h, heap, v => by
    simp only [patGlobalsOk] at h
    have ih := matchPatternWith_narrow_eq_rec d types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | d, types, .tuple ps, h, heap, v => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | d, types, .array ps, h, heap, v => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | d, types, .construct _ _ ps, h, heap, v => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | d, types, .constructAs _ _ _ ps, h, heap, v => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowRec.W.constant d types heap q.1 u =
          matchPatternWith MultiStarkSource.Recursion.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_narrow_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v <;> simp only [matchPatternWith, hf]
  | d, types, .record head ps, h, heap, v => by
    rw [patGlobalsOk, patGlobalsOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact matchListWith_congr'
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_narrow_eq_rec d types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .orElse l r _, h, heap, v => by
    simp only [patGlobalsOk, Bool.and_eq_true] at h
    have ihl := matchPatternWith_narrow_eq_rec d types l h.1 heap v
    have ihr := matchPatternWith_narrow_eq_rec d types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by d _ p => (d, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem q.2; omega)

theorem patAgree_narrow_of_rec {types : Types} {p : Generic.Pattern F}
    (hrec : PatAgree MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W types p)
    (hp : patGlobalsOk NarrowRec.narrowGlobals p = true) :
    PatAgree NarrowRec.W MultiStarkSource.Aggregate.W types p := by
  intro heap v
  show matchPatternWith NarrowRec.W.constant NarrowRec.W.constDepth types heap p v = _
  rw [NarrowRec.world_constDepth_eq_rec,
    matchPatternWith_narrow_eq_rec MultiStarkSource.Recursion.W.constDepth types p hp heap v]
  exact hrec heap v

mutual
/-- Pure syntactic check that an expression makes no excluded/`$` calls and only references
concrete globals in `gs` (both in expression and pattern position). -/
def exprOk (excluded : List String) (gs : List (String × Generic.Ty)) : Generic.Expr F → Bool
  | .literal _ | .var _ | .global _ none => true
  | .global name (some type) => type.concrete && gs.contains (name, type)
  | .tuple es | .array es | .construct _ _ _ es | .constructAs _ _ _ es | .record _ es
  | .update _ es | .builtin _ es => exprOkList excluded gs es
  | .repeat e _ | .index e _ | .slice e _ _ | .member e _ | .project e _ | .store e | .load e
  | .hint _ e _ | .neg e | .control _ e => exprOk excluded gs e
  | .letValue p e b => patGlobalsOk gs p && exprOk excluded gs e && exprOk excluded gs b
  | .binary _ l r => exprOk excluded gs l && exprOk excluded gs r
  | .call name _ es =>
    !(excluded.contains name) && (name.toList.head? != some '$') && exprOkList excluded gs es
  | .matchValue e arms => exprOk excluded gs e && exprOkArms excluded gs arms

def exprOkList (excluded : List String) (gs : List (String × Generic.Ty)) :
    List (Generic.Expr F) → Bool
  | [] => true
  | e :: es => exprOk excluded gs e && exprOkList excluded gs es

def exprOkArms (excluded : List String) (gs : List (String × Generic.Ty)) :
    List (Generic.Pattern F × Generic.Expr F) → Bool
  | [] => true
  | (p, b) :: arms => patGlobalsOk gs p && exprOk excluded gs b && exprOkArms excluded gs arms
end

private theorem exprOkList_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {es : List (Generic.Expr F)} :
    exprOkList excluded gs es = true ↔ ∀ e ∈ es, exprOk excluded gs e = true := by
  induction es with
  | nil => simp [exprOkList]
  | cons e es ih =>
    simp only [exprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem exprOkArms_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    exprOkArms excluded gs arms = true ↔
      ∀ a ∈ arms, patGlobalsOk gs a.1 = true ∧ exprOk excluded gs a.2 = true := by
  induction arms with
  | nil => simp [exprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [exprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem exprOk_toExpr {excluded : List String} {gs : List (String × Generic.Ty)} :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      patGlobalsOk gs p = true → Consts.toExpr p = .ok e → exprOk excluded gs e = true
  | .literal _, e, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | .global n (some t), e, hp, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    simpa [patGlobalsOk, exprOk] using hp
  | .global _ none, _, hp, _ => by simp [patGlobalsOk] at hp
  | .load p, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact exprOk_toExpr p e' hp hpe
  | .repeat p _, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact exprOk_toExpr p e' hp hpe
  | .tuple ps, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [exprOk, exprOkList_iff]
      exact exprOk_toExpr_list ps es hp hm
  | .array ps, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [exprOk, exprOkList_iff]
      exact exprOk_toExpr_list ps es hp hm
  | .record _ ps, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [exprOk, exprOkList_iff]
      exact exprOk_toExpr_list ps es hp hm
  | .construct (.named _ _) _ ps, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [exprOk, exprOkList_iff]
      exact exprOk_toExpr_list ps es hp hm
  | .constructAs _ _ _ ps, e, hp, h => by
    simp only [patGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [exprOk, exprOkList_iff]
      exact exprOk_toExpr_list ps es hp hm
  | .construct .field _ _, _, _, h | .construct (.param _) _ _, _, _, h
  | .construct (.ptr _) _ _, _, _, h | .construct (.array _ _) _ _, _, _, h
  | .construct (.tuple _) _ _, _, _, h | .orElse .., _, _, h | .wildcard, _, _, h
  | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h
termination_by p => sizeOf p
where
  exprOk_toExpr_list :
      ∀ (ps : List (Generic.Pattern F)) (es : List (Generic.Expr F)),
        patGlobalsOkList gs ps = true → ps.mapM Consts.toExpr = .ok es →
        ∀ e ∈ es, exprOk excluded gs e = true
    | [], es, _, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
    | p :: ps, es, hp, h => by
      simp only [patGlobalsOkList, Bool.and_eq_true] at hp
      simp only [List.mapM_cons, bind, Except.bind] at h
      cases hpe : Consts.toExpr p with
      | error _ => simp [hpe] at h
      | ok e =>
        rw [hpe] at h
        cases hps : ps.mapM Consts.toExpr with
        | error _ => simp [hps] at h
        | ok rest =>
          rw [hps] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact exprOk_toExpr p x hp.1 hpe
          · exact exprOk_toExpr_list ps rest hp.2 hps x hx
termination_by ps => sizeOf ps

/-- Any expression `SubClosed` from `Recursion.W` to `Aggregate.W` that passes `exprOk`
(no excluded calls, concrete globals in `narrowGlobals`) is `SubClosed` from `NarrowRec.W` to
`Aggregate.W` over `IsNarrowShared`. -/
theorem subClosed_narrow_of_rec {types : Types} {e : Generic.Expr F}
    (hrec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee types e)
    (hno : exprOk NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals e = true) :
    SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared types e := by
  induction hrec with
  | literal => exact .literal
  | var => exact .var
  | global agree body ih =>
    simp only [exprOk, Bool.and_eq_true, List.contains_iff_mem] at hno
    obtain ⟨hsub, pat, h1, h2, hpat⟩ := narrow_constant_eq_rec (types := _) hno.2
    refine .global (fun p hp => ?_) (fun p b hp hb => ?_)
    · rw [hsub] at hp ⊢
      rw [h1, Except.ok.injEq] at hp; subst hp
      simpa only [hsub] using agree _ (by rw [hsub]; exact h2)
    · rw [hsub] at hp
      rw [h1, Except.ok.injEq] at hp; subst hp
      exact ih pat b (by rw [hsub]; exact h2) hb (exprOk_toExpr pat b hpat hb)
  | globalNone => exact .globalNone
  | tuple _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .tuple fun e he => ih e he (hno e he)
  | array _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .array fun e he => ih e he (hno e he)
  | «repeat» _ ih => exact .«repeat» (ih hno)
  | index _ ih => exact .index (ih hno)
  | slice _ ih => exact .slice (ih hno)
  | construct _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .construct fun e he => ih e he (hno e he)
  | constructAs _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .constructAs fun e he => ih e he (hno e he)
  | record _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .record fun e he => ih e he (hno e he)
  | member _ ih => exact .member (ih hno)
  | update _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .update fun e he => ih e he (hno e he)
  | builtin _ ih =>
    rw [exprOk, exprOkList_iff] at hno
    exact .builtin fun e he => ih e he (hno e he)
  | project _ ih => exact .project (ih hno)
  | letValue pat _ _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true] at hno
    exact .letValue (patAgree_narrow_of_rec pat hno.1.1) (ih₁ hno.1.2) (ih₂ hno.2)
  | store _ ih => exact .store (ih hno)
  | load _ ih => exact .load (ih hno)
  | hint _ ih => exact .hint (ih hno)
  | neg _ ih => exact .neg (ih hno)
  | binary _ _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true] at hno
    exact .binary (ih₁ hno.1) (ih₂ hno.2)
  | @call _ name _ _ _ _ ih =>
    simp only [exprOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, exprOkList_iff] at hno
    have hnotMem : name ∉ NarrowRecElab.narrowExcluded := by
      intro hm; exact Bool.noConfusion (hno.1.1.symm.trans (List.contains_iff_mem.mpr hm))
    exact .call (isNarrowShared_instanceName hnotMem hno.1.2) (fun e he => ih e he (hno.2 e he))
  | matchValue _ pats _ ih₁ ih₂ =>
    simp only [exprOk, Bool.and_eq_true, exprOkArms_iff] at hno
    exact .matchValue (ih₁ hno.1)
      (fun a ha => patAgree_narrow_of_rec (pats a ha) (hno.2 a ha).1)
      (fun a ha => ih₂ a ha (hno.2 a ha).2)
  | control _ ih => exact .control (ih hno)

/-! ## Shared function correspondence `NarrowRec ↔ Recursion` (O(N), zero AST `BEq`) -/

/-- A function of `NarrowRec` is either excluded or agrees in `(name, typeParams, params, body)`
with a function in `MultiStarkSource.Recursion.functions`. -/
def FnSharedWithRec (f : Generic.Function F) : Prop :=
  f.name ∈ NarrowRecElab.narrowExcluded ∨
  ∃ r ∈ MultiStarkSource.Recursion.functions,
    f.name = r.name ∧ f.typeParams = r.typeParams ∧ f.params = r.params ∧ f.body = r.body

theorem mem_step {α : Type} {a : α} {l l₀ : List α}
    (h : ∀ x ∈ a :: l, x ∈ l₀) : a ∈ l₀ ∧ ∀ x ∈ l, x ∈ l₀ :=
  ⟨h a List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem forall_mem_cons_intro {α : Type} {p : α → Prop} {a : α} {l : List α}
    (ha : p a) (hl : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl _)

theorem forall_mem_nil_intro {α : Type} {p : α → Prop} : ∀ x ∈ ([] : List α), p x :=
  fun _ hx => nomatch hx

theorem fnShared_of_mem {f r : Generic.Function F}
    (hr : r ∈ MultiStarkSource.Recursion.functions)
    (hn : f.name = r.name) (htp : f.typeParams = r.typeParams)
    (hp : f.params = r.params) (hb : f.body = r.body) :
    FnSharedWithRec f :=
  .inr ⟨r, hr, hn, htp, hp, hb⟩

theorem fnShared_of_excluded {f : Generic.Function F} {s : String}
    (hs : s ∈ NarrowRecElab.narrowExcluded) (hn : f.name = s) :
    FnSharedWithRec f :=
  .inl (hn ▸ hs)

end Refine.Outer

namespace Refine.Outer.NarrowRecElab
open Lean Elab Command

/-- Emits `Refine.Outer.narrow_shared_with_rec : ∀ f ∈ NarrowRec.functions, FnSharedWithRec f`
in O(N) kernel steps using `let`-shared suffix peeling and `rfl` on pointer-shared function
constants (zero `GetElem`, zero `decide +kernel`, zero AST `BEq` traversal). -/
elab "#narrow_shared_facts" : command => do
  let nFns := Refine.Outer.NarrowRec.functions
  let rFns := MultiStarkSource.Recursion.functions
  let mut rIdx : Std.HashMap String Nat := {}
  let mut idx := 0
  for r in rFns do
    rIdx := rIdx.insert r.name idx
    idx := idx + 1
  let mut exIdx : Std.HashMap String Nat := {}
  let mut eidx := 0
  for s in narrowExcluded do
    exIdx := exIdx.insert s eidx
    eidx := eidx + 1
  let mut missing : List String := []
  for f in nFns do
    if !narrowExcluded.contains f.name then
      match rIdx[f.name]? with
      | none => missing := missing ++ [s!"{f.name} (not in Recursion)"]
      | some k =>
        let r := rFns[k]!
        if !(f.name == r.name && f.typeParams == r.typeParams && f.params == r.params && f.body == r.body) then
          missing := missing ++ [s!"{f.name} (differs from Recursion)"]
        else if !(Refine.Outer.exprOk narrowExcluded Refine.Outer.NarrowRec.narrowGlobals f.body) then
          missing := missing ++ [s!"{f.name} (fails exprOk)"]
  unless missing.isEmpty do
    throwError m!"narrowExcluded is incomplete or mismatched:\n{"\n".intercalate missing}"
  let fieldType := mkConst ``MultiStark.F
  let fnType := mkApp (mkConst ``Aiur.Generic.Function) fieldType
  let strType := mkConst ``String
  let fnListType := mkApp (mkConst ``List [0]) fnType
  let strListType := mkApp (mkConst ``List [0]) strType
  let pred := mkConst ``Refine.Outer.FnSharedWithRec
  let recFnsConst := mkConst ``MultiStarkSource.Recursion.functions
  let exListConst := mkConst ``Refine.Outer.NarrowRecElab.narrowExcluded
  let mkArr (a b : Lean.Expr) : Lean.Expr := Lean.Expr.forallE `_ a b .default
  let mkMem (ty listTy listVal x : Lean.Expr) : Lean.Expr :=
    mkAppN (mkConst ``Membership.mem [0, 0])
      #[ty, listTy, mkApp (mkConst ``List.instMembership [0]) ty, listVal, x]
  let mkAllMem (ty listTy curList targetList : Lean.Expr) : Lean.Expr :=
    Lean.Expr.forallE `x ty
      (mkArr (mkMem ty listTy curList (mkBVar 0)) (mkMem ty listTy targetList (mkBVar 1)))
      .default
  let rConsts : Array Lean.Expr := rFns.toArray.map fun r =>
    mkConst (MultiStarkSource.Elab.functionName `MultiStarkSource.Recursion r.name)
  let mut rSuf : Array Lean.Expr := Array.replicate (rConsts.size + 1) (mkApp (mkConst ``List.nil [0]) fnType)
  for i in [0:rConsts.size] do
    let j := rConsts.size - 1 - i
    rSuf := rSuf.set! j (mkApp3 (mkConst ``List.cons [0]) fnType rConsts[j]! rSuf[j + 1]!)
  let exConsts : Array Lean.Expr := narrowExcluded.toArray.map fun s => Lean.toExpr s
  let mut exSuf : Array Lean.Expr := Array.replicate (exConsts.size + 1) (mkApp (mkConst ``List.nil [0]) strType)
  for i in [0:exConsts.size] do
    let j := exConsts.size - 1 - i
    exSuf := exSuf.set! j (mkApp3 (mkConst ``List.cons [0]) strType exConsts[j]! exSuf[j + 1]!)
  let proofVal : Lean.Expr ← liftTermElabM do
    let rec buildRecLets (i : Nat) (curH : Lean.Expr) (rMems : Array Lean.Expr) :
        MetaM Lean.Expr := do
      if h : i < rConsts.size then
        let a := rConsts[i]
        let tail := rSuf[i + 1]!
        let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
          #[fnType, a, tail, recFnsConst, curH]
        let stepTy := mkApp2 (mkConst ``And)
          (mkMem fnType fnListType recFnsConst a)
          (mkAllMem fnType fnListType tail recFnsConst)
        Meta.withLetDecl (`rp ++ Name.mkNum .anonymous i) stepTy stepVal fun p => do
          let memA := mkAppN (mkConst ``And.left)
            #[mkMem fnType fnListType recFnsConst a,
              mkAllMem fnType fnListType tail recFnsConst, p]
          let nextH := mkAppN (mkConst ``And.right)
            #[mkMem fnType fnListType recFnsConst a,
              mkAllMem fnType fnListType tail recFnsConst, p]
          let body ← buildRecLets (i + 1) nextH (rMems.push memA)
          Meta.mkLetFVars #[p] body
      else
        let rec buildExLets (j : Nat) (curE : Lean.Expr) (eMems : Array Lean.Expr) :
            MetaM Lean.Expr := do
          if h' : j < exConsts.size then
            let s := exConsts[j]
            let tail := exSuf[j + 1]!
            let stepVal := mkAppN (mkConst ``Refine.Outer.mem_step)
              #[strType, s, tail, exListConst, curE]
            let stepTy := mkApp2 (mkConst ``And)
              (mkMem strType strListType exListConst s)
              (mkAllMem strType strListType tail exListConst)
            Meta.withLetDecl (`ep ++ Name.mkNum .anonymous j) stepTy stepVal fun p => do
              let memS := mkAppN (mkConst ``And.left)
                #[mkMem strType strListType exListConst s,
                  mkAllMem strType strListType tail exListConst, p]
              let nextE := mkAppN (mkConst ``And.right)
                #[mkMem strType strListType exListConst s,
                  mkAllMem strType strListType tail exListConst, p]
              let body ← buildExLets (j + 1) nextE (eMems.push memS)
              Meta.mkLetFVars #[p] body
          else
            let mut tailList := mkApp (mkConst ``List.nil [0]) fnType
            let mut tailProof := mkApp2 (mkConst ``Refine.Outer.forall_mem_nil_intro) fnType pred
            for f in nFns.reverse do
              let fConst := mkConst (MultiStarkSource.Elab.functionName `Refine.Outer.NarrowRec f.name)
              let fProof : Lean.Expr :=
                match exIdx[f.name]? with
                | some ej =>
                  let sExpr := exConsts[ej]!
                  mkAppN (mkConst ``Refine.Outer.fnShared_of_excluded)
                    #[fConst, sExpr, eMems[ej]!,
                      mkApp2 (mkConst ``Eq.refl [1]) strType sExpr]
                | none =>
                  let rk := rIdx[f.name]!
                  let rConst := rConsts[rk]!
                  mkAppN (mkConst ``Refine.Outer.fnShared_of_mem)
                    #[fConst, rConst, rMems[rk]!,
                      mkApp2 (mkConst ``Eq.refl [1]) strType (mkProj ``Aiur.Generic.Function 0 rConst),
                      mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``List [0]) strType)
                        (mkProj ``Aiur.Generic.Function 1 rConst),
                      mkApp2 (mkConst ``Eq.refl [1])
                        (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) strType (mkConst ``Aiur.Generic.Ty)))
                        (mkProj ``Aiur.Generic.Function 2 rConst),
                      mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Aiur.Generic.Expr) fieldType)
                        (mkProj ``Aiur.Generic.Function 4 rConst)]
              tailProof := mkAppN (mkConst ``Refine.Outer.forall_mem_cons_intro)
                #[fnType, pred, fConst, tailList, fProof, tailProof]
              tailList := mkApp3 (mkConst ``List.cons [0]) fnType fConst tailList
            return tailProof
        let exId := Lean.Expr.lam `x strType
          (Lean.Expr.lam `hx (mkMem strType strListType exListConst (mkBVar 0)) (mkBVar 0) .default)
          .default
        buildExLets 0 exId #[]
    let recId := Lean.Expr.lam `x fnType
      (Lean.Expr.lam `hx (mkMem fnType fnListType recFnsConst (mkBVar 0)) (mkBVar 0) .default)
      .default
    buildRecLets 0 recId #[]
  let thmType : Lean.Expr :=
    Lean.Expr.forallE `f fnType
      (mkArr (mkMem fnType fnListType (mkConst ``Refine.Outer.NarrowRec.functions) (mkBVar 0))
        (mkApp pred (mkBVar 1)))
      .default
  liftCoreM <| addDecl (.thmDecl {
    name := `Refine.Outer.narrow_shared_with_rec
    levelParams := []
    type := thmType
    value := proofVal
  })

end Refine.Outer.NarrowRecElab

#narrow_shared_facts

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree selectArm_agree selectArm_mem)

/-! ## Sub-world embedding `NarrowRec.W → MultiStarkSource.Aggregate.W` -/

private theorem list_find?_eq_some_unique {α β : Type} [DecidableEq β] (key : α → β)
    {l : List α} (hnodup : (l.map key).Nodup) {x : α} (hmem : x ∈ l) :
    l.find? (fun y => key y == key x) = some x := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.find?]
    · have hne : key a ≠ key x := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨x, hmem', rfl⟩)
      have hbf : (key a == key x) = false := beq_false_of_ne hne
      simp only [List.find?, hbf]
      exact ih hnodup.2 hmem'

private theorem findFunction?_of_mem' {p : Generic.Program F}
    (hnodup : (p.functions.map (·.name)).Nodup)
    {f : Generic.Function F} (hmem : f ∈ p.functions) :
    p.findFunction? f.name = some f := by
  unfold Generic.Program.findFunction?
  exact list_find?_eq_some_unique (·.name) hnodup hmem

set_option maxHeartbeats 2000000 in
private theorem narrow_exprOk_all :
    (NarrowRec.functions.filter (fun f => !(NarrowRecElab.narrowExcluded.contains f.name))).all
      (fun f => exprOk NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals f.body) = true := by
  decide +kernel

private theorem narrow_maps_not_rec :
    NarrowRec.source.tables.maps.all
      (fun m => m.name.toList.head? != some '$' &&
        (MultiStarkSource.Recursion.program.findFunction? m.name).isNone) = true := by
  decide +kernel

private theorem exprOk_constantExpr {excluded : List String} {gs : List (String × Generic.Ty)} :
    ∀ c : Constant F, exprOk excluded gs (constantExpr c) = true
  | .field _ => by simp only [constantExpr, exprOk]
  | .ptr _ a => Empty.elim a
  | .tuple vs => by
    rw [constantExpr, exprOk, exprOkList_iff]
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact exprOk_constantExpr v
  | .construct _ _ vs => by
    rw [constantExpr, exprOk, exprOkList_iff]
    intro e he
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    exact exprOk_constantExpr v
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem hv; omega

/-- **One-way sub-world embedding `NarrowRec.W → MultiStarkSource.Aggregate.W`** on all shared
functions (`IsNarrowShared`), factored through `MultiStarkSource.Recursion.W` via
`rec_to_aggr_subWorld`. -/
theorem narrow_to_aggr_subWorld :
    SubWorld NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared := by
  have hFuncToRec : ∀ name sf, IsNarrowShared name →
      NarrowRec.program.sourceFunction? name = some sf →
      MultiStarkSource.Recursion.program.sourceFunction? name = some sf ∧
        ∃ f ∈ NarrowRec.functions, f.name ∉ NarrowRecElab.narrowExcluded ∧ f.body = sf.body := by
    intro name sf hS h1
    simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h1 ⊢
    cases hsym : (Instance.ofSymbol name).toOption with
    | none => simp [hsym] at h1
    | some key =>
      simp only [IsNarrowShared, hsym] at hS
      simp only [hsym] at h1 ⊢
      cases hff : NarrowRec.program.findFunction? key.name with
      | none => simp [hff] at h1
      | some f =>
        have hmem : f ∈ NarrowRec.functions := List.mem_of_find?_eq_some hff
        have hfName : f.name = key.name := by simpa using List.find?_some hff
        have hNotEx : f.name ∉ NarrowRecElab.narrowExcluded := by rw [hfName]; exact hS
        have hSh := (narrow_shared_with_rec f hmem).resolve_left hNotEx
        obtain ⟨r, hrMem, hfn, hftp, hfp, hfb⟩ := hSh
        have hffR : MultiStarkSource.Recursion.program.findFunction? key.name = some r := by
          rw [← hfName, hfn]
          exact findFunction?_of_mem' NarrowRec.recFunctionNames_nodup hrMem
        simp only [hff, hffR, ← hftp, ← hfp, ← hfb] at h1 ⊢
        cases hargs : (arguments f.typeParams key.types).toOption with
        | none => simp [hargs] at h1
        | some types =>
          simp only [hargs] at h1 ⊢
          have hsf : sf = SourceFunction.mk types
              (List.map (fun x => (x.1, (Generic.Ty.subst types x.2).toCore)) f.params) f.body := by
            simp only [pure, Option.some.injEq] at h1
            exact h1.symm
          exact ⟨h1, f, hmem, hNotEx, by rw [hsf]⟩
  have hPrepToRec : ∀ name, IsNarrowShared name → ∀ args triple,
      NarrowRec.W.prepare name args = .ok triple →
      MultiStarkSource.Recursion.W.prepare name args = .ok triple := by
    intro name hS args triple hprep
    simp only [NarrowRec.W, MultiStarkSource.Recursion.W, NarrowRec.source,
      MultiStarkSource.Recursion.source, Source.world, sourceWorld] at hprep ⊢
    cases h1 : NarrowRec.program.sourceFunction? name with
    | some sf =>
      obtain ⟨h2, -⟩ := hFuncToRec name sf hS h1
      simpa only [h1, h2, NarrowRec.enum_eq_rec] using hprep
    | none =>
      rw [h1] at hprep
      cases hl : lookupMap IxVM.coreTables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        have hfm : ∃ m ∈ NarrowRec.source.tables.maps, m.name = name := by
          unfold lookupMap at hl
          cases hm : IxVM.coreTables.findMap? name with
          | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at hl
          | some m =>
            exact ⟨m, List.mem_of_find?_eq_some hm, by simpa using List.find?_some hm⟩
        obtain ⟨m, hmMem, rfl⟩ := hfm
        have hmChk := List.all_eq_true.mp narrow_maps_not_rec m hmMem
        simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at hmChk
        have hsym : Instance.ofSymbol m.name = .ok ⟨m.name, []⟩ :=
          Instance.ofSymbol_symbol ⟨m.name, []⟩ (fun _ => hmChk.1)
        have h2 : MultiStarkSource.Recursion.program.sourceFunction? m.name = none := by
          simp [Generic.Program.sourceFunction?, hsym, Except.toOption, hmChk.2]
        rw [h2]
        simpa [hl] using hprep
  refine ⟨?_, ?_, ?_⟩
  · intro name hS args triple hprep
    exact rec_to_aggr_subWorld.prepare name (isRecCallee_of_isNarrowShared hS) args triple
      (hPrepToRec name hS args triple hprep)
  · intro T c ht
    exact rec_to_aggr_subWorld.typed T c ht
  · intro name hS args types locals expr hprep
    have hRecPrep := hPrepToRec name hS args (types, locals, expr) hprep
    have hRecClosed := rec_to_aggr_subWorld.closed name (isRecCallee_of_isNarrowShared hS)
      args types locals expr hRecPrep
    cases h1 : NarrowRec.program.sourceFunction? name with
    | some sf =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
      obtain ⟨-, f, hmem, hNotEx, hbodyEq⟩ := hFuncToRec name sf hS h1
      have hfilt : f ∈ NarrowRec.functions.filter
          (fun f => !(NarrowRecElab.narrowExcluded.contains f.name)) :=
        List.mem_filter.mpr ⟨hmem, by simp [hNotEx]⟩
      have hno := List.all_eq_true.mp narrow_exprOk_all f hfilt
      rw [← hbodyEq] at hRecClosed ⊢
      exact subClosed_narrow_of_rec hRecClosed hno
    | none =>
      simp only [NarrowRec.W, NarrowRec.source, Source.world, sourceWorld, h1] at hprep
      cases hl : lookupMap IxVM.coreTables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp [hl, bind, Except.bind, pure, Except.pure] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact subClosed_narrow_of_rec hRecClosed (exprOk_constantExpr c)

/-- Transfer any observed derivation of a shared function (`IsNarrowShared`) from `NarrowRec.W`
into `MultiStarkSource.Aggregate.W` with identical call trace `cs`. -/
theorem narrow_to_aggr_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W name args h r h' cs) (hc : IsNarrowShared name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  ObsFn.transferSub narrow_to_aggr_subWorld ob hc

/-! ## Expression and argument transfer along a `SubWorld` -/

private theorem subClosed_head' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : SubClosed w₁ w₂ S types e :=
  h e List.mem_cons_self

private theorem subClosed_tail' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {e : Generic.Expr F} {es : List (Generic.Expr F)}
    (h : ∀ x ∈ e :: es, SubClosed w₁ w₂ S types x) : ∀ x ∈ es, SubClosed w₁ w₂ S types x :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem subArm_closed' {w₁ w₂ : World F} {S : String → Prop} {types : Types}
    {arms : List (Generic.Pattern F × Generic.Expr F)} {body : Generic.Expr F}
    {w : World F} {heap : Heap F} {v : SourceValue F} {bindings : Environment F Nat}
    (h : ∀ a ∈ arms, SubClosed w₁ w₂ S types a.2)
    (sel : SourceSemantics.selectArm w types heap v arms = .ok (some (bindings, body))) :
    SubClosed w₁ w₂ S types body := by
  obtain ⟨p, hp⟩ := MultiStarkSource.Transfer.selectArm_mem sel
  exact h _ hp

theorem obsExpr_transferSub {w₁ w₂ : World F} {S : String → Prop}
    (sub : SubWorld w₁ w₂ S) {types : Types} {locals : Environment F Nat}
    {expr : Generic.Expr F} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (ev : ObsExpr w₁ types locals expr before result after calls)
    (hc : SubClosed w₁ w₂ S types expr) :
    ObsExpr w₂ types locals expr before result after calls := by
  revert hc
  induction ev using ObsExpr.rec
    (motive_2 := fun types locals exprs before values after calls _ =>
      (∀ e ∈ exprs, SubClosed w₁ w₂ S types e) →
        ObsArgs w₂ types locals exprs before values after calls)
    (motive_3 := fun name args before result after calls _ =>
      S name → ObsFn w₂ name args before result after calls)
    (motive_4 := fun types locals expr before target result after calls _ =>
      SubClosed w₁ w₂ S types expr → ObsExit w₂ types locals expr before target result after calls)
    (motive_5 := fun types locals exprs before target result after calls _ =>
      (∀ e ∈ exprs, SubClosed w₁ w₂ S types e) →
        ObsArgsExit w₂ types locals exprs before target result after calls) with
  | block _ ih => intro hc; cases hc with | control h => exact .block (ih h)
  | blockExit _ ih => intro hc; cases hc with | control h => exact .blockExit (ih h)
  | literal => intro _; exact .literal
  | var lookup => intro _; exact .var lookup
  | global lookup interpreted _ ih =>
    intro hc; cases hc with
    | global agree body =>
      exact .global (agree _ lookup) interpreted (ih (body _ _ lookup interpreted))
  | tuple _ ih => intro hc; cases hc with | tuple h => exact .tuple (ih h)
  | array _ ih => intro hc; cases hc with | array h => exact .array (ih h)
  | «repeat» _ ih => intro hc; cases hc with | «repeat» h => exact .«repeat» (ih h)
  | index _ projected ih => intro hc; cases hc with | index h => exact .index (ih h) projected
  | slice _ sliced ih => intro hc; cases hc with | slice h => exact .slice (ih h) sliced
  | builtin _ applied ih => intro hc; cases hc with | builtin h => exact .builtin (ih h) applied
  | update _ updated ih => intro hc; cases hc with | update h => exact .update (ih h) updated
  | record _ ih => intro hc; cases hc with | record h => exact .record (ih h)
  | member _ projected ih => intro hc; cases hc with | member h => exact .member (ih h) projected
  | construct _ ih => intro hc; cases hc with | construct h => exact .construct (ih h)
  | constructAs _ ih => intro hc; cases hc with | constructAs h => exact .constructAs (ih h)
  | project _ projected ih => intro hc; cases hc with | project h => exact .project (ih h) projected
  | letValue _ matched _ ih₁ ih₂ =>
    intro hc; cases hc with
    | letValue pat value body =>
      exact .letValue (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | store _ ih => intro hc; cases hc with | store h => exact .store (ih h)
  | load _ loaded ih => intro hc; cases hc with | load h => exact .load (ih h) loaded
  | hint _ typed ih => intro hc; cases hc with | hint key => exact .hint (ih key) (sub.typed _ _ typed)
  | neg _ operation ih => intro hc; cases hc with | neg h => exact .neg (ih h) operation
  | binary _ _ operation ih₁ ih₂ =>
    intro hc; cases hc with | binary l r => exact .binary (ih₁ l) (ih₂ r) operation
  | call _ _ ih₁ ih₂ =>
    intro hc; cases hc with | call callee items => exact .call (ih₁ items) (ih₂ callee)
  | matchValue _ selected _ ih₁ ih₂ =>
    intro hc; cases hc with
    | matchValue value pats bodies =>
      exact .matchValue (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (subArm_closed' bodies selected))
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ =>
    rename_i hc; exact .cons (ih₁ (subClosed_head' hc)) (ih₂ (subClosed_tail' hc))
  | intro prepared _ ih =>
    rename_i hS; exact .intro (sub.prepare _ hS _ _ prepared) (ih (sub.closed _ hS _ _ _ _ prepared))
  | returned prepared _ ih =>
    rename_i hS; exact .returned (sub.prepare _ hS _ _ prepared) (ih (sub.closed _ hS _ _ _ _ prepared))
  | exit _ ih => rename_i hc; cases hc with | control h => exact .exit (ih h)
  | exitPayload _ ih => rename_i hc; cases hc with | control h => exact .exitPayload (ih h)
  | fromBlock different _ ih => rename_i hc; cases hc with | control h => exact .fromBlock different (ih h)
  | fromGlobal lookup interpreted _ ih =>
    rename_i hc; cases hc with
    | global agree body =>
      exact .fromGlobal (agree _ lookup) interpreted (ih (body _ _ lookup interpreted))
  | fromTuple _ ih => rename_i hc; cases hc with | tuple h => exact .fromTuple (ih h)
  | fromArray _ ih => rename_i hc; cases hc with | array h => exact .fromArray (ih h)
  | fromRepeat _ ih => rename_i hc; cases hc with | «repeat» h => exact .fromRepeat (ih h)
  | fromIndex _ ih => rename_i hc; cases hc with | index h => exact .fromIndex (ih h)
  | fromSlice _ ih => rename_i hc; cases hc with | slice h => exact .fromSlice (ih h)
  | fromBuiltin _ ih => rename_i hc; cases hc with | builtin h => exact .fromBuiltin (ih h)
  | fromUpdate _ ih => rename_i hc; cases hc with | update h => exact .fromUpdate (ih h)
  | fromRecord _ ih => rename_i hc; cases hc with | record h => exact .fromRecord (ih h)
  | fromMember _ ih => rename_i hc; cases hc with | member h => exact .fromMember (ih h)
  | fromConstruct _ ih => rename_i hc; cases hc with | construct h => exact .fromConstruct (ih h)
  | fromConstructAs _ ih => rename_i hc; cases hc with | constructAs h => exact .fromConstructAs (ih h)
  | fromProject _ ih => rename_i hc; cases hc with | project h => exact .fromProject (ih h)
  | fromLetValue _ ih => rename_i hc; cases hc with | letValue _ h _ => exact .fromLetValue (ih h)
  | letBody _ matched _ ih₁ ih₂ =>
    rename_i hc; cases hc with
    | letValue pat value body =>
      exact .letBody (ih₁ value) ((pat _ _).symm.trans matched) (ih₂ body)
  | fromStore _ ih => rename_i hc; cases hc with | store h => exact .fromStore (ih h)
  | fromLoad _ ih => rename_i hc; cases hc with | load h => exact .fromLoad (ih h)
  | fromHint _ ih => rename_i hc; cases hc with | hint h => exact .fromHint (ih h)
  | fromNeg _ ih => rename_i hc; cases hc with | neg h => exact .fromNeg (ih h)
  | binaryLeft _ ih => rename_i hc; cases hc with | binary l _ => exact .binaryLeft (ih l)
  | binaryRight _ _ ih₁ ih₂ =>
    rename_i hc; cases hc with | binary l r => exact .binaryRight (ih₁ l) (ih₂ r)
  | fromCall _ ih => rename_i hc; cases hc with | call _ items => exact .fromCall (ih items)
  | fromMatchValue _ ih => rename_i hc; cases hc with | matchValue value _ _ => exact .fromMatchValue (ih value)
  | matchBody _ selected _ ih₁ ih₂ =>
    rename_i hc; cases hc with
    | matchValue value pats bodies =>
      exact .matchBody (ih₁ value)
        ((selectArm_agree pats).symm.trans selected)
        (ih₂ (subArm_closed' bodies selected))
  | head _ ih => rename_i hc; exact .head (ih (subClosed_head' hc))
  | tail _ _ ih₁ ih₂ =>
    rename_i hc; exact .tail (ih₁ (subClosed_head' hc)) (ih₂ (subClosed_tail' hc))

theorem obsArgs_transferSub {w₁ w₂ : World F} {S : String → Prop}
    (sub : SubWorld w₁ w₂ S) {types : Types} {locals : Environment F Nat}
    {exprs : List (Generic.Expr F)} {before after : Heap F} {values : List (SourceValue F)}
    {calls : List (Call F)}
    (ev : ObsArgs w₁ types locals exprs before values after calls)
    (hc : ∀ e ∈ exprs, SubClosed w₁ w₂ S types e) :
    ObsArgs w₂ types locals exprs before values after calls := by
  have ht := obsExpr_transferSub sub (.tuple ev) (.tuple hc)
  cases ht with | tuple items => exact items

/-! ## `Blake3Narrow` delta: `NarrowRec.W` → `MultiStarkSource.Aggregate.W` for `Blake3::hash`

`Blake3Narrow` differs from `Blake3` solely in:
1. `Blake3::g_function` having `isInline = false` (already identical under `sourceFunction?`, hence
   in `IsNarrowShared`).
2. `Blake3::finish` prepending `(255, _) => { let () = g_channel_carrier(); layer }` before the
   3 standard match arms.

Since `hash_blocks` calls `compress_chunks` with `block_index = 0`, `compress_chunks` increments
`block_index` only when `block_index ≠ 63` (and resets to `0` via `compress_block` at `63`),
every call to `Blake3::finish` reachable from `Blake3::hash` satisfies `block_index ≤ 63 < 255`.
Hence arm 0 is unreachable, and every derivation of `Blake3::hash` in `NarrowRec.W` transfers
directly to `MultiStarkSource.Aggregate.W` with identical call trace `cs`. -/

section Blake3NarrowDelta

private theorem function_inv_prep {s : Source F} {name : String} {sf : SourceFunction F}
    (hfn : s.program.sourceFunction? name = some sf)
    (free : ControlLower.hasControl sf.body = false)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {calls : List (Call F)}
    (h : ObsFn s.world name args before result after calls) :
    s.world.prepare name args = .ok (sf.types, (sf.params.map Prod.fst).zip args, sf.body) ∧
    ObsExpr s.world sf.types ((sf.params.map Prod.fst).zip args) sf.body before result after calls := by
  cases h with
  | intro prepared body =>
    obtain ⟨rfl, rfl, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
    exact ⟨prepared, body⟩
  | returned prepared body =>
    obtain ⟨-, -, rfl⟩ := Source.world_prepare_of_sourceFunction hfn prepared
    exact (body.hasControl free).elim

private theorem prepare_narrow_to_rec_sameParams {name : String}
    {fnN fnR : Generic.Function F}
    (hN : NarrowRec.program.sourceFunction? name =
      some ⟨[], fnN.params.map (fun p => (p.1, (p.2.subst []).toCore)), fnN.body⟩)
    (hR : MultiStarkSource.Recursion.program.sourceFunction? name =
      some ⟨[], fnR.params.map (fun p => (p.1, (p.2.subst []).toCore)), fnR.body⟩)
    (hp : fnN.params = fnR.params)
    {args : List (SourceValue F)} {locals : Environment F Nat}
    (hprep : NarrowRec.W.prepare name args = .ok ([], locals, fnN.body)) :
    MultiStarkSource.Recursion.W.prepare name args = .ok ([], locals, fnR.body) := by
  simp only [NarrowRec.W, MultiStarkSource.Recursion.W, NarrowRec.source,
    MultiStarkSource.Recursion.source, Source.world, sourceWorld, hN, hR] at hprep ⊢
  unfold SourceFunction.prepare at hprep ⊢
  simp only [hp, NarrowRec.enum_eq_rec] at hprep ⊢
  split at hprep
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
    rw [ite_eq_left hok, hprep.2.1]
  · cases hprep

private theorem matchPattern_literal_eq {w : World F} {types : Types} {heap : Heap F}
    {x : F} {v : SourceValue F} {bs : Environment F Nat}
    (h : w.matchPattern types heap (.literal x) v = .ok (some bs)) :
    v = .field x ∧ bs = [] := by
  cases v <;> simp [SourceSemantics.World.matchPattern, matchPatternWith,
    Aiur.Pattern.bindings] at h
  exact ⟨congrArg Value.field h.1.symm, h.2⟩

private theorem isRec_b3 (name : String)
    (hneq : name.toByteArray.data.toList.head? ≠
      "MultiStark::verify_multi_stark_proof".toByteArray.data.toList.head?)
    (hh : name.toByteArray.data.toList.head? ≠ some 36) :
    IsRecCallee name :=
  isRecCallee_plain (fun e => hneq (congrArg (fun s => s.toByteArray.data.toList.head?) e)) hh

private theorem transfer_let_step {p : Generic.Pattern F} {e b : Generic.Expr F}
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.letValue p e b))
    (hp : patGlobalsOk NarrowRec.narrowGlobals p = true)
    (he : exprOk NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals e = true)
    (ev : ObsExpr NarrowRec.W [] locals (.letValue p e b) h r h' cs)
    (hBody : ∀ {v m bs c1 c2},
      ObsExpr NarrowRec.W [] locals e h v m c1 →
      NarrowRec.W.matchPattern [] m p v = .ok (some bs) →
      ObsExpr NarrowRec.W [] (bs ++ locals) b m r h' c2 →
      cs = c1 ++ c2 →
      SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee [] b →
      ObsExpr MultiStarkSource.Aggregate.W [] (bs ++ locals) b m r h' c2) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals (.letValue p e b) h r h' cs := by
  cases hRec with
  | letValue pat hRecE hRecB =>
    obtain ⟨v, m, bs, c1, c2, evE, hmt, evB, hcs⟩ := ev.letValue_inv
    subst hcs
    have evE' := obsExpr_transferSub narrow_to_aggr_subWorld evE (subClosed_narrow_of_rec hRecE he)
    have hmt' := (patAgree_narrow_of_rec pat hp m v).symm.trans hmt
    exact .letValue evE' hmt' (hBody evE hmt evB rfl hRecB)

private theorem transfer_tail_call {name : String} {ta : Option (List Generic.Ty)}
    {argEs : List (Generic.Expr F)} {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hRec : SubClosed MultiStarkSource.Recursion.W MultiStarkSource.Aggregate.W IsRecCallee []
      (.call name ta argEs))
    (hArgsOk : exprOkList NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals argEs = true)
    (ev : ObsExpr NarrowRec.W [] locals (.call name ta argEs) h r h' cs)
    (hCallee : ∀ {vs m c1 c2},
      ObsArgs NarrowRec.W [] locals argEs h vs m c1 →
      ObsFn NarrowRec.W (instanceName [] name ta) vs m r h' c2 →
      cs = c1 ++ ⟨instanceName [] name ta, vs, m⟩ :: c2 →
      c2.length < cs.length →
      ObsFn MultiStarkSource.Aggregate.W (instanceName [] name ta) vs m r h' c2) :
    ObsExpr MultiStarkSource.Aggregate.W [] locals (.call name ta argEs) h r h' cs := by
  cases hRec with
  | call _ hRecItems =>
    obtain ⟨vs, m, c1, c2, evArgs, evCallee, hcs⟩ := ev.call_inv
    rw [exprOkList_iff] at hArgsOk
    have evArgs' := obsArgs_transferSub narrow_to_aggr_subWorld evArgs
      (fun e he => subClosed_narrow_of_rec (hRecItems e he) (hArgsOk e he))
    have hlt : c2.length < cs.length := by rw [hcs]; simp; omega
    subst hcs
    exact .call evArgs' (hCallee evArgs evCallee rfl hlt)

/-- **`Blake3::finish` transfers from `NarrowRec.W` to `MultiStarkSource.Aggregate.W`** whenever
`block_index ≠ 255` (the unreachable `(255, _) => g_channel_carrier()` arm is skipped). -/
theorem narrow_blake3_finish_to_aggr
    {ba ci cc bd lay r : SourceValue F} {bi : F} {h h' : Heap F} {cs : List (Call F)}
    (hbi : bi ≠ (255 : F))
    (ob : ObsFn NarrowRec.W "Blake3::finish" [ba, .field bi, ci, cc, bd, lay] h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::finish" [ba, .field bi, ci, cc, bd, lay] h r h' cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.finish.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.finish.lookup
    NarrowRec.rec_Blake3_finish_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::finish" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
  refine .intro hAggrPrep ?_
  -- Expose the identical 3 outer `let`s and `restArms` (arm 0 is `(255, _)`)
  have hRestOk : exprOk NarrowRecElab.narrowExcluded NarrowRec.narrowGlobals
      MultiStarkSource.Aggregate.Blake3.finish.body = true := by decide +kernel
  -- Both `NarrowRec.Blake3.finish.body` and `Aggregate.Blake3.finish.body` have the exact shape
  -- `let CHUNK_START = 1; let CHUNK_END = 2; let ROOT = 8; match (block_index, chunk_index) { ... }`
  change ObsExpr NarrowRec.W []
    [("byte_acc", ba), ("block_index", .field bi), ("chunk_index", ci),
     ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
    NarrowRec.Blake3.finish.body h r h' cs at body
  change ObsExpr MultiStarkSource.Aggregate.W []
    [("byte_acc", ba), ("block_index", .field bi), ("chunk_index", ci),
     ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
    MultiStarkSource.Aggregate.Blake3.finish.body h r h' cs
  -- Unfold outer structure of both bodies via definitional equality on the outer 3 lets + match
  dsimp only [NarrowRec.Blake3.finish] at body
  dsimp only [MultiStarkSource.Aggregate.Blake3.finish] at hRecClosed hRestOk ⊢
  -- Peel 3 lets in `body`, `hRecClosed`, `hRestOk`
  obtain ⟨v1, m1, bs1, c1a, c1b, d1, mt1, body1, hc1⟩ := body.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1.literal_inv
  have hbs1 := matchPattern_bind_inv mt1; subst hbs1
  obtain ⟨v2, m2, bs2, c2a, c2b, d2, mt2, body2, hc2⟩ := body1.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2.literal_inv
  have hbs2 := matchPattern_bind_inv mt2; subst hbs2
  obtain ⟨v3, m3, bs3, c3a, c3b, d3, mt3, body3, hc3⟩ := body2.letValue_inv
  obtain ⟨rfl, rfl, rfl⟩ := d3.literal_inv
  have hbs3 := matchPattern_bind_inv mt3; subst hbs3
  cases hRecClosed with | letValue _ _ hRC1 =>
  cases hRC1 with | letValue _ _ hRC2 =>
  cases hRC2 with | letValue _ _ hRC3 =>
  cases hRC3 with | matchValue _ hPatsRec hBodiesRec =>
  simp only [exprOk, patGlobalsOk, Bool.and_eq_true, Bool.true_and, exprOkArms_iff] at hRestOk
  -- Invert `match (block_index, chunk_index)` in `body3`
  obtain ⟨vscr, mscr, bs4, bd4, cm1, cm2, dscr, sel, dbr, hcm⟩ := body3.matchValue_inv
  obtain ⟨vs, dargs, rfl⟩ := dscr.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dbi, da1, rfl⟩ := dargs.cons_inv
  obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
  obtain ⟨_, _, _, _, _, rfl, dci, da2, rfl⟩ := da1.cons_inv
  obtain ⟨lci, rfl, rfl⟩ := dci.var_inv; simp at lci; subst lci
  obtain ⟨rfl, rfl, rfl⟩ := da2.nil_inv
  -- Skip arm 0 `(255, _)` using `hbi : bi ≠ 255`
  rcases selectArm_cons_inv sel with ⟨hm0, -⟩ | ⟨-, selRest⟩
  · obtain ⟨ys, hys, hlen, ml⟩ := matchPattern_tuple_inv hm0
    rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hys
    obtain ⟨rfl, rfl⟩ := hys
    obtain ⟨_, _, hlit, -, -⟩ := matchListWith_cons_cons_inv ml
    have h255 := matchPattern_literal_eq hlit
    exact absurd (Value.field.inj h255.1) hbi
  -- `selRest` selects from `Aggregate.Blake3.finish`'s exact 3 arms!
  have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
    fun a ha => patAgree_narrow_of_rec (hPatsRec a ha) (hRestOk.2 a ha).1
  have hBodies : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
      SubClosed NarrowRec.W MultiStarkSource.Aggregate.W IsNarrowShared [] a.2 :=
    fun a ha => subClosed_narrow_of_rec (hBodiesRec a ha) (hRestOk.2 a ha).2
  have selAggr := (selectArm_agree hPats).symm.trans selRest
  have dbrAggr := obsExpr_transferSub narrow_to_aggr_subWorld dbr (subArm_closed' hBodies selRest)
  subst hc1 hc2 hc3 hcm
  have hmt1' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "CHUNK_START") (.field 1) =
      .ok (some [("CHUNK_START", .field 1)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  have hmt2' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "CHUNK_END") (.field 2) =
      .ok (some [("CHUNK_END", .field 2)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  have hmt3' : MultiStarkSource.Aggregate.W.matchPattern [] mscr (.bind "ROOT") (.field 8) =
      .ok (some [("ROOT", .field 8)]) := by
    simp [SourceSemantics.World.matchPattern, matchPatternWith]
  refine .letValue .literal hmt1' (.letValue .literal hmt2' (.letValue .literal hmt3' ?_))
  exact .matchValue (.tuple (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))) selAggr dbrAggr

private theorem nat_le63_ne255 {k : Nat} (hk : k ≤ 63) : (k : F) ≠ (255 : F) := by
  intro h
  have h' : (k : F) = ((255 : Nat) : F) := by simpa using h
  have hp : Refine.p = 18446744069414584321 := rfl
  have hk255 : k = 255 := Refine.natCast_inj (by unfold Refine.Canon; omega)
    (by unfold Refine.Canon; omega) h'
  omega

private theorem nat_le63_ne63 {k : Nat} (hk : k ≤ 63) (hne : (k : F) ≠ (63 : F)) : k + 1 ≤ 63 := by
  have : k ≠ 63 := fun h => hne (by subst h; simp)
  omega

private theorem narrow_blake3_chunks_block_to_aggr :
    ∀ n : Nat,
      (∀ {inp ba ci cc bd lay r : SourceValue F} {k : Nat} {h h' : Heap F} {cs : List (Call F)},
        cs.length ≤ n → k ≤ 63 →
        ObsFn NarrowRec.W "Blake3::compress_chunks" [inp, ba, .field (k : F), ci, cc, bd, lay]
          h r h' cs →
        ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_chunks"
          [inp, ba, .field (k : F), ci, cc, bd, lay] h r h' cs) ∧
      (∀ {inp ba ci cc bd lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
        cs.length ≤ n →
        ObsFn NarrowRec.W "Blake3::compress_block" [inp, ba, ci, cc, bd, lay] h r h' cs →
        ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_block" [inp, ba, ci, cc, bd, lay]
          h r h' cs) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro inp ba ci cc bd lay r k h h' cs hlen _ ob
      -- Every branch of `compress_chunks` makes at least one call (`finish` / `compress_block` / `compress_chunks`)
      have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_chunks.lookup (by decide +kernel) ob
      dsimp only [NarrowRec.Blake3.compress_chunks, MultiStarkSource.Aggregate.Blake3.compress_chunks] at body
      obtain ⟨_, _, _, _, _, _, _, sel, dbr, hcm⟩ := body.matchValue_inv
      rcases selectArm_cons_inv sel with ⟨-, rfl⟩ | ⟨-, sel1⟩
      · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr.call_inv
        rw [hcal] at hcm; simp [hcs0] at hcm
      · rcases selectArm_cons_inv sel1 with ⟨-, rfl⟩ | ⟨-, sel2⟩
        · obtain ⟨_, _, _, _, _, _, _, dbr2, hlet⟩ := dbr.letValue_inv
          obtain ⟨_, _, _, _, _, _, _, sel3, dbr3, hcm2⟩ := dbr2.matchValue_inv
          rcases selectArm_cons_inv sel3 with ⟨-, rfl⟩ | ⟨-, sel4⟩
          · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr3.call_inv
            rw [hcal] at hcm2; rw [hcm2] at hlet; rw [hlet] at hcm; simp [hcs0] at hcm
          · rcases selectArm_cons_inv sel4 with ⟨-, rfl⟩ | ⟨-, sel5⟩
            · obtain ⟨_, _, _, _, _, _, hcal⟩ := dbr3.call_inv
              rw [hcal] at hcm2; rw [hcm2] at hlet; rw [hlet] at hcm; simp [hcs0] at hcm
            · exact (selectArm_nil_inv sel5).elim
        · exact (selectArm_nil_inv sel2).elim
    · intro inp ba ci cc bd lay r h h' cs hlen ob
      have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.compress_block.lookup (by decide +kernel) ob
      dsimp only [NarrowRec.Blake3.compress_block, MultiStarkSource.Aggregate.Blake3.compress_block] at body
      obtain ⟨_, _, _, _, _, _, _, d1, h1⟩ := body.letValue_inv
      obtain ⟨_, _, _, _, _, _, _, d2, h2⟩ := d1.letValue_inv
      obtain ⟨_, _, _, _, _, _, _, d3, h3⟩ := d2.letValue_inv
      obtain ⟨_, _, _, _, _, d4, _, _, h4⟩ := d3.letValue_inv
      obtain ⟨_, _, _, _, _, _, hcal⟩ := d4.call_inv
      rw [h1, h2, h3, h4, hcal] at hcs0; simp at hcs0
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · -- `Blake3::compress_chunks`
      intro inp ba ci cc bd lay r k h h' cs hlen hk ob
      obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.compress_chunks.lookup (by decide +kernel) ob
      have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.compress_chunks.lookup
        NarrowRec.rec_Blake3_compress_chunks_lookup rfl hprep
      have hIsRec := isRec_b3 "Blake3::compress_chunks" (by decide +kernel) (by decide +kernel)
      have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
      have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
      refine .intro hAggrPrep ?_
      change ObsExpr NarrowRec.W []
        [("input", inp), ("byte_acc", ba), ("block_index", .field (k : F)),
         ("chunk_index", ci), ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
        MultiStarkSource.Aggregate.Blake3.compress_chunks.body h r h' cs at body
      change ObsExpr MultiStarkSource.Aggregate.W []
        [("input", inp), ("byte_acc", ba), ("block_index", .field (k : F)),
         ("chunk_index", ci), ("chunk_count", cc), ("block_digest", bd), ("layer", lay)]
        MultiStarkSource.Aggregate.Blake3.compress_chunks.body h r h' cs
      dsimp only [MultiStarkSource.Aggregate.Blake3.compress_chunks] at body hRecClosed ⊢
      cases hRecClosed with | matchValue hRecScrut hPatsRec hBodiesRec =>
      obtain ⟨vscr, mscr, bs, bd', cm1, cm2, dscr, sel, dbr, hcm⟩ := body.matchValue_inv
      have dscr' := obsExpr_transferSub narrow_to_aggr_subWorld dscr
        (subClosed_narrow_of_rec hRecScrut (by decide +kernel))
      have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
        fun a ha => patAgree_narrow_of_rec (hPatsRec a ha) (by
          rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · cases ha)
      have sel' := (selectArm_agree hPats).symm.trans sel
      subst hcm
      refine .matchValue dscr' sel' ?_
      rcases selectArm_cons_inv sel with ⟨hm0, rfl⟩ | ⟨-, sel1⟩
      · -- Arm `Lists::Node::Nil => finish(...)`
        have hmt0 : bs = [] := by
          obtain ⟨ys, -, hly, ml⟩ := matchPattern_construct_inv hm0
          cases ys with
          | nil => simpa [matchListWith, pure, Except.pure] using ml
          | cons _ _ => simp at hly
        subst hmt0
        have hRecArm := hBodiesRec _ List.mem_cons_self
        refine transfer_tail_call hRecArm (by decide +kernel) dbr fun evArgs evCallee _ _ => ?_
        -- Extract arg 1 (`block_index`) = `.field (k : F)`
        obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dbi, da2, rfl⟩ := da1.cons_inv
        obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
        obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := da6.nil_inv
        rw [instanceName_plain_some] at evCallee ⊢
        exact narrow_blake3_finish_to_aggr (nat_le63_ne255 hk) evCallee
      · rcases selectArm_cons_inv sel1 with ⟨hm1, rfl⟩ | ⟨-, sel2⟩
        · -- Arm `Lists::Node::Cons(head, input) => let byte_acc = ...; match block_index { 63 => ..., _ => ... }`
          obtain ⟨ys, -, hly, ml⟩ := matchPattern_construct_inv hm1
          rcases ys with _ | ⟨yh, _ | ⟨yi, _ | ⟨_, _⟩⟩⟩ <;> simp at hly
          simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
          subst ml
          have hRecArm := hBodiesRec _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine transfer_let_step hRecArm (by decide +kernel) (by decide +kernel) dbr
            fun _ hmtB dbr2 hcsB hRecM => ?_
          have hbsB := matchPattern_bind_inv hmtB; subst hbsB
          cases hRecM with | matchValue hRecBi hPatsBi hBodiesBi =>
          obtain ⟨vbi, mbi, bsBi, bdBi, cbi1, cbi2, dbi, selBi, dbrBi, hcbi⟩ := dbr2.matchValue_inv
          obtain ⟨lbi, rfl, rfl⟩ := dbi.var_inv; simp at lbi; subst lbi
          have hPatsBi' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
              PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
            fun a ha => patAgree_narrow_of_rec (hPatsBi a ha) (by
              rcases List.mem_cons.mp ha with rfl | ha
              · decide +kernel
              · rcases List.mem_cons.mp ha with rfl | ha
                · decide +kernel
                · cases ha)
          have selBi' := (selectArm_agree hPatsBi').symm.trans selBi
          subst hcbi
          refine .matchValue (.var (by simp)) selBi' ?_
          rcases selectArm_cons_inv selBi with ⟨hm63, rfl⟩ | ⟨hno63, selW⟩
          · -- Arm `63 => compress_block(...)`
            have hbs63 := (matchPattern_literal_eq hm63).2; subst hbs63
            have hRec63 := hBodiesBi _ List.mem_cons_self
            refine transfer_tail_call hRec63 (by decide +kernel) dbrBi fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
            obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
            obtain ⟨rfl, rfl, rfl⟩ := da6.nil_inv
            rw [instanceName_plain_some] at evCallee ⊢
            have hlen' : c2.length ≤ n := by
              rw [hcsB] at hlen
              simp only [List.length_append] at hlen hlt
              omega
            exact ih.2 hlen' evCallee
          · rcases selectArm_cons_inv selW with ⟨hmW, rfl⟩ | ⟨-, selN⟩
            · -- Arm `_ => compress_chunks(..., block_index + 1, ...)`
              have hbsW := matchPattern_wildcard_inv hmW; subst hbsW
              have hne63 : (k : F) ≠ (63 : F) := by
                intro heq
                have hlit : NarrowRec.W.matchPattern [] mbi (.literal (63 : F)) (.field (k : F)) =
                    .ok (some []) := by rw [heq]; simp [SourceSemantics.World.matchPattern, matchPatternWith, Aiur.Pattern.bindings]
                rw [hlit] at hno63; cases hno63
              have hk1 : k + 1 ≤ 63 := nat_le63_ne63 hk hne63
              have hRecW := hBodiesBi _ (List.mem_cons_of_mem _ List.mem_cons_self)
              refine transfer_tail_call hRecW (by decide +kernel) dbrBi fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
              obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
              obtain ⟨vbi1, _, _, _, _, rfl, dbi1, da3, rfl⟩ := da2.cons_inv
              obtain ⟨_, _, _, _, _, dbiL, dbiR, hop, rfl⟩ := dbi1.binary_inv
              obtain ⟨lbiL, rfl, rfl⟩ := dbiL.var_inv; simp at lbiL; subst lbiL
              obtain ⟨rfl, rfl, rfl⟩ := dbiR.literal_inv
              simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
              obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
              obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
              rw [instanceName_plain_some] at evCallee ⊢
              have hcast : ((k : F) + 1) = ((k + 1 : Nat) : F) := by push_cast; rfl
              rw [hcast] at evCallee ⊢
              have hlen' : c2.length ≤ n := by
                rw [hcsB] at hlen
                simp only [List.length_append] at hlen hlt
                omega
              exact ih.1 hlen' hk1 evCallee
            · exact (selectArm_nil_inv selN).elim
        · exact (selectArm_nil_inv sel2).elim
    · -- `Blake3::compress_block`
      intro inp ba ci cc bd lay r h h' cs hlen ob
      obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.compress_block.lookup (by decide +kernel) ob
      have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.compress_block.lookup
        NarrowRec.rec_Blake3_compress_block_lookup rfl hprep
      have hIsRec := isRec_b3 "Blake3::compress_block" (by decide +kernel) (by decide +kernel)
      have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
      have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
      refine .intro hAggrPrep ?_
      change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.compress_block.body h r h' cs at body
      dsimp only [MultiStarkSource.Aggregate.Blake3.compress_block] at body hRecClosed ⊢
      refine transfer_let_step hRecClosed (by decide +kernel) (by decide +kernel) body fun _ _ d1 h1 hRC1 => ?_
      refine transfer_let_step hRC1 (by decide +kernel) (by decide +kernel) d1 fun _ _ d2 h2 hRC2 => ?_
      refine transfer_let_step hRC2 (by decide +kernel) (by decide +kernel) d2 fun _ _ d3 h3 hRC3 => ?_
      refine transfer_let_step hRC3 (by decide +kernel) (by decide +kernel) d3 fun _ _ d4 h4 hRC4 => ?_
      cases hRC4 with | matchValue hRecCi hPatsCi hBodiesCi =>
      obtain ⟨vci, mci, bsCi, bdCi, cci1, cci2, dci, selCi, dbrCi, hcci⟩ := d4.matchValue_inv
      have dci' := obsExpr_transferSub narrow_to_aggr_subWorld dci
        (subClosed_narrow_of_rec hRecCi (by decide +kernel))
      have hPatsCi' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
          PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
        fun a ha => patAgree_narrow_of_rec (hPatsCi a ha) (by
          rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · cases ha)
      have selCi' := (selectArm_agree hPatsCi').symm.trans selCi
      subst hcci
      refine .matchValue dci' selCi' ?_
      rcases selectArm_cons_inv selCi with ⟨-, rfl⟩ | ⟨-, selW⟩
      · -- Arm `1023 => let flags; let IV; let layer; compress_chunks(..., 0, ...)`
        have hRCa := hBodiesCi _ List.mem_cons_self
        refine transfer_let_step hRCa (by decide +kernel) (by decide +kernel) dbrCi fun _ _ e1 he1 hRCa1 => ?_
        refine transfer_let_step hRCa1 (by decide +kernel) (by decide +kernel) e1 fun _ _ e2 he2 hRCa2 => ?_
        refine transfer_let_step hRCa2 (by decide +kernel) (by decide +kernel) e2 fun _ _ e3 he3 hRCa3 => ?_
        refine transfer_tail_call hRCa3 (by decide +kernel) e3 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
        obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
        obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
        obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
        obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
        rw [instanceName_plain_some] at evCallee ⊢
        have hlen' : c2.length ≤ n := by
          rw [h1, h2, h3, h4] at hlen; rw [he1, he2, he3] at hlen
          simp only [List.length_append] at hlen hlt ⊢; omega
        exact ih.1 hlen' (by decide) (by simpa using evCallee)
      · rcases selectArm_cons_inv selW with ⟨-, rfl⟩ | ⟨-, selN⟩
        · -- Arm `_ => let chunk_end_flag; let root_flag; let chunk_start_flag; let flags; let block_digest; compress_chunks(..., 0, ...)`
          have hRCb := hBodiesCi _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine transfer_let_step hRCb (by decide +kernel) (by decide +kernel) dbrCi fun _ _ e1 he1 hRCb1 => ?_
          refine transfer_let_step hRCb1 (by decide +kernel) (by decide +kernel) e1 fun _ _ e2 he2 hRCb2 => ?_
          refine transfer_let_step hRCb2 (by decide +kernel) (by decide +kernel) e2 fun _ _ e3 he3 hRCb3 => ?_
          refine transfer_let_step hRCb3 (by decide +kernel) (by decide +kernel) e3 fun _ _ e4 he4 hRCb4 => ?_
          refine transfer_let_step hRCb4 (by decide +kernel) (by decide +kernel) e4 fun _ _ e5 he5 hRCb5 => ?_
          refine transfer_tail_call hRCb5 (by decide +kernel) e5 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
          obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
          obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
          obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
          obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
          rw [instanceName_plain_some] at evCallee ⊢
          have hlen' : c2.length ≤ n := by
            rw [h1, h2, h3, h4] at hlen; rw [he1, he2, he3, he4, he5] at hlen
            simp only [List.length_append] at hlen hlt ⊢; omega
          exact ih.1 hlen' (by decide) (by simpa using evCallee)
        · exact (selectArm_nil_inv selN).elim

theorem narrow_blake3_compress_chunks_to_aggr
    {inp ba ci cc bd lay r : SourceValue F} {k : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hk : k ≤ 63)
    (ob : ObsFn NarrowRec.W "Blake3::compress_chunks" [inp, ba, .field (k : F), ci, cc, bd, lay]
      h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::compress_chunks"
      [inp, ba, .field (k : F), ci, cc, bd, lay] h r h' cs :=
  (narrow_blake3_chunks_block_to_aggr cs.length).1 (le_refl _) hk ob

private theorem narrow_blake3_hash_blocks_to_aggr_le :
    ∀ (n : Nat) {inp bno cc cv lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      cs.length ≤ n →
      ObsFn NarrowRec.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs →
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs := by
  intro n
  induction n with
  | zero =>
    intro inp bno cc cv lay r h h' cs hlen ob
    have hcs0 : cs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    obtain ⟨-, body⟩ := function_inv_prep NarrowRec.Blake3.hash_blocks.lookup (by decide +kernel) ob
    dsimp only [NarrowRec.Blake3.hash_blocks, MultiStarkSource.Aggregate.Blake3.hash_blocks] at body
    obtain ⟨_, _, _, _, _, _, dscr, _, _, hcm⟩ := body.matchValue_inv
    obtain ⟨_, _, _, _, _, _, hcal⟩ := dscr.call_inv
    rw [hcal] at hcm; simp [hcs0] at hcm
  | succ n ih =>
    intro inp bno cc cv lay r h h' cs hlen ob
    obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.hash_blocks.lookup (by decide +kernel) ob
    have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.hash_blocks.lookup
      NarrowRec.rec_Blake3_hash_blocks_lookup rfl hprep
    have hIsRec := isRec_b3 "Blake3::hash_blocks" (by decide +kernel) (by decide +kernel)
    have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
    have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
    refine .intro hAggrPrep ?_
    change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.hash_blocks.body h r h' cs at body
    dsimp only [MultiStarkSource.Aggregate.Blake3.hash_blocks] at body hRecClosed ⊢
    cases hRecClosed with | matchValue hRecScrut hPatsRec hBodiesRec =>
    obtain ⟨vscr, mscr, bs, bd', cm1, cm2, dscr, sel, dbr, hcm⟩ := body.matchValue_inv
    have dscr' := obsExpr_transferSub narrow_to_aggr_subWorld dscr
      (subClosed_narrow_of_rec hRecScrut (by decide +kernel))
    have hPats : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
        PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
      fun a ha => patAgree_narrow_of_rec (hPatsRec a ha) (by
        rcases List.mem_cons.mp ha with rfl | ha
        · decide +kernel
        · rcases List.mem_cons.mp ha with rfl | ha
          · decide +kernel
          · cases ha)
    have sel' := (selectArm_agree hPats).symm.trans sel
    subst hcm
    refine .matchValue dscr' sel' ?_
    rcases selectArm_cons_inv sel with ⟨-, rfl⟩ | ⟨-, sel1⟩
    · -- Arm `BlockRead::Short => compress_chunks(..., 0, ...)`
      have hRC0 := hBodiesRec _ List.mem_cons_self
      refine transfer_tail_call hRC0 (by decide +kernel) dbr fun evArgs evCallee _ _ => ?_
      obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
      obtain ⟨_, _, _, _, _, rfl, d0, da3, rfl⟩ := da2.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := d0.literal_inv
      obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da6, rfl⟩ := da5.cons_inv
      obtain ⟨_, _, _, _, _, rfl, _, da7, rfl⟩ := da6.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := da7.nil_inv
      rw [instanceName_plain_some] at evCallee ⊢
      exact narrow_blake3_compress_chunks_to_aggr (k := 0) (by decide) (by simpa using evCallee)
    · rcases selectArm_cons_inv sel1 with ⟨-, rfl⟩ | ⟨-, sel2⟩
      · -- Arm `BlockRead::Full(block, rest)`
        have hRC1 := hBodiesRec _ (List.mem_cons_of_mem _ List.mem_cons_self)
        refine transfer_let_step hRC1 (by decide +kernel) (by decide +kernel) dbr fun _ _ d1 h1 hR1 => ?_
        refine transfer_let_step hR1 (by decide +kernel) (by decide +kernel) d1 fun _ _ d2 h2 hR2 => ?_
        refine transfer_let_step hR2 (by decide +kernel) (by decide +kernel) d2 fun _ _ d3 h3 hR3 => ?_
        refine transfer_let_step hR3 (by decide +kernel) (by decide +kernel) d3 fun _ _ d4 h4 hR4 => ?_
        refine transfer_let_step hR4 (by decide +kernel) (by decide +kernel) d4 fun _ _ d5 h5 hR5 => ?_
        refine transfer_let_step hR5 (by decide +kernel) (by decide +kernel) d5 fun _ _ d6 h6 hR6 => ?_
        refine transfer_let_step hR6 (by decide +kernel) (by decide +kernel) d6 fun _ _ d7 h7 hR7 => ?_
        refine transfer_let_step hR7 (by decide +kernel) (by decide +kernel) d7 fun _ _ d8 h8 hR8 => ?_
        refine transfer_let_step hR8 (by decide +kernel) (by decide +kernel) d8 fun _ _ d9 h9 hR9 => ?_
        refine transfer_let_step hR9 (by decide +kernel) (by decide +kernel) d9 fun _ _ d10 h10 hR10 => ?_
        cases hR10 with | matchValue hRecM hPatsM hBodiesM =>
        obtain ⟨vm, mm, bsm, bdm, cm1', cm2', dm, selM, dbrM, hcm'⟩ := d10.matchValue_inv
        have dm' := obsExpr_transferSub narrow_to_aggr_subWorld dm
          (subClosed_narrow_of_rec hRecM (by decide +kernel))
        have hPatsM' : ∀ (a : Generic.Pattern F × Generic.Expr F), a ∈ _ →
            PatAgree NarrowRec.W MultiStarkSource.Aggregate.W [] a.1 :=
          fun a ha => patAgree_narrow_of_rec (hPatsM a ha) (by
            rcases List.mem_cons.mp ha with rfl | ha
            · decide +kernel
            · rcases List.mem_cons.mp ha with rfl | ha
              · decide +kernel
              · rcases List.mem_cons.mp ha with rfl | ha
                · decide +kernel
                · cases ha)
        have selM' := (selectArm_agree hPatsM').symm.trans selM
        subst hcm'
        refine .matchValue dm' selM' ?_
        rcases selectArm_cons_inv selM with ⟨-, rfl⟩ | ⟨-, selM1⟩
        · -- Arm `(1, _) => &(LayerNode::Push(layer, digest))`
          exact obsExpr_transferSub narrow_to_aggr_subWorld dbrM
            (subClosed_narrow_of_rec (hBodiesM _ List.mem_cons_self) (by decide +kernel))
        · rcases selectArm_cons_inv selM1 with ⟨-, rfl⟩ | ⟨-, selM2⟩
          · -- Arm `(_, 1) => let IV = iv(); hash_blocks(...)`
            have hRCa := hBodiesM _ (List.mem_cons_of_mem _ List.mem_cons_self)
            refine transfer_let_step hRCa (by decide +kernel) (by decide +kernel) dbrM fun _ _ e1 he1 hRCa1 => ?_
            refine transfer_tail_call hRCa1 (by decide +kernel) e1 fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
            obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
            obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
            obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
            rw [instanceName_plain_some] at evCallee ⊢
            have hlen' : c2.length ≤ n := by
              rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, he1] at hlen
              simp only [List.length_append] at hlen hlt ⊢; omega
            exact ih hlen' evCallee
          · rcases selectArm_cons_inv selM2 with ⟨-, rfl⟩ | ⟨-, selM3⟩
            · -- Arm `(_, _) => hash_blocks(...)`
              have hRCb := hBodiesM _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              refine transfer_tail_call hRCb (by decide +kernel) dbrM fun {_ _ _ c2} evArgs evCallee _ hlt => ?_
              obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
              obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
              obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
              rw [instanceName_plain_some] at evCallee ⊢
              have hlen' : c2.length ≤ n := by
                rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hlen
                simp only [List.length_append] at hlen hlt ⊢; omega
              exact ih hlen' evCallee
            · exact (selectArm_nil_inv selM3).elim
      · exact (selectArm_nil_inv sel2).elim

theorem narrow_blake3_hash_blocks_to_aggr
    {inp bno cc cv lay r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::hash_blocks" [inp, bno, cc, cv, lay] h r h' cs :=
  narrow_blake3_hash_blocks_to_aggr_le cs.length (le_refl _) ob

private theorem isNarrow_compress_layer : IsNarrowShared "Blake3::compress_layer" :=
  isNarrowShared_of_contains "Blake3::compress_layer" (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 800000 in
/-- **`Blake3::hash` transfers directly from `NarrowRec.W` to `MultiStarkSource.Aggregate.W`**
with identical call trace `cs`, closing the entire `Blake3Narrow` delta. -/
theorem narrow_blake3_hash_to_aggr
    {inp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Blake3::hash" [inp] h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [inp] h r h' cs := by
  obtain ⟨hprep, body⟩ := function_inv_prep NarrowRec.Blake3.hash.lookup (by decide +kernel) ob
  have hRecPrep := prepare_narrow_to_rec_sameParams NarrowRec.Blake3.hash.lookup
    NarrowRec.rec_Blake3_hash_lookup rfl hprep
  have hIsRec := isRec_b3 "Blake3::hash" (by decide +kernel) (by decide +kernel)
  have hAggrPrep := rec_to_aggr_subWorld.prepare _ hIsRec _ _ hRecPrep
  have hRecClosed := rec_to_aggr_subWorld.closed _ hIsRec _ _ _ _ hRecPrep
  refine .intro hAggrPrep ?_
  change ObsExpr NarrowRec.W [] _ MultiStarkSource.Aggregate.Blake3.hash.body h r h' cs at body
  dsimp only [MultiStarkSource.Aggregate.Blake3.hash] at body hRecClosed ⊢
  refine transfer_let_step hRecClosed (by decide +kernel) (by decide +kernel) body fun _ _ d1 _ hRC1 => ?_
  cases hRC1 with | call _ hRecCL =>
  obtain ⟨vs, m, c1, c2, dArgs, evCL, hcc⟩ := d1.call_inv
  obtain ⟨vhb, _, _, _, _, rfl, dhb, daNil, rfl⟩ := dArgs.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := daNil.nil_inv
  have hRecHB := hRecCL _ List.mem_cons_self
  have dhb' := transfer_tail_call hRecHB (by decide +kernel) dhb fun evArgs evHB _ _ => by
    obtain ⟨_, _, _, _, _, rfl, _, da1, rfl⟩ := evArgs.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da2, rfl⟩ := da1.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da3, rfl⟩ := da2.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da4, rfl⟩ := da3.cons_inv
    obtain ⟨_, _, _, _, _, rfl, _, da5, rfl⟩ := da4.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := da5.nil_inv
    rw [instanceName_plain_some] at evHB ⊢
    exact narrow_blake3_hash_blocks_to_aggr evHB
  rw [instanceName_plain_some] at evCL
  have evCL' := narrow_to_aggr_obs evCL isNarrow_compress_layer
  subst hcc
  exact .call (.cons dhb' .nil) (by rw [instanceName_plain_some]; exact evCL')

end Blake3NarrowDelta

/-- info: 'Refine.Outer.narrow_to_aggr_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_to_aggr_obs

/-- info: 'Refine.Outer.narrow_blake3_hash_to_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_blake3_hash_to_aggr

end Refine.Outer

/-! ## Derived `.obs` path lemmas for all 18 `PcsMultiArity` + `StarkVerifierOuterHop` functions

Emits `Refine.Outer.NarrowRec.Obs.{W, Names, «f».Path, «f».obs}` for all 18 modified/new functions
of `MultiStark.StarkShrinkNarrow.recursionProgram`. -/

namespace Refine.Outer.NarrowRecDerive
open Lean Elab Command
open Aiur.Generic.Derive

private def elabAllNarrowObs [Target MultiStark.F] : CommandElabM Unit := do
  let table ← match Obs.nameTable MultiStark.F with
    | .ok t => pure t
    | .error e => throwError "narrow obs: {e}"
  let run := Obs.run table Refine.Outer.NarrowRec.source
    (fun n => NarrowRecElab.narrowObsNames.contains n)
  unless run.failures.isEmpty && run.skipped.isEmpty &&
      run.derived.size == NarrowRecElab.narrowObsNames.length do
    throwError "narrow obs: incomplete derivation (derived={run.derived.size}/{NarrowRecElab.narrowObsNames.length}, skipped={run.skipped.toList}, failures={run.failures.toList})"
  elabText "narrow obs (names)" (run.sharedText MultiStark.F)
  for d in run.derived do
    elabText s!"narrow obs ({d.name})" (Obs.openText MultiStark.F ++ d.text ++ "\n" ++ Obs.closeText MultiStark.F)

elab "#narrow_obs_all" : command => @elabAllNarrowObs narrowTarget

end Refine.Outer.NarrowRecDerive

#narrow_obs_all
