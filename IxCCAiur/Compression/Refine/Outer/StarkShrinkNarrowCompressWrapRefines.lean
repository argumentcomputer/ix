import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import Ix.Cert.ProgramBridge.OuterTiling2Sound

/-! # End-to-End Refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`)

Closes P0 #1 (Part 1) for the shipped multi-hop `LeanTiling2V1` statement-root wrapper
`MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`), connecting it
directly to `CompressWrapPure.verifyRootBytes` and `Refine.Lenient.verifyMultiStarkProofPureF`
with **zero** new PCS/FRI proofs:

1. **Section 1 — Prepared `Refine.Outer.NarrowCW` & World Agreement `NarrowCW.W ↔ NarrowRec.W`:**
   - Shares all 432 functions and all metadata (`enums`, `structs`, `tables`, `maps`, `aliases`,
     `consts`) definitionally with `Refine.Outer.NarrowRec.program`, emitting only the 2 new
     `CompressWrap::{statement_bytes,verify_root}` functions.
   - Proves `cw_to_narrow_agree : MultiStarkSource.Transfer.Agree NarrowCW.W NarrowRec.W IsNotCompressWrap`
     and `cw_to_narrow_obs`, transferring every non-`CompressWrap` callee (including
     `MultiStark::verify_multi_stark_proof`, `Blake3::hash`, `StarkIO::read_byte_stream`,
     `StarkHash::b3_flatten_onto`, `StarkHash::b3_w4_onto`, `StarkVerifier::b8_onto`, and
     `UInt32::from_bytes`) into `NarrowRec.W` with identical call trace `cs`.
2. **Section 2 — Arbitrary-Heap `MultiStark::verify_multi_stark_proof` Refinement in `NarrowRec.W`:**
   - Generalizes `verify_multi_stark_proof_narrow_refinesF` from initial heap `[]` to arbitrary
     initial heap `h : Heap Fp` (`verify_multi_stark_proof_narrow_refinesF_heap`).
3. **Section 3 — Refinement of `CompressWrap::statement_bytes`:**
   - Proves `statement_bytes_narrow_refines`: evaluates the `"ix/compress-wrap/v1\0"` domain
     separator and both 32-byte digest flattenings directly to `Refine.RepBytes h' (statementPreimage kd cd) r`.
4. **Section 4 — Canonical `CompressWrap` Mirrors, `CompressWrap::verify_root` Refinement &
   Constructive `OuterTiling2` Lifting:**
   - Shared canonical `CompressWrapMirrorLenient` and strict fuel-64 `CompressWrapMirror`
     (directly hitting `CompressWrapPure.verifyRootBytes = 1`);
   - Deterministic unchaining `compressWrapMirrorLenient_to_recursionEntry` and
     `compressWrapMirrorLenient_knownStatement` (exact `"ix/compress-wrap/v1\0"` collision
     dichotomy);
   - `verify_root_compressWrap_narrow_obs`, `verify_root_compressWrap_narrow_refinesF`,
     `verify_root_compressWrap_narrow_lenient`, `verify_root_compressWrap_narrow_source_lenient`,
     `verify_root_compressWrap_narrow_strict64`,
     `verify_root_compressWrap_narrow_prepared_lenient`, and
     `verify_root_compressWrap_narrow_prepared_strict64`;
   - Constructive bridge-free Option C (`SingleCircuit`) & Option B (`MixedCompact`) lifting:
     `OuterTiling2CompressWrapMirrorLenientHolds`,
     `outerTiling2SingleSourceObsHolds_to_compressWrap_narrow_lenient`, and
     `outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient`.
5. **Section 5 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Fences:**
   Strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `axiom`,
   zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## Section 1: Prepared `Refine.Outer.NarrowCW` & World Agreement `NarrowCW.W ↔ NarrowRec.W` -/

namespace Refine.Outer.NarrowCWElab
open Lean Elab Command
open Aiur

private def emitTwoWith [ToExpr MultiStark.F] (ns : Name)
    (fStmt fRoot : Generic.Function MultiStark.F) : CommandElabM Unit := do
  let fieldType := mkConst ``MultiStark.F
  let functionType := mkApp (mkConst ``Generic.Function) fieldType
  let emit1 (name : Name) (type value : Lean.Expr) : CommandElabM Unit := do
    liftCoreM <| addAndCompile (.defnDecl {
      name, levelParams := [], type, value, hints := .regular 0, safety := .safe })
    liftCoreM <| enableRealizationsForConst name
  emit1 (MultiStarkSource.Elab.functionName ns fStmt.name) functionType (toExpr fStmt)
  emit1 (MultiStarkSource.Elab.functionName ns fRoot.name) functionType (toExpr fRoot)

elab "#narrow_cw_program" : command => Modules.Frontend.uncounted do
  let (source, tables) ← ofExcept (MultiStarkSource.Elab.prepareProgram
    MultiStark.StarkShrinkNarrow.compressWrapProgram
    MultiStark.StarkShrinkNarrow.compressWrapEntry)
  ofExcept (MultiStarkSource.Elab.checkTables source.program.tables tables)
  unless source.program.enums == Refine.Outer.NarrowRec.program.enums &&
      source.program.structs == Refine.Outer.NarrowRec.program.structs &&
      source.program.maps == Refine.Outer.NarrowRec.program.maps &&
      source.program.aliases == Refine.Outer.NarrowRec.program.aliases &&
      source.program.consts == Refine.Outer.NarrowRec.program.consts do
    throwError "NarrowCW metadata differs from Refine.Outer.NarrowRec"
  let recFns := Refine.Outer.NarrowRec.program.functions
  let cwFns := source.program.functions
  unless cwFns.take recFns.length == recFns do
    throwError "NarrowCW functions do not start with NarrowRec.functions"
  match cwFns.drop recFns.length with
  | [fStmt, fRoot] =>
    unless fStmt.name == "CompressWrap::statement_bytes" &&
        fRoot.name == "CompressWrap::verify_root" do
      throwError "NarrowCW suffix names unexpected: {[fStmt.name, fRoot.name]}"
    let quoteField ← liftTermElabM
      (Modules.numeralQuoter (mkConst ``MultiStark.F) (fun x : MultiStark.F => x.val))
    @emitTwoWith quoteField `Refine.Outer.NarrowCW fStmt fRoot
  | rest =>
    throwError "NarrowCW suffix length unexpected: {rest.length}"

end Refine.Outer.NarrowCWElab

#narrow_cw_program

namespace Refine.Outer.NarrowCW
open Aiur Aiur.Generic
open MultiStark (F)

/-- Prepared function list of `MultiStark.StarkShrinkNarrow.compressWrapProgram`, sharing all 432
`NarrowRec.functions` definitionally as an exact prefix. -/
def functions : List (Generic.Function F) :=
  Refine.Outer.NarrowRec.functions ++ [CompressWrap.statement_bytes, CompressWrap.verify_root]

/-- Prepared `Generic.Program` of `MultiStark.StarkShrinkNarrow.compressWrapProgram`. -/
def program : Generic.Program F :=
  ⟨functions,
    MultiStarkSource.Recursion.enums,
    MultiStarkSource.Recursion.structs,
    IxVM.genericTables,
    MultiStarkSource.Recursion.maps,
    MultiStarkSource.Recursion.aliases,
    MultiStarkSource.Recursion.consts⟩

/-- Prepared source of `MultiStark.StarkShrinkNarrow.compressWrapProgram`. -/
def source : Generic.Source F := ⟨program, IxVM.coreTables, IxVM.tablesChecked⟩

/-- Source semantics world of `MultiStark.StarkShrinkNarrow.compressWrapProgram`. -/
abbrev W : SourceSemantics.World F := source.world

/-- Deployed preparation matching `Refine.Outer.NarrowCW.program` and `IxVM.coreTables`. -/
def Matches (prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram) : Prop :=
  prepared.environment.source.program = program ∧
    prepared.environment.source.tables = IxVM.coreTables

theorem Matches.source_eq
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (m : Matches prepared) : prepared.environment.source = source := by
  obtain ⟨hp, ht⟩ := m
  cases hs : prepared.environment.source with
  | mk p t c =>
    rw [hs] at hp ht
    simp only at hp ht
    subst hp ht
    rfl

theorem Matches.world_eq
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (m : Matches prepared) : prepared.environment.source.world = W := by
  rw [m.source_eq]

theorem Matches.evalFn
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} (ev : prepared.EvalFn name args value heap) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.EvalFn W entry.resolved.name args [] value heap := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

theorem Matches.obsFn
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (m : Matches prepared) {name : String} {args : List (SourceValue F)}
    {value : SourceValue F} {heap : Heap F} {calls : List (SourceSemantics.Call F)}
    (ev : prepared.ObsFn name args value heap calls) :
    ∃ entry, prepared.find? name = some entry ∧
      SourceSemantics.ObsFn W entry.resolved.name args [] value heap calls := by
  obtain ⟨entry, found, ev⟩ := ev
  exact ⟨entry, found, m.world_eq ▸ ev⟩

private theorem cw_stmt_not_in_rec :
    (Refine.Outer.NarrowRec.functions.map (·.name)).contains "CompressWrap::statement_bytes" = false := by
  decide +kernel

private theorem cw_root_not_in_rec :
    (Refine.Outer.NarrowRec.functions.map (·.name)).contains "CompressWrap::verify_root" = false := by
  decide +kernel

theorem functionNames_nodup : (functions.map (·.name)).Nodup := by
  have h1 : "CompressWrap::statement_bytes" ∉ Refine.Outer.NarrowRec.functions.map (·.name) := by
    simpa [List.contains_iff_mem] using cw_stmt_not_in_rec
  have h2 : "CompressWrap::verify_root" ∉ Refine.Outer.NarrowRec.functions.map (·.name) := by
    simpa [List.contains_iff_mem] using cw_root_not_in_rec
  have hne : ("CompressWrap::statement_bytes" : String) ≠ "CompressWrap::verify_root" := by decide
  rw [functions, List.map_append]
  refine List.nodup_append.mpr ⟨Refine.Outer.NarrowRec.functionNames_nodup, ?_, ?_⟩
  · simp [CompressWrap.statement_bytes, CompressWrap.verify_root, hne]
  · intro a ha b hb heq
    subst heq
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h1 ha
    · exact h2 ha

theorem CompressWrap.statement_bytes.lookup :
    program.sourceFunction? "CompressWrap::statement_bytes" =
      some { types := [],
             params := CompressWrap.statement_bytes.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := CompressWrap.statement_bytes.body } :=
  Program.sourceFunction?_of_mem (f := CompressWrap.statement_bytes) functionNames_nodup
    (List.mem_append_right _ List.mem_cons_self)
    (Aiur.Generic.head_ne_of_bytes (by decide +kernel)) rfl

theorem CompressWrap.verify_root.lookup :
    program.sourceFunction? "CompressWrap::verify_root" =
      some { types := [],
             params := CompressWrap.verify_root.params.map fun (n, t) => (n, (t.subst []).toCore),
             body := CompressWrap.verify_root.body } :=
  Program.sourceFunction?_of_mem (f := CompressWrap.verify_root) functionNames_nodup
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (Aiur.Generic.head_ne_of_bytes (by decide +kernel)) rfl

end Refine.Outer.NarrowCW

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RecursionEntryPure WireBridge Refine.Lenient
open Refine.StarkVerifier Refine.StarkHash
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStarkRefinement (packDigest8 packDigest8_inj address_blake3Pure_size)
open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.Wire
open CertiFri.Exec.Stark (FixedTrace)
open MultiStark (F)
open MultiStarkSource.Transfer (PatAgree Closed Agree closed_constantExpr)
open MultiStarkSource.Aggregate.Sample (stream_mono)

section NarrowCWTransfer

private def cwExcluded : List String :=
  ["CompressWrap::statement_bytes", "CompressWrap::verify_root"]

/-- Predicate identifying all function/map symbols outside `CompressWrap::{statement_bytes,verify_root}`. -/
def IsNotCompressWrap (name : String) : Prop :=
  match (Instance.ofSymbol name).toOption with
  | some key =>
    key.name ≠ "CompressWrap::statement_bytes" ∧ key.name ≠ "CompressWrap::verify_root"
  | none => True

private theorem isNotCompressWrap_instanceName {name : String} {types : Types}
    {typeArgs : Option (List Generic.Ty)}
    (hne : name ∉ cwExcluded) (hhead : name.toList.head? ≠ some '$') :
    IsNotCompressWrap (instanceName types name typeArgs) := by
  unfold IsNotCompressWrap instanceName
  have hsym := Instance.ofSymbol_symbol ⟨name, (typeArgs.getD []).map (Generic.Ty.subst types)⟩
    (fun _ => hhead)
  rw [hsym]
  simp only [Except.toOption]
  exact ⟨fun h => hne (by simp [cwExcluded, h]), fun h => hne (by simp [cwExcluded, h])⟩

private theorem isNotCompressWrap_plain {name : String}
    (h1 : name ≠ "CompressWrap::statement_bytes")
    (h2 : name ≠ "CompressWrap::verify_root")
    (hd : name.toByteArray.data.toList.head? ≠ some 36) :
    IsNotCompressWrap name := by
  have hd' : name.toList.head? ≠ some '$' := Aiur.Generic.head_ne_of_bytes hd
  have hsym : Instance.ofSymbol name = .ok ⟨name, []⟩ :=
    Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hd')
  simp [IsNotCompressWrap, hsym, Except.toOption, h1, h2]

private theorem cw_list_map_congr_id {α : Type} {f : α → α} :
    ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      cw_list_map_congr_id (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem cw_ty_subst_of_concrete (env : Types) :
    ∀ t : Generic.Ty, t.concrete = true → t.subst env = t
  | .field, _ => by simp [Generic.Ty.subst]
  | .param _, h => by simp [Generic.Ty.concrete, Generic.Ty.parameters] at h
  | .ptr target, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact cw_ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .array target _, h => by
    simp only [Generic.Ty.subst]; congr 1
    exact cw_ty_subst_of_concrete env target
      (by simpa [Generic.Ty.concrete, Generic.Ty.parameters] using h)
  | .tuple items, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact cw_list_map_congr_id fun x hx =>
      cw_ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
  | .named _ args, h => by
    simp only [Generic.Ty.concrete, Generic.Ty.parameters, List.isEmpty_iff,
      List.flatMap_eq_nil_iff] at h
    simp only [Generic.Ty.subst]; congr 1
    exact cw_list_map_congr_id fun x hx =>
      cw_ty_subst_of_concrete env x (by simp [Generic.Ty.concrete, h x hx])
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega
  all_goals have := List.sizeOf_lt_of_mem hx; omega

mutual
private def patNoGlobals : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global _ _ => false
  | .load p | .repeat p _ => patNoGlobals p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps
  | .record _ ps => patNoGlobalsList ps
  | .orElse l r _ => patNoGlobals l && patNoGlobals r

private def patNoGlobalsList : List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patNoGlobals p && patNoGlobalsList ps
end

mutual
private def patFieldGlobalsOk (gs : List (String × Generic.Ty)) : Generic.Pattern F → Bool
  | .literal _ | .wildcard | .bind _ => true
  | .global name (some .field) => gs.contains (name, .field)
  | .global _ _ => false
  | .load p | .repeat p _ => patFieldGlobalsOk gs p
  | .tuple ps | .array ps | .construct _ _ ps | .constructAs _ _ _ ps
  | .record _ ps => patFieldGlobalsOkList gs ps
  | .orElse l r _ => patFieldGlobalsOk gs l && patFieldGlobalsOk gs r

private def patFieldGlobalsOkList (gs : List (String × Generic.Ty)) :
    List (Generic.Pattern F) → Bool
  | [] => true
  | p :: ps => patFieldGlobalsOk gs p && patFieldGlobalsOkList gs ps
end

private def cwGlobalEntryOk (gs : List (String × Generic.Ty)) (e : String × Generic.Ty) : Bool :=
  e.2.concrete &&
  match NarrowCW.W.constant e.1 e.2, NarrowRec.W.constant e.1 e.2 with
  | .ok p, .ok q =>
    p == q && patGlobalsOk gs p &&
    (if e.2 == .field then patNoGlobals p else patFieldGlobalsOk gs p)
  | _, _ => false

set_option maxHeartbeats 2000000 in
private theorem cw_globals_ok :
    NarrowRec.narrowGlobals.all (cwGlobalEntryOk NarrowRec.narrowGlobals) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem narrowRec_cwExprOk_all :
    NarrowRec.functions.all (fun f => exprOk cwExcluded NarrowRec.narrowGlobals f.body) = true := by
  decide +kernel

private theorem cw_typed_eq_rec :
    NarrowCW.W.typed = NarrowRec.W.typed := rfl

private theorem cw_constDepth_eq_rec :
    NarrowCW.W.constDepth = NarrowRec.W.constDepth := rfl

private theorem cw_constant_eq_rec {name : String} {type : Generic.Ty} {types : Types}
    (hmem : (name, type) ∈ NarrowRec.narrowGlobals) :
    type.subst types = type ∧
    ∃ pat, NarrowCW.W.constant name type = .ok pat ∧
      NarrowRec.W.constant name type = .ok pat ∧
      patGlobalsOk NarrowRec.narrowGlobals pat = true ∧
      (if type == .field then patNoGlobals pat else patFieldGlobalsOk NarrowRec.narrowGlobals pat) = true := by
  have h := List.all_eq_true.mp cw_globals_ok (name, type) hmem
  simp only [cwGlobalEntryOk, Bool.and_eq_true] at h
  obtain ⟨hconc, hmatch⟩ := h
  refine ⟨cw_ty_subst_of_concrete types type hconc, ?_⟩
  cases h1 : NarrowCW.W.constant name type with
  | error _ => simp [h1] at hmatch
  | ok p =>
    cases h2 : NarrowRec.W.constant name type with
    | error _ => simp [h1, h2] at hmatch
    | ok q =>
      simp only [h1, h2, Bool.and_eq_true] at hmatch
      obtain ⟨⟨hpq, hpat⟩, hrank⟩ := hmatch
      rw [beq_iff_eq] at hpq
      subst hpq
      exact ⟨p, rfl, rfl, hpat, hrank⟩

private theorem cw_patGlobalsOkList_iff {gs : List (String × Generic.Ty)}
    {ps : List (Generic.Pattern F)} :
    patGlobalsOkList gs ps = true ↔ ∀ p ∈ ps, patGlobalsOk gs p = true := by
  induction ps with
  | nil => simp [patGlobalsOkList]
  | cons p ps ih =>
    simp only [patGlobalsOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem cw_exprOkList_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {es : List (Generic.Expr F)} :
    exprOkList excluded gs es = true ↔ ∀ e ∈ es, exprOk excluded gs e = true := by
  induction es with
  | nil => simp [exprOkList]
  | cons e es ih =>
    simp only [exprOkList, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem cw_exprOkArms_iff {excluded : List String} {gs : List (String × Generic.Ty)}
    {arms : List (Generic.Pattern F × Generic.Expr F)} :
    exprOkArms excluded gs arms = true ↔
      ∀ a ∈ arms, patGlobalsOk gs a.1 = true ∧ exprOk excluded gs a.2 = true := by
  induction arms with
  | nil => simp [exprOkArms]
  | cons a arms ih =>
    rcases a with ⟨p, b⟩
    simp only [exprOkArms, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

private theorem cw_matchListWith_congr {α : Type}
    {f₁ f₂ : α → SourceValue F → Except EvalError (Option (Environment F Nat))}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (xs : List α) (ys : List (SourceValue F)),
      matchListWith f₁ xs ys = matchListWith f₂ xs ys
  | [], [] => rfl
  | a :: xs, b :: ys => by simp only [matchListWith, hf a b, cw_matchListWith_congr hf xs ys]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem matchPatternWith_cw_eq_rec :
    ∀ (d : Nat) (types : Types) (p : Generic.Pattern F),
      patGlobalsOk NarrowRec.narrowGlobals p = true → ∀ heap v,
      matchPatternWith NarrowCW.W.constant d types heap p v =
        matchPatternWith NarrowRec.W.constant d types heap p v
  | _, _, .literal _, _, _, _ => by simp only [matchPatternWith]
  | _, _, .wildcard, _, _, _ => by simp only [matchPatternWith]
  | _, _, .bind _, _, _, _ => by simp only [matchPatternWith]
  | d, types, .global name (some type), h, heap, v => by
    simp only [patGlobalsOk, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨hsub, pat, h1, h2, hpat, -⟩ := cw_constant_eq_rec (types := types) h.2
    cases d with
    | zero => simp only [matchPatternWith]
    | succ d' =>
      simp only [matchPatternWith, hsub, h1, h2, bind, Except.bind]
      exact matchPatternWith_cw_eq_rec d' [] pat hpat heap v
  | _, _, .global _ none, h, _, _ => by simp [patGlobalsOk] at h
  | d, types, .load p, h, heap, v => by
    simp only [patGlobalsOk] at h
    simp only [matchPatternWith, matchPatternWith_cw_eq_rec d types p h]
  | d, types, .repeat p _, h, heap, v => by
    simp only [patGlobalsOk] at h
    have ih := matchPatternWith_cw_eq_rec d types p h heap
    cases v <;> simp only [matchPatternWith, ih]
  | d, types, .tuple ps, h, heap, v => by
    rw [patGlobalsOk, cw_patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowCW.W.constant d types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_cw_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v with
    | tuple vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      exact cw_matchListWith_congr hf ps.attach vs
    | field _ | construct _ _ _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .array ps, h, heap, v => by
    rw [patGlobalsOk, cw_patGlobalsOkList_iff] at h
    have hf : ∀ (q : {x // x ∈ ps}) (u : SourceValue F),
        matchPatternWith NarrowCW.W.constant d types heap q.1 u =
          matchPatternWith NarrowRec.W.constant d types heap q.1 u :=
      fun q u => matchPatternWith_cw_eq_rec d types q.1 (h q.1 q.2) heap u
    cases v with
    | tuple vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      exact cw_matchListWith_congr hf ps.attach vs
    | field _ | construct _ _ _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .construct _ _ ps, h, heap, v => by
    rw [patGlobalsOk, cw_patGlobalsOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact cw_matchListWith_congr
        (fun q u => matchPatternWith_cw_eq_rec d types q.1 (h q.1 q.2) heap u) ps.attach vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .constructAs _ _ _ ps, h, heap, v => by
    rw [patGlobalsOk, cw_patGlobalsOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact cw_matchListWith_congr
        (fun q u => matchPatternWith_cw_eq_rec d types q.1 (h q.1 q.2) heap u) ps.attach vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .record head ps, h, heap, v => by
    rw [patGlobalsOk, cw_patGlobalsOkList_iff] at h
    cases v with
    | construct name ctor vs =>
      simp only [matchPatternWith]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      simp only [bind, Except.bind, pure, Except.pure]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact cw_matchListWith_congr
        (fun child u => by
          cases child with
          | none => rfl
          | some q => exact matchPatternWith_cw_eq_rec d types q.1 (h q.1 q.2) heap u)
        _ vs
    | field _ | tuple _ | ptr _ _ => simp only [matchPatternWith]
  | d, types, .orElse l r _, h, heap, v => by
    simp only [patGlobalsOk, Bool.and_eq_true] at h
    have ihl := matchPatternWith_cw_eq_rec d types l h.1 heap v
    have ihr := matchPatternWith_cw_eq_rec d types r h.2 heap v
    simp only [matchPatternWith, ihl, ihr]
termination_by d _ p => (d, sizeOf p)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.right; have := List.sizeOf_lt_of_mem q.2; omega)

private theorem cw_patAgree_of_ok {types : Types} {p : Generic.Pattern F}
    (hp : patGlobalsOk NarrowRec.narrowGlobals p = true) :
    PatAgree NarrowCW.W NarrowRec.W types p := by
  intro heap v
  show matchPatternWith NarrowCW.W.constant NarrowCW.W.constDepth types heap p v = _
  rw [cw_constDepth_eq_rec]
  exact matchPatternWith_cw_eq_rec NarrowRec.W.constDepth types p hp heap v

mutual
private theorem closed_of_toExpr_noGlobals :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      patNoGlobals p = true → Consts.toExpr p = .ok e →
      Closed NarrowCW.W NarrowRec.W IsNotCompressWrap [] e
  | .literal _, _, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .literal
  | .global _ _, _, hp, _ => by simp [patNoGlobals] at hp
  | .load p, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .store (closed_of_toExpr_noGlobals p e' hp hpe)
  | .repeat p _, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .repeat (closed_of_toExpr_noGlobals p e' hp hpe)
  | .tuple ps, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .tuple (closed_of_toExpr_noGlobals_list ps es hp hm)
  | .array ps, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .array (closed_of_toExpr_noGlobals_list ps es hp hm)
  | .record _ ps, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .record (closed_of_toExpr_noGlobals_list ps es hp hm)
  | .construct (.named _ _) _ ps, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .construct (closed_of_toExpr_noGlobals_list ps es hp hm)
  | .constructAs _ _ _ ps, _, hp, h => by
    simp only [patNoGlobals] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .constructAs (closed_of_toExpr_noGlobals_list ps es hp hm)
  | .construct .field _ _, _, _, h | .construct (.param _) _ _, _, _, h
  | .construct (.ptr _) _ _, _, _, h | .construct (.array _ _) _ _, _, _, h
  | .construct (.tuple _) _ _, _, _, h | .orElse .., _, _, h
  | .wildcard, _, _, h | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h

private theorem closed_of_toExpr_noGlobals_list :
    ∀ (ps : List (Generic.Pattern F)) (es : List (Generic.Expr F)),
      patNoGlobalsList ps = true → ps.mapM Consts.toExpr = .ok es →
      ∀ e ∈ es, Closed NarrowCW.W NarrowRec.W IsNotCompressWrap [] e
  | [], es, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | p :: ps, es, hp, h => by
    simp only [patNoGlobalsList, Bool.and_eq_true] at hp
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
        · exact closed_of_toExpr_noGlobals p x hp.1 hpe
        · exact closed_of_toExpr_noGlobals_list ps rest hp.2 hps x hx
end

private theorem closed_of_fieldGlobal {name : String} {types : Types}
    (hmem : (name, Generic.Ty.field) ∈ NarrowRec.narrowGlobals) :
    Closed NarrowCW.W NarrowRec.W IsNotCompressWrap types (.global name (some .field)) := by
  obtain ⟨hsub, pat, h1, h2, -, hno⟩ := cw_constant_eq_rec (types := types) hmem
  simp only [beq_self_eq_true, ↓reduceIte] at hno
  refine .global (by rw [hsub, h1, h2]) ?_
  intro pat' body hconst hto
  rw [hsub, h1, Except.ok.injEq] at hconst
  subst hconst
  exact closed_of_toExpr_noGlobals pat body hno hto

mutual
private theorem closed_of_toExpr_fieldGlobals :
    ∀ (p : Generic.Pattern F) (e : Generic.Expr F),
      patFieldGlobalsOk NarrowRec.narrowGlobals p = true → Consts.toExpr p = .ok e →
      Closed NarrowCW.W NarrowRec.W IsNotCompressWrap [] e
  | .literal _, _, _, h => by
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .literal
  | .global n (some .field), _, hp, h => by
    simp only [patFieldGlobalsOk, List.contains_iff_mem] at hp
    simp only [Consts.toExpr, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact closed_of_fieldGlobal hp
  | .global _ (some (.param _)), _, hp, _ | .global _ (some (.ptr _)), _, hp, _
  | .global _ (some (.array _ _)), _, hp, _ | .global _ (some (.tuple _)), _, hp, _
  | .global _ (some (.named _ _)), _, hp, _ | .global _ none, _, hp, _ => by
    simp [patFieldGlobalsOk] at hp
  | .load p, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .store (closed_of_toExpr_fieldGlobals p e' hp hpe)
  | .repeat p _, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hpe : Consts.toExpr p with
    | error _ => simp [hpe] at h
    | ok e' =>
      rw [hpe] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .repeat (closed_of_toExpr_fieldGlobals p e' hp hpe)
  | .tuple ps, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .tuple (closed_of_toExpr_fieldGlobals_list ps es hp hm)
  | .array ps, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .array (closed_of_toExpr_fieldGlobals_list ps es hp hm)
  | .record _ ps, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .record (closed_of_toExpr_fieldGlobals_list ps es hp hm)
  | .construct (.named _ _) _ ps, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .construct (closed_of_toExpr_fieldGlobals_list ps es hp hm)
  | .constructAs _ _ _ ps, _, hp, h => by
    simp only [patFieldGlobalsOk] at hp
    simp only [Consts.toExpr, bind, Except.bind] at h
    cases hm : ps.mapM Consts.toExpr with
    | error _ => simp [hm] at h
    | ok es =>
      rw [hm] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      exact .constructAs (closed_of_toExpr_fieldGlobals_list ps es hp hm)
  | .construct .field _ _, _, _, h | .construct (.param _) _ _, _, _, h
  | .construct (.ptr _) _ _, _, _, h | .construct (.array _ _) _ _, _, _, h
  | .construct (.tuple _) _ _, _, _, h | .orElse .., _, _, h
  | .wildcard, _, _, h | .bind _, _, _, h => by
    simp [Consts.toExpr, throw, throwThe, MonadExceptOf.throw] at h

private theorem closed_of_toExpr_fieldGlobals_list :
    ∀ (ps : List (Generic.Pattern F)) (es : List (Generic.Expr F)),
      patFieldGlobalsOkList NarrowRec.narrowGlobals ps = true → ps.mapM Consts.toExpr = .ok es →
      ∀ e ∈ es, Closed NarrowCW.W NarrowRec.W IsNotCompressWrap [] e
  | [], es, _, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | p :: ps, es, hp, h => by
    simp only [patFieldGlobalsOkList, Bool.and_eq_true] at hp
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
        · exact closed_of_toExpr_fieldGlobals p x hp.1 hpe
        · exact closed_of_toExpr_fieldGlobals_list ps rest hp.2 hps x hx
end

private theorem closed_of_cwExprOk :
    ∀ {types : Types} {e : Generic.Expr F},
      exprOk cwExcluded NarrowRec.narrowGlobals e = true →
      Closed NarrowCW.W NarrowRec.W IsNotCompressWrap types e
  | _, .literal _, _ => .literal
  | _, .var _, _ => .var
  | _, .global _ none, _ => .globalNone
  | types, .global name (some type), h => by
    simp only [exprOk, Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨hsub, pat, h1, h2, -, hrank⟩ := cw_constant_eq_rec (types := types) h.2
    refine .global (by rw [hsub, h1, h2]) ?_
    intro pat' body hconst hto
    rw [hsub, h1, Except.ok.injEq] at hconst
    subst hconst
    by_cases hf : type = .field
    · subst hf
      simp only [beq_self_eq_true, ↓reduceIte] at hrank
      exact closed_of_toExpr_noGlobals pat body hrank hto
    · have hbf : (type == .field) = false := beq_false_of_ne hf
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hrank
      exact closed_of_toExpr_fieldGlobals pat body hrank hto
  | _, .tuple es, h => .tuple fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .array es, h => .array fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .repeat e _, h => .repeat (closed_of_cwExprOk h)
  | _, .index e _, h => .index (closed_of_cwExprOk h)
  | _, .slice e _ _, h => .slice (closed_of_cwExprOk h)
  | _, .construct _ _ _ es, h =>
    .construct fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .constructAs _ _ _ es, h =>
    .constructAs fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .record _ es, h => .record fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .member e _, h => .member (closed_of_cwExprOk h)
  | _, .update _ es, h => .update fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .builtin _ es, h => .builtin fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h) e he)
  | _, .project e _, h => .project (closed_of_cwExprOk h)
  | types, .letValue p e b, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .letValue (cw_patAgree_of_ok h.1.1) (closed_of_cwExprOk h.1.2) (closed_of_cwExprOk h.2)
  | _, .store e, h => .store (closed_of_cwExprOk h)
  | _, .load e, h => .load (closed_of_cwExprOk h)
  | _, .hint _ e _, h => .hint (fun _ => by rw [cw_typed_eq_rec]) (closed_of_cwExprOk h)
  | _, .neg e, h => .neg (closed_of_cwExprOk h)
  | _, .binary _ l r, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .binary (closed_of_cwExprOk h.1) (closed_of_cwExprOk h.2)
  | types, .call name typeArgs es, h => by
    simp only [exprOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
    have hne : name ∉ cwExcluded :=
      fun hm => Bool.noConfusion (h.1.1.symm.trans (List.contains_iff_mem.mpr hm))
    exact .call (isNotCompressWrap_instanceName hne h.1.2)
      fun e he => closed_of_cwExprOk ((cw_exprOkList_iff.mp h.2) e he)
  | types, .matchValue e arms, h => by
    simp only [exprOk, Bool.and_eq_true] at h
    exact .matchValue (closed_of_cwExprOk h.1)
      (fun a ha => cw_patAgree_of_ok ((cw_exprOkArms_iff.mp h.2) a ha).1)
      (fun a ha => closed_of_cwExprOk ((cw_exprOkArms_iff.mp h.2) a ha).2)
  | _, .control _ e, h => .control (closed_of_cwExprOk h)
termination_by _ e _ => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | (have := List.sizeOf_lt_of_mem he; omega)
    | (have := List.sizeOf_lt_of_mem ha; cases a; simp_all only [Prod.mk.sizeOf_spec]; omega)
    | omega

private theorem cw_findFunction?_eq_rec {k : String}
    (h1 : k ≠ "CompressWrap::statement_bytes")
    (h2 : k ≠ "CompressWrap::verify_root") :
    NarrowCW.program.findFunction? k = NarrowRec.program.findFunction? k := by
  simp only [Generic.Program.findFunction?, NarrowCW.program, NarrowCW.functions, NarrowRec.program,
    List.find?_append]
  cases h : NarrowRec.functions.find? (fun f => f.name == k) with
  | some f => rfl
  | none =>
    simp only [Option.none_or, List.find?_cons, List.find?_nil]
    have hs : (NarrowCW.CompressWrap.statement_bytes.name == k) = false := by
      simp [NarrowCW.CompressWrap.statement_bytes, beq_eq_false_iff_ne, Ne.symm h1]
    have hr : (NarrowCW.CompressWrap.verify_root.name == k) = false := by
      simp [NarrowCW.CompressWrap.verify_root, beq_eq_false_iff_ne, Ne.symm h2]
    simp [hs, hr]

private theorem cw_sourceFunction?_eq_rec {name : String} (hnc : IsNotCompressWrap name) :
    NarrowCW.program.sourceFunction? name = NarrowRec.program.sourceFunction? name := by
  simp only [Generic.Program.sourceFunction?, bind, Option.bind]
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => rfl
  | some key =>
    simp only [IsNotCompressWrap, hsym] at hnc
    dsimp only
    rw [cw_findFunction?_eq_rec hnc.1 hnc.2]

/-- **Two-way world agreement `NarrowCW.W ↔ NarrowRec.W`** on all callees outside
`CompressWrap::{statement_bytes,verify_root}` (`IsNotCompressWrap`). -/
theorem cw_to_narrow_agree :
    Agree NarrowCW.W NarrowRec.W IsNotCompressWrap where
  prepare name hnc args := by
    simp only [NarrowCW.W, NarrowRec.W, NarrowCW.source, NarrowRec.source, Source.world, sourceWorld]
    rw [cw_sourceFunction?_eq_rec hnc]
    rfl
  closed name hnc args types locals expr hprep := by
    cases h1 : NarrowCW.program.sourceFunction? name with
    | some sf =>
      obtain ⟨rfl, -, rfl⟩ := Source.world_prepare_of_sourceFunction h1 hprep
      rw [cw_sourceFunction?_eq_rec hnc] at h1
      simp only [Generic.Program.sourceFunction?, bind, Option.bind] at h1
      cases hsym : (Instance.ofSymbol name).toOption with
      | none => simp [hsym] at h1
      | some key =>
        simp only [hsym] at h1
        cases hff : NarrowRec.program.findFunction? key.name with
        | none => simp [hff] at h1
        | some f =>
          simp only [hff] at h1
          cases hargs : (arguments f.typeParams key.types).toOption with
          | none => simp [hargs] at h1
          | some ts =>
            simp only [hargs, pure, Option.some.injEq] at h1
            have hbody : sf.body = f.body := by rw [← h1]
            rw [hbody]
            exact closed_of_cwExprOk
              (List.all_eq_true.mp narrowRec_cwExprOk_all f (List.mem_of_find?_eq_some hff))
    | none =>
      simp only [NarrowCW.W, NarrowCW.source, Source.world, sourceWorld, h1] at hprep
      cases hl : lookupMap IxVM.coreTables name args with
      | error _ => simp [hl, bind, Except.bind] at hprep
      | ok c =>
        simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hprep
        obtain ⟨rfl, rfl, rfl⟩ := hprep
        exact closed_constantExpr c

/-- Transfer any observed derivation of a non-`CompressWrap` callee from `NarrowCW.W` into
`NarrowRec.W` with identical call trace `cs`. -/
theorem cw_to_narrow_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowCW.W name args h r h' cs) (hnc : IsNotCompressWrap name) :
    ObsFn NarrowRec.W name args h r h' cs :=
  MultiStarkSource.Transfer.ObsFn.transfer cw_to_narrow_agree ob hnc

private theorem cw_to_aggr_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn NarrowCW.W name args h r h' cs)
    (hnc : IsNotCompressWrap name) (hsh : IsNarrowShared name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  narrow_to_aggr_obs (cw_to_narrow_obs ob hnc) hsh

attribute [irreducible] IsNotCompressWrap

private theorem isNotCW_rbs : IsNotCompressWrap "StarkIO::read_byte_stream" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_rbs : IsNarrowShared "StarkIO::read_byte_stream" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

private theorem isNotCW_b3Hash : IsNotCompressWrap "Blake3::hash" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotCW_packDigest : IsNotCompressWrap "Blake3::pack_digest" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_packDigest : IsNarrowShared "Blake3::pack_digest" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

private theorem isNotCW_verifyMs : IsNotCompressWrap "MultiStark::verify_multi_stark_proof" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotCW_flattenOnto : IsNotCompressWrap "StarkHash::b3_flatten_onto" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_flattenOnto : IsNarrowShared "StarkHash::b3_flatten_onto" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

private theorem isNotCW_w4Onto : IsNotCompressWrap "StarkHash::b3_w4_onto" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_w4Onto : IsNarrowShared "StarkHash::b3_w4_onto" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

private theorem isNotCW_b8Onto : IsNotCompressWrap "StarkVerifier::b8_onto" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_b8Onto : IsNarrowShared "StarkVerifier::b8_onto" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

private theorem isNotCW_u32FromBytes : IsNotCompressWrap "UInt32::from_bytes" :=
  isNotCompressWrap_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNarrow_u32FromBytes : IsNarrowShared "UInt32::from_bytes" :=
  isNarrowShared_of_contains _ (by decide +kernel) (by decide +kernel)

end NarrowCWTransfer

/-! ## Section 2: Arbitrary-Heap Refinement of `MultiStark::verify_multi_stark_proof` in `NarrowRec.W` -/

section ArbitraryHeapNarrowRec

private theorem cwDigest8OfWords_of_digestWV_eq {a : Digest8} {w : Digest32Words}
    (h : IxVM.Refinement.digestValue a = Refine.Aggregation.digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digestValue, Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ,
    List.ofFn_zero, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h0.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h1.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h2.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h3.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h4.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h5.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h6.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h7.symm

private theorem cwRepBytes_nil_of_load_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : Refine.RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem cwStream_hash_pack {tag xidx xlen : F} {dig : Digest8}
    {bytesV dhV : SourceValue F} {h m1 m2 m3 : Heap F} {cs1 cs2 cs3 : List (Call F)}
    (evRbs : ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
      [.field tag, .field xidx, .field xlen] h bytesV m1 cs1)
    (evH : ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] m1 dhV m2 cs2)
    (evP : ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest"
      [dhV] m2 (IxVM.Refinement.digestValue dig) m3 cs3)
    (hfb : Refine.FieldArgsBounded cs1 Refine.callBound) :
    ∃ (ba : ByteArray) (dw : Digest32Words),
      Heap.Extends h m3 ∧
      ba.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes ba.data.toList)) = dw ∧
      packDigest8 (Address.blake3Pure ba) = dig ∧
      digest8OfWords dw = dig ∧
      Refine.RepBytes m3 (ofBytes ba.data.toList) bytesV := by
  obtain ⟨e1, l, hlLen, hst⟩ := read_byte_stream_bounded evRbs hfb
  have hl64 : l.length < 2 ^ 64 := lt_of_le_of_lt hlLen (by decide)
  obtain ⟨e2, hdwEq⟩ := Refine.Aggregation.pack_hash_spec hst hl64 evH.erase evP.erase
  let ba : ByteArray := ⟨l.toArray⟩
  let dw : Digest32Words := packDigest (blake3HashBytes (ofBytes l))
  have hbaSize : ba.size ≤ 8 * Refine.callBound + 7 := by
    simpa [ba, ByteArray.size] using hlLen
  have hba64 : ba.size < 2 ^ 64 := lt_of_le_of_lt hbaSize (by decide)
  have hdwDig : digest8OfWords dw = dig := cwDigest8OfWords_of_digestWV_eq hdwEq
  have hbaDig : packDigest8 (Address.blake3Pure ba) = dig := by
    rw [packDigest8_blake3Pure_eq ba hba64]
    simpa [ba] using hdwDig
  refine ⟨ba, dw, e1.trans e2, hbaSize, by simp [ba, dw], hbaDig, hdwDig, ?_⟩
  have htoL : ba.data.toList = l := by simp [ba]
  rw [htoL]
  exact ⟨l, rfl, stream_mono e2 hst⟩

/-- **Arbitrary-heap refinement of `MultiStark::verify_multi_stark_proof` in `NarrowRec.W`**:
exact generalization of `verify_multi_stark_proof_narrow_refinesF` from initial heap `[]` to any
initial heap `h0`, needed when called inside `CompressWrap::verify_root`. -/
theorem verify_multi_stark_proof_narrow_refinesF_heap {fuel : Nat} {a b : Digest8}
    {h0 : Heap Fp} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] h0 value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8 (Address.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  obtain ⟨_, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, m1, m2, m3, m4, m5, m6, m7, m8, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    evRbs1, evH1, evP1, evSys, hldS, evRbs2, evH2, evP2, evCl, hldC, evBat,
    hsub1, hsub5, hsub8, hsub9⟩ := verify_multi_stark_proof_narrow_obs ob
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  obtain ⟨kb, sd, -, hkbSize, hsdEq, hkbDig, hsdA, hkbRep⟩ :=
    cwStream_hash_pack evRbs1 evH1 evP1 (hfb.mono hsub1)
  obtain ⟨-, sysV', srest', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines evSys.erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil (cwRepBytes_nil_of_load_nil hrbS hldS)
  obtain ⟨cb, cd, e47, hcbSize, hcdEq, hcbDig, hcdB, hcbRep⟩ :=
    cwStream_hash_pack evRbs2 evH2 evP2 (hfb.mono hsub5)
  obtain ⟨e6, hClLaxOk, claimsV', crest', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax evCl hcbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil :=
    cwRepBytes_nil_of_load_nil hrbC hldC
  refine ⟨kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hkbDig, hsdA, hcdEq, hcbDig, hcdB,
    hSysOk, hClLaxOk, hClLaxRest, ?_⟩
  intro hcb35
  have hcl35 : cb.data.toList.length < 2 ^ 35 := by
    rw [Array.length_toList]; exact hcb35
  have hClEq : readClaims (ofBytes cb.data.toList) =
      Refine.SysDes.readClaimsLax (ofBytes cb.data.toList) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cb.data.toList)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : Refine.RepU64ListList m8 (readClaims (ofBytes cb.data.toList)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : Refine.StarkVerifier.ClaimsTotalOk (readClaims (ofBytes cb.data.toList)).val (2 ^ 32) := by
    rw [hClEq]; exact Refine.StarkVerifier.claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcore⟩ := verify_batch_at_narrow_coreF (fuel := fuel) hSysOk hClOk
    (Refine.repSys_mono (e47.trans e6) hSysRep) hClRep hClTotal evBat
    (hfb.mono hsub9) (hsamp.mono fun c hc => hsub9 hc)
  refine ⟨pb, ?_⟩
  unfold verifyMultiStarkProofPureF
  rw [verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨hsdEq, hcdEq, hcore⟩

end ArbitraryHeapNarrowRec

/-! ## Section 3: Refinement of `CompressWrap::statement_bytes` in `NarrowCW.W` -/

section StatementBytesRefines

private theorem cwObsArgs_cons_lit {locals : Environment F Nat} {x : F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs NarrowCW.W [] locals (.literal x :: es) h vs h' cs) :
    ∃ vs', vs = .field x :: vs' ∧ ObsArgs NarrowCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dl, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl.literal_inv
  exact ⟨vs', rfl, a'⟩

private theorem cwObsArgs_cons_var {locals : Environment F Nat} {x : String} {v : SourceValue F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs NarrowCW.W [] locals (.var x :: es) h vs h' cs)
    (hx : locals.find? (·.1 == x) = some (x, v)) :
    ∃ vs', vs = v :: vs' ∧ ObsArgs NarrowCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dv, a', rfl⟩ := a.cons_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hx] at lv
  obtain ⟨rfl⟩ := Option.some.inj (congrArg (Option.map Prod.snd) lv)
  exact ⟨vs', rfl, a'⟩

private def cwStatementBytesConsts : List (String × Nat) :=
  [("UInt8::BYTE_105", 105), ("UInt8::BYTE_120", 120), ("UInt8::BYTE_47", 47),
   ("UInt8::BYTE_99", 99), ("UInt8::BYTE_111", 111), ("UInt8::BYTE_109", 109),
   ("UInt8::BYTE_112", 112), ("UInt8::BYTE_114", 114), ("UInt8::BYTE_101", 101),
   ("UInt8::BYTE_115", 115), ("UInt8::BYTE_45", 45), ("UInt8::BYTE_119", 119),
   ("UInt8::BYTE_97", 97), ("UInt8::BYTE_118", 118), ("UInt8::BYTE_49", 49),
   ("UInt8::BYTE_0", 0)]

private def cwByteConstOk (e : String × Nat) : Bool :=
  match NarrowCW.W.constant e.1 .field with
  | .ok (.literal x) => x == (e.2 : F)
  | _ => false

private theorem cw_byte_consts_ok :
    cwStatementBytesConsts.all cwByteConstOk = true := by
  decide +kernel

private theorem cw_byte_const {name : String} {b : Nat}
    (hmem : (name, b) ∈ cwStatementBytesConsts) :
    NarrowCW.W.constant name (Generic.Ty.subst [] .field) = .ok (.literal (b : F)) := by
  have h := List.all_eq_true.mp cw_byte_consts_ok (name, b) hmem
  unfold cwByteConstOk at h
  cases hc : NarrowCW.W.constant name .field with
  | error _ => simp [hc] at h
  | ok p =>
    cases p with
    | literal x =>
      simp only [hc, beq_iff_eq] at h
      subst h
      simpa only [Generic.Ty.subst] using hc
    | _ => simp [hc] at h

private theorem cwObsArgs_cons_global_byte {locals : Environment F Nat} {name : String} {b : Nat}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs NarrowCW.W [] locals (.global name (some .field) :: es) h vs h' cs)
    (hmem : (name, b) ∈ cwStatementBytesConsts) :
    ∃ vs', vs = .field (b : F) :: vs' ∧ ObsArgs NarrowCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dg, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dg.global_literal_inv (cw_byte_const hmem)
  exact ⟨vs', rfl, a'⟩

private theorem cw_array_byte8_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    {h h' : Heap F} {v : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr NarrowCW.W [] locals
      (.array [.global n0 (some .field), .global n1 (some .field),
               .global n2 (some .field), .global n3 (some .field),
               .global n4 (some .field), .global n5 (some .field),
               .global n6 (some .field), .global n7 (some .field)]) h v h' cs)
    (h0 : (n0, b0) ∈ cwStatementBytesConsts) (h1 : (n1, b1) ∈ cwStatementBytesConsts)
    (h2 : (n2, b2) ∈ cwStatementBytesConsts) (h3 : (n3, b3) ∈ cwStatementBytesConsts)
    (h4 : (n4, b4) ∈ cwStatementBytesConsts) (h5 : (n5, b5) ∈ cwStatementBytesConsts)
    (h6 : (n6, b6) ∈ cwStatementBytesConsts) (h7 : (n7, b7) ∈ cwStatementBytesConsts) :
    v = Refine.u64V ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, a0, rfl⟩ := d.array_inv
  obtain ⟨_, rfl, a1⟩ := cwObsArgs_cons_global_byte a0 h0
  obtain ⟨_, rfl, a2⟩ := cwObsArgs_cons_global_byte a1 h1
  obtain ⟨_, rfl, a3⟩ := cwObsArgs_cons_global_byte a2 h2
  obtain ⟨_, rfl, a4⟩ := cwObsArgs_cons_global_byte a3 h3
  obtain ⟨_, rfl, a5⟩ := cwObsArgs_cons_global_byte a4 h4
  obtain ⟨_, rfl, a6⟩ := cwObsArgs_cons_global_byte a5 h5
  obtain ⟨_, rfl, a7⟩ := cwObsArgs_cons_global_byte a6 h6
  obtain ⟨_, rfl, a8⟩ := cwObsArgs_cons_global_byte a7 h7
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  exact ⟨rfl, rfl, rfl⟩

private theorem statement_bytes_noControl :
    ControlLower.hasControl NarrowCW.CompressWrap.statement_bytes.body = false := by
  decide +kernel

private theorem w4_v1_eq :
    IxVM.Refinement.Ingress.wv (UInt32.ofNat (47 + 256 * 118 + 65536 * 49 + 16777216 * 0)) =
      .tuple [.field ((47 : Nat) : F), .field ((118 : Nat) : F),
              .field ((49 : Nat) : F), .field ((0 : Nat) : F)] := by
  rfl

private theorem statementPreimage_eq_b8_b8_u32 (kd cd : Digest32) :
    u64BytesOnto ⟨105, 120, 47, 99, 111, 109, 112, 114⟩
      (u64BytesOnto ⟨101, 115, 115, 45, 119, 114, 97, 112⟩
        (u32Onto (UInt32.ofNat (47 + 256 * 118 + 65536 * 49 + 16777216 * 0))
          (digest32Onto kd (digest32Onto cd .nil)))) =
    statementPreimage kd cd := by
  rfl

/-- **Exact refinement of `CompressWrap::statement_bytes` in `NarrowCW.W`**:
evaluates `"ix/compress-wrap/v1\0" ‖ key_digest ‖ claims_digest` directly to
`Refine.RepBytes h' (StarkWire.statementPreimage kd cd) r`. -/
theorem statement_bytes_narrow_refines {kd cd : Digest32} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (ob : ObsFn NarrowCW.W "CompressWrap::statement_bytes" [cvV kd, cvV cd] h r h' cs) :
    Heap.Extends h h' ∧ Refine.RepBytes h' (statementPreimage kd cd) r := by
  have body := ob.function_inv NarrowCW.CompressWrap.statement_bytes.lookup statement_bytes_noControl
  simp only [NarrowCW.CompressWrap.statement_bytes, List.map, List.zip] at body
  -- 1. let tail = b3_flatten_onto(key_digest, b3_flatten_onto(claims_digest, &(Lists::Node::Nil)))
  obtain ⟨tailV, m3, _, _, _, dTail, mtTail, dOut, _⟩ := body.letValue_inv
  obtain ⟨_, _, _, _, aF2, evF2, _⟩ := dTail.call_inv
  obtain ⟨_, rfl, aF2a⟩ := cwObsArgs_cons_var aF2 rfl
  obtain ⟨vF1, _, _, _, _, rfl, dF1, aF2b, _⟩ := aF2a.cons_inv
  obtain ⟨_, _, _, _, aF1, evF1, _⟩ := dF1.call_inv
  obtain ⟨_, rfl, aF1a⟩ := cwObsArgs_cons_var aF1 rfl
  obtain ⟨vNil, _, _, _, _, rfl, dNil, aF1b, _⟩ := aF1a.cons_inv
  obtain ⟨vCtor, m0, dCtor, hptr, hm0⟩ := dNil.store_inv
  obtain ⟨vsNil, aNil, hvCtor⟩ := dCtor.construct_inv
  obtain ⟨rfl, rfl, rfl⟩ := aNil.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aF1b.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aF2b.nil_inv
  rw [instanceName_plain_some] at evF1 evF2
  have hmtTail := matchPattern_bind_inv mtTail
  subst hmtTail
  rw [MultiStarkSource.Aggregate.Leaf.node_instance] at hvCtor
  subst hvCtor
  simp only [Value.type] at hptr
  subst hptr hm0
  have e0 : Heap.Extends m0 (m0 ++ [.construct IxVM.Refinement.byteStreamEnum "Nil" []]) :=
    Heap.Extends.snoc m0 _
  have hNilRep := Refine.StarkVerifier.repBytes_nil_snoc m0
  obtain ⟨e1, hRep1⟩ := b3_flatten_onto_refines hNilRep
    (cw_to_aggr_obs evF1 isNotCW_flattenOnto isNarrow_flattenOnto).erase
  obtain ⟨e2, hRep2⟩ := b3_flatten_onto_refines hRep1
    (cw_to_aggr_obs evF2 isNotCW_flattenOnto isNarrow_flattenOnto).erase
  -- 2. b8_onto("ix/compr", b8_onto("ess-wrap", b3_w4_onto(from_bytes("/v1\0"), tail)))
  obtain ⟨_, _, _, _, aB1, evB1, _⟩ := dOut.call_inv
  obtain ⟨vArr1, _, _, _, _, rfl, dArr1, aB1a, _⟩ := aB1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := cw_array_byte8_inv 105 120 47 99 111 109 112 114 dArr1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨vB2, _, _, _, _, rfl, dB2, aB1b, _⟩ := aB1a.cons_inv
  obtain ⟨_, _, _, _, aB2, evB2, _⟩ := dB2.call_inv
  obtain ⟨vArr2, _, _, _, _, rfl, dArr2, aB2a, _⟩ := aB2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := cw_array_byte8_inv 101 115 115 45 119 114 97 112 dArr2
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨vW4, _, _, _, _, rfl, dW4, aB2b, _⟩ := aB2a.cons_inv
  obtain ⟨_, _, _, _, aW4, evW4, _⟩ := dW4.call_inv
  obtain ⟨vFrom, _, _, _, _, rfl, dFrom, aW4a, _⟩ := aW4.cons_inv
  obtain ⟨_, _, _, _, aFrom, evFrom, _⟩ := dFrom.call_inv
  obtain ⟨vArr4, _, _, _, _, rfl, dArr4, aFromNil, _⟩ := aFrom.cons_inv
  obtain ⟨_, a40, rfl⟩ := dArr4.array_inv
  obtain ⟨_, rfl, a41⟩ := cwObsArgs_cons_global_byte a40 (b := 47) (by decide)
  obtain ⟨_, rfl, a42⟩ := cwObsArgs_cons_global_byte a41 (b := 118) (by decide)
  obtain ⟨_, rfl, a43⟩ := cwObsArgs_cons_global_byte a42 (b := 49) (by decide)
  obtain ⟨_, rfl, a44⟩ := cwObsArgs_cons_global_byte a43 (b := 0) (by decide)
  obtain ⟨rfl, rfl, rfl⟩ := a44.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aFromNil.nil_inv
  obtain ⟨_, rfl, aW4b⟩ := cwObsArgs_cons_var aW4a rfl
  obtain ⟨rfl, rfl, rfl⟩ := aW4b.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aB2b.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aB1b.nil_inv
  rw [instanceName_plain_some] at evFrom evW4 evB2 evB1
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Mmcs.u32_fromBytes_spec
    (cw_to_aggr_obs evFrom isNotCW_u32FromBytes isNarrow_u32FromBytes).erase
  have evW4' := (cw_to_aggr_obs evW4 isNotCW_w4Onto isNarrow_w4Onto).erase
  rw [← w4_v1_eq] at evW4'
  obtain ⟨e3, hRep3⟩ := b3_w4_onto_refines hRep2 evW4'
  have hOk2 : Refine.U64Ok ⟨101, 115, 115, 45, 119, 114, 97, 112⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hOk1 : Refine.U64Ok ⟨105, 120, 47, 99, 111, 109, 112, 114⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨e4, hRep4⟩ := b8_onto_refines hOk2 hRep3
    (cw_to_aggr_obs evB2 isNotCW_b8Onto isNarrow_b8Onto)
  obtain ⟨e5, hRep5⟩ := b8_onto_refines hOk1 hRep4
    (cw_to_aggr_obs evB1 isNotCW_b8Onto isNarrow_b8Onto)
  rw [statementPreimage_eq_b8_b8_u32] at hRep5
  exact ⟨((((e0.trans e1).trans e2).trans e3).trans e4).trans e5, hRep5⟩

end StatementBytesRefines

/-! ## Section 4: Canonical `CompressWrap` Mirrors, `CompressWrap::verify_root` Refinement & `OuterTiling2` Lifting -/

section CompressWrapRefines

/-- **Unconditional lenient mirror statement of `CompressWrap::verify_root` / `FixedHop::verify_root`**
on public inputs `(reserved, stmtDig : Digest8)`:
1. All 8 reserved words are zero (`∀ i, reserved i = 0`);
2. Concrete system bytes `kb` and claims bytes `cb` (each `< 2 ^ 64`) hash via BLAKE3 to `sd`, `cd`,
   with `"ix/compress-wrap/v1\0"` statement digest `computeStatementDigest kb cb` packing to `stmtDig`;
3. `kb` and `cb` decode canonically under `readSystem` and `readClaimsLax` (empty remainder), and
   whenever `cb.size < 2 ^ 35` there exist lenient sampler fuel `fuel` and proof `pb` accepted by
   `verifyMultiStarkProofPureF fuel sd cd kb cb pb = 1`. -/
def CompressWrapMirrorLenient (reserved stmtDig : Digest8) : Prop :=
  (∀ i : Fin 8, reserved i = 0) ∧
  ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
    kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
      stmtDig ∧
    (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ (fuel : Nat) (pb : ByteArray),
        verifyMultiStarkProofPureF fuel sd cd
          (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)

/-- **Strict fuel-64 mirror statement directly hitting `CompressWrapPure.verifyRootBytes = 1`**
on public inputs `(reserved, stmtDig : Digest8)`. -/
def CompressWrapMirror (reserved stmtDig : Digest8) : Prop :=
  (∀ i : Fin 8, reserved i = 0) ∧
  ∃ (kb cb pb : ByteArray) (sd cd : Digest32Words),
    kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
      stmtDig ∧
    verifyRootBytes
      (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
      (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1

/-- Bridge lemma connecting `digest8OfWords (computeStatementDigest kb cb)` to
`packDigest8 (Address.blake3Pure (compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash))`. -/
theorem digest8OfWords_computeStatementDigest_eq_packDigest8 (kb cb : ByteArray)
    (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64) :
    digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
      packDigest8 (Address.blake3Pure
        (compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash)) := by
  let kd := blake3HashBytes (ofBytes kb.data.toList)
  let cd := blake3HashBytes (ofBytes cb.data.toList)
  let pre := statementPreimage kd cd
  have hpreL : byteListLen pre = 84 := CompressWrapSpec.statementPreimage_length kd cd
  have hpreV : CompressWrapSpec.ValidBytes pre := CompressWrapSpec.statementPreimage_validBytes kd cd
  have hpreBytes : ofBytes (CompressWrapSpec.byteListToUInt8List pre) = pre :=
    Refine.Transcript.ofBytes_toUInt8List pre hpreV
  let preBA : ByteArray := ⟨(CompressWrapSpec.byteListToUInt8List pre).toArray⟩
  have hpreSize : preBA.size < 2 ^ 64 := by
    have : preBA.size = byteListLen pre := by
      simp [preBA, ByteArray.size, CompressWrapSpec.byteListToUInt8List_length]
    omega
  have h1 : digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
      packDigest8 (Address.blake3Pure preBA) := by
    rw [packDigest8_blake3Pure_eq preBA hpreSize]
    have hto : ofBytes preBA.data.toList = pre := by simpa [preBA] using hpreBytes
    unfold computeStatementDigest
    dsimp only [kd, cd] at pre hto ⊢
    rw [hto]
  have hpreBA_eq : preBA =
      compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash := by
    apply ByteArray.ext
    apply Array.ext'
    simp only [preBA]
    rw [CompressWrapSpec.statementPreimage_eq_compressWrapPreimage]
    have hkbL : byteListLen (ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
      rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hkb; omega
    have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
      rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hcb; omega
    have hkd : CompressWrapSpec.digest32ToBytes kd = _root_.Blake3.Pure.digest kb.data.toList := by
      have := CompressWrapSpec.blake3HashBytes_eq_pure (Refine.Transcript.validBytes_ofBytes kb.data.toList) hkbL
      simpa [kd, Refine.Transcript.toUInt8List_ofBytes] using this
    have hcd : CompressWrapSpec.digest32ToBytes cd = _root_.Blake3.Pure.digest cb.data.toList := by
      have := CompressWrapSpec.blake3HashBytes_eq_pure (Refine.Transcript.validBytes_ofBytes cb.data.toList) hcbL
      simpa [cd, Refine.Transcript.toUInt8List_ofBytes] using this
    rw [hkd, hcd]
    have hdom : compressWrapStatementDomain.data.toList = Ix.Cert.AiurCompression.compressWrapDomain := by
      decide
    have hbk : (Address.blake3Pure kb).hash.data.toList = (_root_.Blake3.Pure.digest kb.data.toList).toList := by
      simp [Address.blake3Pure, _root_.Blake3.Pure.hash]; rfl
    have hbc : (Address.blake3Pure cb).hash.data.toList = (_root_.Blake3.Pure.digest cb.data.toList).toList := by
      simp [Address.blake3Pure, _root_.Blake3.Pure.hash]; rfl
    simp only [ByteArray.data_append, Array.toList_append, hdom, hbk, hbc,
      Ix.Cert.AiurCompression.compressWrapPreimage]
  rw [h1, hpreBA_eq]

/-- **Deterministic extraction from `CompressWrapMirrorLenient` to `RecursionEntryMirrorLenient`**
with exact `"ix/compress-wrap/v1\0"` statement digest binding. -/
theorem compressWrapMirrorLenient_to_recursionEntry {reserved stmtDig : Digest8}
    (h : CompressWrapMirrorLenient reserved stmtDig) :
    (∀ i : Fin 8, reserved i = 0) ∧
    ∃ (kb cb : ByteArray),
      kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
      packDigest8 (Address.blake3Pure
        (compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash)) = stmtDig ∧
      RecursionEntryMirrorLenient
        (packDigest8 (Address.blake3Pure kb)) (packDigest8 (Address.blake3Pure cb)) := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ := h
  have hka : digest8OfWords sd = packDigest8 (Address.blake3Pure kb) := by
    rw [packDigest8_blake3Pure_eq kb hkb, hsd]
  have hcbB : digest8OfWords cd = packDigest8 (Address.blake3Pure cb) := by
    rw [packDigest8_blake3Pure_eq cb hcb, hcd]
  refine ⟨hres, kb, cb, hkb, hcb, ?_, kb, cb, sd, cd, hkb, hcb, hsd, rfl, hka, hcd, rfl, hcbB,
    hsys, hcl, hcr, hacc⟩
  rw [← digest8OfWords_computeStatementDigest_eq_packDigest8 kb cb hkb hcb]
  exact hstmt

/-- **Deterministic `"ix/compress-wrap/v1\0"` unchaining with known `(vkDig₀, cb₀)`:**
given `CompressWrapMirrorLenient reserved stmtDig` where `stmtDig` commits to known predecessor key
digest `vkDig₀` (`vkDig₀.size = 32`) and known claims bytes `cb₀` (`cb₀.size < 2 ^ 35`), yields
**either**:
- concrete `(kb, pb, fuel, sd, cd)` with `(Address.blake3Pure kb).hash = vkDig₀` accepted by
  `verifyMultiStarkProofPureF fuel sd cd kb cb₀ pb = 1`, **or**
- a concrete 256-bit BLAKE3 collision (either on the 84-byte `"ix/compress-wrap/v1\0"` preimage or
  on `cb₀`). -/
theorem compressWrapMirrorLenient_knownStatement {reserved stmtDig : Digest8}
    (h : CompressWrapMirrorLenient reserved stmtDig)
    (vkDig₀ : ByteArray) (hvk32 : vkDig₀.size = 32)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : packDigest8 (Address.blake3Pure
      (compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      (Address.blake3Pure kb).hash = vkDig₀ ∧
      digest8OfWords sd = packDigest8 ⟨vkDig₀⟩ ∧
      digest8OfWords cd = packDigest8 (Address.blake3Pure cb₀) ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ (x y : ByteArray), x ≠ y ∧ Address.blake3Pure x = Address.blake3Pure y) := by
  obtain ⟨-, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, -, -, -, hacc⟩ := h
  have hpreHash :
      Address.blake3Pure
        (compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash) =
      Address.blake3Pure
        (compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash) := by
    apply packDigest8_inj (address_blake3Pure_size _) (address_blake3Pure_size _)
    rw [← digest8OfWords_computeStatementDigest_eq_packDigest8 kb cb hkb hcb, hstmt, hstmt₀]
  let p1 := compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash
  let p2 := compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
  by_cases hp : p1 = p2
  · have hlist : p1.data.toList = p2.data.toList := congrArg (fun b => b.data.toList) hp
    simp only [p1, p2, ByteArray.data_append, Array.toList_append] at hlist
    have hrest : (Address.blake3Pure kb).hash.data.toList ++ (Address.blake3Pure cb).hash.data.toList =
        vkDig₀.data.toList ++ (Address.blake3Pure cb₀).hash.data.toList := by
      rw [List.append_assoc, List.append_assoc] at hlist
      exact List.append_cancel_left hlist
    have hlenK : (Address.blake3Pure kb).hash.data.toList.length = vkDig₀.data.toList.length := by
      rw [Array.length_toList, Array.length_toList]
      exact (address_blake3Pure_size kb).trans hvk32.symm
    obtain ⟨hkL, hcL⟩ := List.append_inj hrest hlenK
    have hkEq : (Address.blake3Pure kb).hash = vkDig₀ := by
      apply ByteArray.ext; apply Array.ext'; exact hkL
    have hcEq : Address.blake3Pure cb = Address.blake3Pure cb₀ := by
      have hcHash : (Address.blake3Pure cb).hash = (Address.blake3Pure cb₀).hash := by
        apply ByteArray.ext; apply Array.ext'; exact hcL
      cases ha : Address.blake3Pure cb
      cases hb : Address.blake3Pure cb₀
      rw [ha, hb] at hcHash
      simp only at hcHash
      subst hcHash
      rfl
    by_cases hcbEq : cb = cb₀
    · subst hcbEq
      obtain ⟨fuel, pb, hvf⟩ := hacc hcb₀
      have hsdEq : digest8OfWords sd = packDigest8 ⟨vkDig₀⟩ := by
        have hkAddr : Address.blake3Pure kb = ⟨vkDig₀⟩ := by
          cases ha : Address.blake3Pure kb
          rw [ha] at hkEq; simp only at hkEq; subst hkEq; rfl
        rw [← hkAddr, packDigest8_blake3Pure_eq kb hkb, hsd]
      have hcdEq : digest8OfWords cd = packDigest8 (Address.blake3Pure cb) := by
        rw [packDigest8_blake3Pure_eq cb hcb, hcd]
      exact .inl ⟨kb, pb, fuel, sd, cd, hkb, hkEq, hsdEq, hcdEq, hvf⟩
    · exact .inr ⟨cb, cb₀, hcbEq, hcEq⟩
  · exact .inr ⟨p1, p2, hp, hpreHash⟩

private theorem verifyRootBytesWithFloor_eq_core (e : Nat) (k c p : ByteList) :
    verifyRootBytesWithFloor e 0 0 0 0 0 0 0 0
      (computeStatementDigest k c).w0 (computeStatementDigest k c).w1
      (computeStatementDigest k c).w2 (computeStatementDigest k c).w3
      (computeStatementDigest k c).w4 (computeStatementDigest k c).w5
      (computeStatementDigest k c).w6 (computeStatementDigest k c).w7 k c p =
      verifyBatchBytesCore e k c p := by
  delta verifyRootBytesWithFloor verifyBatchBytesCore
  generalize computeStatementDigest k c = stmt
  rw [ite_eq_right (by intro h; simp at h)]
  exact ite_eq_right (by intro h; simp at h)

/-- Direct bridge from `verifyBatchBytesCore 1 = 1` + zero reserved words + matching statement
digest to `CompressWrapPure.verifyRootBytes = 1`. -/
theorem verifyRootBytes_of_core {reserved stmtDig : Digest8} {kb cb pb : ByteArray}
    (hr : ∀ i : Fin 8, reserved i = 0)
    (hkb : kb.size < 2 ^ 64) (hcb : cb.size < 2 ^ 64)
    (hstmt : digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
      stmtDig)
    (hcore : verifyBatchBytesCore 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) :
    verifyRootBytes
      (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
      (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
      (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
      (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
  have hkbL : byteListLen (ofBytes kb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hkb; omega
  have hcbL : byteListLen (ofBytes cb.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hcb; omega
  have hlt := (CompressWrapSpec.computeStatementDigest_eq_pure
    (Refine.Transcript.validBytes_ofBytes kb.data.toList)
    (Refine.Transcript.validBytes_ofBytes cb.data.toList) hkbL hcbL).2
  have hword : ∀ (stmtW : Digest32Words) (i : Fin 8) (w : Nat),
      digest8OfWords stmtW = stmtDig → w < 2 ^ 32 →
      digest8OfWords stmtW i = (w : F) → (stmtDig i).val = w := by
    intro stmtW i w hst hw hi
    rw [← hst, hi]
    have hm : w < MultiStark.modulus := lt_trans hw (by
      unfold MultiStark.modulus Aiur.Library.U32.Goldilocks.modulus; omega)
    exact ZMod.val_natCast_of_lt hm
  have hdig : ∀ (stmtW : Digest32Words),
      digest8OfWords stmtW = stmtDig →
      (∀ w ∈ CompressWrapSpec.digest32WordsToList stmtW, w < 2 ^ 32) →
      (stmtDig 0).val = stmtW.w0 ∧ (stmtDig 1).val = stmtW.w1 ∧
      (stmtDig 2).val = stmtW.w2 ∧ (stmtDig 3).val = stmtW.w3 ∧
      (stmtDig 4).val = stmtW.w4 ∧ (stmtDig 5).val = stmtW.w5 ∧
      (stmtDig 6).val = stmtW.w6 ∧ (stmtDig 7).val = stmtW.w7 := by
    intro stmtW hst hlt'
    refine ⟨hword stmtW 0 stmtW.w0 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 1 stmtW.w1 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 2 stmtW.w2 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 3 stmtW.w3 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 4 stmtW.w4 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 5 stmtW.w5 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 6 stmtW.w6 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl,
            hword stmtW 7 stmtW.w7 hst (hlt' _ (by simp [CompressWrapSpec.digest32WordsToList])) rfl⟩
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hdig _ hstmt hlt
  have hrval : ∀ i : Fin 8, (reserved i).val = 0 := fun i => by rw [hr i]; rfl
  rw [hrval 0, hrval 1, hrval 2, hrval 3, hrval 4, hrval 5, hrval 6, hrval 7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  exact (verifyRootBytesWithFloor_eq_core 1 _ _ _).trans hcore

private theorem verify_root_cw_noControl :
    ControlLower.hasControl NarrowCW.CompressWrap.verify_root.body = false := by
  decide +kernel

private theorem cw_let_hint_pair_inv {locals : Environment F Nat}
    {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr NarrowCW.W [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs) :
    ∃ (x1 x2 : F),
      ObsExpr NarrowCW.W [] ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs := by
  obtain ⟨_, _, _, _, _, dh, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := cwObsArgs_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := cwObsArgs_cons_lit ak1
  obtain ⟨rfl, rfl, rfl⟩ := ak2.nil_inv
  obtain ⟨x1, x2, hcv⟩ := hint_pair_fields (w := NarrowCW.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht)
  rw [hcv] at mt
  obtain ⟨vs, hv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst ml hc
  exact ⟨x1, x2, drest⟩

private theorem cw_let_read_byte_stream_inv {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr NarrowCW.W [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExpr NarrowCW.W [] ((outName, bytes) :: locals) rest m r h' cs2 ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, dc, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, ac, ev, hca⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := cwObsArgs_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := cwObsArgs_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := cwObsArgs_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  exact ⟨bytes, m, cs1, cs2, cw_to_aggr_obs ev isNotCW_rbs isNarrow_rbs, drest,
    fun c hc' => by simp [hc, hca, hc'], fun c hc' => by simp [hc, hc']⟩

private theorem cw_let_blake3_hash_inv {locals : Environment F Nat}
    {outName bytesName : String} {bytesV : SourceValue F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr NarrowCW.W [] locals
      (.letValue (.bind outName) (.call "Blake3::hash" (some []) [.var bytesName]) rest) h r h' cs)
    (hBytes : locals.find? (·.1 == bytesName) = some (bytesName, bytesV)) :
    ∃ (dh : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] h dh m cs1 ∧
      ObsExpr NarrowCW.W [] ((outName, dh) :: locals) rest m r h' cs2 ∧
      cs2 ⊆ cs := by
  obtain ⟨dh, m, _, _, cs2, dc, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, ac, ev, _⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := cwObsArgs_cons_var ac hBytes
  obtain ⟨rfl, rfl, rfl⟩ := aa1.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  exact ⟨dh, m, cs1, cs2,
    narrow_blake3_hash_to_aggr (cw_to_narrow_obs ev isNotCW_b3Hash),
    drest, fun c hc' => by simp [hc, hc']⟩

private theorem cw_pack_digest_spec {d : Digest32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [cvV d] h r h' cs) :
    h' = h ∧ r = Refine.Aggregation.digestWV (packDigest d) := by
  obtain ⟨_, obIx⟩ := (MultiStarkSource.Transfer.EvalFn.transfer Refine.Aggregation.packDigest_agree
    ob.erase (by decide +kernel)).observe
  obtain ⟨rfl, rfl⟩ := IxVM.Refinement.Claim.pack_digest_spec obIx
  refine ⟨rfl, ?_⟩
  simp only [IxVM.Refinement.digestValue, List.ofFn_succ, List.ofFn_zero,
    Refine.Aggregation.packDigest_cvBytes, Refine.Aggregation.digestWV, packDigest,
    CompressWrapSpec.digest32ToCV]
  rfl

set_option maxHeartbeats 2000000 in
/-- **Straight-line inversion of `CompressWrap::verify_root` in `NarrowCW.W`**:
checks `reserved = 0^8`, transfers both `StarkIO::read_byte_stream` calls and all three
`Blake3::{hash,pack_digest}` calls into `MultiStarkSource.Aggregate.W`, keeps
`CompressWrap::statement_bytes` in `NarrowCW.W`, and transfers `MultiStark::verify_multi_stark_proof`
directly into `NarrowRec.W` with trace inclusion `csMs ⊆ cs`. -/
theorem verify_root_compressWrap_narrow_obs {resV stmtV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn NarrowCW.W MultiStark.StarkShrinkNarrow.compressWrapEntry
      [resV, stmtV] h r h' cs) :
    r = .tuple [] ∧
    resV = .tuple (List.replicate 8 (.field 0)) ∧
    ∃ (sidx slen cidx clen : F)
      (sbytes cbytes kdV cdV stBytes stHash kdPack cdPack : SourceValue F)
      (m1 m2 m3 m4 m5 m6 m7 m8 m9 : Heap F)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 csMs : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 1, .field sidx, .field slen] h sbytes m1 cs1 ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 2, .field cidx, .field clen] m1 cbytes m2 cs2 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [sbytes] m2 kdV m3 cs3 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [cbytes] m3 cdV m4 cs4 ∧
      ObsFn NarrowCW.W "CompressWrap::statement_bytes" [kdV, cdV] m4 stBytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [stBytes] m5 stHash m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [stHash] m6 stmtV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [kdV] m7 kdPack m8 cs8 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [cdV] m8 cdPack m9 cs9 ∧
      ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry
        [kdPack, cdPack] m9 (.tuple []) h' csMs ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs ∧ csMs ⊆ cs := by
  have body := ob.function_inv NarrowCW.CompressWrap.verify_root.lookup verify_root_cw_noControl
  simp only [NarrowCW.CompressWrap.verify_root, List.map, List.zip] at body
  -- 1. assert_eq!(reserved, [0; 8])
  obtain ⟨_, _, _, _, c1, d1b, mt1, d2, hc1⟩ := body.letValue_inv
  obtain ⟨_, a1b, ap1⟩ := d1b.builtin_inv
  obtain ⟨_, rfl, a1b1⟩ := cwObsArgs_cons_var a1b rfl
  obtain ⟨vZero, _, _, _, _, rfl, dZero, a1b2, _⟩ := a1b1.cons_inv
  obtain ⟨_, dLit0, rfl⟩ := dZero.repeat_inv
  obtain ⟨rfl, rfl, rfl⟩ := dLit0.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1b2.nil_inv
  obtain ⟨hresEq, rfl⟩ := Builtin.assertEq_inv ap1
  have hmt1 := matchPattern_wildcard_inv mt1
  subst hmt1
  -- 2–5. Read system_bytes (ch 1) and claims_bytes (ch 2)
  obtain ⟨sidx, slen, d3⟩ := cw_let_hint_pair_inv d2
  obtain ⟨sbytes, m1, cs1, c3, evRbs1, d4, hsub1, hsub3⟩ := cw_let_read_byte_stream_inv d3 rfl rfl
  obtain ⟨cidx, clen, d5⟩ := cw_let_hint_pair_inv d4
  obtain ⟨cbytes, m2, cs2, c5, evRbs2, d6, hsub2, hsub5⟩ := cw_let_read_byte_stream_inv d5 rfl rfl
  -- 6–7. key_digest = Blake3::hash(system_bytes); claims_digest = Blake3::hash(claims_bytes)
  obtain ⟨kdV, m3, cs3, c6, evH1, d7, hsub6⟩ := cw_let_blake3_hash_inv d6 rfl
  obtain ⟨cdV, m4, cs4, c7, evH2, d8, hsub7⟩ := cw_let_blake3_hash_inv d7 rfl
  -- 8. bytes = CompressWrap::statement_bytes(key_digest, claims_digest)
  obtain ⟨stBytes, m5, _, _, c8, d8c, mt8, d9, hc8⟩ := d8.letValue_inv
  obtain ⟨_, _, _, cs5, a8c, evStmt, _⟩ := d8c.call_inv
  obtain ⟨_, rfl, a8c1⟩ := cwObsArgs_cons_var a8c rfl
  obtain ⟨_, rfl, a8c2⟩ := cwObsArgs_cons_var a8c1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a8c2.nil_inv
  rw [instanceName_plain_some] at evStmt
  have hmt8 := matchPattern_bind_inv mt8
  subst hmt8
  -- 9. assert_eq!(Blake3::pack_digest(Blake3::hash(bytes)), statement_digest)
  obtain ⟨_, m7, _, _, c9, d9b, mt9, d10, hc9⟩ := d9.letValue_inv
  obtain ⟨_, a9b, ap9⟩ := d9b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d9p, a9b1, _⟩ := a9b.cons_inv
  obtain ⟨_, m6, _, cs7, a9p, evPst, _⟩ := d9p.call_inv
  obtain ⟨stHash, _, _, _, _, rfl, d9h, a9p1, _⟩ := a9p.cons_inv
  obtain ⟨_, _, _, cs6, a9h, evHst, _⟩ := d9h.call_inv
  obtain ⟨_, rfl, a9h1⟩ := cwObsArgs_cons_var a9h rfl
  obtain ⟨rfl, rfl, rfl⟩ := a9h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a9p1.nil_inv
  obtain ⟨_, rfl, a9b2⟩ := cwObsArgs_cons_var a9b1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a9b2.nil_inv
  obtain ⟨hstmtEq, rfl⟩ := Builtin.assertEq_inv ap9
  subst hstmtEq
  rw [instanceName_plain_some] at evHst evPst
  have hmt9 := matchPattern_wildcard_inv mt9
  subst hmt9
  -- 10. MultiStark::verify_multi_stark_proof(pack_digest(key_digest), pack_digest(claims_digest))
  obtain ⟨_, m10, _, _, c10, d10c, mt10, d11, hc10⟩ := d10.letValue_inv
  obtain ⟨_, _, _, csMs, a10c, evMs, hca10⟩ := d10c.call_inv
  obtain ⟨kdPack, m8, _, _, _, rfl, d10p1, a10c1, _⟩ := a10c.cons_inv
  obtain ⟨_, _, _, cs8, a10p1, evPk1, _⟩ := d10p1.call_inv
  obtain ⟨_, rfl, a10p1nil⟩ := cwObsArgs_cons_var a10p1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a10p1nil.nil_inv
  obtain ⟨cdPack, m9, _, _, _, rfl, d10p2, a10c2, _⟩ := a10c1.cons_inv
  obtain ⟨_, _, _, cs9, a10p2, evPk2, _⟩ := d10p2.call_inv
  obtain ⟨_, rfl, a10p2nil⟩ := cwObsArgs_cons_var a10p2 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a10p2nil.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a10c2.nil_inv
  rw [instanceName_plain_some] at evPk1 evPk2 evMs
  have hmt10 := matchPattern_wildcard_inv mt10
  subst hmt10
  -- 11. final `()`
  obtain ⟨_, a11, rfl⟩ := d11.tuple_inv
  obtain ⟨rfl, rfl, rfl⟩ := a11.nil_inv
  have evMsRec := cw_to_narrow_obs evMs isNotCW_verifyMs
  have hMsRet := (verify_multi_stark_proof_narrow_obs evMsRec).1
  subst hMsRet
  have hsubC1 : c1 ⊆ cs := fun c hc => by simp [hc1, hc]
  have hsubC5 : c5 ⊆ cs := List.Subset.trans hsub5 (List.Subset.trans hsub3 hsubC1)
  have hsubC7 : c7 ⊆ cs := List.Subset.trans hsub7 (List.Subset.trans hsub6 hsubC5)
  have hsubC8 : c8 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc8, hc]) hsubC7
  have hsubC9 : c9 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc9, hc]) hsubC8
  refine ⟨rfl, hresEq, sidx, slen, cidx, clen, sbytes, cbytes, kdV, cdV, stBytes, stHash,
    kdPack, cdPack, _, _, _, _, _, _, _, _, _,
    cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, csMs,
    evRbs1, evRbs2, evH1, evH2, evStmt,
    narrow_blake3_hash_to_aggr (cw_to_narrow_obs evHst isNotCW_b3Hash),
    cw_to_aggr_obs evPst isNotCW_packDigest isNarrow_packDigest,
    cw_to_aggr_obs evPk1 isNotCW_packDigest isNarrow_packDigest,
    cw_to_aggr_obs evPk2 isNotCW_packDigest isNarrow_packDigest, evMsRec,
    List.Subset.trans hsub1 hsubC1,
    List.Subset.trans hsub2 (List.Subset.trans hsub3 hsubC1), ?_⟩
  exact fun c hc => hsubC9 (by simp [hc10, hca10, hc])

private theorem reserved_eq_zero_of_tuple {reserved : Digest8}
    (h : IxVM.Refinement.digestValue reserved = .tuple (List.replicate 8 (.field 0))) :
    ∀ i : Fin 8, reserved i = 0 := by
  simp only [IxVM.Refinement.digestValue, List.ofFn_succ, List.ofFn_zero, List.replicate,
    Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro i
  fin_cases i <;> assumption

private theorem fieldArgsBoundedOn_mono {names : String → Prop} {cs₁ cs₂ : List (Call Fp)} {N : Nat}
    (hsub : cs₁ ⊆ cs₂) (hb : FieldArgsBoundedOn names cs₂ N) :
    FieldArgsBoundedOn names cs₁ N := by
  intro name hn j
  refine le_trans (List.Subperm.length_le ?_) (hb name hn j)
  refine (List.nodup_dedup _).subperm fun x hx => ?_
  rw [List.mem_dedup] at hx ⊢
  unfold Aiur.Generic.SourceSemantics.fieldArgsAt at hx ⊢
  rw [List.mem_filterMap] at hx ⊢
  obtain ⟨c, hc, hpick⟩ := hx
  exact ⟨c, hsub hc, hpick⟩

private theorem blake3HashBytes_eq_of_packDigest8_eq {a b : ByteArray}
    (ha : a.size < 2 ^ 64) (hb : b.size < 2 ^ 64)
    (heq : packDigest8 (Address.blake3Pure a) = packDigest8 (Address.blake3Pure b)) :
    blake3HashBytes (ofBytes a.data.toList) = blake3HashBytes (ofBytes b.data.toList) := by
  have hdig : Address.blake3Pure a = Address.blake3Pure b :=
    packDigest8_inj (address_blake3Pure_size a) (address_blake3Pure_size b) heq
  have haL : byteListLen (ofBytes a.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at ha; omega
  have hbL : byteListLen (ofBytes b.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, Array.length_toList]; simp only [ByteArray.size] at hb; omega
  have h1 := CompressWrapSpec.blake3HashBytes_eq_pure
    (Refine.Transcript.validBytes_ofBytes a.data.toList) haL
  have h2 := CompressWrapSpec.blake3HashBytes_eq_pure
    (Refine.Transcript.validBytes_ofBytes b.data.toList) hbL
  simp only [Refine.Transcript.toUInt8List_ofBytes] at h1 h2
  have hvec : _root_.Blake3.Pure.digest a.data.toList = _root_.Blake3.Pure.digest b.data.toList := by
    apply Vector.ext
    intro i hi
    have hbyte := congrArg (fun x : _root_.Address => x.hash.data[i]?) hdig
    simpa [Address.blake3Pure, _root_.Blake3.Pure.hash, hi] using hbyte
  have hcv : CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes a.data.toList)) =
      CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes b.data.toList)) := by
    apply Refine.Aggregation.cv_eq_of_cvBytes
    change CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes a.data.toList)) =
      CompressWrapSpec.digest32ToBytes (blake3HashBytes (ofBytes b.data.toList))
    rw [h1, h2, hvec]
  cases ha' : blake3HashBytes (ofBytes a.data.toList)
  cases hb' : blake3HashBytes (ofBytes b.data.toList)
  rw [ha', hb'] at hcv
  have h0 := congrArg (fun v : _root_.Blake3.Pure.CV => v[0]) hcv
  have h1' := congrArg (fun v : _root_.Blake3.Pure.CV => v[1]) hcv
  have h2' := congrArg (fun v : _root_.Blake3.Pure.CV => v[2]) hcv
  have h3 := congrArg (fun v : _root_.Blake3.Pure.CV => v[3]) hcv
  have h4 := congrArg (fun v : _root_.Blake3.Pure.CV => v[4]) hcv
  have h5 := congrArg (fun v : _root_.Blake3.Pure.CV => v[5]) hcv
  have h6 := congrArg (fun v : _root_.Blake3.Pure.CV => v[6]) hcv
  have h7 := congrArg (fun v : _root_.Blake3.Pure.CV => v[7]) hcv
  simp only [CompressWrapSpec.digest32ToCV] at h0 h1' h2' h3 h4 h5 h6 h7
  congr 1

/-- **Core refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram` (`CompressWrap::verify_root`)
at arbitrary sampler fuel `fuel`**: checks `reserved = 0^8`, refines `"ix/compress-wrap/v1\0"`
statement hashing, and delegates directly to `verify_multi_stark_proof_narrow_refinesF_heap`
with **zero** extra collision gap between wrapper and inner streams (via `packDigest8_inj`)! -/
theorem verify_root_compressWrap_narrow_refinesF {fuel : Nat} {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowCW.W MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    (∀ i : Fin 8, reserved i = 0) ∧
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  obtain ⟨_, hresT, _, _, _, _, sbytes, cbytes, kdV, cdV, stBytes, stHash, kdPack, cdPack,
    m1, m2, m3, m4, m5, m6, m7, m8, m9,
    cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, csMs,
    evRbs1, evRbs2, evH1, evH2, evStmt, evHst, evPst, evPk1, evPk2, evMs,
    hsub1, hsub2, hsubMs⟩ := verify_root_compressWrap_narrow_obs ob
  have hres0 : ∀ i : Fin 8, reserved i = 0 := reserved_eq_zero_of_tuple hresT
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  -- 1. Wrapper system/claims streams & BLAKE3 hashes
  obtain ⟨e1, kl, hklLen, hstK⟩ := read_byte_stream_bounded evRbs1 (hfb.mono hsub1)
  obtain ⟨e2, cl, hclLen, hstC⟩ := read_byte_stream_bounded evRbs2 (hfb.mono hsub2)
  have hkl64 : kl.length < 2 ^ 64 := lt_of_le_of_lt hklLen (by decide)
  have hcl64 : cl.length < 2 ^ 64 := lt_of_le_of_lt hclLen (by decide)
  obtain ⟨e3, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evH1.erase (stream_mono e2 hstK)
  obtain ⟨e4, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evH2.erase (stream_mono e3 hstC)
  let kdW : Digest32 := blake3HashBytes (ofBytes kl)
  let cdW : Digest32 := blake3HashBytes (ofBytes cl)
  have hcvK : Aiur.Library.Blake3.hashModel kl = CompressWrapSpec.digest32ToCV kdW :=
    (Refine.Aggregation.digest32ToCV_blake3HashBytes kl hkl64).symm
  have hcvC : Aiur.Library.Blake3.hashModel cl = CompressWrapSpec.digest32ToCV cdW :=
    (Refine.Aggregation.digest32ToCV_blake3HashBytes cl hcl64).symm
  rw [hcvK] at evStmt evPk1
  rw [hcvC] at evStmt evPk2
  -- 2. `CompressWrap::statement_bytes` → `statementPreimage kdW cdW`, hashed & asserted = `stmtDig`
  obtain ⟨-, hRepStmt⟩ := statement_bytes_narrow_refines evStmt
  obtain ⟨stL, hstEq, hstStream⟩ := hRepStmt
  have hstLen : stL.length = 84 := by
    have h1 : byteListLen (ofBytes stL) = byteListLen (statementPreimage kdW cdW) :=
      congrArg byteListLen hstEq.symm
    rw [byteListLen_ofBytes, CompressWrapSpec.statementPreimage_length] at h1
    exact h1
  have hst64 : stL.length < 2 ^ 64 := by omega
  obtain ⟨-, hstmtWV⟩ := Refine.Aggregation.pack_hash_spec hstStream hst64 evHst.erase evPst.erase
  have hstmtW : digest8OfWords (packDigest (blake3HashBytes (statementPreimage kdW cdW))) = stmtDig := by
    rw [hstEq]
    exact cwDigest8OfWords_of_digestWV_eq hstmtWV
  -- 3. `Blake3::pack_digest` on `kdW`, `cdW` feeding `MultiStark::verify_multi_stark_proof`
  obtain ⟨-, rfl⟩ := cw_pack_digest_spec evPk1
  obtain ⟨-, rfl⟩ := cw_pack_digest_spec evPk2
  let kbW : ByteArray := ⟨kl.toArray⟩
  let cbW : ByteArray := ⟨cl.toArray⟩
  have hkbW64 : kbW.size < 2 ^ 64 := by simpa [kbW, ByteArray.size] using hkl64
  have hcbW64 : cbW.size < 2 ^ 64 := by simpa [cbW, ByteArray.size] using hcl64
  let aW : Digest8 := digest8OfWords (packDigest kdW)
  let bW : Digest8 := digest8OfWords (packDigest cdW)
  have hpaW : Refine.Aggregation.digestWV (packDigest kdW) = IxVM.Refinement.digestValue aW := by
    simp only [IxVM.Refinement.digestValue, aW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hpbW : Refine.Aggregation.digestWV (packDigest cdW) = IxVM.Refinement.digestValue bW := by
    simp only [IxVM.Refinement.digestValue, bW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [hpaW, hpbW] at evMs
  -- 4. Delegate inner verification directly to `verify_multi_stark_proof_narrow_refinesF_heap`!
  obtain ⟨kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hkbDig, hsdA, hcdEq, hcbDig, hcdB,
    hSysOk, hClLaxOk, hClLaxRest, hacc⟩ :=
    verify_multi_stark_proof_narrow_refinesF_heap evMs
      (fieldArgsBoundedOn_mono hsubMs hb) (hsamp.mono hsubMs)
  -- 5. Match wrapper `(kdW, cdW)` to inner `(kb, cb)` via `packDigest8_inj` (ZERO collision gap!)
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkbSize (by decide)
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hkbWDig : packDigest8 (Address.blake3Pure kbW) = aW := by
    rw [packDigest8_blake3Pure_eq kbW hkbW64]
  have hcbWDig : packDigest8 (Address.blake3Pure cbW) = bW := by
    rw [packDigest8_blake3Pure_eq cbW hcbW64]
  have hkdEq : blake3HashBytes (ofBytes kb.data.toList) = kdW := by
    have := blake3HashBytes_eq_of_packDigest8_eq hkb64 hkbW64 (hkbDig.trans hkbWDig.symm)
    simpa [kbW, kdW] using this
  have hcdEq' : blake3HashBytes (ofBytes cb.data.toList) = cdW := by
    have := blake3HashBytes_eq_of_packDigest8_eq hcb64 hcbW64 (hcbDig.trans hcbWDig.symm)
    simpa [cbW, cdW] using this
  have hstmtInner :
      digest8OfWords (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)) =
        stmtDig := by
    unfold computeStatementDigest
    rw [hkdEq, hcdEq']
    exact hstmtW
  exact ⟨hres0, kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hcdEq, hstmtInner,
    hSysOk, hClLaxOk, hClLaxRest, hacc⟩

/-- **Unconditional lenient refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram`**
(`CompressWrap::verify_root` in `NarrowCW.W`). -/
theorem verify_root_compressWrap_narrow_lenient {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowCW.W MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    CompressWrapMirrorLenient reserved stmtDig := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    verify_root_compressWrap_narrow_refinesF ob hb (sampleBound_of_length calls)
  exact ⟨hres, kb, cb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsd, hcd, hstmt, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Source-world lenient refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram`**:
lifts any observed execution in `prepared.environment.source.world` through `NarrowCW.Matches`. -/
theorem verify_root_compressWrap_narrow_source_lenient
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
    (hm : NarrowCW.Matches prepared) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn prepared.environment.source.world MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    CompressWrapMirrorLenient reserved stmtDig :=
  verify_root_compressWrap_narrow_lenient (hm.world_eq ▸ ob) hb

/-- **Strict fuel-64 refinement directly into `CompressWrapMirror` (`CompressWrapPure.verifyRootBytes = 1`)**
for `MultiStark.StarkShrinkNarrow.compressWrapProgram` with known `(vkDig₀, cb₀)`. -/
theorem verify_root_compressWrap_narrow_strict64 {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowCW.W MultiStark.StarkShrinkNarrow.compressWrapEntry
      [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : SampleBound 64 calls)
    (vkDig₀ : ByteArray) (hvk32 : vkDig₀.size = 32)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : packDigest8 (Address.blake3Pure
      (compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig) :
    CompressWrapMirror reserved stmtDig ∨
      (∃ (x y : ByteArray), x ≠ y ∧ Address.blake3Pure x = Address.blake3Pure y) := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, -, -, -, hacc⟩ :=
    verify_root_compressWrap_narrow_refinesF ob hb h64
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkb (by decide)
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcb (by decide)
  have hpreHash :
      Address.blake3Pure
        (compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash) =
      Address.blake3Pure
        (compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash) := by
    apply packDigest8_inj (address_blake3Pure_size _) (address_blake3Pure_size _)
    rw [← digest8OfWords_computeStatementDigest_eq_packDigest8 kb cb hkb64 hcb64, hstmt, hstmt₀]
  let p1 := compressWrapStatementDomain ++ (Address.blake3Pure kb).hash ++ (Address.blake3Pure cb).hash
  let p2 := compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash
  by_cases hp : p1 = p2
  · have hlist : p1.data.toList = p2.data.toList := congrArg (fun b => b.data.toList) hp
    simp only [p1, p2, ByteArray.data_append, Array.toList_append] at hlist
    have hrest : (Address.blake3Pure kb).hash.data.toList ++ (Address.blake3Pure cb).hash.data.toList =
        vkDig₀.data.toList ++ (Address.blake3Pure cb₀).hash.data.toList := by
      rw [List.append_assoc, List.append_assoc] at hlist
      exact List.append_cancel_left hlist
    have hlenK : (Address.blake3Pure kb).hash.data.toList.length = vkDig₀.data.toList.length := by
      rw [Array.length_toList, Array.length_toList]
      exact (address_blake3Pure_size kb).trans hvk32.symm
    obtain ⟨_, hcL⟩ := List.append_inj hrest hlenK
    have hcEq : Address.blake3Pure cb = Address.blake3Pure cb₀ := by
      have hcHash : (Address.blake3Pure cb).hash = (Address.blake3Pure cb₀).hash := by
        apply ByteArray.ext; apply Array.ext'; exact hcL
      cases ha : Address.blake3Pure cb
      cases hb : Address.blake3Pure cb₀
      rw [ha, hb] at hcHash
      simp only at hcHash
      subst hcHash
      rfl
    by_cases hcbEq : cb = cb₀
    · subst hcbEq
      obtain ⟨pb, hvf⟩ := hacc hcb₀
      rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hvf
      have hcore : verifyBatchBytesCore 1
          (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
        unfold verifyMultiStarkProofPure verifyMultiStarkProofWithFloor at hvf
        rw [hsd, hcd] at hvf
        simpa [digestWordsEqNat_self] using hvf
      exact .inl ⟨hres, kb, cb, pb, sd, cd, hkb64, hcb64, hsd, hcd, hstmt,
        verifyRootBytes_of_core hres hkb64 hcb64 hstmt hcore⟩
    · exact .inr ⟨cb, cb₀, hcbEq, hcEq⟩
  · exact .inr ⟨p1, p2, hp, hpreHash⟩

section NarrowCWPrepared

variable {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.compressWrapProgram}
  (hm : NarrowCW.Matches prepared)
  (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.compressWrapEntry = some entry →
    entry.resolved.name = MultiStark.StarkShrinkNarrow.compressWrapEntry)
  {reserved stmtDig : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
  (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.compressWrapEntry
    [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] value heap calls)
  (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))

include hm hres ob hb in
/-- **Prepared-program lenient refinement of `MultiStark.StarkShrinkNarrow.compressWrapProgram`**:
lifts `prepared.ObsFn "CompressWrap::verify_root"` through `NarrowCW.Matches prepared` directly
into `CompressWrapMirrorLenient reserved stmtDig`. -/
theorem verify_root_compressWrap_narrow_prepared_lenient :
    CompressWrapMirrorLenient reserved stmtDig := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_root_compressWrap_narrow_lenient obW hb

include hm hres ob hb in
/-- **Prepared-program strict fuel-64 refinement** of `MultiStark.StarkShrinkNarrow.compressWrapProgram`
directly into `CompressWrapMirror reserved stmtDig` (`CompressWrapPure.verifyRootBytes = 1`) or a
concrete 256-bit BLAKE3 collision. -/
theorem verify_root_compressWrap_narrow_prepared_strict64
    (h64 : SampleBound 64 calls)
    (vkDig₀ : ByteArray) (hvk32 : vkDig₀.size = 32)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hstmt₀ : packDigest8 (Address.blake3Pure
      (compressWrapStatementDomain ++ vkDig₀ ++ (Address.blake3Pure cb₀).hash)) = stmtDig) :
    CompressWrapMirror reserved stmtDig ∨
      (∃ (x y : ByteArray), x ≠ y ∧ Address.blake3Pure x = Address.blake3Pure y) := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_root_compressWrap_narrow_strict64 obW hb h64 vkDig₀ hvk32 cb₀ hcb₀ hstmt₀

end NarrowCWPrepared

section OuterTiling2CompressWrap

/-- **Constructive narrow-sharded `CompressWrap::verify_root` mirror statement:**
for every `(reserved, stmtDig : Digest8)` and every `Tiling2RootSpec` of `base` targeting
`CompressWrap::verify_root` whose narrow-sharded claim rows equal `batchClaimsFp pre`, the full
lenient `CompressWrapMirrorLenient reserved stmtDig` holds constructively with ZERO external bridge. -/
def OuterTiling2CompressWrapMirrorLenientHolds (base : Tiling2ExportBase)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ (reserved stmtDig : Digest8) (R : Tiling2RootSpec base),
    R.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry →
    R.args = [IxVM.Refinement.digestValue reserved, IxVM.Refinement.digestValue stmtDig] →
    batchClaimsFp pre = requestClaimRows base.S base.idOf R.root →
    CompressWrapMirrorLenient reserved stmtDig

/-- **Constructive bridge-free Option C (`SingleCircuit`) `CompressWrap::verify_root` lifting:**
discharges `OuterTiling2CompressWrapMirrorLenientHolds LO.base pre` directly from
`OuterTiling2SingleSourceObsHolds LO pre` and `verify_root_compressWrap_narrow_prepared_lenient`. -/
theorem outerTiling2SingleSourceObsHolds_to_compressWrap_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram)
    (hm : NarrowCW.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2SingleSourceObsHolds LO pre) :
    OuterTiling2CompressWrapMirrorLenientHolds LO.base pre := by
  intro reserved stmtDig R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    starkShrinkNarrow_compressWrap_obsFn_of_single prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact verify_root_compressWrap_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

/-- **Constructive bridge-free Option B (`MixedCompact`) `CompressWrap::verify_root` lifting:**
discharges `OuterTiling2CompressWrapMirrorLenientHolds LO.base pre` directly from
`OuterTiling2MixedSourceObsHolds LO pre` via `modules_obsFn_of_tiling2Mixed` and
`verify_root_compressWrap_narrow_prepared_lenient`. -/
theorem outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient
    (prep : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram)
    (hm : NarrowCW.Matches prep)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sys T)
    (hsrc : LO.base.source = prep.environment.source)
    {sel : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.compressWrapProgram
      prep.environment.assembly.instances}
    (hfind : prep.find? _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry = some sel)
    (hres : sel.resolved.name = _root_.MultiStark.StarkShrinkNarrow.compressWrapEntry)
    (hret : tiling2RetainedOkB retainedNamesRec LO.base = true)
    {pre : BatchPreamble Goldilocks Digest}
    (hholds : OuterTiling2MixedSourceObsHolds LO pre) :
    OuterTiling2CompressWrapMirrorLenientHolds LO.base pre := by
  intro reserved stmtDig R hRname hRargs hclaims
  obtain ⟨_, _, _, _, calls, _, hobs, -, -, -, -, hfb⟩ :=
    modules_obsFn_of_tiling2Mixed prep LO hsrc hholds hfind R
      (hRname.trans hres.symm) hclaims
  rw [hRargs] at hobs
  exact verify_root_compressWrap_narrow_prepared_lenient hm
    (fun entry hf => by rw [hfind] at hf; cases hf; exact hres)
    hobs (fieldArgsBoundedOn_of_tiling2RetainedOkB hret hfb)

end OuterTiling2CompressWrap

end CompressWrapRefines

/-! ## Section 5: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.Outer.cw_to_narrow_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cw_to_narrow_agree

/-- info: 'Refine.Outer.cw_to_narrow_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cw_to_narrow_obs

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_refinesF_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_refinesF_heap

/-- info: 'Refine.Outer.statement_bytes_narrow_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statement_bytes_narrow_refines

/-- info: 'Refine.Outer.digest8OfWords_computeStatementDigest_eq_packDigest8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digest8OfWords_computeStatementDigest_eq_packDigest8

/-- info: 'Refine.Outer.compressWrapMirrorLenient_to_recursionEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMirrorLenient_to_recursionEntry

/-- info: 'Refine.Outer.compressWrapMirrorLenient_knownStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapMirrorLenient_knownStatement

/-- info: 'Refine.Outer.verifyRootBytes_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytes_of_core

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_obs

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_refinesF

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_lenient

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_source_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_source_lenient

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_strict64

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_prepared_lenient

/-- info: 'Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_narrow_prepared_strict64

/-- info: 'Refine.Outer.outerTiling2SingleSourceObsHolds_to_compressWrap_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2SingleSourceObsHolds_to_compressWrap_narrow_lenient

/-- info: 'Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient

end AxiomFences

end Refine.Outer
