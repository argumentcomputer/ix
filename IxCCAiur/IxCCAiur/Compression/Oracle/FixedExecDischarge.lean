import IxCCAiur.Compression.Oracle.RefG.FixedShardG
import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.RelativizedAggrCore
import IxCCAiur.Compression.Refine.Aggr.FixedBatchBytes
import IxCCAiur.Compression.Refine.Aggr.FixedPair
import IxCCAiur.Compression.Refine.Aggr.FixedBinding
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry

/-! # Fixed-Key 19-Shape Child Execution Discharge (`Oracle.FixedExecDischarge`)

Specializes `RefineG.FixedDispatch.fixed_entry_observedGF` and
`RefineG.FixedShard.fixed_parent_observedGF_closed` (`fuel = 64`) across all 19 aggregation shapes
(`0..18`) of `MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate`:

- Shapes `0–1`: `Aggregation::aggr_wrap` (1 child slot: `false` / `true`)
- Shapes `2–5`: `Aggregation::aggr_pair` (2 child slots: `(false,false)..(true,true)`)
- Shapes `6–9`: `Aggregation::aggr_pair_structural` (2 child slots: `(false,false)..(true,true)`)
- Shape `10`: `Aggregation::aggr_range_leaf` (0 whole-batch child slots)
- Shape `11`: `Aggregation::aggr_range_join` (2 recursive range child slots via `aggr_child_range`)
- Shape `12`: `Aggregation::aggr_range_root` (1 recursive range child slot via `aggr_child_range`)
- Shapes `13–14`: `Aggregation::aggr_discharge_binding` (2 child slots: `(false,false)` / `(true,false)`)
- Shape `15`: `Aggregation::aggr_cross_binding` (2 recursive child slots)
- Shape `16`: `Aggregation::aggr_catalog_join` (2 recursive child slots)
- Shape `17`: `Aggregation::aggr_dynamic_link` (external verifier in slot 0; optional bridge child
  slot 1 via `aggr_verify_bridge_cert`)
- Shape `18`: `Aggregation::aggr_discharge_eval` (2 child slots with checked kind bits `(lb, rb)`)

Derives `ObsG` path lemmas directly from the already-emitted quoted constants in
`Refine.Aggr.{FixedPair,FixedBinding,FixedRangeEntry}.Code` into `RefineG.FixedShapesG.Paths`,
proves `fixedChildExec_of_parent_observedG` returning the exact concrete recovered child nodes
paired with `FixedAggrChildExec` and log-containment inside the parent's `ObsFnV6` oracle trace,
and provides `oracleGatedFixedGood_of_parent_observedG`.

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`axiom`/`native_decide`/`bv_decide`/`@[implemented_by]`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

section FixedShapesObsGDerive

open Aiur.Generic.Derive MultiStarkSource.Derive Lean Elab Command in
run_cmd do
  let targetNs := "RefineG.FixedShapesG.Paths"
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let .ok nt := ObsG.nameTable MultiStark.F | throwError "bad name table"
  let env ← getEnv

  let pairNames := [
    "Aggregation::aggr_wrap",
    "Aggregation::aggr_pair",
    "Aggregation::aggr_pair_structural"
  ]
  let bindNames := [
    "Aggregation::aggr_discharge_binding",
    "Aggregation::aggr_cross_binding",
    "Aggregation::aggr_catalog_join",
    "Aggregation::aggr_verify_bridge_cert",
    "Aggregation::aggr_dynamic_link",
    "Aggregation::aggr_discharge_eval"
  ]
  let rangeNames := [
    "Aggregation::aggr_child_range",
    "Aggregation::aggr_range_join",
    "Aggregation::aggr_range_root"
  ]

  let checkNames (d : ObsG.Derived) : CommandElabM Unit := do
    for (n, _, _) in d.abbrevs do
      unless env.contains (namesDecl n) do
        throwError "fixed shapes ObsG: `{d.name}` requires missing `Obs.Names.{n}`"
    for (n, _, _) in d.names do
      unless env.contains (namesDecl n) do
        throwError "fixed shapes ObsG: `{d.name}` requires missing `Obs.Names.{n}`"

  for (names, codePrefix) in [
    (pairNames, "Refine.Aggr.FixedPair.Code.Aggregation."),
    (rangeNames, "Refine.Aggr.FixedRangeEntry.Code.Aggregation.")
  ] do
    let _ : Target MultiStark.F := extTarget names
    let run := ObsG.run nt src (names.contains ·)
    unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == names.length do
      throwError "fixed shapes ObsG failed for {names}: {run.report} / {run.failures}"
    for d in run.derived do checkNames d
    let text := Refine.Aggr.FixedDispatchG.adaptG
      (ObsG.text MultiStark.F run)
      (names.map fun n => (n, codePrefix ++ (n.splitOn "::").getLast!))
      [("MultiStarkSource.Aggregate.Aggregation.", codePrefix)]
      targetNs
    elabText "fixed shapes ObsG paths" text

  for name in bindNames do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsG.run nt src (· == name)
    unless run.failures.isEmpty && run.skipped.isEmpty && run.derived.size == 1 do
      throwError "fixed binding ObsG failed for {name}: {run.report} / {run.failures}"
    for d in run.derived do checkNames d
    let mut text := Refine.Aggr.FixedDispatchG.adaptG
      (ObsG.text MultiStark.F run)
      [(name, "Refine.Aggr.FixedBinding.Code.Aggregation." ++ (name.splitOn "::").getLast!)]
      [("MultiStarkSource.Aggregate.Aggregation.", "Refine.Aggr.FixedBinding.Code.Aggregation.")]
      targetNs
    if name == "Aggregation::aggr_dynamic_link" || name == "Aggregation::aggr_discharge_eval" then
      let head :: rest := text.splitOn ".global_value_inv MultiStarkSource.Aggregate.Obs.Names."
        | throwError "fixed binding ObsG: expected one global_value_inv in {name}"
      unless rest.length == 1 do
        throwError "fixed binding ObsG: expected exactly one global_value_inv in {name}"
      text := head ++ ".global_value_inv oneOk\n" ++
        String.intercalate "\n" (((rest.headD "").splitOn "\n").drop 1)
      text := text.replace ".obsG (lookup :"
        (".obsG (oneOk : Refine.Aggr.FixedBinding.one s = some (.tuple " ++
          "[.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])) (lookup :")
    elabText "fixed binding ObsG paths" text

end FixedShapesObsGDerive

namespace Oracle.FixedExecDischarge

open Aiur (Value SourceValue Heap evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure CompressWrapPureG AggregatePure WireBridge
open CallsLogBase
open Oracle.ObsFnGBridge
open Oracle.RelativizedAggrCore
open Refine (Canon natV FieldArgsBounded callBound)
open Refine.Aggr (WordsCanon wordsV keyDigest wordsV_inj proj8_wordsV ofUInt8List_eq_ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 AllowedParams64 allowedV64 allowedA64 b2m16Addr
  b2m16KeyDigest b2m16KeyDigest_canon)
open Refine.Aggr.FixedBatch (encoded)
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Aggr.FixedDispatch (lookup_of_match)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkChildKey)
open RefineG.AggrSlice (obsFnG_of_sharedCalls)
open RefineG.FixedDispatch (ChildG fixedPolicyFns fixed_entry_observedGF)
open RefineG.FixedShard (fixed_parent_observedGF_closed fixedChallengeFns fixedShardFns)
open RefineG.Transcript (SampleBoundG)
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3 (Digest Goldilocks)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark.KeyBounds (claimLenOk)
open Ix.Cert.Aggr.Recursion (ByteNode CallsLogged)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk)

/-! ## Section 1: Helpers for Sub-Log Inclusion and Oracle-Free Drops -/

private theorem infix_left_self {α : Type} (a b : List α) : a <:+: a ++ b :=
  (List.prefix_append a b).isInfix

private theorem infix_right_self {α : Type} (a b : List α) : b <:+: a ++ b :=
  (List.suffix_append a b).isInfix

private theorem infix_of_append_right {α : Type} {a b c : List α} (h : a <:+: c) :
    a <:+: b ++ c :=
  h.trans (List.suffix_append b c).isInfix

local syntax "solve_log_infix" : tactic
local macro_rules
  | `(tactic| solve_log_infix) => `(tactic|
      first
      | exact List.infix_rfl
      | exact infix_left_self _ _
      | exact infix_right_self _ _
      | (apply List.IsInfix.trans (infix_left_self _ _); solve_log_infix)
      | (apply List.IsInfix.trans (infix_right_self _ _); solve_log_infix)
      | (apply infix_of_append_right; solve_log_infix)
      | (simp only [List.append_assoc, List.nil_append, List.append_nil]; solve_log_infix))

local syntax "solve_call_sub" : tactic
local macro_rules
  | `(tactic| solve_call_sub) => `(tactic|
      (intro _x _hx; simp only [List.mem_cons, List.mem_append, _hx, true_or, or_true]))

open private RefineG.StarkVerifier.drop_sym RefineG.StarkVerifier.isSafeSym
  from IxCCAiur.Compression.Oracle.RefG.StarkVerifierG
open private digest_proj from IxCCAiur.Compression.Refine.Aggr.FixedLoader

private theorem assertDigest_isSafe :
    RefineG.StarkVerifier.isSafeSym "Aggregation::aggr_assert_digest" = true := by
  decide +kernel

private theorem drop_assert_digest {s : Source F} {G : ByteOracleFn}
    {args : List (SourceValue F)} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (ok : Refine.Aggr.FixedPair.check s = true)
    (ob : ObsFnV6 s.world G "Aggregation::aggr_assert_digest" args h r t cs log) :
    ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_assert_digest" args h r t cs := by
  have obA : ObsFnV6 MultiStarkSource.Aggregate.W G "Aggregation::aggr_assert_digest" args h r t cs log :=
    obsFnG_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ (by decide +kernel)) ob
  exact RefineG.StarkVerifier.drop_sym obA assertDigest_isSafe

private theorem bit_of_sub_mul {k x y : SourceValue F}
    (sub : evalBinOp .sub k (.field 1) = .ok x)
    (mul : evalBinOp .mul k x = .ok y) (eq : y = .field 0) :
    ∃ b : Bool, k = .field (if b then 1 else 0) := by
  cases k <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at sub
  subst x y
  simp only [evalBinOp, Except.ok.injEq, Value.field.injEq, mul_eq_zero, sub_eq_zero] at mul
  rcases mul with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-! ## Section 1b: Kernel-Derived Shape Extractors (Zero Brittle `rename_i`) -/

section ShapeExtractGen
open Lean Meta Elab Command Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let obsFnName : Lean.Expr → Option String := fun ty =>
    let headFn := ty.getAppFn
    let args := ty.getAppArgs
    if headFn.isConstOf ``Aiur.Generic.SourceSemantics.ObsFnG && args.size == 14 then
      match args[7]! with
      | .lit (.strVal s) => some s
      | _ => none
    else none
  let obsArg0 : Lean.Expr → Option Lean.Expr := fun ty =>
    let args := ty.getAppArgs
    if args.size == 14 && args[8]!.isAppOfArity ``List.cons 3 then
      some args[8]!.getAppArgs[1]!
    else none
  let isEq : Lean.Expr → Bool := fun ty => ty.isAppOfArity ``Eq 3
  let eqLhs : Lean.Expr → Option Lean.Expr := fun ty =>
    if isEq ty then some ty.getAppArgs[1]! else none
  let eqRhs : Lean.Expr → Option Lean.Expr := fun ty =>
    if isEq ty then some ty.getAppArgs[2]! else none
  -- O(depth) deterministic path finder for `target <:+: rhs` over `++` trees (zero backtracking).
  let rec findInfixSteps : Nat → Lean.Expr → Lean.Expr → Option (List String)
    | 0, _, _ => none
    | fuel + 1, rhs, target =>
      if rhs == target then some []
      else if rhs.isAppOfArity ``HAppend.hAppend 6 then
        let l := rhs.getAppArgs[4]!
        let r := rhs.getAppArgs[5]!
        match findInfixSteps fuel l target with
        | some rest => some ("infix_left_self _ _" :: rest)
        | none =>
          match findInfixSteps fuel r target with
          | some rest => some ("infix_right_self _ _" :: rest)
          | none => none
      else none
  let rec buildInfix : List String → String
    | [] => "List.infix_rfl"
    | [s] => s
    | s :: rest => s!"({buildInfix rest}).trans ({s})"
  let mkInfixProof (hlgEq : Lean.Expr) (target : Lean.Expr) : String :=
    match eqRhs hlgEq >>= fun rhs => findInfixSteps 200 rhs target with
    | some [] => "by rw [hlg]; exact List.infix_rfl"
    | some steps => s!"by rw [hlg]; exact {buildInfix steps}"
    | none => "by rw [hlg]; solve_log_infix"
  let isSubOf (ty k : Lean.Expr) : Option Lean.Expr := do
    let lhs ← eqLhs ty
    let rhs ← eqRhs ty
    guard (lhs.isAppOfArity ``Aiur.evalBinOp 7)
    guard (lhs.getAppArgs[4]!.isConstOf ``Aiur.BinOp.sub)
    guard (lhs.getAppArgs[5]! == k)
    guard (rhs.isAppOfArity ``Except.ok 3)
    return rhs.getAppArgs[2]!
  let isMulOf (ty k x : Lean.Expr) : Option Lean.Expr := do
    let lhs ← eqLhs ty
    let rhs ← eqRhs ty
    guard (lhs.isAppOfArity ``Aiur.evalBinOp 7)
    guard (lhs.getAppArgs[4]!.isConstOf ``Aiur.BinOp.mul)
    guard (lhs.getAppArgs[5]! == k && lhs.getAppArgs[6]! == x)
    guard (rhs.isAppOfArity ``Except.ok 3)
    return rhs.getAppArgs[2]!
  let isZeroEq (ty y : Lean.Expr) : Bool :=
    match eqLhs ty, eqRhs ty with
    | some l, some r =>
      (l == y && r.isAppOf ``Aiur.Value.field) || (r == y && l.isAppOf ``Aiur.Value.field)
    | _, _ => false
  let findBitTriple (fieldTys : Array Lean.Expr) (k : Lean.Expr) : Option (Nat × Nat × Nat) := Id.run do
    for si in [0:fieldTys.size] do
      if let some x := isSubOf fieldTys[si]! k then
        for mi in [0:fieldTys.size] do
          if let some y := isMulOf fieldTys[mi]! k x then
            for ei in [0:fieldTys.size] do
              if isZeroEq fieldTys[ei]! y then
                return some (si, mi, ei)
    return none
  let isHeapEdge (ty : Lean.Expr) : Bool :=
    ty.isAppOfArity ``Aiur.Generic.SourceSemantics.ObsFnG 14 ||
    ty.isAppOfArity ``Aiur.Heap.Extends 3 ||
    (ty.isAppOfArity ``Eq 3 && ty.getAppArgs[0]!.isAppOf ``Aiur.Heap)
  let mkPat (fTys : Array Lean.Expr) (named : List (Nat × String)) : String :=
    let parts := (List.range fTys.size).map fun i =>
      match named.lookup i with
      | some s => s
      | none => if isHeapEdge fTys[i]! then s!"he{i}" else "_"
    " ".intercalate parts
  let baseNs := `RefineG.FixedShapesG.Paths
  let mut code := ""
  -- Emit clean extractor for each shape function using exact `PathG` constructor layouts.
  let specs : List (String × String × String × Bool × String) := [
    ("aggr_wrap", "Refine.Aggr.FixedPair.Code.Aggregation.aggr_wrap",
      "kind dv da vi ai ad od", false, "wrap"),
    ("aggr_pair", "Refine.Aggr.FixedPair.Code.Aggregation.aggr_pair",
      "lk rk dv da vi ai ad od", false, "two_child"),
    ("aggr_pair_structural", "Refine.Aggr.FixedPair.Code.Aggregation.aggr_pair_structural",
      "lk rk dv da vi ai ad od", false, "two_child"),
    ("aggr_child_range", "Refine.Aggr.FixedRangeEntry.Code.Aggregation.aggr_child_range",
      "key dv da vi ai ad", false, "one_child"),
    ("aggr_range_join", "Refine.Aggr.FixedRangeEntry.Code.Aggregation.aggr_range_join",
      "dv da vi ai ad od", false, "two_range"),
    ("aggr_range_root", "Refine.Aggr.FixedRangeEntry.Code.Aggregation.aggr_range_root",
      "dv da vi ai ad od", false, "one_range"),
    ("aggr_discharge_binding", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_discharge_binding",
      "lk dv da vi ai ad od", false, "two_child"),
    ("aggr_cross_binding", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_cross_binding",
      "dv da vi ai ad od", false, "two_child"),
    ("aggr_catalog_join", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_catalog_join",
      "dv da vi ai ad od", false, "two_child"),
    ("aggr_verify_bridge_cert", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_verify_bridge_cert",
      "spec binding cert dv da vi ai ad", false, "bridge"),
    ("aggr_dynamic_link", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_dynamic_link",
      "dv da vi ai ad od", true, "dyn"),
    ("aggr_discharge_eval", "Refine.Aggr.FixedBinding.Code.Aggregation.aggr_discharge_eval",
      "dv da vi ai ad od", true, "eval")
  ]
  for (shortName, fnConst, argStr, hasOne, kind) in specs do
    let fullName := "Aggregation::" ++ shortName
    let indName := baseNs ++ Name.mkStr2 fullName "PathG"
    let ind ← getConstInfoInduct indName
    let mut arms := ""
    for cName in ind.ctors do
      let cInfo ← getConstInfoCtor cName
      let arm ← liftTermElabM <| Meta.forallTelescope cInfo.type fun xs _ => do
        let params := xs.extract 0 ind.numParams
        let fields := xs.extract ind.numParams xs.size
        let pCalls := params[params.size - 2]!
        let pLog := params[params.size - 1]!
        let fTys ← fields.mapM fun f => do
          let t ← Meta.inferType f
          instantiateMVars t
        let mut hCallsIdx := none
        let mut hLogIdx := none
        let mut childIdxs : Array Nat := #[]
        let mut rangeIdxs : Array Nat := #[]
        let mut cmpIdxs : Array Nat := #[]
        let mut brIdxs : Array Nat := #[]
        for i in [0:fTys.size] do
          let t := fTys[i]!
          if let some l := eqLhs t then
            if l == pCalls then hCallsIdx := some i
            if l == pLog then hLogIdx := some i
          if let some nm := obsFnName t then
            if nm == "Aggregation::aggr_child_check_env_digest" then childIdxs := childIdxs.push i
            else if nm == "Aggregation::aggr_child_range" then rangeIdxs := rangeIdxs.push i
            else if nm == "Aggregation::aggr_assert_digest" then cmpIdxs := cmpIdxs.push i
            else if nm == "Aggregation::aggr_verify_bridge_cert" then brIdxs := brIdxs.push i
        let some hc := hCallsIdx | throwError "no calls eq in {cName}"
        let some hl := hLogIdx | throwError "no log eq in {cName}"
        let ctorShort := cName.getString!
        let mut named : List (Nat × String) := [(hc, "hcs"), (hl, "hlg")]
        let logOf (i : Nat) : Lean.Expr := (fTys[i]!).getAppArgs[13]!
        let pLogStr (i : Nat) : String := mkInfixProof fTys[hl]! (logOf i)
        let body ← match kind with
        | "wrap" =>
          let c0 := childIdxs[0]!; let cmp0 := cmpIdxs[0]!
          named := (c0, "c0") :: (cmp0, "cmp0") :: named
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, c0, cmp0, by rw [hcs]; solve_call_sub, {pLogStr c0}, by solve_heap_extendsG⟩"
        | "two_child" =>
          let c0 := childIdxs[0]!; let c1 := childIdxs[1]!
          named := (c0, "c0") :: (c1, "c1") :: named
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}, by solve_heap_extendsG, by solve_heap_extendsG⟩"
        | "one_child" =>
          let c0 := childIdxs[0]!
          named := (c0, "c0") :: named
          pure s!"exact ⟨_, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}, by solve_heap_extendsG⟩"
        | "two_range" =>
          let c0 := rangeIdxs[0]!; let c1 := rangeIdxs[1]!
          named := (c0, "c0") :: (c1, "c1") :: named
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}, by solve_heap_extendsG, by solve_heap_extendsG⟩"
        | "one_range" =>
          let c0 := rangeIdxs[0]!
          named := (c0, "c0") :: named
          pure s!"exact ⟨_, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}, by solve_heap_extendsG⟩"
        | "bridge" =>
          let c0 := childIdxs[0]!
          let some k0 := obsArg0 fTys[c0]! | throwError "no arg0 in {cName}"
          let some (si, mi, ei) := findBitTriple fTys k0 | throwError "no bit triple in {cName}"
          named := (c0, "c0") :: (si, "sb") :: (mi, "mb") :: (ei, "eb") :: named
          pure s!"have ⟨b, hb⟩ := bit_of_sub_mul sb mb eb; rw [hb] at c0; exact ⟨b, _, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}, by solve_heap_extendsG⟩"
        | "dyn" =>
          if brIdxs.isEmpty then
            pure "exact Or.inl trivial"
          else
            let b0 := brIdxs[0]!
            named := (b0, "br0") :: named
            pure s!"exact Or.inr ⟨_, _, _, _, _, _, _, _, br0, by rw [hcs]; solve_call_sub, {pLogStr b0}, by solve_heap_extendsG⟩"
        | "eval" =>
          let c0 := childIdxs[0]!; let c1 := childIdxs[1]!
          let some k0 := obsArg0 fTys[c0]! | throwError "no arg0 L in {cName}"
          let some k1 := obsArg0 fTys[c1]! | throwError "no arg0 R in {cName}"
          let some (si0, mi0, ei0) := findBitTriple fTys k0 | throwError "no bit triple L in {cName}"
          let some (si1, mi1, ei1) := findBitTriple fTys k1 | throwError "no bit triple R in {cName}"
          named := (c0, "c0") :: (c1, "c1") :: (si0, "sb0") :: (mi0, "mb0") :: (ei0, "eb0") ::
            (si1, "sb1") :: (mi1, "mb1") :: (ei1, "eb1") :: named
          pure s!"have ⟨lb, hlb⟩ := bit_of_sub_mul sb0 mb0 eb0; have ⟨rb, hrb⟩ := bit_of_sub_mul sb1 mb1 eb1; rw [hlb] at c0; rw [hrb] at c1; exact ⟨lb, rb, _, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}, by solve_heap_extendsG, by solve_heap_extendsG⟩"
        | _ => throwError "bad kind"
        pure s!"    | {ctorShort} {mkPat fTys named} => {body}\n"
      arms := arms ++ arm
    let oneArg := if hasOne then
      "(oneOk : Refine.Aggr.FixedBinding.one s = some (.tuple [.field 1,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0,.field 0])) "
      else ""
    let onePass := if hasOne then "oneOk " else ""
    let argList := "[" ++ ", ".intercalate (argStr.splitOn " ") ++ "]"
    let retTy := match kind with
      | "wrap" =>
        "∃ (k1 ch1 : SourceValue F) (u1 v1 : Heap F) (ds1 : List (Call F)) (lg1 : List V6Entry) " ++
        "(u2 v2 : Heap F) (r2 : SourceValue F) (ds2 : List (Call F)) (lg2 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [kind, k1, dv, da, vi, ai, ad] u1 ch1 v1 ds1 lg1 ∧ " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_assert_digest\" [ch1, od] u2 r2 v2 ds2 lg2 ∧ " ++
        "ds1 ⊆ cs ∧ lg1 <:+: log ∧ Heap.Extends h u1"
      | "two_child" =>
        let (lkR, rkR) :=
          if shortName == "aggr_pair" || shortName == "aggr_pair_structural" then ("lk", "rk")
          else if shortName == "aggr_discharge_binding" then ("lk", "(.field 0)")
          else ("(.field 1)", "(.field 1)")
        "∃ (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        s!"ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [{lkR}, kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        s!"ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [{rkR}, kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log ∧ Heap.Extends h uL ∧ Heap.Extends h uR"
      | "one_child" =>
        "∃ (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [(.field 1), k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log ∧ Heap.Extends h u0"
      | "two_range" =>
        "∃ (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log ∧ Heap.Extends h uL ∧ Heap.Extends h uR"
      | "one_range" =>
        "∃ (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log ∧ Heap.Extends h u0"
      | "bridge" =>
        "∃ (b : Bool) (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag b, k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log ∧ Heap.Extends h u0"
      | "dyn" =>
        "True ∨ ∃ (sp bd ct : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_verify_bridge_cert\" [sp, bd, ct, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log ∧ Heap.Extends h u0"
      | "eval" =>
        "∃ (lb rb : Bool) (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag lb, kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag rb, kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log ∧ Heap.Extends h uL ∧ Heap.Extends h uR"
      | _ => "False"
    code := code ++
      s!"private theorem extract_{shortName} \{s : Source F} \{G : ByteOracleFn} " ++
      s!"\{{argStr} r : SourceValue F} \{h t : Heap F} \{cs : List (Call F)} \{log : List V6Entry}\n" ++
      s!"    {oneArg}(lookup : s.program.sourceFunction? \"{fullName}\" = some (Refine.Aggr.FixedDispatch.closureOf {fnConst}))\n" ++
      s!"    (ob : ObsFnV6 s.world G \"{fullName}\" {argList} h r t cs log) :\n" ++
      s!"    {retTy} := by\n" ++
      s!"  cases RefineG.FixedShapesG.Paths.«{fullName}».obsG {onePass}lookup rfl ob with\n" ++
      arms ++ "\n"
  elabText "shape extractors" code
end ShapeExtractGen

/-! ## Section 2: `ChildG → FixedAggrChildExec` Recovery -/

/-- Side conditions for upgrading a single `ChildG G kb ap ad recursive cd log` slot to a
concrete `ByteNode` satisfying `FixedAggrChildExec kA kV idxA k G c childTr`. -/
def FixedSlotSideConds (kA : Key) (idxA : ℕ) (k : Digest × Digest) (c : ByteNode) : Prop :=
  c.1.size < 2 ^ 40 ∧ c.2.2.size < 2 ^ 40 ∧
  NoKeyCollision c.1 (setupVkA kA k) ∧
  (c.1 = setupVkA kA k →
    entryClaimOk idxA c = true ∧ claimLenOk kA (childClaimLen c.2.1) = true ∧
      (aggrOnlyClaim (readClaims (ofBytes c.2.1.data.toList)).val).ok = 1)

/-- Convert any `ChildG` slot into a concrete `ByteNode` with `FixedAggrChildExec` and query-log
containment inside the parent's `ObsFnV6` oracle trace `log`. -/
theorem recover_fixedChildExec_of_childG {G : ByteOracleFn}
    {kA kV : Key} {idxA : ℕ} {k : Digest × Digest}
    {kb : ByteArray} {ap : AllowedParams64} {ad cd : Digest32Words}
    {recursive : Bool} {log : List V6Entry}
    (hpinA : ap.selfVkAddr = b2m16Addr (setupVkA kA k).data.toList)
    (hkbV : kb = setupVkV kV k)
    (hvm : ∀ (cb pb : ByteArray), IsVmNode kA kV (kb, cb, pb))
    (hck : WireBridge.FixedChild.checkKey kb = true)
    (hcon : TraceConsistent G log)
    (hc : ChildG G kb ap ad recursive cd log)
    (hrecSide : recursive = true →
      ∀ (ck cb pb : ByteArray), b2m16Addr ck.data.toList = ap.selfVkAddr →
        BoundClaim ap.aggrIdx (ck, cb, pb) ad cd →
        FixedSlotSideConds kA idxA k (ck, cb, pb))
    (hleafSize : recursive = false →
      ∀ (B : BatchProof), (encoded B).size = Refine.ProofDes.szBatch 1 B →
        Refine.ProofDes.szBatch 1 B < 2 ^ 40) :
    ∃ (c : ByteNode) (childTr : OracleTrace),
      FixedAggrChildExec kA kV idxA k G c childTr ∧
      (∀ e ∈ childTr, e ∈ log) := by
  cases recursive with
  | true =>
    obtain ⟨ck, cb, pb, hdk, -, hbc, hcore, hlog, -⟩ := hc
    obtain ⟨hszK, hszP, hnocolA, haggrOk⟩ := hrecSide rfl ck cb pb hdk hbc
    have hvk : ck = setupVkA kA k := hnocolA (hdk.trans hpinA)
    obtain ⟨hentry, hcl, hone⟩ := haggrOk hvk
    have hcore' : verifyBatchBytesCoreG G 1
        (ofBytes ck.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 := by
      simpa only [ofUInt8List_eq_ofBytes] using hcore
    have hacc' : aggrVerifyChildBytesG G 1 (keyDigest ck.data.toList) (keyDigest ck.data.toList)
        (ofBytes ck.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 :=
      aggrVerifyChildBytesG_self_of_core (c := (ck, cb, pb)) hcore'
    have hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G 1 (keyDigest ck.data.toList)
        (keyDigest ck.data.toList)
        (ofBytes ck.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2,
        e ∈ log := by
      rw [aggrVerifyChildBytesGWithLog_self_snd_eq G 1 (ck, cb, pb)]
      simpa only [childTraceCore, ofUInt8List_eq_ofBytes] using hlog
    refine ⟨(ck, cb, pb), log,
      .aggr 1 (keyDigest ck.data.toList) (keyDigest ck.data.toList) hvk hszK hszP hacc' hone hcl
        hentry hcon hsub,
      fun _ h => h⟩
  | false =>
    obtain ⟨-, cb, B, -, hsz, -, -, hfit⟩ := hc
    obtain ⟨-, haccG, -, htr, -⟩ := hfit (hleafSize rfl B hsz)
    exact ⟨(kb, cb, encoded B), log,
      .vmFixedRun (hvm cb (encoded B)) hkbV hck haccG hcon htr,
      fun _ h => h⟩

/-! ## Section 3: Lifting All 19 Shape Controllers to `ObsFnV6` (`fuel = 64`) -/

/-- A recovered child slot from an `ObsFnV6 s.world G` parent execution, carrying `ChildG` with
query-log inclusion inside the parent's trace `log`. -/
def ChildSlotG (G : ByteOracleFn) (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words)
    (log : List V6Entry) : Type :=
  { sl : Bool × Digest32Words // ChildG G kb ap ad sl.1 sl.2 log }

/-- Extract all `ChildG` slots (0, 1, or 2 slots) invoked by a fixed-key `MultiStark::ix_aggr`
parent execution under `ObsFnV6 s.world G` at `fuel = 64`, across **all 19 shapes `0..18`**. -/
theorem fixedChildSlots_of_parent_observedG
    {s : Source F} {G : ByteOracleFn} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hShapes : Refine.Aggr.FixedParent.check s = true)
    (hChecks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true)
    (hPolFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (hChFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (hShardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hValid : WireBridge.FixedChild.checkKey kb = true)
    (hTable : WireBridge.FixedChild.tableFor kb = some tbl)
    (hKlen : kb.size < 2 ^ 40)
    (hAuth : WordsCanon ad) (hOut : WordsCanon od)
    (hOb : ObsFnV6 s.world G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs log)
    (hBound : FieldArgsBounded cs callBound)
    (hSamp : SampleBoundG G 64 cs) :
    ∃ (blob : List UInt8) (shape : Nat) (slots : List (Bool × Digest32Words)),
      blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧ shape < 19 ∧ slots.length ≤ 2 ∧
      ∀ sl ∈ slots, ChildG G kb (params blob) ad sl.1 sl.2 log := by
  simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true] at hShapes
  obtain ⟨⟨⟨hEntry, hPair⟩, hBind⟩, hRange⟩ := hShapes
  obtain ⟨blob, hblen, hadEq, hvi, hai, shape, vAddr, aAddr, m, calls, slog, hlt, hsub, hinf,
    hvRep, haRep, -, hObs⟩ := fixed_entry_observedGF hEntry hOb
  have had : ad = b2m16KeyDigest blob := wordsV_inj hAuth (b2m16KeyDigest_canon blob) hadEq
  subst had
  let ap := params blob
  have hArgs := hBound.mono hsub
  have hSamp' : SampleBoundG G 64 calls := hSamp.mono fun c hc => hsub hc
  have hStep : ∀ (rec : Bool) {key out : SourceValue F} {u v : Heap F}
      {ds : List (Call F)} {lg : List V6Entry},
      Heap.Extends m u →
      ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
        [Refine.Aggr.FixedParent.tag rec, key, vAddr, aAddr,
          natV ap.verifyIdx, natV ap.aggrIdx, wordsV (b2m16KeyDigest blob)] u out v ds lg →
      ds ⊆ calls → lg <:+: slog →
      ∃ d, out = wordsV d ∧ WordsCanon d ∧ ChildG G kb ap (b2m16KeyDigest blob) rec d log := by
    intro rec key out u v ds lg hExt hcall hds hlg
    obtain ⟨d, hd, hcd, hcg⟩ := fixed_parent_observedGF_closed (ap := ap)
      hChecks hPolFree hChFree hShardFree
      hValid hTable hKlen (RepAddr64.mono hExt hvRep) (RepAddr64.mono hExt haRep)
      hvi hai hAuth (Nat.le_refl 64)
      rec hcall (hArgs.mono hds) (hSamp'.mono fun c hc => hds hc)
    refine ⟨d, hd, hcd, ?_⟩
    have hlgAll : lg <:+: log := hlg.trans hinf
    cases rec with
    | true =>
      obtain ⟨ck, cb, pb, hdk, hcsz, hbc, hcore, hl, hw⟩ := hcg
      exact ⟨ck, cb, pb, hdk, hcsz, hbc, hcore, fun e he => hlgAll.subset (hl e he), hw⟩
    | false =>
      obtain ⟨hp, cb, B, hrf, hsz, hl1, hl2, hfit⟩ := hcg
      exact ⟨hp, cb, B, hrf, hsz, fun e he => hlgAll.subset (hl1 e he),
        fun e he => hlgAll.subset (hl2 e he), fun hb =>
          let ⟨h1, h2, h3, h4, h5⟩ := hfit hb
          ⟨h1, h2, h3, fun e he => hlgAll.subset (h4 e he), h5⟩⟩
  have hWrap : ∀ (rec : Bool),
      ObsFnV6 s.world G "Aggregation::aggr_wrap"
        [Refine.Aggr.FixedParent.tag rec, vAddr, aAddr,
          natV ap.verifyIdx, natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od]
        m r t calls slog →
      ChildG G kb ap (b2m16KeyDigest blob) rec od log := by
    intro rec hrun
    have hcode := hPair
    simp only [Refine.Aggr.FixedPair.check, Bool.and_eq_true] at hcode
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, dispatch, compare, hds, hlg, hExt⟩ :=
      extract_aggr_wrap (lookup_of_match hcode.1.1.1) hrun
    obtain ⟨d, hd, hcd, hcg⟩ := hStep rec hExt dispatch hds hlg
    have hcmp := drop_assert_digest hPair compare
    rw [hd] at hcmp
    have heq : d = od := proj8_wordsV hcd hOut (digest_proj hcmp).1
    rwa [heq] at hcg
  have hPairRun : ∀ (lb rb : Bool),
      (ObsFnV6 s.world G "Aggregation::aggr_pair"
          [Refine.Aggr.FixedParent.tag lb, Refine.Aggr.FixedParent.tag rb,
            vAddr, aAddr, natV ap.verifyIdx,
            natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od] m r t calls slog ∨
       ObsFnV6 s.world G "Aggregation::aggr_pair_structural"
          [Refine.Aggr.FixedParent.tag lb, Refine.Aggr.FixedParent.tag rb,
            vAddr, aAddr, natV ap.verifyIdx,
            natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od] m r t calls slog) →
      ∃ dL dR, ChildG G kb ap (b2m16KeyDigest blob) lb dL log ∧
        ChildG G kb ap (b2m16KeyDigest blob) rb dR log := by
    intro lb rb hrun
    have hcode := hPair
    simp only [Refine.Aggr.FixedPair.check, Bool.and_eq_true] at hcode
    rcases hrun with hP | hS
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, dLc, dRc, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
        extract_aggr_pair (lookup_of_match hcode.1.1.2) hP
      obtain ⟨dL, -, -, hL⟩ := hStep lb hExtL dLc hsL hlL
      obtain ⟨dR, -, -, hR⟩ := hStep rb hExtR dRc hsR hlR
      exact ⟨dL, dR, hL, hR⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, dLc, dRc, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
        extract_aggr_pair_structural (lookup_of_match hcode.1.2) hS
      obtain ⟨dL, -, -, hL⟩ := hStep lb hExtL dLc hsL hlL
      obtain ⟨dR, -, -, hR⟩ := hStep rb hExtR dRc hsR hlR
      exact ⟨dL, dR, hL, hR⟩
  have hRangeChild : ∀ {key : SourceValue F} {u v : Heap F} {res : SourceValue F}
      {ds : List (Call F)} {lg : List V6Entry},
      Heap.Extends m u →
      ObsFnV6 s.world G "Aggregation::aggr_child_range"
        [key, vAddr, aAddr, natV ap.verifyIdx,
          natV ap.aggrIdx, wordsV (b2m16KeyDigest blob)] u res v ds lg →
      ds ⊆ calls → lg <:+: slog →
      ∃ d, ChildG G kb ap (b2m16KeyDigest blob) true d log := by
    intro key u v res ds lg hExt hcr hds hlg
    have hrc := hRange
    simp only [Refine.Aggr.FixedRangeEntry.check, Bool.and_eq_true] at hrc
    obtain ⟨_, _, _, _, _, _, dc, hs0, hl0, hExt0⟩ :=
      extract_aggr_child_range (lookup_of_match hrc.1.1.1.1.1.1.1.1) hcr
    obtain ⟨d, -, -, hcg⟩ := hStep true (hExt.trans hExt0) dc (List.Subset.trans hs0 hds) (hl0.trans hlg)
    exact ⟨d, hcg⟩
  have hcodeBind := hBind
  simp only [Refine.Aggr.FixedBinding.check, Bool.and_eq_true, decide_eq_true_eq] at hcodeBind
  have hcodeRange := hRange
  simp only [Refine.Aggr.FixedRangeEntry.check, Bool.and_eq_true] at hcodeRange
  interval_cases shape
  · exact ⟨blob, 0, [(false, od)], hblen, rfl, by omega, by simp,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hWrap false hObs⟩
  · exact ⟨blob, 1, [(true, od)], hblen, rfl, by omega, by simp,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hWrap true hObs⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false false (.inl hObs)
    exact ⟨blob, 2, [(false, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false true (.inl hObs)
    exact ⟨blob, 3, [(false, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true false (.inl hObs)
    exact ⟨blob, 4, [(true, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true true (.inl hObs)
    exact ⟨blob, 5, [(true, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false false (.inr hObs)
    exact ⟨blob, 6, [(false, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false true (.inr hObs)
    exact ⟨blob, 7, [(false, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true false (.inr hObs)
    exact ⟨blob, 8, [(true, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true true (.inr hObs)
    exact ⟨blob, 9, [(true, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · exact ⟨blob, 10, [], hblen, rfl, by omega, by simp, fun _ h => nomatch h⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_range_join (lookup_of_match hcodeRange.1.1.1.1.1.2) hObs
    obtain ⟨dL, hL⟩ := hRangeChild hExtL cL hsL hlL
    obtain ⟨dR, hR⟩ := hRangeChild hExtR cR hsR hlR
    exact ⟨blob, 11, [(true, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, cL, hsL, hlL, hExtL⟩ :=
      extract_aggr_range_root (lookup_of_match hcodeRange.1.1.1.1.2) hObs
    obtain ⟨dL, hL⟩ := hRangeChild hExtL cL hsL hlL
    exact ⟨blob, 12, [(true, dL)], hblen, rfl, by omega, by simp,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hL⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_discharge_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.1) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep false hExtL cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep false hExtR cR hsR hlR
    exact ⟨blob, 13, [(false, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_discharge_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.1) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true hExtL cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep false hExtR cR hsR hlR
    exact ⟨blob, 14, [(true, dL), (false, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_cross_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true hExtL cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep true hExtR cR hsR hlR
    exact ⟨blob, 15, [(true, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_catalog_join (lookup_of_match hcodeBind.1.1.1.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true hExtL cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep true hExtR cR hsR hlR
    exact ⟨blob, 16, [(true, dL), (true, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · rcases extract_aggr_dynamic_link hcodeBind.1.2 (lookup_of_match hcodeBind.1.1.1.1.2) hObs with
      _ | ⟨_, _, _, _, _, _, _, _, br0, hsB, hlB, hExtB⟩
    · exact ⟨blob, 17, [], hblen, rfl, by omega, by simp, fun _ h => nomatch h⟩
    · obtain ⟨b, _, _, _, _, _, _, c0, hs0, hl0, hExt0⟩ :=
        extract_aggr_verify_bridge_cert (lookup_of_match hcodeBind.1.1.1.2) br0
      obtain ⟨d, -, -, hcg⟩ :=
        hStep b (hExtB.trans hExt0) c0 (List.Subset.trans hs0 hsB) (hl0.trans hlB)
      exact ⟨blob, 17, [(b, d)], hblen, rfl, by omega, by simp,
        fun sl hsl => by cases List.mem_singleton.mp hsl; exact hcg⟩
  · obtain ⟨lb, rb, _, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR, hExtL, hExtR⟩ :=
      extract_aggr_discharge_eval hcodeBind.1.2 (lookup_of_match hcodeBind.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep lb hExtL cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep rb hExtR cR hsR hlR
    exact ⟨blob, 18, [(lb, dL), (rb, dR)], hblen, rfl, by omega, by simp,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩

/-- **Main Fixed-Key Child Execution Discharge (`fixedChildExec_of_parent_observedG`):**
Specializes `FixedDispatchG.fixed_entry_observedGF` and `FixedShardG.fixed_parent_observedGF_closed`
(`fuel = 64`) across all 19 aggregation shapes `0..18`, returning concrete recovered child nodes
paired with `FixedAggrChildExec` and log-containment inside the parent's `ObsFnV6` trace. -/
theorem fixedChildExec_of_parent_observedG
    {s : Source F} {G : ByteOracleFn} {kA kV : Key} {idxA : ℕ} {k : Digest × Digest}
    {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F}
    {cs : List (Call F)} {log : List V6Entry}
    (hShapes : Refine.Aggr.FixedParent.check s = true)
    (hChecks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true)
    (hPolFree : fnsFreeOfV6 s fixedPolicyFns = true)
    (hChFree : fnsFreeOfV6 s fixedChallengeFns = true)
    (hShardFree : fnsFreeOfV6 s fixedShardFns = true)
    (hValid : WireBridge.FixedChild.checkKey kb = true)
    (hTable : WireBridge.FixedChild.tableFor kb = some tbl)
    (hKlen : kb.size < 2 ^ 40)
    (hkbV : kb = setupVkV kV k)
    (hvm : ∀ (cb pb : ByteArray), IsVmNode kA kV (kb, cb, pb))
    (hAuth : WordsCanon ad) (hOut : WordsCanon od)
    (hOb : ObsFnV6 s.world G "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs log)
    (hBound : FieldArgsBounded cs callBound)
    (hSamp : SampleBoundG G 64 cs)
    (hPins : AllowedBlobPins kA kV k ad)
    (hIdxA : ∀ blob : List UInt8, blob.length = 144 → ad = b2m16KeyDigest blob →
      (params blob).aggrIdx = idxA)
    (hRecSide : ∀ (ck cb pb : ByteArray) (cd : Digest32Words),
      b2m16Addr ck.data.toList = b2m16Addr (setupVkA kA k).data.toList →
      BoundClaim idxA (ck, cb, pb) ad cd →
      FixedSlotSideConds kA idxA k (ck, cb, pb))
    (hLeafSize : ∀ (B : BatchProof), (encoded B).size = Refine.ProofDes.szBatch 1 B →
      Refine.ProofDes.szBatch 1 B < 2 ^ 40) :
    ∃ (blob : List UInt8) (shape : Nat) (children : List ByteNode),
      blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧ shape < 19 ∧ children.length ≤ 2 ∧
      ∀ c ∈ children, ∃ childTr : OracleTrace,
        FixedAggrChildExec kA kV idxA k G c childTr ∧
        (∀ e ∈ childTr, e ∈ log) := by
  obtain ⟨blob, shape, slots, hblen, had, hlt, hlen2, hslots⟩ :=
    fixedChildSlots_of_parent_observedG hShapes hChecks hPolFree hChFree hShardFree hValid hTable
      hKlen hAuth hOut hOb hBound hSamp
  obtain ⟨-, hpinA⟩ := hPins blob hblen had
  have hidx := hIdxA blob hblen had
  have hcon := obsFnG_v6_traceConsistent hOb
  have build : ∀ (ss : List (Bool × Digest32Words)),
      (∀ sl ∈ ss, ChildG G kb (params blob) ad sl.1 sl.2 log) →
      ∃ children : List ByteNode, children.length = ss.length ∧
        ∀ c ∈ children, ∃ childTr : OracleTrace,
          FixedAggrChildExec kA kV idxA k G c childTr ∧ (∀ e ∈ childTr, e ∈ log) := by
    intro ss
    induction ss with
    | nil => intro _; exact ⟨[], rfl, fun _ h => nomatch h⟩
    | cons sl rest ih =>
      intro hall
      have h1 := hall sl List.mem_cons_self
      obtain ⟨c, tr, hcx, htr⟩ := recover_fixedChildExec_of_childG (ap := params blob)
        hpinA hkbV hvm hValid hcon h1
        (fun _ ck cb pb hdk hbc => hRecSide ck cb pb sl.2 (hdk.trans hpinA) (hidx ▸ hbc))
        (fun _ => hLeafSize)
      obtain ⟨csRest, hlenR, hrest⟩ := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨c :: csRest, by simp [hlenR], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨tr, hcx, htr⟩
      · exact hrest x hx
  obtain ⟨children, hclen, hch⟩ := build slots hslots
  exact ⟨blob, shape, children, hblen, had, hlt, hclen ▸ hlen2, hch⟩

/-- Bridge `fixedChildExec_of_parent_observedG` directly into
`Oracle.RelativizedAggrCore.oracleGatedFixedGood` whenever `children k l n` matches the recovered
child nodes and `calls k l n c` logs the parent's `G`-consistent oracle trace `log`. -/
theorem oracleGatedFixedGood_of_parent_observedG
    {kA kV : Key} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (hParent : ∀ c ∈ children k l n, ∃ (G : ByteOracleFn) (log : OracleTrace),
      TraceConsistent G log ∧
      (∀ x y, (calls k l n c).dlookup x = some y → G x = y) ∧
      (∃ childTr : OracleTrace,
        FixedAggrChildExec kA kV idxA k G c childTr ∧
        (∀ e ∈ childTr, e ∈ log)) ∧
      CallsLogged (oracleTraceToLog log) (calls k l n c)) :
    oracleGatedFixedGood kA kV idxA children calls k l n := by
  intro c hc
  obtain ⟨G, log, hcon, hG, ⟨childTr, hcx, hsub⟩, hlogged⟩ := hParent c hc
  refine ⟨G, childTr, hcx, ?_⟩
  have hcc := traceConsistent_of_subset hsub hcon
  exact Oracle.CallsLog.callsLogged_oracleTraceToLog_of_subset_of_agrees hcc hG hsub hlogged

/-! ## Section 4: Axiom Audits -/

/-- info: 'Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG

/-- info: 'Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG

/-- info: 'Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG

end Oracle.FixedExecDischarge
