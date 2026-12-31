import IxCCAiur.Compression.Oracle.RefG.FixedShapePathsG
import IxCCAiur.Compression.Oracle.RefG.FixedShardG
import IxCCAiur.Compression.Refine.Aggr.FixedShapes

/-! Fixed-key parent slots with a checked public entry and full key addresses.
The slot layout records the VM or recursive role in order. A dynamic link
has no pinned slot only on the observed no-bridge branch. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

namespace Oracle.FixedExecDischarge

open Aiur (Value SourceValue Heap evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure CompressWrapPureG AggregatePure WireBridge
open CallsLogBase
open Oracle.ObsFnGBridge
open Refine.Aggr.B2M16 (AllowedParams64 RepAddr64 b2m16KeyDigest b2m16KeyDigest_canon)
open Refine (Canon natV FieldArgsBounded callBound)
open Refine.Aggr (WordsCanon wordsV keyDigest allowedV allowedA addrWords_canon
  keyDigest_canon wordsV_inj proj8_wordsV ofUInt8List_eq_ofBytes)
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

/-- The external-only dynamic-link branch must really have parsed a
statement without a bridge. Keep both the subtrace and the query log. -/
def NoBridgeObserved (s : Source F) (G : ByteOracleFn) (cs : List (Call F)) (log : List V6Entry) : Prop :=
  ∃ bytes vk idx ins outs h t sub lg,
    ObsFnV6 s.world G "Aggregation::aggr_parse_dynamic_link" [bytes] h
      (.tuple [vk, idx, ins, outs, .construct "Aggregation::AggrOptBridge" "NoBridge" []]) t sub lg ∧
    sub ⊆ cs ∧ lg <:+: log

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
  let mkPat (n : Nat) (named : List (Nat × String)) : String :=
    let parts := (List.range n).map fun i =>
      match named.lookup i with
      | some s => s
      | none => "_"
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
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, c0, cmp0, by rw [hcs]; solve_call_sub, {pLogStr c0}⟩"
        | "two_child" =>
          let c0 := childIdxs[0]!; let c1 := childIdxs[1]!
          named := (c0, "c0") :: (c1, "c1") :: named
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}⟩"
        | "one_child" =>
          let c0 := childIdxs[0]!
          named := (c0, "c0") :: named
          pure s!"exact ⟨_, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}⟩"
        | "two_range" =>
          let c0 := rangeIdxs[0]!; let c1 := rangeIdxs[1]!
          named := (c0, "c0") :: (c1, "c1") :: named
          pure s!"exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}⟩"
        | "one_range" =>
          let c0 := rangeIdxs[0]!
          named := (c0, "c0") :: named
          pure s!"exact ⟨_, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}⟩"
        | "bridge" =>
          let c0 := childIdxs[0]!
          let some k0 := obsArg0 fTys[c0]! | throwError "no arg0 in {cName}"
          let some (si, mi, ei) := findBitTriple fTys k0 | throwError "no bit triple in {cName}"
          named := (c0, "c0") :: (si, "sb") :: (mi, "mb") :: (ei, "eb") :: named
          pure s!"have ⟨b, hb⟩ := bit_of_sub_mul sb mb eb; rw [hb] at c0; exact ⟨b, _, _, _, _, _, _, c0, by rw [hcs]; solve_call_sub, {pLogStr c0}⟩"
        | "dyn" =>
          if brIdxs.isEmpty then
            let some parse := fTys.findIdx? (fun t =>
                obsFnName t == some "Aggregation::aggr_parse_dynamic_link")
              | throwError "missing dynamic link parse in {cName}"
            named := (parse, "parsed") :: named
            pure s!"exact Or.inl ⟨_, _, _, _, _, _, _, _, _, parsed, by rw [hcs]; solve_call_sub, {pLogStr parse}⟩"
          else
            let b0 := brIdxs[0]!
            named := (b0, "br0") :: named
            pure s!"exact Or.inr ⟨_, _, _, _, _, _, _, _, br0, by rw [hcs]; solve_call_sub, {pLogStr b0}⟩"
        | "eval" =>
          let c0 := childIdxs[0]!; let c1 := childIdxs[1]!
          let some k0 := obsArg0 fTys[c0]! | throwError "no arg0 L in {cName}"
          let some k1 := obsArg0 fTys[c1]! | throwError "no arg0 R in {cName}"
          let some (si0, mi0, ei0) := findBitTriple fTys k0 | throwError "no bit triple L in {cName}"
          let some (si1, mi1, ei1) := findBitTriple fTys k1 | throwError "no bit triple R in {cName}"
          named := (c0, "c0") :: (c1, "c1") :: (si0, "sb0") :: (mi0, "mb0") :: (ei0, "eb0") ::
            (si1, "sb1") :: (mi1, "mb1") :: (ei1, "eb1") :: named
          pure s!"have ⟨lb, hlb⟩ := bit_of_sub_mul sb0 mb0 eb0; have ⟨rb, hrb⟩ := bit_of_sub_mul sb1 mb1 eb1; rw [hlb] at c0; rw [hrb] at c1; exact ⟨lb, rb, _, _, _, _, _, _, _, _, _, _, _, _, c0, c1, by rw [hcs]; solve_call_sub, {pLogStr c0}, by rw [hcs]; solve_call_sub, {pLogStr c1}⟩"
        | _ => throwError "bad kind"
        pure s!"    | {ctorShort} {mkPat fields.size named} => {body}\n"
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
        "ds1 ⊆ cs ∧ lg1 <:+: log"
      | "two_child" =>
        let (lkR, rkR) :=
          if shortName == "aggr_pair" || shortName == "aggr_pair_structural" then ("lk", "rk")
          else if shortName == "aggr_discharge_binding" then ("lk", "(.field 0)")
          else ("(.field 1)", "(.field 1)")
        "∃ (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        s!"ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [{lkR}, kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        s!"ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [{rkR}, kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log"
      | "one_child" =>
        "∃ (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [(.field 1), k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log"
      | "two_range" =>
        "∃ (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log"
      | "one_range" =>
        "∃ (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_range\" [k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log"
      | "bridge" =>
        "∃ (b : Bool) (k0 : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag b, k0, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log"
      | "dyn" =>
        "NoBridgeObserved s G cs log ∨ ∃ (sp bd ct : SourceValue F) (u0 v0 : Heap F) (o0 : SourceValue F) (ds0 : List (Call F)) (lg0 : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_verify_bridge_cert\" [sp, bd, ct, dv, da, vi, ai, ad] u0 o0 v0 ds0 lg0 ∧ " ++
        "ds0 ⊆ cs ∧ lg0 <:+: log"
      | "eval" =>
        "∃ (lb rb : Bool) (kL kR : SourceValue F) (uL vL : Heap F) (oL : SourceValue F) (dsL : List (Call F)) (lgL : List V6Entry) " ++
        "(uR vR : Heap F) (oR : SourceValue F) (dsR : List (Call F)) (lgR : List V6Entry), " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag lb, kL, dv, da, vi, ai, ad] uL oL vL dsL lgL ∧ " ++
        "ObsFnV6 s.world G \"Aggregation::aggr_child_check_env_digest\" [Refine.Aggr.FixedParent.tag rb, kR, dv, da, vi, ai, ad] uR oR vR dsR lgR ∧ " ++
        "dsL ⊆ cs ∧ lgL <:+: log ∧ dsR ⊆ cs ∧ lgR <:+: log"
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

/-! ## Section 2: Lifting All 19 Shape Controllers to `ObsFnV6` (`fuel = 64`) -/

/-- A recovered child slot from an `ObsFnV6 s.world G` parent execution, carrying `ChildG` with
query-log inclusion inside the parent's trace `log`. -/
def ChildSlotG (G : ByteOracleFn) (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words)
    (log : List V6Entry) : Type :=
  { sl : Bool × Digest32Words // ChildG G kb ap ad sl.1 sl.2 log }

/-- The expected list is fixed by the observed shape for codes 0 to 16.
The final two controllers select the bridge and evaluation roles internally. -/
def SlotLayout (s : Source F) (G : ByteOracleFn) (calls : List (Call F)) (slog : List V6Entry)
    (roles : List Bool) : Nat → Prop
  | 0 => roles = [false]
  | 1 | 12 => roles = [true]
  | 2 | 6 | 13 => roles = [false, false]
  | 3 | 7 => roles = [false, true]
  | 4 | 8 | 14 => roles = [true, false]
  | 5 | 9 | 11 | 15 | 16 => roles = [true, true]
  | 10 => roles = []
  | 17 => (roles = [] ∧ NoBridgeObserved s G calls slog) ∨ roles.length = 1
  | 18 => roles.length = 2
  | _ => False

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
    ∃ (blob : List UInt8) (shape : Nat),
      blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧ shape < 19 ∧
      Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
      ∃ dv da m calls slog, calls ⊆ cs ∧ slog <:+: log ∧
        RepAddr64 m (params blob).ixvmVkAddr dv ∧ RepAddr64 m (params blob).selfVkAddr da ∧
        (⟨Refine.Aggr.FixedEntry.name shape,
          Refine.Aggr.FixedEntry.args shape dv da blob (wordsV od), m⟩ : Call F) ∈ cs ∧
        ObsFnV6 s.world G (Refine.Aggr.FixedEntry.name shape)
          (Refine.Aggr.FixedEntry.args shape dv da blob (wordsV od)) m r t calls slog ∧
        ∃ slots : List (Bool × Digest32Words), slots.length ≤ 2 ∧
          SlotLayout s G calls slog (slots.map Prod.fst) shape ∧
          ∀ sl ∈ slots, ChildG G kb (params blob) ad sl.1 sl.2 log := by
  simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true] at hShapes
  obtain ⟨⟨⟨hEntry, hPair⟩, hBind⟩, hRange⟩ := hShapes
  obtain ⟨blob, hblen, hadEq, hvi, hai, shape, dv, da, m, calls, slog, hlt, hsub, hinf, vRep, aRep, member, hObs⟩ :=
    fixed_entry_observedGF hEntry hOb
  have had : ad = b2m16KeyDigest blob := wordsV_inj hAuth (b2m16KeyDigest_canon blob) hadEq
  subst had
  refine ⟨blob, shape, hblen, rfl, hlt, hvi, hai, dv, da, m, calls, slog,
    hsub, hinf, vRep, aRep, member, hObs, ?_⟩
  have code : Refine.Aggr.FixedDispatch.check s = true := by
    have checks := hChecks
    simp only [Refine.Aggr.FixedVerifier.programChecks, Refine.Aggr.FixedExecution.programChecks,
      Refine.Aggr.FixedPolicy.programChecks, Refine.Aggr.FixedBatch.sourceChecks,
      Bool.and_eq_true] at checks
    obtain ⟨⟨⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨code, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := checks
    exact code
  let ap := params blob
  have hArgs := hBound.mono hsub
  have hSamp' : SampleBoundG G 64 calls := hSamp.mono fun c hc => hsub hc
  have hStep : ∀ (rec : Bool) {key out : SourceValue F} {u v : Heap F}
      {ds : List (Call F)} {lg : List V6Entry},
      ObsFnV6 s.world G "Aggregation::aggr_child_check_env_digest"
        [Refine.Aggr.FixedParent.tag rec, key, dv, da,
          natV ap.verifyIdx, natV ap.aggrIdx, wordsV (b2m16KeyDigest blob)] u out v ds lg →
      ds ⊆ calls → lg <:+: slog →
      ∃ d, out = wordsV d ∧ WordsCanon d ∧ ChildG G kb ap (b2m16KeyDigest blob) rec d log := by
    intro rec key out u v ds lg hcall hds hlg
    obtain ⟨hdv, hda⟩ :=
      RefineG.FixedDispatch.fixed_keys_at_dispatchG code vRep aRep hObs hcall hds
    obtain ⟨d, hd, hcd, hcg⟩ := fixed_parent_observedGF_closed (ap := ap)
      hChecks hPolFree hChFree hShardFree hValid hTable hKlen hdv hda hvi hai hAuth (Nat.le_refl 64)
      rec hcall (hArgs.mono hds) (hSamp'.mono fun c hc => hds hc)
    exact ⟨d, hd, hcd, hcg.mono_log (hlg.trans hinf)⟩
  have hWrap : ∀ (rec : Bool),
      ObsFnV6 s.world G "Aggregation::aggr_wrap"
        [Refine.Aggr.FixedParent.tag rec, dv, da,
          natV ap.verifyIdx, natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od]
        m r t calls slog →
      ChildG G kb ap (b2m16KeyDigest blob) rec od log := by
    intro rec hrun
    have hcode := hPair
    simp only [Refine.Aggr.FixedPair.check, Bool.and_eq_true] at hcode
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, dispatch, compare, hds, hlg⟩ :=
      extract_aggr_wrap (lookup_of_match hcode.1.1.1) hrun
    obtain ⟨d, hd, hcd, hcg⟩ := hStep rec dispatch hds hlg
    have hcmp := drop_assert_digest hPair compare
    rw [hd] at hcmp
    have heq : d = od := proj8_wordsV hcd hOut (digest_proj hcmp).1
    rwa [heq] at hcg
  have hPairRun : ∀ (lb rb : Bool),
      (ObsFnV6 s.world G "Aggregation::aggr_pair"
          [Refine.Aggr.FixedParent.tag lb, Refine.Aggr.FixedParent.tag rb,
            dv, da, natV ap.verifyIdx,
            natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od] m r t calls slog ∨
       ObsFnV6 s.world G "Aggregation::aggr_pair_structural"
          [Refine.Aggr.FixedParent.tag lb, Refine.Aggr.FixedParent.tag rb,
            dv, da, natV ap.verifyIdx,
            natV ap.aggrIdx, wordsV (b2m16KeyDigest blob), wordsV od] m r t calls slog) →
      ∃ dL dR, ChildG G kb ap (b2m16KeyDigest blob) lb dL log ∧
        ChildG G kb ap (b2m16KeyDigest blob) rb dR log := by
    intro lb rb hrun
    have hcode := hPair
    simp only [Refine.Aggr.FixedPair.check, Bool.and_eq_true] at hcode
    rcases hrun with hP | hS
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, dLc, dRc, hsL, hlL, hsR, hlR⟩ :=
        extract_aggr_pair (lookup_of_match hcode.1.1.2) hP
      obtain ⟨dL, -, -, hL⟩ := hStep lb dLc hsL hlL
      obtain ⟨dR, -, -, hR⟩ := hStep rb dRc hsR hlR
      exact ⟨dL, dR, hL, hR⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, dLc, dRc, hsL, hlL, hsR, hlR⟩ :=
        extract_aggr_pair_structural (lookup_of_match hcode.1.2) hS
      obtain ⟨dL, -, -, hL⟩ := hStep lb dLc hsL hlL
      obtain ⟨dR, -, -, hR⟩ := hStep rb dRc hsR hlR
      exact ⟨dL, dR, hL, hR⟩
  have hRangeChild : ∀ {key : SourceValue F} {u v : Heap F} {res : SourceValue F}
      {ds : List (Call F)} {lg : List V6Entry},
      ObsFnV6 s.world G "Aggregation::aggr_child_range"
        [key, dv, da, natV ap.verifyIdx,
          natV ap.aggrIdx, wordsV (b2m16KeyDigest blob)] u res v ds lg →
      ds ⊆ calls → lg <:+: slog →
      ∃ d, ChildG G kb ap (b2m16KeyDigest blob) true d log := by
    intro key u v res ds lg hcr hds hlg
    have hrc := hRange
    simp only [Refine.Aggr.FixedRangeEntry.check, Bool.and_eq_true] at hrc
    obtain ⟨_, _, _, _, _, _, dc, hs0, hl0⟩ :=
      extract_aggr_child_range (lookup_of_match hrc.1.1.1.1.1.1.1.1) hcr
    obtain ⟨d, -, -, hcg⟩ := hStep true dc (List.Subset.trans hs0 hds) (hl0.trans hlg)
    exact ⟨d, hcg⟩
  have hcodeBind := hBind
  simp only [Refine.Aggr.FixedBinding.check, Bool.and_eq_true, decide_eq_true_eq] at hcodeBind
  have hcodeRange := hRange
  simp only [Refine.Aggr.FixedRangeEntry.check, Bool.and_eq_true] at hcodeRange
  interval_cases shape
  · exact ⟨[(false, od)], by simp, rfl,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hWrap false hObs⟩
  · exact ⟨[(true, od)], by simp, rfl,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hWrap true hObs⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false false (.inl hObs)
    exact ⟨[(false, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false true (.inl hObs)
    exact ⟨[(false, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true false (.inl hObs)
    exact ⟨[(true, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true true (.inl hObs)
    exact ⟨[(true, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false false (.inr hObs)
    exact ⟨[(false, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun false true (.inr hObs)
    exact ⟨[(false, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true false (.inr hObs)
    exact ⟨[(true, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨dL, dR, hL, hR⟩ := hPairRun true true (.inr hObs)
    exact ⟨[(true, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · exact ⟨[], by simp, rfl, fun _ h => nomatch h⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_range_join (lookup_of_match hcodeRange.1.1.1.1.1.2) hObs
    obtain ⟨dL, hL⟩ := hRangeChild cL hsL hlL
    obtain ⟨dR, hR⟩ := hRangeChild cR hsR hlR
    exact ⟨[(true, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, cL, hsL, hlL⟩ :=
      extract_aggr_range_root (lookup_of_match hcodeRange.1.1.1.1.2) hObs
    obtain ⟨dL, hL⟩ := hRangeChild cL hsL hlL
    exact ⟨[(true, dL)], by simp, rfl,
      fun sl hsl => by cases List.mem_singleton.mp hsl; exact hL⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_discharge_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.1) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep false cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep false cR hsR hlR
    exact ⟨[(false, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_discharge_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.1) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep false cR hsR hlR
    exact ⟨[(true, dL), (false, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_cross_binding (lookup_of_match hcodeBind.1.1.1.1.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep true cR hsR hlR
    exact ⟨[(true, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_catalog_join (lookup_of_match hcodeBind.1.1.1.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep true cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep true cR hsR hlR
    exact ⟨[(true, dL), (true, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩
  · rcases extract_aggr_dynamic_link hcodeBind.1.2 (lookup_of_match hcodeBind.1.1.1.1.2) hObs with
      absent | ⟨_, _, _, _, _, _, _, _, br0, hsB, hlB⟩
    · exact ⟨[], by simp, Or.inl ⟨rfl, absent⟩, fun _ h => nomatch h⟩
    · obtain ⟨b, _, _, _, _, _, _, c0, hs0, hl0⟩ :=
        extract_aggr_verify_bridge_cert (lookup_of_match hcodeBind.1.1.1.2) br0
      obtain ⟨d, -, -, hcg⟩ := hStep b c0 (List.Subset.trans hs0 hsB) (hl0.trans hlB)
      exact ⟨[(b, d)], by simp, Or.inr rfl,
        fun sl hsl => by cases List.mem_singleton.mp hsl; exact hcg⟩
  · obtain ⟨lb, rb, _, _, _, _, _, _, _, _, _, _, _, _, cL, cR, hsL, hlL, hsR, hlR⟩ :=
      extract_aggr_discharge_eval hcodeBind.1.2 (lookup_of_match hcodeBind.1.1.2) hObs
    obtain ⟨dL, -, -, hL⟩ := hStep lb cL hsL hlL
    obtain ⟨dR, -, -, hR⟩ := hStep rb cR hsR hlR
    exact ⟨[(lb, dL), (rb, dR)], by simp, rfl,
      fun sl hsl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
                       rcases hsl with rfl | rfl <;> assumption⟩

/-- info: 'Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG

end Oracle.FixedExecDischarge
