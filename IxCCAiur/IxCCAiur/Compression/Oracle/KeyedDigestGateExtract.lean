import IxCCAiur.Compression.Oracle.RelativizedAggrCore
import IxCCAiur.Compression.Oracle.RefG.CombineG
import IxCCAiur.Compression.Refine.Aggr.FixedVerifiedNode
import IxCCAiur.Compression.Oracle.V7.CompressWrapPureV7G
import IxCCAiur.Compression.Oracle.V7.StarkShrinkV7RefinesG

/-! # Tier-1 Gate Translation & Tier-2 `OracleGateExtract` (`Oracle.KeyedDigestGateExtract`)

Provides the two-tier bridge connecting concrete `keyedDigest` executions and the oracle-gated
aggregation program `kA^O` (`toOracleGateWorld MultiStarkSource.Aggregate.source`) to
`Oracle.RelativizedAggrCore.OracleGateExtract`:

1. **Tier 1 — Concrete `keyedDigest` ↔ Protocol `v6` oracle-gate equivalence:**
   - `obsFn_keyedDigest_to_obsFnV6`: lifts any concrete `ObsFn W` derivation into
     `ObsFnV6 W Cryptix.CertiFRI.P3.Encoding.keyedDigest` preserving a call sublist, `TraceConsistent`,
     and `AllV6BatchQueries`.
   - `v6_mmcs_keyedDigest_to_oracleGate`, `v6_leaf_keyedDigest_to_oracleGate`, and
     `v6_ch_sample8_keyedDigest_to_oracleGate`: for each of the three Protocol `v6` keyed-BLAKE3
     entry points (`Mmcs::mmcs_compress`, `Pcs::leaf_hash_at`, `Transcript::ch_sample8`), produces
     a hint-consistent `ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
     (OracleHintRel keyedDigest)` execution matching `V6OracleRel keyedDigest` and the exact
     singleton query log.
   - `obsFn_keyedDigest_to_oracleGate`: combines the program-level `ObsFnV6 W keyedDigest` lift
     with exact gate-body equivalence across all three Protocol `v6` oracle entry points.
   (Protocol `v7` 3-gate counterpart is implemented in Section 2b via `Oracle.V7.CompressWrapPureV7G`.)

2. **Tier 2 — `oracleGateExtract_kAO` discharging `OracleGateExtract`:**
   - `InCircuitRomHeuristic`: the minimal cryptographic/extraction contract replacing the three
     concrete in-circuit keyed-BLAKE3 calls of `kA` with `"oracle:*"` hint gates of
     `toOracleGateWorld MultiStarkSource.Aggregate.source` at `G := l.toFun default`.
   - `boundClaim_of_entryClaimOk`: discharges `BoundClaim idxA n ad od` unconditionally from
     `entryClaimOk idxA n = true` (zero heuristic).
   - `fieldArgsBounded_of_rom_retained`: discharges `FieldArgsBounded cs callBound` from a
     `WidthROM` bound (`≤ 2 ^ 39`) and `retainedOkB (FixedVerifiedNode.frequent cs) cert = true`.
   - `allowedBlobPins_of_allowBlob`: discharges `AllowedBlobPins kA kV k ad` from a canonical
     144-byte allowed blob and `B2M16` packed-digest collision escape.
   - `childSideConds_of_claimLengths`: discharges `OracleGatedChildSideConds` via
     `OracleGatedChildSideConds.ofLengths`.
   - `oracleGateExtract_kAO` (and `oracleGateExtract_kAO_of_traceSideConds`): constructs
     `Oracle.RelativizedAggrCore.OracleGateExtract R kA kV sysA sysV TA TV idxA` with `G := l.toFun default`,
     discharging log agreement, `BoundClaim`, `FieldArgsBounded`, `SampleBoundG`,
     `AllowedBlobPins`, and `OracleGatedChildSideConds`.

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`axiom`/`native_decide`/`bv_decide`/`@[implemented_by]`. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Oracle.KeyedDigestGateExtract

open Aiur (Value SourceValue Constant Heap projectValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open Oracle.ObsFnGBridge
open Oracle.RelativizedAggrCore
open Refine (Canon natV FieldArgsBounded callBound RepU64ListList RepNatList)
open Refine.Mmcs (RepDigestP LeafNative)
open Refine.Transcript (ChRep)
open Refine.Aggr (RepIface childDec ExternalCheck)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys)
open CompressWrapSpec (digestBytesToP3)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.KeyBounds (claimLenOk)
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.Aggr.Recursion (ByteNode Accepts)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPinned (twoKeyGood)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk entryClaimOk_iff_exists_pair)
open Ix.Cert.ProgramBridge (retainedOkB fieldArgsBounded_of_retainedOkB)
open Cryptix.CertiFRI.Oracle (Log)
open Cryptix.CertiFRI.Oracle.OracleComp (Outcome)
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3 (Digest DomainSep Goldilocks)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Cryptix.CertiFRI.P3.Encoding (keyedDigest)

open private Oracle.ObsFnGBridge.mkByteStream_complete
  Oracle.ObsFnGBridge.mmcsCompressGateBody_sound
  Oracle.ObsFnGBridge.leafHashAtGateBody_sound
  Oracle.ObsFnGBridge.forall₂_of_getElem
  Oracle.ObsFnGBridge.chSample8GateBody_sound
  Oracle.ObsFnGBridge.selectArm_byteStream_nil
  from IxCCAiur.Compression.Oracle.ObsFnGBridge

/-! ## Section 1: Tier-1 Concrete `keyedDigest` ↔ `v6` Oracle-Gate Equivalence -/

/-- Lift any concrete `ObsFn W` derivation into `ObsFnV6 W keyedDigest`, preserving a call sublist
and emitting a `keyedDigest`-consistent log restricted to `DomainSep.v6Batch`. -/
theorem obsFn_keyedDigest_to_obsFnV6 {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn W name args before result after calls) :
    ∃ (calls' : List (Call F)) (log : OracleTrace),
      calls'.Sublist calls ∧
      ObsFnV6 W keyedDigest name args before result after calls' log ∧
      TraceConsistent keyedDigest log ∧
      AllV6BatchQueries log := by
  obtain ⟨calls', log, hsub, hob⟩ := obsFn_to_obsFnG_v6_keyedDigest h
  exact ⟨calls', log, hsub, hob, obsFnG_v6_traceConsistent hob, obsFnG_v6_allV6Batch hob⟩

private theorem v6IsOracle_of_oracleGateBody {g : Function F} {body : Expr F}
    (hgb : v6OracleGateBody g = some body) : v6IsOracle g.name = true := by
  unfold v6OracleGateBody at hgb
  split at hgb
  · simp_all [v6IsOracle]
  · simp_all [v6IsOracle]
  · simp_all [v6IsOracle]
  · cases hgb

private theorem findFunction?_oracleGate (p : Program F) (name : String)
    (g : Function F) (body : Expr F)
    (hff : p.findFunction? name = some g)
    (htp : g.typeParams = [])
    (hgb : v6OracleGateBody g = some body) :
    (toOracleGateProgramWith v6OracleGateBody p).findFunction? name =
      some { g with body := body } := by
  let xf : Function F → Function F := fun f =>
    if v6IsOracle f.name && f.typeParams.isEmpty then
      match v6OracleGateBody f with
      | some b => { f with body := b }
      | none => f
    else f
  have hname : ∀ f : Function F, (xf f).name = f.name := fun f => by
    dsimp only [xf]
    split
    · cases v6OracleGateBody f <;> rfl
    · rfl
  change (p.functions.map xf).find? (fun f : Function F => f.name == name) =
    some { g with body := body }
  rw [List.find?_map]
  have hpred : ((fun f : Function F => f.name == name) ∘ xf) =
      (fun f : Function F => f.name == name) := by
    funext f
    simp only [Function.comp_def, hname]
  rw [hpred]
  change Option.map xf (p.findFunction? name) = some { g with body := body }
  rw [hff, Option.map_some]
  have hv : v6IsOracle g.name = true := v6IsOracle_of_oracleGateBody hgb
  dsimp only [xf]
  simp [hv, htp, hgb]

private theorem sourceFunction_params_of_find {p : Program F} {name : String} {g : Function F}
    {sf : SourceFunction F}
    (hplain : name.toList.head? ≠ some '$')
    (hff : p.findFunction? name = some g)
    (htp : g.typeParams = [])
    (hsf : p.sourceFunction? name = some sf) :
    g.params.map (fun x => (x.1, (x.2.subst []).toCore)) = sf.params := by
  unfold Program.sourceFunction? at hsf
  have hof : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hplain)
  have harg : arguments g.typeParams [] = .ok [] := by rw [htp]; rfl
  simp only [hof, Except.toOption, bind, Option.bind, hff, harg, pure, Option.some.injEq] at hsf
  exact congrArg SourceFunction.params hsf

/-- Helper: `ObsFnWithHints` at a `v6IsOracle` gate body with `args` matching the gate parameters
wraps into a full `ObsFnWithHints (toOracleGateWorld s) (OracleHintRel G)` call. -/
private theorem obsFnWithHints_v6_oracle_call {s : Source F} {G : ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {body : Expr F} {params : List (String × Ty)}
    (hno : v6IsOracle name = true)
    (hfn : ∃ g, s.program.findFunction? name = some g ∧ g.typeParams = [] ∧
      g.params = params ∧ v6OracleGateBody g = some body)
    (hplain : name.toList.head? ≠ some '$')
    (hty : params.map (fun p => (p.2.subst []).toCore) = args.map Value.type)
    (hwf : ∀ x ∈ args, wellFormed s.program.enum? x = true)
    (heval : ObsExprWithHints (toOracleGateWorld s) (OracleHintRel G)
      [] ((params.map Prod.fst).zip args) body before result after []) :
    ObsFnWithHints (toOracleGateWorld s) (OracleHintRel G) name args before result after [] := by
  obtain ⟨g, hff, htp, hp, hgb⟩ := hfn
  have hof : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
    simpa [Instance.symbol] using Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => hplain)
  have hsf := findFunction?_oracleGate s.program name g body hff htp hgb
  have harg : arguments g.typeParams [] = .ok [] := by rw [htp]; rfl
  have hsrc : (toOracleGateProgramWith v6OracleGateBody s.program).sourceFunction? name =
      some { types := [],
             params := params.map fun (n, t) => (n, (t.subst []).toCore),
             body := body } := by
    unfold Program.sourceFunction?
    simp only [hof, Except.toOption, bind, Option.bind, hsf, harg, hp, pure]
  have hallwf : (args.map (wellFormed s.program.enum?)).all id = true := by
    simp only [List.all_eq_true, List.mem_map, id_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact hwf x hx
  have hprep : (toOracleGateWorld s).prepare name args =
      .ok ([], (params.map Prod.fst).zip args, body) := by
    unfold toOracleGateWorld toOracleGateWorldWith
    simp only [hno, ↓reduceIte, sourceWorld, hsrc, SourceFunction.prepare,
      List.map_map, Function.comp_def, hty, true_and, hallwf]
  exact .intro hprep heval

private theorem loadValue_type_eq {h : Heap F} {p v : SourceValue F}
    (hl : Aiur.loadValue h p = .ok v) : p.type = .ptr v.type ∧ ∃ a, p = .ptr v.type a := by
  cases p with
  | ptr target addr =>
    cases hh : h[addr]? with
    | none => simp [Aiur.loadValue, hh] at hl
    | some val =>
      simp only [Aiur.loadValue, hh, bind, Except.bind] at hl
      by_cases ht : val.type = target
      · simp only [ht, ne_eq, not_true_eq_false, ↓reduceIte, pure, Except.pure,
          Except.ok.injEq] at hl
        subst hl
        exact ⟨by simp [Value.type, ht], addr, by rw [ht]⟩
      · simp [ht] at hl
  | _ => simp [Aiur.loadValue] at hl

private theorem digestV_type (d : DigestBytes) :
    (Refine.digestV d).type = .tuple (List.replicate 4 (.tuple (List.replicate 8 .field))) := by
  simp [Refine.digestV, Refine.u64V, Value.type]

/-- Tier-1 `v6` gate 1 (`Mmcs::mmcs_compress`): for any concrete represented digests `(a, b)`,
`toOracleGateWorld MultiStarkSource.Aggregate.source` executes the hint gate at `G = keyedDigest`
with exact `V6OracleRel keyedDigest` output and singleton query trace. -/
theorem v6_mmcs_keyedDigest_to_oracleGate
    {before : Heap F} {a b : DigestBytes} {ap bp : SourceValue F}
    (ha : RepDigestP before a ap) (hb : RepDigestP before b bp) :
    ∃ result after log,
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel keyedDigest) "Mmcs::mmcs_compress" [ap, bp] before result after [] ∧
      V6OracleRel keyedDigest "Mmcs::mmcs_compress" [ap, bp] before result after log ∧
      TraceConsistent keyedDigest log ∧
      log = [(DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b),
              keyedDigest (DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)))] := by
  obtain ⟨_, _, hm⟩ := aggregate_hasV6OracleGates
  obtain ⟨g, hff, htp, hgb⟩ := hm
  have hfn : g.name = "Mmcs::mmcs_compress" :=
    beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Mmcs::mmcs_compress") hff)
  have hps := sourceFunction_params_of_find (by decide) hff htp
    MultiStarkSource.Aggregate.Mmcs.mmcs_compress.lookup
  cases hp : g.params with
  | nil => simp [v6OracleGateBody, hfn, hp] at hgb
  | cons p1 r1 =>
    cases r1 with
    | nil => simp [v6OracleGateBody, hfn, hp] at hgb
    | cons p2 r2 =>
      cases r2 with
      | cons _ _ => simp [v6OracleGateBody, hfn, hp] at hgb
      | nil =>
        have hne : p1.1 ≠ p2.1 := by
          unfold v6OracleGateBody at hgb
          rw [hfn, hp] at hgb
          simp only [Option.isSome_iff_exists] at hgb
          by_cases he : p1.1 = p2.1
          · simp [he] at hgb
          · exact he
        have hgb' : v6OracleGateBody g = some (mmcsCompressGateBody p1.1 p2.1) := by
          unfold v6OracleGateBody
          rw [hfn, hp]
          simp [hne]
        set d := v6MerkleCompressG keyedDigest a b
        have hkey : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] [(p1.1, ap), (p2.1, bp)]
            (.tuple [.var p1.1, .var p2.1]) before (.tuple [ap, bp]) before [] :=
          .tuple (.cons (.var (by simp))
            (.cons (.var (by simp [beq_false_of_ne hne])) .nil))
        have hok : OracleHintRel keyedDigest before (oracleChannel "Mmcs::mmcs_compress")
            (.tuple [ap, bp]) (digestConst d) := by
          intro a' b' ap' bp' hargs ha' hb'
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
          obtain ⟨rfl, rfl⟩ := hargs
          rw [repDigestP_inj ha' ha, repDigestP_inj hb' hb]
        have hev : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] [(p1.1, ap), (p2.1, bp)]
            (mmcsCompressGateBody p1.1 p2.1) before
            (.ptr (digestConst d).toValue.type before.length)
            (before ++ [(digestConst d).toValue]) [] :=
          .store (.hint hkey (by
            have ht := hasType_digestConst MultiStarkSource.Aggregate.source.program.enum? d
            simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, digestTy, Ty.subst] using ht) hok)
        obtain ⟨log, hrel⟩ := Oracle.ObsFnGBridge.mmcsCompressGateBody_sound (G := keyedDigest)
          (apName := p1.1) (bpName := p2.1) (bne_iff_ne.mpr hne) (args := [ap, bp]) hev
        obtain ⟨-, hlog⟩ := hrel.2.2.2.2 a b ap bp rfl ha hb
        obtain ⟨htA, _, hapEq⟩ := loadValue_type_eq ha.1
        obtain ⟨htB, _, hbpEq⟩ := loadValue_type_eq hb.1
        rw [digestV_type] at htA htB
        have hpt : g.params.map (fun p => (p.2.subst []).toCore) =
            MultiStarkSource.Aggregate.Mmcs.mmcs_compress.params.map
              (fun p => (p.2.subst []).toCore) := by
          simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hps
        have hsfTypes : MultiStarkSource.Aggregate.Mmcs.mmcs_compress.params.map
              (fun p => (p.2.subst []).toCore) = [ap.type, bp.type] := by
          rw [htA, htB]
          simp [MultiStarkSource.Aggregate.Mmcs.mmcs_compress, Ty.toCore]
        have hty : g.params.map (fun p => (p.2.subst []).toCore) = [ap, bp].map Value.type := by
          rw [hpt, hsfTypes]; rfl
        have hobs := obsFnWithHints_v6_oracle_call (s := MultiStarkSource.Aggregate.source)
          (G := keyedDigest) v6IsOracle_mmcs_compress
          ⟨g, hff, htp, rfl, hgb'⟩ (by decide) hty
          (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [hapEq]; simp [wellFormed]
            · rcases List.mem_cons.mp hx with rfl | hx
              · rw [hbpEq]; simp [wellFormed]
              · cases hx)
          (by rw [hp]; exact hev)
        exact ⟨.ptr (digestConst d).toValue.type before.length,
          before ++ [(digestConst d).toValue], log, hobs, hrel,
          v6OracleRel_traceConsistent hrel, hlog⟩

/-- Tier-1 `v6` gate 2 (`Pcs::leaf_hash_at`): for any concrete represented leaf rows and `lhs`,
`toOracleGateWorld MultiStarkSource.Aggregate.source` executes the hint gate at `G = keyedDigest`
with exact `V6OracleRel keyedDigest` output and singleton query trace. -/
theorem v6_leaf_keyedDigest_to_oracleGate
    {before : Heap F} {q : U64ListList} {lhs : NatList} {t : Nat}
    {rp lp : SourceValue F}
    (hq : RepU64ListList before q rp) (hl : RepNatList before lhs lp)
    (ht : Canon t) (hn : LeafNative q)
    (hok : (leafHashAtG keyedDigest q lhs t).ok = 1) :
    ∃ result after log,
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel keyedDigest) "Pcs::leaf_hash_at" [rp, lp, natV t] before result after [] ∧
      V6OracleRel keyedDigest "Pcs::leaf_hash_at" [rp, lp, natV t] before result after log ∧
      TraceConsistent keyedDigest log ∧
      log = (leafHashAtGWithLog keyedDigest q lhs t).2 := by
  obtain ⟨_, hlG, _⟩ := aggregate_hasV6OracleGates
  obtain ⟨g, hff, htp, hgb⟩ := hlG
  have hfn : g.name = "Pcs::leaf_hash_at" :=
    beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Pcs::leaf_hash_at") hff)
  have hps := sourceFunction_params_of_find (by decide) hff htp
    MultiStarkSource.Aggregate.Pcs.leaf_hash_at.lookup
  cases hp : g.params with
  | nil => simp [v6OracleGateBody, hfn, hp] at hgb
  | cons p1 r1 =>
    cases r1 with
    | nil => simp [v6OracleGateBody, hfn, hp] at hgb
    | cons p2 r2 =>
      cases r2 with
      | nil => simp [v6OracleGateBody, hfn, hp] at hgb
      | cons p3 r3 =>
        cases r3 with
        | cons _ _ => simp [v6OracleGateBody, hfn, hp] at hgb
        | nil =>
          have hne : p1.1 ≠ p2.1 ∧ p1.1 ≠ p3.1 ∧ p2.1 ≠ p3.1 := by
            unfold v6OracleGateBody at hgb
            rw [hfn, hp] at hgb
            by_cases h12 : p1.1 = p2.1
            · simp [h12] at hgb
            · by_cases h13 : p1.1 = p3.1
              · simp [h13] at hgb
              · by_cases h23 : p2.1 = p3.1
                · simp [h23] at hgb
                · exact ⟨h12, h13, h23⟩
          have hgb' : v6OracleGateBody g = some (leafHashAtGateBody p1.1 p2.1 p3.1) := by
            unfold v6OracleGateBody
            rw [hfn, hp]
            simp [hne.1, hne.2.1, hne.2.2]
          set d := (leafHashAtG keyedDigest q lhs t).digest
          have hkey : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
              (OracleHintRel keyedDigest) [] [(p1.1, rp), (p2.1, lp), (p3.1, natV t)]
              (.tuple [.var p1.1, .var p2.1, .var p3.1]) before
              (.tuple [rp, lp, natV t]) before [] :=
            .tuple (.cons (.var (by simp))
              (.cons (.var (by simp [beq_false_of_ne hne.1]))
              (.cons (.var (by simp [beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2])) .nil)))
          have hokH : OracleHintRel keyedDigest before (oracleChannel "Pcs::leaf_hash_at")
              (.tuple [rp, lp, natV t]) (digestConst d) := by
            intro q' lhs' t' rp' lp' hargs hq' hl' ht' _
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
            obtain ⟨rfl, rfl, htv⟩ := hargs
            rw [repU64ListList_inj hq' hq, repNatList_inj hl' hl,
              Refine.natCast_inj ht' ht (Value.field.inj htv.symm)]
            exact ⟨hok, rfl⟩
          have hev : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
              (OracleHintRel keyedDigest) [] [(p1.1, rp), (p2.1, lp), (p3.1, natV t)]
              (leafHashAtGateBody p1.1 p2.1 p3.1) before
              (.ptr (digestConst d).toValue.type before.length)
              (before ++ [(digestConst d).toValue]) [] :=
            .store (.hint hkey (by
              have ht := hasType_digestConst MultiStarkSource.Aggregate.source.program.enum? d
              simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, digestTy, Ty.subst] using ht) hokH)
          obtain ⟨log, hrel⟩ := Oracle.ObsFnGBridge.leafHashAtGateBody_sound (G := keyedDigest)
            (rName := p1.1) (lName := p2.1) (tName := p3.1)
            (by simp [bne_iff_ne, hne.1, hne.2.1, hne.2.2]) (args := [rp, lp, natV t]) hev
          obtain ⟨-, -, hlog⟩ := hrel.2.2.2.2 q lhs t rp lp rfl hq hl ht hn
          have repListPtr : ∀ {α : Type} {en : String} {R : Heap F → α → SourceValue F → Prop}
              {h : Heap F} {xs : List α} {p : SourceValue F},
              Aiur.Library.List.RepList en R h xs p → ∃ a, p = .ptr (.enum en) a := by
            intro α en R h xs p hr
            cases hr <;> exact ⟨_, rfl⟩
          have hrP : ∃ a, rp = .ptr (.enum Refine.u64ListNodeEnum) a := repListPtr hq
          have hlP : ∃ a, lp = .ptr (.enum Refine.fieldNodeEnum) a := repListPtr hl
          obtain ⟨ar, rfl⟩ := hrP
          obtain ⟨al, rfl⟩ := hlP
          have hpt : g.params.map (fun p => (p.2.subst []).toCore) =
              MultiStarkSource.Aggregate.Pcs.leaf_hash_at.params.map
                (fun p => (p.2.subst []).toCore) := by
            simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hps
          have hty : g.params.map (fun p => (p.2.subst []).toCore) =
              [.ptr (.enum Refine.u64ListNodeEnum) ar,
               .ptr (.enum Refine.fieldNodeEnum) al, natV t].map Value.type := by
            rw [hpt]
            simp only [MultiStarkSource.Aggregate.Pcs.leaf_hash_at, natV, Value.type,
              List.map_cons, List.map_nil, Ty.subst, Ty.toCore,
              Refine.u64ListNodeEnum, Refine.fieldNodeEnum, Aiur.Library.List.nodeEnumName]
          have hobs := obsFnWithHints_v6_oracle_call (s := MultiStarkSource.Aggregate.source)
            (G := keyedDigest) v6IsOracle_leaf_hash_at
            ⟨g, hff, htp, rfl, hgb'⟩ (by decide) hty
            (by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · simp [wellFormed]
              · rcases List.mem_cons.mp hx with rfl | hx
                · simp [wellFormed]
                · rcases List.mem_cons.mp hx with rfl | hx
                  · simp [natV, wellFormed]
                  · cases hx)
            (by rw [hp]; exact hev)
          exact ⟨.ptr (digestConst d).toValue.type before.length,
            before ++ [(digestConst d).toValue], log, hobs, hrel,
            v6OracleRel_traceConsistent hrel, hlog⟩

/-- Tier-1 `v6` gate 3 (`Transcript::ch_sample8`): for any represented empty-output challenger
state, `toOracleGateWorld MultiStarkSource.Aggregate.source` executes the hint gate at
`G = keyedDigest` with exact `V6OracleRel keyedDigest` output and singleton query trace. -/
theorem v6_ch_sample8_keyedDigest_to_oracleGate
    {before : Heap F} {li : List UInt8} {ip op : SourceValue F}
    (hlen : li.length < 2 ^ 64)
    (hi : MultiStarkSource.Aggregate.Leaf.Stream before li ip)
    (ho : MultiStarkSource.Aggregate.Leaf.Stream before [] op) :
    ∃ result after log,
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel keyedDigest) "Transcript::ch_sample8" [ip, op] before result after [] ∧
      V6OracleRel keyedDigest "Transcript::ch_sample8" [ip, op] before result after log ∧
      TraceConsistent keyedDigest log ∧
      log = [(DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩,
              keyedDigest (DomainSep.v6Batch.transcriptInput ⟨li.toArray⟩))] := by
  obtain ⟨hcG, _, _⟩ := aggregate_hasV6OracleGates
  obtain ⟨g, hff, htp, hgb⟩ := hcG
  have hfn : g.name = "Transcript::ch_sample8" :=
    beq_iff_eq.mp (List.find?_some (p := fun f : Function F => f.name == "Transcript::ch_sample8") hff)
  have hps := sourceFunction_params_of_find (by decide) hff htp
    MultiStarkSource.Aggregate.Transcript.ch_sample8.lookup
  cases hp : g.params with
  | nil => simp [v6OracleGateBody, hfn, hp] at hgb
  | cons p1 r1 =>
    cases r1 with
    | nil => simp [v6OracleGateBody, hfn, hp] at hgb
    | cons p2 r2 =>
      cases r2 with
      | cons _ _ => simp [v6OracleGateBody, hfn, hp] at hgb
      | nil =>
        have hcond : p1.1 ≠ p2.1 ∧ isPlainName p1.1 = true ∧ isPlainName p2.1 = true := by
          unfold v6OracleGateBody at hgb
          rw [hfn, hp] at hgb
          by_cases h1 : p1.1 = p2.1
          · simp [h1] at hgb
          · by_cases h2 : isPlainName p1.1 = true
            · by_cases h3 : isPlainName p2.1 = true
              · exact ⟨h1, h2, h3⟩
              · simp [h2, h3] at hgb
            · simp [h2] at hgb
        have hgb' : v6OracleGateBody g = some (chSample8GateBody p1.1 p2.1) := by
          unfold v6OracleGateBody
          rw [hfn, hp]
          simp [hcond.1, hcond.2.1, hcond.2.2]
        let st : ChallengerState := { input := WireBridge.ofBytes li, output := .nil }
        have hch : ChRep before st ip op :=
          ⟨⟨li, rfl, hi⟩, ⟨[], rfl, ho⟩, by simpa [st, WireBridge.byteListLen_ofBytes] using hlen⟩
        have hcellLd : Aiur.loadValue before op =
            .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) := by
          cases ho with | nil hcell => exact IxVM.Refinement.Ingress.load_cell hcell
        set D := digestBytesList (v6TranscriptBatchHashG keyedDigest st.input)
        have hDl : D.length = 32 := digestBytesList_length _
        set locals := [("$d", (bytesConst D).toValue), (p1.1, ip), (p2.1, op)]
        have hidx : ∀ (i : Nat) (hi32 : i < 32) (mh : Heap F),
            ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
              (OracleHintRel keyedDigest) [] locals
              (.index (.var "$d") i) mh
              (MultiStarkSource.Aggregate.Leaf.byteV (D[i]'(hDl ▸ hi32))) mh [] := by
          intro i hi32 mh
          refine .index (.var rfl) ?_
          simp only [bytesConst_toValue, projectValue, List.getElem?_map,
            List.getElem?_eq_getElem (hDl ▸ hi32), Option.map_some, pure, Except.pure]
        have hfwdF : List.Forall₂ (fun e b => ∀ mh,
            ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
              (OracleHintRel keyedDigest) [] locals e mh
              (MultiStarkSource.Aggregate.Leaf.byteV b) mh [])
            ((List.range 32).map fun i => Expr.index (.var "$d") i) D := by
          refine Oracle.ObsFnGBridge.forall₂_of_getElem (by simp [hDl]) (fun i hi1 hi2 => ?_)
          simp only [List.length_map, List.length_range] at hi1
          simp only [List.getElem_map, List.getElem_range]
          exact hidx i hi1
        obtain ⟨rfwd, hfwd, evfwd, -, -⟩ := Oracle.ObsFnGBridge.mkByteStream_complete hfwdF before
        set remList := D.reverse.drop 8
        have hremLen : remList.length = 24 := by simp [remList, hDl]
        have hremF : List.Forall₂ (fun e b => ∀ mh,
            ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
              (OracleHintRel keyedDigest) [] locals e mh
              (MultiStarkSource.Aggregate.Leaf.byteV b) mh [])
            ((List.range 24).map fun i => Expr.index (.var "$d") (23 - i)) remList := by
          refine Oracle.ObsFnGBridge.forall₂_of_getElem (by simp [hremLen]) (fun i hi1 hi2 => ?_)
          simp only [List.length_map, List.length_range] at hi1
          simp only [List.getElem_map, List.getElem_range]
          have heqB : remList[i]'hi2 = D[23 - i]'(by omega) := by
            simp only [remList, List.getElem_drop, List.getElem_reverse]
            congr 1; omega
          rw [heqB]
          exact hidx (23 - i) (by omega)
        obtain ⟨rrem, hrem, evrem, -, -⟩ := Oracle.ObsFnGBridge.mkByteStream_complete hremF hfwd
        have evWord : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] locals
            (.array [.index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29,
              .index (.var "$d") 28, .index (.var "$d") 27, .index (.var "$d") 26,
              .index (.var "$d") 25, .index (.var "$d") 24])
            before (.tuple [
              MultiStarkSource.Aggregate.Leaf.byteV (D[31]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[30]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[29]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[28]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[27]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[26]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[25]'(by omega)),
              MultiStarkSource.Aggregate.Leaf.byteV (D[24]'(by omega))]) before [] :=
          .array (.cons (hidx 31 (by omega) _) (.cons (hidx 30 (by omega) _)
            (.cons (hidx 29 (by omega) _) (.cons (hidx 28 (by omega) _)
            (.cons (hidx 27 (by omega) _) (.cons (hidx 26 (by omega) _)
            (.cons (hidx 25 (by omega) _) (.cons (hidx 24 (by omega) _) .nil))))))))
        have evTuple : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] locals
            (.tuple [
              .array [.index (.var "$d") 31, .index (.var "$d") 30, .index (.var "$d") 29,
                .index (.var "$d") 28, .index (.var "$d") 27, .index (.var "$d") 26,
                .index (.var "$d") 25, .index (.var "$d") 24],
              mkByteStreamExpr ((List.range 32).map fun i => .index (.var "$d") i),
              mkByteStreamExpr ((List.range 24).map fun i => .index (.var "$d") (23 - i))])
            before _ hrem [] :=
          .tuple (.cons evWord (.cons evfwd (.cons evrem .nil)))
        have htyped : (toOracleGateWorld MultiStarkSource.Aggregate.source).typed
            ((Ty.array .field 32).subst []).toCore (bytesConst D) = true := by
          have ht := hasType_bytesConst MultiStarkSource.Aggregate.source.program.enum? D
          rw [hDl] at ht
          simpa only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld, Ty.subst] using ht
        have hokH : OracleHintRel keyedDigest before (oracleChannel "Transcript::ch_sample8")
            (.tuple [ip, op]) (bytesConst D) := by
          intro st' ip' op' hargs hch'
          simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hargs
          obtain ⟨rfl, rfl⟩ := hargs
          rw [chRep_inj hch' hch]
        have hkey : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] [(p1.1, ip), (p2.1, op)]
            (.tuple [.var p1.1, .var p2.1]) before (.tuple [ip, op]) before [] :=
          .tuple (.cons (.var (by simp))
            (.cons (.var (by simp [beq_false_of_ne hcond.1])) .nil))
        have hev : ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
            (OracleHintRel keyedDigest) [] [(p1.1, ip), (p2.1, op)]
            (chSample8GateBody p1.1 p2.1) before _ hrem [] :=
          .matchValue (.load (.var (by simp [beq_false_of_ne hcond.1])) hcellLd)
            (Oracle.ObsFnGBridge.selectArm_byteStream_nil _ _ _ _)
            (.letValue (bindings := [("$d", (bytesConst D).toValue)])
              (.hint hkey htyped hokH)
              (by simp only [toOracleGateWorld, toOracleGateWorldWith, sourceWorld,
                World.matchPattern, matchPatternWith, pure, Except.pure]) evTuple)
        obtain ⟨log, hrel⟩ := Oracle.ObsFnGBridge.chSample8GateBody_sound (G := keyedDigest)
          (inName := p1.1) (outName := p2.1)
          (by simp [bne_iff_ne, hcond.1, hcond.2.1, hcond.2.2]) (args := [ip, op]) hev
        obtain ⟨-, hlog⟩ := hrel.2.2.2.2 st ip op rfl hch
        have hiP : ∃ a, ip = .ptr (.enum IxVM.Refinement.byteStreamEnum) a := by
          cases hi <;> exact ⟨_, rfl⟩
        have hoP : ∃ a, op = .ptr (.enum IxVM.Refinement.byteStreamEnum) a := by
          cases ho
          exact ⟨_, rfl⟩
        obtain ⟨ai, rfl⟩ := hiP
        obtain ⟨ao, rfl⟩ := hoP
        have hpt : g.params.map (fun p => (p.2.subst []).toCore) =
            MultiStarkSource.Aggregate.Transcript.ch_sample8.params.map
              (fun p => (p.2.subst []).toCore) := by
          simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) hps
        have hty : g.params.map (fun p => (p.2.subst []).toCore) =
            ([.ptr (.enum IxVM.Refinement.byteStreamEnum) ai,
              .ptr (.enum IxVM.Refinement.byteStreamEnum) ao] : List (SourceValue F)).map Value.type := by
          rw [hpt]
          simp only [MultiStarkSource.Aggregate.Transcript.ch_sample8, Value.type,
            List.map_cons, List.map_nil, Ty.subst, Ty.toCore,
            IxVM.Refinement.byteStreamEnum, List.cons.injEq, Aiur.Ty.ptr.injEq,
            Aiur.Ty.enum.injEq, and_true]
          exact ⟨by decide +kernel, by decide +kernel⟩
        have hobs := obsFnWithHints_v6_oracle_call (s := MultiStarkSource.Aggregate.source)
          (G := keyedDigest) v6IsOracle_ch_sample8
          ⟨g, hff, htp, rfl, hgb'⟩ (by decide) hty
          (by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp [wellFormed]
            · rcases List.mem_cons.mp hx with rfl | hx
              · simp [wellFormed]
              · cases hx)
          (by rw [hp]; exact hev)
        have hvalid : validBlake3Input (WireBridge.ofBytes li) = true :=
          (validBlake3Input_eq_true_iff _).mpr
            ⟨Refine.Transcript.validBytes_ofBytes li,
             by rw [WireBridge.byteListLen_ofBytes]; omega⟩
        have hba : CompressWrapSpec.byteListToByteArray (WireBridge.ofBytes li) = ⟨li.toArray⟩ := by
          simp only [CompressWrapSpec.byteListToByteArray, Refine.Transcript.toUInt8List_ofBytes]
        rw [show (chSample8GWithLog keyedDigest st).2 =
            (v6TranscriptBatchHashGWithLog keyedDigest (WireBridge.ofBytes li)).2 from rfl,
          v6TranscriptBatchHashGWithLog_snd_of_valid keyedDigest hvalid, hba] at hlog
        exact ⟨_, _, log, hobs, hrel, v6OracleRel_traceConsistent hrel, hlog⟩

/-- **Tier-1 unified theorem (`obsFn_keyedDigest_to_oracleGate`):**
1. Every concrete `ObsFn W` derivation lifts to `ObsFnV6 W keyedDigest` preserving a call sublist,
   `TraceConsistent keyedDigest`, and `AllV6BatchQueries`.
2. Every one of the three Protocol `v6` oracle entry points (`Mmcs::mmcs_compress`,
   `Pcs::leaf_hash_at`, `Transcript::ch_sample8`) has a hint-consistent execution in
   `toOracleGateWorld MultiStarkSource.Aggregate.source` realizing `V6OracleRel keyedDigest` with
   the exact singleton query trace.
3. Conversely, every hint-consistent execution of `toOracleGateWorld MultiStarkSource.Aggregate.source`
   at `G = keyedDigest` lifts back to `ObsFnV6 W keyedDigest` preserving a call sublist. -/
theorem obsFn_keyedDigest_to_oracleGate :
    (∀ {name : String} {args : List (SourceValue F)} {before after : Heap F}
       {result : SourceValue F} {calls : List (Call F)},
      ObsFn W name args before result after calls →
      ∃ (calls' : List (Call F)) (log : OracleTrace),
        calls'.Sublist calls ∧
        ObsFnV6 W keyedDigest name args before result after calls' log ∧
        TraceConsistent keyedDigest log ∧
        AllV6BatchQueries log) ∧
    (∀ {before : Heap F} {a b : DigestBytes} {ap bp : SourceValue F},
      RepDigestP before a ap → RepDigestP before b bp →
      ∃ result after log,
        ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
          (OracleHintRel keyedDigest) "Mmcs::mmcs_compress" [ap, bp] before result after [] ∧
        V6OracleRel keyedDigest "Mmcs::mmcs_compress" [ap, bp] before result after log) ∧
    (∀ {before : Heap F} {q : U64ListList} {lhs : NatList} {t : Nat} {rp lp : SourceValue F},
      RepU64ListList before q rp → RepNatList before lhs lp → Canon t → LeafNative q →
      (leafHashAtG keyedDigest q lhs t).ok = 1 →
      ∃ result after log,
        ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
          (OracleHintRel keyedDigest) "Pcs::leaf_hash_at" [rp, lp, natV t] before result after [] ∧
        V6OracleRel keyedDigest "Pcs::leaf_hash_at" [rp, lp, natV t] before result after log) ∧
    (∀ {before : Heap F} {li : List UInt8} {ip op : SourceValue F},
      li.length < 2 ^ 64 →
      MultiStarkSource.Aggregate.Leaf.Stream before li ip →
      MultiStarkSource.Aggregate.Leaf.Stream before [] op →
      ∃ result after log,
        ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
          (OracleHintRel keyedDigest) "Transcript::ch_sample8" [ip, op] before result after [] ∧
        V6OracleRel keyedDigest "Transcript::ch_sample8" [ip, op] before result after log) ∧
    (∀ {name : String} {args : List (SourceValue F)} {before after : Heap F}
       {result : SourceValue F} {calls : List (Call F)},
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel keyedDigest) name args before result after calls →
      ∃ (calls' : List (Call F)) (log : OracleTrace),
        calls'.Sublist calls ∧
        ObsFnV6 W keyedDigest name args before result after calls' log) :=
  ⟨fun h => obsFn_keyedDigest_to_obsFnV6 h,
   fun ha hb => let ⟨r, h', l, ho, hrel, _, _⟩ := v6_mmcs_keyedDigest_to_oracleGate ha hb
     ⟨r, h', l, ho, hrel⟩,
   fun hq hl ht hn hok => let ⟨r, h', l, ho, hrel, _, _⟩ :=
     v6_leaf_keyedDigest_to_oracleGate hq hl ht hn hok; ⟨r, h', l, ho, hrel⟩,
   fun hlen hi ho => let ⟨r, h', l, ho', hrel, _, _⟩ :=
     v6_ch_sample8_keyedDigest_to_oracleGate hlen hi ho; ⟨r, h', l, ho', hrel⟩,
   fun h => obsFnWithHints_oracleGateWorld_to_obsFnG_v6 aggregate_hasV6OracleGates h⟩

/-! ## Section 2: Tier-2 Minimal `InCircuitRomHeuristic` & `oracleGateExtract_kAO` -/

/-- Unconditionally extract `BoundClaim idxA n ad od` from `Accepts (templateVerifier ...)` and
`entryClaimOk idxA n = true` on an aggregation-family node (`n.1 = setupVkA kA k`). -/
theorem boundClaim_of_entryClaimOk {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n)
    (hvk : n.1 = setupVkA kA k)
    (hentry : entryClaimOk idxA n = true) :
    ∃ (ad od : Digest32Words), BoundClaim idxA n ad od := by
  have hAcc0 : Accepts (Ix.Cert.Aggr.FixedCheckM.twoKeyVerifierWeakM
      (aiurProfile kA) (aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l n := by
    obtain ⟨G, hG, hv⟩ := hAcc
    simp only [templateVerifier, Ix.Cert.Aggr.Recursion.RomVerifier.gate, Bool.and_eq_true] at hv
    exact ⟨G, hG, hv.1⟩
  have hA : Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n := by
    unfold Ix.Cert.Aggr.RecursionIx.IsAggrNode Ix.Cert.Aggr.RecursionPinned.familyIdx
    simp [show ∃ d, n.1 = encodeKey (keyWith kA d) from ⟨k.1, hvk⟩]
  have hgate := (Ix.Cert.Aggr.EntryGatedWeak.twoKeyWeak_accepted_implies_familyGateWeak hAcc0).1 hA
  obtain ⟨-, ⟨G, hvw⟩, -⟩ := Ix.Cert.Aggr.MultiStarkAggrPcd.familyGateWeak_eq_true_iff.mp hgate
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc', -, hb, -, -, hcl, -, -⟩ :=
    Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hvw
  have hpb : Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf n.2.2 = pb := by
    simp [Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf, hb]
  obtain ⟨a, b, hpairs⟩ := entryClaimOk_iff_exists_pair.mp hentry
  rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl] at hpairs
  cases hex : expected.toList with
  | nil => simp [hex] at hpairs
  | cons c rest =>
    cases rest with
    | cons _ _ => simp [hex] at hpairs
    | nil =>
      simp only [hex, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpairs
      have heq : expected = #[c] := by
        apply Array.ext'
        simpa using hex
      rw [heq] at hc'
      refine ⟨IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 a,
        IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 b,
        a, b, ⟨c, hc', ?_⟩, rfl, rfl⟩
      rw [Ix.Cert.ProgramBridge.claimFpOf_digestPair]
      exact hpairs

/-- Discharge `FieldArgsBounded cs callBound` from a `FieldArgsBoundedOn` certificate bound and
the static retention check `retainedOkB (FixedVerifiedNode.frequent cs) cert = true`. -/
theorem fieldArgsBounded_of_rom_retained {s : Source F} {entry : String}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {idxA : ℕ} {cs : List (Call F)}
    (link : IxCC.AiurBackend.CompiledVerifierIngress.DigestLink s entry kA sysA TA idxA)
    (hb : FieldArgsBoundedOn link.cert.compiled.Retained cs callBound)
    (hret : retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true) :
    FieldArgsBounded cs callBound := by
  intro name hn j
  by_cases short : (cs.filter (·.name == name)).length ≤ callBound
  · have hcount : ∀ (xs : List (Call F)),
        (Refine.fieldArgsAt name j xs).length ≤ (xs.filter (·.name == name)).length := by
      intro xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons c cs ih =>
        unfold Refine.fieldArgsAt at *
        rw [List.filter_cons, List.filterMap_cons]
        by_cases h : c.name = name
        · simp only [h, beq_self_eq_true, ite_true]
          cases c.args[j]? with
          | none =>
            simpa only [List.length_cons] using ih.trans (Nat.le_succ _)
          | some v =>
            cases v <;> simp only [List.length_cons] <;>
              first | exact Nat.succ_le_succ ih | exact ih.trans (Nat.le_succ _)
        · simpa only [beq_iff_eq, h, ite_false] using ih
    exact (List.dedup_sublist _).length_le.trans ((hcount cs).trans short)
  have eq : Refine.fieldArgsAt name j cs = Aiur.Generic.SourceSemantics.fieldArgsAt name j cs := by
    unfold Refine.fieldArgsAt Aiur.Generic.SourceSemantics.fieldArgsAt
    congr 1
    funext c
    split_ifs
    · cases c.args[j]? with
      | none => rfl
      | some v => cases v <;> rfl
    · rfl
  rw [eq]
  have hmemFreq : name ∈ Refine.Aggr.FixedVerifiedNode.frequent cs :=
    List.mem_filter.mpr ⟨hn, decide_eq_true (Nat.lt_of_not_le short)⟩
  exact fieldArgsBounded_of_retainedOkB (names := Refine.Aggr.FixedVerifiedNode.frequent cs)
    hret hb name hmemFreq j

/-- Minimal in-circuit ROM oracle-gate extraction contract for `kA^O`: every post-setup accepted
aggregation node with valid base-field witness `twoKeyGood`, matching `setupVkA kA k`, and
`entryClaimOk idxA n = true` admits a hint-consistent execution of
`toOracleGateWorld MultiStarkSource.Aggregate.source` at `G := l.toFun default` on the decoded
public digests `(ad, od)`.

Does NOT assume `FieldArgsBounded`, `SampleBoundG`, `AllowedBlobPins`, or
`OracleGatedChildSideConds`: those are discharged separately in `oracleGateExtract_kAO`. -/
def InCircuitRomHeuristic (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ) : Prop :=
  ∀ (k : Digest × Digest) (l₀ l : Log ByteAns) (n : ByteNode) (ad od : Digest32Words),
    Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
    Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n →
    twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n →
    n.1 = setupVkA kA k → entryClaimOk idxA n = true →
    BoundClaim idxA n ad od →
    ∃ (ret : SourceValue F) (heap : Heap F) (cs : List (Call F)),
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel (l.toFun default))
        "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] ret heap cs

/-- Explicit non-heuristic side conditions per extracted `kA^O` execution trace `cs'`, separated
cleanly from `InCircuitRomHeuristic`: `FieldArgsBounded`, `SampleBoundG`, `AllowedBlobPins`, and
`OracleGatedChildSideConds`. -/
def KAOTraceSideConds (R : RepIface) (kA kV : Key) (idxA : ℕ)
    (k : Digest × Digest) (l : Log ByteAns) (ad : Digest32Words) (cs : List (Call F)) : Prop :=
  FieldArgsBounded cs callBound ∧
  RefineG.Transcript.SampleBoundG (l.toFun default) 64 cs ∧
  AllowedBlobPins kA kV k ad ∧
  ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
    OracleGatedChildSideConds R kA kV idxA k cs i

/-- Discharge `AllowedBlobPins` from a canonical 144-byte allowed blob and `B2M16` packed-digest
collision escape against `allowBlob`. -/
theorem allowedBlobPins_of_allowBlob {kA kV : Key} {k : Digest × Digest}
    {ad : Digest32Words} (allowBlob : List UInt8)
    (had : ad = Refine.Aggr.B2M16.b2m16KeyDigest allowBlob)
    (hV : Refine.Aggr.B2M16.allowedV64 allowBlob =
      Refine.Aggr.B2M16.b2m16Addr (setupVkV kV k).data.toList)
    (hA : Refine.Aggr.B2M16.allowedA64 allowBlob =
      Refine.Aggr.B2M16.b2m16Addr (setupVkA kA k).data.toList)
    (hnocol : ∀ blob : List UInt8, blob.length = 144 →
      Refine.Aggr.B2M16.b2m16KeyDigest blob = Refine.Aggr.B2M16.b2m16KeyDigest allowBlob →
      blob = allowBlob) :
    AllowedBlobPins kA kV k ad :=
  allowedBlobPins_of_noCollision allowBlob had hV hA hnocol

/-- Discharge `OracleGatedChildSideConds` from distinct template keys (`checkKeys`), claim-length
checks (`18` for aggregation, `10` for IxVM), `< 2 ^ 40` stream-size bounds, `¬ ExternalCheck`,
and two-element 64-byte `B2M16` collision escapes. -/
theorem childSideConds_of_claimLengths {R : RepIface} {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {cs : List (Call F)} {i : ℕ}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hck : checkKeys kA kV = true)
    (hclA18 : claimLenOk (keyWith kA k.1) 18 = true)
    (hclV10 : claimLenOk (keyWith kV k.2) 10 = true)
    (hnotExt : ¬ ExternalCheck cs i)
    (hkb : (childDec R cs i).1.size < 2 ^ 40) (hpb : (childDec R cs i).2.2.size < 2 ^ 40)
    (hcolA : NoKeyCollision (childDec R cs i).1 (setupVkA kA k))
    (hcolV : NoKeyCollision (childDec R cs i).1 (setupVkV kV k))
    (hrec : (childDec R cs i).1 = setupVkA kA k →
      entryClaimOk idxA (childDec R cs i) = true ∧ childClaimLen (childDec R cs i).2.1 = 18)
    (hleaf : (childDec R cs i).1 = setupVkV kV k →
      childClaimLen (childDec R cs i).2.1 = 10) :
    OracleGatedChildSideConds R kA kV idxA k cs i :=
  OracleGatedChildSideConds.ofLengths hdecA hdecV (templateKeys_ne_of_checkKeys hck)
    hclA18 hclV10 hnotExt hkb hpb hcolA hcolV hrec hleaf

/-- **Tier-2 main theorem (`oracleGateExtract_kAO`):**
Derives `Oracle.RelativizedAggrCore.OracleGateExtract R kA kV sysA sysV TA TV idxA` from the
minimal `InCircuitRomHeuristic` contract (hint-gate execution of `kA^O` at `G := l.toFun default`)
together with explicit per-trace discharges of `FieldArgsBounded`, `SampleBoundG`,
`AllowedBlobPins`, and `OracleGatedChildSideConds` (note `G := l.toFun default` satisfies log
agreement unconditionally, and `BoundClaim` is discharged unconditionally from `entryClaimOk`). -/
theorem oracleGateExtract_kAO (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (hRom : InCircuitRomHeuristic kA kV sysA sysV TA TV idxA)
    (hFb : ∀ (_ : Digest × Digest) (l : Log ByteAns) (n : ByteNode)
      (ad od : Digest32Words) (ret : SourceValue F) (heap : Heap F) (cs : List (Call F)),
      BoundClaim idxA n ad od →
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel (l.toFun default))
        "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] ret heap cs →
      FieldArgsBounded cs callBound)
    (hSb : ∀ (_ : Digest × Digest) (l : Log ByteAns) (n : ByteNode)
      (ad od : Digest32Words) (ret : SourceValue F) (heap : Heap F) (cs : List (Call F)),
      BoundClaim idxA n ad od →
      ObsFnWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source)
        (OracleHintRel (l.toFun default))
        "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] ret heap cs →
      RefineG.Transcript.SampleBoundG (l.toFun default) 64 cs)
    (hPins : ∀ (k : Digest × Digest) (_ : Log ByteAns) (n : ByteNode)
      (ad od : Digest32Words),
      BoundClaim idxA n ad od → n.1 = setupVkA kA k → entryClaimOk idxA n = true →
      AllowedBlobPins kA kV k ad)
    (hChild : ∀ (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode)
      (ad od : Digest32Words) (ret : SourceValue F) (heap : Heap F)
      (cs' : List (Call F)) (tr : OracleTrace),
      BoundClaim idxA n ad od →
      ObsFnV6 W (l.toFun default)
        "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] ret heap cs' tr →
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs').length,
        OracleGatedChildSideConds R kA kV idxA k cs' i) :
    OracleGateExtract R kA kV sysA sysV TA TV idxA := by
  intro k l₀ l n hsetup hpre hAcc hGood hvk hentry
  obtain ⟨ad, od, hbc⟩ := boundClaim_of_entryClaimOk hAcc hvk hentry
  obtain ⟨ret, heap, cs, hhint⟩ := hRom k l₀ l n ad od hsetup hpre hAcc hGood hvk hentry hbc
  have hfb : FieldArgsBounded cs callBound := hFb k l n ad od ret heap cs hbc hhint
  have hsb : RefineG.Transcript.SampleBoundG (l.toFun default) 64 cs :=
    hSb k l n ad od ret heap cs hbc hhint
  have hpins := hPins k l n ad od hbc hvk hentry
  have hG : ∀ x y, l.dlookup x = some y → l.toFun default x = y :=
    fun _ _ hdl => Cryptix.CertiFRI.Oracle.Log.toFun_of_dlookup default hdl
  obtain ⟨cs', tr, -, hob, hfb', hsb', -, -⟩ := obsFnWithHints_ixAggr_to_obsFnV6 hhint hfb hsb
  have hw : OracleGatedAggrWitness R kA kV idxA k n (l.toFun default) cs' tr :=
    ⟨ad, od, ret, heap, hbc, hob, hfb', hsb', hpins, hChild k l n ad od ret heap cs' tr hbc hob⟩
  exact ⟨l.toFun default, cs', tr, hG, hw⟩

/-- Convenience specialization accepting `KAOTraceSideConds` directly on the lifted `cs'` trace. -/
theorem oracleGateExtract_kAO_of_traceSideConds (R : RepIface) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (hRom : InCircuitRomHeuristic kA kV sysA sysV TA TV idxA)
    (hSides : ∀ (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode)
      (ad od : Digest32Words) (ret : SourceValue F) (heap : Heap F)
      (cs' : List (Call F)) (tr : OracleTrace),
      BoundClaim idxA n ad od →
      ObsFnV6 W (l.toFun default)
        "MultiStark::ix_aggr" [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] ret heap cs' tr →
      KAOTraceSideConds R kA kV idxA k l ad cs') :
    OracleGateExtract R kA kV sysA sysV TA TV idxA := by
  intro k l₀ l n hsetup hpre hAcc hGood hvk hentry
  obtain ⟨ad, od, hbc⟩ := boundClaim_of_entryClaimOk hAcc hvk hentry
  obtain ⟨ret, heap, cs, hhint⟩ := hRom k l₀ l n ad od hsetup hpre hAcc hGood hvk hentry hbc
  have hG : ∀ x y, l.dlookup x = some y → l.toFun default x = y :=
    fun _ _ hdl => Cryptix.CertiFRI.Oracle.Log.toFun_of_dlookup default hdl
  obtain ⟨cs', tr, -, hob⟩ :=
    obsFnWithHints_oracleGateWorld_to_obsFnG_v6 aggregate_hasV6OracleGates hhint
  obtain ⟨hfb', hsb', hpins, hch⟩ := hSides k l n ad od ret heap cs' tr hbc hob
  exact ⟨l.toFun default, cs', tr, hG, ad, od, ret, heap, hbc, hob, hfb', hsb', hpins, hch⟩

/-! ## Section 2b: Tier-1 Protocol `v7` / `v7-zk` 3-Oracle-Gate Equivalence -/

/-- Lift any concrete `ObsFn w` derivation (whose oracle entry points satisfy
`V7OracleRel blake2b512KeyedDigest`) into `ObsFnV7 w blake2b512KeyedDigest`, preserving a call
sublist, `TraceConsistent blake2b512KeyedDigest`, and `AllV7BatchQueries`. -/
theorem obsFn_blake2b512_to_obsFnV7 {w : World F}
    (horacle : ∀ n args b r a, Oracle.V7.CompressWrapPureV7G.v7IsOracle n = true →
      EvalFn w n args b r a →
      ∃ log, Oracle.V7.CompressWrapPureV7G.V7OracleRel
        Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn w name args before result after calls) :
    ∃ (calls' : List (Call F)) (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
      calls'.Sublist calls ∧
      Oracle.V7.CompressWrapPureV7G.ObsFnV7 w
        Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest name args before result after calls' log ∧
      Oracle.V7.CompressWrapPureV7G.TraceConsistent
        Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest log ∧
      Oracle.V7.CompressWrapPureV7G.AllV7BatchQueries log := by
  obtain ⟨calls', log, hsub, hob⟩ :=
    Oracle.V7.CompressWrapPureV7G.obsFn_to_obsFnG_v7_blake2b512 horacle h
  exact ⟨calls', log, hsub, hob,
    Oracle.V7.CompressWrapPureV7G.obsFnG_v7_traceConsistent hob,
    Oracle.V7.CompressWrapPureV7G.obsFnG_v7_allV7Batch hob⟩

/-- **Tier-1 Protocol `v7` / `v7-zk` 3-oracle-gate theorem (`obsFn_keyedDigest_to_oracleGate_v7`):**
1. Every concrete `ObsFn w` derivation (with `blake2b512KeyedDigest` semantics on the 3 `v7` oracle
   entry points) lifts to `ObsFnV7 w blake2b512KeyedDigest` preserving a call sublist,
   `TraceConsistent blake2b512KeyedDigest`, and `AllV7BatchQueries`.
2. For every `zk : Bool`, `world : World F`, and valid inputs, all three Protocol `v7` keyed
   `BLAKE2b-512` oracle gates (`TranscriptV7::ch_sample8`, `PcsV7::leaf_hash_at`,
   `MmcsV7::mmcs_compress`) are realized under `ObsFnV7 world blake2b512KeyedDigest` with exact
   `TraceConsistent`, `AllV7BatchQueries`, and exact singleton query logs. -/
theorem obsFn_keyedDigest_to_oracleGate_v7 :
    (∀ {w : World F},
      (∀ n args b r a, Oracle.V7.CompressWrapPureV7G.v7IsOracle n = true →
        EvalFn w n args b r a →
        ∃ log, Oracle.V7.CompressWrapPureV7G.V7OracleRel
          Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest n args b r a log) →
      ∀ {name : String} {args : List (SourceValue F)} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)},
        ObsFn w name args before result after calls →
        ∃ (calls' : List (Call F)) (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
          calls'.Sublist calls ∧
          Oracle.V7.CompressWrapPureV7G.ObsFnV7 w
            Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest
            name args before result after calls' log ∧
          Oracle.V7.CompressWrapPureV7G.TraceConsistent
            Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest log ∧
          Oracle.V7.CompressWrapPureV7G.AllV7BatchQueries log) ∧
    (∀ (world : World F) (zk : Bool) (roundW ctr : UInt64)
       (a b : Cryptix.CertiFRI.P3.Digest64) (payload : ByteArray),
      let G := Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest
      let salt := if zk then ByteArray.mk (Array.replicate Ix.Cert.V7.zkLeafSaltBytes 0)
                  else ByteArray.empty
      (∃ (before : Heap F) (sV result : SourceValue F) (after : Heap F)
         (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
        Oracle.V7.CompressWrapPureV7G.RepV7SqueezeState before zk roundW a ctr
          (Oracle.V7.CompressWrapPureV7G.boolV7 zk)
          (Oracle.V7.CompressWrapPureV7G.u64ToV7Val roundW) sV
          (Oracle.V7.CompressWrapPureV7G.u64ToV7Val ctr) ∧
        Oracle.V7.CompressWrapPureV7G.ObsFnV7 world G "TranscriptV7::ch_sample8"
          [Oracle.V7.CompressWrapPureV7G.boolV7 zk,
           Oracle.V7.CompressWrapPureV7G.u64ToV7Val roundW, sV,
           Oracle.V7.CompressWrapPureV7G.u64ToV7Val ctr] before result after [] log ∧
        Oracle.V7.CompressWrapPureV7G.TraceConsistent G log ∧
        Oracle.V7.CompressWrapPureV7G.AllV7BatchQueries log ∧
        log = [((Oracle.V7.CompressWrapPureV7G.v7SqueezeBatchDomain zk,
                 Cryptix.CertiFRI.P3.V7.squeezeMsg roundW a ctr),
                G (Oracle.V7.CompressWrapPureV7G.v7SqueezeBatchDomain zk,
                   Cryptix.CertiFRI.P3.V7.squeezeMsg roundW a ctr))]) ∧
      (∃ (before : Heap F) (sp pp result : SourceValue F) (after : Heap F)
         (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
        Oracle.V7.CompressWrapPureV7G.RepBytesV7 before salt sp ∧
        Oracle.V7.CompressWrapPureV7G.RepBytesV7 before payload pp ∧
        Oracle.V7.CompressWrapPureV7G.ObsFnV7 world G "PcsV7::leaf_hash_at"
          [Oracle.V7.CompressWrapPureV7G.boolV7 zk, sp, pp] before result after [] log ∧
        Oracle.V7.CompressWrapPureV7G.TraceConsistent G log ∧
        Oracle.V7.CompressWrapPureV7G.AllV7BatchQueries log ∧
        log = [((Oracle.V7.CompressWrapPureV7G.v7LeafDomain zk,
                 Oracle.V7.CompressWrapPureV7G.v7LeafInputBytes salt payload),
                G (Oracle.V7.CompressWrapPureV7G.v7LeafDomain zk,
                   Oracle.V7.CompressWrapPureV7G.v7LeafInputBytes salt payload))]) ∧
      (∃ (before : Heap F) (ap bp result : SourceValue F) (after : Heap F)
         (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
        Oracle.V7.CompressWrapPureV7G.RepDigest64P before a ap ∧
        Oracle.V7.CompressWrapPureV7G.RepDigest64P before b bp ∧
        Oracle.V7.CompressWrapPureV7G.ObsFnV7 world G "MmcsV7::mmcs_compress"
          [Oracle.V7.CompressWrapPureV7G.boolV7 zk, ap, bp] before result after [] log ∧
        Oracle.V7.CompressWrapPureV7G.TraceConsistent G log ∧
        Oracle.V7.CompressWrapPureV7G.AllV7BatchQueries log ∧
        log = [((Oracle.V7.CompressWrapPureV7G.v7NodeDomain zk, a.toBytes ++ b.toBytes),
                G (Oracle.V7.CompressWrapPureV7G.v7NodeDomain zk, a.toBytes ++ b.toBytes))])) ∧
    (∀ {s : Source F},
      Oracle.V7.StarkShrinkV7RefinesG.HasV7OracleGates s.program →
      ∀ {name : String} {args : List (SourceValue F)} {before after : Heap F}
        {result : SourceValue F} {calls : List (Call F)},
        Oracle.V7.StarkShrinkV7RefinesG.ObsFnV7Hints
          (Oracle.V7.StarkShrinkV7RefinesG.toV7OracleGateWorld s)
          (Oracle.V7.StarkShrinkV7RefinesG.V7OracleHintRel
            Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest)
          name args before result after calls →
        ∃ (calls' : List (Call F)) (log : Oracle.V7.CompressWrapPureV7G.V7OracleTrace),
          calls'.Sublist calls ∧
          Oracle.V7.CompressWrapPureV7G.ObsFnV7 s.world
            Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest
            name args before result after calls' log) := by
  refine ⟨fun horacle _ _ _ _ _ _ h => obsFn_blake2b512_to_obsFnV7 horacle h,
    fun world zk roundW ctr a b payload => ?_,
    fun hgates _ _ _ _ _ _ h =>
      Oracle.V7.StarkShrinkV7RefinesG.obsFnWithHints_v7OracleGateWorld_to_obsFnV7 hgates h⟩
  obtain ⟨⟨_, _, _, _, _, h1, h2, h3, h4⟩,
          ⟨_, _, _, _, _, _, k1, k2, k3, k4, k5⟩,
          ⟨_, _, _, _, _, _, m1, m2, m3, m4, m5⟩⟩ :=
    Oracle.V7.CompressWrapPureV7G.v7OracleRel_nonvacuous
      world Oracle.V7.CompressWrapPureV7G.blake2b512KeyedDigest zk roundW ctr a b payload
  exact ⟨⟨_, _, _, _, _, h1, h2, h3, Oracle.V7.CompressWrapPureV7G.obsFnG_v7_allV7Batch h2, h4⟩,
         ⟨_, _, _, _, _, _, k1, k2, k3, k4, Oracle.V7.CompressWrapPureV7G.obsFnG_v7_allV7Batch k3, k5⟩,
         ⟨_, _, _, _, _, _, m1, m2, m3, m4, Oracle.V7.CompressWrapPureV7G.obsFnG_v7_allV7Batch m3, m5⟩⟩

/-! ## Section 3: Axiom Audits -/

/-- info: 'Oracle.KeyedDigestGateExtract.obsFn_keyedDigest_to_oracleGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.obsFn_keyedDigest_to_oracleGate

/-- info: 'Oracle.KeyedDigestGateExtract.obsFn_keyedDigest_to_oracleGate_v7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.obsFn_keyedDigest_to_oracleGate_v7

/-- info: 'Oracle.KeyedDigestGateExtract.oracleGateExtract_kAO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.oracleGateExtract_kAO

/-- info: 'Oracle.KeyedDigestGateExtract.oracleGateExtract_kAO_of_traceSideConds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.oracleGateExtract_kAO_of_traceSideConds

/-- info: 'Oracle.KeyedDigestGateExtract.allowedBlobPins_of_allowBlob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.allowedBlobPins_of_allowBlob

/-- info: 'Oracle.KeyedDigestGateExtract.childSideConds_of_claimLengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.childSideConds_of_claimLengths

/-- info: 'Oracle.KeyedDigestGateExtract.fieldArgsBounded_of_rom_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.fieldArgsBounded_of_rom_retained

/-- info: 'Oracle.KeyedDigestGateExtract.boundClaim_of_entryClaimOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.KeyedDigestGateExtract.boundClaim_of_entryClaimOk

end Oracle.KeyedDigestGateExtract
