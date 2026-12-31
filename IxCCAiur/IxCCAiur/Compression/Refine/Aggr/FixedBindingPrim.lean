import IxCCAiur.Compression.Refine.Aggr.FixedBinding
import IxCCAiur.Compression.Refine.Aggr.ShapesStructuralDiff
import IxCCAiur.Compression.Refine.Aggr.FixedClaims
import IxCCAiur.Compression.Refine.Aggr.EntryLeavesClosed
import IxCCAiur.Compression.Refine.SysDes.System
import IxCCAiur.Compression.Refine.Mmcs.Lib
import IxCCAiur.Compression.Refine.Mmcs.Pcs
import IxCCAiur.Compression.Refine.Transcript.Bits
import IxCCAiur.Compression.Refine.StarkVerifier.OodU8
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import Ix.Cert.MultiStarkSource.Obs.MAggregation3
import Ix.Cert.MultiStarkSource.Obs.MAggrHint3

/-! # 64-byte `B2M16` binding, catalog, dynamic-link, and evaluation-discharge primitives

Defines the 64-byte `B2M16` pure mirrors for Shapes `13–18` (`parseBinding64`, `parseCatalog64`,
`parseCheck64`, `aggrBindingClass64`, `aggrContextClass64`, `aggrCatalogPart64`,
`parseDynamicLink64`, `parseEvalAssumption64`, `aggrLinkedEntryAddr64`,
`aggrAssertLinkedMerge64`, `parseEvalAssumed64`, `parseEvalDischargeOut64`,
`aggrExtractRemovedLeaf64`, `aggrAssertPackedAddrU64s64`, `aggrVerifyEqCheckRecord64`),
lifts the helper observations of `Aggregation` in the reference world `W`
(`MultiStarkSource.Aggregate.W`) to these 64-byte pure mirrors, establishes validator-domain
preservation and refusal guarantees (including validators `10` and `11`), and refines the six
fixed-key controllers (`aggr_discharge_binding`, `aggr_cross_binding`, `aggr_catalog_join`,
`aggr_verify_bridge_cert`, `aggr_dynamic_link`, `aggr_discharge_eval`) from raw child-digest
observations down to exact decoded 64-byte claim-preimage relations.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Refine.Aggr.FixedBindingPrim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs hiding W
open MultiStarkSource.Aggregate.Leaf (Stream byteV stream_cons_snoc stream_nil_snoc)
open MultiStarkSource.Aggregate.Sample (stream_cons_inv stream_nil_inv stream_mono)
open MultiStarkSource.Transfer
open Refine.Aggregation
open Refine.Aggr (WordsCanon wordsV_inj addrWords addrWords_canon aggr_pack_address_spec)
open Refine.Aggr.B2M16
  (Addr64 RepAddr64 repAddr64_mono addr64V projectValue_addr64V zeroAddr64 zeroCtx64
   RepOptAddr64 CheckEnvCtx64 RepCtx64 ParseCheckEnvOut64
   readAddr64 readOptAddr64 parseCheckEnv64 assertSameContextBase64
   b2m16Addr b2m16BytesToAddr b2m16Prefix32 b2m16KeyDigest b2m16StmtDigest
   b2m16KeyDigest_canon b2m16KeyDigest_ofBytes b2m16BytesToAddr_ofBytes
   pack_hash_b2m16_spec bytes_to_addr_b2m16_refines address64_eq_refines)
open Refine.Aggr.FixedDispatch (lookup_of_match)
open Refine.ProofDes (add_ok mul_ok sub_ok small_canon to_field_spec u64ListLen_eq)
open Refine.StarkVerifier (less_than_spec length_refines repList_cons_inv repList_nil_inv)
open Refine.Mmcs (lt_fields is_zero u64_eq val_natCast assert_same_limbs_obs)
open Refine.Transcript (bitsV proj_bitsV bit_decomposition_refines repList_cons_snoc repList_nil_snoc)
open Refine.SysDes (concat_u64_obs u64V_small u64Ok_small readClaimsLax ReadSystemAdmissible)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

/-! ## Section 1: Pure 64-byte `B2M16` mirrors for Shapes 13–18 -/

/-- Exact equality of two 64-byte `CheckEnvCtx64` values (`Aggregation::aggr_assert_same_context`). -/
def assertSameContext64 (a b : CheckEnvCtx64) : Nat :=
  if assertSameContextBase64 a b == 1 && optAddr64Eq a.axioms b.axioms == 1 then 1 else 0

/-- Parsed 64-byte `Binding` claim (`232 || 2 || 4 || 3 || spec[64] || binding[64]`). -/
structure ParseBindingOut64 where
  ok : Nat
  spec : Addr64
  binding : Addr64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_binding`. -/
def parseBinding64 (s : ByteList) : ParseBindingOut64 :=
  let bad : ParseBindingOut64 := ⟨0, zeroAddr64, zeroAddr64⟩
  let r0 := readU8 s
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 2 then bad else
  let r2 := readU8 r1.rest
  if r2.ok == 0 || r2.val != 4 then bad else
  let r3 := readU8 r2.rest
  if r3.ok == 0 || r3.val != 3 then bad else
  match readAddr64 r3.rest with
  | none => bad
  | some (spec, s4) =>
    match readAddr64 s4 with
    | none => bad
    | some (binding, .nil) => ⟨1, spec, binding⟩
    | some (_, .cons _ _) => bad

/-- Parsed 64-byte `Catalog` claim (`232 || 0 || 4 || 3 || members[64]`). -/
structure ParseCatalogOut64 where
  ok : Nat
  members : Addr64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_catalog`. -/
def parseCatalog64 (s : ByteList) : ParseCatalogOut64 :=
  let bad : ParseCatalogOut64 := ⟨0, zeroAddr64⟩
  let r0 := readU8 s
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 0 then bad else
  let r2 := readU8 r1.rest
  if r2.ok == 0 || r2.val != 4 then bad else
  let r3 := readU8 r2.rest
  if r3.ok == 0 || r3.val != 3 then bad else
  match readAddr64 r3.rest with
  | none => bad
  | some (members, .nil) => ⟨1, members⟩
  | some (_, .cons _ _) => bad

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_check`
(`228 || 4 || validator ∈ {3, 4} || spec[64] || binding[64] || opt axioms || root[64] || opt asm`). -/
def parseCheck64 (s : ByteList) : ParseCheckEnvOut64 :=
  let bad : ParseCheckEnvOut64 := ⟨0, zeroCtx64, zeroAddr64, none⟩
  let r1 := readU8 s
  if r1.ok == 0 || r1.val != 228 then bad else
  let r2 := readU8 r1.rest
  if r2.ok == 0 || r2.val != 4 then bad else
  let r3 := readU8 r2.rest
  if r3.ok == 0 || !(r3.val == 3 || r3.val == 4) then bad else
  match readAddr64 r3.rest with
  | none => bad
  | some (spec, s4) =>
    match readAddr64 s4 with
    | none => bad
    | some (binding, s5) =>
      match readOptAddr64 s5 with
      | none => bad
      | some (ax, s6) =>
        match readAddr64 s6 with
        | none => bad
        | some (root, s7) =>
          match readOptAddr64 s7 with
          | none => bad
          | some (asm, .nil) => ⟨1, ⟨spec, binding, ax, r3.val⟩, root, asm⟩
          | some (_, .cons _ _) => bad

/-- Result of walking a 64-byte role-binding table (`Aggregation::aggr_class_walk`). -/
structure ParseClassWalkOut64 where
  ok : Nat
  val : List Addr64
  rest : ByteList
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_class_walk`. -/
def aggrClassWalk64 : ByteList → Nat → Nat → ParseClassWalkOut64
  | s, _, 0 => ⟨1, [], s⟩
  | s, i, rem + 1 =>
    let rb := readU8 s
    if rb.ok == 0 || rb.val != i then ⟨0, [], .nil⟩ else
    match readAddr64 rb.rest with
    | none => ⟨0, [], .nil⟩
    | some (a, s2) =>
      let r := aggrClassWalk64 s2 (i + 1) rem
      if r.ok == 0 then ⟨0, [], .nil⟩
      else if aggrIsClassRole i == 1 then ⟨1, a :: r.val, r.rest⟩
      else r

/-- Prepend a list of `UInt8` bytes onto a `ByteList`. -/
def bytesOnto : List UInt8 → ByteList → ByteList
  | [], tail => tail
  | b :: bs, tail => .cons b.toNat (bytesOnto bs tail)

theorem bytesOnto_ofBytes (xs ys : List UInt8) :
    bytesOnto xs (ofBytes ys) = ofBytes (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [bytesOnto, ofBytes, ih]

/-- Prepend the 64 bytes of `a` onto `tail`. -/
def putAddr64 (a : Addr64) (tail : ByteList) : ByteList :=
  bytesOnto a.toList tail

/-- Prepend a list of 64-byte addresses onto `tail` (`Aggregation::aggr_put_addresses`). -/
def putAddresses64 : List Addr64 → ByteList → ByteList
  | [], tail => tail
  | a :: rest, tail => putAddr64 a (putAddresses64 rest tail)

/-- Result of computing a 64-byte literal class (`Aggregation::aggr_binding_class`). -/
structure ParseBindingClassOut64 where
  ok : Nat
  cls : Addr64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_binding_class`. -/
def aggrBindingClass64 (binding : Addr64) (bindingBytes : ByteList) : ParseBindingClassOut64 :=
  let bad : ParseBindingClassOut64 := ⟨0, zeroAddr64⟩
  if b2m16BytesToAddr bindingBytes != binding then bad else
  let r0 := readU8 bindingBytes
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 3 then bad else
  let r2 := readU8 r1.rest
  if r2.ok == 0 then bad else
  let r3 := readU8 r2.rest
  if r3.ok == 0 || r3.val != 108 then bad else
  let cw := aggrClassWalk64 r3.rest 0 108
  if cw.ok == 0 then bad else
  ⟨1, b2m16BytesToAddr (.cons 232 (.cons 4 (putAddresses64 cw.val .nil)))⟩

/-- Pure 64-byte mirror of `Aggregation::aggr_context_class`. -/
def aggrContextClass64 (ctx : CheckEnvCtx64) (bindingBytes : ByteList) : ParseBindingClassOut64 :=
  if ctx.validator == 5 then ⟨1, ctx.binding⟩
  else if ctx.validator == 3 then aggrBindingClass64 ctx.binding bindingBytes
  else ⟨0, zeroAddr64⟩

/-- Pure 64-byte mirror of `Aggregation::aggr_catalog_part`. -/
def aggrCatalogPart64 (digest : Digest32Words) (preimage treeBytes : ByteList) : ParseAddr64List :=
  let bad : ParseAddr64List := ⟨0, [], .nil⟩
  if checkPreimageDigest64 digest preimage == 0 then bad else
  let rt := readU8 preimage
  if rt.ok == 0 then bad else
  if rt.val == 229 then
    let p := parseCheckEnv64 preimage
    if p.ok == 0 then bad
    else if !(p.ctx.validator == 3 || p.ctx.validator == 5) then bad
    else if optAddr64Eq p.assumptions none == 0 then bad
    else ⟨1, [b2m16BytesToAddr preimage], .nil⟩
  else
    let pc := parseCatalog64 preimage
    if pc.ok == 0 then bad
    else aggrCheckCanonicalTree64 pc.members treeBytes

/-- Optional 64-byte bridge binding inside a `DynamicLinkStatement`. -/
inductive OptBridge64 where
  | noBridge
  | someBridge (spec binding targetConst : Addr64) (codec : U64Bytes) (certConst : Addr64)
  deriving BEq, DecidableEq, Repr

/-- Parsed 64-byte Shape 17 `DynamicLinkStatement` (`0xE8 0x0D`). -/
structure ParseDynamicLinkOut64 where
  ok : Nat
  vkDigest : Addr64
  entryIdx : U64Bytes
  pubInputs : U64List
  pubOutputs : U64List
  bridge : OptBridge64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_dynamic_link`. -/
def parseDynamicLink64 (s : ByteList) : ParseDynamicLinkOut64 :=
  let bad : ParseDynamicLinkOut64 := ⟨0, zeroAddr64, u64Zero, .nil, .nil, .noBridge⟩
  let r0 := readU8 s
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 13 then bad else
  match readAddr64 r1.rest with
  | none => bad
  | some (vk, s2) =>
    let ren := readU64LE s2
    if ren.ok == 0 then bad else
    let rnin := readU32LE ren.rest
    if rnin.ok == 0 then bad else
    let rins := readU64VecN rnin.rest rnin.val
    if rins.ok == 0 then bad else
    let rnout := readU32LE rins.rest
    if rnout.ok == 0 then bad else
    let routs := readU64VecN rnout.rest rnout.val
    if routs.ok == 0 then bad else
    let rbt := readU8 routs.rest
    if rbt.ok == 0 then bad else
    if rbt.val == 0 then
      match rbt.rest with
      | .nil => ⟨1, vk, ren.val, rins.val, routs.val, .noBridge⟩
      | .cons _ _ => bad
    else if rbt.val == 1 then
      match readAddr64 rbt.rest with
      | none => bad
      | some (sp, sb1) =>
        match readAddr64 sb1 with
        | none => bad
        | some (bn, sb2) =>
          match readAddr64 sb2 with
          | none => bad
          | some (tg, sb3) =>
            let rcd := readU64LE sb3
            if rcd.ok == 0 then bad else
            match readAddr64 rcd.rest with
            | none => bad
            | some (ct, .nil) =>
              ⟨1, vk, ren.val, rins.val, routs.val, .someBridge sp bn tg rcd.val ct⟩
            | some (_, .cons _ _) => bad
    else bad

/-- Optional 64-byte circuit reference inside an `EvalAssumption` leaf (`0xE8 0x0E`). -/
inductive OptCircuitRef64 where
  | noCircuitRef
  | someCircuitRef (vkDigest : Addr64) (entryIdx : U64Bytes)
  deriving BEq, DecidableEq, Repr

/-- Parsed 64-byte `0xE8 0x0E` `EvalAssumption` leaf. -/
structure ParseEvalAssumptionOut64 where
  ok : Nat
  lhs : Addr64
  rhs : Addr64
  typ : Addr64
  circuit : OptCircuitRef64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_eval_assumption`. -/
def parseEvalAssumption64 (s : ByteList) : ParseEvalAssumptionOut64 :=
  let bad : ParseEvalAssumptionOut64 := ⟨0, zeroAddr64, zeroAddr64, zeroAddr64, .noCircuitRef⟩
  let r0 := readU8 s
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 14 then bad else
  match readAddr64 r1.rest with
  | none => bad
  | some (lhs, s2) =>
    match readAddr64 s2 with
    | none => bad
    | some (rhs, s3) =>
      match readAddr64 s3 with
      | none => bad
      | some (typ, s4) =>
        let rct := readU8 s4
        if rct.ok == 0 then bad else
        if rct.val == 0 then
          match rct.rest with
          | .nil => ⟨1, lhs, rhs, typ, .noCircuitRef⟩
          | .cons _ _ => bad
        else if rct.val == 1 then
          match readAddr64 rct.rest with
          | none => bad
          | some (vk, s5) =>
            let ren := readU64LE s5
            if ren.ok == 0 then bad else
            match ren.rest with
            | .nil => ⟨1, lhs, rhs, typ, .someCircuitRef vk ren.val⟩
            | .cons _ _ => bad
        else bad

/-- Little-endian 8-byte list of a `U64Bytes`. -/
def u64ToBytes (x : U64Bytes) : List UInt8 :=
  [UInt8.ofNat x.b0, UInt8.ofNat x.b1, UInt8.ofNat x.b2, UInt8.ofNat x.b3,
   UInt8.ofNat x.b4, UInt8.ofNat x.b5, UInt8.ofNat x.b6, UInt8.ofNat x.b7]

/-- Canonical 402-byte preimage bytes of a 64-byte `LinkedCircuitEntry` (`0xE8 0x0F`). -/
def aggrLinkedEntryBytes64 (vkDigest : Addr64) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : Addr64) : List UInt8 :=
  [232, 15] ++ vkDigest.toList ++ u64ToBytes entryIdx ++ u64ToBytes codec ++
    targetConst.toList ++ certConst.toList ++ evalType.toList ++ spec.toList ++ binding.toList

/-- Canonical 402-byte `ByteArray` preimage of a 64-byte `LinkedCircuitEntry`. -/
def aggrLinkedEntryPreimage64 (vkDigest : Addr64) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : Addr64) : ByteArray :=
  ⟨(aggrLinkedEntryBytes64 vkDigest entryIdx codec targetConst certConst evalType spec binding).toArray⟩

theorem aggrLinkedEntryBytes64_length (vkDigest : Addr64) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : Addr64) :
    (aggrLinkedEntryBytes64 vkDigest entryIdx codec targetConst certConst evalType spec binding).length =
      402 := by
  simp [aggrLinkedEntryBytes64, u64ToBytes]

theorem aggrLinkedEntryPreimage64_size (vkDigest : Addr64) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : Addr64) :
    (aggrLinkedEntryPreimage64 vkDigest entryIdx codec targetConst certConst evalType spec binding).size =
      402 := by
  simp [aggrLinkedEntryPreimage64, ByteArray.size, aggrLinkedEntryBytes64_length]

/-- Canonical 64-byte `B2M16` address of a `LinkedCircuitEntry` (`Aggregation::aggr_linked_entry_addr`). -/
def aggrLinkedEntryAddr64 (vkDigest : Addr64) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : Addr64) : Addr64 :=
  b2m16Addr (aggrLinkedEntryBytes64 vkDigest entryIdx codec targetConst certConst evalType spec binding)

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_linked_merge`. -/
def aggrAssertLinkedMerge64 (prev added out : Option Addr64)
    (prevTree outTree : ByteList) : Nat :=
  match added with
  | none => optAddr64Eq prev out
  | some entryAddr =>
    match out with
    | none => 0
    | some outRoot =>
      let singleRoot := aggrLeafHash64 entryAddr
      match prev with
      | none => if singleRoot = outRoot then 1 else 0
      | some prevRoot =>
        if prevRoot = singleRoot then
          if prevRoot = outRoot then 1 else 0
        else
          let cp := aggrCheckCanonicalTree64 prevRoot prevTree
          let co := aggrCheckCanonicalTree64 outRoot outTree
          if cp.ok == 1 && co.ok == 1 then
            aggrAssertUnion64 cp.val [entryAddr] co.val
          else 0

/-- Parsed 64-byte Shape 18 input claim (`Aggregation::aggr_parse_eval_assumed`). -/
structure ParseEvalAssumedOut64 where
  ok : Nat
  tag : Nat
  ctx : CheckEnvCtx64
  target : Addr64
  assumptions : Option Addr64
  evalRoot : Addr64
  linked : Option Addr64
  deriving BEq, DecidableEq

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_eval_assumed`. -/
def parseEvalAssumed64 (s : ByteList) : ParseEvalAssumedOut64 :=
  let bad : ParseEvalAssumedOut64 := ⟨0, 0, zeroCtx64, zeroAddr64, none, zeroAddr64, none⟩
  let rTag := readU8 s
  if rTag.ok == 0 || !(rTag.val == 228 || rTag.val == 229) then bad else
  let rFmt := readU8 rTag.rest
  if rFmt.ok == 0 || rFmt.val != 4 then bad else
  let rVal := readU8 rFmt.rest
  if rVal.ok == 0 then bad else
  let v := rVal.val
  if !(v == 10 || v == 11 || v == 12 || v == 13 || v == 16 || v == 17) then bad else
  match readAddr64 rVal.rest with
  | none => bad
  | some (spec, s1) =>
    match readAddr64 s1 with
    | none => bad
    | some (binding, s2) =>
      match readOptAddr64 s2 with
      | none => bad
      | some (ax, s3) =>
        match readAddr64 s3 with
        | none => bad
        | some (target, s4) =>
          match readOptAddr64 s4 with
          | none => bad
          | some (asm, s5) =>
            let ctx : CheckEnvCtx64 := ⟨spec, binding, ax, v⟩
            if v == 12 || v == 13 then
              match readOptAddr64 s5 with
              | some (some evalRoot, s6) =>
                match readAddr64 s6 with
                | some (lnk, .nil) => ⟨1, rTag.val, ctx, target, asm, evalRoot, some lnk⟩
                | _ => bad
              | _ => bad
            else
              match readAddr64 s5 with
              | some (evalRoot, .nil) => ⟨1, rTag.val, ctx, target, asm, evalRoot, none⟩
              | _ => bad

/-- Parsed 64-byte Shape 18 output claim (`Aggregation::aggr_parse_eval_discharge_out`). -/
structure ParseEvalDischargeOut64 where
  ok : Nat
  ctx : CheckEnvCtx64
  target : Addr64
  assumptions : Option Addr64
  evalOpt : Option Addr64
  linkedOpt : Option Addr64
  deriving BEq, DecidableEq

/-- Pure 64-byte mirror of `Aggregation::aggr_parse_eval_discharge_out`. -/
def parseEvalDischargeOut64 (s : ByteList) (expectedTag c0Validator : Nat) :
    ParseEvalDischargeOut64 :=
  let bad : ParseEvalDischargeOut64 := ⟨0, zeroCtx64, zeroAddr64, none, none, none⟩
  if !(c0Validator == 10 || c0Validator == 11 || c0Validator == 12 ||
       c0Validator == 13 || c0Validator == 16 || c0Validator == 17) then bad else
  let rTag := readU8 s
  if rTag.ok == 0 || rTag.val != expectedTag then bad else
  let rFmt := readU8 rTag.rest
  if rFmt.ok == 0 || rFmt.val != 4 then bad else
  let rVal := readU8 rFmt.rest
  if rVal.ok == 0 then bad else
  let outVal := rVal.val
  match readAddr64 rVal.rest with
  | none => bad
  | some (spec, s1) =>
    match readAddr64 s1 with
    | none => bad
    | some (binding, s2) =>
      match readOptAddr64 s2 with
      | none => bad
      | some (ax, s3) =>
        match readAddr64 s3 with
        | none => bad
        | some (target, s4) =>
          match readOptAddr64 s4 with
          | none => bad
          | some (asm, s5) =>
            let ctx : CheckEnvCtx64 := ⟨spec, binding, ax, outVal⟩
            let ba := if c0Validator == 10 || c0Validator == 12 || c0Validator == 16 then 0 else 1
            let linkedVal := 12 + ba
            let mode2PartialVal := 16 + ba
            let mode2FinalVal := 14 + ba
            if outVal == linkedVal then
              if c0Validator == mode2PartialVal then bad else
              match readOptAddr64 s5 with
              | none => bad
              | some (evOpt, s6) =>
                match readAddr64 s6 with
                | some (lnk, .nil) => ⟨1, ctx, target, asm, evOpt, some lnk⟩
                | _ => bad
            else if c0Validator == linkedVal then bad
            else if outVal == mode2PartialVal then
              match readAddr64 s5 with
              | some (ev, .nil) => ⟨1, ctx, target, asm, some ev, none⟩
              | _ => bad
            else if outVal == mode2FinalVal then
              match s5 with
              | .nil => ⟨1, ctx, target, asm, none, none⟩
              | .cons _ _ => bad
            else bad

/-- Result of `aggrExtractRemovedLeaf64`. -/
structure ExtractRemovedLeafOut64 where
  ok : Nat
  removed : Addr64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_extract_removed_leaf`. -/
def aggrExtractRemovedLeaf64 : List Addr64 → List Addr64 → ExtractRemovedLeafOut64
  | [], _ => ⟨0, zeroAddr64⟩
  | a :: ar, [] =>
    match ar with
    | [] => ⟨1, a⟩
    | _ :: _ => ⟨0, zeroAddr64⟩
  | a :: ar, b :: br =>
    if a = b then aggrExtractRemovedLeaf64 ar br
    else if ar = b :: br then ⟨1, a⟩
    else ⟨0, zeroAddr64⟩

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_packed_addr_u64s` (checks that `words`
holds the 8 32-bit little-endian words packed from bytes `0..31` of `addr`). -/
def aggrAssertPackedAddrU64s64 (words : U64List) (addr : Addr64) : Nat :=
  let wordAt (k : Nat) (hk : 4 * k + 3 < 64) : U64Bytes :=
    ⟨(addr[4 * k]'(by omega)).toNat, (addr[4 * k + 1]'(by omega)).toNat,
     (addr[4 * k + 2]'(by omega)).toNat, (addr[4 * k + 3]'(by omega)).toNat, 0, 0, 0, 0⟩
  match words with
  | .cons w0 (.cons w1 (.cons w2 (.cons w3 (.cons w4 (.cons w5 (.cons w6 (.cons w7 .nil))))))) =>
    if u64BytesEq w0 (wordAt 0 (by decide)) == 1 &&
       u64BytesEq w1 (wordAt 1 (by decide)) == 1 &&
       u64BytesEq w2 (wordAt 2 (by decide)) == 1 &&
       u64BytesEq w3 (wordAt 3 (by decide)) == 1 &&
       u64BytesEq w4 (wordAt 4 (by decide)) == 1 &&
       u64BytesEq w5 (wordAt 5 (by decide)) == 1 &&
       u64BytesEq w6 (wordAt 6 (by decide)) == 1 &&
       u64BytesEq w7 (wordAt 7 (by decide)) == 1 then 1 else 0
  | _ => 0

/-- Result of looking up a 64-byte role address (`Aggregation::aggr_find_role_addr`). -/
structure FindRoleAddrOut64 where
  ok : Nat
  val : Addr64
  deriving BEq, DecidableEq, Repr

/-- Pure 64-byte mirror of `Aggregation::aggr_find_role_addr`. -/
def aggrFindRoleAddr64 (s : ByteList) (targetRole : Nat) : Nat → FindRoleAddrOut64
  | 0 => ⟨0, zeroAddr64⟩
  | rem + 1 =>
    let rb := readU8 s
    if rb.ok == 0 then ⟨0, zeroAddr64⟩ else
    match readAddr64 rb.rest with
    | none => ⟨0, zeroAddr64⟩
    | some (a, s2) =>
      if rb.val == targetRole then ⟨1, a⟩
      else aggrFindRoleAddr64 s2 targetRole rem

/-- Pure 64-byte mirror of `Aggregation::aggr_binding_eq_addr`. -/
def aggrBindingEqAddr64 (binding : Addr64) (bindingBytes : ByteList) : FindRoleAddrOut64 :=
  let bad : FindRoleAddrOut64 := ⟨0, zeroAddr64⟩
  if b2m16BytesToAddr bindingBytes != binding then bad else
  let r0 := readU8 bindingBytes
  if r0.ok == 0 || r0.val != 232 then bad else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 3 then bad else
  let r2 := readU8 r1.rest
  if r2.ok == 0 then bad else
  let r3 := readU8 r2.rest
  if r3.ok == 0 then bad else
  aggrFindRoleAddr64 r3.rest 8 r3.val

/-- Pure 64-byte mirror of `Aggregation::aggr_verify_eq_check_record`. -/
def aggrVerifyEqCheckRecord64 (constAddr binding leafLhs leafRhs leafTyp : Addr64)
    (bindingBytes recBytes : ByteList) : Nat :=
  let rEq := aggrBindingEqAddr64 binding bindingBytes
  if rEq.ok == 0 then 0 else
  if b2m16BytesToAddr recBytes != constAddr then 0 else
  let rCtag := readU8 recBytes
  if rCtag.ok == 0 || rCtag.val != 208 then 0 else
  let rFlags := readU8 rCtag.rest
  if rFlags.ok == 0 then 0 else
  let d0 := aggrDivMod4 rFlags.val
  let d1 := aggrDivMod4 d0.q
  if d0.r != 1 || !(d1.r == 0 || d1.r == 2) then 0 else
  let rLvls := aggrReadTagN0 rFlags.rest
  if rLvls.ok == 0 || rLvls.val != 0 then 0 else
  let rt0 := readU8 rLvls.rest
  if rt0.ok == 0 || rt0.val != 115 then 0 else
  let rt1 := readU8 rt0.rest
  if rt1.ok == 0 || rt1.val != 33 then 0 else
  let rt2 := readU8 rt1.rest
  if rt2.ok == 0 || rt2.val != 0 then 0 else
  let ru := aggrReadTagN0 rt2.rest
  if ru.ok == 0 then 0 else
  let rt3 := readU8 ru.rest
  if rt3.ok == 0 || rt3.val != 32 then 0 else
  let rt4 := readU8 rt3.rest
  if rt4.ok == 0 || rt4.val != 1 then 0 else
  let rt5 := readU8 rt4.rest
  if rt5.ok == 0 || rt5.val != 32 then 0 else
  let rt6 := readU8 rt5.rest
  if rt6.ok == 0 || rt6.val != 2 then 0 else
  let rt7 := readU8 rt6.rest
  if rt7.ok == 0 || rt7.val != 32 then 0 else
  let rt8 := readU8 rt7.rest
  if rt8.ok == 0 || rt8.val != 3 then 0 else
  let rVal := aggrSkipExprsFuel (byteListLen rt8.rest + 1) 1 rt8.rest
  if rVal.ok == 0 then 0 else
  let rNsh := aggrReadTagN0 rVal.rest
  if rNsh.ok == 0 then 0 else
  let rSh := aggrSkipExprsFuel (byteListLen rNsh.rest + 1) rNsh.val rNsh.rest
  if rSh.ok == 0 then 0 else
  let rNref := aggrReadTagN0 rSh.rest
  if rNref.ok == 0 || rNref.val ≤ 3 then 0 else
  match readAddr64 rNref.rest with
  | none => 0
  | some (a0, s0) =>
    match readAddr64 s0 with
    | none => 0
    | some (a1, s1) =>
      match readAddr64 s1 with
      | none => 0
      | some (a2, s2) =>
        match readAddr64 s2 with
        | none => 0
        | some (a3, _) =>
          if a0 == rEq.val && a1 == leafTyp && a2 == leafLhs && a3 == leafRhs then 1 else 0

/-! ### Pure soundness theorems for 64-byte Shape 18 helpers -/

/-- Exact soundness of `aggrExtractRemovedLeaf64`: on strictly sorted `before`, acceptance proves
`_root_.Aggr.EvalRemoveRel (· ∈ before) (· ∈ after) res.removed`. -/
theorem aggrExtractRemovedLeaf64_sound :
    ∀ (before after : List Addr64),
      StrictSorted64 before →
      (aggrExtractRemovedLeaf64 before after).ok = 1 →
      _root_.Aggr.EvalRemoveRel (· ∈ before) (· ∈ after)
        (aggrExtractRemovedLeaf64 before after).removed
  | [], _, _, hok => by simp [aggrExtractRemovedLeaf64] at hok
  | a :: ar, [], _, hok => by
    unfold aggrExtractRemovedLeaf64 at hok ⊢
    cases ar with
    | cons _ _ => cases hok
    | nil =>
      exact
        { removed_mem := List.mem_cons_self
          removed_not_after := fun h => by cases h
          before_iff := fun x => by simp }
  | a :: ar, b :: br, hs, hok => by
    unfold aggrExtractRemovedLeaf64 at hok ⊢
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte] at hok ⊢
      have ih := aggrExtractRemovedLeaf64_sound ar br hs.2 hok
      refine
        { removed_mem := List.mem_cons_of_mem _ ih.removed_mem
          removed_not_after := fun h => by
            rcases List.mem_cons.mp h with heq | htl
            · exact Nat.lt_irrefl _ (heq ▸ hs.1 _ ih.removed_mem)
            · exact ih.removed_not_after htl
          before_iff := fun x => by
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | hxr)
              · exact .inr (.inl rfl)
              · rcases (ih.before_iff x).mp hxr with rfl | hxb
                · exact .inl rfl
                · exact .inr (.inr hxb)
            · rintro (rfl | rfl | hxb)
              · exact .inr ih.removed_mem
              · exact .inl rfl
              · exact .inr ((ih.before_iff x).mpr (.inr hxb)) }
    · simp only [hab, ↓reduceIte] at hok ⊢
      by_cases har : ar = b :: br
      · subst har
        simp only [↓reduceIte] at hok ⊢
        exact
          { removed_mem := List.mem_cons_self
            removed_not_after := fun h => Nat.lt_irrefl _ (hs.1 a h)
            before_iff := fun x => by simp [List.mem_cons] }
      · simp [har] at hok

/-- Exact validator-isolation and transition theorem for `parseEvalDischargeOut64` (64-byte mirror
of `AggregateSpec.aggrParseEvalDischargeOut_isolation`). -/
theorem parseEvalDischargeOut64_isolation {bs : ByteList} {expectedTag c0Val : Nat}
    (hok : (parseEvalDischargeOut64 bs expectedTag c0Val).ok = 1) :
    let p := parseEvalDischargeOut64 bs expectedTag c0Val
    (p.ctx.validator ≠ 3 ∧ p.ctx.validator ≠ 4 ∧ p.ctx.validator ≠ 5) ∧
    (p.ctx.validator = 12 ∨ p.ctx.validator = 13 ∨ p.ctx.validator = 14 ∨
     p.ctx.validator = 15 ∨ p.ctx.validator = 16 ∨ p.ctx.validator = 17) ∧
    ((c0Val = 12 ∨ c0Val = 13) → p.ctx.validator = c0Val ∧ ∃ r, p.linkedOpt = some r) ∧
    ((∃ r, p.linkedOpt = some r) →
      ((c0Val = 10 ∨ c0Val = 12) ∧ p.ctx.validator = 12) ∨
      ((c0Val = 11 ∨ c0Val = 13) ∧ p.ctx.validator = 13)) ∧
    (p.evalOpt = none ∧ p.linkedOpt = none →
      ((c0Val = 10 ∨ c0Val = 16) ∧ p.ctx.validator = 14) ∨
      ((c0Val = 11 ∨ c0Val = 17) ∧ p.ctx.validator = 15)) ∧
    ((∃ r, p.evalOpt = some r) ∧ p.linkedOpt = none →
      ((c0Val = 10 ∨ c0Val = 16) ∧ p.ctx.validator = 16) ∨
      ((c0Val = 11 ∨ c0Val = 17) ∧ p.ctx.validator = 17)) := by
  dsimp only
  unfold parseEvalDischargeOut64 at hok ⊢
  dsimp only at hok ⊢
  split at hok; · cases hok
  rename_i hc0; rw [ite_eq_right hc0]
  have hc0Cases : c0Val = 10 ∨ c0Val = 11 ∨ c0Val = 12 ∨ c0Val = 13 ∨ c0Val = 16 ∨ c0Val = 17 := by
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0
    by_contra h
    exact hc0 (by omega)
  split at hok; · cases hok
  rename_i h1; rw [ite_eq_right h1]
  split at hok; · cases hok
  rename_i h2; rw [ite_eq_right h2]
  split at hok; · cases hok
  rename_i h3; rw [ite_eq_right h3]
  cases hr1 : readAddr64 (readU8 (readU8 (readU8 bs).rest).rest).rest with
  | none => rw [hr1] at hok; cases hok
  | some p1 =>
    rcases p1 with ⟨spec, s1⟩
    rw [hr1] at hok; dsimp only at hok ⊢
    cases hr2 : readAddr64 s1 with
    | none => rw [hr2] at hok; cases hok
    | some p2 =>
      rcases p2 with ⟨binding, s2⟩
      rw [hr2] at hok; dsimp only at hok ⊢
      cases hr3 : readOptAddr64 s2 with
      | none => rw [hr3] at hok; cases hok
      | some p3 =>
        rcases p3 with ⟨ax, s3⟩
        rw [hr3] at hok; dsimp only at hok ⊢
        cases hr4 : readAddr64 s3 with
        | none => rw [hr4] at hok; cases hok
        | some p4 =>
          rcases p4 with ⟨target, s4⟩
          rw [hr4] at hok; dsimp only at hok ⊢
          cases hr5 : readOptAddr64 s4 with
          | none => rw [hr5] at hok; cases hok
          | some p5 =>
            rcases p5 with ⟨asm, s5⟩
            rw [hr5] at hok; dsimp only at hok ⊢
            set ov := (readU8 (readU8 (readU8 bs).rest).rest).val
            set ba := if (c0Val == 10 || c0Val == 12 || c0Val == 16) = true then 0 else 1
            by_cases hlv : (ov == 12 + ba) = true
            · rw [ite_eq_left hlv] at hok ⊢
              by_cases hbad : (c0Val == 16 + ba) = true
              · rw [ite_eq_left hbad] at hok; cases hok
              · rw [ite_eq_right hbad] at hok ⊢
                cases hr6 : readOptAddr64 s5 with
                | none => rw [hr6] at hok; cases hok
                | some p6 =>
                  rcases p6 with ⟨evOpt, s6⟩
                  rw [hr6] at hok; dsimp only at hok ⊢
                  cases hr7 : readAddr64 s6 with
                  | none => rw [hr7] at hok; cases hok
                  | some p7 =>
                    rcases p7 with ⟨lnk, stop⟩
                    rw [hr7] at hok
                    cases stop with
                    | cons _ _ => cases hok
                    | nil =>
                      simp only [beq_iff_eq] at hlv hbad
                      rcases hc0Cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        simp only [ba, beq_self_eq_true, Bool.true_or, Bool.or_true,
                          Bool.or_false, ↓reduceIte,
                          show (11 == 10) = false from rfl, show (11 == 12) = false from rfl,
                          show (11 == 16) = false from rfl, show (13 == 10) = false from rfl,
                          show (13 == 12) = false from rfl, show (13 == 16) = false from rfl,
                          show (17 == 10) = false from rfl, show (17 == 12) = false from rfl,
                          show (17 == 16) = false from rfl] at hlv hbad
                      all_goals try exact (hbad rfl).elim
                      all_goals try exact (hbad trivial).elim
                      all_goals simp [hlv]
            · rw [ite_eq_right hlv] at hok ⊢
              by_cases hclv : (c0Val == 12 + ba) = true
              · rw [ite_eq_left hclv] at hok; cases hok
              · rw [ite_eq_right hclv] at hok ⊢
                by_cases hmp : (ov == 16 + ba) = true
                · rw [ite_eq_left hmp] at hok ⊢
                  cases hr6 : readAddr64 s5 with
                  | none => rw [hr6] at hok; cases hok
                  | some p6 =>
                    rcases p6 with ⟨ev, stop⟩
                    rw [hr6] at hok
                    cases stop with
                    | cons _ _ => cases hok
                    | nil =>
                      simp only [beq_iff_eq] at hmp hclv
                      rcases hc0Cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        simp only [ba, beq_self_eq_true, Bool.true_or, Bool.or_true,
                          Bool.or_false, ↓reduceIte,
                          show (11 == 10) = false from rfl, show (11 == 12) = false from rfl,
                          show (11 == 16) = false from rfl, show (13 == 10) = false from rfl,
                          show (13 == 12) = false from rfl, show (13 == 16) = false from rfl,
                          show (17 == 10) = false from rfl, show (17 == 12) = false from rfl,
                          show (17 == 16) = false from rfl] at hmp hclv
                      all_goals try exact (hclv rfl).elim
                      all_goals try exact (hclv trivial).elim
                      all_goals simp [hmp]
                · rw [ite_eq_right hmp] at hok ⊢
                  by_cases hmf : (ov == 14 + ba) = true
                  · rw [ite_eq_left hmf] at hok ⊢
                    cases s5 with
                    | cons _ _ => cases hok
                    | nil =>
                      simp only [beq_iff_eq] at hmf hclv
                      rcases hc0Cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
                        simp only [ba, beq_self_eq_true, Bool.true_or, Bool.or_true,
                          Bool.or_false, ↓reduceIte,
                          show (11 == 10) = false from rfl, show (11 == 12) = false from rfl,
                          show (11 == 16) = false from rfl, show (13 == 10) = false from rfl,
                          show (13 == 12) = false from rfl, show (13 == 16) = false from rfl,
                          show (17 == 10) = false from rfl, show (17 == 12) = false from rfl,
                          show (17 == 16) = false from rfl] at hmf hclv
                      all_goals try exact (hclv rfl).elim
                      all_goals try exact (hclv trivial).elim
                      all_goals simp [hmf]
                  · rw [ite_eq_right hmf] at hok; cases hok

/-! ## Section 2: Small representation & stepping helpers -/

set_option hygiene false in
local macro "trace_part" : tactic => `(tactic| (
  intro x hx
  rw [trace]
  repeat first
    | exact hx
    | apply List.mem_cons_of_mem
    | exact List.mem_append_left _ hx
    | apply List.mem_append_right))

/-- Unconditional `StarkIO::read_byte_stream` refinement with the `8 * callBound + 7` byte bound. -/
theorem read_byte_stream_obs {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r :=
  Refine.Outer.read_byte_stream_bounded ob hb

local instance (n : Nat) : Decidable (Canon n) :=
  inferInstanceAs (Decidable (n < 18446744069414584321))

private theorem canon_of_lt256 {k : Nat} (hk : k < 256) : Canon k :=
  lt_of_lt_of_le hk (by decide)

private theorem canon_of_lt32 {k : Nat} (hk : k < 2 ^ 32) : Canon k :=
  lt_of_lt_of_le hk (by decide)

private theorem canon_of_lt56 {k : Nat} (hk : k < 2 ^ 56) : Canon k :=
  lt_of_lt_of_le hk (by decide)

private theorem byteV_ofNat {n : Nat} (hn : n < 256) :
    byteV (UInt8.ofNat n) = (natV n : SourceValue F) := by
  simp [byteV, natV, Nat.mod_eq_of_lt hn]

private theorem field4_byteV : (Value.field 4 : SourceValue F) = byteV 4 := by simp [byteV]
private theorem field15_byteV : (Value.field 15 : SourceValue F) = byteV 15 := by simp [byteV]
private theorem field232_byteV : (Value.field 232 : SourceValue F) = byteV 232 := by simp [byteV]

private theorem stream_cons_step {h h1 : Heap F} {l : List UInt8} {b : UInt8} {s : SourceValue F}
    (hs : Stream h l s)
    (hm : h1 = h ++ [.construct Names.«Lists::Node<Field>» "Cons" [byteV b, s]]) :
    Heap.Extends h h1 ∧ Stream h1 (b :: l) (.ptr (.enum Names.«Lists::Node<Field>») h.length) := by
  subst hm
  exact ⟨Heap.Extends.snoc _ _, stream_cons_snoc hs⟩

private theorem ofBytes_cons_u8 (n : Nat) (hn : n < 256) (l : List UInt8) :
    ofBytes (UInt8.ofNat n :: l) = .cons n (ofBytes l) := by
  simp [ofBytes, Nat.mod_eq_of_lt hn]

private theorem ofBytes_nil : ofBytes ([] : List UInt8) = .nil := rfl

private theorem u64BytesOfU32_one_eq :
    u64V (u64BytesOfU32 1) = (.tuple [.field 1, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] : SourceValue F) := by
  simp [u64V, u64BytesOfU32, natV]

private theorem u64BytesOfU32_two_eq :
    u64V (u64BytesOfU32 2) = (.tuple [.field 2, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] : SourceValue F) := by
  simp [u64V, u64BytesOfU32, natV]

private theorem u64Ok_ofU32_one : U64Ok (u64BytesOfU32 1) := by
  unfold U64Ok u64BytesOfU32; decide
private theorem u64Ok_ofU32_two : U64Ok (u64BytesOfU32 2) := by
  unfold U64Ok u64BytesOfU32; decide

private theorem u64ListAppend_toL (xs ys : U64List) :
    (u64ListAppend xs ys).toL = xs.toL ++ ys.toL := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [u64ListAppend, U64List.toL, ih]

private theorem assertSameLimbs_eq : ∀ {x y : U64List},
    assertSameLimbs x y = 1 → x = y
  | .nil, .nil, _ => rfl
  | .nil, .cons _ _, h => by simp [assertSameLimbs] at h
  | .cons _ _, .nil, h => by simp [assertSameLimbs] at h
  | .cons x xs, .cons y ys, h => by
    by_cases hxy : x = y
    · subst hxy
      simp only [assertSameLimbs, Refine.Mmcs.u64BytesEq_eq, ↓reduceIte, beq_self_eq_true] at h
      exact congrArg (U64List.cons x) (assertSameLimbs_eq h)
    · simp only [assertSameLimbs, Refine.Mmcs.u64BytesEq_eq, hxy, ↓reduceIte,
        show (0 == 1) = false from rfl, Bool.false_eq_true] at h
      cases h

private theorem sameContextBase64_iff (a b : CheckEnvCtx64) :
    assertSameContextBase64 a b = 1 ↔
      a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold assertSameContextBase64
  split_ifs <;> simp_all

private theorem rb_step {l : List UInt8} {s b r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_byte" [s] h (.tuple [b, r]) h' cs) :
    h' = h ∧ ∃ (x : UInt8) (l' : List UInt8), l = x :: l' ∧ b = byteV x ∧ Stream h l' r := by
  obtain ⟨rfl, -, x, l', r', rfl, hv, hs'⟩ := read_byte_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, x, l', rfl, rfl, hs'⟩

private theorem rbtf_step {l : List UInt8} {s b r v : SourceValue F} {h m h' : Heap F}
    {cs1 cs2 : List (Call F)} (hs : Stream h l s)
    (ob1 : ObsFn W "Aggregation::aggr_read_byte" [s] h (.tuple [b, r]) m cs1)
    (ob2 : ObsFn W "UInt8::to_field" [b] m v h' cs2) :
    m = h ∧ h' = h ∧ ∃ (x : UInt8) (l' : List UInt8),
      l = x :: l' ∧ v = natV x.toNat ∧ Stream h l' r := by
  obtain ⟨rfl, x, l', rfl, rfl, hs'⟩ := rb_step hs ob1
  obtain ⟨rfl, rfl, -⟩ := to_field_refines ob2
  exact ⟨rfl, rfl, x, l', rfl, rfl, hs'⟩

private theorem rbeq_step {k : Nat} (hk : k < 256) {l : List UInt8}
    {s b r v : SourceValue F} {h m h' : Heap F} {cs1 cs2 : List (Call F)}
    (hs : Stream h l s)
    (ob1 : ObsFn W "Aggregation::aggr_read_byte" [s] h (.tuple [b, r]) m cs1)
    (ob2 : ObsFn W "UInt8::to_field" [b] m v h' cs2)
    (hv : v = .field (k : F)) :
    m = h ∧ h' = h ∧ ∃ (x : UInt8) (l' : List UInt8),
      l = x :: l' ∧ x.toNat = k ∧ Stream h l' r := by
  obtain ⟨rfl, rfl, x, l', rfl, rfl, hs'⟩ := rbtf_step hs ob1 ob2
  exact ⟨rfl, rfl, x, l', rfl, byte_eq_of_cast hk (Value.field.inj hv), hs'⟩

private theorem ra_step {l : List UInt8} {s a r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_address" [s] h (.tuple [a, r]) h' cs) :
    Heap.Extends h h' ∧ ∃ (addr : Addr64) (l' : List UInt8),
      readAddr64 (ofBytes l) = some (addr, ofBytes l') ∧
      RepAddr64 h' addr a ∧ Stream h' l' r ∧ l'.length + 64 = l.length := by
  obtain ⟨ext, addr, l', a', r', hrd, hv, hra, hs', hlen⟩ := read_address_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  exact ⟨ext, addr, l', hrd, hv.1 ▸ hra, hv.2 ▸ hs', hlen⟩

private theorem go_step {l : List UInt8} {s o r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_get_opt_address" [s] h (.tuple [o, r]) h' cs) :
    Heap.Extends h h' ∧ ∃ (oa : Option Addr64) (l' : List UInt8),
      readOptAddr64 (ofBytes l) = some (oa, ofBytes l') ∧
      RepOptAddr64 h' oa o ∧ Stream h' l' r ∧ l'.length < l.length := by
  obtain ⟨ext, oa, l', o', r', hro, hv, hrep, hs', hlen⟩ := get_opt_address_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  exact ⟨ext, oa, l', hro, hv.1 ▸ hrep, hv.2 ▸ hs', hlen⟩

private theorem aeq1_step {x y v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {d e : Addr64} (hx : RepAddr64 h d x) (hy : RepAddr64 h e y)
    (ob : ObsFn W "B2M16::address64_eq" [x, y] h v h' cs) (hv : v = .field 1) :
    d = e ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := address64_eq_refines hx hy ob
  refine ⟨?_, rfl⟩
  by_contra hne
  rw [hr] at hv
  simp [hne] at hv

private theorem aeq0_step {x y v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {d e : Addr64} (hx : RepAddr64 h d x) (hy : RepAddr64 h e y)
    (ob : ObsFn W "B2M16::address64_eq" [x, y] h v h' cs) (hv : v = .field 0) :
    d ≠ e ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := address64_eq_refines hx hy ob
  refine ⟨fun hde => ?_, rfl⟩
  subst hde
  rw [hr] at hv
  simp at hv

private theorem repOptAddr64_none_val (h : Heap F) :
    RepOptAddr64 h none (.construct Names.«Options::Option<&[Field; 64]>» "None" []) := by
  rw [RepOptAddr64, optNames_eq]

private theorem repOptAddr64_some_val {h : Heap F} {d : Addr64} {p : SourceValue F}
    (hp : RepAddr64 h d p) :
    RepOptAddr64 h (some d) (.construct Names.«Options::Option<&[Field; 64]>» "Some" [p]) :=
  ⟨p, by rw [optNames_eq], hp⟩

private theorem oeq1_step {x y v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {o p : Option Addr64} (hx : RepOptAddr64 h o x) (hy : RepOptAddr64 h p y)
    (ob : ObsFn W "Aggregation::aggr_opt_address_eq" [x, y] h v h' cs) (hv : v = .field 1) :
    o = p ∧ h' = h := by
  obtain ⟨hr, rfl⟩ := opt_address_eq_refines hx hy ob
  refine ⟨?_, rfl⟩
  by_contra hne
  rw [hr] at hv
  simp [hne] at hv

private theorem ueq1_step {x y v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {a b : U64Bytes} (hx : RepU64 h a x) (hy : RepU64 h b y)
    (ob : ObsFn W "UInt64::eq" [x, y] h v h' cs) (hv : v = .field 1) :
    a = b ∧ h' = h := by
  obtain ⟨rfl, ha⟩ := hx
  obtain ⟨rfl, hb⟩ := hy
  obtain ⟨rfl, rfl⟩ := u64_eq ha hb ob.erase
  split_ifs at hv with hab
  · exact ⟨hab, rfl⟩
  · exact absurd (Value.field.inj hv) zero_ne_one

private theorem bit_of_mul {k x y : SourceValue F}
    (sub : evalBinOp .sub k (.field 1) = .ok x)
    (mul : evalBinOp .mul k x = .ok y) (eq : y = .field 0) :
    ∃ b : Bool, k = .field (if b then 1 else 0) := by
  cases k <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at sub
  subst x y
  simp only [evalBinOp, Except.ok.injEq, Value.field.injEq, mul_eq_zero, sub_eq_zero] at mul
  rcases mul with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private theorem either_nat_of_mul {n a b : Nat} (hn : Canon n) (ha : Canon a) (hb : Canon b)
    {vx vy vp : SourceValue F}
    (hsa : evalBinOp .sub (natV n) (.field (a : F)) = .ok vx)
    (hsb : evalBinOp .sub (natV n) (.field (b : F)) = .ok vy)
    (hmul : evalBinOp .mul vx vy = .ok vp) (hz : vp = .field 0) :
    n = a ∨ n = b := by
  obtain rfl := sub_ok hsa
  obtain rfl := sub_ok hsb
  obtain rfl := mul_ok hmul
  rcases mul_eq_zero.mp (Value.field.inj hz) with h1 | h2
  · exact Or.inl (natV_inj hn ha (congrArg Value.field (sub_eq_zero.mp h1)))
  · exact Or.inr (natV_inj hn hb (congrArg Value.field (sub_eq_zero.mp h2)))

private theorem natV_sub_one {n : Nat} {v : SourceValue F}
    (h : evalBinOp .sub (natV (n + 1)) (.field 1) = .ok v) : v = natV n := by
  obtain rfl := sub_ok h
  simp [natV]

private theorem natV_add_one {n : Nat} {v : SourceValue F}
    (h : evalBinOp .add (natV n) (.field 1) = .ok v) : v = natV (n + 1) := by
  obtain rfl := add_ok h
  simp [natV]

private theorem one_add_natV {n : Nat} {v : SourceValue F}
    (h : evalBinOp .add (.field 1) (natV n) = .ok v) : v = natV (1 + n) := by
  obtain rfl := add_ok h
  simp [natV]

private theorem repU64_cons_inv {h : Heap F} {xs : U64List} {v x r : SourceValue F}
    (hv : RepU64List h xs v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<[Field; 8]>» "Cons" [x, r])) :
    ∃ (w : U64Bytes) (ws : U64List), xs = .cons w ws ∧ RepU64 h w x ∧ RepU64List h ws r := by
  rw [← u64NodeEnum_eq] at ld
  obtain ⟨w, tl, htl, hw, hrest⟩ := repList_cons_inv hv ld
  cases xs with
  | nil => simp [U64List.toL] at htl
  | cons a ar =>
    simp only [U64List.toL, List.cons.injEq] at htl
    obtain ⟨rfl, rfl⟩ := htl
    exact ⟨a, ar, rfl, hw, hrest⟩

private theorem repU64_nil_inv {h : Heap F} {xs : U64List} {v : SourceValue F}
    (hv : RepU64List h xs v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<[Field; 8]>» "Nil" [])) :
    xs = .nil := by
  rw [← u64NodeEnum_eq] at ld
  have hnil := repList_nil_inv hv ld
  cases xs with
  | nil => rfl
  | cons _ _ => simp [U64List.toL] at hnil

private theorem wordsV_eq_digestWV (w : Digest32Words) : wordsV w = digestWV w := rfl

/-- Unconditional 64-byte `Aggregation::aggr_load_preimage` refinement (bound `8 * callBound + 7`). -/
theorem load_preimage_obs {dg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      dg = wordsV (b2m16KeyDigest l) ∧ checkPreimageDigest64 (b2m16KeyDigest l) (ofBytes l) = 1 := by
  obtain ⟨ext, l, hlen, st, heq⟩ := load_preimage_bounded ob hb
  refine ⟨ext, l, hlen, st, heq, ?_⟩
  rw [checkPreimageDigest64, b2m16KeyDigest_ofBytes, digest32WordsEq_self]

/-- Unconditional 64-byte `Aggregation::aggr_load_preimage_addr` refinement: returns a stream of
bytes whose full 64-byte `B2M16` address equals `a`. -/
theorem load_preimage_addr_obs {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_load_preimage_addr" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      b2m16Addr l = a := by
  cases «Aggregation::aggr_load_preimage_addr».obs ob
  rename_i hpk _ _ hrb hbta haeq haeq1 hr hh trace
  obtain ⟨-, rfl⟩ := aggr_pack_address_spec hx hpk.erase
  obtain ⟨e1, l, hlen, st⟩ := read_byte_stream_obs hrb (hb.mono (by trace_part))
  obtain ⟨e2, haddr⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hlen (by decide)) st hbta
  obtain ⟨heq, rfl⟩ := aeq1_step haddr (hx.mono (e1.trans e2)) haeq haeq1
  subst hr hh
  exact ⟨e1.trans e2, l, hlen, stream_mono e2 st, heq⟩

/-- Unconditional 64-byte `Aggregation::aggr_load_canonical_tree` refinement. -/
theorem load_canonical_tree_obs {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckCanonicalTree64 a (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r :=
  load_canonical_tree_bounded hx ob hb

/-- Unconditional 64-byte `Aggregation::aggr_load_optional_tree` refinement. -/
theorem load_optional_tree_obs {o : Option Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepOptAddr64 h o x)
    (ob : ObsFn W "Aggregation::aggr_load_optional_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckOptionalTree64 o (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r :=
  load_optional_tree_bounded hx ob hb

/-- Unconditional 64-byte `Aggregation::aggr_assert_axioms_merge` refinement. -/
theorem assert_axioms_merge_obs {l m o : Option Addr64} {x y z r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepOptAddr64 h l x) (hy : RepOptAddr64 h m y)
    (hz : RepOptAddr64 h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge64 l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 :=
  assert_axioms_merge_bounded hx hy hz ob hb

/-! ## Section 3: Representation relations for 64-byte dynamic-link & eval-assumption options -/

/-- Deployed `Aggregation::AggrOptBridge` holding 64-byte mirror `OptBridge64`. -/
def RepOptBridge64 (h : Heap F) : OptBridge64 → SourceValue F → Prop
  | .noBridge, v => v = .construct "Aggregation::AggrOptBridge" "NoBridge" []
  | .someBridge sp bn tg cd ct, v =>
    ∃ spv bnv tgv cdv ctv,
      v = .construct "Aggregation::AggrOptBridge" "SomeBridge" [spv, bnv, tgv, cdv, ctv] ∧
      RepAddr64 h sp spv ∧ RepAddr64 h bn bnv ∧ RepAddr64 h tg tgv ∧
      RepU64 h cd cdv ∧ RepAddr64 h ct ctv

/-- `RepOptBridge64` is monotone under heap extension. -/
theorem RepOptBridge64.mono {h₁ h₂ : Heap F} {o : OptBridge64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepOptBridge64 h₁ o v) : RepOptBridge64 h₂ o v := by
  cases o with
  | noBridge => exact r
  | someBridge =>
    obtain ⟨spv, bnv, tgv, cdv, ctv, rfl, h1, h2, h3, h4, h5⟩ := r
    exact ⟨spv, bnv, tgv, cdv, ctv, rfl, h1.mono ext, h2.mono ext, h3.mono ext,
      h4, h5.mono ext⟩

/-- Deployed `Aggregation::AggrOptCircuitRef` holding 64-byte mirror `OptCircuitRef64`. -/
def RepOptCircuitRef64 (h : Heap F) : OptCircuitRef64 → SourceValue F → Prop
  | .noCircuitRef, v => v = .construct "Aggregation::AggrOptCircuitRef" "NoCircuitRef" []
  | .someCircuitRef vk en, v =>
    ∃ vkv env, v = .construct "Aggregation::AggrOptCircuitRef" "SomeCircuitRef" [vkv, env] ∧
      RepAddr64 h vk vkv ∧ RepU64 h en env

/-- `RepOptCircuitRef64` is monotone under heap extension. -/
theorem RepOptCircuitRef64.mono {h₁ h₂ : Heap F} {o : OptCircuitRef64} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepOptCircuitRef64 h₁ o v) : RepOptCircuitRef64 h₂ o v := by
  cases o with
  | noCircuitRef => exact r
  | someCircuitRef =>
    obtain ⟨vkv, env, rfl, h1, h2⟩ := r
    exact ⟨vkv, env, rfl, h1.mono ext, h2⟩

/-! ## Section 4: Reference-world (`W`) refinements of 64-byte `Aggregation` helpers -/

/-- `Aggregation::aggr_pack_address` packs bytes `0..31` of a represented 64-byte address into
`addrWords a.toList` with canonical words and no heap allocation. -/
theorem pack_address_refines {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_pack_address" [x] h r h' cs) :
    h' = h ∧ r = digestWV (addrWords a.toList) ∧ DigestCanon (addrWords a.toList) := by
  obtain ⟨hr, hh⟩ := aggr_pack_address_spec hx ob.erase
  exact ⟨hh, by rw [hr, wordsV_eq_digestWV], addrWords_canon a.toList⟩

/-- `Aggregation::aggr_assert_same_context` establishes `assertSameContext64 c d = 1`
(full equality `c = d`) without allocating. -/
theorem assert_same_context_refines {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {c d : CheckEnvCtx64} (hx : RepCtx64 h c x) (hy : RepCtx64 h d y)
    (ob : ObsFn W "Aggregation::aggr_assert_same_context" [x, y] h r h' cs) :
    assertSameContext64 c d = 1 ∧ c = d ∧ h' = h := by
  cases «Aggregation::aggr_assert_same_context».obs ob
  rename_i ex ey ev1 e1 ev2 e2 ev3 e3 ev _ hh _
  obtain ⟨sa, ba, oa, rfl, hsa, hba, hoa, hca⟩ := hx
  obtain ⟨sb, bb, ob', rfl, hsb, hbb, hob, hcb⟩ := hy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ex ey
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ex
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ey
  obtain ⟨hs, rfl⟩ := aeq1_step hsa hsb ev1 e1
  obtain ⟨hb, rfl⟩ := aeq1_step hba hbb ev2 e2
  obtain ⟨ho, rfl⟩ := oeq1_step hoa hob ev3 e3
  have hv : c.validator = d.validator := natV_inj hca hcb ev
  have hcd : c = d := by
    cases c; cases d; simp only [CheckEnvCtx64.mk.injEq]; exact ⟨hs, hb, ho, hv⟩
  subst hcd hh
  exact ⟨by simp [assertSameContext64, assertSameContextBase64, optAddr64Eq], rfl, rfl⟩

/-- `Aggregation::aggr_parse_binding` on a fully consumed stream refines `parseBinding64`. -/
theorem parse_binding_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_binding" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseBinding64 (ofBytes l)).ok = 1 ∧
      ∃ sp bn : SourceValue F, r = .tuple [sp, bn] ∧
        RepAddr64 h' (parseBinding64 (ofBytes l)).spec sp ∧
        RepAddr64 h' (parseBinding64 (ofBytes l)).binding bn := by
  cases «Aggregation::aggr_parse_binding».obs ob
  rename_i rb0 tf0 e0 rb1 tf1 e1 rbf tff ef rbv tfv ev ra1 ra2 ld hr hh _
  obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
  obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
  obtain ⟨rfl, rfl, bf, lf, rfl, hbf, sf⟩ := rbeq_step (by decide) s1 rbf tff ef
  obtain ⟨rfl, rfl, bv, lv, rfl, hbv, sv⟩ := rbeq_step (by decide) sf rbv tfv ev
  obtain ⟨ext1, a1, l4, rd1, ha1, s4, -⟩ := ra_step sv ra1
  obtain ⟨ext2, a2, l5, rd2, ha2, s5, -⟩ := ra_step s4 ra2
  obtain rfl := stream_nil_inv s5 ld
  subst hr hh
  have key : parseBinding64 (ofBytes (b0 :: b1 :: bf :: bv :: lv)) =
      { ok := 1, spec := a1, binding := a2 } := by
    simp [parseBinding64, readU8_ofBytes_cons, hb0, hb1, hbf, hbv, rd1, rd2, ofBytes_nil]
  rw [key]
  exact ⟨ext1.trans ext2, rfl, _, _, rfl, ha1.mono ext2, ha2⟩

/-- `Aggregation::aggr_parse_catalog` on a fully consumed stream refines `parseCatalog64`. -/
theorem parse_catalog_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_catalog" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseCatalog64 (ofBytes l)).ok = 1 ∧
      RepAddr64 h' (parseCatalog64 (ofBytes l)).members r := by
  cases «Aggregation::aggr_parse_catalog».obs ob
  rename_i rb0 tf0 e0 rb1 tf1 e1 rbf tff ef rbv tfv ev ra1 ld hr hh _
  obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
  obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
  obtain ⟨rfl, rfl, bf, lf, rfl, hbf, sf⟩ := rbeq_step (by decide) s1 rbf tff ef
  obtain ⟨rfl, rfl, bv, lv, rfl, hbv, sv⟩ := rbeq_step (by decide) sf rbv tfv ev
  obtain ⟨ext1, a1, l4, rd1, ha1, s4, -⟩ := ra_step sv ra1
  obtain rfl := stream_nil_inv s4 ld
  subst hr hh
  have key : parseCatalog64 (ofBytes (b0 :: b1 :: bf :: bv :: lv)) =
      { ok := 1, members := a1 } := by
    simp [parseCatalog64, readU8_ofBytes_cons, hb0, hb1, hbf, hbv, rd1, ofBytes_nil]
  rw [key]
  exact ⟨ext1, rfl, ha1⟩

/-- `Aggregation::aggr_parse_check` on a fully consumed stream refines `parseCheck64`. -/
theorem parse_check_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseCheck64 (ofBytes l)).ok = 1 ∧
      ((parseCheck64 (ofBytes l)).ctx.validator = 3 ∨
        (parseCheck64 (ofBytes l)).ctx.validator = 4) ∧
      ∃ cv rv av : SourceValue F, r = .tuple [cv, rv, av] ∧
        RepCtx64 h' (parseCheck64 (ofBytes l)).ctx cv ∧
        RepAddr64 h' (parseCheck64 (ofBytes l)).root rv ∧
        RepOptAddr64 h' (parseCheck64 (ofBytes l)).assumptions av := by
  cases «Aggregation::aggr_parse_check».obs ob
  rename_i rbt tft et rbf tff ef rbv tfv s3 s4 hm hz ra1 ra2 go1 ra3 go2 ld hr hh _
  obtain ⟨rfl, rfl, bt, lt, rfl, hbt, st⟩ := rbeq_step (by decide) hs rbt tft et
  obtain ⟨rfl, rfl, bf, lf, rfl, hbf, sf⟩ := rbeq_step (by decide) st rbf tff ef
  obtain ⟨rfl, rfl, bv, lv, rfl, rfl, sv⟩ := rbtf_step sf rbv tfv
  have hv34 := either_nat_of_mul (canon_of_lt256 bv.toNat_lt) (by decide) (by decide) s3 s4 hm hz
  obtain ⟨e1, a1, l4, rd1, ha1, s4', -⟩ := ra_step sv ra1
  obtain ⟨e2, a2, l5, rd2, ha2, s5, -⟩ := ra_step s4' ra2
  obtain ⟨e3, o1, l6, ro1, ho1, s6, -⟩ := go_step s5 go1
  obtain ⟨e4, a3, l7, rd3, ha3, s7, -⟩ := ra_step s6 ra3
  obtain ⟨e5, o2, l8, ro2, ho2, s8, -⟩ := go_step s7 go2
  obtain rfl := stream_nil_inv s8 ld
  subst hr hh
  have key : parseCheck64 (ofBytes (bt :: bf :: bv :: lv)) =
      ⟨1, ⟨a1, a2, o1, bv.toNat⟩, a3, o2⟩ := by
    rcases hv34 with h3 | h3 <;>
      simp [parseCheck64, readU8_ofBytes_cons, hbt, hbf, h3, rd1, rd2, ro1, rd3, ro2,
        ofBytes_nil]
  rw [key]
  refine ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), rfl, hv34, _, _, _, rfl,
    ⟨_, _, _, rfl, ha1.mono (e2.trans (e3.trans (e4.trans e5))),
      ha2.mono (e3.trans (e4.trans e5)), ho1.mono (e4.trans e5), canon_of_lt256 bv.toNat_lt⟩,
    ha3.mono e5, ho2⟩

/-- `Aggregation::aggr_is_class_role` matches `aggrIsClassRole` on canonical field indices. -/
theorem is_class_role_refines {i : Nat} (hi : Canon i) {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (ob : ObsFn W "Aggregation::aggr_is_class_role" [natV i] h r h' cs) :
    h' = h ∧ r = natV (aggrIsClassRole i) := by
  have neq : ∀ {k : Nat}, (natV i : SourceValue F) ≠ .field (k : F) → i ≠ k := fun hne heq =>
    hne (by rw [heq])
  have eqk : ∀ {k : Nat}, Canon k → (natV i : SourceValue F) = .field (k : F) → i = k :=
    fun hk heq => natV_inj hi hk heq
  cases «Aggregation::aggr_is_class_role».obs ob with
  | other =>
    rename_i n0 n1 n2 n29 n30 n31 n36 n37 n38 n39 n40 n56 n57 hr hh _
    subst hr hh
    have h0 := neq (k := 0) n0; have h1 := neq (k := 1) n1; have h2 := neq (k := 2) n2
    have h29 := neq (k := 29) n29; have h30 := neq (k := 30) n30; have h31 := neq (k := 31) n31
    have h36 := neq (k := 36) n36; have h37 := neq (k := 37) n37; have h38 := neq (k := 38) n38
    have h39 := neq (k := 39) n39; have h40 := neq (k := 40) n40
    have h56 := neq (k := 56) n56; have h57 := neq (k := 57) n57
    exact ⟨rfl, by simp [aggrIsClassRole, h0, h1, h2, h29, h30, h31, h36, h37, h38, h39, h40, h56, h57]⟩
  | _ =>
    rename_i hv hr hh _
    subst hr hh
    have := eqk (by decide) hv
    subst this
    exact ⟨rfl, rfl⟩

/-- `Aggregation::aggr_class_walk` matches `aggrClassWalk64` for canonical `i` and `rem`. -/
theorem class_walk_refines : ∀ (rem : Nat) {i : Nat} {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon (i + rem) → Stream h l s →
    ObsFn W "Aggregation::aggr_class_walk" [s, natV i, natV rem] h r h' cs →
    Heap.Extends h h' ∧ (aggrClassWalk64 (ofBytes l) i rem).ok = 1 ∧
      RepAL64 h' (aggrClassWalk64 (ofBytes l) i rem).val r ∧
      (aggrClassWalk64 (ofBytes l) i rem).val.length ≤ rem
  | 0, i, l, s, r, h, h', cs, _, _, ob => by
    cases «Aggregation::aggr_class_walk».obs ob with
    | n0 =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.snoc _ _, rfl, repAL64_store_nil h, Nat.le_refl 0⟩
    | other_n1 => rename_i hne _ _ _ _ _ _ _ _ _ _ _; exact absurd rfl hne
    | other_other => rename_i hne _ _ _ _ _ _ _ _ _ _ _ _; exact absurd rfl hne
  | rem + 1, i, l, s, r, h, h', cs, hcan, hs, ob => by
    have hi : Canon i := lt_of_le_of_lt (Nat.le_add_right i (rem + 1)) hcan
    have hnext : Canon ((i + 1) + rem) := by rwa [show (i + 1) + rem = i + (rem + 1) by omega]
    cases «Aggregation::aggr_class_walk».obs ob with
    | n0 =>
      rename_i hz _ _ _
      have := natV_inj (lt_of_le_of_lt (Nat.le_add_left _ _) hcan) (by decide : Canon 0) hz
      omega
    | other_n1 =>
      rename_i _ rb tf heq ra hadd hsub rec hcr hr hh _
      obtain ⟨rfl, rfl, b, l1, rfl, rfl, s1⟩ := rbtf_step hs rb tf
      have hbi : b.toNat = i := natV_inj (canon_of_lt256 b.toNat_lt) hi heq
      obtain ⟨e1, a, l2, rd, ha, s2, -⟩ := ra_step s1 ra
      obtain rfl := natV_add_one hadd
      obtain rfl := natV_sub_one hsub
      obtain ⟨e2, hok, hrep, hlen⟩ := class_walk_refines rem hnext s2 rec
      obtain ⟨rfl, hcr1⟩ := is_class_role_refines hi hcr
      have hrole1 : aggrIsClassRole i = 1 := by
        have h01 : aggrIsClassRole i = 0 ∨ aggrIsClassRole i = 1 := by
          unfold aggrIsClassRole; split_ifs <;> simp
        exact eq_one_of_natV h01 hcr1.symm
      subst hr hh
      have hkey : aggrClassWalk64 (ofBytes (b :: l1)) i (rem + 1) =
          { ok := 1, val := a :: (aggrClassWalk64 (ofBytes l2) (i + 1) rem).val,
            rest := (aggrClassWalk64 (ofBytes l2) (i + 1) rem).rest } := by
        rw [aggrClassWalk64.eq_def]
        simp [readU8_ofBytes_cons, hbi, rd, hok, hrole1]
      rw [hkey]
      exact ⟨e1.trans (e2.trans (Heap.Extends.snoc _ _)), rfl,
        repAL64_store_cons (ha.mono e2) hrep, by simp; omega⟩
    | other_other =>
      rename_i _ rb tf heq ra hadd hsub rec hcr hne hr hh _
      obtain ⟨rfl, rfl, b, l1, rfl, rfl, s1⟩ := rbtf_step hs rb tf
      have hbi : b.toNat = i := natV_inj (canon_of_lt256 b.toNat_lt) hi heq
      obtain ⟨e1, a, l2, rd, -, s2, -⟩ := ra_step s1 ra
      obtain rfl := natV_add_one hadd
      obtain rfl := natV_sub_one hsub
      obtain ⟨e2, hok, hrep, hlen⟩ := class_walk_refines rem hnext s2 rec
      obtain ⟨rfl, rfl⟩ := is_class_role_refines hi hcr
      have hrole0 : aggrIsClassRole i ≠ 1 := fun h1 => hne (by rw [h1]; rfl)
      subst hr hh
      have hkey : aggrClassWalk64 (ofBytes (b :: l1)) i (rem + 1) =
          aggrClassWalk64 (ofBytes l2) (i + 1) rem := by
        rw [aggrClassWalk64.eq_def]
        simp [readU8_ofBytes_cons, hbi, rd, hok, hrole0]
      rw [hkey]
      exact ⟨e1.trans e2, hok, hrep, by omega⟩

/-- `Aggregation::aggr_put_addresses` prepends every 64-byte address onto `tail`,
matching `putAddresses64`. -/
theorem put_addresses_refines : ∀ (L : List Addr64) {tl : List UInt8}
    {xv tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAL64 h L xv → Stream h tl tv →
    ObsFn W "Aggregation::aggr_put_addresses" [xv, tv] h r h' cs →
    Heap.Extends h h' ∧ ∃ out : List UInt8,
      ofBytes out = putAddresses64 L (ofBytes tl) ∧
      out.length = 64 * L.length + tl.length ∧ Stream h' out r
  | [], tl, xv, tv, r, h, h', cs, hx, ht, ob => by
    cases «Aggregation::aggr_put_addresses».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.refl _, tl, rfl, by simp, ht⟩
    | Cons =>
      rename_i ld _ _ _
      obtain ⟨_, _, he, -, -⟩ := repAL64_cons hx ld
      cases he
  | d :: D, tl, xv, tv, r, h, h', cs, hx, ht, ob => by
    cases «Aggregation::aggr_put_addresses».obs ob with
    | Nil =>
      rename_i ld _ _ _
      cases repAL64_nil hx ld
    | Cons =>
      rename_i ld rec pa _
      obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hx ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨e1, mid, hmid, hmlen, hms⟩ := put_addresses_refines D hD ht rec
      obtain ⟨e2, hos⟩ := put_address_refines (hd.mono e1) hms pa
      refine ⟨e1.trans e2, d.toList ++ mid, ?_, ?_, hos⟩
      · simp only [putAddresses64, putAddr64, ← hmid, bytesOnto_ofBytes]
      · simp [hmlen]; omega

/-- `Aggregation::aggr_binding_class` matches `aggrBindingClass64` on the preimage bytes read. -/
theorem binding_class_refines {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_binding_class" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ bb : List UInt8,
      (aggrBindingClass64 a (ofBytes bb)).ok = 1 ∧
      RepAddr64 h' (aggrBindingClass64 a (ofBytes bb)).cls r := by
  cases «Aggregation::aggr_binding_class».obs ob
  rename_i hld rb0 tf0 e0 rb1 tf1 e1 rbv rbc tfc ec hcw hnil hpa hm2 hm1 hbta trace
  obtain ⟨eLd, bb, -, sbb, haddrEq⟩ := load_preimage_addr_obs hx hld (hb.mono (by trace_part))
  obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) sbb rb0 tf0 e0
  obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
  obtain ⟨rfl, bv, lv, rfl, -, sv⟩ := rb_step s1 rbv
  obtain ⟨rfl, rfl, bc, lc, rfl, hbc, sc⟩ := rbeq_step (by decide) sv rbc tfc ec
  obtain ⟨e2, hwalk, hrep, hlen⟩ := class_walk_refines 108 (i := 0) (by decide) sc hcw
  subst hnil
  obtain ⟨e3, body, hbody, hblen, hsb⟩ := put_addresses_refines
    (aggrClassWalk64 (ofBytes lc) 0 108).val
    (repAL64_mono (Heap.Extends.snoc _ _) hrep) (stream_nil_snoc _) hpa
  rw [field4_byteV] at hm1
  rw [field232_byteV] at hm2
  obtain ⟨e4, hs1⟩ := stream_cons_step hsb hm1
  obtain ⟨e5, hs2⟩ := stream_cons_step hs1 hm2
  obtain ⟨e6, hres⟩ := bytes_to_addr_b2m16_refines (by simp [hblen]; omega) hs2 hbta
  have hck : b2m16BytesToAddr (ofBytes (b0 :: b1 :: bv :: bc :: lc)) = a := by
    rw [b2m16BytesToAddr_ofBytes]; exact haddrEq
  have hkey : aggrBindingClass64 a (ofBytes (b0 :: b1 :: bv :: bc :: lc)) =
      { ok := 1, cls := b2m16BytesToAddr (.cons 232 (.cons 4
          (putAddresses64 (aggrClassWalk64 (ofBytes lc) 0 108).val .nil))) } := by
    simp [aggrBindingClass64, hck, readU8_ofBytes_cons, hb0, hb1, hbc, hwalk]
  refine ⟨eLd.trans (e2.trans ((Heap.Extends.snoc _ _).trans (e3.trans (e4.trans (e5.trans e6))))),
    b0 :: b1 :: bv :: bc :: lc, ?_, ?_⟩
  · rw [hkey]
  · rw [hkey]
    have hcls : b2m16Addr ((232 : UInt8) :: (4 : UInt8) :: body) =
        b2m16BytesToAddr (.cons 232 (.cons 4
          (putAddresses64 (aggrClassWalk64 (ofBytes lc) 0 108).val .nil))) := by
      rw [← b2m16BytesToAddr_ofBytes]
      simp only [ofBytes, hbody,
        show (232 : UInt8).toNat = 232 from rfl, show (4 : UInt8).toNat = 4 from rfl]
    rwa [← hcls]

/-- `Aggregation::aggr_context_class` accepts only validators `3` and `5` and matches
`aggrContextClass64`. -/
theorem context_class_refines {c : CheckEnvCtx64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepCtx64 h c x)
    (ob : ObsFn W "Aggregation::aggr_context_class" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ (c.validator = 3 ∨ c.validator = 5) ∧ ∃ bb : List UInt8,
      (aggrContextClass64 c (ofBytes bb)).ok = 1 ∧
      RepAddr64 h' (aggrContextClass64 c (ofBytes bb)).cls r := by
  obtain ⟨sp, bn, oa, rfl, -, hbn, -, hcv⟩ := hx
  cases «Aggregation::aggr_context_class».obs ob with
  | n5 =>
    rename_i ex _ _ _ _ hr hh _
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ex
    obtain ⟨rfl, rfl, rfl, hv⟩ := ex
    have hv5 : c.validator = 5 := natV_inj hcv (by decide) hv
    subst hr hh
    exact ⟨Heap.Extends.refl _, Or.inr hv5, [], by simp [aggrContextClass64, hv5],
      by simpa [aggrContextClass64, hv5] using hbn⟩
  | other =>
    rename_i ex s3 s5 hm hz hne hbc trace
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ex
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ex
    have hv35 := either_nat_of_mul hcv (by decide) (by decide) s3 s5 hm hz
    have hv3 : c.validator = 3 := hv35.resolve_right fun h5 => hne (by rw [h5]; rfl)
    obtain ⟨ext, bb, hok, hrep⟩ := binding_class_refines hbn hbc (hb.mono (by trace_part))
    exact ⟨ext, Or.inl hv3, bb, by simpa [aggrContextClass64, hv3] using hok,
      by simpa [aggrContextClass64, hv3] using hrep⟩

/-- `Aggregation::aggr_catalog_part` accepts either an unconditional `CheckEnv` claim with
validator `3` or `5` (singleton member `b2m16Addr pre`) or a `Catalog` claim with a
canonical sorted member tree, matching `aggrCatalogPart64`. -/
theorem catalog_part_refines {dg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_catalog_part" [dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (pre tb : List UInt8) (L : List Addr64),
      dg = wordsV (b2m16KeyDigest pre) ∧
      aggrCatalogPart64 (b2m16KeyDigest pre) (ofBytes pre) (ofBytes tb) = ⟨1, L, .nil⟩ ∧
      RepAL64 h' L r ∧
      (((parseCheckEnv64 (ofBytes pre)).ok = 1 ∧
          ((parseCheckEnv64 (ofBytes pre)).ctx.validator = 3 ∨
            (parseCheckEnv64 (ofBytes pre)).ctx.validator = 5) ∧
          (parseCheckEnv64 (ofBytes pre)).assumptions = none ∧
          L = [b2m16Addr pre]) ∨
        ((parseCatalog64 (ofBytes pre)).ok = 1 ∧
          aggrCheckCanonicalTree64 (parseCatalog64 (ofBytes pre)).members (ofBytes tb) =
            ⟨1, L, .nil⟩)) := by
  cases «Aggregation::aggr_catalog_part».obs ob with
  | n229 =>
    rename_i hld rb tf hpc s3 s5 hm hz hoeq hoeq1 hr hh hbta hnil trace
    obtain ⟨e1, pre, hplen, spre, hdg, hck⟩ := load_preimage_obs hld (hb.mono (by trace_part))
    obtain ⟨rfl, rfl, b, l', rfl, hb229, -⟩ := rbeq_step (k := 229) (by decide) spre rb tf rfl
    obtain ⟨e2, hok, cv, rv, av, hv, hctx, -, hasm⟩ := parse_check_env_refines spre hpc
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
    obtain ⟨hcv_eq, -, rfl⟩ := hv
    obtain ⟨sp, bn, oa, hcv', -, -, -, hvc⟩ := hctx
    rw [hcv'] at hcv_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcv_eq
    obtain ⟨-, -, -, rfl⟩ := hcv_eq
    have hv35 := either_nat_of_mul hvc (by decide) (by decide) s3 s5 hm hz
    obtain ⟨han, rfl⟩ := oeq1_step hasm (repOptAddr64_none_val _) hoeq hoeq1
    obtain ⟨e3, haddr⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hplen (by decide))
      (stream_mono e2 spre) hbta
    subst hnil hr hh
    refine ⟨e1.trans (e2.trans (e3.trans ((Heap.Extends.snoc _ _).trans
      (Heap.Extends.snoc _ _)))), b :: l', [], [b2m16Addr (b :: l')], hdg, ?_, ?_,
      Or.inl ⟨hok, hv35, han, rfl⟩⟩
    · rcases hv35 with h3 | h3 <;>
        simp [aggrCatalogPart64, hck, readU8_ofBytes_cons, hb229, hok, h3, han, optAddr64Eq,
          b2m16BytesToAddr_ofBytes]
    · exact repAL64_store_cons (haddr.mono (Heap.Extends.snoc _ _)) (repAL64_store_nil _)
  | other =>
    rename_i hld rb tf hne hpcat hlt trace
    obtain ⟨e1, pre, -, spre, hdg, hck⟩ := load_preimage_obs hld (hb.mono (by trace_part))
    obtain ⟨rfl, rfl, b, l', rfl, rfl, -⟩ := rbtf_step spre rb tf
    have hbne : b.toNat ≠ 229 := fun h => hne (by rw [h]; rfl)
    obtain ⟨e2, hok, hmem⟩ := parse_catalog_refines spre hpcat
    obtain ⟨e3, tb, L, htree, hrep⟩ := load_canonical_tree_obs hmem hlt
      (hb.mono (by trace_part))
    refine ⟨e1.trans (e2.trans e3), b :: l', tb, L, hdg, ?_, hrep, Or.inr ⟨hok, htree⟩⟩
    simp [aggrCatalogPart64, hck, readU8_ofBytes_cons, hbne, hok, htree]

/-! ### Scalar readers and 64-byte dynamic-link helpers -/

/-- `Aggregation::aggr_read_u16_le` refines `readU16LE` with value `< 2^16`. -/
theorem read_u16_le_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u16_le" [s] h r h' cs) :
    h' = h ∧ ∃ (v : Nat) (l' : List UInt8) (rest : SourceValue F),
      v < 2 ^ 16 ∧ readU16LE (ofBytes l) = { ok := 1, val := v, rest := ofBytes l' } ∧
      r = .tuple [natV v, rest] ∧ Stream h l' rest ∧ l'.length + 2 = l.length := by
  cases «Aggregation::aggr_read_u16_le».obs ob
  rename_i rb0 rb1 hr tf0 tf1 hm ha hh _
  obtain ⟨rfl, b0, l1, rfl, rfl, s1⟩ := rb_step hs rb0
  obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf0
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1
  obtain rfl := mul_ok hm
  obtain rfl := add_ok ha
  subst hr hh
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  refine ⟨rfl, b0.toNat + b1.toNat * 256, l2, _, by omega, ?_, ?_, s2, by simp⟩
  · simp [readU16LE, ofBytes]; omega
  · simp only [natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
    push_cast; ring

/-- `Aggregation::aggr_read_u24_le` refines `aggrReadU24LE` with value `< 2^24`. -/
theorem read_u24_le_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u24_le" [s] h r h' cs) :
    h' = h ∧ ∃ (v : Nat) (l' : List UInt8) (rest : SourceValue F),
      v < 2 ^ 24 ∧ aggrReadU24LE (ofBytes l) = { ok := 1, val := v, rest := ofBytes l' } ∧
      r = .tuple [natV v, rest] ∧ Stream h l' rest ∧ l'.length + 3 = l.length := by
  cases «Aggregation::aggr_read_u24_le».obs ob
  rename_i rb0 rb1 rb2 hr tf0 tf1 hm1 ha1 tf2 hm2 ha2 hh _
  obtain ⟨rfl, b0, l1, rfl, rfl, s1⟩ := rb_step hs rb0
  obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
  obtain ⟨rfl, b2, l3, rfl, rfl, s3⟩ := rb_step s2 rb2
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf0
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1
  obtain rfl := mul_ok hm1; obtain rfl := add_ok ha1
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf2
  obtain rfl := mul_ok hm2; obtain rfl := add_ok ha2
  subst hr hh
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt
  refine ⟨rfl, b0.toNat + b1.toNat * 256 + b2.toNat * 65536, l3, _, by omega, ?_, ?_, s3, by simp⟩
  · simp [aggrReadU24LE, ofBytes, h0, h1, h2]
  · simp only [natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
    push_cast; ring

/-- `Aggregation::aggr_read_u32_le` refines `readU32LE` with value `< 2^32`. -/
theorem read_u32_le_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u32_le" [s] h r h' cs) :
    h' = h ∧ ∃ (v : Nat) (l' : List UInt8) (rest : SourceValue F),
      v < 2 ^ 32 ∧ readU32LE (ofBytes l) = { ok := 1, val := v, rest := ofBytes l' } ∧
      r = .tuple [natV v, rest] ∧ Stream h l' rest ∧ l'.length + 4 = l.length := by
  cases «Aggregation::aggr_read_u32_le».obs ob
  rename_i rb0 rb1 rb2 rb3 hr tf0 tf1 hm1 ha1 tf2 hm2 ha2 tf3 hm3 ha3 hh _
  obtain ⟨rfl, b0, l1, rfl, rfl, s1⟩ := rb_step hs rb0
  obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
  obtain ⟨rfl, b2, l3, rfl, rfl, s3⟩ := rb_step s2 rb2
  obtain ⟨rfl, b3, l4, rfl, rfl, s4⟩ := rb_step s3 rb3
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf0
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1
  obtain rfl := mul_ok hm1; obtain rfl := add_ok ha1
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf2
  obtain rfl := mul_ok hm2; obtain rfl := add_ok ha2
  obtain ⟨rfl, rfl, -⟩ := to_field_refines tf3
  obtain rfl := mul_ok hm3; obtain rfl := add_ok ha3
  subst hr hh
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  refine ⟨rfl, b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216, l4, _,
    by omega, ?_, ?_, s4, by simp⟩
  · simp [readU32LE, ofBytes]; omega
  · simp only [natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
    push_cast; ring

/-- `Aggregation::aggr_read_u64` refines `readU64LE` with canonical byte bounds (`U64Ok`). -/
theorem read_u64_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u64" [s] h r h' cs) :
    h' = h ∧ ∃ (x : U64Bytes) (l' : List UInt8) (rest : SourceValue F),
      U64Ok x ∧ readU64LE (ofBytes l) = { ok := 1, val := x, rest := ofBytes l' } ∧
      r = .tuple [u64V x, rest] ∧ Stream h l' rest ∧ l'.length + 8 = l.length := by
  cases «Aggregation::aggr_read_u64».obs ob
  rename_i rb0 rb1 rb2 rb3 rb4 rb5 rb6 rb7 hr hh _
  obtain ⟨rfl, b0, l1, rfl, rfl, s1⟩ := rb_step hs rb0
  obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
  obtain ⟨rfl, b2, l3, rfl, rfl, s3⟩ := rb_step s2 rb2
  obtain ⟨rfl, b3, l4, rfl, rfl, s4⟩ := rb_step s3 rb3
  obtain ⟨rfl, b4, l5, rfl, rfl, s5⟩ := rb_step s4 rb4
  obtain ⟨rfl, b5, l6, rfl, rfl, s6⟩ := rb_step s5 rb5
  obtain ⟨rfl, b6, l7, rfl, rfl, s7⟩ := rb_step s6 rb6
  obtain ⟨rfl, b7, l8, rfl, rfl, s8⟩ := rb_step s7 rb7
  subst hr hh
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  let x : U64Bytes := u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7
  refine ⟨rfl, x, l8, _, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, ?_, ?_, s8, by simp⟩
  · have e := WireBridge.Deployed.readU64LE_eight b0 b1 b2 b3 b4 b5 b6 b7 l8
    simpa only [List.cons_append, List.nil_append, x, u64OfBytes] using e
  · rfl

private theorem ru64_step {l : List UInt8} {s w r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u64" [s] h (.tuple [w, r]) h' cs) :
    h' = h ∧ ∃ (x : U64Bytes) (l' : List UInt8),
      U64Ok x ∧ readU64LE (ofBytes l) = { ok := 1, val := x, rest := ofBytes l' } ∧
      w = u64V x ∧ Stream h l' r ∧ l'.length + 8 = l.length := by
  obtain ⟨rfl, x, l', r', hx, hru, hv, hs', hlen⟩ := read_u64_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, x, l', hx, hru, rfl, hs', hlen⟩

private theorem ru32_step {l : List UInt8} {s v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u32_le" [s] h (.tuple [v, r]) h' cs) :
    h' = h ∧ ∃ (n : Nat) (l' : List UInt8),
      n < 2 ^ 32 ∧ readU32LE (ofBytes l) = { ok := 1, val := n, rest := ofBytes l' } ∧
      v = natV n ∧ Stream h l' r ∧ l'.length + 4 = l.length := by
  obtain ⟨rfl, n, l', r', hn, hru, hv, hs', hlen⟩ := read_u32_le_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, n, l', hn, hru, rfl, hs', hlen⟩

private theorem ru16_step {l : List UInt8} {s v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u16_le" [s] h (.tuple [v, r]) h' cs) :
    h' = h ∧ ∃ (n : Nat) (l' : List UInt8),
      n < 2 ^ 16 ∧ readU16LE (ofBytes l) = { ok := 1, val := n, rest := ofBytes l' } ∧
      v = natV n ∧ Stream h l' r ∧ l'.length + 2 = l.length := by
  obtain ⟨rfl, n, l', r', hn, hru, hv, hs', hlen⟩ := read_u16_le_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, n, l', hn, hru, rfl, hs', hlen⟩

private theorem ru24_step {l : List UInt8} {s v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u24_le" [s] h (.tuple [v, r]) h' cs) :
    h' = h ∧ ∃ (n : Nat) (l' : List UInt8),
      n < 2 ^ 24 ∧ aggrReadU24LE (ofBytes l) = { ok := 1, val := n, rest := ofBytes l' } ∧
      v = natV n ∧ Stream h l' r ∧ l'.length + 3 = l.length := by
  obtain ⟨rfl, n, l', r', hn, hru, hv, hs', hlen⟩ := read_u24_le_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, n, l', hn, hru, rfl, hs', hlen⟩

/-- `Aggregation::aggr_read_u64_list_n` refines `readU64VecN` on canonical counts. -/
theorem read_u64_list_n_refines : ∀ (n : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon n → Stream h l s →
    ObsFn W "Aggregation::aggr_read_u64_list_n" [s, natV n] h r h' cs →
    Heap.Extends h h' ∧ ∃ (xs : U64List) (l' : List UInt8) (xv rest : SourceValue F),
      readU64VecN (ofBytes l) n = { ok := 1, val := xs, rest := ofBytes l' } ∧
      r = .tuple [xv, rest] ∧ RepU64List h' xs xv ∧ Stream h' l' rest ∧ xs.toL.length = n
  | 0, l, s, r, h, h', cs, _, hs, ob => by
    cases «Aggregation::aggr_read_u64_list_n».obs ob with
    | n0 =>
      rename_i _ hr hm hh _
      subst hm hr hh
      refine ⟨Heap.Extends.snoc _ _, .nil, l, _, s, rfl, rfl, ?_,
        stream_mono (Heap.Extends.snoc _ _) hs, rfl⟩
      unfold RepU64List; rw [u64NodeEnum_eq]; exact repList_nil_snoc h
    | other => rename_i hne _ _ _ _ _ _ _; exact absurd rfl hne
  | n + 1, l, s, r, h, h', cs, hn, hs, ob => by
    cases «Aggregation::aggr_read_u64_list_n».obs ob with
    | n0 =>
      rename_i hz _ _ _ _
      have := natV_inj hn (by decide : Canon 0) hz
      omega
    | other =>
      rename_i _ hru hsub rec hr hm hh _
      obtain ⟨rfl, w, l1, hw, hru1, rfl, s1, -⟩ := ru64_step hs hru
      obtain rfl := natV_sub_one hsub
      obtain ⟨e1, xs, l2, xv, rest, hvec, hrv, hrep, s2, hlen⟩ :=
        read_u64_list_n_refines n (lt_of_lt_of_le (Nat.lt_succ_self n) hn.le) s1 rec
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrv
      obtain ⟨rfl, rfl⟩ := hrv
      subst hm hr hh
      refine ⟨e1.trans (Heap.Extends.snoc _ _), .cons w xs, l2, _, _, ?_, rfl, ?_,
        stream_mono (Heap.Extends.snoc _ _) s2, by simp [U64List.toL, hlen]⟩
      · simp [readU64VecN, hru1, hvec]
      · unfold RepU64List at hrep ⊢; rw [u64NodeEnum_eq] at hrep ⊢
        exact repList_cons_snoc (fun _ _ _ _ _ r => r) ⟨rfl, hw⟩ hrep

private theorem ru64list_step {n : Nat} (hn : Canon n) {l : List UInt8}
    {s xv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_u64_list_n" [s, natV n] h (.tuple [xv, r]) h' cs) :
    Heap.Extends h h' ∧ ∃ (xs : U64List) (l' : List UInt8),
      readU64VecN (ofBytes l) n = { ok := 1, val := xs, rest := ofBytes l' } ∧
      RepU64List h' xs xv ∧ Stream h' l' r ∧ xs.toL.length = n := by
  obtain ⟨ext, xs, l', xv', r', hvec, hv, hrep, hs', hlen⟩ := read_u64_list_n_refines n hn hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  exact ⟨ext, xs, l', hvec, hv.1 ▸ hrep, hv.2 ▸ hs', hlen⟩

/-- `Aggregation::aggr_parse_dynamic_link` refines `parseDynamicLink64`, preserving `< 2^32`
public-input/output word counts. -/
theorem parse_dynamic_link_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_dynamic_link" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseDynamicLink64 (ofBytes l)).ok = 1 ∧
      (parseDynamicLink64 (ofBytes l)).pubInputs.toL.length < 2 ^ 32 ∧
      (parseDynamicLink64 (ofBytes l)).pubOutputs.toL.length < 2 ^ 32 ∧
      ∃ vk en ins outs opt : SourceValue F, r = .tuple [vk, en, ins, outs, opt] ∧
        RepAddr64 h' (parseDynamicLink64 (ofBytes l)).vkDigest vk ∧
        RepU64 h' (parseDynamicLink64 (ofBytes l)).entryIdx en ∧
        RepU64List h' (parseDynamicLink64 (ofBytes l)).pubInputs ins ∧
        RepU64List h' (parseDynamicLink64 (ofBytes l)).pubOutputs outs ∧
        RepOptBridge64 h' (parseDynamicLink64 (ofBytes l)).bridge opt := by
  cases «Aggregation::aggr_parse_dynamic_link».obs ob with
  | n0 =>
    rename_i rb0 tf0 e0 rb1 tf1 e1 ravk ruen rnin rins rnout rout rbt tft ld hr hh _
    obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
    obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
    obtain ⟨e1, avk, l2, rdvk, hvk, s2, -⟩ := ra_step s1 ravk
    obtain ⟨rfl, en, l3, hen, hren, rfl, s3, -⟩ := ru64_step s2 ruen
    obtain ⟨rfl, nin, l4, hnin, hrnin, rfl, s4, -⟩ := ru32_step s3 rnin
    obtain ⟨e2, ins, l5, hrins, hins, s5, hlin⟩ := ru64list_step (canon_of_lt32 hnin) s4 rins
    obtain ⟨rfl, nout, l6, hnout, hrnout, rfl, s6, -⟩ := ru32_step s5 rnout
    obtain ⟨e3, outs, l7, hrout, houts, s7, hlout⟩ := ru64list_step (canon_of_lt32 hnout) s6 rout
    obtain ⟨rfl, rfl, bt, l8, rfl, hbt, s8⟩ := rbeq_step (k := 0) (by decide) s7 rbt tft rfl
    obtain rfl := stream_nil_inv s8 ld
    subst hr hh
    have key : parseDynamicLink64 (ofBytes (b0 :: b1 :: l1)) =
        { ok := 1, vkDigest := avk, entryIdx := en,
          pubInputs := ins, pubOutputs := outs, bridge := .noBridge } := by
      simp [parseDynamicLink64, readU8_ofBytes_cons, hb0, hb1, rdvk, hren, hrnin, hrins,
        hrnout, hrout, hbt, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans e3), rfl, hlin ▸ hnin, hlout ▸ hnout, _, _, _, _, _, rfl,
      hvk.mono (e2.trans e3), ⟨rfl, hen⟩, repU64List_mono e3 hins, houts, rfl⟩
  | n1 =>
    rename_i rb0 tf0 e0 rb1 tf1 e1 ravk ruen rnin rins rnout rout rbt tft
      rasp rabn ratg rucd ract ld hr hh _
    obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
    obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
    obtain ⟨e1, avk, l2, rdvk, hvk, s2, -⟩ := ra_step s1 ravk
    obtain ⟨rfl, en, l3, hen, hren, rfl, s3, -⟩ := ru64_step s2 ruen
    obtain ⟨rfl, nin, l4, hnin, hrnin, rfl, s4, -⟩ := ru32_step s3 rnin
    obtain ⟨e2, ins, l5, hrins, hins, s5, hlin⟩ := ru64list_step (canon_of_lt32 hnin) s4 rins
    obtain ⟨rfl, nout, l6, hnout, hrnout, rfl, s6, -⟩ := ru32_step s5 rnout
    obtain ⟨e3, outs, l7, hrout, houts, s7, hlout⟩ := ru64list_step (canon_of_lt32 hnout) s6 rout
    obtain ⟨rfl, rfl, bt, l8, rfl, hbt, s8⟩ := rbeq_step (k := 1) (by decide) s7 rbt tft rfl
    obtain ⟨e4, asp, l9, rdsp, hsp, s9, -⟩ := ra_step s8 rasp
    obtain ⟨e5, abn, l10, rdbn, hbn, s10, -⟩ := ra_step s9 rabn
    obtain ⟨e6, atg, l11, rdtg, htg, s11, -⟩ := ra_step s10 ratg
    obtain ⟨rfl, cd, l12, hcd, hrcd, rfl, s12, -⟩ := ru64_step s11 rucd
    obtain ⟨e7, act, l13, rdct, hct, s13, -⟩ := ra_step s12 ract
    obtain rfl := stream_nil_inv s13 ld
    subst hr hh
    have key : parseDynamicLink64 (ofBytes (b0 :: b1 :: l1)) =
        { ok := 1, vkDigest := avk, entryIdx := en, pubInputs := ins, pubOutputs := outs,
          bridge := .someBridge asp abn atg cd act } := by
      simp [parseDynamicLink64, readU8_ofBytes_cons, hb0, hb1, rdvk, hren, hrnin, hrins,
        hrnout, hrout, hbt, rdsp, rdbn, rdtg, hrcd, rdct, ofBytes_nil]
    rw [key]
    have e47 := e4.trans (e5.trans (e6.trans e7))
    exact ⟨e1.trans (e2.trans (e3.trans e47)), rfl, hlin ▸ hnin, hlout ▸ hnout, _, _, _, _, _, rfl,
      hvk.mono (e2.trans (e3.trans e47)), ⟨rfl, hen⟩, repU64List_mono (e3.trans e47) hins,
      repU64List_mono e47 houts,
      ⟨_, _, _, _, _, rfl, hsp.mono (e5.trans (e6.trans e7)), hbn.mono (e6.trans e7),
        htg.mono e7, ⟨rfl, hcd⟩, hct⟩⟩

/-- `Aggregation::aggr_assert_security_envelope` establishes `aggrAssertSecurityEnvelope = 1`
(and hence `Ix.Cert.Aggr.Shape17SecurityEnvelopeOk`) without allocating. -/
theorem assert_security_envelope_refines {k : SysKey} {sv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : RepSys h k sv)
    (ob : ObsFn W "Aggregation::aggr_assert_security_envelope" [sv] h r h' cs) :
    Heap.Extends h h' ∧ aggrAssertSecurityEnvelope k.params = 1 ∧
      Ix.Cert.Aggr.Shape17SecurityEnvelopeOk (AggregateSpec.toStarkParams k.params) := by
  obtain ⟨lv, cv, ov, iv, rfl, hp, -, -, -, -⟩ := hs
  obtain ⟨clb, cch, clf, cma, cnq, ccp, cqp, _⟩ := hp
  cases «Aggregation::aggr_assert_security_envelope».obs ob
  rename_i hsv hch hlf hma lt0 _ lt5 _ ltnq0 _ ltcp ltcp1 ltqp _ _ _ _ _
    seg _ _ _ _ _ _ _ _ _ _ _ _ hlb2 ltnq127 ltnq127_1 hqp20 _ hh _
  simp only [sysParamsV, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsv
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩, -, -, -, -⟩ := hsv
  have ech : k.params.capHeight = 0 := natV_inj cch (by decide) hch
  have elf : k.params.logFinalPolyLen = 0 := natV_inj clf (by decide) hlf
  have ema : k.params.maxLogArity = 1 := natV_inj cma (by decide) hma
  have elb : k.params.logBlowup = 2 := natV_inj clb (by decide) hlb2
  have eqp : k.params.queryPowBits = 20 := natV_inj cqp (by decide) hqp20
  obtain ⟨-, -, hcp_iff, -, -⟩ := lt_fields ltcp.erase
  have hcp33 : ((k.params.commitPowBits : F)).val < ((33 : Nat) : F).val := by
    simpa [natV] using hcp_iff.mp ltcp1
  rw [val_natCast ccp, val_natCast (by decide : Canon 33)] at hcp33
  obtain ⟨-, -, hnq_iff, -, -⟩ := lt_fields ltnq127.erase
  have hnq128 : ((127 : Nat) : F).val < ((k.params.numQueries : F)).val := by
    simpa [natV] using hnq_iff.mp ltnq127_1
  rw [val_natCast (by decide : Canon 127), val_natCast cnq] at hnq128
  have hok : aggrAssertSecurityEnvelope k.params = 1 := by
    unfold aggrAssertSecurityEnvelope checkSecurityFloor isInnerProvedPreset
    simp only [ech, elf, ema, elb, eqp, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true,
      Bool.true_and, ↓reduceIte]
    have h1 : ¬ k.params.numQueries < 128 := by omega
    have h2 : ¬ k.params.numQueries < 1 := by omega
    have h3 : ¬ k.params.commitPowBits > 32 := by omega
    have h4 : ¬ 2 * k.params.numQueries + 20 < 220 := by omega
    have h5 : ¬ 678 * k.params.numQueries + 1000 * 20 < 80000 := by omega
    have h6 : ¬ (500 * 2 - 45) * k.params.numQueries + 1000 * 20 < 128000 := by omega
    have h7 : 128 ≤ k.params.numQueries := by omega
    have h8 : k.params.commitPowBits ≤ 32 := by omega
    split_ifs <;> simp_all
    omega
  exact ⟨ob.heap_extends, hok, (AggregateSpec.aggrAssertSecurityEnvelope_iff k.params).mp hok⟩

private theorem len_u64_sym :
    Names.«Lists::length<[Field; 8]>» = (Instance.mk "Lists::length" [.array .field 8]).symbol := by
  decide +kernel

/-- `Aggregation::aggr_assert_codec_arity` refines `aggrAssertCodecArity` on word lists of
canonical length. -/
theorem assert_codec_arity_refines {cd : U64Bytes} {ins outs : U64List}
    {cdv iv ov r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hcd : RepU64 h cd cdv) (hi : RepU64List h ins iv) (ho : RepU64List h outs ov)
    (hci : Canon ins.toL.length) (hco : Canon outs.toL.length)
    (ob : ObsFn W "Aggregation::aggr_assert_codec_arity" [cdv, iv, ov] h r h' cs) :
    h' = h ∧ aggrAssertCodecArity cd ins outs = 1 := by
  obtain ⟨rfl, hcdOk⟩ := hcd
  cases «Aggregation::aggr_assert_codec_arity».obs ob with
  | n1 =>
    rename_i eq1 li ei lo eo _ hh _
    rw [← u64BytesOfU32_one_eq] at eq1
    obtain ⟨h1, rfl⟩ := u64_eq hcdOk u64Ok_ofU32_one eq1.erase
    have hcd1 : cd = u64BytesOfU32 1 := by
      by_contra hne; rw [ite_eq_right hne] at h1; exact one_ne_zero (Value.field.inj h1)
    rw [len_u64_sym] at li lo
    obtain ⟨rfl, hli⟩ := length_refines ins.toL hi li
    obtain ⟨rfl, hlo⟩ := length_refines outs.toL ho lo
    have ni : ins.toL.length = 8 := natV_inj hci (by decide) (hli.symm.trans ei)
    have no : outs.toL.length = 8 := natV_inj hco (by decide) (hlo.symm.trans eo)
    subst hh hcd1
    exact ⟨rfl, by simp [aggrAssertCodecArity, Refine.Mmcs.u64BytesEq_eq, Refine.ProofDes.u64ListLen_eq, ni, no]⟩
  | other_n1 =>
    rename_i eq1 hne1 eq2 li ei lo eo _ hh _
    rw [← u64BytesOfU32_one_eq] at eq1
    obtain ⟨rfl, rfl⟩ := u64_eq hcdOk u64Ok_ofU32_one eq1.erase
    have hcd1 : cd ≠ u64BytesOfU32 1 := fun h => hne1 (by simp [h])
    rw [← u64BytesOfU32_two_eq] at eq2
    obtain ⟨h2, rfl⟩ := u64_eq hcdOk u64Ok_ofU32_two eq2.erase
    have hcd2 : cd = u64BytesOfU32 2 := by
      by_contra hne; rw [ite_eq_right hne] at h2; exact one_ne_zero (Value.field.inj h2)
    rw [len_u64_sym] at li lo
    obtain ⟨rfl, hli⟩ := length_refines ins.toL hi li
    obtain ⟨rfl, hlo⟩ := length_refines outs.toL ho lo
    have ni : ins.toL.length = 8 := natV_inj hci (by decide) (hli.symm.trans ei)
    have no : outs.toL.length = 0 := natV_inj hco (by decide) (hlo.symm.trans eo)
    subst hh hcd2
    exact ⟨rfl, by simp [aggrAssertCodecArity, Refine.Mmcs.u64BytesEq_eq, hcd1, Refine.ProofDes.u64ListLen_eq, ni, no]⟩
  | other_other =>
    rename_i eq1 hne1 eq2 hne2 _ hh _
    rw [← u64BytesOfU32_one_eq] at eq1
    obtain ⟨rfl, rfl⟩ := u64_eq hcdOk u64Ok_ofU32_one eq1.erase
    have hcd1 : cd ≠ u64BytesOfU32 1 := fun h => hne1 (by simp [h])
    rw [← u64BytesOfU32_two_eq] at eq2
    obtain ⟨rfl, rfl⟩ := u64_eq hcdOk u64Ok_ofU32_two eq2.erase
    have hcd2 : cd ≠ u64BytesOfU32 2 := fun h => hne2 (by simp [h])
    subst hh
    exact ⟨rfl, by simp [aggrAssertCodecArity, Refine.Mmcs.u64BytesEq_eq, hcd1, hcd2]⟩

/-! ### 64-byte evaluation-assumption, linked-entry, and removed-leaf helpers -/

/-- `Aggregation::aggr_parse_eval_assumption` refines `parseEvalAssumption64`. -/
theorem parse_eval_assumption_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_eval_assumption" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseEvalAssumption64 (ofBytes l)).ok = 1 ∧
      ∃ lv rv tv cv : SourceValue F, r = .tuple [lv, rv, tv, cv] ∧
        RepAddr64 h' (parseEvalAssumption64 (ofBytes l)).lhs lv ∧
        RepAddr64 h' (parseEvalAssumption64 (ofBytes l)).rhs rv ∧
        RepAddr64 h' (parseEvalAssumption64 (ofBytes l)).typ tv ∧
        RepOptCircuitRef64 h' (parseEvalAssumption64 (ofBytes l)).circuit cv := by
  cases «Aggregation::aggr_parse_eval_assumption».obs ob with
  | n0 =>
    rename_i rb0 tf0 e0 rb1 tf1 e1 ra1 ra2 ra3 rbc tfc ld hr hh _
    obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
    obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
    obtain ⟨e1, a1, l2, rd1, ha1, s2, -⟩ := ra_step s1 ra1
    obtain ⟨e2, a2, l3, rd2, ha2, s3, -⟩ := ra_step s2 ra2
    obtain ⟨e3, a3, l4, rd3, ha3, s4, -⟩ := ra_step s3 ra3
    obtain ⟨rfl, rfl, bc, l5, rfl, hbc, s5⟩ := rbeq_step (k := 0) (by decide) s4 rbc tfc rfl
    obtain rfl := stream_nil_inv s5 ld
    subst hr hh
    have key : parseEvalAssumption64 (ofBytes (b0 :: b1 :: l1)) =
        { ok := 1, lhs := a1, rhs := a2, typ := a3, circuit := .noCircuitRef } := by
      simp [parseEvalAssumption64, readU8_ofBytes_cons, hb0, hb1, rd1, rd2, rd3, hbc, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans e3), rfl, _, _, _, _, rfl,
      ha1.mono (e2.trans e3), ha2.mono e3, ha3, rfl⟩
  | n1 =>
    rename_i rb0 tf0 e0 rb1 tf1 e1 ra1 ra2 ra3 rbc tfc ravk ruen ld hr hh _
    obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) hs rb0 tf0 e0
    obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
    obtain ⟨e1, a1, l2, rd1, ha1, s2, -⟩ := ra_step s1 ra1
    obtain ⟨e2, a2, l3, rd2, ha2, s3, -⟩ := ra_step s2 ra2
    obtain ⟨e3, a3, l4, rd3, ha3, s4, -⟩ := ra_step s3 ra3
    obtain ⟨rfl, rfl, bc, l5, rfl, hbc, s5⟩ := rbeq_step (k := 1) (by decide) s4 rbc tfc rfl
    obtain ⟨e4, avk, l6, rdvk, hvk, s6, -⟩ := ra_step s5 ravk
    obtain ⟨rfl, en, l7, hen, hren, rfl, s7, -⟩ := ru64_step s6 ruen
    obtain rfl := stream_nil_inv s7 ld
    subst hr hh
    have key : parseEvalAssumption64 (ofBytes (b0 :: b1 :: l1)) =
        { ok := 1, lhs := a1, rhs := a2, typ := a3, circuit := .someCircuitRef avk en } := by
      simp [parseEvalAssumption64, readU8_ofBytes_cons, hb0, hb1, rd1, rd2, rd3, hbc,
        rdvk, hren, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans e4)), rfl, _, _, _, _, rfl,
      ha1.mono (e2.trans (e3.trans e4)), ha2.mono (e3.trans e4), ha3.mono e4,
      ⟨_, _, rfl, hvk, ⟨rfl, hen⟩⟩⟩

private theorem ofBytes_u64ToBytes {x : U64Bytes} (hx : U64Ok x) (l : List UInt8) :
    ofBytes (u64ToBytes x ++ l) = u64BytesOnto x (ofBytes l) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  simp only [u64ToBytes, u64BytesOnto, List.cons_append, List.nil_append,
    ofBytes_cons_u8 _ h0, ofBytes_cons_u8 _ h1, ofBytes_cons_u8 _ h2, ofBytes_cons_u8 _ h3,
    ofBytes_cons_u8 _ h4, ofBytes_cons_u8 _ h5, ofBytes_cons_u8 _ h6, ofBytes_cons_u8 _ h7]

/-- `Aggregation::aggr_put_u64` prepends the 8 little-endian bytes of a canonical `U64Bytes`
onto a stream, matching `u64BytesOnto`. -/
theorem put_u64_refines {x : U64Bytes} {l : List UInt8} {xv sv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepU64 h x xv) (hs : Stream h l sv)
    (ob : ObsFn W "Aggregation::aggr_put_u64" [xv, sv] h r h' cs) :
    Heap.Extends h h' ∧ ∃ out : List UInt8,
      out = u64ToBytes x ++ l ∧
      ofBytes out = u64BytesOnto x (ofBytes l) ∧ out.length = 8 + l.length ∧
      Stream h' out r := by
  obtain ⟨rfl, hxOk⟩ := hx
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hxOk
  cases «Aggregation::aggr_put_u64».obs ob
  rename_i m7 p7 m6 p6 m5 p5 m4 p4 m3 p3 m2 p2 m1 p1 hr m0 p0 _
  simp only [u64V, projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ, pure,
    Except.pure, Except.ok.injEq] at p0 p1 p2 p3 p4 p5 p6 p7
  subst p0 p1 p2 p3 p4 p5 p6 p7
  rw [← byteV_ofNat h7] at m7; rw [← byteV_ofNat h6] at m6
  rw [← byteV_ofNat h5] at m5; rw [← byteV_ofNat h4] at m4
  rw [← byteV_ofNat h3] at m3; rw [← byteV_ofNat h2] at m2
  rw [← byteV_ofNat h1] at m1; rw [← byteV_ofNat h0] at m0
  obtain ⟨e7, s7⟩ := stream_cons_step hs m7
  obtain ⟨e6, s6⟩ := stream_cons_step s7 m6
  obtain ⟨e5, s5⟩ := stream_cons_step s6 m5
  obtain ⟨e4, s4⟩ := stream_cons_step s5 m4
  obtain ⟨e3, s3⟩ := stream_cons_step s4 m3
  obtain ⟨e2, s2⟩ := stream_cons_step s3 m2
  obtain ⟨e1, s1⟩ := stream_cons_step s2 m1
  obtain ⟨e0, s0⟩ := stream_cons_step s1 m0
  subst hr
  exact ⟨e7.trans (e6.trans (e5.trans (e4.trans (e3.trans (e2.trans (e1.trans e0)))))),
    u64ToBytes x ++ l, rfl, ofBytes_u64ToBytes hxOk l, by simp [u64ToBytes]; omega, s0⟩

/-- `Aggregation::aggr_linked_entry_addr` matches `aggrLinkedEntryAddr64`. -/
theorem linked_entry_addr_refines
    {vk tg ct ty sp bn : Addr64} {en cd : U64Bytes}
    {vkv env cdv tgv ctv tyv spv bnv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hvk : RepAddr64 h vk vkv) (hen : RepU64 h en env) (hcd : RepU64 h cd cdv)
    (htg : RepAddr64 h tg tgv) (hct : RepAddr64 h ct ctv) (hty : RepAddr64 h ty tyv)
    (hsp : RepAddr64 h sp spv) (hbn : RepAddr64 h bn bnv)
    (ob : ObsFn W "Aggregation::aggr_linked_entry_addr"
      [vkv, env, cdv, tgv, ctv, tyv, spv, bnv] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (aggrLinkedEntryAddr64 vk en cd tg ct ty sp bn) r := by
  cases «Aggregation::aggr_linked_entry_addr».obs ob
  rename_i hnil pbn psp pty pct ptg pcd pen pvk hm2 hm1 hbta _
  subst hnil
  have e0 : Heap.Extends h (h ++ [.construct Names.«Lists::Node<Field>» "Nil" []]) :=
    Heap.Extends.snoc h _
  obtain ⟨e1, s1⟩ := put_address_refines (hbn.mono e0) (stream_nil_snoc h) pbn
  obtain ⟨e2, s2⟩ := put_address_refines (hsp.mono (e0.trans e1)) s1 psp
  obtain ⟨e3, s3⟩ := put_address_refines (hty.mono (e0.trans (e1.trans e2))) s2 pty
  obtain ⟨e4, s4⟩ := put_address_refines (hct.mono (e0.trans (e1.trans (e2.trans e3)))) s3 pct
  have e04 := e0.trans (e1.trans (e2.trans (e3.trans e4)))
  obtain ⟨e5, s5⟩ := put_address_refines (htg.mono e04) s4 ptg
  obtain ⟨e6, l6, rfl, -, -, s6⟩ := put_u64_refines ⟨hcd.1, hcd.2⟩ s5 pcd
  obtain ⟨e7, l7, rfl, -, -, s7⟩ := put_u64_refines ⟨hen.1, hen.2⟩ s6 pen
  have e07 := e04.trans (e5.trans (e6.trans e7))
  obtain ⟨e8, s8⟩ := put_address_refines (hvk.mono e07) s7 pvk
  rw [field15_byteV] at hm1
  rw [field232_byteV] at hm2
  obtain ⟨e9, s9⟩ := stream_cons_step s8 hm1
  obtain ⟨e10, s10⟩ := stream_cons_step s9 hm2
  have hbytes :
      ((232 : UInt8) :: (15 : UInt8) ::
        (vk.toList ++ (u64ToBytes en ++ (u64ToBytes cd ++ (tg.toList ++ (ct.toList ++
          (ty.toList ++ (sp.toList ++ (bn.toList ++ []))))))))) =
      aggrLinkedEntryBytes64 vk en cd tg ct ty sp bn := by
    simp [aggrLinkedEntryBytes64, List.append_assoc]
  rw [hbytes] at s10
  obtain ⟨e11, hres⟩ := bytes_to_addr_b2m16_refines
    (by rw [aggrLinkedEntryBytes64_length]; decide) s10 hbta
  exact ⟨e07.trans (e8.trans (e9.trans (e10.trans e11))), hres⟩

private theorem repAL64_singleton_snoc {m : Heap F} {x : Addr64} {xv : SourceValue F}
    (hx : RepAddr64 m x xv) :
    Heap.Extends m ((m ++ ([Value.construct Names.«Lists::Node<&[Field; 64]>» "Nil" []] : Heap F)) ++
      [Value.construct Names.«Lists::Node<&[Field; 64]>» "Cons"
        [xv, Value.ptr (.enum Names.«Lists::Node<&[Field; 64]>») m.length]]) ∧
    RepAL64 ((m ++ ([Value.construct Names.«Lists::Node<&[Field; 64]>» "Nil" []] : Heap F)) ++
      [Value.construct Names.«Lists::Node<&[Field; 64]>» "Cons"
        [xv, Value.ptr (.enum Names.«Lists::Node<&[Field; 64]>») m.length]])
      [x] (Value.ptr (.enum Names.«Lists::Node<&[Field; 64]>»)
        (m ++ ([Value.construct Names.«Lists::Node<&[Field; 64]>» "Nil" []] : Heap F)).length) :=
  ⟨(Heap.Extends.snoc m _).trans (Heap.Extends.snoc _ _),
   repAL64_store_cons (hx.mono (Heap.Extends.snoc m _)) (repAL64_store_nil m)⟩

/-- `Aggregation::aggr_assert_linked_merge` refines `aggrAssertLinkedMerge64`. -/
theorem assert_linked_merge_refines {prev added out : Option Addr64}
    {pv av ov r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hp : RepOptAddr64 h prev pv) (ha : RepOptAddr64 h added av) (ho : RepOptAddr64 h out ov)
    (ob : ObsFn W "Aggregation::aggr_assert_linked_merge" [pv, av, ov] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ pt ot : List UInt8,
      aggrAssertLinkedMerge64 prev added out (ofBytes pt) (ofBytes ot) = 1 := by
  cases «Aggregation::aggr_assert_linked_merge».obs ob with
  | None =>
    rename_i eav eq e1 _ hh _
    subst eav hh
    obtain rfl := repOptAddr64_none_eq ha
    obtain ⟨hpo, rfl⟩ := oeq1_step hp ho eq e1
    subst hpo
    exact ⟨Heap.Extends.refl _, [], [], by simp [aggrAssertLinkedMerge64, optAddr64Eq]⟩
  | Some_None =>
    rename_i _ eav eov hlh epv eq e1 _ hh _
    subst eav eov epv hh
    obtain ⟨ea, rfl, hea⟩ := repOptAddr64_some_eq ha
    obtain ⟨or_, rfl, hor⟩ := repOptAddr64_some_eq ho
    obtain rfl := repOptAddr64_none_eq hp
    obtain ⟨e1', hleaf⟩ := leaf_hash_refines hea hlh
    obtain ⟨heq, rfl⟩ := aeq1_step hleaf (hor.mono e1') eq e1
    exact ⟨e1', [], [], by simp [aggrAssertLinkedMerge64, heq]⟩
  | Some_Some_n1 =>
    rename_i _ eav eov hlh _ epv eqp eqo e1 _ hh _
    subst eav eov epv hh
    obtain ⟨ea, rfl, hea⟩ := repOptAddr64_some_eq ha
    obtain ⟨or_, rfl, hor⟩ := repOptAddr64_some_eq ho
    obtain ⟨pr, rfl, hpr⟩ := repOptAddr64_some_eq hp
    obtain ⟨e1', hleaf⟩ := leaf_hash_refines hea hlh
    obtain ⟨hp1, rfl⟩ := aeq1_step (hpr.mono e1') hleaf eqp rfl
    obtain ⟨ho1, rfl⟩ := aeq1_step (hpr.mono e1') (hor.mono e1') eqo e1
    subst hp1 ho1
    exact ⟨e1', [], [], by simp [aggrAssertLinkedMerge64]⟩
  | Some_Some_other =>
    rename_i _ eav eov hlh _ epv eqp hne hlp hcons hnil hlo hun trace
    subst eav eov epv
    obtain ⟨ea, rfl, hea⟩ := repOptAddr64_some_eq ha
    obtain ⟨or_, rfl, hor⟩ := repOptAddr64_some_eq ho
    obtain ⟨pr, rfl, hpr⟩ := repOptAddr64_some_eq hp
    obtain ⟨e1', hleaf⟩ := leaf_hash_refines hea hlh
    obtain ⟨hr, rfl⟩ := address64_eq_refines (hpr.mono e1') hleaf eqp
    have hne1 : pr ≠ aggrLeafHash64 ea := fun h1 => hne (by subst h1; simp [hr])
    obtain ⟨e2, pt, P, hpt, hP⟩ := load_canonical_tree_obs (hpr.mono e1') hlp
      (hb.mono (by trace_part))
    subst hnil hcons
    obtain ⟨es, hsing⟩ := repAL64_singleton_snoc (hea.mono (e1'.trans e2))
    obtain ⟨e3, ot, O, hot, hO⟩ := load_canonical_tree_obs
      (hor.mono (e1'.trans (e2.trans es))) hlo (hb.mono (by trace_part))
    obtain ⟨hu, rfl⟩ := assert_union_refines' (repAL64_mono (es.trans e3) hP) (repAL64_mono e3 hsing) hO hun
    exact ⟨e1'.trans (e2.trans (es.trans e3)), pt, ot,
      by simp [aggrAssertLinkedMerge64, hne1, hpt, hot, hu]⟩

/-- `Aggregation::aggr_parse_eval_assumed` refines `parseEvalAssumed64` and admits only
validators in `{10, 11, 12, 13, 16, 17}` with tags `228` or `229`. -/
theorem parse_eval_assumed_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_eval_assumed" [s] h r h' cs) :
    Heap.Extends h h' ∧ (parseEvalAssumed64 (ofBytes l)).ok = 1 ∧
      ∃ cv tv av ev lv : SourceValue F,
        r = .tuple [natV (parseEvalAssumed64 (ofBytes l)).tag, cv, tv, av, ev, lv] ∧
        Canon (parseEvalAssumed64 (ofBytes l)).tag ∧
        RepCtx64 h' (parseEvalAssumed64 (ofBytes l)).ctx cv ∧
        RepAddr64 h' (parseEvalAssumed64 (ofBytes l)).target tv ∧
        RepOptAddr64 h' (parseEvalAssumed64 (ofBytes l)).assumptions av ∧
        RepAddr64 h' (parseEvalAssumed64 (ofBytes l)).evalRoot ev ∧
        RepOptAddr64 h' (parseEvalAssumed64 (ofBytes l)).linked lv := by
  have unlinked : ∀ (k : Nat) (hk : k < 256)
      (hkm : k = 10 ∨ k = 11 ∨ k = 16 ∨ k = 17),
      ∀ {tb s1 vt fb s2 vf vb s3 sp s4 bn s5 ax s6 tg s7 asm s8 ev stop : SourceValue F}
        {m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 : Heap F}
        {vx vy vp : SourceValue F}
        {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : List (Call F)},
        ObsFn W "Aggregation::aggr_read_byte" [s] h (.tuple [tb, s1]) m1 c1 →
        ObsFn W "UInt8::to_field" [tb] m1 vt m2 c2 →
        evalBinOp .sub vt (.field 228) = .ok vx →
        evalBinOp .sub vt (.field 229) = .ok vy →
        evalBinOp .mul vx vy = .ok vp → vp = .field 0 →
        ObsFn W "Aggregation::aggr_read_byte" [s1] m2 (.tuple [fb, s2]) m3 c3 →
        ObsFn W "UInt8::to_field" [fb] m3 vf m4 c4 → vf = .field 4 →
        ObsFn W "Aggregation::aggr_read_byte" [s2] m4 (.tuple [vb, s3]) m5 c5 →
        ObsFn W "UInt8::to_field" [vb] m5 (.field (k : F)) m6 c6 →
        ObsFn W "Aggregation::aggr_read_address" [s3] m6 (.tuple [sp, s4]) m7 c7 →
        ObsFn W "Aggregation::aggr_read_address" [s4] m7 (.tuple [bn, s5]) m8 c8 →
        ObsFn W "Aggregation::aggr_get_opt_address" [s5] m8 (.tuple [ax, s6]) m9 c9 →
        ObsFn W "Aggregation::aggr_read_address" [s6] m9 (.tuple [tg, s7]) m10 c10 →
        ObsFn W "Aggregation::aggr_get_opt_address" [s7] m10 (.tuple [asm, s8]) m11 c11 →
        ObsFn W "Aggregation::aggr_read_address" [s8] m11 (.tuple [ev, stop]) m12 c12 →
        loadValue m12 stop = .ok (.construct Names.«Lists::Node<Field>» "Nil" []) →
        r = .tuple [vt, .tuple [sp, bn, ax, .field (k : F)], tg, asm, ev,
              .construct Names.«Options::Option<&[Field; 64]>» "None" []] →
        h' = m12 →
        Heap.Extends h h' ∧ (parseEvalAssumed64 (ofBytes l)).ok = 1 ∧
          ∃ cv tv av ev lv : SourceValue F,
            r = .tuple [natV (parseEvalAssumed64 (ofBytes l)).tag, cv, tv, av, ev, lv] ∧
            Canon (parseEvalAssumed64 (ofBytes l)).tag ∧
            RepCtx64 h' (parseEvalAssumed64 (ofBytes l)).ctx cv ∧
            RepAddr64 h' (parseEvalAssumed64 (ofBytes l)).target tv ∧
            RepOptAddr64 h' (parseEvalAssumed64 (ofBytes l)).assumptions av ∧
            RepAddr64 h' (parseEvalAssumed64 (ofBytes l)).evalRoot ev ∧
            RepOptAddr64 h' (parseEvalAssumed64 (ofBytes l)).linked lv := by
    intro k hk hkm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 ra4 ld hr hh
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have ht := either_nat_of_mul (canon_of_lt256 bt.toNat_lt) (by decide) (by decide) s228 s229 hm hz
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, hbv, hs3⟩ := rbeq_step hk hs2 rbv tfv rfl
    obtain ⟨e1, a1, l4, rd1, ha1, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, a2, l5, rd2, ha2, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, o1, l6, ro1, ho1, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, a3, l7, rd3, ha3, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, o2, l8, ro2, ho2, hs8, -⟩ := go_step hs7 go2
    obtain ⟨e6, a4, l9, rd4, ha4, hs9, -⟩ := ra_step hs8 ra4
    obtain rfl := stream_nil_inv hs9 ld
    subst hr hh
    have key : parseEvalAssumed64 (ofBytes (bt :: bf :: bv :: lv)) =
        ⟨1, bt.toNat, ⟨a1, a2, o1, k⟩, a3, o2, a4, none⟩ := by
      rcases ht with ht0 | ht0 <;> rcases hkm with rfl | rfl | rfl | rfl <;>
        simp [parseEvalAssumed64, readU8_ofBytes_cons, ht0, hbf, hbv, rd1, rd2, ro1, rd3, ro2,
          rd4, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), rfl, _, _, _, _, _, rfl,
      canon_of_lt256 bt.toNat_lt,
      ⟨_, _, _, rfl, ha1.mono (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
        ha2.mono (e3.trans (e4.trans (e5.trans e6))), ho1.mono (e4.trans (e5.trans e6)),
        canon_of_lt256 hk⟩,
      ha3.mono (e5.trans e6), ho2.mono e6, ha4, repOptAddr64_none_val _⟩
  cases «Aggregation::aggr_parse_eval_assumed».obs ob with
  | n10 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 ra4 ld hr hh _
    exact unlinked 10 (by decide) (by omega) rbt tft s228 s229 hm hz rbf tff ef rbv tfv
      ra1 ra2 go1 ra3 go2 ra4 ld hr hh
  | n11 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 ra4 ld hr hh _
    exact unlinked 11 (by decide) (by omega) rbt tft s228 s229 hm hz rbf tff ef rbv tfv
      ra1 ra2 go1 ra3 go2 ra4 ld hr hh
  | n16 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 ra4 ld hr hh _
    exact unlinked 16 (by decide) (by omega) rbt tft s228 s229 hm hz rbf tff ef rbv tfv
      ra1 ra2 go1 ra3 go2 ra4 ld hr hh
  | n17 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 ra4 ld hr hh _
    exact unlinked 17 (by decide) (by omega) rbt tft s228 s229 hm hz rbf tff ef rbv tfv
      ra1 ra2 go1 ra3 go2 ra4 ld hr hh
  | n12 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 go3 ra4 ld hr hh _
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have ht := either_nat_of_mul (canon_of_lt256 bt.toNat_lt) (by decide) (by decide) s228 s229 hm hz
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, hbv, hs3⟩ := rbeq_step (k := 12) (by decide) hs2 rbv tfv rfl
    obtain ⟨e1, a1, l4, rd1, ha1, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, a2, l5, rd2, ha2, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, o1, l6, ro1, ho1, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, a3, l7, rd3, ha3, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, o2, l8, ro2, ho2, hs8, -⟩ := go_step hs7 go2
    obtain ⟨e6, o3, l9, ro3, ho3, hs9, -⟩ := go_step hs8 go3
    obtain ⟨de, rfl, hde⟩ := repOptAddr64_some_eq ho3
    obtain ⟨e7, a4, l10, rd4, ha4, hs10, -⟩ := ra_step hs9 ra4
    obtain rfl := stream_nil_inv hs10 ld
    subst hr hh
    have key : parseEvalAssumed64 (ofBytes (bt :: bf :: bv :: lv)) =
        ⟨1, bt.toNat, ⟨a1, a2, o1, 12⟩, a3, o2, de, some a4⟩ := by
      rcases ht with ht0 | ht0 <;>
        simp [parseEvalAssumed64, readU8_ofBytes_cons, ht0, hbf, hbv, rd1, rd2, ro1, rd3, ro2,
          ro3, rd4, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), rfl,
      _, _, _, _, _, rfl, canon_of_lt256 bt.toNat_lt,
      ⟨_, _, _, rfl, ha1.mono (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        ha2.mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))),
        ho1.mono (e4.trans (e5.trans (e6.trans e7))), by dsimp only; decide⟩,
      ha3.mono (e5.trans (e6.trans e7)), ho2.mono (e6.trans e7), hde.mono e7, repOptAddr64_some_val ha4⟩
  | n13 =>
    rename_i rbt tft s228 s229 hm hz rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 go3 ra4 ld hr hh _
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have ht := either_nat_of_mul (canon_of_lt256 bt.toNat_lt) (by decide) (by decide) s228 s229 hm hz
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, hbv, hs3⟩ := rbeq_step (k := 13) (by decide) hs2 rbv tfv rfl
    obtain ⟨e1, a1, l4, rd1, ha1, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, a2, l5, rd2, ha2, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, o1, l6, ro1, ho1, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, a3, l7, rd3, ha3, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, o2, l8, ro2, ho2, hs8, -⟩ := go_step hs7 go2
    obtain ⟨e6, o3, l9, ro3, ho3, hs9, -⟩ := go_step hs8 go3
    obtain ⟨de, rfl, hde⟩ := repOptAddr64_some_eq ho3
    obtain ⟨e7, a4, l10, rd4, ha4, hs10, -⟩ := ra_step hs9 ra4
    obtain rfl := stream_nil_inv hs10 ld
    subst hr hh
    have key : parseEvalAssumed64 (ofBytes (bt :: bf :: bv :: lv)) =
        ⟨1, bt.toNat, ⟨a1, a2, o1, 13⟩, a3, o2, de, some a4⟩ := by
      rcases ht with ht0 | ht0 <;>
        simp [parseEvalAssumed64, readU8_ofBytes_cons, ht0, hbf, hbv, rd1, rd2, ro1, rd3, ro2,
          ro3, rd4, ofBytes_nil]
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), rfl,
      _, _, _, _, _, rfl, canon_of_lt256 bt.toNat_lt,
      ⟨_, _, _, rfl, ha1.mono (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        ha2.mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))),
        ho1.mono (e4.trans (e5.trans (e6.trans e7))), by dsimp only; decide⟩,
      ha3.mono (e5.trans (e6.trans e7)), ho2.mono (e6.trans e7), hde.mono e7, repOptAddr64_some_val ha4⟩

private theorem iz_eq_one_iff {a b : Nat} (ha : Canon a) (hb : Canon b)
    {vs : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsub : evalBinOp .sub (natV a) (natV b) = .ok vs)
    (hiz : ObsFn W "Fields::is_zero" [vs] h (.field 1) h' cs) :
    a = b ∧ h' = h := by
  obtain rfl := sub_ok hsub
  obtain ⟨heq, rfl⟩ := is_zero hiz.erase
  have hz : (a : F) - (b : F) = 0 := by
    by_contra hne; rw [ite_eq_right hne] at heq; exact one_ne_zero (Value.field.inj heq)
  exact ⟨natV_inj ha hb (congrArg Value.field (sub_eq_zero.mp hz)), rfl⟩

private theorem iz_ne_one_iff {a b : Nat} {vs vz : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hsub : evalBinOp .sub (natV a) (natV b) = .ok vs)
    (hiz : ObsFn W "Fields::is_zero" [vs] h vz h' cs) (hne : vz ≠ .field 1) :
    a ≠ b ∧ h' = h := by
  obtain rfl := sub_ok hsub
  obtain ⟨rfl, rfl⟩ := is_zero hiz.erase
  exact ⟨fun hab => hne (by subst hab; simp), rfl⟩

private theorem iz_eq_zero_iff {a b : Nat} {vs : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hsub : evalBinOp .sub (natV a) (natV b) = .ok vs)
    (hiz : ObsFn W "Fields::is_zero" [vs] h (.field 0) h' cs) :
    a ≠ b ∧ h' = h :=
  iz_ne_one_iff hsub hiz (fun h => zero_ne_one (Value.field.inj h))

/-- `Aggregation::aggr_parse_eval_discharge_out` refines `parseEvalDischargeOut64`. -/
theorem parse_eval_discharge_out_refines {l : List UInt8} {expTag c0Val : Nat}
    (htag : Canon expTag) (hc0 : Canon c0Val)
    {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_eval_discharge_out"
      [s, natV expTag, natV c0Val] h r h' cs) :
    Heap.Extends h h' ∧ (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).ok = 1 ∧
      ∃ cv tv av ev lv : SourceValue F, r = .tuple [cv, tv, av, ev, lv] ∧
        RepCtx64 h' (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).ctx cv ∧
        RepAddr64 h' (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).target tv ∧
        RepOptAddr64 h' (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).assumptions av ∧
        RepOptAddr64 h' (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).evalOpt ev ∧
        RepOptAddr64 h' (parseEvalDischargeOut64 (ofBytes l) expTag c0Val).linkedOpt lv := by
  have evalSeg : ∀ {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : SourceValue F}
      {m m' : Heap F} {vba : SourceValue F} {css : List (Call F)},
      «Aggregation::aggr_parse_eval_discharge_out».Seg_qvnixeyk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
        (natV c0Val) m vba m' css →
      m' = m ∧
      (c0Val = 10 ∨ c0Val = 11 ∨ c0Val = 12 ∨ c0Val = 13 ∨ c0Val = 16 ∨ c0Val = 17) ∧
      vba = natV (if c0Val == 10 || c0Val == 12 || c0Val == 16 then 0 else 1) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ seg
    cases seg <;> rename_i hv hr hh _
    all_goals
      have hc := natV_inj hc0 (by decide) hv
      subst hr hh
      exact ⟨rfl, by rw [hc]; decide, by rw [hc]; rfl⟩
  let ba := if c0Val == 10 || c0Val == 12 || c0Val == 16 then 0 else 1
  have hba_lt : ba ≤ 1 := by dsimp [ba]; split_ifs <;> omega
  have c_lv : Canon (12 + ba) := lt_of_le_of_lt (by omega) (by decide : 20 < p)
  have c_mp : Canon (16 + ba) := lt_of_le_of_lt (by omega) (by decide : 20 < p)
  have c_mf : Canon (14 + ba) := lt_of_le_of_lt (by omega) (by decide : 20 < p)
  cases «Aggregation::aggr_parse_eval_discharge_out».obs ob with
  | n1 =>
    rename_i rbt tft et rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 seg
      a12 a16 a14 s1 iz1 s2 iz2 iz2z go3 ra4 ld hr hh _
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have hbt : bt.toNat = expTag := natV_inj (canon_of_lt256 bt.toNat_lt) htag et
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, rfl, hs3⟩ := rbtf_step hs2 rbv tfv
    obtain ⟨e1, sp, l4, rd1, hsp, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, bn, l5, rd2, hbn, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, ax, l6, ro1, hax, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, tg, l7, rd3, htg, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, asm, l8, ro2, hasm, hs8, -⟩ := go_step hs7 go2
    obtain ⟨rfl, hc0m, rfl⟩ := evalSeg seg
    obtain rfl := add_ok a12; obtain rfl := add_ok a16; obtain rfl := add_ok a14
    rw [show (.field (12 + (ba : F)) : SourceValue F) = natV (12 + ba) by simp [natV]] at s1
    rw [show (.field (16 + (ba : F)) : SourceValue F) = natV (16 + ba) by simp [natV]] at s2
    obtain ⟨hbv_eq, rfl⟩ := iz_eq_one_iff (canon_of_lt256 bv.toNat_lt) c_lv s1 iz1
    obtain ⟨hc0_ne, rfl⟩ := iz_eq_zero_iff s2 (iz2z ▸ iz2)
    obtain ⟨e6, ev, l9, ro3, hev, hs9, -⟩ := go_step hs8 go3
    obtain ⟨e7, lnk, l10, rd4, hlnk, hs10, -⟩ := ra_step hs9 ra4
    obtain rfl := stream_nil_inv hs10 ld
    subst hr hh
    have key : parseEvalDischargeOut64 (ofBytes (bt :: bf :: bv :: lv)) expTag c0Val =
        ⟨1, ⟨sp, bn, ax, bv.toNat⟩, tg, asm, ev, some lnk⟩ := by
      rcases hc0m with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [parseEvalDischargeOut64, readU8_ofBytes_cons, hbt, hbf, rd1, rd2, ro1, rd3, ro2,
          hbv_eq, ba, ro3, rd4, ofBytes_nil] at hc0_ne ⊢
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), rfl,
      _, _, _, _, _, rfl,
      ⟨_, _, _, rfl, hsp.mono (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))),
        hbn.mono (e3.trans (e4.trans (e5.trans (e6.trans e7)))),
        hax.mono (e4.trans (e5.trans (e6.trans e7))), canon_of_lt256 bv.toNat_lt⟩,
      htg.mono (e5.trans (e6.trans e7)), hasm.mono (e6.trans e7), hev.mono e7,
      repOptAddr64_some_val hlnk⟩
  | other_n1 =>
    rename_i rbt tft et rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 seg
      a12 a16 a14 s1 iz1 iz1ne s2 iz2 iz2z s3 iz3 ra4 ld hr hh _
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have hbt : bt.toNat = expTag := natV_inj (canon_of_lt256 bt.toNat_lt) htag et
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, rfl, hs3⟩ := rbtf_step hs2 rbv tfv
    obtain ⟨e1, sp, l4, rd1, hsp, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, bn, l5, rd2, hbn, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, ax, l6, ro1, hax, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, tg, l7, rd3, htg, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, asm, l8, ro2, hasm, hs8, -⟩ := go_step hs7 go2
    obtain ⟨rfl, hc0m, rfl⟩ := evalSeg seg
    obtain rfl := add_ok a12; obtain rfl := add_ok a16; obtain rfl := add_ok a14
    rw [show (.field (12 + (ba : F)) : SourceValue F) = natV (12 + ba) by simp [natV]] at s1 s2
    rw [show (.field (16 + (ba : F)) : SourceValue F) = natV (16 + ba) by simp [natV]] at s3
    obtain ⟨hbv_ne, rfl⟩ := iz_ne_one_iff s1 iz1 iz1ne
    obtain ⟨hc0_ne, rfl⟩ := iz_eq_zero_iff s2 (iz2z ▸ iz2)
    obtain ⟨hbv_eq, rfl⟩ := iz_eq_one_iff (canon_of_lt256 bv.toNat_lt) c_mp s3 iz3
    obtain ⟨e6, ev, l9, rd4, hev, hs9, -⟩ := ra_step hs8 ra4
    obtain rfl := stream_nil_inv hs9 ld
    subst hr hh
    have key : parseEvalDischargeOut64 (ofBytes (bt :: bf :: bv :: lv)) expTag c0Val =
        ⟨1, ⟨sp, bn, ax, bv.toNat⟩, tg, asm, some ev, none⟩ := by
      rcases hc0m with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [parseEvalDischargeOut64, readU8_ofBytes_cons, hbt, hbf, rd1, rd2, ro1, rd3, ro2,
          hbv_eq, ba, rd4, ofBytes_nil] at hc0_ne ⊢
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), rfl,
      _, _, _, _, _, rfl,
      ⟨_, _, _, rfl, hsp.mono (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
        hbn.mono (e3.trans (e4.trans (e5.trans e6))),
        hax.mono (e4.trans (e5.trans e6)), canon_of_lt256 bv.toNat_lt⟩,
      htg.mono (e5.trans e6), hasm.mono e6, repOptAddr64_some_val hev, repOptAddr64_none_val _⟩
  | other_other =>
    rename_i rbt tft et rbf tff ef rbv tfv ra1 ra2 go1 ra3 go2 seg
      a12 a16 a14 s1 iz1 iz1ne s2 iz2 iz2z s3 iz3 iz3ne hbv_f ld hr hh _
    obtain ⟨rfl, rfl, bt, lt, rfl, rfl, hs1⟩ := rbtf_step hs rbt tft
    have hbt : bt.toNat = expTag := natV_inj (canon_of_lt256 bt.toNat_lt) htag et
    obtain ⟨rfl, rfl, bf, lf, rfl, hbf, hs2⟩ := rbeq_step (by decide) hs1 rbf tff ef
    obtain ⟨rfl, rfl, bv, lv, rfl, rfl, hs3⟩ := rbtf_step hs2 rbv tfv
    obtain ⟨e1, sp, l4, rd1, hsp, hs4, -⟩ := ra_step hs3 ra1
    obtain ⟨e2, bn, l5, rd2, hbn, hs5, -⟩ := ra_step hs4 ra2
    obtain ⟨e3, ax, l6, ro1, hax, hs6, -⟩ := go_step hs5 go1
    obtain ⟨e4, tg, l7, rd3, htg, hs7, -⟩ := ra_step hs6 ra3
    obtain ⟨e5, asm, l8, ro2, hasm, hs8, -⟩ := go_step hs7 go2
    obtain ⟨rfl, hc0m, rfl⟩ := evalSeg seg
    obtain rfl := add_ok a12; obtain rfl := add_ok a16; obtain rfl := add_ok a14
    rw [show (.field (12 + (ba : F)) : SourceValue F) = natV (12 + ba) by simp [natV]] at s1 s2
    rw [show (.field (16 + (ba : F)) : SourceValue F) = natV (16 + ba) by simp [natV]] at s3
    rw [show (.field (14 + (ba : F)) : SourceValue F) = natV (14 + ba) by simp [natV]] at hbv_f
    obtain ⟨hbv_ne1, rfl⟩ := iz_ne_one_iff s1 iz1 iz1ne
    obtain ⟨hc0_ne, rfl⟩ := iz_eq_zero_iff s2 (iz2z ▸ iz2)
    obtain ⟨hbv_ne2, rfl⟩ := iz_ne_one_iff s3 iz3 iz3ne
    have hbv_eq : bv.toNat = 14 + ba := natV_inj (canon_of_lt256 bv.toNat_lt) c_mf hbv_f
    obtain rfl := stream_nil_inv hs8 ld
    subst hr hh
    have key : parseEvalDischargeOut64 (ofBytes (bt :: bf :: bv :: lv)) expTag c0Val =
        ⟨1, ⟨sp, bn, ax, bv.toNat⟩, tg, asm, none, none⟩ := by
      rcases hc0m with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [parseEvalDischargeOut64, readU8_ofBytes_cons, hbt, hbf, rd1, rd2, ro1, rd3, ro2,
          hbv_eq, ba, ofBytes_nil] at hc0_ne ⊢
    rw [key]
    exact ⟨e1.trans (e2.trans (e3.trans (e4.trans e5))), rfl,
      _, _, _, _, _, rfl,
      ⟨_, _, _, rfl, hsp.mono (e2.trans (e3.trans (e4.trans e5))),
        hbn.mono (e3.trans (e4.trans e5)), hax.mono (e4.trans e5), canon_of_lt256 bv.toNat_lt⟩,
      htg.mono e5, hasm, repOptAddr64_none_val _, repOptAddr64_none_val _⟩

/-- `Aggregation::aggr_extract_removed_leaf` refines `aggrExtractRemovedLeaf64` without allocating. -/
theorem extract_removed_leaf_refines : ∀ (B : List Addr64) {A : List Addr64}
    {bv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAL64 h B bv → RepAL64 h A av →
    ObsFn W "Aggregation::aggr_extract_removed_leaf" [bv, av] h r h' cs →
    h' = h ∧ (aggrExtractRemovedLeaf64 B A).ok = 1 ∧
      RepAddr64 h (aggrExtractRemovedLeaf64 B A).removed r
  | [], _, _, _, _, _, _, _, hb, _, ob => by
    cases «Aggregation::aggr_extract_removed_leaf».obs ob with
    | Nil => rename_i ldb _ _ _ _ _; obtain ⟨_, _, he, -, -⟩ := repAL64_cons hb ldb; cases he
    | Cons_n1 => rename_i ldb _ _ _ _; obtain ⟨_, _, he, -, -⟩ := repAL64_cons hb ldb; cases he
    | Cons_other => rename_i ldb _ _ _ _ _ _ _; obtain ⟨_, _, he, -, -⟩ := repAL64_cons hb ldb; cases he
  | d :: D, A, bv, av, r, h, h', cs, hb, ha, ob => by
    cases «Aggregation::aggr_extract_removed_leaf».obs ob with
    | Nil =>
      rename_i ldb lda ldar hr hh _
      obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hb ldb
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain rfl := repAL64_nil ha lda
      obtain rfl := repAL64_nil hD ldar
      subst hr hh
      exact ⟨rfl, rfl, hd⟩
    | Cons_n1 =>
      rename_i ldb lda heq rec _
      obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hb ldb
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨e, E, rfl, hg, hE⟩ := repAL64_cons ha lda
      obtain ⟨rfl, rfl⟩ := aeq1_step hd hg heq rfl
      obtain ⟨rfl, hok, hrep⟩ := extract_removed_leaf_refines D hD hE rec
      refine ⟨rfl, ?_, ?_⟩
      · simp [aggrExtractRemovedLeaf64, hok]
      · simpa [aggrExtractRemovedLeaf64] using hrep
    | Cons_other =>
      rename_i ldb lda heq hne hsame hr hh _
      obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hb ldb
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨e, E, rfl, hg, -⟩ := repAL64_cons ha lda
      obtain ⟨hr0, rfl⟩ := address64_eq_refines hd hg heq
      have hne1 : d ≠ e := fun h1 => hne (by subst h1; simp [hr0])
      obtain ⟨hs1, rfl⟩ := assert_same_list_eq hD ha hsame
      subst hr hh
      refine ⟨rfl, ?_, ?_⟩
      · simp [aggrExtractRemovedLeaf64, hne1, hs1]
      · simpa [aggrExtractRemovedLeaf64, hne1, hs1] using hd

private theorem pack_word_check {h : Heap F} {w : U64Bytes} {wv v0 v1 v2 v3 eqv : SourceValue F}
    {m : Heap F} {cs : List (Call F)} {b0 b1 b2 b3 : UInt8}
    (hw : RepU64 h w wv) (h0 : v0 = byteV b0) (h1 : v1 = byteV b1) (h2 : v2 = byteV b2)
    (h3 : v3 = byteV b3)
    (ob : ObsFn W "UInt64::eq" [wv, .tuple [v0, v1, v2, v3, .field 0, .field 0, .field 0, .field 0]]
      h eqv m cs)
    (heq : eqv = .field 1) :
    m = h ∧ w = U64Bytes.mk b0.toNat b1.toNat b2.toNat b3.toNat 0 0 0 0 := by
  subst h0 h1 h2 h3
  have ok : RepU64 h (U64Bytes.mk b0.toNat b1.toNat b2.toNat b3.toNat 0 0 0 0)
      (.tuple [byteV b0, byteV b1, byteV b2, byteV b3, .field 0, .field 0, .field 0, .field 0]) :=
    ⟨by simp [u64V, byteV, natV], ⟨b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt,
      Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩⟩
  obtain ⟨weq, rfl⟩ := ueq1_step hw ok ob heq
  exact ⟨rfl, weq⟩

/-- `Aggregation::aggr_assert_packed_addr_u64s` refines `aggrAssertPackedAddrU64s64` without
allocating. -/
theorem assert_packed_addr_u64s_refines {ws : U64List} {a : Addr64}
    {wv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hw : RepU64List h ws wv) (ha : RepAddr64 h a av)
    (ob : ObsFn W "Aggregation::aggr_assert_packed_addr_u64s" [wv, av] h r h' cs) :
    h' = h ∧ aggrAssertPackedAddrU64s64 ws a = 1 := by
  cases «Aggregation::aggr_assert_packed_addr_u64s».obs ob
  rename_i lda l0 l1 l2 l3 l4 l5 l6 l7 l8
    p0 p1 p2 p3 q0 e0 p4 p5 p6 p7 q1 e1 p8 p9 p10 p11 q2 e2 p12 p13 p14 p15 q3 e3
    p16 p17 p18 p19 q4 e4 p20 p21 p22 p23 q5 e5 p24 p25 p26 p27 q6 e6 p28 p29 p30 p31 q7 e7
    _ hh _
  obtain rfl := Except.ok.inj (ha.load.symm.trans lda)
  obtain ⟨w0, ws1, rfl, hw0, hr1⟩ := repU64_cons_inv hw l0
  obtain ⟨w1, ws2, rfl, hw1, hr2⟩ := repU64_cons_inv hr1 l1
  obtain ⟨w2, ws3, rfl, hw2, hr3⟩ := repU64_cons_inv hr2 l2
  obtain ⟨w3, ws4, rfl, hw3, hr4⟩ := repU64_cons_inv hr3 l3
  obtain ⟨w4, ws5, rfl, hw4, hr5⟩ := repU64_cons_inv hr4 l4
  obtain ⟨w5, ws6, rfl, hw5, hr6⟩ := repU64_cons_inv hr5 l5
  obtain ⟨w6, ws7, rfl, hw6, hr7⟩ := repU64_cons_inv hr6 l6
  obtain ⟨w7, ws8, rfl, hw7, hr8⟩ := repU64_cons_inv hr7 l7
  obtain rfl := repU64_nil_inv hr8 l8
  have hp : ∀ (i : Nat) (hi : i < 64) {v : SourceValue F},
      projectValue (addr64V a) i = .ok v → v = byteV (a[i]'hi) := fun i hi {_} hpr => by
    have := Except.ok.inj ((projectValue_addr64V a i hi).symm.trans hpr)
    exact this.symm
  obtain ⟨rfl, rfl⟩ := pack_word_check hw0 (hp 0 (by decide) p0) (hp 1 (by decide) p1)
    (hp 2 (by decide) p2) (hp 3 (by decide) p3) q0 e0
  obtain ⟨rfl, rfl⟩ := pack_word_check hw1 (hp 4 (by decide) p4) (hp 5 (by decide) p5)
    (hp 6 (by decide) p6) (hp 7 (by decide) p7) q1 e1
  obtain ⟨rfl, rfl⟩ := pack_word_check hw2 (hp 8 (by decide) p8) (hp 9 (by decide) p9)
    (hp 10 (by decide) p10) (hp 11 (by decide) p11) q2 e2
  obtain ⟨rfl, rfl⟩ := pack_word_check hw3 (hp 12 (by decide) p12) (hp 13 (by decide) p13)
    (hp 14 (by decide) p14) (hp 15 (by decide) p15) q3 e3
  obtain ⟨rfl, rfl⟩ := pack_word_check hw4 (hp 16 (by decide) p16) (hp 17 (by decide) p17)
    (hp 18 (by decide) p18) (hp 19 (by decide) p19) q4 e4
  obtain ⟨rfl, rfl⟩ := pack_word_check hw5 (hp 20 (by decide) p20) (hp 21 (by decide) p21)
    (hp 22 (by decide) p22) (hp 23 (by decide) p23) q5 e5
  obtain ⟨rfl, rfl⟩ := pack_word_check hw6 (hp 24 (by decide) p24) (hp 25 (by decide) p25)
    (hp 26 (by decide) p26) (hp 27 (by decide) p27) q6 e6
  obtain ⟨rfl, rfl⟩ := pack_word_check hw7 (hp 28 (by decide) p28) (hp 29 (by decide) p29)
    (hp 30 (by decide) p30) (hp 31 (by decide) p31) q7 e7
  subst hh
  exact ⟨rfl, by simp [aggrAssertPackedAddrU64s64, Refine.Mmcs.u64BytesEq_eq]⟩

/-! ### Ixon `TagN0`, `TagN4`, expression skipper, role lookup, and `@Eq` record verifier -/

private theorem glValBytes_eq_of_b7_zero {x : U64Bytes} (hx : U64Ok x) (hb7 : x.b7 = 0) :
    glValBytes x = CompressWrapSpec.u64BytesToNat x := by
  rw [CompressWrapSpec.glValBytes_eq_mod, Nat.mod_eq_of_lt]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ := hx
  unfold CompressWrapSpec.u64BytesToNat glPrime; rw [hb7]; omega

/-- `Aggregation::aggr_read_tagn0` refines `aggrReadTagN0` with value `< 2^56` and strictly
shrinking stream. -/
theorem read_tagn0_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_tagn0" [s] h r h' cs) :
    h' = h ∧ ∃ (v : Nat) (l' : List UInt8) (rest : SourceValue F),
      v < 2 ^ 56 ∧ aggrReadTagN0 (ofBytes l) = { ok := 1, val := v, rest := ofBytes l' } ∧
      r = .tuple [natV v, rest] ∧ Stream h l' rest ∧ l'.length < l.length := by
  have bit0 : ∀ {b : UInt8} {k : Nat}, ((b.toNat / k % 2 : Nat) : F) = 0 → b.toNat / k % 2 = 0 :=
    fun h => natCast_inj (by show _ < 18446744069414584321; omega) (by decide) (by simpa using h)
  have bit_ne0 : ∀ {b : UInt8} {k : Nat},
      (natV (b.toNat / k % 2) : SourceValue F) ≠ .field 0 → b.toNat / k % 2 = 1 := by
    intro b k hne
    have hlt : b.toNat / k % 2 < 2 := Nat.mod_lt _ (by decide)
    by_contra h0; exact hne (by simp [natV, show b.toNat / k % 2 = 0 by omega])
  have sub_eq : ∀ {b : UInt8} {k c : Nat} (hk : k < 256) (hc : c < 256) (hbk : k ≤ b.toNat),
      evalBinOp .sub (natV b.toNat) (natV k) = .ok (natV c) →
      b.toNat = k + c := by
    intro b k c hk hc hbk h
    have hf := sub_ok h
    have h' : ((b.toNat : F)) = (((k + c : Nat) : F)) := by
      push_cast; exact eq_add_of_sub_eq' (Value.field.inj hf).symm
    exact natCast_inj (canon_of_lt256 b.toNat_lt) (small_canon (by omega)) h'
  cases «Aggregation::aggr_read_tagn0».obs ob with
  | n0 =>
    rename_i rb bd tf p7 hr hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    have hb7 := bit0 (Value.field.inj (Except.ok.inj p7))
    have hblt : b.toNat < 128 := by have := b.toNat_lt; omega
    subst hr hh
    exact ⟨rfl, b.toNat, l1, _, by omega, by simp [aggrReadTagN0, readU8_ofBytes_cons, hblt],
      rfl, s1, by simp⟩
  | other_n0 =>
    rename_i rb bd tf p7 n7 p6 rb1 hr hs1 hm1 ha1 tf1 ha2 hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.1] at p6
    obtain rfl := Except.ok.inj p7
    have hb7 := bit_ne0 n7
    have hb6 := bit0 (Value.field.inj (Except.ok.inj p6))
    have hb_lo : 128 ≤ b.toNat := by have := b.toNat_lt; omega
    have hb_hi : b.toNat < 192 := by have := b.toNat_lt; omega
    obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
    obtain rfl := sub_ok hs1; obtain rfl := mul_ok hm1; obtain rfl := add_ok ha1
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1; obtain rfl := add_ok ha2
    subst hr hh
    have h1 := b1.toNat_lt
    refine ⟨rfl, 128 + (b.toNat - 128) * 256 + b1.toNat, l2, _, by omega, ?_, ?_, s2, by simp⟩
    · simp [aggrReadTagN0, readU8_ofBytes_cons, hb_hi, show ¬ b.toNat < 128 by omega]
    · simp only [natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb_lo]; push_cast; ring
  | other_other_n0 =>
    rename_i rb bd tf p7 n7 p6 n6 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.1] at p6
    obtain rfl := Except.ok.inj p7; obtain rfl := Except.ok.inj p6
    have hb7 := bit_ne0 n7; have hb6 := bit_ne0 n6
    have hb192 : b.toNat = 192 := sub_eq (k := 192) (by decide) (by decide) (by omega) hsub
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru16_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, 16512 + v, l2, _, by omega,
      by simp [aggrReadTagN0, readU8_ofBytes_cons, hb192, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n1 =>
    rename_i rb bd tf p7 n7 p6 n6 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.1] at p6
    obtain rfl := Except.ok.inj p7; obtain rfl := Except.ok.inj p6
    have hb7 := bit_ne0 n7; have hb6 := bit_ne0 n6
    have hb193 : b.toNat = 193 := sub_eq (k := 192) (by decide) (by decide) (by omega) hsub
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru24_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, 82048 + v, l2, _, by omega,
      by simp [aggrReadTagN0, readU8_ofBytes_cons, hb193, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n2 =>
    rename_i rb bd tf p7 n7 p6 n6 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.1] at p6
    obtain rfl := Except.ok.inj p7; obtain rfl := Except.ok.inj p6
    have hb7 := bit_ne0 n7; have hb6 := bit_ne0 n6
    have hb194 : b.toNat = 194 := sub_eq (k := 192) (by decide) (by decide) (by omega) hsub
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru32_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, 16859264 + v, l2, _, by omega,
      by simp [aggrReadTagN0, readU8_ofBytes_cons, hb194, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n3 =>
    rename_i rb bd tf p7 n7 p6 n6 hsub ru pr6 hlt hlt1 hr htf64 ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.2] at p7
    rw [(proj_bitsV b.toNat).2.2.2.2.2.2.1] at p6
    obtain rfl := Except.ok.inj p7; obtain rfl := Except.ok.inj p6
    have hb7 := bit_ne0 n7; have hb6 := bit_ne0 n6
    have hb195 : b.toNat = 195 := sub_eq (k := 192) (by decide) (by decide) (by omega) hsub
    obtain ⟨rfl, u, l2, huOk, hru, rfl, s2, hlen⟩ := ru64_step s1 ru
    have hpr : projectValue (u64V u) 6 = .ok (natV u.b6) := rfl
    rw [hpr] at pr6; obtain rfl := Except.ok.inj pr6
    obtain ⟨rfl, a6, c255, ha6, hc255, ea6, ec255, erlt⟩ := less_than_spec hlt
    have eu6 : u.b6 = a6 := natV_inj (canon_of_lt256 huOk.2.2.2.2.2.2.1) (canon_of_lt256 ha6) ea6
    have ec : c255 = 255 := natCast_inj (canon_of_lt256 hc255) (by decide) (Value.field.inj ec255).symm
    subst eu6 ec
    have hu6lt : u.b6 < 255 := by
      rw [hlt1] at erlt; by_contra hge; rw [ite_eq_right hge] at erlt; exact one_ne_zero (Value.field.inj erlt)
    obtain ⟨hu7, rfl, rfl⟩ := to_field_spec huOk htf64.erase
    obtain rfl := add_ok ha
    have hgl := glValBytes_eq_of_b7_zero huOk hu7
    have hult : CompressWrapSpec.u64BytesToNat u < 255 * 2 ^ 48 := by
      obtain ⟨k0, k1, k2, k3, k4, k5, _, _⟩ := huOk
      unfold CompressWrapSpec.u64BytesToNat; omega
    subst hr hh
    refine ⟨rfl, 4311826560 + glValBytes u, l2, _, by omega, ?_, ?_, s2, by simp; omega⟩
    · simp [aggrReadTagN0, readU8_ofBytes_cons, hb195, hru, hu7, show ¬ 255 ≤ u.b6 by omega]
    · simp [natV, hgl]

private theorem rt0_step {l : List UInt8} {s v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_tagn0" [s] h (.tuple [v, r]) h' cs) :
    h' = h ∧ ∃ (n : Nat) (l' : List UInt8),
      n < 2 ^ 56 ∧ aggrReadTagN0 (ofBytes l) = { ok := 1, val := n, rest := ofBytes l' } ∧
      v = natV n ∧ Stream h l' r ∧ l'.length < l.length := by
  obtain ⟨rfl, n, l', r', hn, hrt, hv, hs', hlen⟩ := read_tagn0_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact ⟨rfl, n, l', hn, hrt, rfl, hs', hlen⟩

/-- `Aggregation::aggr_skip_tagn0_n` refines `aggrSkipTagN0N` without allocating. -/
theorem skip_tagn0_n_refines : ∀ (n : Nat) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon n → Stream h l s →
    ObsFn W "Aggregation::aggr_skip_tagn0_n" [s, natV n] h r h' cs →
    h' = h ∧ ∃ l' : List UInt8,
      aggrSkipTagN0N (ofBytes l) n = { ok := 1, rest := ofBytes l' } ∧
      Stream h l' r ∧ l'.length + n ≤ l.length
  | 0, l, s, r, h, h', cs, _, hs, ob => by
    cases «Aggregation::aggr_skip_tagn0_n».obs ob with
    | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨rfl, l, rfl, hs, by omega⟩
    | other => rename_i hne _ _ _ _; exact absurd rfl hne
  | n + 1, l, s, r, h, h', cs, hn, hs, ob => by
    cases «Aggregation::aggr_skip_tagn0_n».obs ob with
    | n0 => rename_i hz _ _ _; have := natV_inj hn (by decide : Canon 0) hz; omega
    | other =>
      rename_i _ hrt hsub rec _
      obtain ⟨rfl, _, l1, -, hrt1, -, s1, hlen1⟩ := rt0_step hs hrt
      obtain rfl := natV_sub_one hsub
      obtain ⟨rfl, l2, hsk, s2, hlen2⟩ :=
        skip_tagn0_n_refines n (lt_of_lt_of_le (Nat.lt_succ_self n) hn.le) s1 rec
      exact ⟨rfl, l2, by simp [aggrSkipTagN0N, hrt1, hsk], s2, by omega⟩

private theorem tagn4_nibble_decode {b : UInt8} {vhi vlo : SourceValue F}
    {x4 x5 m5 a45 x6 m6 a46 x7 m7 x0 x1 m1 a01 x2 m2 a02 x3 m3 : SourceValue F}
    (p4 : projectValue (bitsV b.toNat) 4 = .ok x4)
    (p5 : projectValue (bitsV b.toNat) 5 = .ok x5)
    (hm5 : evalBinOp .mul (.field 2) x5 = .ok m5) (ha45 : evalBinOp .add x4 m5 = .ok a45)
    (p6 : projectValue (bitsV b.toNat) 6 = .ok x6)
    (hm6 : evalBinOp .mul (.field 4) x6 = .ok m6) (ha46 : evalBinOp .add a45 m6 = .ok a46)
    (p7 : projectValue (bitsV b.toNat) 7 = .ok x7)
    (hm7 : evalBinOp .mul (.field 8) x7 = .ok m7) (ha47 : evalBinOp .add a46 m7 = .ok vhi)
    (p0 : projectValue (bitsV b.toNat) 0 = .ok x0)
    (p1 : projectValue (bitsV b.toNat) 1 = .ok x1)
    (hm1 : evalBinOp .mul (.field 2) x1 = .ok m1) (ha01 : evalBinOp .add x0 m1 = .ok a01)
    (p2 : projectValue (bitsV b.toNat) 2 = .ok x2)
    (hm2 : evalBinOp .mul (.field 4) x2 = .ok m2) (ha02 : evalBinOp .add a01 m2 = .ok a02)
    (p3 : projectValue (bitsV b.toNat) 3 = .ok x3)
    (hm3 : evalBinOp .mul (.field 8) x3 = .ok m3) (ha03 : evalBinOp .add a02 m3 = .ok vlo) :
    vhi = natV (b.toNat / 16) ∧ vlo = natV (b.toNat % 16) := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := proj_bitsV b.toNat
  rw [q0] at p0; rw [q1] at p1; rw [q2] at p2; rw [q3] at p3
  rw [q4] at p4; rw [q5] at p5; rw [q6] at p6; rw [q7] at p7
  cases p0; cases p1; cases p2; cases p3; cases p4; cases p5; cases p6; cases p7
  obtain rfl := mul_ok hm5; obtain rfl := add_ok ha45
  obtain rfl := mul_ok hm6; obtain rfl := add_ok ha46
  obtain rfl := mul_ok hm7; obtain rfl := add_ok ha47
  obtain rfl := mul_ok hm1; obtain rfl := add_ok ha01
  obtain rfl := mul_ok hm2; obtain rfl := add_ok ha02
  obtain rfl := mul_ok hm3; obtain rfl := add_ok ha03
  have hb := b.toNat_lt
  constructor
  · simp only [natV, Value.field.injEq]
    have hq : b.toNat / 16 = b.toNat / 16 % 2 + 2 * (b.toNat / 32 % 2) +
        4 * (b.toNat / 64 % 2) + 8 * (b.toNat / 128 % 2) := by omega
    conv_rhs => rw [hq]
    push_cast; ring
  · simp only [natV, Value.field.injEq]
    have hr : b.toNat % 16 = b.toNat % 2 + 2 * (b.toNat / 2 % 2) +
        4 * (b.toNat / 4 % 2) + 8 * (b.toNat / 8 % 2) := by omega
    conv_rhs => rw [hr]
    push_cast; ring

private theorem aggrDivMod16_eq (n : Nat) : aggrDivMod16 n = { q := n / 16, r := n % 16 } := rfl

private theorem aggrDivMod4_eq (n : Nat) : aggrDivMod4 n = { q := n / 4, r := n % 4 } := rfl

/-- `Aggregation::aggr_read_tagn4` refines `aggrReadTagN4` with `flag < 16`, `val < 2^56`,
and strictly shrinking stream. -/
theorem read_tagn4_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_tagn4" [s] h r h' cs) :
    h' = h ∧ ∃ (fl v : Nat) (l' : List UInt8) (rest : SourceValue F),
      fl < 16 ∧ v < 2 ^ 56 ∧
      aggrReadTagN4 (ofBytes l) = { ok := 1, flag := fl, val := v, rest := ofBytes l' } ∧
      r = .tuple [natV fl, natV v, rest] ∧ Stream h l' rest ∧ l'.length < l.length := by
  have bit0 : ∀ {n : Nat}, ((n / 8 % 2 : Nat) : F) = 0 → n % 16 < 8 := fun {n} h => by
    have := natCast_inj (a := n / 8 % 2) (by show _ < 18446744069414584321; omega) (by decide : Canon 0) (by simpa using h)
    omega
  have bit_ne0 : ∀ {n k : Nat},
      (natV (n / k % 2) : SourceValue F) ≠ .field 0 → n / k % 2 = 1 := by
    intro n k hne
    have hlt : n / k % 2 < 2 := Nat.mod_lt _ (by decide)
    by_contra h0; exact hne (by simp [natV, show n / k % 2 = 0 by omega])
  have bit2_0 : ∀ {n : Nat}, ((n / 4 % 2 : Nat) : F) = 0 → n / 4 % 2 = 0 := fun h =>
    natCast_inj (by show _ < 18446744069414584321; omega) (by decide) (by simpa using h)
  have sub12 : ∀ {b : UInt8} {c : Nat} (hc : c < 4),
      evalBinOp .sub (natV (b.toNat % 16)) (.field 12) = .ok (.field (c : F)) →
      b.toNat % 16 = 12 + c := by
    intro b c hc h
    have hf := sub_ok h
    have heq : ((b.toNat % 16 : Nat) : F) = (((12 + c : Nat) : F)) := by
      push_cast; exact eq_add_of_sub_eq' (Value.field.inj hf).symm
    exact natCast_inj (small_canon (by omega)) (small_canon (by omega)) heq
  cases «Aggregation::aggr_read_tagn4».obs ob with
  | n0 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 hr hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    rw [(proj_bitsV b.toNat).2.2.2.1] at pr3
    have hlt := bit0 (Value.field.inj (Except.ok.inj pr3))
    subst hr hh
    exact ⟨rfl, b.toNat / 16, b.toNat % 16, l1, _, by have := b.toNat_lt; omega, by omega,
      by simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hlt], rfl, s1, by simp⟩
  | other_n0 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 n3 pr2 rb1 hr hs1 hm1 ha1 tf1 ha2 hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    rw [(proj_bitsV b.toNat).2.2.2.1] at pr3; obtain rfl := Except.ok.inj pr3
    rw [(proj_bitsV b.toNat).2.2.1] at pr2
    have hb3 := bit_ne0 n3
    have hb2 := bit2_0 (Value.field.inj (Except.ok.inj pr2))
    have hlo : 8 ≤ b.toNat % 16 := by omega
    have hhi : b.toNat % 16 < 12 := by omega
    obtain ⟨rfl, b1, l2, rfl, rfl, s2⟩ := rb_step s1 rb1
    obtain rfl := sub_ok hs1; obtain rfl := mul_ok hm1; obtain rfl := add_ok ha1
    obtain ⟨rfl, rfl, -⟩ := to_field_refines tf1; obtain rfl := add_ok ha2
    subst hr hh
    have hb := b.toNat_lt; have h1 := b1.toNat_lt
    refine ⟨rfl, b.toNat / 16, 8 + (b.toNat % 16 - 8) * 256 + b1.toNat, l2, _,
      by omega, by omega, ?_, ?_, s2, by simp⟩
    · simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hhi, show ¬ b.toNat % 16 < 8 by omega]
    · simp only [natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true, true_and]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hlo]; push_cast; ring
  | other_other_n0 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 n3 pr2 n2 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    have hrem : b.toNat % 16 = 12 := sub12 (c := 0) (by decide) (by simpa using hsub)
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru16_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, b.toNat / 16, 1032 + v, l2, _, by have := b.toNat_lt; omega, by omega,
      by simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hrem, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n1 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 n3 pr2 n2 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    have hrem : b.toNat % 16 = 13 := sub12 (c := 1) (by decide) (by simpa using hsub)
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru24_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, b.toNat / 16, 66568 + v, l2, _, by have := b.toNat_lt; omega, by omega,
      by simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hrem, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n2 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 n3 pr2 n2 hsub ru hr ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    have hrem : b.toNat % 16 = 14 := sub12 (c := 2) (by decide) (by simpa using hsub)
    obtain ⟨rfl, v, l2, hv, hru, rfl, s2, hlen⟩ := ru32_step s1 ru
    obtain rfl := add_ok ha
    subst hr hh
    exact ⟨rfl, b.toNat / 16, 16843784 + v, l2, _, by have := b.toNat_lt; omega, by omega,
      by simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hrem, hru],
      by simp [natV], s2, by simp; omega⟩
  | other_other_n3 =>
    rename_i rb bd p4 p5 m5 a45 p6 m6 a46 p7 m7 a47 p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
      pr3 n3 pr2 n2 hsub ru pr6 hlt hlt1 hr htf64 ha hh _
    obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
    obtain ⟨rfl, rfl⟩ := bit_decomposition_refines b.toNat_lt bd.erase
    obtain ⟨rfl, rfl⟩ := tagn4_nibble_decode p4 p5 m5 a45 p6 m6 a46 p7 m7 a47
      p0 p1 m1 a01 p2 m2 a02 p3 m3 a03
    have hrem : b.toNat % 16 = 15 := sub12 (c := 3) (by decide) (by simpa using hsub)
    obtain ⟨rfl, u, l2, huOk, hru, rfl, s2, hlen⟩ := ru64_step s1 ru
    have hpr : projectValue (u64V u) 6 = .ok (natV u.b6) := rfl
    rw [hpr] at pr6; obtain rfl := Except.ok.inj pr6
    obtain ⟨rfl, a6, c255, ha6, hc255, ea6, ec255, erlt⟩ := less_than_spec hlt
    have eu6 : u.b6 = a6 := natV_inj (canon_of_lt256 huOk.2.2.2.2.2.2.1) (canon_of_lt256 ha6) ea6
    have ec : c255 = 255 := natCast_inj (canon_of_lt256 hc255) (by decide) (Value.field.inj ec255).symm
    subst eu6 ec
    have hu6lt : u.b6 < 255 := by
      rw [hlt1] at erlt; by_contra hge; rw [ite_eq_right hge] at erlt; exact one_ne_zero (Value.field.inj erlt)
    obtain ⟨hu7, rfl, rfl⟩ := to_field_spec huOk htf64.erase
    obtain rfl := add_ok ha
    have hgl := glValBytes_eq_of_b7_zero huOk hu7
    have hult : CompressWrapSpec.u64BytesToNat u < 255 * 2 ^ 48 := by
      obtain ⟨k0, k1, k2, k3, k4, k5, _, _⟩ := huOk
      unfold CompressWrapSpec.u64BytesToNat; omega
    subst hr hh
    refine ⟨rfl, b.toNat / 16, 4311811080 + glValBytes u, l2, _,
      by have := b.toNat_lt; omega, by omega, ?_, ?_, s2, by simp; omega⟩
    · simp [aggrReadTagN4, readU8_ofBytes_cons, aggrDivMod16_eq, hrem, hru, hu7,
        show ¬ 255 ≤ u.b6 by omega]
    · simp [natV, hgl]

private theorem rt4_step {l : List UInt8} {s flv vv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_read_tagn4" [s] h (.tuple [flv, vv, r]) h' cs) :
    h' = h ∧ ∃ (fl v : Nat) (l' : List UInt8),
      fl < 16 ∧ v < 2 ^ 56 ∧
      aggrReadTagN4 (ofBytes l) = { ok := 1, flag := fl, val := v, rest := ofBytes l' } ∧
      flv = natV fl ∧ vv = natV v ∧ Stream h l' r ∧ l'.length < l.length := by
  obtain ⟨rfl, fl, v, l', r', hfl, hv, hrt, ht, hs', hlen⟩ := read_tagn4_refines hs ob
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht
  obtain ⟨rfl, rfl, rfl⟩ := ht
  exact ⟨rfl, fl, v, l', hfl, hv, hrt, rfl, rfl, hs', hlen⟩

private theorem aggrSkipExprsFuel_mono : ∀ {f1 f2 c : Nat} {s s' : ByteList},
    f1 ≤ f2 → aggrSkipExprsFuel f1 c s = { ok := 1, rest := s' } →
    aggrSkipExprsFuel f2 c s = { ok := 1, rest := s' }
  | 0, f2, c, s, s', _, h => by
    simp only [aggrSkipExprsFuel] at h
    split_ifs at h with hc
    · have rfl_c : c = 0 := by simpa using hc
      subst rfl_c; cases f2 <;> simpa [aggrSkipExprsFuel] using h
    · cases h
  | f1 + 1, 0, _, _, _, hle, _ => by omega
  | f1 + 1, f2 + 1, 0, s, s', _, h => by simpa [aggrSkipExprsFuel] using h
  | f1 + 1, f2 + 1, c + 1, s, s', hle, h => by
    unfold aggrSkipExprsFuel at h ⊢
    dsimp only at h ⊢
    split_ifs at h ⊢ <;> first | exact h | exact aggrSkipExprsFuel_mono (by omega) h

private theorem aggrSkipExprsFuel_comp : ∀ {f1 f2 a b : Nat} {s s1 s2 : ByteList},
    aggrSkipExprsFuel f1 a s = { ok := 1, rest := s1 } →
    aggrSkipExprsFuel f2 b s1 = { ok := 1, rest := s2 } →
    aggrSkipExprsFuel (f1 + f2) (a + b) s = { ok := 1, rest := s2 }
  | 0, f2, a, b, s, s1, s2, h1, h2 => by
    simp only [aggrSkipExprsFuel] at h1
    split_ifs at h1 with ha
    · have : a = 0 := by simpa using ha
      subst this
      simp only [SkipExprOut.mk.injEq, true_and] at h1; subst h1
      simpa using h2
    · cases h1
  | f1 + 1, f2, 0, b, s, s1, s2, h1, h2 => by
    simp only [aggrSkipExprsFuel, SkipExprOut.mk.injEq, true_and] at h1; subst h1
    simpa using aggrSkipExprsFuel_mono (Nat.le_add_left f2 (f1 + 1)) h2
  | f1 + 1, f2, a + 1, b, s, s1, s2, h1, h2 => by
    rw [Nat.succ_add, Nat.succ_add]
    unfold aggrSkipExprsFuel at h1 ⊢
    dsimp only at h1 ⊢
    split_ifs at h1 ⊢ <;>
      first
      | cases h1
      | exact aggrSkipExprsFuel_comp h1 h2
      | (rw [show 1 + (a + b) = 1 + a + b by omega]; exact aggrSkipExprsFuel_comp h1 h2)
      | (rw [show 1 + (aggrReadTagN4 s).val + (a + b) = 1 + (aggrReadTagN4 s).val + a + b by omega]
         exact aggrSkipExprsFuel_comp h1 h2)
      | (rw [show 3 + (a + b) = 3 + a + b by omega]; exact aggrSkipExprsFuel_comp h1 h2)

private theorem skip_expr_mutual : ∀ (k : Nat),
    (∀ {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      cs.length < k → Stream h l s →
      ObsFn W "Aggregation::aggr_skip_expr" [s] h r h' cs →
      h' = h ∧ ∃ (l' : List UInt8) (f : Nat),
        f ≤ l.length - l'.length ∧ l'.length < l.length ∧
        aggrSkipExprsFuel f 1 (ofBytes l) = { ok := 1, rest := ofBytes l' } ∧ Stream h l' r) ∧
    (∀ (n : Nat) {l : List UInt8} {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      cs.length < k → Canon n → Stream h l s →
      ObsFn W "Aggregation::aggr_skip_exprs_n" [s, natV n] h r h' cs →
      h' = h ∧ ∃ (l' : List UInt8) (f : Nat),
        f ≤ l.length - l'.length ∧ l'.length ≤ l.length ∧
        aggrSkipExprsFuel f n (ofBytes l) = { ok := 1, rest := ofBytes l' } ∧ Stream h l' r)
  | 0 => ⟨fun h => by omega, fun _ h => by omega⟩
  | k + 1 => by
    obtain ⟨ihE, ihN⟩ := skip_expr_mutual k
    constructor
    · intro l s r h h' cs hk hs ob
      cases «Aggregation::aggr_skip_expr».obs ob with
      | n0 | n1 | n5 | n6 | n11 =>
        rename_i ert hr hh _
        obtain ⟨rfl, fl, v, l1, hfl, -, hrt, efl, -, s1, hlen1⟩ := rt4_step hs ert
        have hfl_eq := natV_inj (by decide : Canon _) (canon_of_lt256 (by omega)) efl
        subst hr hh hfl_eq
        refine ⟨rfl, l1, 1, by omega, hlen1, ?_, s1⟩
        simp [aggrSkipExprsFuel, hrt]
      | n2 | n3 =>
        rename_i ert hadd hsk hcs
        obtain ⟨rfl, fl, v, l1, hfl, hv, hrt, efl, rfl, s1, hlen1⟩ := rt4_step hs ert
        have hfl_eq := natV_inj (by decide : Canon _) (canon_of_lt256 (by omega)) efl
        subst hfl_eq
        obtain rfl := one_add_natV hadd
        obtain ⟨rfl, l2, hsk', s2, hlen2⟩ := skip_tagn0_n_refines (1 + v)
          (small_canon (by omega)) s1 hsk
        refine ⟨rfl, l2, 1, by omega, by omega, ?_, s2⟩
        simp [aggrSkipExprsFuel, hrt, hsk']
      | n4 =>
        rename_i ert hrt0 rec hcs
        obtain ⟨rfl, fl, v, l1, hfl, -, hrt, efl, -, s1, hlen1⟩ := rt4_step hs ert
        have hfl_eq := natV_inj (by decide : Canon 4) (canon_of_lt256 (by omega)) efl
        subst hfl_eq
        obtain ⟨rfl, _, l2, -, hrt0', -, s2, hlen2⟩ := rt0_step s1 hrt0
        obtain ⟨rfl, l3, f, hf, hlen3, hskip, s3⟩ := ihE
          (by rw [hcs] at hk; simp only [List.length_cons, List.length_append] at hk; omega) s2 rec
        refine ⟨rfl, l3, f + 1, by omega, by omega, ?_, s3⟩
        simp [aggrSkipExprsFuel, hrt, hrt0', hskip]
      | n7 | n8 | n9 =>
        rename_i ert hiz hiz0 hadd rec hcs
        obtain ⟨rfl, fl, v, l1, hfl, hv, hrt, efl, rfl, s1, hlen1⟩ := rt4_step hs ert
        have hfl_eq := natV_inj (by decide : Canon _) (canon_of_lt256 (by omega)) efl
        subst hfl_eq
        obtain ⟨hev, rfl⟩ := is_zero hiz.erase
        have hvne : v ≠ 0 := by
          intro hv0; subst hv0; simp [hiz0] at hev
        obtain rfl := one_add_natV hadd
        obtain ⟨rfl, l2, f, hf, hlen2, hskip, s2⟩ := ihN (1 + v)
          (by rw [hcs] at hk; simp only [List.length_cons, List.length_append] at hk; omega)
          (small_canon (by omega)) s1 rec
        refine ⟨rfl, l2, f + 1, by omega, by omega, ?_, s2⟩
        simp [aggrSkipExprsFuel, hrt, hvne, hskip]
      | n10 =>
        rename_i ert rec hcs
        obtain ⟨rfl, fl, v, l1, hfl, -, hrt, efl, -, s1, hlen1⟩ := rt4_step hs ert
        have hfl_eq := natV_inj (by decide : Canon 10) (canon_of_lt256 (by omega)) efl
        subst hfl_eq
        obtain ⟨rfl, l2, f, hf, hlen2, hskip, s2⟩ := ihN 3
          (by rw [hcs] at hk; simp only [List.length_cons, List.length_append] at hk; omega)
          (by decide) s1 rec
        refine ⟨rfl, l2, f + 1, by omega, by omega, ?_, s2⟩
        simp [aggrSkipExprsFuel, hrt, hskip]
    · intro n l s r h h' cs hk hn hs ob
      cases n with
      | zero =>
        cases «Aggregation::aggr_skip_exprs_n».obs ob with
        | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨rfl, l, 0, by omega, le_rfl, rfl, hs⟩
        | other => rename_i hne _ _ _ _; exact absurd rfl hne
      | succ n =>
        cases «Aggregation::aggr_skip_exprs_n».obs ob with
        | n0 =>
          rename_i hz _ _ _
          have := natV_inj hn (by decide : Canon 0) hz; omega
        | other =>
          rename_i _ h1 hsub h2 hcs
          obtain ⟨rfl, l1, f1, hf1, hl1, hs1', s1⟩ :=
            ihE (by rw [hcs] at hk; simp only [List.length_cons, List.length_append] at hk; omega) hs h1
          obtain rfl := natV_sub_one hsub
          obtain ⟨rfl, l2, f2, hf2, hl2, hs2', s2⟩ :=
            ihN n (by rw [hcs] at hk; simp only [List.length_cons, List.length_append] at hk; omega)
            (lt_of_lt_of_le (Nat.lt_succ_self n) hn.le) s1 h2
          refine ⟨rfl, l2, f1 + f2, by omega, by omega, ?_, s2⟩
          rw [show n + 1 = 1 + n by omega]
          exact aggrSkipExprsFuel_comp hs1' hs2'

/-- `Aggregation::aggr_skip_expr` refines `aggrSkipExprsFuel (|l| + 1) 1` without allocating. -/
theorem skip_expr_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_skip_expr" [s] h r h' cs) :
    h' = h ∧ ∃ l' : List UInt8,
      aggrSkipExprsFuel (byteListLen (ofBytes l) + 1) 1 (ofBytes l) =
        { ok := 1, rest := ofBytes l' } ∧ Stream h l' r ∧ l'.length < l.length := by
  obtain ⟨rfl, l', f, hf, hlen, hsk, s'⟩ := (skip_expr_mutual (cs.length + 1)).1 (Nat.lt_succ_self _) hs ob
  refine ⟨rfl, l', ?_, s', hlen⟩
  rw [WireBridge.byteListLen_ofBytes]
  exact aggrSkipExprsFuel_mono (by omega) hsk

/-- `Aggregation::aggr_skip_exprs_n` refines `aggrSkipExprsFuel (|l| + 1) n` without allocating. -/
theorem skip_exprs_n_refines {n : Nat} (hn : Canon n) {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_skip_exprs_n" [s, natV n] h r h' cs) :
    h' = h ∧ ∃ l' : List UInt8,
      aggrSkipExprsFuel (byteListLen (ofBytes l) + 1) n (ofBytes l) =
        { ok := 1, rest := ofBytes l' } ∧ Stream h l' r ∧ l'.length ≤ l.length := by
  obtain ⟨rfl, l', f, hf, hlen, hsk, s'⟩ :=
    (skip_expr_mutual (cs.length + 1)).2 n (Nat.lt_succ_self _) hn hs ob
  refine ⟨rfl, l', ?_, s', hlen⟩
  rw [WireBridge.byteListLen_ofBytes]
  exact aggrSkipExprsFuel_mono (by omega) hsk

/-- `Aggregation::aggr_find_role_addr` refines `aggrFindRoleAddr64`. -/
theorem find_role_addr_refines : ∀ (rem : Nat) {tgt : Nat} {l : List UInt8}
    {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon rem → Canon tgt → Stream h l s →
    ObsFn W "Aggregation::aggr_find_role_addr" [s, natV rem, natV tgt] h r h' cs →
    Heap.Extends h h' ∧ (aggrFindRoleAddr64 (ofBytes l) tgt rem).ok = 1 ∧
      RepAddr64 h' (aggrFindRoleAddr64 (ofBytes l) tgt rem).val r
  | 0, tgt, l, s, r, h, h', cs, _, _, _, ob => by
    cases «Aggregation::aggr_find_role_addr».obs ob with
    | n1 =>
      rename_i hiz hiz0 _ _ _ _ _ _ _ _
      obtain ⟨heq, -⟩ := is_zero hiz.erase
      simp [hiz0] at heq
    | other =>
      rename_i hiz hiz0 _ _ _ _ _ _ _ _ _
      obtain ⟨heq, -⟩ := is_zero hiz.erase
      simp [hiz0] at heq
  | rem + 1, tgt, l, s, r, h, h', cs, hrem, htgt, hs, ob => by
    have hrem' : Canon rem := lt_of_lt_of_le (Nat.lt_succ_self rem) hrem.le
    cases «Aggregation::aggr_find_role_addr».obs ob with
    | n1 =>
      rename_i hiz _ rb ra tf hsub hiz2 hr hh _
      obtain ⟨-, rfl⟩ := is_zero hiz.erase
      obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
      obtain ⟨e1, a, l2, rd, ha, -, -⟩ := ra_step s1 ra
      obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
      obtain ⟨hbt, rfl⟩ := iz_eq_one_iff (canon_of_lt256 b.toNat_lt) htgt hsub hiz2
      subst hr hh
      exact ⟨e1, by simp [aggrFindRoleAddr64, readU8_ofBytes_cons, rd, hbt],
        by simpa [aggrFindRoleAddr64, readU8_ofBytes_cons, rd, hbt] using ha⟩
    | other =>
      rename_i hiz _ rb ra tf hsub hiz2 hne hsubr rec _
      obtain ⟨-, rfl⟩ := is_zero hiz.erase
      obtain ⟨rfl, b, l1, rfl, rfl, s1⟩ := rb_step hs rb
      obtain ⟨e1, a, l2, rd, -, s2, -⟩ := ra_step s1 ra
      obtain ⟨rfl, rfl, -⟩ := to_field_refines tf
      obtain ⟨hbt, rfl⟩ := iz_ne_one_iff hsub hiz2 hne
      obtain rfl := natV_sub_one hsubr
      obtain ⟨e2, hok, hrep⟩ := find_role_addr_refines rem hrem' htgt s2 rec
      exact ⟨e1.trans e2, by simp [aggrFindRoleAddr64, readU8_ofBytes_cons, rd, hbt, hok],
        by simpa [aggrFindRoleAddr64, readU8_ofBytes_cons, rd, hbt] using hrep⟩

/-- `Aggregation::aggr_binding_eq_addr` refines `aggrBindingEqAddr64`. -/
theorem binding_eq_addr_refines {a : Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAddr64 h a x)
    (ob : ObsFn W "Aggregation::aggr_binding_eq_addr" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ bb : List UInt8,
      (aggrBindingEqAddr64 a (ofBytes bb)).ok = 1 ∧
      RepAddr64 h' (aggrBindingEqAddr64 a (ofBytes bb)).val r := by
  cases «Aggregation::aggr_binding_eq_addr».obs ob
  rename_i hld rb0 tf0 e0 rb1 tf1 e1 rbv rbc tfc hfind trace
  obtain ⟨eLd, bb, -, sbb, haddrEq⟩ := load_preimage_addr_obs hx hld (hb.mono (by trace_part))
  obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) sbb rb0 tf0 e0
  obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rb1 tf1 e1
  obtain ⟨rfl, bv, lv, rfl, -, sv⟩ := rb_step s1 rbv
  obtain ⟨rfl, rfl, bc, lc, rfl, rfl, sc⟩ := rbtf_step sv rbc tfc
  obtain ⟨e2, hok, hrep⟩ := find_role_addr_refines bc.toNat (tgt := 8)
    (canon_of_lt256 bc.toNat_lt) (by decide) sc hfind
  have hck : b2m16BytesToAddr (ofBytes (b0 :: b1 :: bv :: bc :: lc)) = a := by
    rw [b2m16BytesToAddr_ofBytes]; exact haddrEq
  have hkey : aggrBindingEqAddr64 a (ofBytes (b0 :: b1 :: bv :: bc :: lc)) =
      aggrFindRoleAddr64 (ofBytes lc) 8 bc.toNat := by
    simp [aggrBindingEqAddr64, hck, readU8_ofBytes_cons, hb0, hb1]
  refine ⟨eLd.trans e2, b0 :: b1 :: bv :: bc :: lc, ?_, ?_⟩
  · rw [hkey]; exact hok
  · rw [hkey]; exact hrep

/-- `Aggregation::aggr_verify_eq_check_record` refines `aggrVerifyEqCheckRecord64`. -/
theorem verify_eq_check_record_refines
    {cAddr bn lhs rhs typ : Addr64} {cv bv lv rv tv res : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hc : RepAddr64 h cAddr cv) (hbn : RepAddr64 h bn bv) (hl : RepAddr64 h lhs lv)
    (hr : RepAddr64 h rhs rv) (ht : RepAddr64 h typ tv)
    (ob : ObsFn W "Aggregation::aggr_verify_eq_check_record" [cv, bv, lv, rv, tv] h res h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ bb rb : List UInt8,
      aggrVerifyEqCheckRecord64 cAddr bn lhs rhs typ (ofBytes bb) (ofBytes rb) = 1 := by
  cases «Aggregation::aggr_verify_eq_check_record».obs ob
  rename_i hbeq hld rbc tfc ec rbf hbd pf0 pf1 mf0 af0 pf2 pf3 mf1 af1 hsaf sk mk ek
    rlvls elvls rt0 tt0 et0 rt1 tt1 et1 rt2 tt2 et2 ru
    rt3 tt3 et3 rt4 tt4 et4 rt5 tt5 et5 rt6 tt6 et6 rt7 tt7 et7 rt8 tt8 et8
    hval rnsh hsh rnref hlt elt ra0 ra1 ra2 ra3 eq0 e0 eq1 e1 eq2 e2 eq3 e3 _ hh trace
  obtain ⟨eA, bb, hbeqOk, heqRep⟩ := binding_eq_addr_refines hbn hbeq (hb.mono (by trace_part))
  obtain ⟨eB, rb, -, srb, haddrEq⟩ := load_preimage_addr_obs (hc.mono eA) hld (hb.mono (by trace_part))
  obtain ⟨rfl, rfl, bc, lc, rfl, hbc, sc⟩ := rbeq_step (by decide) srb rbc tfc ec
  obtain ⟨rfl, bf, lf, rfl, rfl, sf⟩ := rb_step sc rbf
  obtain ⟨rfl, rfl⟩ := bit_decomposition_refines bf.toNat_lt hbd.erase
  obtain ⟨q0, q1, q2, q3, -⟩ := proj_bitsV bf.toNat
  rw [q0] at pf0; rw [q1] at pf1; rw [q2] at pf2; rw [q3] at pf3
  cases pf0; cases pf1; cases pf2; cases pf3
  obtain rfl := mul_ok mf0; obtain rfl := add_ok af0
  obtain rfl := mul_ok mf1; obtain rfl := add_ok af1
  have hsafe : bf.toNat % 4 = 1 := by
    have hf := Value.field.inj hsaf
    have hq : bf.toNat % 4 = bf.toNat % 2 + 2 * (bf.toNat / 2 % 2) := by omega
    refine natCast_inj (small_canon (by omega)) (by decide : Canon 1) ?_
    rw [hq]; push_cast; simpa using hf
  have hkind : bf.toNat / 4 % 4 = 0 ∨ bf.toNat / 4 % 4 = 2 := by
    obtain rfl := sub_ok sk; obtain rfl := mul_ok mk
    have hq : bf.toNat / 4 % 4 = bf.toNat / 4 % 2 + 2 * (bf.toNat / 8 % 2) := by omega
    rcases mul_eq_zero.mp (Value.field.inj ek) with h0 | h2
    · exact Or.inl (natCast_inj (small_canon (by omega)) (by decide : Canon 0)
        (by rw [hq]; push_cast; simpa using h0))
    · exact Or.inr (natCast_inj (small_canon (by omega)) (by decide : Canon 2)
        (by rw [hq]; push_cast; exact eq_of_sub_eq_zero (by simpa using h2)))
  obtain ⟨rfl, lvls, l_lvls, hlv_lt, hrlv, rfl, s_lvls, -⟩ := rt0_step sf rlvls
  have hlv0 : lvls = 0 := natV_inj (canon_of_lt56 hlv_lt) (by decide) elvls
  obtain ⟨rfl, rfl, b0, l0, rfl, hb0, s0⟩ := rbeq_step (by decide) s_lvls rt0 tt0 et0
  obtain ⟨rfl, rfl, b1, l1, rfl, hb1, s1⟩ := rbeq_step (by decide) s0 rt1 tt1 et1
  obtain ⟨rfl, rfl, b2, l2, rfl, hb2, s2⟩ := rbeq_step (by decide) s1 rt2 tt2 et2
  obtain ⟨rfl, _, lu, -, hru, -, su, -⟩ := rt0_step s2 ru
  obtain ⟨rfl, rfl, b3, l3, rfl, hb3, s3⟩ := rbeq_step (by decide) su rt3 tt3 et3
  obtain ⟨rfl, rfl, b4, l4, rfl, hb4, s4⟩ := rbeq_step (by decide) s3 rt4 tt4 et4
  obtain ⟨rfl, rfl, b5, l5, rfl, hb5, s5⟩ := rbeq_step (by decide) s4 rt5 tt5 et5
  obtain ⟨rfl, rfl, b6, l6, rfl, hb6, s6⟩ := rbeq_step (by decide) s5 rt6 tt6 et6
  obtain ⟨rfl, rfl, b7, l7, rfl, hb7, s7⟩ := rbeq_step (by decide) s6 rt7 tt7 et7
  obtain ⟨rfl, rfl, b8, l8, rfl, hb8, s8⟩ := rbeq_step (by decide) s7 rt8 tt8 et8
  obtain ⟨rfl, lval, hval', sval, -⟩ := skip_expr_refines s8 hval
  obtain ⟨rfl, nsh, lnsh, hnsh_lt, hrnsh, rfl, snsh, -⟩ := rt0_step sval rnsh
  obtain ⟨rfl, lsh, hsh', ssh, -⟩ := skip_exprs_n_refines (canon_of_lt56 hnsh_lt) snsh hsh
  obtain ⟨rfl, nref, lnref, hnref_lt, hrnref, rfl, snref, -⟩ := rt0_step ssh rnref
  obtain ⟨-, -, hlt_iff, -, rfl⟩ := lt_fields hlt.erase
  have hnref3 : 3 < nref := by
    have hlt' : ((3 : Nat) : F).val < ((nref : Nat) : F).val := by simpa [natV] using hlt_iff.mp elt
    rwa [val_natCast (by decide : Canon 3), val_natCast (canon_of_lt56 hnref_lt)] at hlt'
  obtain ⟨e0', a0, la0', rda0, ha0, sa0, -⟩ := ra_step snref ra0
  obtain ⟨e1', a1, la1', rda1, ha1, sa1, -⟩ := ra_step sa0 ra1
  obtain ⟨e2', a2, la2', rda2, ha2, sa2, -⟩ := ra_step sa1 ra2
  obtain ⟨e3', a3, la3', rda3, ha3, sa3, -⟩ := ra_step sa2 ra3
  have eR := e0'.trans (e1'.trans (e2'.trans e3'))
  obtain ⟨hd0, rfl⟩ := aeq1_step (ha0.mono (e1'.trans (e2'.trans e3')))
    (heqRep.mono (eB.trans eR)) eq0 e0
  obtain ⟨hd1, rfl⟩ := aeq1_step (ha1.mono (e2'.trans e3'))
    (ht.mono (eA.trans (eB.trans eR))) eq1 e1
  obtain ⟨hd2, rfl⟩ := aeq1_step (ha2.mono e3')
    (hl.mono (eA.trans (eB.trans eR))) eq2 e2
  obtain ⟨hd3, rfl⟩ := aeq1_step ha3
    (hr.mono (eA.trans (eB.trans eR))) eq3 e3
  subst hh
  refine ⟨eA.trans (eB.trans eR), bb, bc :: bf :: lf, ?_⟩
  have hck : b2m16BytesToAddr (ofBytes (bc :: bf :: lf)) = cAddr := by
    rw [b2m16BytesToAddr_ofBytes]; exact haddrEq
  have hgt3 : ¬ nref ≤ 3 := by omega
  rcases hkind with hk0 | hk0 <;>
    simp [aggrVerifyEqCheckRecord64, hbeqOk, hck, readU8_ofBytes_cons, hbc, aggrDivMod4_eq,
      hsafe, hk0, hrlv, hlv0, hb0, hb1, hb2, hru, hb3, hb4, hb5, hb6, hb7, hb8,
      hval', hrnsh, hsh', hrnref, hgt3, rda0, rda1, rda2, rda3, hd0, hd1, hd2, hd3]

/-! ## Section 5: Validator-domain preservation and refusal (including validators 10 and 11) -/

/-- Standard 64-byte `CheckEnv` parser (`parseCheckEnv64`) admits only validators `3`, `4`, or `5`. -/
theorem parseCheckEnv64_validator_mem {bs : ByteList}
    (hok : (parseCheckEnv64 bs).ok = 1) :
    (parseCheckEnv64 bs).ctx.validator = 3 ∨
    (parseCheckEnv64 bs).ctx.validator = 4 ∨
    (parseCheckEnv64 bs).ctx.validator = 5 := by
  unfold parseCheckEnv64 at hok ⊢
  dsimp only at hok ⊢
  split at hok; · simp at hok
  rename_i h1; rw [ite_eq_right h1]
  split at hok; · simp at hok
  rename_i h2; rw [ite_eq_right h2]
  split at hok; · simp at hok
  rename_i h3; rw [ite_eq_right h3]
  cases hr1 : readAddr64 (readU8 (readU8 (readU8 bs).rest).rest).rest with
  | none => rw [hr1] at hok; cases hok
  | some p1 =>
    rcases p1 with ⟨spec, s4⟩
    rw [hr1] at hok; dsimp only at hok ⊢
    cases hr2 : readAddr64 s4 with
    | none => rw [hr2] at hok; cases hok
    | some p2 =>
      rcases p2 with ⟨binding, s5⟩
      rw [hr2] at hok; dsimp only at hok ⊢
      cases hr3 : readOptAddr64 s5 with
      | none => rw [hr3] at hok; cases hok
      | some p3 =>
        rcases p3 with ⟨ax, s6⟩
        rw [hr3] at hok; dsimp only at hok ⊢
        cases hr4 : readAddr64 s6 with
        | none => rw [hr4] at hok; cases hok
        | some p4 =>
          rcases p4 with ⟨root, s7⟩
          rw [hr4] at hok; dsimp only at hok ⊢
          cases hr5 : readOptAddr64 s7 with
          | none => rw [hr5] at hok; cases hok
          | some p5 =>
            rcases p5 with ⟨asm, stop⟩
            rw [hr5] at hok
            cases stop with
            | cons _ _ => cases hok
            | nil =>
              dsimp only
              simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
                beq_eq_false_iff_ne, not_or] at h3
              by_contra h
              exact h3.2 (by omega)

/-- Standard 64-byte `CheckEnv` rejects validators `10` and `11` (and every validator outside
`{3,4,5}`). -/
theorem parseCheckEnv64_refuses_10_11 {bs : ByteList}
    (hok : (parseCheckEnv64 bs).ok = 1) :
    (parseCheckEnv64 bs).ctx.validator ≠ 10 ∧ (parseCheckEnv64 bs).ctx.validator ≠ 11 := by
  rcases parseCheckEnv64_validator_mem hok with h | h | h <;> simp [h]

/-- Exact validator classification of an accepted `aggr_parse_check_env` observation in `W`. -/
theorem parse_check_env_validator_refuses_10_11 {l : List UInt8} {s r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hs : Stream h l s)
    (ob : ObsFn W "Aggregation::aggr_parse_check_env" [s] h r h' cs) :
    ((parseCheckEnv64 (ofBytes l)).ctx.validator = 3 ∨
      (parseCheckEnv64 (ofBytes l)).ctx.validator = 4 ∨
      (parseCheckEnv64 (ofBytes l)).ctx.validator = 5) ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 10 ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 11 := by
  have hok := (parse_check_env_refines hs ob).2.1
  exact ⟨parseCheckEnv64_validator_mem hok, parseCheckEnv64_refuses_10_11 hok⟩

/-- Binding-assumption parity bit shared by evaluation-discharge validators:
`false` (`0`, validated binding) for `{10, 12, 14, 16}` and `true` (`1`, assumed binding) for
`{11, 13, 15, 17}`. -/
def evalAssumedBindingBit (v : Nat) : Bool :=
  v % 2 == 1

/-- Allowed validator transition relation for `parseEvalDischargeOut64`. -/
def evalDischargeValidatorStep (c0Val outVal : Nat) (isLinked isFinal : Bool) : Prop :=
  match c0Val, isLinked, isFinal with
  | 10, true, _ => outVal = 12
  | 10, false, true => outVal = 14
  | 10, false, false => outVal = 16
  | 11, true, _ => outVal = 13
  | 11, false, true => outVal = 15
  | 11, false, false => outVal = 17
  | 12, true, _ => outVal = 12
  | 13, true, _ => outVal = 13
  | 16, false, true => outVal = 14
  | 16, false, false => outVal = 16
  | 17, false, true => outVal = 15
  | 17, false, false => outVal = 17
  | _, _, _ => False

/-- Exact validator transition, parity preservation, and refusal of invalid combinations
(including cross-parity jumps and `10`/`11` escaping to `{3,4,5,10,11}`) for
`parseEvalAssumed64` paired with `parseEvalDischargeOut64`. -/
theorem eval_discharge_validator_step {inBytes outBytes : ByteList}
    (hin : (parseEvalAssumed64 inBytes).ok = 1)
    (hout : (parseEvalDischargeOut64 outBytes
      (parseEvalAssumed64 inBytes).tag (parseEvalAssumed64 inBytes).ctx.validator).ok = 1) :
    let p0 := parseEvalAssumed64 inBytes
    let pOut := parseEvalDischargeOut64 outBytes p0.tag p0.ctx.validator
    evalDischargeValidatorStep p0.ctx.validator pOut.ctx.validator
      (pOut.linkedOpt.isSome) (pOut.evalOpt.isNone) ∧
    evalAssumedBindingBit pOut.ctx.validator = evalAssumedBindingBit p0.ctx.validator ∧
    pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5 ∧
    pOut.ctx.validator ≠ 10 ∧ pOut.ctx.validator ≠ 11 := by
  dsimp only
  have _ := hin
  have hiso := parseEvalDischargeOut64_isolation hout
  dsimp only at hiso
  obtain ⟨-, -, -, hlnk, hfin, hpart⟩ := hiso
  generalize hv_in : (parseEvalAssumed64 inBytes).ctx.validator = vin at hout hlnk hfin hpart ⊢
  generalize ho_eq : parseEvalDischargeOut64 outBytes (parseEvalAssumed64 inBytes).tag vin = po at hlnk hfin hpart ⊢
  cases hl : po.linkedOpt with
  | some lr =>
    cases he : po.evalOpt with
    | none =>
      rcases hlnk ⟨lr, hl⟩ with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;>
        rcases h0 with rfl | rfl <;>
        simp [evalDischargeValidatorStep, evalAssumedBindingBit, ho]
    | some _ =>
      rcases hlnk ⟨lr, hl⟩ with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;>
        rcases h0 with rfl | rfl <;>
        simp [evalDischargeValidatorStep, evalAssumedBindingBit, ho]
  | none =>
    cases he : po.evalOpt with
    | none =>
      rcases hfin ⟨he, hl⟩ with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;>
        rcases h0 with rfl | rfl <;>
        simp [evalDischargeValidatorStep, evalAssumedBindingBit, ho]
    | some er =>
      rcases hpart ⟨⟨er, he⟩, hl⟩ with ⟨h0, ho⟩ | ⟨h0, ho⟩ <;>
        rcases h0 with rfl | rfl <;>
        simp [evalDischargeValidatorStep, evalAssumedBindingBit, ho]

/-- Specialization of `eval_discharge_validator_step` when child 0 carries validator `10`:
it outputs only `12` (linked), `14` (unlinked final), or `16` (unlinked partial). -/
theorem eval_discharge_validator_10 {outBytes : ByteList} {tag : Nat}
    (hout : (parseEvalDischargeOut64 outBytes tag 10).ok = 1) :
    let pOut := parseEvalDischargeOut64 outBytes tag 10
    (pOut.ctx.validator = 12 ∧ ∃ r, pOut.linkedOpt = some r) ∨
    (pOut.ctx.validator = 14 ∧ pOut.linkedOpt = none ∧ pOut.evalOpt = none) ∨
    (pOut.ctx.validator = 16 ∧ pOut.linkedOpt = none ∧ ∃ r, pOut.evalOpt = some r) := by
  have hiso := parseEvalDischargeOut64_isolation hout
  dsimp only at hiso ⊢
  obtain ⟨-, -, -, hlnk, hfin, hpart⟩ := hiso
  cases hl : (parseEvalDischargeOut64 outBytes tag 10).linkedOpt with
  | some lr =>
    rcases hlnk ⟨lr, hl⟩ with ⟨_, ho⟩ | ⟨hbad, _⟩
    · exact Or.inl ⟨ho, lr, rfl⟩
    · omega
  | none =>
    cases he : (parseEvalDischargeOut64 outBytes tag 10).evalOpt with
    | none =>
      rcases hfin ⟨he, hl⟩ with ⟨_, ho⟩ | ⟨hbad, _⟩
      · exact Or.inr (Or.inl ⟨ho, rfl, rfl⟩)
      · omega
    | some er =>
      rcases hpart ⟨⟨er, he⟩, hl⟩ with ⟨_, ho⟩ | ⟨hbad, _⟩
      · exact Or.inr (Or.inr ⟨ho, rfl, er, rfl⟩)
      · omega

/-- Specialization of `eval_discharge_validator_step` when child 0 carries validator `11`:
it outputs only `13` (linked), `15` (unlinked final), or `17` (unlinked partial). -/
theorem eval_discharge_validator_11 {outBytes : ByteList} {tag : Nat}
    (hout : (parseEvalDischargeOut64 outBytes tag 11).ok = 1) :
    let pOut := parseEvalDischargeOut64 outBytes tag 11
    (pOut.ctx.validator = 13 ∧ ∃ r, pOut.linkedOpt = some r) ∨
    (pOut.ctx.validator = 15 ∧ pOut.linkedOpt = none ∧ pOut.evalOpt = none) ∨
    (pOut.ctx.validator = 17 ∧ pOut.linkedOpt = none ∧ ∃ r, pOut.evalOpt = some r) := by
  have hiso := parseEvalDischargeOut64_isolation hout
  dsimp only at hiso ⊢
  obtain ⟨-, -, -, hlnk, hfin, hpart⟩ := hiso
  cases hl : (parseEvalDischargeOut64 outBytes tag 11).linkedOpt with
  | some lr =>
    rcases hlnk ⟨lr, hl⟩ with ⟨hbad, _⟩ | ⟨_, ho⟩
    · omega
    · exact Or.inl ⟨ho, lr, rfl⟩
  | none =>
    cases he : (parseEvalDischargeOut64 outBytes tag 11).evalOpt with
    | none =>
      rcases hfin ⟨he, hl⟩ with ⟨hbad, _⟩ | ⟨_, ho⟩
      · omega
      · exact Or.inr (Or.inl ⟨ho, rfl, rfl⟩)
    | some er =>
      rcases hpart ⟨⟨er, he⟩, hl⟩ with ⟨hbad, _⟩ | ⟨_, ho⟩
      · omega
      · exact Or.inr (Or.inr ⟨ho, rfl, er, rfl⟩)

/-- `aggrContextClass64` admits only validators `3` and `5`, refusing `4`, `10`, `11`, and all
other validator tags. -/
theorem aggrContextClass64_validator_3_or_5 {c : CheckEnvCtx64} {bb : ByteList}
    (hok : (aggrContextClass64 c bb).ok = 1) :
    c.validator = 3 ∨ c.validator = 5 := by
  unfold aggrContextClass64 at hok
  by_cases h5 : c.validator = 5
  · exact Or.inr h5
  · by_cases h3 : c.validator = 3
    · exact Or.inl h3
    · simp [h5, h3] at hok

/-- `parseEvalDischargeOut64` rejects any input validator outside `{10, 11, 12, 13, 16, 17}`
(in particular standard validators `3`, `4`, `5` and finalized `14`, `15`). -/
theorem parseEvalDischargeOut64_input_valid {bs : ByteList} {expTag c0Val : Nat}
    (hok : (parseEvalDischargeOut64 bs expTag c0Val).ok = 1) :
    c0Val = 10 ∨ c0Val = 11 ∨ c0Val = 12 ∨ c0Val = 13 ∨ c0Val = 16 ∨ c0Val = 17 := by
  unfold parseEvalDischargeOut64 at hok
  dsimp only at hok
  split at hok
  · cases hok
  · rename_i hbad
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
    by_contra h
    exact hbad (by omega)

/-! ## Section 6: Fixed-key 64-byte controller refinements (`s.world`) -/

/-- Direct callees transferred from `s.world` to `W` across the six fixed-key binding/catalog/
dynamic-link/eval controllers (excluding `aggr_verify_child`, which `FixedSource.check` covers). -/
def helpers : List String :=
  ["StarkIO::read_byte_stream", "B2M16::hash", "B2M16::pack_digest", "B2M16::bytes_to_addr",
   "B2M16::address64_eq", "UInt8::to_field", "UInt64::eq", "Fields::is_zero",
   Names.«Lists::concat<[Field; 8]>», "SystemDeserialize::read_system",
   "StarkVerifier::assert_same_limbs",
   "Aggregation::aggr_load_preimage", "Aggregation::aggr_load_preimage_addr",
   "Aggregation::aggr_read_byte",
   "Aggregation::aggr_parse_check_env", "Aggregation::aggr_parse_check",
   "Aggregation::aggr_parse_binding", "Aggregation::aggr_parse_catalog",
   "Aggregation::aggr_assert_same_context", "Aggregation::aggr_assert_same_context_base",
   "Aggregation::aggr_opt_address_eq", "Aggregation::aggr_assert_axioms_merge",
   "Aggregation::aggr_node_hash", "Aggregation::aggr_context_class",
   "Aggregation::aggr_catalog_part", "Aggregation::aggr_load_canonical_tree",
   "Aggregation::aggr_load_optional_tree", "Aggregation::aggr_assert_union",
   "Aggregation::aggr_assert_security_envelope", "Aggregation::aggr_only_claim",
   "Aggregation::aggr_parse_dynamic_link", "Aggregation::aggr_assert_codec_arity",
   "Aggregation::aggr_parse_eval_assumed", "Aggregation::aggr_parse_eval_discharge_out",
   "Aggregation::aggr_extract_removed_leaf",
   "Aggregation::aggr_parse_eval_assumption", "Aggregation::aggr_verify_eq_check_record",
   "Aggregation::aggr_assert_packed_addr_u64s", "Aggregation::aggr_linked_entry_addr",
   "Aggregation::aggr_assert_linked_merge"]

/-- Decidable check extending `FixedBinding.check` with the shared-helper closure of `helpers`. -/
def check (s : Source F) : Bool :=
  FixedBinding.check s &&
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

private theorem move {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : check s = true) (ob : ObsFn s.world name args h r t cs) (mem : name ∈ helpers) :
    ObsFn W name args h r t cs :=
  obs_of_sharedCalls (Bool.and_eq_true_iff.mp ok).2 (List.mem_append_left _ mem) ob

private theorem output_preimage {s : Source F} {idx len b d packed od : SourceValue F}
    {h m n t : Heap F} {cs ch cp : List (Call F)}
    (ok : check s = true)
    (read : ObsFn s.world "StarkIO::read_byte_stream" [.field 2, idx, len] h b m cs)
    (hash : ObsFn s.world "B2M16::hash" [b] m d n ch)
    (pack : ObsFn s.world "B2M16::pack_digest" [d] n packed t cp)
    (eq : packed = od) (bound : FieldArgsBounded cs callBound) :
    ∃ o : List UInt8, od = wordsV (b2m16KeyDigest o) ∧ Stream t o b ∧ Heap.Extends h t := by
  obtain ⟨e1, o, len', st⟩ := Refine.Outer.read_byte_stream_bounded
    (move ok read (by decide +kernel)) bound
  obtain ⟨e2, digest⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt len' (by decide)) st
    (move ok hash (by decide +kernel)) (move ok pack (by decide +kernel))
  exact ⟨o, eq.symm.trans digest, stream_mono e2 st, e1.trans e2⟩

/-! ### Decoded 64-byte claim-preimage relations -/

/-- Pure 64-byte preimage relation for Shapes 13–14 (`aggr_discharge_binding`). -/
def DischargeBindingRel (l r o : List UInt8) : Prop :=
  let pC := parseCheckEnv64 (ofBytes l)
  let pB := parseBinding64 (ofBytes r)
  let pO := parseCheckEnv64 (ofBytes o)
  pC.ok = 1 ∧ pC.ctx.validator = 4 ∧
  pB.ok = 1 ∧ pC.ctx.spec = pB.spec ∧ pC.ctx.binding = pB.binding ∧
  pO.ok = 1 ∧ pO.ctx = { pC.ctx with validator := 3 } ∧
  pC.root = pO.root ∧ pC.assumptions = pO.assumptions

/-- Two-child observation bundled with `DischargeBindingRel`. -/
def DischargeBinding (s : Source F) (kind dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [kind, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ DischargeBindingRel l r o

/-- Pure 64-byte preimage relation for Shape 15 (`aggr_cross_binding`, validator `∈ {3, 5} → 5`). -/
def CrossBindingRel (l r o : List UInt8) : Prop :=
  let pL := parseCheckEnv64 (ofBytes l)
  let pR := parseCheckEnv64 (ofBytes r)
  let pO := parseCheckEnv64 (ofBytes o)
  pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
  (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
  (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
  ∃ bL bR : List UInt8,
    let clsL := aggrContextClass64 pL.ctx (ofBytes bL)
    let clsR := aggrContextClass64 pR.ctx (ofBytes bR)
    clsL.ok = 1 ∧ clsR.ok = 1 ∧ clsL.cls = clsR.cls ∧
    pL.ctx.spec = pO.ctx.spec ∧ pR.ctx.spec = pO.ctx.spec ∧
    pO.ctx.binding = clsL.cls ∧ pO.ctx.validator = 5 ∧
    (∃ tl tr to_ : List UInt8,
      aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
        (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) ∧
    pL.root ≠ pR.root ∧ pO.root = aggrNodeHash64 pL.root pR.root ∧
    pL.assumptions = none ∧ pR.assumptions = none ∧ pO.assumptions = none

/-- Two-child observation bundled with `CrossBindingRel`. -/
def CrossBinding (s : Source F) (dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ CrossBindingRel l r o

/-- Pure 64-byte preimage relation for Shape 16 (`aggr_catalog_join`). -/
def CatalogJoinRel (l r o : List UInt8) : Prop :=
  let pO := parseCatalog64 (ofBytes o)
  pO.ok = 1 ∧
  ∃ (tbL tbR tbO : List UInt8) (L R O : List Addr64),
    aggrCatalogPart64 (b2m16KeyDigest l) (ofBytes l) (ofBytes tbL) = ⟨1, L, .nil⟩ ∧
    aggrCatalogPart64 (b2m16KeyDigest r) (ofBytes r) (ofBytes tbR) = ⟨1, R, .nil⟩ ∧
    aggrCheckCanonicalTree64 pO.members (ofBytes tbO) = ⟨1, O, .nil⟩ ∧
    aggrAssertUnion64 L R O = 1

/-- Two-child observation bundled with `CatalogJoinRel`. -/
def CatalogJoin (s : Source F) (dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 1, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ CatalogJoinRel l r o

/-- Pure 64-byte preimage relation for a Shape 17 bridge certificate (`aggr_verify_bridge_cert`). -/
def BridgeCertRel (spec binding certConst : Addr64) (l : List UInt8) : Prop :=
  let certAddr := b2m16Addr l
  (let pC := parseCheck64 (ofBytes l)
   pC.ok = 1 ∧ pC.ctx.validator = 3 ∧
   pC.ctx.spec = spec ∧ pC.ctx.binding = binding ∧
   pC.ctx.axioms = none ∧ pC.assumptions = none ∧
   (certAddr = certConst ∨ pC.root = certConst)) ∨
  (let pC := parseCheckEnv64 (ofBytes l)
   pC.ok = 1 ∧ pC.ctx.validator = 3 ∧
   pC.ctx.spec = spec ∧ pC.ctx.binding = binding ∧
   pC.ctx.axioms = none ∧ pC.assumptions = none ∧
   certAddr = certConst)

/-- Bridge-certificate observation in slot 1 bundled with `BridgeCertRel`. -/
def BridgeCert (s : Source F) (spec binding certConst : Addr64)
    (dv da vi ai ad : SourceValue F) (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (b : Bool) (l : List UInt8) (m n : Heap F) (calls : List (Call F)),
    Heap.Extends h m ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field (if b then 1 else 0), .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest l)) n calls ∧
    calls ⊆ cs ∧ BridgeCertRel spec binding certConst l

/-- Pure 64-byte decoded relation for the external verification portion of Shape 17
(`aggr_dynamic_link`), parameterized by the external key bytes `vkBytes` and claim bytes
`claimBytes`. -/
def DynamicLinkExtRel (vkBytes claimBytes : ByteArray) (o : List UInt8) : Prop :=
  let k := ofBytes vkBytes.data.toList
  let c := ofBytes claimBytes.data.toList
  let pSys := readSystem k
  let pDL := parseDynamicLink64 (ofBytes o)
  let expectedClaim : U64List :=
    .cons (u64BytesOfU32 1) (.cons pDL.entryIdx (u64ListAppend pDL.pubInputs pDL.pubOutputs))
  pSys.ok = 1 ∧ (readSystemStrict k).ok = 1 ∧ ReadSystemAdmissible pSys.val ∧
  aggrAssertSecurityEnvelope pSys.val.params = 1 ∧
  Ix.Cert.Aggr.Shape17SecurityEnvelopeOk (AggregateSpec.toStarkParams pSys.val.params) ∧
  pDL.ok = 1 ∧ pDL.vkDigest = b2m16Addr vkBytes.data.toList ∧
  pDL.pubInputs.toL.length < 2 ^ 32 ∧ pDL.pubOutputs.toL.length < 2 ^ 32 ∧
  claimBytes.size ≤ 8 * callBound + 7 ∧
  (readClaimsLax c).ok = 1 ∧ (readClaimsLax c).rest = .nil ∧
  (readClaimsLax c).val = .cons expectedClaim .nil ∧
  (claimBytes.size < 2 ^ 35 →
    (readClaims c).ok = 1 ∧ (readClaims c).val = .cons expectedClaim .nil ∧
    ∃ pb : ByteArray, RecursionEntryPure.verifyBatchBytesCore 1 k c (ofBytes pb.data.toList) = 1)

/-- Full Shape 17 observation including external proof verification, security envelope, decoded
64-byte `DynamicLinkStatement`, codec arity, and optional slot-1 `BridgeCert`. -/
def DynamicLink (s : Source F) (dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (o : List UInt8) (vkBytes claimBytes : ByteArray),
    od = wordsV (b2m16KeyDigest o) ∧ DynamicLinkExtRel vkBytes claimBytes o ∧
    let pDL := parseDynamicLink64 (ofBytes o)
    match pDL.bridge with
    | .noBridge => True
    | .someBridge spec binding _ codec certConst =>
      aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
      BridgeCert s spec binding certConst dv da vi ai ad h cs

/-- Pure 64-byte Mode 2 (`@Eq` check claim) discharge relation for Shape 18. -/
def DischargeEvalMode2 (p0 : ParseEvalAssumedOut64) (pOut : ParseEvalDischargeOut64)
    (pLeaf : ParseEvalAssumptionOut64) (r : List UInt8) : Prop :=
  let pC1 := parseCheck64 (ofBytes r)
  p0.linked = none ∧ pOut.linkedOpt = none ∧
  pC1.ok = 1 ∧ pC1.ctx.validator = 3 ∧
  p0.ctx.spec = pC1.ctx.spec ∧ p0.ctx.binding = pC1.ctx.binding ∧
  pC1.assumptions = none ∧
  (∃ bb rb : List UInt8,
    aggrVerifyEqCheckRecord64 pC1.root p0.ctx.binding pLeaf.lhs pLeaf.rhs pLeaf.typ
      (ofBytes bb) (ofBytes rb) = 1) ∧
  (∃ tl tr to_ : List UInt8,
    aggrAssertAxiomsMerge64 p0.ctx.axioms pC1.ctx.axioms pOut.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1)

/-- Pure 64-byte Mode 3a (dynamic-link discharge with linked-circuit entry commitment) relation for
Shape 18. -/
def DischargeEvalMode3a (rk : Bool) (p0 : ParseEvalAssumedOut64) (pOut : ParseEvalDischargeOut64)
    (pLeaf : ParseEvalAssumptionOut64) (r : List UInt8) : Prop :=
  let pDL := parseDynamicLink64 (ofBytes r)
  rk = true ∧ pDL.ok = 1 ∧
  ∃ leafVk dlSpec dlBind tgtConst certConst leafEntry codec,
    pLeaf.circuit = .someCircuitRef leafVk leafEntry ∧
    pDL.bridge = .someBridge dlSpec dlBind tgtConst codec certConst ∧
    pDL.vkDigest = leafVk ∧ pDL.entryIdx = leafEntry ∧
    dlSpec = p0.ctx.spec ∧ dlBind = p0.ctx.binding ∧
    codec = u64BytesOfU32 1 ∧
    aggrAssertPackedAddrU64s64 pDL.pubInputs pLeaf.lhs = 1 ∧
    aggrAssertPackedAddrU64s64 pDL.pubOutputs pLeaf.rhs = 1 ∧
    (∃ pl ol : List UInt8,
      aggrAssertLinkedMerge64 p0.linked
        (some (aggrLinkedEntryAddr64 pDL.vkDigest pDL.entryIdx codec tgtConst certConst
          pLeaf.typ dlSpec dlBind))
        pOut.linkedOpt (ofBytes pl) (ofBytes ol) = 1) ∧
    p0.ctx.axioms = pOut.ctx.axioms

/-- Pure 64-byte preimage relation for Shape 18 (`aggr_discharge_eval`). -/
def DischargeEvalRel (rk : Bool) (l r o : List UInt8) : Prop :=
  let p0 := parseEvalAssumed64 (ofBytes l)
  let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
  p0.ok = 1 ∧ pOut.ok = 1 ∧
  p0.ctx.spec = pOut.ctx.spec ∧ p0.ctx.binding = pOut.ctx.binding ∧
  p0.target = pOut.target ∧ p0.assumptions = pOut.assumptions ∧
  ∃ (tb0 tbOut leafBytes : List UInt8) (E0 EOut : List Addr64),
    aggrCheckCanonicalTree64 p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
    aggrCheckOptionalTree64 pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
    let rem := aggrExtractRemovedLeaf64 E0 EOut
    let pLeaf := parseEvalAssumption64 (ofBytes leafBytes)
    rem.ok = 1 ∧
    b2m16Addr leafBytes = rem.removed ∧
    pLeaf.ok = 1 ∧
    (DischargeEvalMode2 p0 pOut pLeaf r ∨ DischargeEvalMode3a rk p0 pOut pLeaf r)

/-- Two-child observation bundled with `DischargeEvalRel`. -/
def DischargeEval (s : Source F) (dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (lk rk : Bool) (l r o : List UInt8) (u m n : Heap F) (cl cr : List (Call F)),
    Heap.Extends h u ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field (if lk then 1 else 0), .field 0, dv, da, vi, ai, ad] u (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field (if rk then 1 else 0), .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ DischargeEvalRel rk l r o

/-! ### Lifting theorems for the six fixed-key 64-byte controllers -/

/-- Lifted refinement of `Aggregation::aggr_discharge_binding` (Shapes 13–14). -/
theorem discharge_binding {s : Source F} {kind dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_binding"
      [kind, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    DischargeBinding s kind dv da vi ai ad od h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc] at code
  cases FixedBinding.Paths.«Aggregation::aggr_discharge_binding».obs (lookup_of_match code.1) ob
  rename_i left right loadL parseL hv4 loadR parseR eqSp eqSp1 eqBn eqBn1 _ _
    readO hash pack eqO parseO sameCtx eqRt eqRt1 eqAsm eqAsm1 _ _ trace
  obtain ⟨l, sL, dL⟩ := FixedPair.preimage (move ok loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePL, okL, cvL, rvL, avL, htvL, hctxL, hrtL, hasmL⟩ :=
    parse_check_env_refines sL (move ok parseL (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvL
  obtain ⟨hcvL_eq, rfl, rfl⟩ := htvL
  obtain ⟨spL, bnL, oaL, hcvL', hspL, hbnL, hoaL, hvcL⟩ := hctxL
  rw [hcvL'] at hcvL_eq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvL_eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcvL_eq
  have hval4 : (parseCheckEnv64 (ofBytes l)).ctx.validator = 4 := natV_inj hvcL (by decide) hv4
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (move ok loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, spB, bnB, htvR, hspB, hbnB⟩ :=
    parse_binding_refines sR (move ok parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨rfl, rfl⟩ := htvR
  obtain ⟨heqSp, rfl⟩ := aeq1_step (hspL.mono (eLR.trans ePR)) hspB
    (move ok eqSp (by decide +kernel)) eqSp1
  obtain ⟨heqBn, rfl⟩ := aeq1_step (hbnL.mono (eLR.trans ePR)) hbnB
    (move ok eqBn (by decide +kernel)) eqBn1
  obtain ⟨o, dO, sO, eO⟩ := output_preimage ok readO hash pack eqO (bound.mono (by trace_part))
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines sO (move ok parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨rfl, rfl, rfl⟩ := htvO
  have eMid := eLR.trans (ePR.trans (eO.trans ePO))
  obtain ⟨-, hctxEq, rfl⟩ := assert_same_context_refines
    (c := { (parseCheckEnv64 (ofBytes l)).ctx with validator := 3 })
    ⟨_, _, _, rfl, hspL.mono eMid, hbnL.mono eMid, hoaL.mono eMid, by dsimp only; decide⟩ hctxO
    (move ok sameCtx (by decide +kernel))
  obtain ⟨hrtEq, rfl⟩ := aeq1_step (hrtL.mono eMid) hrtO
    (move ok eqRt (by decide +kernel)) eqRt1
  obtain ⟨hasmEq, rfl⟩ := oeq1_step (hasmL.mono eMid) hasmO
    (move ok eqAsm (by decide +kernel)) eqAsm1
  rw [dL] at left; rw [dR] at right
  exact ⟨l, rb, o, _, _, _, _, left, right, by trace_part, by trace_part, dO,
    okL, hval4, okR, heqSp, heqBn, okO, hctxEq.symm, hrtEq, hasmEq⟩

/-- Lifted refinement of `Aggregation::aggr_cross_binding` (Shape 15). -/
theorem cross_binding {s : Source F} {dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_cross_binding"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    CrossBinding s dv da vi ai ad od h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc] at code
  cases FixedBinding.Paths.«Aggregation::aggr_cross_binding».obs (lookup_of_match code.2.1) ob
  rename_i left right loadL parseL loadR parseR hclsL hclsR eqCls eqCls1 _ _
    readO hash pack eqO parseO sameL sameR hax eqRt eqRt0 hnh eqORt eqORt1
    eqAL eqAL1 eqAR eqAR1 eqAO eqAO1 _ _ trace
  obtain ⟨l, sL, dL⟩ := FixedPair.preimage (move ok loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePL, okL, cvL, rvL, avL, htvL, hctxL, hrtL, hasmL⟩ :=
    parse_check_env_refines sL (move ok parseL (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvL
  obtain ⟨hcvL_eq, rfl, rfl⟩ := htvL
  rw [← hcvL_eq] at hctxL
  have hctxL_copy := hctxL
  obtain ⟨spL, bnL, oaL, hcvL', hspL, hbnL, hoaL, -⟩ := hctxL_copy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvL'
  obtain ⟨rfl, rfl, rfl, -⟩ := hcvL'
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (move ok loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, cvR, rvR, avR, htvR, hctxR, hrtR, hasmR⟩ :=
    parse_check_env_refines sR (move ok parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨hcvR_eq, rfl, rfl⟩ := htvR
  rw [← hcvR_eq] at hctxR
  have hctxR_copy := hctxR
  obtain ⟨spR, bnR, oaR, hcvR', hspR, hbnR, hoaR, -⟩ := hctxR_copy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvR'
  obtain ⟨rfl, rfl, rfl, -⟩ := hcvR'
  have eL1 := eLR.trans ePR
  obtain ⟨eCL, hvL35, bL, okCL, repCL⟩ := context_class_refines (hctxL.mono eL1)
    (move ok hclsL (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eCR, hvR35, bR, okCR, repCR⟩ := context_class_refines (hctxR.mono eCL)
    (move ok hclsR (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨hclsEq, rfl⟩ := aeq1_step (repCL.mono eCR) repCR
    (move ok eqCls (by decide +kernel)) eqCls1
  obtain ⟨o, dO, sO, eO⟩ := output_preimage ok readO hash pack eqO (bound.mono (by trace_part))
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines sO (move ok parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨hcvO_eq, rfl, rfl⟩ := htvO
  rw [← hcvO_eq] at hctxO
  have hctxO_copy := hctxO
  obtain ⟨_, _, oaO, hcvO', -, -, hoaO, -⟩ := hctxO_copy
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvO'
  obtain ⟨-, -, rfl, -⟩ := hcvO'
  have eC := eCL.trans eCR
  have eOP := eO.trans ePO
  have eLO := eL1.trans (eC.trans eOP)
  have eRO := eC.trans eOP
  obtain ⟨hsL_base, rfl⟩ := assert_same_context_base_refines
    (c := { spec := (parseCheckEnv64 (ofBytes l)).ctx.spec,
            binding := (aggrContextClass64 (parseCheckEnv64 (ofBytes l)).ctx (ofBytes bL)).cls,
            axioms := (parseCheckEnv64 (ofBytes l)).ctx.axioms, validator := 5 })
    ⟨_, _, _, rfl, hspL.mono eLO, repCL.mono (eCR.trans eOP), hoaL.mono eLO, by dsimp only; decide⟩
    hctxO (move ok sameL (by decide +kernel))
  obtain ⟨hsR_base, rfl⟩ := assert_same_context_base_refines
    (c := { spec := (parseCheckEnv64 (ofBytes rb)).ctx.spec,
            binding := (aggrContextClass64 (parseCheckEnv64 (ofBytes rb)).ctx (ofBytes bR)).cls,
            axioms := (parseCheckEnv64 (ofBytes rb)).ctx.axioms, validator := 5 })
    ⟨_, _, _, rfl, hspR.mono eRO, repCR.mono eOP, hoaR.mono eRO, by dsimp only; decide⟩
    hctxO (move ok sameR (by decide +kernel))
  obtain ⟨hspLO, hbnLO, hvO5⟩ := (sameContextBase64_iff _ _).mp hsL_base
  obtain ⟨hspRO, -, -⟩ := (sameContextBase64_iff _ _).mp hsR_base
  obtain ⟨eAx, tl, tr, to_, haxOk⟩ := assert_axioms_merge_obs
    (hoaL.mono eLO) (hoaR.mono eRO) hoaO (move ok hax (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨hrtNe, rfl⟩ := aeq0_step (hrtL.mono (eLO.trans eAx)) (hrtR.mono (eRO.trans eAx))
    (move ok eqRt (by decide +kernel)) eqRt0
  obtain ⟨eNh, hnode⟩ := node_hash_refines (hrtL.mono (eLO.trans eAx)) (hrtR.mono (eRO.trans eAx))
    (move ok hnh (by decide +kernel))
  obtain ⟨hrtOEq, rfl⟩ := aeq1_step (hrtO.mono (eAx.trans eNh)) hnode
    (move ok eqORt (by decide +kernel)) eqORt1
  obtain ⟨haL, rfl⟩ := oeq1_step (hasmL.mono (eLO.trans (eAx.trans eNh))) (repOptAddr64_none_val _)
    (move ok eqAL (by decide +kernel)) eqAL1
  obtain ⟨haR, rfl⟩ := oeq1_step (hasmR.mono (eRO.trans (eAx.trans eNh))) (repOptAddr64_none_val _)
    (move ok eqAR (by decide +kernel)) eqAR1
  obtain ⟨haO, rfl⟩ := oeq1_step (hasmO.mono (eAx.trans eNh)) (repOptAddr64_none_val _)
    (move ok eqAO (by decide +kernel)) eqAO1
  rw [dL] at left; rw [dR] at right
  exact ⟨l, rb, o, _, _, _, _, left, right, by trace_part, by trace_part, dO,
    okL, okR, okO, hvL35, hvR35, bL, bR, okCL, okCR, hclsEq, hspLO, hspRO,
    hbnLO.symm, hvO5.symm, ⟨tl, tr, to_, haxOk⟩, hrtNe, hrtOEq, haL, haR, haO⟩

/-- Lifted refinement of `Aggregation::aggr_catalog_join` (Shape 16). -/
theorem catalog_join {s : Source F} {dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_catalog_join"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    CatalogJoin s dv da vi ai ad od h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc] at code
  cases FixedBinding.Paths.«Aggregation::aggr_catalog_join».obs (lookup_of_match code.2.2.1) ob
  rename_i left right partL partR _ _ readO hash pack eqO parseO treeO hun _ _ trace
  obtain ⟨eL, l, tbL, L, dL, hcpL, hrepL, -⟩ := catalog_part_refines
    (move ok partL (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eR, rb, tbR, R, dR, hcpR, hrepR, -⟩ := catalog_part_refines
    (move ok partR (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨o, dO, sO, eO⟩ := output_preimage ok readO hash pack eqO (bound.mono (by trace_part))
  obtain ⟨ePO, okO, hmemO⟩ := parse_catalog_refines sO (move ok parseO (by decide +kernel))
  obtain ⟨eTO, tbO, O, htreeO, hrepO⟩ := load_canonical_tree_obs hmemO
    (move ok treeO (by decide +kernel)) (bound.mono (by trace_part))
  have eRO := eO.trans (ePO.trans eTO)
  obtain ⟨hu, rfl⟩ := assert_union_refines' (repAL64_mono (eR.trans eRO) hrepL)
    (repAL64_mono eRO hrepR) hrepO (move ok hun (by decide +kernel))
  rw [dL] at left; rw [dR] at right
  exact ⟨l, rb, o, _, _, _, _, left, right, by trace_part, by trace_part, dO,
    okO, tbL, tbR, tbO, L, R, O, hcpL, hcpR, htreeO, hu⟩

/-- Lifted refinement of `Aggregation::aggr_verify_bridge_cert`. -/
theorem verify_bridge_cert {s : Source F} {spec binding certConst : Addr64}
    {sv bv cv dv da vi ai ad r : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    (ok : check s = true)
    (hs : RepAddr64 h spec sv) (hbnd : RepAddr64 h binding bv) (hc : RepAddr64 h certConst cv)
    (ob : ObsFn s.world "Aggregation::aggr_verify_bridge_cert"
      [sv, bv, cv, dv, da, vi, ai, ad] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    BridgeCert s spec binding certConst dv da vi ai ad h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc] at code
  cases FixedBinding.Paths.«Aggregation::aggr_verify_bridge_cert».obs
    (lookup_of_match code.2.2.2.2.1) ob with
  | n228 =>
    rename_i _ _ _ hkd hkrb _ hktf sub mul eq child hld hbta rb tf hpc hv3
      eqSp eqSp1 eqBn eqBn1 eqAx eqAx1 eqAsm eqAsm1 eqC1 eqC2 sub1 sub2 mulc izc izc1 _ _ trace
    obtain ⟨b, rfl⟩ := bit_of_mul sub mul eq
    obtain ⟨eLd, l, hlen, sl, dL, -⟩ := load_preimage_obs (move ok hld (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨eBta, hcertAddr⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hlen (by decide)) sl
      (move ok hbta (by decide +kernel))
    obtain ⟨rfl, rfl, -, -, -, -, -⟩ := rbeq_step (k := 228) (by decide) (stream_mono eBta sl)
      (move ok rb (by decide +kernel)) (move ok tf (by decide +kernel)) rfl
    obtain ⟨ePc, okC, -, cvC, rvC, avC, htvC, hctxC, hrtC, hasmC⟩ :=
      parse_check_refines (stream_mono eBta sl) (move ok hpc (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvC
    obtain ⟨hcvC_eq, rfl, rfl⟩ := htvC
    obtain ⟨spC, bnC, oaC, hcvC', hspC, hbnC, hoaC, hvcC⟩ := hctxC
    rw [hcvC'] at hcvC_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvC_eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcvC_eq
    have hval3 : (parseCheck64 (ofBytes l)).ctx.validator = 3 := natV_inj hvcC (by decide) hv3
    have eToChild : Heap.Extends h _ :=
      hkd.heap_extends.trans (hkrb.heap_extends.trans hktf.heap_extends)
    have eAll : Heap.Extends h _ :=
      eToChild.trans (child.heap_extends.trans (eLd.trans (eBta.trans ePc)))
    obtain ⟨hspEq, rfl⟩ := aeq1_step hspC (hs.mono eAll) (move ok eqSp (by decide +kernel)) eqSp1
    obtain ⟨hbnEq, rfl⟩ := aeq1_step hbnC (hbnd.mono eAll) (move ok eqBn (by decide +kernel)) eqBn1
    obtain ⟨haxEq, rfl⟩ := oeq1_step hoaC (repOptAddr64_none_val _)
      (move ok eqAx (by decide +kernel)) eqAx1
    obtain ⟨hasmEq, rfl⟩ := oeq1_step hasmC (repOptAddr64_none_val _)
      (move ok eqAsm (by decide +kernel)) eqAsm1
    obtain ⟨heqC1, rfl⟩ := address64_eq_refines (hcertAddr.mono ePc) (hc.mono eAll)
      (move ok eqC1 (by decide +kernel))
    obtain ⟨heqC2, rfl⟩ := address64_eq_refines hrtC (hc.mono eAll)
      (move ok eqC2 (by decide +kernel))
    rw [heqC1] at sub1; rw [heqC2] at sub2
    obtain rfl := sub_ok sub1; obtain rfl := sub_ok sub2; obtain rfl := mul_ok mulc
    obtain ⟨hizEq, rfl⟩ := is_zero (move ok izc (by decide +kernel)).erase
    have hprod0 : (1 - (if b2m16Addr l = certConst then (1 : F) else 0)) *
        (1 - (if (parseCheck64 (ofBytes l)).root = certConst then (1 : F) else 0)) = 0 := by
      by_contra hne; rw [hizEq] at izc1; rw [ite_eq_right hne] at izc1
      exact zero_ne_one (Value.field.inj izc1)
    have hcertOr : b2m16Addr l = certConst ∨ (parseCheck64 (ofBytes l)).root = certConst := by
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · left
        by_contra hne
        simp [hne] at h1
      · right
        by_contra hne
        simp [hne] at h2
    rw [dL] at child
    exact ⟨b, l, _, _, _, eToChild, child, by trace_part,
      Or.inl ⟨okC, hval3, hspEq, hbnEq, haxEq, hasmEq, hcertOr⟩⟩
  | n229 =>
    rename_i _ _ _ hkd hkrb _ hktf sub mul eq child hld hbta rb tf hpc hv3
      eqSp eqSp1 eqBn eqBn1 eqAx eqAx1 eqAsm eqAsm1 eqC eqC1 _ _ trace
    obtain ⟨b, rfl⟩ := bit_of_mul sub mul eq
    obtain ⟨eLd, l, hlen, sl, dL, -⟩ := load_preimage_obs (move ok hld (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨eBta, hcertAddr⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hlen (by decide)) sl
      (move ok hbta (by decide +kernel))
    obtain ⟨rfl, rfl, -, -, -, -, -⟩ := rbeq_step (k := 229) (by decide) (stream_mono eBta sl)
      (move ok rb (by decide +kernel)) (move ok tf (by decide +kernel)) rfl
    obtain ⟨ePc, okC, cvC, _, avC, htvC, hctxC, _, hasmC⟩ :=
      parse_check_env_refines (stream_mono eBta sl) (move ok hpc (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvC
    obtain ⟨hcvC_eq, -, rfl⟩ := htvC
    obtain ⟨spC, bnC, oaC, hcvC', hspC, hbnC, hoaC, hvcC⟩ := hctxC
    rw [hcvC'] at hcvC_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvC_eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcvC_eq
    have hval3 : (parseCheckEnv64 (ofBytes l)).ctx.validator = 3 := natV_inj hvcC (by decide) hv3
    have eToChild : Heap.Extends h _ :=
      hkd.heap_extends.trans (hkrb.heap_extends.trans hktf.heap_extends)
    have eAll : Heap.Extends h _ :=
      eToChild.trans (child.heap_extends.trans (eLd.trans (eBta.trans ePc)))
    obtain ⟨hspEq, rfl⟩ := aeq1_step hspC (hs.mono eAll) (move ok eqSp (by decide +kernel)) eqSp1
    obtain ⟨hbnEq, rfl⟩ := aeq1_step hbnC (hbnd.mono eAll) (move ok eqBn (by decide +kernel)) eqBn1
    obtain ⟨haxEq, rfl⟩ := oeq1_step hoaC (repOptAddr64_none_val _)
      (move ok eqAx (by decide +kernel)) eqAx1
    obtain ⟨hasmEq, rfl⟩ := oeq1_step hasmC (repOptAddr64_none_val _)
      (move ok eqAsm (by decide +kernel)) eqAsm1
    obtain ⟨hcertEq, rfl⟩ := aeq1_step (hcertAddr.mono ePc) (hc.mono eAll)
      (move ok eqC (by decide +kernel)) eqC1
    rw [dL] at child
    exact ⟨b, l, _, _, _, eToChild, child, by trace_part,
      Or.inr ⟨okC, hval3, hspEq, hbnEq, haxEq, hasmEq, hcertEq⟩⟩

/-- Lifted refinement of `Aggregation::aggr_dynamic_link` (Shape 17). -/
theorem dynamic_link {s : Source F} {dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (ok : check s = true)
    (shared : Refine.StarkVerifier.FixedSource.check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_dynamic_link"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : Refine.Lenient.SampleBound 64 cs) :
    DynamicLink s dv da vi ai ad od h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at code
  obtain ⟨_, _, _, fnOk, _, _, oneOk, _⟩ := code
  have prefix_step : ∀ {sidx slen vb va sys srest venv vvc voc oidx olen bo do_ po
      vk en ins outs opt vcat eqvk eqlimb : SourceValue F}
      {m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : Heap F}
      {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : List (Call F)},
      ObsFn s.world "StarkIO::read_byte_stream" [.field 1, sidx, slen] h vb m1 c1 →
      ObsFn s.world "B2M16::bytes_to_addr" [vb] m1 va m2 c2 →
      ObsFn s.world "SystemDeserialize::read_system" [vb] m2 (.tuple [sys, srest]) m3 c3 →
      loadValue m3 srest = .ok (.construct Names.«Lists::Node<Field>» "Nil" []) →
      ObsFn s.world "Aggregation::aggr_assert_security_envelope" [sys] m3 venv m4 c4 →
      ObsFn s.world "Aggregation::aggr_verify_child" [sys, .field 0] m4 vvc m5 c5 →
      ObsFn s.world "Aggregation::aggr_only_claim" [vvc] m5 voc m6 c6 →
      ObsFn s.world "StarkIO::read_byte_stream" [.field 2, oidx, olen] m6 bo m7 c7 →
      ObsFn s.world "B2M16::hash" [bo] m7 do_ m8 c8 →
      ObsFn s.world "B2M16::pack_digest" [do_] m8 po m9 c9 → po = od →
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [bo] m9
        (.tuple [vk, en, ins, outs, opt]) m10 c10 →
      ObsFn s.world "B2M16::address64_eq" [vk, va] m10 eqvk m11 c11 → eqvk = .field 1 →
      m14 = m13 ++ [.construct Names.«Lists::Node<[Field; 8]>» "Cons"
        [.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0],
         .ptr (.enum Names.«Lists::Node<[Field; 8]>») m12.length]] →
      m13 = m12 ++ [.construct Names.«Lists::Node<[Field; 8]>» "Cons" [en, vcat]] →
      ObsFn s.world Names.«Lists::concat<[Field; 8]>» [ins, outs] m11 vcat m12 c12 →
      ObsFn s.world "StarkVerifier::assert_same_limbs"
        [voc, .ptr (.enum Names.«Lists::Node<[Field; 8]>») m13.length] m14 eqlimb m15 c13 →
      eqlimb = .field 1 →
      FieldArgsBounded c1 callBound → FieldArgsBounded c5 callBound →
      FieldArgsBounded c7 callBound → Refine.Lenient.SampleBound 64 c5 →
      ∃ (o : List UInt8) (vkB cb : ByteArray),
        od = wordsV (b2m16KeyDigest o) ∧ DynamicLinkExtRel vkB cb o ∧
        Heap.Extends h m15 ∧
        RepU64List m15 (parseDynamicLink64 (ofBytes o)).pubInputs ins ∧
        RepU64List m15 (parseDynamicLink64 (ofBytes o)).pubOutputs outs ∧
        RepOptBridge64 m15 (parseDynamicLink64 (ofBytes o)).bridge opt := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ m12 m13 m14 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hrVk hbta hrs ld henv hvc hoc hrO hhO hpO eqO hdl eqVk eqVk1 hm2 hm1 hcat hlim hlim1
      b1 b5 b7 s5
    obtain ⟨e1, extVk, hvkLen, sVk⟩ := read_byte_stream_obs (move ok hrVk (by decide +kernel)) b1
    obtain ⟨e2, hvkAddr⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hvkLen (by decide)) sVk
      (move ok hbta (by decide +kernel))
    obtain ⟨e3, sysV', restV', rb, hts, hrb, hsysFn⟩ :=
      Refine.SystemDeserialize.read_system_refines_admissible
        (move ok hrs (by decide +kernel)).erase ⟨extVk, rfl, stream_mono e2 sVk⟩
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hts
    obtain ⟨rfl, rfl⟩ := hts
    obtain ⟨rl, rfl, srl⟩ := hrb
    obtain rfl := stream_nil_inv srl ld
    obtain ⟨hsOk, hsStrict, hsAdm, hrepSys⟩ := hsysFn rfl
    obtain ⟨e4, hEnv1, hEnvOk⟩ := assert_security_envelope_refines hrepSys
      (move ok henv (by decide +kernel))
    let vkB : ByteArray := ⟨extVk.toArray⟩
    have hvkData : vkB.data.toList = extVk := rfl
    obtain ⟨e5, hchildObs⟩ := Refine.Aggr.verify_child_observedF (kb := vkB)
      (Refine.StarkVerifier.FixedSource.transfer shared (by decide +kernel) hvc)
      b5 (by rwa [hvkData]) (Refine.repSys_mono e4 (by rwa [hvkData])) s5
    obtain ⟨cb, hcbSz, hclOk, hclRest, hclRep, hcbBatch⟩ := hchildObs
    obtain ⟨rfl, cl, hclVal, hclRow⟩ := FixedClaims.only_claim hclRep
      (move ok hoc (by decide +kernel))
    obtain ⟨o, dO, sO, eO⟩ := output_preimage ok hrO hhO hpO eqO b7
    obtain ⟨eDL, hdlOk, hlin, hlout, vkv, env, insv, outsv, optv, htdl,
      hrvk, hren, hrins, hrouts, hropt⟩ :=
      parse_dynamic_link_refines sO (move ok hdl (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htdl
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := htdl
    have e2_10 := e3.trans (e4.trans (e5.trans (eO.trans eDL)))
    obtain ⟨hvkEq, rfl⟩ := aeq1_step hrvk (hvkAddr.mono e2_10)
      (move ok eqVk (by decide +kernel)) eqVk1
    have hcat' := move ok hcat (by decide +kernel)
    obtain ⟨eCat, hrepCat⟩ := concat_u64_obs (parseDynamicLink64 (ofBytes o)).pubInputs.toL
      (ys := (parseDynamicLink64 (ofBytes o)).pubOutputs.toL)
      (by unfold RepU64List at hrins; rwa [u64NodeEnum_eq] at hrins)
      (by unfold RepU64List at hrouts; rwa [u64NodeEnum_eq] at hrouts) hcat'
    have e12_13 : Heap.Extends m12 m13 := hm1 ▸ Heap.Extends.snoc m12 _
    have e13_14 : Heap.Extends m13 m14 := hm2 ▸ Heap.Extends.snoc m13 _
    have e10_14 := eCat.trans (e12_13.trans e13_14)
    have hrep1 := repList_cons_snoc (fun _ _ _ _ _ r => r) ⟨hren.1, hren.2⟩ hrepCat
    have hrep2 := repList_cons_snoc (fun _ _ _ _ _ r => r)
      ⟨u64BytesOfU32_one_eq.symm, u64Ok_ofU32_one⟩ hrep1
    rw [← hm1, ← hm2, ← u64ListAppend_toL] at hrep2
    have hrepExp : RepU64List m14
        (.cons (u64BytesOfU32 1) (.cons (parseDynamicLink64 (ofBytes o)).entryIdx
          (u64ListAppend (parseDynamicLink64 (ofBytes o)).pubInputs
            (parseDynamicLink64 (ofBytes o)).pubOutputs)))
        (.ptr (.enum Names.«Lists::Node<[Field; 8]>») m13.length) := by
      unfold RepU64List; rw [u64NodeEnum_eq]; exact hrep2
    have _ := hlim1
    obtain ⟨rfl, hsame, -⟩ := assert_same_limbs_obs cl
      (repU64List_mono (eO.trans (eDL.trans e10_14)) hclRow) hrepExp
      (move ok hlim (by decide +kernel))
    have hclEq := assertSameLimbs_eq hsame
    subst hclEq
    refine ⟨o, vkB, cb, dO, ?_, (e1.trans (e2.trans e2_10)).trans e10_14,
      repU64List_mono e10_14 hrins,
      repU64List_mono e10_14 hrouts, hropt.mono e10_14⟩
    refine ⟨hsOk, hsStrict, hsAdm, hEnv1, hEnvOk, hdlOk, hvkEq, hlin, hlout, hcbSz,
      hclOk, hclRest, hclVal, fun hsmall => ?_⟩
    obtain ⟨rok, -, _, pb, -, -, -, -, hcore⟩ := hcbBatch hsmall
    rw [Refine.Lenient.verifyBatchBytesCoreF_64] at hcore
    have hrc : (readClaims (ofBytes cb.data.toList)).val = (readClaimsLax (ofBytes cb.data.toList)).val := by
      rw [Refine.SysDes.readClaims_of_lax hclOk hclRest
        (by simpa only [Array.length_toList, ByteArray.size] using hsmall)]
    exact ⟨rok, hrc.trans hclVal, pb, hcore⟩
  cases FixedBinding.Paths.«Aggregation::aggr_dynamic_link».obs oneOk (lookup_of_match fnOk) ob with
  | NoBridge =>
    rename_i _ _ hrVk hbta hrs ld henv hvc hoc _ _ hrO hhO hpO eqO hdl eqVk eqVk1
      hm2 hm1 hcat hlim hlim1 _ _ trace
    obtain ⟨o, vkB, cb, dO, hext, -, -, -, hopt⟩ := prefix_step
      hrVk hbta hrs ld henv hvc hoc hrO hhO hpO eqO hdl eqVk eqVk1 hm2 hm1 hcat hlim hlim1
      (bound.mono (by trace_part)) (bound.mono (by trace_part)) (bound.mono (by trace_part))
      (samples.mono (by trace_part))
    refine ⟨o, vkB, cb, dO, hext, ?_⟩
    dsimp only
    generalize (parseDynamicLink64 (ofBytes o)).bridge = br at hopt ⊢
    cases br with
    | noBridge => trivial
    | someBridge _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, hbad, -⟩ := hopt
      simp at hbad
  | SomeBridge =>
    rename_i _ _ hrVk hbta hrs ld henv hvc hoc _ _ hrO hhO hpO eqO hdl eqVk eqVk1
      hm2 hm1 hcat hlim hlim1 harity hbc trace
    obtain ⟨o, vkB, cb, dO, hext, eToArity, hins, houts, hopt⟩ := prefix_step
      hrVk hbta hrs ld henv hvc hoc hrO hhO hpO eqO hdl eqVk eqVk1 hm2 hm1 hcat hlim hlim1
      (bound.mono (by trace_part)) (bound.mono (by trace_part)) (bound.mono (by trace_part))
      (samples.mono (by trace_part))
    refine ⟨o, vkB, cb, dO, hext, ?_⟩
    have hlin := hext.2.2.2.2.2.2.2.1
    have hlout := hext.2.2.2.2.2.2.2.2.1
    dsimp only
    generalize (parseDynamicLink64 (ofBytes o)).bridge = br at hopt ⊢
    cases br with
    | noBridge => simp [RepOptBridge64] at hopt
    | someBridge _ _ _ _ _ =>
      obtain ⟨spv, bnv, tgv, cdv, ctv, hbad, hsp, hbn, -, hcd, hct⟩ := hopt
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hbad
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbad
      obtain ⟨rfl, har⟩ := assert_codec_arity_refines hcd hins houts
        (canon_of_lt32 hlin) (canon_of_lt32 hlout)
        (move ok harity (by decide +kernel))
      obtain ⟨b, l, m, n, calls, eCert, child, hsub, hrel⟩ := verify_bridge_cert ok hsp hbn hct hbc
        (bound.mono (by trace_part))
      exact ⟨har, b, l, m, n, calls, eToArity.trans eCert, child,
        List.Subset.trans hsub (by trace_part), hrel⟩

/-- Lifted refinement of `Aggregation::aggr_discharge_eval` (Shape 18). -/
theorem discharge_eval {s : Source F} {dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)} (ok : check s = true)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_eval"
      [dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    DischargeEval s dv da vi ai ad od h cs := by
  have code := (Bool.and_eq_true_iff.mp ok).1
  simp only [FixedBinding.check, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at code
  obtain ⟨_, _, _, _, _, fnOk, oneOk, _⟩ := code
  cases FixedBinding.Paths.«Aggregation::aggr_discharge_eval».obs oneOk (lookup_of_match fnOk) ob with
  | n228 =>
    rename_i rkb rb0 rb1 _ tf0 tf1 subL mulL eqL subR mulR eqR left right loadL parse0 _ _
      readO hash pack eqO parseOut eqSp eqSp1 eqBn eqBn1 eqTg eqTg1 eqAsm eqAsm1
      tree0 treeOut remObs ldLeaf parseLeaf ldR rbR tfR eqL0 eqL0_1 eqLO eqLO_1
      parseC1 hv3 eqSp1c eqSp1c_1 eqBn1c eqBn1c_1 eqA1 eqA1_1 veq hax trace
    obtain ⟨lk, rfl⟩ := bit_of_mul subL mulL eqL
    obtain ⟨rk, rfl⟩ := bit_of_mul subR mulR eqR
    have ePre : Heap.Extends h _ :=
      rkb.heap_extends.trans (rb0.heap_extends.trans (rb1.heap_extends.trans
        (tf0.heap_extends.trans tf1.heap_extends)))
    obtain ⟨l, sL, dL⟩ := FixedPair.preimage (move ok loadL (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨eP0, ok0, cv0, tv0, av0, ev0, lv0, ht0, htag0, hctx0, htg0, hasm0, hev0, hlnk0⟩ :=
      parse_eval_assumed_refines sL (move ok parse0 (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht0
    obtain ⟨rfl, hcv0_eq, rfl, rfl, rfl, rfl⟩ := ht0
    obtain ⟨sp0, bn0, oa0, hcv0', hsp0, hbn0, hoa0, hvc0⟩ := hctx0
    rw [hcv0'] at hcv0_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcv0_eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcv0_eq
    obtain ⟨o, dO, sO, eO⟩ := output_preimage ok readO hash pack eqO (bound.mono (by trace_part))
    obtain ⟨ePO, okO, cvO, tvO, avO, evO, lvO, htO, hctxO, htgO, hasmO, hevO, hlnkO⟩ :=
      parse_eval_discharge_out_refines htag0 hvc0 sO (move ok parseOut (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htO
    obtain ⟨hcvO_eq, rfl, rfl, rfl, rfl⟩ := htO
    obtain ⟨spO, bnO, oaO, hcvO', hspO, hbnO, hoaO, -⟩ := hctxO
    rw [hcvO'] at hcvO_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvO_eq
    obtain ⟨rfl, rfl, rfl, -⟩ := hcvO_eq
    have e0O := eO.trans ePO
    obtain ⟨hspEq, rfl⟩ := aeq1_step (hsp0.mono e0O) hspO (move ok eqSp (by decide +kernel)) eqSp1
    obtain ⟨hbnEq, rfl⟩ := aeq1_step (hbn0.mono e0O) hbnO (move ok eqBn (by decide +kernel)) eqBn1
    obtain ⟨htgEq, rfl⟩ := aeq1_step (htg0.mono e0O) htgO (move ok eqTg (by decide +kernel)) eqTg1
    obtain ⟨hasmEq, rfl⟩ := oeq1_step (hasm0.mono e0O) hasmO (move ok eqAsm (by decide +kernel)) eqAsm1
    obtain ⟨eT0, tb0, E0, htr0, hE0⟩ := load_canonical_tree_obs (hev0.mono e0O)
      (move ok tree0 (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨eTO, tbOut, EOut, htrO, hEOut⟩ := load_optional_tree_obs (hevO.mono eT0)
      (move ok treeOut (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨rfl, hremOk, hremRep⟩ := extract_removed_leaf_refines E0 (repAL64_mono eTO hE0) hEOut
      (move ok remObs (by decide +kernel))
    obtain ⟨eLf, leafB, -, sLf, hckLf⟩ := load_preimage_addr_obs hremRep
      (move ok ldLeaf (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨ePLf, okLf, lhv, rhv, tyv, _, htLf, hlhs, hrhs, htyp, _⟩ :=
      parse_eval_assumption_refines sLf (move ok parseLeaf (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htLf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := htLf
    obtain ⟨eLR, rBytes, -, sR, dR, -⟩ := load_preimage_obs (move ok ldR (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨rfl, rfl, -, -, -, -, -⟩ := rbeq_step (k := 228) (by decide) sR
      (move ok rbR (by decide +kernel)) (move ok tfR (by decide +kernel)) rfl
    have eMid := eT0.trans (eTO.trans (eLf.trans (ePLf.trans eLR)))
    obtain ⟨hl0N, rfl⟩ := oeq1_step (hlnk0.mono (e0O.trans eMid)) (repOptAddr64_none_val _)
      (move ok eqL0 (by decide +kernel)) eqL0_1
    obtain ⟨hlON, rfl⟩ := oeq1_step (hlnkO.mono eMid) (repOptAddr64_none_val _)
      (move ok eqLO (by decide +kernel)) eqLO_1
    obtain ⟨ePC1, okC1, -, cv1, rv1, av1, ht1, hctx1, hrt1, hasm1⟩ :=
      parse_check_refines sR (move ok parseC1 (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht1
    obtain ⟨hcv1_eq, rfl, rfl⟩ := ht1
    obtain ⟨sp1, bn1, oa1, hcv1', hsp1, hbn1, hoa1, hvc1⟩ := hctx1
    rw [hcv1'] at hcv1_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcv1_eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcv1_eq
    have hval3 : (parseCheck64 (ofBytes rBytes)).ctx.validator = 3 := natV_inj hvc1 (by decide) hv3
    have e0C1 := e0O.trans (eMid.trans ePC1)
    obtain ⟨hsp01, rfl⟩ := aeq1_step (hsp0.mono e0C1) hsp1 (move ok eqSp1c (by decide +kernel)) eqSp1c_1
    obtain ⟨hbn01, rfl⟩ := aeq1_step (hbn0.mono e0C1) hbn1 (move ok eqBn1c (by decide +kernel)) eqBn1c_1
    obtain ⟨ha1N, rfl⟩ := oeq1_step hasm1 (repOptAddr64_none_val _) (move ok eqA1 (by decide +kernel)) eqA1_1
    obtain ⟨eVeq, bb, rb, hveqOk⟩ := verify_eq_check_record_refines hrt1 (hbn0.mono e0C1)
      (hlhs.mono (eLR.trans ePC1)) (hrhs.mono (eLR.trans ePC1)) (htyp.mono (eLR.trans ePC1))
      (move ok veq (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨-, tl, tr, to_, haxOk⟩ := assert_axioms_merge_obs
      (hoa0.mono (e0C1.trans eVeq)) (hoa1.mono eVeq) (hoaO.mono (eMid.trans (ePC1.trans eVeq)))
      (move ok hax (by decide +kernel)) (bound.mono (by trace_part))
    rw [dL] at left; rw [dR] at right
    exact ⟨lk, rk, l, rBytes, o, _, _, _, _, _, ePre, left, right, by trace_part, by trace_part, dO,
      ok0, okO, hspEq, hbnEq, htgEq, hasmEq, tb0, tbOut, leafB, E0, EOut,
      htr0, htrO, hremOk, hckLf, okLf,
      Or.inl ⟨hl0N, hlON, okC1, hval3, hsp01, hbn01, ha1N, ⟨bb, rb, hveqOk⟩, ⟨tl, tr, to_, haxOk⟩⟩⟩
  | n232 =>
    rename_i rkb rb0 rb1 _ tf0 tf1 subL mulL eqL subR mulR eqR left right loadL parse0 _ _
      readO hash pack eqO parseOut eqSp eqSp1 eqBn eqBn1 eqTg eqTg1 eqAsm eqAsm1
      tree0 treeOut remObs ldLeaf parseLeaf ldR rbR tfR hrk1 parseDL
      eqVk eqVk1 eqEn eqEn1 eqSpD eqSpD1 eqBnD eqBnD1 eqCd eqCd1 pkIn pkOut hlnkAddr hlnkM hax trace
    obtain ⟨lk, rfl⟩ := bit_of_mul subL mulL eqL
    obtain ⟨rk, rfl⟩ := bit_of_mul subR mulR eqR
    have hrk : rk = true := by cases rk <;> simp_all
    subst hrk
    have ePre : Heap.Extends h _ :=
      rkb.heap_extends.trans (rb0.heap_extends.trans (rb1.heap_extends.trans
        (tf0.heap_extends.trans tf1.heap_extends)))
    obtain ⟨l, sL, dL⟩ := FixedPair.preimage (move ok loadL (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨eP0, ok0, cv0, tv0, av0, ev0, lv0, ht0, htag0, hctx0, htg0, hasm0, hev0, hlnk0⟩ :=
      parse_eval_assumed_refines sL (move ok parse0 (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at ht0
    obtain ⟨rfl, hcv0_eq, rfl, rfl, rfl, rfl⟩ := ht0
    obtain ⟨sp0, bn0, oa0, hcv0', hsp0, hbn0, hoa0, hvc0⟩ := hctx0
    rw [hcv0'] at hcv0_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcv0_eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcv0_eq
    obtain ⟨o, dO, sO, eO⟩ := output_preimage ok readO hash pack eqO (bound.mono (by trace_part))
    obtain ⟨ePO, okO, cvO, tvO, avO, evO, lvO, htO, hctxO, htgO, hasmO, hevO, hlnkO⟩ :=
      parse_eval_discharge_out_refines htag0 hvc0 sO (move ok parseOut (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htO
    obtain ⟨hcvO_eq, rfl, rfl, rfl, rfl⟩ := htO
    obtain ⟨spO, bnO, oaO, hcvO', hspO, hbnO, hoaO, -⟩ := hctxO
    rw [hcvO'] at hcvO_eq
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvO_eq
    obtain ⟨rfl, rfl, rfl, -⟩ := hcvO_eq
    have e0O := eO.trans ePO
    obtain ⟨hspEq, rfl⟩ := aeq1_step (hsp0.mono e0O) hspO (move ok eqSp (by decide +kernel)) eqSp1
    obtain ⟨hbnEq, rfl⟩ := aeq1_step (hbn0.mono e0O) hbnO (move ok eqBn (by decide +kernel)) eqBn1
    obtain ⟨htgEq, rfl⟩ := aeq1_step (htg0.mono e0O) htgO (move ok eqTg (by decide +kernel)) eqTg1
    obtain ⟨hasmEq, rfl⟩ := oeq1_step (hasm0.mono e0O) hasmO (move ok eqAsm (by decide +kernel)) eqAsm1
    obtain ⟨eT0, tb0, E0, htr0, hE0⟩ := load_canonical_tree_obs (hev0.mono e0O)
      (move ok tree0 (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨eTO, tbOut, EOut, htrO, hEOut⟩ := load_optional_tree_obs (hevO.mono eT0)
      (move ok treeOut (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨rfl, hremOk, hremRep⟩ := extract_removed_leaf_refines E0 (repAL64_mono eTO hE0) hEOut
      (move ok remObs (by decide +kernel))
    obtain ⟨eLf, leafB, -, sLf, hckLf⟩ := load_preimage_addr_obs hremRep
      (move ok ldLeaf (by decide +kernel)) (bound.mono (by trace_part))
    obtain ⟨ePLf, okLf, lhv, rhv, tyv, crcv, htLf, hlhs, hrhs, htyp, hcrc⟩ :=
      parse_eval_assumption_refines sLf (move ok parseLeaf (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htLf
    obtain ⟨rfl, rfl, rfl, hcrc_eq⟩ := htLf
    rw [← hcrc_eq] at hcrc
    obtain ⟨eLR, rBytes, -, sR, dR, -⟩ := load_preimage_obs (move ok ldR (by decide +kernel))
      (bound.mono (by trace_part))
    obtain ⟨rfl, rfl, -, -, -, -, -⟩ := rbeq_step (k := 232) (by decide) sR
      (move ok rbR (by decide +kernel)) (move ok tfR (by decide +kernel)) rfl
    obtain ⟨ePDL, okDL, -, -, vkv, env, insv, outsv, optv, htDL,
      hvkD, henD, hinsD, houtsD, hoptD⟩ :=
      parse_dynamic_link_refines sR (move ok parseDL (by decide +kernel))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htDL
    obtain ⟨rfl, rfl, rfl, rfl, hopt_eq⟩ := htDL
    rw [← hopt_eq] at hoptD
    rw [dL] at left; rw [dR] at right
    refine ⟨lk, true, l, rBytes, o, _, _, _, _, _, ePre, left, right, by trace_part, by trace_part, dO,
      ok0, okO, hspEq, hbnEq, htgEq, hasmEq, tb0, tbOut, leafB, E0, EOut,
      htr0, htrO, hremOk, hckLf, okLf, Or.inr ⟨rfl, okDL, ?_⟩⟩
    cases hc_eq : (parseEvalAssumption64 (ofBytes leafB)).circuit with
    | noCircuitRef => rw [hc_eq] at hcrc; simp [RepOptCircuitRef64] at hcrc
    | someCircuitRef leafVk leafEntry =>
      rw [hc_eq] at hcrc
      obtain ⟨lvkv, lenv, hcbad, hlvkv, hlenv⟩ := hcrc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hcbad
      obtain ⟨rfl, rfl⟩ := hcbad
      cases hb_eq : (parseDynamicLink64 (ofBytes rBytes)).bridge with
      | noBridge => rw [hb_eq] at hoptD; simp [RepOptBridge64] at hoptD
      | someBridge dlSpec dlBind tgtConst codec certConst =>
        rw [hb_eq] at hoptD
        obtain ⟨dspv, dbnv, dtgv, dcdv, dctv, hbbad, hdsp, hdbn, hdtg, hdcd, hdct⟩ := hoptD
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hbbad
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hbbad
        have eMid := eT0.trans (eTO.trans (eLf.trans (ePLf.trans (eLR.trans ePDL))))
        have eLtoDL := eLR.trans ePDL
        obtain ⟨hvkEq, rfl⟩ := aeq1_step hvkD (hlvkv.mono eLtoDL)
          (move ok eqVk (by decide +kernel)) eqVk1
        obtain ⟨henEq, rfl⟩ := ueq1_step henD hlenv
          (move ok eqEn (by decide +kernel)) eqEn1
        obtain ⟨hspDEq, rfl⟩ := aeq1_step hdsp (hsp0.mono (e0O.trans eMid))
          (move ok eqSpD (by decide +kernel)) eqSpD1
        obtain ⟨hbnDEq, rfl⟩ := aeq1_step hdbn (hbn0.mono (e0O.trans eMid))
          (move ok eqBnD (by decide +kernel)) eqBnD1
        obtain ⟨hcdEq, rfl⟩ := ueq1_step hdcd ⟨u64BytesOfU32_one_eq.symm, u64Ok_ofU32_one⟩
          (move ok eqCd (by decide +kernel)) eqCd1
        obtain ⟨rfl, hpkI⟩ := assert_packed_addr_u64s_refines hinsD (hlhs.mono eLtoDL)
          (move ok pkIn (by decide +kernel))
        obtain ⟨rfl, hpkO⟩ := assert_packed_addr_u64s_refines houtsD (hrhs.mono eLtoDL)
          (move ok pkOut (by decide +kernel))
        obtain ⟨eEA, hlea⟩ := linked_entry_addr_refines hvkD henD hdcd hdtg hdct
          (htyp.mono eLtoDL) hdsp hdbn (move ok hlnkAddr (by decide +kernel))
        obtain ⟨eLM, pl, ol, hlmOk⟩ := assert_linked_merge_refines
          (hlnk0.mono (e0O.trans (eMid.trans eEA)))
          (repOptAddr64_some_val hlea) (hlnkO.mono (eMid.trans eEA))
          (move ok hlnkM (by decide +kernel)) (bound.mono (by trace_part))
        obtain ⟨-, _, _, _, haxOk⟩ := assert_axioms_merge_obs
          (hoa0.mono (e0O.trans (eMid.trans (eEA.trans eLM)))) (repOptAddr64_none_val _)
          (hoaO.mono (eMid.trans (eEA.trans eLM))) (move ok hax (by decide +kernel))
          (bound.mono (by trace_part))
        have haxEq : (parseEvalAssumed64 (ofBytes l)).ctx.axioms =
            (parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag
              (parseEvalAssumed64 (ofBytes l)).ctx.validator).ctx.axioms := by
          cases h0a : (parseEvalAssumed64 (ofBytes l)).ctx.axioms with
          | none =>
            simp only [h0a, aggrAssertAxiomsMerge64, optAddr64Eq] at haxOk
            split_ifs at haxOk with h; exact h
          | some a =>
            simp only [h0a, aggrAssertAxiomsMerge64, optAddr64Eq] at haxOk
            split_ifs at haxOk with h; exact h
        exact ⟨leafVk, dlSpec, dlBind, tgtConst, certConst, leafEntry, codec,
          rfl, rfl, hvkEq, henEq, hspDEq, hbnDEq, hcdEq, hpkI, hpkO, ⟨pl, ol, hlmOk⟩, haxEq⟩

/-- Compatibility projection from `DischargeBinding` to `FixedBinding.Two`. -/
theorem dischargeBinding_to_two {s : Source F} {kind dv da vi ai ad od : SourceValue F}
    {h : Heap F} {cs : List (Call F)} (hd : DischargeBinding s kind dv da vi ai ad od h cs) :
    FixedBinding.Two s kind (.field 0) dv da vi ai ad od h cs := by
  obtain ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo, -⟩ := hd
  exact ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo⟩

/-- Compatibility projection from `CrossBinding` to `FixedBinding.Two`. -/
theorem crossBinding_to_two {s : Source F} {dv da vi ai ad od : SourceValue F}
    {h : Heap F} {cs : List (Call F)} (hc : CrossBinding s dv da vi ai ad od h cs) :
    FixedBinding.Two s (.field 1) (.field 1) dv da vi ai ad od h cs := by
  obtain ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo, -⟩ := hc
  exact ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo⟩

/-- Compatibility projection from `CatalogJoin` to `FixedBinding.Two`. -/
theorem catalogJoin_to_two {s : Source F} {dv da vi ai ad od : SourceValue F}
    {h : Heap F} {cs : List (Call F)} (hc : CatalogJoin s dv da vi ai ad od h cs) :
    FixedBinding.Two s (.field 1) (.field 1) dv da vi ai ad od h cs := by
  obtain ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo, -⟩ := hc
  exact ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo⟩

/-- Compatibility projection from `BridgeCert` to `FixedBinding.Bridge`. -/
theorem bridgeCert_to_bridge {s : Source F} {spec binding certConst : Addr64}
    {dv da vi ai ad : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (hb : BridgeCert s spec binding certConst dv da vi ai ad h cs) :
    FixedBinding.Bridge s dv da vi ai ad h cs := by
  obtain ⟨b, l, m, n, calls, ext, child, hsub, -⟩ := hb
  exact ⟨b, l, m, n, calls, ext, child, hsub⟩

end Refine.Aggr.FixedBindingPrim
