import IxCCAiur.Compression.Refine.Outer.WideCompressWrapTransfer
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.EntryH2

/-! # Refinement of the wide statement-root wrapper (`CompressWrap::verify_root` of `MultiStark.compressWrapProgram`)

Hop 1 of the shipped `lean-tiling2-v1` ladder runs `CompressWrap::verify_root` of
`MultiStark.compressWrapProgram`: the recursive verifier (`MultiStark::verify_multi_stark_proof`,
with the WIDE `StarkVerifier`) behind the `"ix/compress-wrap/v1\0"` statement digest. This file
refines it to the mirror statement `CompressWrapMirrorLenient` that
`StarkShrinkNarrowCompressWrapRefines` proves for the NARROW wrapper, with no new PCS/FRI proof:

1. `wcw_to_aggr_obs`: a derivation in `MultiStarkSource.WideCW.W` of a symbol other than the wrapper's two
   functions and other than the verifier's entry is one in `MultiStarkSource.Aggregate.W`, with
   the same call trace (`wcw_to_rec_obs` of `WideCompressWrapTransfer`, then `rec_to_aggr_obs`).
2. `verify_multi_stark_proof_refinesF_heap`: `verify_multi_stark_proof_refinesF` of `EntryH2`
   from any initial heap (the wrapper calls the verifier after its own allocations).
3. `statement_bytes_wide_refines`: `CompressWrap::statement_bytes` evaluates to
   `StarkWire.statementPreimage`.
4. `verify_root_compressWrap_wide_obs`, `_refinesF`, `_lenient`, `_mirrorF`, and
   `verify_root_compressWrap_wide_source_lenient` for a preparation with `MultiStarkSource.WideCW.Matches`.

The two functions of the wide wrapper are equal to the narrow wrapper's
(`wide_statement_bytes_eq_narrow`, `wide_verify_root_eq_narrow`), so sections 3 and 4 are the
proofs of `StarkShrinkNarrowCompressWrapRefines` over the wide verifier's world: the callees go
to `MultiStarkSource.Aggregate.W` through `MultiStarkSource.Recursion.W` in place of
`NarrowRec.W`, and the verifier's entry is refined by `verify_multi_stark_proof_obs` and
`verify_batch_at_coreF` in place of their narrow counterparts. The mirror definitions
(`CompressWrapMirrorLenient`, `CompressWrapMirrorF`) are the narrow file's, imported. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RecursionEntryPure WireBridge Refine.Lenient
open Refine.StarkVerifier Refine.StarkHash
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStarkRefinement (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open MultiStark (F)
open MultiStarkSource.Aggregate.Sample (stream_mono)

/-! ## Section 1: the wrapper's functions and its callees -/

/-- The wide wrapper's `CompressWrap::statement_bytes` is the narrow wrapper's. -/
theorem wide_statement_bytes_eq_narrow :
    MultiStarkSource.WideCW.CompressWrap.statement_bytes = NarrowCW.CompressWrap.statement_bytes := rfl

/-- The wide wrapper's `CompressWrap::verify_root` is the narrow wrapper's. -/
theorem wide_verify_root_eq_narrow :
    MultiStarkSource.WideCW.CompressWrap.verify_root = NarrowCW.CompressWrap.verify_root := rfl

attribute [local irreducible] IsRecCallee IsNotWideCW

private theorem isNotWide_rbs : IsNotWideCW "StarkIO::read_byte_stream" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_b3Hash : IsNotWideCW "Blake3::hash" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_packDigest : IsNotWideCW "Blake3::pack_digest" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_verifyMs : IsNotWideCW "MultiStark::verify_multi_stark_proof" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_flattenOnto : IsNotWideCW "StarkHash::b3_flatten_onto" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_w4Onto : IsNotWideCW "StarkHash::b3_w4_onto" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_b8Onto : IsNotWideCW "StarkVerifier::b8_onto" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem isNotWide_u32FromBytes : IsNotWideCW "UInt32::from_bytes" :=
  isNotWideCW_plain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem wstr_ne_of_head_byte {a b : String}
    (h : a.toByteArray.data.toList.head? ≠ b.toByteArray.data.toList.head?) : a ≠ b :=
  fun e => h (congrArg (fun s => s.toByteArray.data.toList.head?) e)

private theorem isRec_rbs : IsRecCallee "StarkIO::read_byte_stream" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_b3Hash : IsRecCallee "Blake3::hash" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_packDigest : IsRecCallee "Blake3::pack_digest" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_flattenOnto : IsRecCallee "StarkHash::b3_flatten_onto" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_w4Onto : IsRecCallee "StarkHash::b3_w4_onto" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_b8Onto : IsRecCallee "StarkVerifier::b8_onto" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_u32FromBytes : IsRecCallee "UInt32::from_bytes" :=
  isRecCallee_plain (wstr_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

/-- A derivation in `MultiStarkSource.WideCW.W` of a symbol other than the wrapper's two functions and other than
the verifier's entry is one in `MultiStarkSource.Aggregate.W`, with the same call trace. -/
theorem wcw_to_aggr_obs {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.WideCW.W name args h r h' cs) (hnc : IsNotWideCW name) (hrec : IsRecCallee name) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  rec_to_aggr_obs (wcw_to_rec_obs ob hnc) hrec

/-! ## Section 2: `MultiStark::verify_multi_stark_proof` from any initial heap -/

section ArbitraryHeapRec

private theorem wDigest8OfWords_of_digestWV_eq {a : Digest8} {w : Digest32Words}
    (h : IxVM.Refinement.digest8Value a = Refine.Aggregation.digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digest8Value, Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ,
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

private theorem wRepBytes_nil_of_load_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : Refine.RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem wStream_hash_pack {tag xidx xlen : F} {dig : Digest8}
    {bytesV dhV : SourceValue F} {h m1 m2 m3 : Heap F} {cs1 cs2 cs3 : List (Call F)}
    (evRbs : ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
      [.field tag, .field xidx, .field xlen] h bytesV m1 cs1)
    (evH : ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] m1 dhV m2 cs2)
    (evP : ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest"
      [dhV] m2 (IxVM.Refinement.digest8Value dig) m3 cs3)
    (hfb : Refine.FieldArgsBounded cs1 Refine.callBound) :
    ∃ (ba : ByteArray) (dw : Digest32Words),
      Heap.Extends h m3 ∧
      ba.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes ba.data.toList)) = dw ∧
      packDigest8V05 (AddressV05.blake3Pure ba) = dig ∧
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
  have hdwDig : digest8OfWords dw = dig := wDigest8OfWords_of_digestWV_eq hdwEq
  have hbaDig : packDigest8V05 (AddressV05.blake3Pure ba) = dig := by
    rw [packDigest8_blake3Pure_eq ba hba64]
    simpa [ba] using hdwDig
  refine ⟨ba, dw, e1.trans e2, hbaSize, by simp [ba, dw], hbaDig, hdwDig, ?_⟩
  have htoL : ba.data.toList = l := by simp [ba]
  rw [htoL]
  exact ⟨l, rfl, stream_mono e2 hst⟩

/-- **`verify_multi_stark_proof_refinesF` from any initial heap `h0`** (`EntryH2` states it from
the empty heap; the wrapper calls the verifier after its own allocations). -/
theorem verify_multi_stark_proof_refinesF_heap {fuel : Nat} {a b : Digest8}
    {h0 : Heap Fp} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn MultiStarkSource.Recursion.W "MultiStark::verify_multi_stark_proof"
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] h0 value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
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
    hsub1, hsub5, hsub8, hsub9⟩ := verify_multi_stark_proof_obs ob
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  obtain ⟨kb, sd, -, hkbSize, hsdEq, hkbDig, hsdA, hkbRep⟩ :=
    wStream_hash_pack evRbs1 evH1 evP1 (hfb.mono hsub1)
  obtain ⟨-, sysV', srest', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines evSys.erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil (wRepBytes_nil_of_load_nil hrbS hldS)
  obtain ⟨cb, cd, e47, hcbSize, hcdEq, hcbDig, hcdB, hcbRep⟩ :=
    wStream_hash_pack evRbs2 evH2 evP2 (hfb.mono hsub5)
  obtain ⟨e6, hClLaxOk, claimsV', crest', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax evCl hcbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil :=
    wRepBytes_nil_of_load_nil hrbC hldC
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
  obtain ⟨-, -, pb, hcore⟩ := verify_batch_at_coreF (fuel := fuel) hSysOk hClOk
    (Refine.repSys_mono (e47.trans e6) hSysRep) hClRep hClTotal evBat
    (hfb.mono hsub9) (hsamp.mono fun c hc => hsub9 hc)
  refine ⟨pb, ?_⟩
  unfold verifyMultiStarkProofPureF
  rw [verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨hsdEq, hcdEq, hcore⟩

end ArbitraryHeapRec

/-! ## Section 3: `CompressWrap::statement_bytes` in `MultiStarkSource.WideCW.W` -/

section StatementBytesRefines

private theorem wObsArgs_cons_lit {locals : Environment F Nat} {x : F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs MultiStarkSource.WideCW.W [] locals (.literal x :: es) h vs h' cs) :
    ∃ vs', vs = .field x :: vs' ∧ ObsArgs MultiStarkSource.WideCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dl, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl.literal_inv
  exact ⟨vs', rfl, a'⟩

private theorem wObsArgs_cons_var {locals : Environment F Nat} {x : String} {v : SourceValue F}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs MultiStarkSource.WideCW.W [] locals (.var x :: es) h vs h' cs)
    (hx : locals.find? (·.1 == x) = some (x, v)) :
    ∃ vs', vs = v :: vs' ∧ ObsArgs MultiStarkSource.WideCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dv, a', rfl⟩ := a.cons_inv
  obtain ⟨lv, rfl, rfl⟩ := dv.var_inv
  rw [hx] at lv
  obtain ⟨rfl⟩ := Option.some.inj (congrArg (Option.map Prod.snd) lv)
  exact ⟨vs', rfl, a'⟩

private def wStatementBytesConsts : List (String × Nat) :=
  [("UInt8::BYTE_105", 105), ("UInt8::BYTE_120", 120), ("UInt8::BYTE_47", 47),
   ("UInt8::BYTE_99", 99), ("UInt8::BYTE_111", 111), ("UInt8::BYTE_109", 109),
   ("UInt8::BYTE_112", 112), ("UInt8::BYTE_114", 114), ("UInt8::BYTE_101", 101),
   ("UInt8::BYTE_115", 115), ("UInt8::BYTE_45", 45), ("UInt8::BYTE_119", 119),
   ("UInt8::BYTE_97", 97), ("UInt8::BYTE_118", 118), ("UInt8::BYTE_49", 49),
   ("UInt8::BYTE_0", 0)]

private def wByteConstOk (e : String × Nat) : Bool :=
  match MultiStarkSource.WideCW.W.constant e.1 .field with
  | .ok (.literal x) => x == (e.2 : F)
  | _ => false

private theorem w_byte_consts_ok :
    wStatementBytesConsts.all wByteConstOk = true := by
  decide +kernel

private theorem w_byte_const {name : String} {b : Nat}
    (hmem : (name, b) ∈ wStatementBytesConsts) :
    MultiStarkSource.WideCW.W.constant name (Generic.Ty.subst [] .field) = .ok (.literal (b : F)) := by
  have h := List.all_eq_true.mp w_byte_consts_ok (name, b) hmem
  unfold wByteConstOk at h
  cases hc : MultiStarkSource.WideCW.W.constant name .field with
  | error _ => simp [hc] at h
  | ok p =>
    cases p with
    | literal x =>
      simp only [hc, beq_iff_eq] at h
      subst h
      simpa only [Generic.Ty.subst] using hc
    | _ => simp [hc] at h

private theorem wObsArgs_cons_global_byte {locals : Environment F Nat} {name : String} {b : Nat}
    {es : List (Generic.Expr F)} {vs : List (SourceValue F)} {h h' : Heap F} {cs : List (Call F)}
    (a : ObsArgs MultiStarkSource.WideCW.W [] locals (.global name (some .field) :: es) h vs h' cs)
    (hmem : (name, b) ∈ wStatementBytesConsts) :
    ∃ vs', vs = .field (b : F) :: vs' ∧ ObsArgs MultiStarkSource.WideCW.W [] locals es h vs' h' cs := by
  obtain ⟨_, vs', _, _, _, rfl, dg, a', rfl⟩ := a.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dg.global_literal_inv (w_byte_const hmem)
  exact ⟨vs', rfl, a'⟩

private theorem w_array_byte8_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    {h h' : Heap F} {v : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr MultiStarkSource.WideCW.W [] locals
      (.array [.global n0 (some .field), .global n1 (some .field),
               .global n2 (some .field), .global n3 (some .field),
               .global n4 (some .field), .global n5 (some .field),
               .global n6 (some .field), .global n7 (some .field)]) h v h' cs)
    (h0 : (n0, b0) ∈ wStatementBytesConsts) (h1 : (n1, b1) ∈ wStatementBytesConsts)
    (h2 : (n2, b2) ∈ wStatementBytesConsts) (h3 : (n3, b3) ∈ wStatementBytesConsts)
    (h4 : (n4, b4) ∈ wStatementBytesConsts) (h5 : (n5, b5) ∈ wStatementBytesConsts)
    (h6 : (n6, b6) ∈ wStatementBytesConsts) (h7 : (n7, b7) ∈ wStatementBytesConsts) :
    v = Refine.u64V ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ ∧ h' = h ∧ cs = [] := by
  obtain ⟨_, a0, rfl⟩ := d.array_inv
  obtain ⟨_, rfl, a1⟩ := wObsArgs_cons_global_byte a0 h0
  obtain ⟨_, rfl, a2⟩ := wObsArgs_cons_global_byte a1 h1
  obtain ⟨_, rfl, a3⟩ := wObsArgs_cons_global_byte a2 h2
  obtain ⟨_, rfl, a4⟩ := wObsArgs_cons_global_byte a3 h3
  obtain ⟨_, rfl, a5⟩ := wObsArgs_cons_global_byte a4 h4
  obtain ⟨_, rfl, a6⟩ := wObsArgs_cons_global_byte a5 h5
  obtain ⟨_, rfl, a7⟩ := wObsArgs_cons_global_byte a6 h6
  obtain ⟨_, rfl, a8⟩ := wObsArgs_cons_global_byte a7 h7
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  exact ⟨rfl, rfl, rfl⟩

private theorem statement_bytes_noControl :
    ControlLower.hasControl MultiStarkSource.WideCW.CompressWrap.statement_bytes.body = false := by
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

/-- **Exact refinement of `CompressWrap::statement_bytes` in `MultiStarkSource.WideCW.W`**:
evaluates `"ix/compress-wrap/v1\0" ‖ key_digest ‖ claims_digest` directly to
`Refine.RepBytes h' (StarkWire.statementPreimage kd cd) r`. -/
theorem statement_bytes_wide_refines {kd cd : Digest32} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.WideCW.W "CompressWrap::statement_bytes" [cvV kd, cvV cd] h r h' cs) :
    Heap.Extends h h' ∧ Refine.RepBytes h' (statementPreimage kd cd) r := by
  have body := ob.function_inv MultiStarkSource.WideCW.CompressWrap.statement_bytes.lookup statement_bytes_noControl
  simp only [MultiStarkSource.WideCW.CompressWrap.statement_bytes, List.map, List.zip] at body
  -- 1. let tail = b3_flatten_onto(key_digest, b3_flatten_onto(claims_digest, &(Lists::Node::Nil)))
  obtain ⟨tailV, m3, _, _, _, dTail, mtTail, dOut, _⟩ := body.letValue_inv
  obtain ⟨_, _, _, _, aF2, evF2, _⟩ := dTail.call_inv
  obtain ⟨_, rfl, aF2a⟩ := wObsArgs_cons_var aF2 rfl
  obtain ⟨vF1, _, _, _, _, rfl, dF1, aF2b, _⟩ := aF2a.cons_inv
  obtain ⟨_, _, _, _, aF1, evF1, _⟩ := dF1.call_inv
  obtain ⟨_, rfl, aF1a⟩ := wObsArgs_cons_var aF1 rfl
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
    (wcw_to_aggr_obs evF1 isNotWide_flattenOnto isRec_flattenOnto).erase
  obtain ⟨e2, hRep2⟩ := b3_flatten_onto_refines hRep1
    (wcw_to_aggr_obs evF2 isNotWide_flattenOnto isRec_flattenOnto).erase
  -- 2. b8_onto("ix/compr", b8_onto("ess-wrap", b3_w4_onto(from_bytes("/v1\0"), tail)))
  obtain ⟨_, _, _, _, aB1, evB1, _⟩ := dOut.call_inv
  obtain ⟨vArr1, _, _, _, _, rfl, dArr1, aB1a, _⟩ := aB1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := w_array_byte8_inv 105 120 47 99 111 109 112 114 dArr1
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨vB2, _, _, _, _, rfl, dB2, aB1b, _⟩ := aB1a.cons_inv
  obtain ⟨_, _, _, _, aB2, evB2, _⟩ := dB2.call_inv
  obtain ⟨vArr2, _, _, _, _, rfl, dArr2, aB2a, _⟩ := aB2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := w_array_byte8_inv 101 115 115 45 119 114 97 112 dArr2
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨vW4, _, _, _, _, rfl, dW4, aB2b, _⟩ := aB2a.cons_inv
  obtain ⟨_, _, _, _, aW4, evW4, _⟩ := dW4.call_inv
  obtain ⟨vFrom, _, _, _, _, rfl, dFrom, aW4a, _⟩ := aW4.cons_inv
  obtain ⟨_, _, _, _, aFrom, evFrom, _⟩ := dFrom.call_inv
  obtain ⟨vArr4, _, _, _, _, rfl, dArr4, aFromNil, _⟩ := aFrom.cons_inv
  obtain ⟨_, a40, rfl⟩ := dArr4.array_inv
  obtain ⟨_, rfl, a41⟩ := wObsArgs_cons_global_byte a40 (b := 47) (by decide)
  obtain ⟨_, rfl, a42⟩ := wObsArgs_cons_global_byte a41 (b := 118) (by decide)
  obtain ⟨_, rfl, a43⟩ := wObsArgs_cons_global_byte a42 (b := 49) (by decide)
  obtain ⟨_, rfl, a44⟩ := wObsArgs_cons_global_byte a43 (b := 0) (by decide)
  obtain ⟨rfl, rfl, rfl⟩ := a44.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aFromNil.nil_inv
  obtain ⟨_, rfl, aW4b⟩ := wObsArgs_cons_var aW4a rfl
  obtain ⟨rfl, rfl, rfl⟩ := aW4b.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aB2b.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := aB1b.nil_inv
  rw [instanceName_plain_some] at evFrom evW4 evB2 evB1
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Mmcs.u32_fromBytes_spec
    (wcw_to_aggr_obs evFrom isNotWide_u32FromBytes isRec_u32FromBytes).erase
  have evW4' := (wcw_to_aggr_obs evW4 isNotWide_w4Onto isRec_w4Onto).erase
  rw [← w4_v1_eq] at evW4'
  obtain ⟨e3, hRep3⟩ := b3_w4_onto_refines hRep2 evW4'
  have hOk2 : Refine.U64Ok ⟨101, 115, 115, 45, 119, 114, 97, 112⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hOk1 : Refine.U64Ok ⟨105, 120, 47, 99, 111, 109, 112, 114⟩ := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨e4, hRep4⟩ := b8_onto_refines hOk2 hRep3
    (wcw_to_aggr_obs evB2 isNotWide_b8Onto isRec_b8Onto)
  obtain ⟨e5, hRep5⟩ := b8_onto_refines hOk1 hRep4
    (wcw_to_aggr_obs evB1 isNotWide_b8Onto isRec_b8Onto)
  rw [statementPreimage_eq_b8_b8_u32] at hRep5
  exact ⟨((((e0.trans e1).trans e2).trans e3).trans e4).trans e5, hRep5⟩

end StatementBytesRefines

/-! ## Section 4: `CompressWrap::verify_root` in `MultiStarkSource.WideCW.W` -/

section CompressWrapRefines

private theorem verify_root_noControl :
    ControlLower.hasControl MultiStarkSource.WideCW.CompressWrap.verify_root.body = false := by
  decide +kernel

private theorem w_let_hint_pair_inv {locals : Environment F Nat}
    {n1 n2 ch : String} {k0 k1 : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr MultiStarkSource.WideCW.W [] locals
      (.letValue (.tuple [.bind n1, .bind n2])
        (.hint (.tuple [.field, .field]) (.tuple [.literal k0, .literal k1]) ch)
        rest) h r h' cs) :
    ∃ (x1 x2 : F),
      ObsExpr MultiStarkSource.WideCW.W [] ((n1, .field x1) :: (n2, .field x2) :: locals) rest h r h' cs := by
  obtain ⟨_, _, _, _, _, dh, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, dk, ht, rfl⟩ := dh.hint_inv
  obtain ⟨_, ak, rfl⟩ := dk.tuple_inv
  obtain ⟨_, rfl, ak1⟩ := wObsArgs_cons_lit ak
  obtain ⟨_, rfl, ak2⟩ := wObsArgs_cons_lit ak1
  obtain ⟨rfl, rfl, rfl⟩ := ak2.nil_inv
  obtain ⟨x1, x2, hcv⟩ := hint_pair_fields (w := MultiStarkSource.WideCW.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht)
  rw [hcv] at mt
  obtain ⟨vs, hv, hlen, ml⟩ := matchPattern_tuple_inv mt
  rcases vs with _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml
  subst ml hc
  exact ⟨x1, x2, drest⟩

private theorem w_let_read_byte_stream_inv {locals : Environment F Nat}
    {outName idxName lenName : String} {tag xidx xlen : F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr MultiStarkSource.WideCW.W [] locals
      (.letValue (.bind outName)
        (.call "StarkIO::read_byte_stream" (some []) [.literal tag, .var idxName, .var lenName])
        rest) h r h' cs)
    (hIdx : locals.find? (·.1 == idxName) = some (idxName, .field xidx))
    (hLen : locals.find? (·.1 == lenName) = some (lenName, .field xlen)) :
    ∃ (bytes : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field tag, .field xidx, .field xlen] h bytes m cs1 ∧
      ObsExpr MultiStarkSource.WideCW.W [] ((outName, bytes) :: locals) rest m r h' cs2 ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs := by
  obtain ⟨bytes, m, _, _, cs2, dc, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, ac, ev, hca⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := wObsArgs_cons_lit ac
  obtain ⟨_, rfl, aa2⟩ := wObsArgs_cons_var aa1 hIdx
  obtain ⟨_, rfl, aa3⟩ := wObsArgs_cons_var aa2 hLen
  obtain ⟨rfl, rfl, rfl⟩ := aa3.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  exact ⟨bytes, m, _, cs2, wcw_to_aggr_obs ev isNotWide_rbs isRec_rbs, drest,
    fun c hc' => by simp [hc, hca, hc'], fun c hc' => by simp [hc, hc']⟩

private theorem w_let_blake3_hash_inv {locals : Environment F Nat}
    {outName bytesName : String} {bytesV : SourceValue F} {rest : Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr MultiStarkSource.WideCW.W [] locals
      (.letValue (.bind outName) (.call "Blake3::hash" (some []) [.var bytesName]) rest) h r h' cs)
    (hBytes : locals.find? (·.1 == bytesName) = some (bytesName, bytesV)) :
    ∃ (dh : SourceValue F) (m : Heap F) (cs1 cs2 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [bytesV] h dh m cs1 ∧
      ObsExpr MultiStarkSource.WideCW.W [] ((outName, dh) :: locals) rest m r h' cs2 ∧
      cs2 ⊆ cs := by
  obtain ⟨dh, m, _, _, cs2, dc, mt, drest, hc⟩ := d.letValue_inv
  obtain ⟨_, _, _, cs1, ac, ev, _⟩ := dc.call_inv
  obtain ⟨_, rfl, aa1⟩ := wObsArgs_cons_var ac hBytes
  obtain ⟨rfl, rfl, rfl⟩ := aa1.nil_inv
  rw [instanceName_plain_some] at ev
  have hmt := matchPattern_bind_inv mt
  subst hmt
  exact ⟨dh, m, _, cs2,
    wcw_to_aggr_obs ev isNotWide_b3Hash isRec_b3Hash,
    drest, fun c hc' => by simp [hc, hc']⟩

private theorem w_pack_digest_spec {d : Digest32} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [cvV d] h r h' cs) :
    h' = h ∧ r = Refine.Aggregation.digestWV (packDigest d) := by
  obtain ⟨_, obIx⟩ := (MultiStarkSource.Transfer.EvalFn.transfer Refine.Aggregation.packDigest_agree
    ob.erase (by decide +kernel)).observe
  obtain ⟨rfl, rfl⟩ := Refine.Aggregation.pack_digest_spec_ix obIx
  refine ⟨rfl, ?_⟩
  simp only [Refine.Aggregation.digestWV, packDigest, CompressWrapSpec.digest32ToCV]
  rfl

set_option maxHeartbeats 2000000 in
/-- **Straight-line inversion of `CompressWrap::verify_root` in `MultiStarkSource.WideCW.W`**:
checks `reserved = 0^8`, transfers both `StarkIO::read_byte_stream` calls and all three
`Blake3::{hash,pack_digest}` calls into `MultiStarkSource.Aggregate.W`, keeps
`CompressWrap::statement_bytes` in `MultiStarkSource.WideCW.W`, and transfers `MultiStark::verify_multi_stark_proof`
into `MultiStarkSource.Recursion.W` with trace inclusion `csMs ⊆ cs`. -/
theorem verify_root_compressWrap_wide_obs {resV stmtV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.WideCW.W MultiStark.compressWrapEntry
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
      ObsFn MultiStarkSource.WideCW.W "CompressWrap::statement_bytes" [kdV, cdV] m4 stBytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [stBytes] m5 stHash m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [stHash] m6 stmtV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [kdV] m7 kdPack m8 cs8 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [cdV] m8 cdPack m9 cs9 ∧
      ObsFn MultiStarkSource.Recursion.W "MultiStark::verify_multi_stark_proof"
        [kdPack, cdPack] m9 (.tuple []) h' csMs ∧
      cs1 ⊆ cs ∧ cs2 ⊆ cs ∧ csMs ⊆ cs := by
  have body := ob.function_inv MultiStarkSource.WideCW.CompressWrap.verify_root.lookup verify_root_noControl
  simp only [MultiStarkSource.WideCW.CompressWrap.verify_root, List.map, List.zip] at body
  -- 1. assert_eq!(reserved, [0; 8])
  obtain ⟨_, _, _, _, c1, d1b, mt1, d2, hc1⟩ := body.letValue_inv
  obtain ⟨_, a1b, ap1⟩ := d1b.builtin_inv
  obtain ⟨_, rfl, a1b1⟩ := wObsArgs_cons_var a1b rfl
  obtain ⟨vZero, _, _, _, _, rfl, dZero, a1b2, _⟩ := a1b1.cons_inv
  obtain ⟨_, dLit0, rfl⟩ := dZero.repeat_inv
  obtain ⟨rfl, rfl, rfl⟩ := dLit0.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1b2.nil_inv
  obtain ⟨hresEq, rfl⟩ := Builtin.assertEq_inv ap1
  have hmt1 := matchPattern_wildcard_inv mt1
  subst hmt1
  -- 2–5. Read system_bytes (ch 1) and claims_bytes (ch 2)
  obtain ⟨sidx, slen, d3⟩ := w_let_hint_pair_inv d2
  obtain ⟨sbytes, m1, cs1, c3, evRbs1, d4, hsub1, hsub3⟩ := w_let_read_byte_stream_inv d3 rfl rfl
  obtain ⟨cidx, clen, d5⟩ := w_let_hint_pair_inv d4
  obtain ⟨cbytes, m2, cs2, c5, evRbs2, d6, hsub2, hsub5⟩ := w_let_read_byte_stream_inv d5 rfl rfl
  -- 6–7. key_digest = Blake3::hash(system_bytes); claims_digest = Blake3::hash(claims_bytes)
  obtain ⟨kdV, m3, cs3, c6, evH1, d7, hsub6⟩ := w_let_blake3_hash_inv d6 rfl
  obtain ⟨cdV, m4, cs4, c7, evH2, d8, hsub7⟩ := w_let_blake3_hash_inv d7 rfl
  -- 8. bytes = CompressWrap::statement_bytes(key_digest, claims_digest)
  obtain ⟨stBytes, m5, _, _, c8, d8c, mt8, d9, hc8⟩ := d8.letValue_inv
  obtain ⟨_, _, _, cs5, a8c, evStmt, _⟩ := d8c.call_inv
  obtain ⟨_, rfl, a8c1⟩ := wObsArgs_cons_var a8c rfl
  obtain ⟨_, rfl, a8c2⟩ := wObsArgs_cons_var a8c1 rfl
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
  obtain ⟨_, rfl, a9h1⟩ := wObsArgs_cons_var a9h rfl
  obtain ⟨rfl, rfl, rfl⟩ := a9h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a9p1.nil_inv
  obtain ⟨_, rfl, a9b2⟩ := wObsArgs_cons_var a9b1 rfl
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
  obtain ⟨_, rfl, a10p1nil⟩ := wObsArgs_cons_var a10p1 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a10p1nil.nil_inv
  obtain ⟨cdPack, m9, _, _, _, rfl, d10p2, a10c2, _⟩ := a10c1.cons_inv
  obtain ⟨_, _, _, cs9, a10p2, evPk2, _⟩ := d10p2.call_inv
  obtain ⟨_, rfl, a10p2nil⟩ := wObsArgs_cons_var a10p2 rfl
  obtain ⟨rfl, rfl, rfl⟩ := a10p2nil.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a10c2.nil_inv
  rw [instanceName_plain_some] at evPk1 evPk2 evMs
  have hmt10 := matchPattern_wildcard_inv mt10
  subst hmt10
  -- 11. final `()`
  obtain ⟨_, a11, rfl⟩ := d11.tuple_inv
  obtain ⟨rfl, rfl, rfl⟩ := a11.nil_inv
  have evMsRec := wcw_to_rec_obs evMs isNotWide_verifyMs
  have hMsRet := (verify_multi_stark_proof_obs evMsRec).1
  subst hMsRet
  have hsubC1 : c1 ⊆ cs := fun c hc => by simp [hc1, hc]
  have hsubC5 : c5 ⊆ cs := List.Subset.trans hsub5 (List.Subset.trans hsub3 hsubC1)
  have hsubC7 : c7 ⊆ cs := List.Subset.trans hsub7 (List.Subset.trans hsub6 hsubC5)
  have hsubC8 : c8 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc8, hc]) hsubC7
  have hsubC9 : c9 ⊆ cs := List.Subset.trans (fun c hc => by simp [hc9, hc]) hsubC8
  refine ⟨rfl, hresEq, sidx, slen, cidx, clen, sbytes, cbytes, kdV, cdV, stBytes, stHash,
    kdPack, cdPack, _, _, _, _, _, _, _, _, _,
    cs1, cs2, cs3, cs4, cs5, _, _, _, _, csMs,
    evRbs1, evRbs2, evH1, evH2, evStmt,
    wcw_to_aggr_obs evHst isNotWide_b3Hash isRec_b3Hash,
    wcw_to_aggr_obs evPst isNotWide_packDigest isRec_packDigest,
    wcw_to_aggr_obs evPk1 isNotWide_packDigest isRec_packDigest,
    wcw_to_aggr_obs evPk2 isNotWide_packDigest isRec_packDigest, evMsRec,
    List.Subset.trans hsub1 hsubC1,
    List.Subset.trans hsub2 (List.Subset.trans hsub3 hsubC1), ?_⟩
  exact fun c hc => hsubC9 (by simp [hc10, hca10, hc])

private theorem reserved_eq_zero_of_tuple {reserved : Digest8}
    (h : IxVM.Refinement.digest8Value reserved = .tuple (List.replicate 8 (.field 0))) :
    ∀ i : Fin 8, reserved i = 0 := by
  simp only [IxVM.Refinement.digest8Value, List.ofFn_succ, List.ofFn_zero, List.replicate,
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
    (heq : packDigest8V05 (AddressV05.blake3Pure a) = packDigest8V05 (AddressV05.blake3Pure b)) :
    blake3HashBytes (ofBytes a.data.toList) = blake3HashBytes (ofBytes b.data.toList) := by
  have hdig : AddressV05.blake3Pure a = AddressV05.blake3Pure b :=
    packDigest8V05_inj (addressV05_blake3Pure_size a) (addressV05_blake3Pure_size b) heq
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
    have hbyte := congrArg (fun x : _root_.AddressV05 => x.hash.data[i]?) hdig
    simpa [AddressV05.blake3Pure, _root_.Blake3.Pure.hash, hi] using hbyte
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

/-- **Core refinement of `MultiStark.compressWrapProgram` (`CompressWrap::verify_root`)
at arbitrary sampler fuel `fuel`**: checks `reserved = 0^8`, refines `"ix/compress-wrap/v1\0"`
statement hashing, and delegates directly to `verify_multi_stark_proof_refinesF_heap`
with **zero** extra collision gap between wrapper and inner streams (via `packDigest8V05_inj`)! -/
theorem verify_root_compressWrap_wide_refinesF {fuel : Nat} {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn MultiStarkSource.WideCW.W MultiStark.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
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
    hsub1, hsub2, hsubMs⟩ := verify_root_compressWrap_wide_obs ob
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
  obtain ⟨-, hRepStmt⟩ := statement_bytes_wide_refines evStmt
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
    exact wDigest8OfWords_of_digestWV_eq hstmtWV
  -- 3. `Blake3::pack_digest` on `kdW`, `cdW` feeding `MultiStark::verify_multi_stark_proof`
  obtain ⟨-, rfl⟩ := w_pack_digest_spec evPk1
  obtain ⟨-, rfl⟩ := w_pack_digest_spec evPk2
  let kbW : ByteArray := ⟨kl.toArray⟩
  let cbW : ByteArray := ⟨cl.toArray⟩
  have hkbW64 : kbW.size < 2 ^ 64 := by simpa [kbW, ByteArray.size] using hkl64
  have hcbW64 : cbW.size < 2 ^ 64 := by simpa [cbW, ByteArray.size] using hcl64
  let aW : Digest8 := digest8OfWords (packDigest kdW)
  let bW : Digest8 := digest8OfWords (packDigest cdW)
  have hpaW : Refine.Aggregation.digestWV (packDigest kdW) = IxVM.Refinement.digest8Value aW := by
    simp only [IxVM.Refinement.digest8Value, aW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hpbW : Refine.Aggregation.digestWV (packDigest cdW) = IxVM.Refinement.digest8Value bW := by
    simp only [IxVM.Refinement.digest8Value, bW, digest8OfWords, CompressWrapSpec.digest32WordsToList,
      Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ, List.ofFn_zero]
    rfl
  rw [hpaW, hpbW] at evMs
  -- 4. Delegate inner verification directly to `verify_multi_stark_proof_refinesF_heap`!
  obtain ⟨kb, cb, sd, cd, hkbSize, hcbSize, hsdEq, hkbDig, hsdA, hcdEq, hcbDig, hcdB,
    hSysOk, hClLaxOk, hClLaxRest, hacc⟩ :=
    verify_multi_stark_proof_refinesF_heap evMs
      (fieldArgsBoundedOn_mono hsubMs hb) (hsamp.mono hsubMs)
  -- 5. Match wrapper `(kdW, cdW)` to inner `(kb, cb)` via `packDigest8V05_inj` (ZERO collision gap!)
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkbSize (by decide)
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hkbWDig : packDigest8V05 (AddressV05.blake3Pure kbW) = aW := by
    rw [packDigest8_blake3Pure_eq kbW hkbW64]
  have hcbWDig : packDigest8V05 (AddressV05.blake3Pure cbW) = bW := by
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

/-- **Unconditional lenient refinement of `MultiStark.compressWrapProgram`**
(`CompressWrap::verify_root` in `MultiStarkSource.WideCW.W`). -/
theorem verify_root_compressWrap_wide_lenient {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn MultiStarkSource.WideCW.W MultiStark.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    CompressWrapMirrorLenient reserved stmtDig := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    verify_root_compressWrap_wide_refinesF ob hb (sampleBound_of_length calls)
  exact ⟨hres, kb, cb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsd, hcd, hstmt, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Fuel-parameterized refinement of `MultiStark.compressWrapProgram`**
into `CompressWrapMirrorF fuel reserved stmtDig` at concrete sampler fuel `fuel`. -/
theorem verify_root_compressWrap_wide_mirrorF {fuel : Nat} {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn MultiStarkSource.WideCW.W MultiStark.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    CompressWrapMirrorF fuel reserved stmtDig := by
  obtain ⟨hres, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩ :=
    verify_root_compressWrap_wide_refinesF ob hb hsamp
  exact ⟨hres, kb, cb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩

/-- **Source-world lenient refinement of `MultiStark.compressWrapProgram`**: an observed execution
of the entry in the world of a preparation with `MultiStarkSource.WideCW.Matches`. -/
theorem verify_root_compressWrap_wide_source_lenient
    {prepared : Modules.Prepared MultiStark.compressWrapProgram}
    (hm : MultiStarkSource.WideCW.Matches prepared) {reserved stmtDig : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn prepared.environment.source.world MultiStark.compressWrapEntry
      [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
      [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    CompressWrapMirrorLenient reserved stmtDig :=
  verify_root_compressWrap_wide_lenient (hm.world_eq ▸ ob) hb

end CompressWrapRefines

/-! ## Axiom fences -/

/-- info: 'Refine.Outer.wcw_to_aggr_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wcw_to_aggr_obs

/-- info: 'Refine.Outer.verify_multi_stark_proof_refinesF_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_refinesF_heap

/-- info: 'Refine.Outer.statement_bytes_wide_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms statement_bytes_wide_refines

/-- info: 'Refine.Outer.verify_root_compressWrap_wide_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_wide_refinesF

/-- info: 'Refine.Outer.verify_root_compressWrap_wide_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_wide_lenient

/-- info: 'Refine.Outer.verify_root_compressWrap_wide_source_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_root_compressWrap_wide_source_lenient

end Refine.Outer
