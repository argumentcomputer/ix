import IxCCAiur.Compression.Refine.Aggr.B2M16Refines
import IxCCAiur.Compression.Refine.ProofDes.Leaves
import IxCCAiur.Compression.Refine.Aggr.FixedLoader

/-! # The 144-byte `B2M16` authenticated aggregation identity blob

`MultiStark::ix_aggr` reads 144 bytes:
- `0..63`: `ixvm_vk_addr : B2M16::Address64Ref` (`allowedV64 blob`)
- `64..71`: `verify_idx : UInt64::U64` (`indexAt blob 64`)
- `72..135`: `self_vk_addr : B2M16::Address64Ref` (`allowedA64 blob`)
- `136..143`: `aggr_idx : UInt64::U64` (`indexAt blob 136`)

and pins `B2M16::pack_digest(B2M16::hash(blob)) == allowed_digest`. -/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.Aggr.FixedAllowed

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open CompressWrapSpec (u64BytesToNat)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 AllowedParams64 allowedV64 allowedA64
  b2m16KeyDigest pack_hash_b2m16_spec read_address64_refines)

def indexAt (blob : List UInt8) (offset : Nat) : Nat :=
  u64BytesToNat (readU64LE (ofBytes (blob.drop offset))).val

def params (blob : List UInt8) : AllowedParams64 :=
  ⟨allowedV64 blob, indexAt blob 64, allowedA64 blob, indexAt blob 136⟩

private theorem indexValue {bs : List UInt8} {s w rest v : SourceValue F}
    {h t m n : Heap F} {cs ds : List (Call F)}
    (stream : Stream h bs s)
    (read : ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) t cs)
    (cast : ObsFn W "UInt64::to_field" [w] m v n ds) :
    v = natV (u64BytesToNat (readU64LE (ofBytes bs)).val) ∧
      Canon (u64BytesToNat (readU64LE (ofBytes bs)).val) := by
  obtain ⟨_, _, _, eq, ok, _⟩ := ProofDeserialize.read_u64_refines
    (s := ofBytes bs) ⟨bs, rfl, stream⟩ read.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  rw [eq.1] at cast
  obtain ⟨hi, result, _⟩ := ProofDes.to_field_spec ok cast.erase
  refine ⟨result, ProofDes.small_canon ?_⟩
  unfold u64BytesToNat
  unfold U64Ok at ok
  omega

private theorem read_u64_stream {bs : List UInt8} {s w rest : SourceValue F}
    {h t : Heap F} {cs : List (Call F)}
    (stream : Stream h bs s)
    (read : ObsFn W "ProofDeserialize::read_u64" [s] h (.tuple [w, rest]) t cs) :
    t = h ∧ Stream h (bs.drop 8) rest := by
  obtain ⟨rfl, hok, _, eq, _, hs'⟩ := ProofDeserialize.read_u64_refines
    (s := ofBytes bs) ⟨bs, rfl, stream⟩ read.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  rw [← eq.2] at hs'
  obtain ⟨l', hl', hs''⟩ := hs'
  have hdrop : (readU64LE (ofBytes bs)).rest = ofBytes (bs.drop 8) := by
    have : ∀ (xs : List UInt8), (readU64LE (ofBytes xs)).ok = 1 →
        (readU64LE (ofBytes xs)).rest = ofBytes (xs.drop 8) := by
      intro xs h
      rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
      all_goals simp [ofBytes, readU64LE] at h
      simp [ofBytes, readU64LE, b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt,
        b4.toNat_lt, b5.toNat_lt, b6.toNat_lt, b7.toNat_lt]
    exact this bs hok
  have hEq : l' = bs.drop 8 := by
    have he := hl'.symm.trans hdrop
    have inj : ∀ xs ys : List UInt8, ofBytes xs = ofBytes ys → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys h; cases ys <;> [rfl; cases h]
      | cons x xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons y ys =>
          simp only [ofBytes, ByteList.cons.injEq] at h
          exact congrArg₂ List.cons (UInt8.ext h.1) (ih ys h.2)
    exact inj l' (bs.drop 8) he
  subst hEq
  exact ⟨rfl, hs''⟩

theorem entry_blob
    {vi ai aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop : SourceValue F}
    {mV mA h m1 mh mpd m2 m3 m4 m5 : Heap F}
    {cV cA cs1 csh cspd c2 c3 c4 c5 : List (Call F)}
    (ev1 : ObsFn W "StarkIO::read_byte_stream" [.field 3, aidx, .field 144] h vb m1 cs1)
    (evh : ObsFn W "B2M16::hash" [vb] m1 dh mh csh)
    (evp : ObsFn W "B2M16::pack_digest" [dh] mh vpd mpd cspd)
    (era1 : ObsFn W "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2)
    (eu1 : ObsFn W "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3)
    (era2 : ObsFn W "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4)
    (eu2 : ObsFn W "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5)
    (evi : ObsFn W "UInt64::to_field" [w1] m5 vi mV cV)
    (eai : ObsFn W "UInt64::to_field" [w2] mV ai mA cA) :
    ∃ blob : List UInt8, blob.length = 144 ∧ vpd = wordsV (b2m16KeyDigest blob) ∧
      RepAddr64 mA (allowedV64 blob) addr1 ∧ RepAddr64 mA (allowedA64 blob) addr2 ∧
      vi = natV (indexAt blob 64) ∧ ai = natV (indexAt blob 136) ∧
      Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) := by
  obtain ⟨e1, blob, hlen, hs⟩ := MultiStarkSource.Aggregate.Leaf.read_byte_stream_spec 144
    (by decide) (by simpa using ev1.erase)
  obtain ⟨ep, rfl⟩ := pack_hash_b2m16_spec (by omega) hs evh evp
  have hs' := stream_mono ep hs
  obtain ⟨ea1, _, av1, s1', hr1, hrep1, hs1⟩ := read_address64_refines hs' era1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr1
  obtain ⟨rfl, rfl⟩ := hr1
  obtain ⟨rfl, hs2⟩ := read_u64_stream hs1 eu1
  obtain ⟨ea2, _, av2, s3', hr2, hrep2, hs3⟩ := read_address64_refines hs2 era2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr2
  obtain ⟨rfl, rfl⟩ := hr2
  obtain ⟨rfl, _⟩ := read_u64_stream hs3 eu2
  obtain ⟨viEq, viCanon⟩ := indexValue hs1 eu1 evi
  obtain ⟨aiEq, aiCanon⟩ := indexValue hs3 eu2 eai
  simp only [List.drop_drop] at hrep2 aiEq aiCanon
  have h136 : 64 + 8 + 64 = 136 := rfl
  have h72 : 64 + 8 = 72 := rfl
  rw [h72] at hrep2
  rw [h136] at aiEq aiCanon
  exact ⟨blob, hlen, rfl,
    hrep1.mono (ea2.trans (evi.heap_extends.trans eai.heap_extends)),
    hrep2.mono (evi.heap_extends.trans eai.heap_extends),
    viEq, aiEq, viCanon, aiCanon⟩

/-- info: 'Refine.Aggr.FixedAllowed.entry_blob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_blob

end Refine.Aggr.FixedAllowed
