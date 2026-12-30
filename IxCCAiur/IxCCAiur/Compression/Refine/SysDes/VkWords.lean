import Ix.Cert.MultiStarkSource.Obs.MVkDigest
import IxCCAiur.Compression.Refine.SysDes.Lib
import IxCCAiur.Compression.Refine.Transcript.Absorb2
import IxCCAiur.Compression.Refine.Transcript.Hash
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsLists

/-! The integer encodings and graph indices in the canonical v6 key digest. -/

set_option autoImplicit false

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Transfer
open IxVM.Refinement.Ingress (wv)
open Refine.SysDes (lessThanFields_one)

private def wordNames : List String :=
  multistark_closure% "UInt32::from_field" ++ multistark_closure% "UInt8::from_field"

private theorem wordAgree : Agree W IxVM_A_Refinement.Blake3World.source.world (· ∈ wordNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

theorem checkedWord {n : Nat} {v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon n) (ob : ObsFn W "UInt32::from_field" [natV n] h v h' cs) :
    h' = h ∧ n < 2 ^ 32 ∧ v = wv n.toUInt32 := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer wordAgree ob.erase (by decide +kernel)).observe
  obtain ⟨a, b, c, d, rfl, rfl, he, hl⟩ := IxVM.Refinement.Ingress.u32_fromField obs
  rw [ZMod.val_natCast_of_lt hn] at he hl
  refine ⟨rfl, hl, IxVM.Refinement.Ingress.w4_eq_wv ?_⟩
  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl] using he.symm

theorem checkedByte {n : Nat} {v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hn : Canon n) (ob : ObsFn W "UInt8::from_field" [natV n] h v h' cs) :
    h' = h ∧ n < 256 ∧ v = natV n := by
  obtain ⟨_, obs⟩ := (EvalFn.transfer wordAgree ob.erase (by decide +kernel)).observe
  obtain ⟨b, he, rfl, rfl⟩ := IxVM.Refinement.Ingress.u8_fromField obs
  have hb := b.toNat_lt
  have eq : n = b.toNat := natCast_inj hn (SysDes.canon_of_lt32 (by omega)) (Value.field.inj he)
  exact ⟨rfl, by simpa [eq] using hb, he.symm⟩

theorem u32_onto {n : Nat} {t : ByteList} {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hn : Canon n) (ht : RepBytes h t p)
    (ob : ObsFn W "VkDigest::u32_onto" [natV n, p] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (vkU32Onto n t) r := by
  obtain ⟨_, _, _, _, ef, ep, _⟩ := MultiStarkSource.Aggregate.Obs.«VkDigest::u32_onto».obs ob
  obtain ⟨rfl, _, rfl⟩ := checkedWord hn ef
  exact StarkHash.b3_w4_onto_refines ht ep.erase

theorem u64_onto {n : Nat} {t : ByteList} {p r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hn : Canon n) (ht : RepBytes h t p)
    (ob : ObsFn W "StarkVerifier::count_onto" [natV n, p] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (vkU64Onto n t) r := by
  obtain ⟨_, _, _, _, eg, eb, _⟩ := MultiStarkSource.Aggregate.Obs.«StarkVerifier::count_onto».obs ob
  obtain ⟨rfl, rfl⟩ := Goldilocks.gl_to_bytes_refines eg.erase
  rw [ZMod.val_natCast_of_lt hn] at eb
  exact StarkVerifier.b8_onto_refines (Goldilocks.u64Ok_u64BytesOfNat n) ht eb

theorem vkGet_eq_get {ns : NatList} {i : Nat} (hi : i < ns.toL.length) :
    vkGet ns i = ns.toL[i] := by
  induction ns generalizing i with
  | nil => simp [NatList.toL] at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < xs.toL.length := by simpa [NatList.toL] using hi
      exact ih h

end Refine.VkDigest
