import IxCCAiur.Compression.Refine.SysDes.VkWords
import IxCCAiur.Compression.Refine.Mmcs.Pcs

/-! The digest comparison at the end of the recursive verifying-key decoder. -/

set_option autoImplicit false

namespace Refine.VkDigest

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire WireBridge
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (vecV loadValue_snoc loadValue_extend)

/-- The mirror's context words are the verifying-key domain of CertiFRI. -/
theorem context_cv_verifyingKey :
    CompressWrapSpec.digest32ToCV v6VkCv =
      Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.verifyingKey.keyWords := by
  decide +kernel

private theorem context_cv {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "VkDigest::context_cv" [] h r h' cs) :
    h' = h ∧ r = vecV (Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.verifyingKey.keyWords) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, m1, _, m2, _, m3, _, m4, _, m5, _, m6, _,
    m7, _, m8, _, rfl, e1, e2, e3, e4, e5, e6, e7, e8, rfl, _⟩ :=
    MultiStarkSource.Aggregate.Obs.«VkDigest::context_cv».obs ev
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e1
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e2
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e3
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e4
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e5
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e6
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e7
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.u32_fromBytes_k e8
  refine ⟨rfl, ?_⟩
  rw [← context_cv_verifyingKey]
  decide +kernel

private theorem hash_material {bytes : ByteList} {key input r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hn : byteListLen bytes < 2 ^ 64)
    (hk : loadValue h key = .ok (vecV (Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.verifyingKey.keyWords)))
    (hs : RepBytes h bytes input)
    (ev : ObsFn W "StarkHash::b3_dk_hash" [key, input] h r h' cs) :
    Heap.Extends h h' ∧ r = StarkHash.cvV (blake3HashBytesWithCv v6VkCv 64 bytes) := by
  obtain ⟨l, rfl, stream⟩ := hs
  have native : l.length < 2 ^ 64 := by simpa only [byteListLen_ofBytes] using hn
  obtain ⟨ext, hr⟩ := MultiStarkSource.Aggregate.Keyed.hash_spec ev.erase hk stream native
  refine ⟨ext, ?_⟩
  rw [hr]
  unfold StarkHash.cvV
  rw [CompressWrapSpec.blake3HashBytesWithCv_eq_digestCVWith v6VkCv 64
        IxCC.AiurBackend.Blake3KeyedSpec.validDomainFlags_deriveKeyMaterial
        (Transcript.validBytes_ofBytes l) (by omega),
      CompressWrapSpec.digestCVWith_bridge, Transcript.toUInt8List_ofBytes, context_cv_verifyingKey]

private theorem digestV_of_words (d : Digest32) :
    digestV (digest32ToDigestBytes d) =
      MultiStarkSource.Aggregate.Mmcs.digV (CompressWrapSpec.digest32ToCV d) := by
  rw [Mmcs.digestV_eq_digV (CompressWrapSpec.validDigestBytes_digest32ToDigestBytes d)]
  change MultiStarkSource.Aggregate.Mmcs.digV
    (CompressWrapSpec.digestBytesToCV (digest32ToDigestBytes d)) = _
  rw [CompressWrapSpec.digest32ToDigestBytes_toCV]

/-- Every successful deployed digest check binds the header to the canonical graph stream.
The 17-byte prefix encodes extension degree 3, the field modulus tag 2, and the circuit count. -/
theorem assert_digest_refines {d : DigestBytes} {n : Nat} {material : ByteList}
    {mp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hd : DigestOk d) (hn : Canon n) (hm : RepBytes h material mp)
    (hlen : byteListLen (vkU64Onto 3 (.cons 2 (vkU64Onto n material))) < 2 ^ 64)
    (ev : ObsFn W "VkDigest::assert_digest" [digestV d, natV n, mp] h r h' cs) :
    Heap.Extends h h' ∧ digestBytesEq d (vkDigestOfMaterial n material) = 1 := by
  obtain ⟨input, h3, _, h2, counted, h1, _, out, h5, _, cv, h4, _, hkey, key, hk, _,
    flag, h6, _, hHead, hBoth, hcons, on, ot, hkp, okey, ohash, oconv, hhd, hbd,
    oeq, hone, _, rfl, _⟩ := MultiStarkSource.Aggregate.Obs.«VkDigest::assert_digest».obs ev
  obtain ⟨en, rn⟩ := u64_onto hn hm on
  subst hcons
  have pref : RepBytes (h1 ++ [.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»
      "Cons" [.field 2, counted]]) (.cons 2 (vkU64Onto n material))
      (.ptr (.enum MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>») h1.length) := by
    obtain ⟨l, eq, s⟩ := rn
    refine ⟨(2 : UInt8) :: l, by rw [eq]; rfl, ?_⟩
    exact MultiStarkSource.Aggregate.Leaf.stream_cons_snoc (x := 2) s
  obtain ⟨et, rt⟩ := u64_onto (n := 3) (SysDes.canon_of_lt32 (by decide)) pref ot
  obtain ⟨rfl, rfl⟩ := context_cv okey
  subst hkp
  obtain ⟨eh, hcv⟩ := hash_material hlen (loadValue_snoc _ _)
    (RepBytes.mono (Heap.Extends.snoc _ _) rt) ohash
  rw [hcv] at oconv
  obtain ⟨hout, rfl⟩ := MultiStarkSource.Aggregate.Mmcs.b3_to_digest_spec oconv.erase
  have eqOut : out = digestV (vkDigestOfMaterial n material) := hout.trans (digestV_of_words _).symm
  subst eqOut hhd hbd
  have outOk : DigestOk (vkDigestOfMaterial n material) :=
    CompressWrapSpec.validDigestBytes_digest32ToDigestBytes _
  obtain ⟨rfl, hflag⟩ := Mmcs.digest_eq_refines
    ⟨loadValue_extend (Heap.Extends.snoc _ _) (loadValue_snoc _ _), hd⟩
    ⟨loadValue_snoc _ _, outOk⟩ oeq.erase
  refine ⟨en.trans ((Heap.Extends.snoc _ _).trans (et.trans ((Heap.Extends.snoc _ _).trans
    (eh.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)))))), ?_⟩
  by_cases eq : d = vkDigestOfMaterial n material
  · rw [Mmcs.digestBytesEq_eq, ite_eq_left eq]
  · rw [Mmcs.digestBytesEq_eq, ite_eq_right eq] at hflag
    exact (zero_ne_one (Value.field.inj (hflag.symm.trans hone))).elim

end Refine.VkDigest
