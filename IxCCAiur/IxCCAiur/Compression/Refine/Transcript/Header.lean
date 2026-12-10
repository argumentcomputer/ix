import IxCCAiur.Compression.Refine.Transcript.Absorb2

/-! # Absorbing shard headers and closure messages (`Refine.StarkVerifier`)

The batch transcript absorbs every shard header (active flags, stage-1 cap, log degrees, claims)
and every closure message (arguments, multiplicity), each list preceded by its length. The
deployed `count_onto` writes a length as the eight bytes of a field element; the mirror's
`countOnto` writes its low 32 bits. They agree on lengths below `2^32`, the side condition of
every lemma here (`ClaimsOk`, `HeaderOk`, `MessageOk`).

* `length_refines`: `Lists::length` at any instance is the length as a field element.
* `log_degrees_onto_refines`, `active_onto_refines`: one byte per entry, padded to a word. The
  active flags are checked bytes in the deployed code (`UInt8::from_field`); the log degrees
  are bytes by the side condition.
* `claims_onto_refines`, `header_onto_refines`, `headers_onto_refines`,
  `messages_onto_refines`: the mirror's `claimsOnto`, `headerOnto`, `headersOnto`,
  `messagesOnto`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (digestsL headersL messagesL)

/-! ## `Lists::length` -/

theorem length_refines {α : Type} {t : Generic.Ty} {R : Heap F → α → SourceValue F → Prop} :
    ∀ (xs : List α) {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Aiur.Library.List.RepList (Instance.mk "Lists::Node" [t]).symbol R h xs l →
    ObsFn W (Instance.mk "Lists::length" [t]).symbol [l] h r h' cs →
    h' = h ∧ r = .field (xs.length : F)
  | xs, l, r, h, h', cs, hl, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs (t_T := t) ob with
      ⟨ld, hr, hh, -⟩ | ⟨w, rest, x, m, cs', ld, ev', hh, op, -⟩
    · obtain rfl := repList_nil_inv hl ld
      subst hr hh
      exact ⟨rfl, by simp⟩
    · obtain ⟨y, ys, rfl, -, hys⟩ := repList_cons_inv hl ld
      obtain ⟨rfl, rfl⟩ := length_refines ys hys ev'
      simp only [evalBinOp, Except.ok.injEq] at op
      subst op hh
      exact ⟨rfl, by simp⟩

theorem len_field : «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol := by
  decide +kernel

theorem len_u64 :
    «Lists::length<[Field; 8]>» = (Instance.mk "Lists::length" [.array .field 8]).symbol := by
  decide +kernel

theorem len_claims : «Lists::length<&Lists::Node<[Field; 8]>>» =
    (Instance.mk "Lists::length" [.ptr (.named "Lists::Node" [.array .field 8])]).symbol := by
  decide +kernel

theorem len_msg : «Lists::length<ProofDeserialize::BatchMessage>» =
    (Instance.mk "Lists::length" [.named "ProofDeserialize::BatchMessage" []]).symbol := by
  decide +kernel

theorem toL_length_natList : ∀ xs : NatList, natListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [natListLen, NatList.toL, toL_length_natList rest]; omega

theorem toL_length_u64List : ∀ xs : U64List, u64ListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [u64ListLen, U64List.toL, toL_length_u64List rest]; omega

theorem toL_length_u64ListList : ∀ xs : U64ListList, u64ListListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ rest => by
    simp [u64ListListLen, U64ListList.toL, toL_length_u64ListList rest]; omega

theorem toL_length_messages : ∀ ms : BatchMessageList, batchMessageListLen ms = (messagesL ms).length
  | .nil => rfl
  | .cons _ rest => by
    simp [batchMessageListLen, messagesL, toL_length_messages rest]; omega

theorem natNode_eq : «Lists::Node<Field>» = fieldNodeEnum := by decide +kernel

/-! ## Bytes padded to words -/

theorem u64V_byte (b : Nat) :
    (.tuple [natV b, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] :
      SourceValue F) = u64V ⟨b, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp [u64V, natV]

theorem u64Ok_byte {b : Nat} (hb : b < 256) : U64Ok ⟨b, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp only [U64Ok]; omega

/-- **`StarkVerifier::log_degrees_onto(lds, tail)`** on a list of bytes is the mirror's
`logDegreesOnto`. -/
theorem log_degrees_onto_refines : ∀ (lds : NatList) {t : ByteList} {lp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepNatList h lds lp → (∀ b ∈ lds.toL, b < 256) →
    RepBytes h t tp → ObsFn W "StarkVerifier::log_degrees_onto" [lp, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (logDegreesOnto lds t) r
  | lds, t, lp, tp, r, h, h', cs, hl, hb, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::log_degrees_onto».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨xl, xr, cs1, v, m, cs2, ld, evr, evb, -⟩
    · rw [natNode_eq] at ld
      have e := repList_nil_inv hl ld
      cases lds with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [NatList.toL] at e
    · rw [natNode_eq] at ld
      obtain ⟨x, xs', he, ⟨rfl, -⟩, hrest⟩ := repList_cons_inv hl ld
      cases lds with
      | nil => simp [NatList.toL] at he
      | cons x' rest =>
        simp only [NatList.toL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hx : x' < 256 := hb x' (by simp [NatList.toL])
        obtain ⟨x1, r1⟩ := log_degrees_onto_refines rest hrest
          (fun b hm => hb b (by simp [NatList.toL, hm])) ht evr
        rw [u64V_byte] at evb
        obtain ⟨x2, r2⟩ := b8_onto_refines (u64Ok_byte hx) r1 evb
        refine ⟨x1.trans x2, ?_⟩
        simpa [logDegreesOnto, Nat.mod_eq_of_lt hx] using r2

/-- **`StarkVerifier::active_onto(active, tail)`** is the mirror's `activeOnto`; the deployed
code checks every flag is a byte. -/
theorem active_onto_refines : ∀ (as : NatList) {t : ByteList} {ap tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepNatList h as ap → RepBytes h t tp →
    ObsFn W "StarkVerifier::active_onto" [ap, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (activeOnto as t) r
  | as, t, ap, tp, r, h, h', cs, hl, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::active_onto».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨xb, xr, cs1, v, vb, m1, cs2, m2, cs3, ld, ef, evr, evb, -⟩
    · rw [natNode_eq] at ld
      have e := repList_nil_inv hl ld
      cases as with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [NatList.toL] at e
    · rw [natNode_eq] at ld
      obtain ⟨x, xs', he, ⟨rfl, hc⟩, hrest⟩ := repList_cons_inv hl ld
      obtain ⟨b, hxb, rfl, rfl⟩ := MultiStarkSource.Aggregate.Leaf.u8_fromField ef.erase
      have hxe : x = b.toNat := natCast_inj hc (by show _ < 18446744069414584321; have := b.toNat_lt; omega)
        (Value.field.inj hxb)
      subst hxe
      cases as with
      | nil => simp [NatList.toL] at he
      | cons x' rest =>
        simp only [NatList.toL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨x1, r1⟩ := active_onto_refines rest hrest ht evr
        have ev2 : ObsFn W "StarkVerifier::b8_onto" [u64V ⟨b.toNat, 0, 0, 0, 0, 0, 0, 0⟩, v] m2 r h'
            cs1 := by rw [← u64V_byte]; exact evb
        obtain ⟨x2, r2⟩ := b8_onto_refines (u64Ok_byte b.toNat_lt) r1 ev2
        refine ⟨x1.trans x2, ?_⟩
        simpa [activeOnto, Nat.mod_eq_of_lt b.toNat_lt] using r2

/-! ## Claims -/

/-- The lengths the claims absorb are below `2^32`. -/
def ClaimsOk (cs : U64ListList) : Prop :=
  cs.toL.length < 2 ^ 32 ∧ ∀ c ∈ cs.toL, c.toL.length < 2 ^ 32

theorem claimsNode_eq : «Lists::Node<&Lists::Node<[Field; 8]>>» = u64ListNodeEnum := by
  decide +kernel

theorem claims_onto_each_refines : ∀ (cl : U64ListList) {t : ByteList} {cp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepU64ListList h cl cp →
    (∀ c ∈ cl.toL, c.toL.length < 2 ^ 32) → RepBytes h t tp →
    ObsFn W "StarkVerifier::claims_onto_each" [cp, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (claimsOntoEach cl t) r
  | cl, t, cp, tp, r, h, h', cs, hl, hb, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_onto_each».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨xc, xr, cs1, vn, vf, m1, cs2, m3, cs3, va, m2, cs4, ld, el, evr, evl, evc, -⟩
    · rw [claimsNode_eq] at ld
      have e := repList_nil_inv hl ld
      cases cl with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [U64ListList.toL] at e
    · rw [claimsNode_eq] at ld
      obtain ⟨c, cs', he, hc, hrest⟩ := repList_cons_inv hl ld
      cases cl with
      | nil => simp [U64ListList.toL] at he
      | cons c' rest =>
        simp only [U64ListList.toL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [len_u64] at el
        obtain ⟨rfl, rfl⟩ := length_refines c'.toL hc el
        obtain ⟨x1, r1⟩ := claims_onto_each_refines rest hrest
          (fun c hm => hb c (by simp [U64ListList.toL, hm])) ht evr
        obtain ⟨x2, r2⟩ := limbs_onto_refines c' (repU64List_mono x1 hc) r1 evl
        have hlen := hb c' (by simp [U64ListList.toL])
        obtain ⟨x3, r3⟩ := count_onto_refines hlen r2 evc
        refine ⟨x1.trans (x2.trans x3), ?_⟩
        simpa [claimsOntoEach, toL_length_u64List] using r3

/-- **`StarkVerifier::claims_onto(claims, tail)`** is the mirror's `claimsOnto`. -/
theorem claims_onto_refines {cl : U64ListList} {t : ByteList} {cp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hl : RepU64ListList h cl cp) (hb : ClaimsOk cl)
    (ht : RepBytes h t tp) (ob : ObsFn W "StarkVerifier::claims_onto" [cp, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (claimsOnto cl t) r := by
  obtain ⟨cs1, vn, ve, m1, cs2, m2, cs3, el, evc, evn, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::claims_onto».obs ob
  rw [len_claims] at el
  obtain ⟨rfl, rfl⟩ := length_refines cl.toL hl el
  obtain ⟨x1, r1⟩ := claims_onto_each_refines cl hl hb.2 ht evc
  obtain ⟨x2, r2⟩ := count_onto_refines hb.1 r1 evn
  refine ⟨x1.trans x2, ?_⟩
  simpa [claimsOnto, toL_length_u64ListList] using r2

/-! ## Shard headers -/

/-- The lengths a header absorbs are below `2^32`, and its log degrees are bytes. -/
def HeaderOk (hd : ShardHeader) : Prop :=
  hd.logDegrees.toL.length < 2 ^ 32 ∧ (∀ b ∈ hd.logDegrees.toL, b < 256) ∧ ClaimsOk hd.claims

/-- **`StarkVerifier::header_onto(h, tail)`** is the mirror's `headerOnto`; the deployed code
accepts stage-1 caps of exactly one digest. -/
theorem header_onto_refines {hd : ShardHeader} {t : ByteList} {hp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hh : RepHeader h hd hp) (hok : HeaderOk hd)
    (ht : RepBytes h t tp) (ob : ObsFn W "StarkVerifier::header_onto" [hp, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (headerOnto hd t) r := by
  obtain ⟨xa, xc, xl, xk, xd, xr, cs1, v1, m1, cs2, vd, v2, m2, cs3, vn, v3, m3, cs4, m4, cs5,
    v4, m5, cs6, hx, ldc, ldr, ldd, el, ecl, elg, eco, edg, eac, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::header_onto».obs ob
  obtain ⟨av, cv, lv, kv, hv, ha, hc, hl, hk⟩ := hh
  rw [hv] at hx
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hx
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
  rw [capNode_eq] at ldc ldr
  obtain ⟨d, ds, he, ⟨hdk, t', a, rfl, hcell⟩, -⟩ := repList_cons_inv hc ldc
  obtain rfl := load_ptr hcell ldd
  rw [len_field] at el
  obtain ⟨rfl, rfl⟩ := length_refines hd.logDegrees.toL hl el
  obtain ⟨hlen, hbytes, hcl⟩ := hok
  obtain ⟨x1, r1⟩ := claims_onto_refines hk hcl ht ecl
  obtain ⟨x2, r2⟩ := log_degrees_onto_refines hd.logDegrees (repNatList_mono x1 hl) hbytes r1 elg
  obtain ⟨x3, r3⟩ := count_onto_refines hlen r2 eco
  obtain ⟨x4, r4⟩ := digest_onto_refines hdk r3 edg
  obtain ⟨x5, r5⟩ := active_onto_refines hd.active
    (repNatList_mono (x1.trans (x2.trans (x3.trans x4))) ha) r4 eac
  refine ⟨x1.trans (x2.trans (x3.trans (x4.trans x5))), ?_⟩
  rcases hd with ⟨act, st1, lds, cl⟩
  cases st1 with
  | nil => simp [digestsL] at he
  | cons d' rest =>
    simp only [digestsL, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    simpa [headerOnto, capOnto, toL_length_natList] using r5

theorem headerNode_eq : «Lists::Node<ProofDeserialize::ShardHeader>» = headerNodeEnum := by
  decide +kernel

/-- **`StarkVerifier::headers_onto(hs, tail)`** is the mirror's `headersOnto`. -/
theorem headers_onto_refines : ∀ (hs : ShardHeaderList) {t : ByteList} {hp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepHeaders h hs hp → (∀ hd ∈ headersL hs, HeaderOk hd) →
    RepBytes h t tp → ObsFn W "StarkVerifier::headers_onto" [hp, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (headersOnto hs t) r
  | hs, t, hp, tp, r, h, h', cs, hl, hb, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::headers_onto».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨xh, xr, cs1, v, m, cs2, ld, evr, evh, -⟩
    · rw [headerNode_eq] at ld
      have e := repList_nil_inv hl ld
      cases hs with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [headersL] at e
    · rw [headerNode_eq] at ld
      obtain ⟨hd, hs', he, hhd, hrest⟩ := repList_cons_inv hl ld
      cases hs with
      | nil => simp [headersL] at he
      | cons hd' rest =>
        simp only [headersL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨x1, r1⟩ := headers_onto_refines rest hrest
          (fun hd hm => hb hd (by simp [headersL, hm])) ht evr
        obtain ⟨x2, r2⟩ := header_onto_refines (repHeader_mono x1 hhd)
          (hb hd' (by simp [headersL])) r1 evh
        exact ⟨x1.trans x2, r2⟩

/-! ## Closure messages -/

/-- The lengths the messages absorb are below `2^32`. -/
def MessagesOk (ms : BatchMessageList) : Prop :=
  (messagesL ms).length < 2 ^ 32 ∧ ∀ m ∈ messagesL ms, m.args.toL.length < 2 ^ 32

theorem messageNode_eq : «Lists::Node<ProofDeserialize::BatchMessage>» = messageNodeEnum := by
  decide +kernel

theorem messages_onto_each_refines : ∀ (ms : BatchMessageList) {t : ByteList}
    {mp tp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, RepMessages h ms mp →
    (∀ m ∈ messagesL ms, m.args.toL.length < 2 ^ 32) → RepBytes h t tp →
    ObsFn W "StarkVerifier::messages_onto_each" [mp, tp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (messagesOntoEach ms t) r
  | ms, t, mp, tp, r, h, h', cs, hl, hb, ht, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::messages_onto_each».obs ob with
      ⟨ld, hr, hh, -⟩ |
      ⟨xr, xa, xm, cs1, vn, vl, m1, cs2, m4, cs3, vb, m3, cs4, vr, m2, cs5, ld, el, evr, evb,
        evl, evc, -⟩
    · rw [messageNode_eq] at ld
      have e := repList_nil_inv hl ld
      cases ms with
      | nil => subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
      | cons x rest => simp [messagesL] at e
    · rw [messageNode_eq] at ld
      obtain ⟨msg, ms', he, ⟨av, hmv, hav, hmul⟩, hrest⟩ := repList_cons_inv hl ld
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmv
      obtain ⟨rfl, rfl⟩ := hmv
      cases ms with
      | nil => simp [messagesL] at he
      | cons msg' rest =>
        simp only [messagesL, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [len_u64] at el
        obtain ⟨rfl, rfl⟩ := length_refines msg'.args.toL hav el
        obtain ⟨x1, r1⟩ := messages_onto_each_refines rest hrest
          (fun m hm => hb m (by simp [messagesL, hm])) ht evr
        obtain ⟨x2, r2⟩ := b8_onto_refines hmul r1 evb
        obtain ⟨x3, r3⟩ := limbs_onto_refines msg'.args (repU64List_mono (x1.trans x2) hav) r2 evl
        have hlen := hb msg' (by simp [messagesL])
        obtain ⟨x4, r4⟩ := count_onto_refines hlen r3 evc
        refine ⟨x1.trans (x2.trans (x3.trans x4)), ?_⟩
        simpa [messagesOntoEach, toL_length_u64List] using r4

/-- **`StarkVerifier::messages_onto(ms, tail)`** is the mirror's `messagesOnto`. -/
theorem messages_onto_refines {ms : BatchMessageList} {t : ByteList} {mp tp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hl : RepMessages h ms mp) (hb : MessagesOk ms)
    (ht : RepBytes h t tp) (ob : ObsFn W "StarkVerifier::messages_onto" [mp, tp] h r h' cs) :
    Heap.Extends h h' ∧ RepBytes h' (messagesOnto ms t) r := by
  obtain ⟨cs1, vn, ve, m1, cs2, m2, cs3, el, evc, evn, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::messages_onto».obs ob
  rw [len_msg] at el
  obtain ⟨rfl, rfl⟩ := length_refines (messagesL ms) hl el
  obtain ⟨x1, r1⟩ := messages_onto_each_refines ms hl hb.2 ht evc
  obtain ⟨x2, r2⟩ := count_onto_refines hb.1 r1 evn
  refine ⟨x1.trans x2, ?_⟩
  simpa [messagesOnto, toL_length_messages] using r2

end Refine.StarkVerifier
