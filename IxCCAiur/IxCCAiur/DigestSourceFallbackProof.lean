import IxCCAiur.PrimLinkDefs
import IxCCAiur.IxVM.WireLift
import Batteries.Tactic.OpenPrivate

/-! # The checked Lean alternatives to the two digest stream intrinsics

A source fallback retains the scheduled Lean function and may rewrite calls in its body.
The source address selects the reviewed serializer, whose 32-byte prefix the Wire parser
inverts for every UInt32 digest.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.BytesPrimLink

open private BytesPrimLink.gkeySourceCId? BytesPrimLink.funAddress? BytesPrimLink.digestSourceLayout BytesPrimLink.keepDigestSource from IxCCAiur.PrimLinkDefs
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.WireLift

/-- The guard used by `validateBytesPrimBindings` for a structured source fallback. -/
abbrev acceptsDigestSource (src : IxCC.Src.Program) (fd : IxCC.Fir.Fun) (op : BytesPrimOp)
    (f : Lower.Fn) (enums : List Aiur.Generic.EnumDecl) : Bool := BytesPrimLink.keepDigestSource src fd op f enums

abbrev digestSourceId (fd : Fir.Fun) : Option Src.CId := BytesPrimLink.gkeySourceCId? fd.key

/-- An accepted source address and operation pair in the compiled closure. -/
def pinnedDigestOp (op : BytesPrimOp) (addr : String) : Prop :=
  (op = .digestToStream ∧ addr = "cbcaaafd9e5636d531401a40836731ac7f5a0f9ee54bfc8aa646374a912828f2") ∨
  (op = .prependDigest ∧ addr = "e59dd145561bf1e54a557a7d63255ba6b68c965e2692145b50fad7228654a864")

private theorem pin_of_layout {op : BytesPrimOp} {addr : String} {enums : List Aiur.Generic.EnumDecl}
    {args : List Lower.Ty} {result : Lower.Ty}
    (h : BytesPrimLink.digestSourceLayout op addr enums args result = true) : pinnedDigestOp op addr := by
  unfold BytesPrimLink.digestSourceLayout at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inl ⟨rfl, h.1.1⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact Or.inr ⟨rfl, h.1.1.1⟩
  · contradiction

theorem source_and_pin_of_accepts {src : Src.Program} {fd : Fir.Fun} {op : BytesPrimOp}
    {f : Lower.Fn} {enums : List Aiur.Generic.EnumDecl}
    (h : acceptsDigestSource src fd op f enums = true) :
    fd.body ≠ .trap ∧ ∃ (cid : Src.CId) (entry : Src.ConstEntry) (lvls : Nat)
        (ty : Src.Term) (binder : Src.Binder) (dom body : Src.Term),
      digestSourceId fd = some cid ∧ src.entry? cid = some entry ∧
      src.decl? cid = some (.defn .defn .safe lvls ty (.lam binder dom body)) ∧
      pinnedDigestOp op entry.addr.toHex := by
  have hbody : fd.body ≠ .trap := by
    intro ht
    simp [acceptsDigestSource, BytesPrimLink.keepDigestSource, ht] at h
  refine ⟨hbody, ?_⟩
  unfold acceptsDigestSource BytesPrimLink.keepDigestSource at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨_, _, _, _, _, _, _, by assumption, by assumption, by assumption, pin_of_layout h⟩

/-- Every selected acceleration has a synthesizable body at the actual lowered signature. -/
theorem resolved_has_body {src : Src.Program} {P : Fir.Program} {sched : Schedule.CircuitSchedule}
    {fns : List Lower.Fn} {enums : List Aiur.Generic.EnumDecl} {b : BytesPrimBinding}
    (hb : b ∈ resolveBytesPrimBindings src P sched fns enums) :
    ∃ f, fns.find? (·.name == b.fnName) = some f ∧
      (bytesPrimOpBody b.op f.params f.result enums).isSome = true := by
  unfold resolveBytesPrimBindings at hb
  obtain ⟨⟨fid, fd⟩, _, pick⟩ := List.mem_filterMap.mp hb
  cases hi : (sched.forFun fid (BytesPrimLink.funAddress? src fd)).intrinsic with
  | none => simp [hi] at pick
  | some name =>
    cases ho : BytesPrimOp.ofIntrinsicName? name with
    | none => simp [hi, ho] at pick
    | some op =>
      cases found : fns.find? (·.name == Lower.funName fid) with
      | none => simp [hi, found] at pick
      | some f =>
        simp [hi, ho, found] at pick
        obtain ⟨_, body, rfl⟩ := pick
        exact ⟨f, found, body⟩

theorem unsupported_is_not_resolved {src : Src.Program} {P : Fir.Program} {sched : Schedule.CircuitSchedule}
    {fns : List Lower.Fn} {enums : List Aiur.Generic.EnumDecl} {f : Lower.Fn} {op : BytesPrimOp}
    (found : fns.find? (·.name == f.name) = some f)
    (unsupported : bytesPrimOpBody op f.params f.result enums = none)
    {b : BytesPrimBinding} (hb : b ∈ resolveBytesPrimBindings src P sched fns enums)
    (name : b.fnName = f.name) : b.op ≠ op := by
  intro eq
  obtain ⟨g, hg, body⟩ := resolved_has_body hb
  rw [name, found] at hg
  cases hg
  simp [eq, unsupported] at body

/-- Even if the op is present in a candidate binding list, an unsupported typed signature
retains the source expression with the ordinary recursive rewrites of its callees. -/
theorem lower_keeps_unsupported_source {bindings : List BytesPrimBinding} {inlineOps : Bool}
    {f : Lower.Fn} {enums : List Aiur.Generic.EnumDecl} {op : BytesPrimOp}
    (tag : ∀ b, bindings.find? (·.fnName == f.name) = some b → b.op = op)
    (unsupported : bytesPrimOpBody op f.params f.result enums = none) :
    lowerBytesPrimFn bindings inlineOps f enums =
      { f with body := lowerBytesPrimExpr bindings inlineOps f.body } := by
  unfold lowerBytesPrimFn
  cases hb : bindings.find? (·.fnName == f.name) with
  | none => rfl
  | some b => simp [tag b hb, unsupported]

/-- The two Lean bodies selected by the fallback guard, with the suffix expected by the parser. -/
def digestSourcePayload (op : BytesPrimOp) (d : DigestWords) (tail : ByteList) : Option (ByteList × ByteList) :=
  match op with
  | .digestToStream => some (digestWordsToByteList d, .nil)
  | .prependDigest => some (prependDigestWords d tail, tail)
  | _ => none

theorem parse_payload_of_accepts {src : Src.Program} {fd : Fir.Fun} {op : BytesPrimOp}
    {f : Lower.Fn} {enums : List Aiur.Generic.EnumDecl}
    (h : acceptsDigestSource src fd op f enums = true) {d : DigestWords}
    (hd : DigestWordsOk d) (tail : ByteList) :
    ∃ encoded suffix, digestSourcePayload op d tail = some (encoded, suffix) ∧
      byteListLen encoded = byteListLen suffix + 32 ∧
      parseAddrWords encoded = { ok := true, addr := d, rest := suffix } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, pin⟩ := source_and_pin_of_accepts h
  rcases pin with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨_, _, rfl, rfl, parseAddrWords_prependDigestWords hd .nil⟩
  · exact ⟨_, _, rfl, rfl, parseAddrWords_prependDigestWords hd tail⟩

/-- info: 'IxCC.AiurBackend.BytesPrimLink.source_and_pin_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms source_and_pin_of_accepts
/-- info: 'IxCC.AiurBackend.BytesPrimLink.lower_keeps_unsupported_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lower_keeps_unsupported_source
/-- info: 'IxCC.AiurBackend.BytesPrimLink.parse_payload_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parse_payload_of_accepts

/-- info: 'IxCC.AiurBackend.BytesPrimLink.unsupported_is_not_resolved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unsupported_is_not_resolved

end IxCC.AiurBackend.BytesPrimLink
