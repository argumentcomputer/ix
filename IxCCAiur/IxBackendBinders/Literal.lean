import IxCCAiur.IxVM.ProjectionIndex
import Ix.IxVM_A.Consistency.ReadsKeys

/-! # Literal blobs in two representations

The native reader folds bytes in base 256. The compiled reader packs
eight bytes at a time, split into chunks of four, three and one byte.
-/

set_option autoImplicit false

namespace Ix.Cert.BackendAgreement.Literal

open Ix.Kernel Ix.Kernel.Reader IxVM.Consistency
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify

private def digits : ByteList → Nat
  | .nil => 0
  | .cons b rest => b + 256 * digits rest

private theorem digits_list (xs : List UInt8) :
    digits (byteListOfUInt8List xs) = xs.foldr (fun b n => b.toNat + 256*n) 0 := by
  induction xs <;> simp_all [byteListOfUInt8List, digits]

private theorem digits_natural (bytes : ByteArray) :
    digits (byteListOfByteArray bytes) = natural bytes := by
  rw [natural, naturalOfList_eq]
  exact digits_list _

private theorem chunk4 (s : ByteList) :
    digits s = (takeNatChunk4 s).val + 4294967296 * digits (takeNatChunk4 s).rest := by
  match s with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil)) |
    .cons _ (.cons _ (.cons _ (.cons _ _))) =>
    simp only [digits, takeNatChunk4, Nat.add_eq, Nat.mul_eq] <;>
    omega

private theorem chunk3 (s : ByteList) :
    digits s = (takeNatChunk3 s).val + 16777216 * digits (takeNatChunk3 s).rest := by
  match s with
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ _)) =>
    simp only [digits, takeNatChunk3, Nat.add_eq, Nat.mul_eq] <;>
    omega

private theorem decode_digits {fuel : Nat} {first : Bool} {bs : ByteList} {n : Nat}
    (ok : decodeNatBlobResFuel fuel first bs = .ok n) : n = digits bs := by
  induction fuel generalizing first bs n with
  | zero => cases ok
  | succ fuel ih =>
    have lo := chunk4 bs
    rw [decodeNatBlobResFuel] at ok
    dsimp only at ok
    split at ok
    · contradiction
    split at ok
    · rename_i empty
      rw [empty, digits] at lo
      split at ok
      · contradiction
      · cases ok; omega
    rename_i b rest eq
    have mid := chunk3 (takeNatChunk4 bs).rest
    split at ok
    · rename_i empty
      rw [empty, digits] at mid
      split at ok
      · contradiction
      · cases ok
        simp only [Nat.add_eq, Nat.mul_eq]
        omega
    rename_i b7 rest7 eq7
    rw [eq7, digits] at mid
    cases rest7 with
    | nil =>
      rw [digits] at mid
      dsimp only at ok
      split at ok
      · contradiction
      · cases ok
        simp only [Nat.add_eq, Nat.mul_eq]
        omega
    | cons =>
      dsimp only at ok
      split at ok
      · contradiction
      rename_i tail
      have hi := ih tail
      cases ok
      simp only [Nat.add_eq, Nat.mul_eq]
      omega

theorem nat_value {bytes : ByteArray} {n : Nat}
    (ok : canonicalNatBlobRes (byteListOfByteArray bytes) = .ok n) : n = natural bytes :=
  (decode_digits ok).trans (digits_natural _)

open private IxCCAiur.IxVM.IxonWire.validateUtf8ByteList_sound from IxCCAiur.IxVM.IxonWire

theorem string_value {bytes : ByteArray} {s : String}
    (ok : decodeStringBlob? (byteListOfByteArray bytes) = some s) :
    String.fromUTF8? bytes = some s := by
  unfold decodeStringBlob? at ok
  split at ok
  · contradiction
  rename_i valid
  cases ok
  conv => lhs; rw [← byteArrayOfByteList_ofByteArray bytes]
  unfold String.fromUTF8?
  exact dite_eq_left (IxCCAiur.IxVM.IxonWire.validateUtf8ByteList_sound valid)

private theorem split_eq {i j : Nat} (q : (splitQuad i).q = (splitQuad j).q)
    (r : (splitQuad i).r = (splitQuad j).r) : i = j := by
  have a := Nat.eq_of_beq_eq_true (splitQuad_complete i)
  have b := Nat.eq_of_beq_eq_true (splitQuad_complete j)
  rw [q, r] at a
  exact a.symm.trans b

private theorem insert (fuel : Nat) (t : IdxDigestTree) (i : Nat) (u : Digest4)
    (bound : i < 4 ^ fuel) :
    idxDigestBlockLookup (idxDigestBlockInsertFuel (fuel + 1) t i u) i = u := by
  induction fuel generalizing t i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    cases t <;> rfl
  | succ fuel ih =>
    cases i with
    | zero => cases t <;> rfl
    | succ i =>
      have smaller : (splitQuad i).q < 4 ^ fuel := by
        change i / 4 < 4 ^ fuel
        rw [Nat.pow_succ] at bound
        omega
      cases t <;> cases digit : (splitQuad i).r <;>
        rw [idxDigestBlockInsertFuel] <;> simp only [idxDigestBlockLookup, digit] <;>
        exact ih _ _ smaller

private theorem insert_ne (fuel : Nat) (t : IdxDigestTree) (i j : Nat)
    (u : Digest4) (ne : i ≠ j) :
    idxDigestBlockLookup (idxDigestBlockInsertFuel fuel t i u) j = idxDigestBlockLookup t j := by
  induction fuel generalizing t i j with
  | zero => rfl
  | succ fuel ih =>
    cases i with
    | zero =>
      cases j with
      | zero => contradiction
      | succ j => cases t <;> cases digit : (splitQuad j).r <;>
          simp only [idxDigestBlockInsertFuel, idxDigestBlockLookup, digit]
    | succ i =>
      cases j with
      | zero => cases t <;> cases digit : (splitQuad i).r <;>
          simp only [idxDigestBlockInsertFuel, idxDigestBlockLookup, digit]
      | succ j =>
        have different : (splitQuad i).r = (splitQuad j).r → (splitQuad i).q ≠ (splitQuad j).q :=
          fun r q => ne (congrArg Nat.succ (split_eq q r))
        cases t <;> cases di : (splitQuad i).r <;> cases dj : (splitQuad j).r <;>
          simp only [idxDigestBlockInsertFuel, idxDigestBlockLookup, di, dj] <;>
          exact ih _ _ _ (different (by rw [di, dj]))



private theorem previous (i : Nat) :
    ∀ (q : Nat) (acc : IdxDigestTree) (refs : List DigestWords), i < q →
      idxDigestBlockLookup (buildIdxDigestTreeAux q acc refs) i = idxDigestBlockLookup acc i
  | _, _, [], _ => rfl
  | q, acc, [_], lt | q, acc, [_,_], lt | q, acc, [_,_,_], lt =>
    insert_ne 17 acc q i _ (by omega)
  | q, acc, _ :: _ :: _ :: _ :: rest, lt => by
    rw [buildIdxDigestTreeAux, previous i (q+1) _ rest (by omega)]
    exact insert_ne 17 acc q i _ (by omega)

private theorem quad (q : Nat) (r : Quad) :
    splitQuad (4*q + quadVal r) = ⟨q,r⟩ := by
  symm
  apply splitQuad_sound
  unfold splitQuadCheck
  dsimp only
  rw [show Nat.mul q 4 = 4*q by change q*4 = 4*q; omega]
  exact Nat.beq_refl _

private theorem index (q : Nat) (acc : IdxDigestTree) (refs : List DigestWords) (i : Nat)
    {a : DigestWords} (slot : refs[i]? = some a) (lt : 4*q+i < 4^16) :
    idxDigestLookup (buildIdxDigestTreeAux q acc refs) (4*q+i) = some a := by
  match refs, i with
  | [], _ => cases slot
  | [_], _+1 | [_,_], _+2 | [_,_,_], _+3 => simp at slot
  | [_], 0
  | [_,_], 0
  | [_,_,_], 0
  | _ :: _ :: _ :: _ :: _, 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at slot
    obtain rfl := slot
    have part : splitQuad (4*q+0) = ⟨q,.q0⟩ := quad q .q0
    rw [buildIdxDigestTreeAux, idxDigestLookup]
    simp only [part]
    try rw [previous q (q+1) _ _ (by omega)]
    rw [insert 16 _ _ _ (by omega)]
    rfl
  | [_,_], 1
  | [_,_,_], 1
  | _ :: _ :: _ :: _ :: _, 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at slot
    obtain rfl := slot
    have part : splitQuad (4*q+1) = ⟨q,.q1⟩ := quad q .q1
    rw [buildIdxDigestTreeAux, idxDigestLookup]
    simp only [part]
    try rw [previous q (q+1) _ _ (by omega)]
    rw [insert 16 _ _ _ (by omega)]
    rfl
  | [_,_,_], 2
  | _ :: _ :: _ :: _ :: _, 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at slot
    obtain rfl := slot
    have part : splitQuad (4*q+2) = ⟨q,.q2⟩ := quad q .q2
    rw [buildIdxDigestTreeAux, idxDigestLookup]
    simp only [part]
    try rw [previous q (q+1) _ _ (by omega)]
    rw [insert 16 _ _ _ (by omega)]
    rfl
  | _ :: _ :: _ :: _ :: _, 3 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at slot
    obtain rfl := slot
    have part : splitQuad (4*q+3) = ⟨q,.q3⟩ := quad q .q3
    rw [buildIdxDigestTreeAux, idxDigestLookup]
    simp only [part]
    try rw [previous q (q+1) _ _ (by omega)]
    rw [insert 16 _ _ _ (by omega)]
    rfl

  | _ :: _ :: _ :: _ :: rest, k+4 =>
    simp only [List.getElem?_cons_succ] at slot
    rw [buildIdxDigestTreeAux, show 4*q+(k+4) = 4*(q+1)+k by omega]
    exact index (q+1) _ rest k slot (by omega)

theorem digest_lookup {refs : List DigestWords} {i : Nat} {a : DigestWords}
    (slot : refs[i]? = some a) (lt : i < 4^16) :
    idxDigestLookup (buildIdxDigestTree refs) i = some a := by
  simpa only [buildIdxDigestTree, Nat.mul_zero, Nat.zero_add] using
    index 0 .empty refs i slot (by omega)

def Aligned (c : Ixon.Constant) (ctx : ConvCtx) (blob : _root_.Address → Option ByteArray) : Prop :=
  ∀ (i : UInt64) a host, c.refs[i.toNat]? = some a → blob a = some host →
    idxDigestLookup ctx.refsTree i.toNat = some (digestWordsOfAddress a) ∧
      ∀ bytes, blobTrieLookup ctx.blobs (digestWordsOfAddress a) = some bytes →
        bytes = byteListOfByteArray host

variable {c : Ixon.Constant} {ctx : ConvCtx}

variable {blob : _root_.Address → Option ByteArray} {t : RoleTable}
    {self : Nat → Option (ReadM (CName .anon))} {i : UInt64}

private theorem read_blob {bs : ByteArray}
    (h : (exprReader t blob c id self).ecx.blobAt i = .ok bs) :
    ∃ a, c.refs[i.toNat]? = some a ∧ blob a = some bs := by
  simp only [ECx.blobAt, exprReader, MemberReader.mk'_ecx_src, MemberReader.mk'_ecx_cx,
    readCtx_blob] at h
  split at h
  · rename_i a found
    split at h
    · cases h; exact ⟨a, found, by assumption⟩
    · cases h
  · cases h

theorem Aligned.nat {n : Nat} {x : Ix.Kernel.Expr .anon}
    (aligned : Aligned c ctx blob)
    (native : (exprReader t blob c id self).ecx.natAt i = .ok n)
    (compiled : convNatLit? ctx i.toNat = some x) : x = .lit (.natVal n) := by
  unfold ECx.natAt at native
  cases got : (exprReader t blob c id self).ecx.blobAt i with
  | error => rw [got] at native; cases native
  | ok bytes =>
    rw [got] at native
    simp only [bind, Except.bind] at native
    split at native
    · cases native
      obtain ⟨a, member, held⟩ := read_blob got
      obtain ⟨key, same⟩ := aligned i a bytes member held
      simp only [convNatLit?, key] at compiled
      split at compiled
      · contradiction
      rename_i raw loaded
      rw [same raw loaded] at compiled
      split at compiled
      · rename_i result
        cases compiled
        rw [nat_value result]
      · contradiction
    · cases native

theorem Aligned.str {s : String} {x : Ix.Kernel.Expr .anon} {bytes : ByteArray}
    (aligned : Aligned c ctx blob)
    (native : (exprReader t blob c id self).ecx.blobAt i = .ok bytes)
    (decode : String.fromUTF8? bytes = some s)
    (compiled : convStrLit? ctx i.toNat = some x) : x = .lit (.strVal s) := by
  obtain ⟨a, member, held⟩ := read_blob native
  obtain ⟨key, same⟩ := aligned i a bytes member held
  simp only [convStrLit?, key] at compiled
  split at compiled
  · contradiction
  rename_i raw loaded
  rw [same raw loaded] at compiled
  split at compiled
  · rename_i result
    cases compiled
    rw [Option.some.inj ((string_value result).symm.trans decode)]
  · contradiction

end Ix.Cert.BackendAgreement.Literal
