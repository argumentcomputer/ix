import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCCAiur.IxVM.ProjectionIndex
import Ix.IxVM_A.Consistency.ReadsKeys
import IxCK.Kernel.Audit.Axioms

/-! # The address of each recursive reference

The source member index is physical. Its digest uses the corresponding
projection tag and the hash of the block that owns the expression.
-/

set_option autoImplicit false


namespace Ix.Cert.BackendAgreement.SelfKeys

open Ix.Kernel Ix.Kernel.Reader IxVM.Consistency
open IxCCAiur.IxVM Wire IxonWire WireLift ClaimVerify
open Ixon.Verify.Codec Ixon.Verify.Codec.NonrecursiveConstant Ixon.Verify.Codec.ConstantTables
open private IxCCAiur.IxVM.ProjectionIndex.byteCons from IxCCAiur.IxVM.ProjectionIndex

variable {owner : _root_.Address} {t : RoleTable} {rt : WRoleTable}

private theorem memberWF (m : Ixon.MutConst) (i : Nat) (width : owner.hash.size = 32) :
    NonrecursiveConstantWireWF (IxVM.Consistency.memberProjection owner i m) := by
  refine ⟨?_, by change 0 < UInt64.size; decide, by simp [IxVM.Consistency.memberProjection],
    by change 0 < UInt64.size; decide, by simp [IxVM.Consistency.memberProjection],
    by change 0 < UInt64.size; decide, by simp [IxVM.Consistency.memberProjection], Ixon.bindersWireWF_empty⟩
  cases m with
  | defn => exact .dPrj width
  | indc => exact .iPrj width
  | recr => exact .rPrj width

private def tag : Ixon.MutConst → Nat
  | .defn _ => 7
  | .indc _ => 6
  | .recr _ => 5

private theorem projection_bytes (m : Ixon.MutConst) (i : Nat) (small : i < 4^16)
    (width : owner.hash.size = 32) :
    byteArrayOfByteList (serWProjConstant (tag m) i none (digestWordsOfAddress owner)) =
      Ixon.serConstant (IxVM.Consistency.memberProjection owner i m) := by
  let d := digestWordsOfAddress owner
  let tail : ByteList := .cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))
  have idx : i.toUInt64.toNat = i := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have pre := ProjectionIndex.prependTagN0_bytes i.toUInt64 (by omega) (prependDigestWords d tail)
  rw [idx] at pre
  have split : prependDigestWords d tail = byteListAppend (digestWordsToByteList d) tail := rfl
  have address : byteArrayOfByteList (digestWordsToByteList d) = owner.hash :=
    congrArg _root_.Address.hash (addressOfDigestWords_ofAddress width)
  have ser : serWProjConstant (tag m) i none d =
      .cons (208 + tag m) (prependTagN0 i (prependDigestWords d tail)) := by cases m <;> rfl
  unfold Ixon.serConstant
  rw [ser, IxCCAiur.IxVM.ProjectionIndex.byteCons, pre, split, byteArrayOfByteList_append, address,
    (putConstant_writes_nonrecursive _ (memberWF m i width)).runPut]
  cases m <;> simp only [nonrecursiveConstantBytes, nonrecursiveInfoBytes, definitionProjBytes,
    inductiveProjBytes, recursorProjBytes, bindersBytes, IxVM.Consistency.memberProjection, listBytes,
    ByteArray.append_empty, ByteArray.append_assoc] <;> rfl

theorem member_address (m : Ixon.MutConst) (i : Nat) (small : i < 4^16)
    (width : owner.hash.size = 32) :
    mutMemberProjAddr blake3PureWords (digestWordsOfAddress owner) i (ofIxonMutConst m) =
      digestWordsOfAddress (memberAddr owner i m) := by
  have h (hash : ByteList → DigestWords) :
      mutMemberProjAddr hash (digestWordsOfAddress owner) i (ofIxonMutConst m) =
        hash (serWProjConstant (tag m) i none (digestWordsOfAddress owner)) := by
    cases m <;> rfl
  exact (h blake3PureWords).trans
    ((PartitionGlue.blake3PureWords_eq_digestWordsOfAddress _).trans
      (congrArg digestWordsOfAddress (congrArg _root_.Address.blake3Pure
        (projection_bytes m i small width))))

private def addresses (blk : DigestWords) (start : Nat) : List WMutConst → List DigestWords
  | [] => []
  | m :: rest => mutMemberProjAddr blake3PureWords blk start m :: addresses blk (start+1) rest

private theorem addresses_get {m : WMutConst} {i} {ms : List WMutConst}
    (blk : DigestWords) (start : Nat) (slot : ms[i]? = some m) :
    (addresses blk start ms)[i]? = some (mutMemberProjAddr blake3PureWords blk (start+i) m) := by
  induction ms generalizing i start with
  | nil => cases slot
  | cons a xs ih =>
    cases i with
    | zero => cases Option.some.inj slot; rfl
    | succ i =>
      rw [addresses, List.getElem?_cons_succ, show start + (i+1) = start+1+i by omega]
      exact ih _ slot

private theorem address_keys (rt : WRoleTable) (blk : DigestWords) (start : Nat) (ms : List WMutConst) :
    mutRecurKeys rt blake3PureWords blk start ms = (addresses blk start ms).map (keyOfAddr rt) := by
  induction ms generalizing start with
  | nil => rfl
  | cons m ms ih => rw [mutRecurKeys, addresses, List.map_cons, ih]

private theorem key_tree (rt : WRoleTable) (q : Nat) (t : IdxKeyTree) :
    ∀ xs, buildIdxKeyTreeAux q t (xs.map (keyOfAddr rt)) = buildRefKeysTreeAux rt q t xs
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | [_,_,_] => rfl
  | a :: b :: c :: d :: rest => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, buildIdxKeyTreeAux,
      buildRefKeysTreeAux]
    exact key_tree rt _ _ rest

def Corresponds (ctx : ConvCtx) (self : Nat → Option (ReadM (CName .anon))) : Prop :=
  ∀ i k, self i = some (.ok k) → idxKeyLookup ctx.recurKeysTree i = some k

theorem singleton {a : _root_.Address} {ctx : ConvCtx}
    (tree : ctx.recurKeysTree = idxKeyInsert .empty 0 (keyOfAddr rt (digestWordsOfAddress a)))
    (key : keyOfAddr rt (digestWordsOfAddress a) = keyOf t a) :
    Corresponds ctx (soloSelf t a) := by
  intro i k ok
  unfold soloSelf at ok
  split at ok
  · rename_i same
    cases eq_of_beq same
    cases ok
    rw [tree, key]
    rfl
  · contradiction

theorem member {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    {s : ByteList} {pc : ParsedWConst} {ctx : ConvCtx}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (projected : ofIxonConstant c = pc.c) (info : c.info = .muts ms)
    (width : owner.hash.size = 32)
    (tree : ctx.recurKeysTree = buildIdxKeyTree (mutRecurKeys rt blake3PureWords
      (digestWordsOfAddress owner) 0 (ms.toList.map ofIxonMutConst)))
    (keys : ∀ x : _root_.Address, x.hash.size = 32 →
      keyOfAddr rt (digestWordsOfAddress x) = keyOf t x) :
    Corresponds ctx (blockSelf t owner ms) := by
  intro i k ok
  unfold blockSelf at ok
  cases found : ms[i]? with
  | none => rw [found] at ok; cases ok
  | some m =>
    rw [found] at ok
    cases ok
    have slot : (ms.toList.map ofIxonMutConst)[i]? = some (ofIxonMutConst m) := by
      simp only [List.getElem?_map, Array.getElem?_toList, found, Option.map_some]
    have shape : pc.c.info = .muts (ms.toList.map ofIxonMutConst) := by
      rw [← projected]
      simp only [ofIxonConstant, info, ofIxonConstInfo]
    have small := ProjectionIndex.memberIndex_lt bytes read shape slot
    have addr := addresses_get (digestWordsOfAddress owner) 0 slot
    rw [Nat.zero_add] at addr
    rw [tree, address_keys, buildIdxKeyTree, key_tree]
    have get := AxiomsTreeSemantics.idxKeyLookup_buildRefKeysTree rt addr small
    rw [member_address _ _ small width, keys (memberAddr owner i m) (Blake3.Pure.hash _).property] at get
    exact get

end Ix.Cert.BackendAgreement.SelfKeys
