import IxCCAiur.IxVM.WireLift
import IxCK.Ixon.Verify.NonrecursiveConstant
import IxCK.Kernel.Audit.Axioms

/-! # Bounds and byte fidelity of mutual projection indices

The wire writer uses at most four payload bytes for an index. Parsed
mutual blocks have a 32-bit member count, so this covers every index
from which the reader can actually synthesize a projection.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ProjectionIndex

open Wire IxonWire WireLift
open Ixon.Verify.Codec Ixon.Verify.Codec.NonrecursiveConstant Ixon.Verify.Codec.ConstantTables

private theorem parsedLength {fuel n mode : Nat} {acc : WConstRefs}
    {s : ByteList} {res : ParseWMutConsts}
    (read : parseWMutConstsAux fuel acc mode n s = res) (ok : res.ok = true) :
    res.vals.length = n := by
  induction n generalizing mode acc s res with
  | zero => cases read; rfl
  | succ n ih =>
    rw [parseWMutConstsAux] at read
    dsimp only at read
    repeat' split at read
    all_goals
      cases read
      try cases ok
    all_goals
      simp only [List.length_cons, Nat.succ.injEq]
      apply ih rfl
      assumption

private theorem countBound {fuel : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWConstInfo} {ms : List WMutConst}
    (bytes : ByteListOk s) (read : parseWConstInfo fuel acc s = res)
    (ok : res.ok = true) (info : res.val = .muts ms) : ms.length < 4294967296 := by
  unfold parseWConstInfo at read
  dsimp only at read
  split at read
  · cases read; cases ok
  rename_i valid
  have bound := (parseTagN4_reads bytes rfl (Bool.and_eq_true_iff.mp valid).1).2.1
  split at read
  · split at read
    · rename_i success
      cases read
      cases info
      exact (parsedLength (fuel := fuel) (mode := 0) (n := (parseTagN4 s).lo32)
        (acc := acc) (s := (parseTagN4 s).rest) rfl success).symm ▸ bound
    · cases read; cases ok
  · unfold parseWConstFlag13 at read
    dsimp only at read
    repeat' split at read
    all_goals cases read; first | cases ok; cases info | cases info
  · cases read; cases ok

theorem memberIndex_lt {s : ByteList} {pc : ParsedWConst}
    {ms : List WMutConst} {m : WMutConst} {i : Nat} (bytes : ByteListOk s)
    (read : parseWConstantWithRefs s = some pc) (info : pc.c.info = .muts ms)
    (slot : ms[i]? = some m) : i < 4294967296 := by
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  apply Nat.lt_trans lt
  unfold parseWConstantWithRefs at read
  dsimp only at read
  split at read
  · cases read
  rename_i success
  repeat' split at read
  all_goals
    cases read <;> exact countBound bytes rfl success info

private theorem parsedRefsLength {n : Nat} {s : ByteList} {res : ParseAddrWordsList}
    (read : parseAddrWordsList n s = res) (ok : res.ok = true) :
    res.vals.length = n := by
  induction n generalizing s res with
  | zero => cases read; rfl
  | succ n ih =>
    rw [parseAddrWordsList] at read
    dsimp only at read
    split at read
    · cases read; cases ok
    split at read
    · rename_i success
      cases read
      exact congrArg Nat.succ (ih rfl success)
    · cases read; cases ok

/-- The reference count is a small TagN. Every referenced slot therefore
fits the sixteen base-four digits of the lookup trie. -/
theorem referenceIndex_lt {s : ByteList} {pc : ParsedWConst} {i : Nat} {a : DigestWords}
    (bytes : ByteListOk s) (read : parseWConstantWithRefs s = some pc)
    (slot : pc.c.refs[i]? = some a) : i < 4 ^ 16 := by
  apply Nat.lt_trans (List.getElem?_eq_some_iff.mp slot).choose
  unfold parseWConstantWithRefs at read
  dsimp only at read
  split at read
  · cases read
  rename_i info
  obtain ⟨_, _, infoRest, _⟩ := parseWConstInfo_reads bytes rfl info
  split at read
  · cases read
  rename_i shareCount
  have shareRest := (parseTagN0Small_reads infoRest rfl shareCount).2.1
  split at read
  · cases read
  rename_i sharing
  obtain ⟨_, _, sharingRest, _⟩ := parseWExprListFuel_reads _ _ shareRest rfl sharing
  split at read
  · cases read
  rename_i count
  have bound := (parseTagN0Small_reads sharingRest rfl count).1
  split at read
  · cases read
  rename_i refs
  have len := parsedRefsLength rfl refs
  repeat' split at read
  all_goals cases read <;> exact len.symm ▸ bound

private theorem projectionBound {fuel : Nat} {acc : WConstRefs} {s : ByteList}
    {res : ParseWConstInfo} {i : Nat} {a : DigestWords}
    (bytes : ByteListOk s) (read : parseWConstInfo fuel acc s = res)
    (ok : res.ok = true) (info : res.val = .dPrj i a) : i < 4294967296 := by
  unfold parseWConstInfo at read
  dsimp only at read
  split at read
  · cases read; cases ok
  rename_i valid
  have rest := (parseTagN4_reads bytes rfl (Bool.and_eq_true_iff.mp valid).1).2.2.2.1
  split at read
  · split at read <;> cases read <;> cases info
  · unfold parseWConstFlag13 at read
    dsimp only at read
    repeat' split at read
    all_goals cases read <;> cases info
    exact (parseTagN0Small_reads rest rfl (by assumption)).1
  · cases read; cases ok

theorem projectionIndex_lt {s : ByteList} {pc : ParsedWConst}
    {i : Nat} {a : DigestWords} (bytes : ByteListOk s)
    (read : parseWConstantWithRefs s = some pc) (info : pc.c.info = .dPrj i a) :
    i < 4294967296 := by
  unfold parseWConstantWithRefs at read
  dsimp only at read
  split at read
  · cases read
  rename_i success
  repeat' split at read
  all_goals cases read <;> exact projectionBound bytes rfl success info

private theorem byteCons (n : Nat) (s : ByteList) :
    byteArrayOfByteList (.cons n s) = [UInt8.ofNat n].toByteArray ++ byteArrayOfByteList s := by
  rw [← byteArrayOfByteList_singleton, ← byteArrayOfByteList_append]
  rfl

private theorem trimmed (n : Nat) (v : UInt64) (rest : ByteList) :
    byteArrayOfByteList (prependTrimmedLE n v.toNat rest) =
      trimmedBytes v n ++ byteArrayOfByteList rest := by
  induction n generalizing v with
  | zero => simp [prependTrimmedLE, trimmedBytes]
  | succ n ih =>
    have byte : UInt8.ofNat (splitByte256 v.toNat).r = v.toUInt8 := by
      apply UInt8.toNat_inj.mp
      change (UInt8.ofNat (v.toNat % 256)).toNat = _
      rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, Nat.mod_mod]
    have next : (splitByte256 v.toNat).q = (v >>> 8).toNat := by
      change v.toNat / 256 = _
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    rw [prependTrimmedLE, byteCons, byte, next, ih, trimmedBytes, ByteArray.append_assoc]

private theorem trimmedNat (n v : Nat) (small : v < 4294967296) (rest : ByteList) :
    byteArrayOfByteList (prependTrimmedLE n v rest) =
      trimmedBytes v.toUInt64 n ++ byteArrayOfByteList rest := by
  have l : v.toUInt64.toNat = v := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simpa only [l] using trimmed n v.toUInt64 rest

private theorem blt_lt (x n : Nat) :
    Nat.blt x n = decide (x < n) := by
  unfold Nat.blt
  by_cases h : x < n
  · rw [Nat.ble_eq_true_of_le h, decide_eq_true h]
  · rw [decide_eq_false h]
    exact Bool.eq_false_iff.mpr (fun bad => h (Nat.le_of_ble_eq_true bad))

private theorem header (n : Nat) :
    UInt8.ofNat (tagNHdr 0 256 n) = Ixon.tagNHeader 0 0 n := by
  apply UInt8.toNat_inj.mp
  change (UInt8.ofNat ((0 * 256 + n) % 256)).toNat = (UInt8.ofNat (0 * 256 + n)).toNat
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod]

theorem prependTagN0_bytes (i : UInt64) (small : i.toNat < 4294967296) (rest : ByteList) :
    byteArrayOfByteList (prependTagN0 i.toNat rest) =
      tag0Bytes i ++ byteArrayOfByteList rest := by
  have r1 : Ixon.tagNEnd1 0 = 128 := rfl
  have r2 : Ixon.tagNEnd2 0 = 16512 := rfl
  have r3 : Ixon.tagNEnd3 0 = 82048 := rfl
  have r4 : Ixon.tagNEnd4 0 = 16859264 := rfl
  have lt : i.toNat < Ixon.tagNEnd5 0 := Nat.lt_trans small (by decide)
  simp only [tag0Bytes, tagNBytes, prependTagN0, prependTagNSmall, blt_lt, r1, r2, r3, r4, lt,
    ↓reduceIte]
  split
  · rename_i h
    rw [ite_eq_left (of_decide_eq_true h), byteCons, header]
  · rename_i h
    rw [ite_eq_right (of_decide_eq_false h)]
    split
    · rename_i h
      rw [ite_eq_left (of_decide_eq_true h), byteCons, header, byteCons, ByteArray.append_assoc]
      rfl
    · rename_i h
      rw [ite_eq_right (of_decide_eq_false h)]
      split
      · rename_i h
        rw [ite_eq_left (of_decide_eq_true h), byteCons, header, trimmedNat _ _ (by omega), ByteArray.append_assoc]
      · rename_i h
        rw [ite_eq_right (of_decide_eq_false h)]
        split
        · rename_i h
          rw [ite_eq_left (of_decide_eq_true h), byteCons, header, trimmedNat _ _ (by omega), ByteArray.append_assoc]
        · rename_i h
          rw [ite_eq_right (of_decide_eq_false h), byteCons, header, trimmedNat _ _ (by omega), ByteArray.append_assoc]

def record (i : UInt64) (a : _root_.Address) : Ixon.Constant :=
  ⟨.dPrj ⟨i, a⟩, #[], #[], #[], #[]⟩

private theorem recordWF (i : UInt64) {a : _root_.Address}
    (width : a.hash.size = 32) : NonrecursiveConstantWireWF (record i a) :=
  ⟨.dPrj width, by change 0 < UInt64.size; decide, by simp [record],
    by change 0 < UInt64.size; decide, by simp [record],
    by change 0 < UInt64.size; decide, by simp [record], Ixon.bindersWireWF_empty⟩

theorem record_exact (i : UInt64) {a : _root_.Address} (width : a.hash.size = 32) :
    Ixon.deConstantExact (Ixon.serConstant (record i a)) = .ok (record i a) := by
  unfold Ixon.deConstantExact Ixon.serConstant
  rw [(putConstant_writes_nonrecursive _ (recordWF i width)).runPut]
  exact (getConstant_reads_nonrecursive _ (recordWF i width)).runGetExact

theorem record_bytes {i : UInt64} {a : _root_.Address}
    (small : i.toNat < 4294967296) (width : a.hash.size = 32) :
    byteArrayOfByteList (serWProjConstant 7 i.toNat none (digestWordsOfAddress a)) =
      Ixon.serConstant (record i a) := by
  let d := digestWordsOfAddress a
  let tail : ByteList := .cons 0 (.cons 0 (.cons 0 (.cons 0 .nil)))
  change byteArrayOfByteList (.cons 215 (prependTagN0 i.toNat (prependDigestWords d tail))) =
    _root_.Ixon.runPut (Ixon.putConstant (record i a))
  rw [byteCons, prependTagN0_bytes i small, (putConstant_writes_nonrecursive _ (recordWF i width)).runPut]
  have split : prependDigestWords d tail = byteListAppend (digestWordsToByteList d) tail := rfl
  have address : byteArrayOfByteList (digestWordsToByteList d) = a.hash :=
    congrArg _root_.Address.hash (addressOfDigestWords_ofAddress width)
  rw [split, byteArrayOfByteList_append, address]
  simp only [nonrecursiveConstantBytes, nonrecursiveInfoBytes, definitionProjBytes, bindersBytes,
    record, listBytes, ByteArray.append_empty, ByteArray.append_assoc]
  rfl

theorem actual_bytes {idx : Nat} {blk : DigestWords}
    (small : idx < 4294967296) (ok : DigestWordsOk blk) :
    byteArrayOfByteList (serWProjConstant 7 idx none blk) =
      Ixon.serConstant (record idx.toUInt64 (addressOfDigestWords blk)) := by
  have eq : idx.toUInt64.toNat = idx := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have bytes := record_bytes (i := idx.toUInt64) (by omega) (addressOfDigestWords_size blk)
  rwa [eq, digestWordsOfAddress_ofDigestWords ok] at bytes

/-- An actual encoded member agrees with a caller's IxCK projection only
at the same address and index. The caller's UInt64 has no size premise. -/
theorem actual_eq {idx : Nat} {blk : DigestWords} {i : UInt64} {a : _root_.Address}
    (small : idx < 4294967296) (ok : DigestWordsOk blk) (width : a.hash.size = 32)
    (equal : byteArrayOfByteList (serWProjConstant 7 idx none blk) =
      Ixon.serConstant (record i a)) :
    idx = i.toNat ∧ blk = digestWordsOfAddress a := by
  rw [actual_bytes small ok] at equal
  have same := congrArg Ixon.deConstantExact equal
  rw [record_exact _ (addressOfDigestWords_size _), record_exact _ width] at same
  have fields := Except.ok.inj same
  simp only [record, Ixon.Constant.mk.injEq, Ixon.ConstantInfo.dPrj.injEq,
    Ixon.DefinitionProj.mk.injEq, and_true] at fields
  obtain ⟨rfl, rfl⟩ := fields
  rw [digestWordsOfAddress_ofDigestWords ok, Nat.toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, rfl⟩

theorem serWProjConstant7_inj {j i : Nat} {b a : DigestWords}
    (hj : j < 4294967296) (hi : i < 4294967296) (hb : DigestWordsOk b) (ha : DigestWordsOk a)
    (equal : serWProjConstant 7 j none b = serWProjConstant 7 i none a) :
    j = i ∧ b = a := by
  have eq := actual_eq hj hb (addressOfDigestWords_size a)
    ((congrArg byteArrayOfByteList equal).trans (actual_bytes hi ha))
  rwa [digestWordsOfAddress_ofDigestWords ha, Nat.toUInt64, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)] at eq

end IxCCAiur.IxVM.ProjectionIndex

#guard_kernel_axioms IxCCAiur.IxVM.ProjectionIndex.memberIndex_lt
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ProjectionIndex.serWProjConstant7_inj
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ProjectionIndex.referenceIndex_lt
  [propext, Classical.choice, Quot.sound]
