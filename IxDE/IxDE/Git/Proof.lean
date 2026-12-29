import IxDE.Git.Plumbing
import IxDE.Git.B2M16Stream
import IxDE.Git.ObjectStore
import IxDE.Git.OrphanRefs
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDE.Git.Proof` — Kernel-Checked Soundness Theorems & Hygiene Fences for Pure Lean `IxDE.Git`

Proves all required pure theorems strictly under standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `admit`, 0 custom `axiom`,
0 `native_decide`, 0 `bv_decide`, 0 `partial`, 0 `unsafe`, ZERO JSON):
1. `ixPtrV10_base_size_152` — exact `152 B` wire size when `fetchHints = []`
2. `ixPtrV10_decode_encode` — full encode/decode roundtrip for any valid `IxPtrV10`
3. `ixPtrV10_rejects_dev_version` & `ixPtrV10_rejects_nonzero_reserved`
4. `shouldInlineObject_ceiling_600KiB`
5. `shouldInlineObject_buildCache_never_inline` & `shouldInlineObject_heavyBlob_never_inline`
6. `shouldInlineObject_none_rejects_proofs`
7. `shouldInlineObject_anchored_milestone_requires_certiwhir` &
   `shouldInlineObject_all_milestone_requires_certiwhir` (+ universal `P2-12` theorem)
8. `validateRefName_rejects_nul`, `validateRefName_rejects_dotdot`, `validateRefName_rejects_lock`
9. `b2m16_outboard_rejects_tampered_addr` & `b2m16_stream_rejects_bad_size`
10. `#guard_module_axioms_under IxDE.Git` + `#guard_msgs in #print axioms` + Zero-JSON import fence!
-/

set_option autoImplicit false

namespace IxDE.Git.Proof

open Ix
open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.Git

/-! ## 1. Helper Lemmas on Wire Encoding Lengths & Roundtrips -/

private theorem encAddr64_length (a : Address) : (encAddr64 a).length = 64 := by
  unfold encAddr64
  dsimp only
  split
  · rename_i h
    exact beq_iff_eq.mp h
  · rw [List.length_take, List.length_append, List.length_replicate]
    omega

private theorem encU64LE_length (w : UInt64) : (encU64LE w).length = 8 := rfl

private theorem encGitU32LE_length (w : UInt32) : (encGitU32LE w).length = 4 := rfl

private theorem decGitStr_encGitStr (s : String) (hs : s.toUTF8.size < UInt32.size)
    (rest : List UInt8) :
    decGitStr (encGitStr s ++ rest) = some (s, rest) := by
  unfold encGitStr decGitStr
  rw [List.append_assoc]
  have hlen : s.toUTF8.data.toList.length = s.toUTF8.size := Array.length_toList
  rw [decGitLen_encGitLen (by omega)]
  dsimp only
  rw [takeBytesAux_exact]
  dsimp only
  have hba : ByteArray.mk s.toUTF8.data.toList.toArray = s.toUTF8 := by
    cases h : s.toUTF8 with
    | mk arr => simp
  rw [hba]
  have hutf8 : String.fromUTF8? s.toUTF8 = some s := by
    simp [String.fromUTF8?, String.toUTF8, String.fromUTF8, s.isValidUTF8]
  rw [hutf8]

private theorem decListN_encGitList_go (xs : List String)
    (hxs : ∀ s ∈ xs, s.toUTF8.size < UInt32.size) (rest : List UInt8) (acc : List String) :
    decListN decGitStr xs.length (encGitList.go encGitStr xs ++ rest) acc =
      some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [encGitList.go, decListN]
  | cons s tl ih =>
    simp only [List.length_cons, encGitList.go, List.append_assoc, decListN]
    have hs : s.toUTF8.size < UInt32.size := hxs s (List.mem_cons_self ..)
    rw [decGitStr_encGitStr s hs]
    dsimp only
    rw [ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (s :: acc)]
    simp [List.append_assoc]

private theorem decGitList_encGitList_str (xs : List String)
    (hLen : xs.length < UInt32.size)
    (hxs : ∀ s ∈ xs, s.toUTF8.size < UInt32.size) (rest : List UInt8) :
    decGitList decGitStr (encGitList encGitStr xs ++ rest) = some (xs, rest) := by
  unfold encGitList decGitList
  rw [List.append_assoc, decGitLen_encGitLen hLen]
  dsimp only
  simpa using decListN_encGitList_go xs hxs rest []

private theorem encGitList_length_ge_4 {α : Type} (f : α → List UInt8) (xs : List α) :
    4 ≤ (encGitList f xs).length := by
  unfold encGitList
  simp [encGitLen, encGitU32LE]

private theorem encodeRawBytes_length_ge_152 (p : IxPtrV10) :
    IXPT_V10_BASE_LEN ≤ p.encodeRawBytes.length := by
  unfold IxPtrV10.encodeRawBytes IXPT_V10_BASE_LEN
  have h1 := encAddr64_length p.b2m16Root
  have h2 := encAddr64_length p.outboardAddr
  have h3 := encU64LE_length p.byteLen
  have h4 := encGitU32LE_length p.chunkSize
  have h5 := encGitList_length_ge_4 encGitStr p.fetchHints
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem validateProduction_ok_eq {v : IxVersion}
    (h : (IxVersion.validateProduction v).isOk = true) :
    IxVersion.validateProduction v = .ok v := by
  unfold IxVersion.validateProduction at h ⊢
  split at h
  · simp [Except.isOk, Except.toBool] at h
  · split at h
    · simp [Except.isOk, Except.toBool] at h
    · split at h
      · simp [Except.isOk, Except.toBool] at h
      · simp_all

/-! ## 2. `IxPtrV10` Exact `152 B`, Roundtrip, & Fail-Closed Theorems -/

/-- **Theorem 1 (`ixPtrV10_base_size_152`):**
    Any `IxPtrV10` record with `fetchHints = []` encodes to EXACTLY `152` bytes
    (both raw byte list and `encode` `ByteArray`). -/
theorem ixPtrV10_base_size_152 (p : IxPtrV10) (hHints : p.fetchHints = []) :
    p.encodeRawBytes.length = IXPT_V10_BASE_LEN ∧
    (∀ bs, p.encode = .ok bs → bs.size = 152) := by
  have hRaw : p.encodeRawBytes.length = IXPT_V10_BASE_LEN := by
    unfold IxPtrV10.encodeRawBytes IXPT_V10_BASE_LEN
    rw [hHints]
    have h1 := encAddr64_length p.b2m16Root
    have h2 := encAddr64_length p.outboardAddr
    have h3 := encU64LE_length p.byteLen
    have h4 := encGitU32LE_length p.chunkSize
    have h5 : (encGitList encGitStr []).length = 4 := rfl
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨hRaw, ?_⟩
  intro bs hEnc
  unfold IxPtrV10.encode at hEnc
  cases hv : p.validate with
  | error e => simp [hv, bind, Except.bind] at hEnc
  | ok u =>
    simp only [hv, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hEnc
    rw [← hEnc]
    simpa [ByteArray.size, IXPT_V10_BASE_LEN] using hRaw

/-- **Theorem 2 (`ixPtrV10_decode_encode`):**
    Every structurally valid `IxPtrV10` roundtrips identically through `encode` and `decode`
    (for arbitrary `fetchHints` lists!). -/
theorem ixPtrV10_decode_encode (p : IxPtrV10) (hValid : p.isValid = true) :
    IxPtrV10.decode (ByteArray.mk p.encodeRawBytes.toArray) = .ok p := by
  unfold IxPtrV10.isValid at hValid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hValid
  obtain ⟨⟨⟨⟨⟨hVerOk, hChunk⟩, hRootSz⟩, hObSz⟩, hHintsLen⟩, hHintsEach⟩ := hValid
  have hVer := validateProduction_ok_eq hVerOk
  have hGe : ¬ (p.encodeRawBytes.length < IXPT_V10_BASE_LEN) :=
    Nat.not_lt.mpr (encodeRawBytes_length_ge_152 p)
  unfold IxPtrV10.decode
  have hData : (ByteArray.mk p.encodeRawBytes.toArray).data.toList = p.encodeRawBytes := by
    simp
  rw [hData]
  unfold IxPtrV10.decodeRawBytes
  simp only [hGe, ↓reduceIte]
  unfold IxPtrV10.encodeRawBytes
  simp only [List.cons_append, List.nil_append]
  have hTag : (0xE9 != (0xE9 : UInt8) || 0x03 != (0x03 : UInt8)) = false := rfl
  simp only [hTag, Bool.false_eq_true, ↓reduceIte]
  have hVerEq : IxVersion.validateProduction ⟨p.version.major, p.version.minor⟩ = .ok p.version := by
    simpa using hVer
  rw [hVerEq]
  simp only [ObjectKind.ofU8_toU8, ObjectClass.ofU8_toU8]
  have hRsv : ((0x00 : UInt8) != 0 || (0x00 : UInt8) != 0) = false := rfl
  simp only [hRsv, Bool.false_eq_true, ↓reduceIte]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
      decAddr64_encAddr64 hRootSz]
  dsimp only
  rw [decAddr64_encAddr64 hObSz]
  dsimp only
  rw [decU64LE_encU64LE]
  dsimp only
  rw [decGitU32LE_encGitU32LE]
  dsimp only
  have hChunkBne : (p.chunkSize != B2M16_CHUNK_SIZE_U32) = false := by
    simp [hChunk]
  simp only [hChunkBne, Bool.false_eq_true, ↓reduceIte]
  have hListRt : decGitList decGitStr (encGitList encGitStr p.fetchHints) = some (p.fetchHints, []) := by
    simpa using decGitList_encGitList_str p.fetchHints hHintsLen hHintsEach []
  rw [hListRt]
  rfl

/-- **Theorem 3a (`ixPtrV10_rejects_dev_version`):**
    Any `E9 03` `IXPT v1.0` byte sequence carrying a `0xFF.*` dev version is unconditionally
    rejected by `IxPtrV10.decode`! -/
theorem ixPtrV10_rejects_dev_version (min kindB classB rsv0 rsv1 : UInt8) (rest : List UInt8) :
    (IxPtrV10.decode (ByteArray.mk ([0xE9, 0x03, 0xFF, min, kindB, classB, rsv0, rsv1] ++ rest).toArray)).isOk = false := by
  unfold IxPtrV10.decode IxPtrV10.decodeRawBytes
  have hData : (ByteArray.mk ([0xE9, 0x03, 0xFF, min, kindB, classB, rsv0, rsv1] ++ rest).toArray).data.toList =
      [0xE9, 0x03, 0xFF, min, kindB, classB, rsv0, rsv1] ++ rest := by simp
  rw [hData]
  split
  · rfl
  · simp [IxVersion.dev_always_rejected, Except.isOk, Except.toBool]

/-- **Theorem 3b (`ixPtrV10_rejects_nonzero_reserved`):**
    Any `E9 03` `IXPT v1.0` byte sequence with non-zero reserved bytes (`rsv0 ≠ 0 ∨ rsv1 ≠ 0`)
    is unconditionally rejected by `IxPtrV10.decode`! -/
theorem ixPtrV10_rejects_nonzero_reserved (maj min kindB classB rsv0 rsv1 : UInt8)
    (rest : List UInt8) (hNonZero : rsv0 ≠ 0 ∨ rsv1 ≠ 0) :
    (IxPtrV10.decode (ByteArray.mk ([0xE9, 0x03, maj, min, kindB, classB, rsv0, rsv1] ++ rest).toArray)).isOk = false := by
  have hCond : (rsv0 != 0 || rsv1 != 0) = true := by
    rcases hNonZero with h0 | h1
    · simp [bne_iff_ne, h0]
    · simp [bne_iff_ne, h1]
  unfold IxPtrV10.decode IxPtrV10.decodeRawBytes
  have hData : (ByteArray.mk ([0xE9, 0x03, maj, min, kindB, classB, rsv0, rsv1] ++ rest).toArray).data.toList =
      [0xE9, 0x03, maj, min, kindB, classB, rsv0, rsv1] ++ rest := by simp
  rw [hData]
  split
  · rfl
  · simp only [List.cons_append, List.nil_append]
    have hTag : (0xE9 != (0xE9 : UInt8) || 0x03 != (0x03 : UInt8)) = false := rfl
    simp only [hTag, Bool.false_eq_true, ↓reduceIte]
    cases IxVersion.validateProduction ⟨maj, min⟩ with
    | error _ => rfl
    | ok _ =>
      cases ObjectKind.ofU8? kindB with
      | none => rfl
      | some _ =>
        cases ObjectClass.ofU8? classB with
        | none => rfl
        | some _ =>
          simp [hCond, Except.isOk, Except.toBool]

/-! ## 3. Class-Based 3B Git-Diet & `P2-12` Closure Theorems -/

/-- **Theorem 4 (`shouldInlineObject_ceiling_600KiB`):**
    No payload strictly larger than `600 KiB` (`614,400 B`) is EVER inlined under ANY
    `(policy, class)` combination. -/
theorem shouldInlineObject_ceiling_600KiB (policy : InlineProofsPolicy) (cls : ObjectClass)
    (bytes : ByteArray) (hBig : bytes.size > INLINE_MILESTONE_PROOF_MAX_BYTES) :
    shouldInlineObject policy cls bytes = false := by
  unfold shouldInlineObject
  simp [hBig]

/-- **Theorem 5a (`shouldInlineObject_buildCache_never_inline`):**
    `ObjectClass.buildCache` is NEVER inlined under ANY policy or payload size. -/
theorem shouldInlineObject_buildCache_never_inline (policy : InlineProofsPolicy)
    (bytes : ByteArray) :
    shouldInlineObject policy .buildCache bytes = false := by
  unfold shouldInlineObject
  dsimp only
  split <;> rfl

/-- **Theorem 5b (`shouldInlineObject_heavyBlob_never_inline`):**
    `ObjectClass.heavyBlob` is NEVER inlined under ANY policy or payload size. -/
theorem shouldInlineObject_heavyBlob_never_inline (policy : InlineProofsPolicy)
    (bytes : ByteArray) :
    shouldInlineObject policy .heavyBlob bytes = false := by
  unfold shouldInlineObject
  dsimp only
  split <;> rfl

/-- **Theorem 6 (`shouldInlineObject_none_rejects_proofs`):**
    Under `InlineProofsPolicy.none`, NEITHER `anchoredMilestoneProof` NOR `ephemeralProof`
    is EVER inlined. -/
theorem shouldInlineObject_none_rejects_proofs (bytes : ByteArray) :
    shouldInlineObject .none .anchoredMilestoneProof bytes = false ∧
    shouldInlineObject .none .ephemeralProof bytes = false := by
  constructor <;> (unfold shouldInlineObject; dsimp only; split <;> rfl)

/-- **Theorem 7a (`shouldInlineObject_anchored_milestone_requires_certiwhir`):**
    Under `InlineProofsPolicy.anchored`, an `anchoredMilestoneProof` is inlined ONLY IF
    it carries a valid production `CertiWHIR` header (`F9 04`/`F9 05` + production `IxVersion`). -/
theorem shouldInlineObject_anchored_milestone_requires_certiwhir (bytes : ByteArray)
    (hInline : shouldInlineObject .anchored .anchoredMilestoneProof bytes = true) :
    isCertiWhirHeader bytes = true ∧ bytes.size ≤ INLINE_MILESTONE_PROOF_MAX_BYTES := by
  unfold shouldInlineObject at hInline
  dsimp only at hInline
  split at hInline
  · cases hInline
  · rename_i hNotGt
    exact ⟨hInline, Nat.le_of_not_lt hNotGt⟩

/-- **Theorem 7b (`shouldInlineObject_all_milestone_requires_certiwhir` — `P2-12` Closure):**
    Under `InlineProofsPolicy.all`, an `anchoredMilestoneProof` is ALSO inlined ONLY IF
    it carries a valid production `CertiWHIR` header (`F9 04`/`F9 05`), AND ANY blob
    `> 64 KiB` inlined under ANY `(policy, class)` MUST carry a valid production `CertiWHIR`
    header! -/
theorem shouldInlineObject_all_milestone_requires_certiwhir (bytes : ByteArray)
    (hInline : shouldInlineObject .all .anchoredMilestoneProof bytes = true) :
    isCertiWhirHeader bytes = true ∧ bytes.size ≤ INLINE_MILESTONE_PROOF_MAX_BYTES := by
  unfold shouldInlineObject at hInline
  dsimp only at hInline
  split at hInline
  · cases hInline
  · rename_i hNotGt
    exact ⟨hInline, Nat.le_of_not_lt hNotGt⟩

/-- Universal `P2-12` guarantee across ALL policies and ALL object classes:
    NO non-`CertiWHIR` blob `> 64 KiB` is EVER inlined under ANY policy! -/
theorem shouldInlineObject_over_64KiB_requires_certiwhir (policy : InlineProofsPolicy)
    (cls : ObjectClass) (bytes : ByteArray)
    (hOver64 : bytes.size > INLINE_METADATA_MAX_BYTES)
    (hInline : shouldInlineObject policy cls bytes = true) :
    isCertiWhirHeader bytes = true ∧ bytes.size ≤ INLINE_MILESTONE_PROOF_MAX_BYTES := by
  unfold shouldInlineObject at hInline
  dsimp only at hInline
  split at hInline
  · cases hInline
  · rename_i hNotGt
    have hLe : bytes.size ≤ INLINE_MILESTONE_PROOF_MAX_BYTES := Nat.le_of_not_lt hNotGt
    have hNotLe64 : ¬ (bytes.size ≤ INLINE_METADATA_MAX_BYTES) := Nat.not_le.mpr hOver64
    cases cls with
    | buildCache => cases hInline
    | heavyBlob => cases hInline
    | metadata =>
      simp [hNotLe64] at hInline
    | smallReceipt =>
      simp [hNotLe64] at hInline
    | anchoredMilestoneProof =>
      cases policy with
      | anchored => exact ⟨hInline, hLe⟩
      | all => exact ⟨hInline, hLe⟩
      | none => cases hInline
    | ephemeralProof =>
      cases policy with
      | anchored => cases hInline
      | none => cases hInline
      | all =>
        simp [hNotLe64] at hInline
        exact ⟨hInline, hLe⟩

/-! ## 4. Fail-Closed `validateRefName` Security Theorems -/

/-- **Theorem 8a (`validateRefName_rejects_nul`):**
    Any Git ref name containing an embedded NUL character is unconditionally rejected. -/
theorem validateRefName_rejects_nul (name : String) (hNul : '\x00' ∈ name.toList) :
    (validateRefName name).isOk = false := by
  have hHas : hasNulChar name = true := by
    unfold hasNulChar
    exact List.any_eq_true.mpr ⟨'\x00', hNul, rfl⟩
  unfold validateRefName
  simp [hHas, Except.isOk, Except.toBool]

/-- **Theorem 8b (`validateRefName_rejects_dotdot`):**
    Any Git ref name containing consecutive `..` is unconditionally rejected. -/
theorem validateRefName_rejects_dotdot (name : String)
    (hDotDot : containsConsecutive '.' '.' name.toList = true) :
    (validateRefName name).isOk = false := by
  unfold validateRefName
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp [hDotDot, Except.isOk, Except.toBool]

/-- **Theorem 8c (`validateRefName_rejects_lock`):**
    Any Git ref name ending with `.lock` is unconditionally rejected. -/
theorem validateRefName_rejects_lock (name : String) (hLock : name.endsWith ".lock" = true) :
    (validateRefName name).isOk = false := by
  unfold validateRefName
  split
  · rfl
  · split
    · rfl
    · simp [hLock, Except.isOk, Except.toBool]

/-! ## 5. Streaming `B2M16` Fail-Closed Verification Theorems -/

private theorem addr_beq_iff (a b : Address) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  simp only [BEq.beq, instBEqAddress.beq, ByteArray.beq, Address.mk.injEq, ByteArray.mk.injEq,
    Array.isEqv_eq_decide]
  simp [Array.ext_iff]
  exact ⟨fun ⟨h, f⟩ => ⟨h, fun i hi _ => f i hi⟩, fun ⟨h, f⟩ => ⟨h, fun i hi => f i hi (h ▸ hi)⟩⟩

private theorem addr_bne_of_ne {a b : Address} (h : a ≠ b) : (a != b) = true := by
  simp only [bne, Bool.not_eq_true']
  cases hb : (a == b) with
  | false => rfl
  | true => exact False.elim (h ((addr_beq_iff a b).mp hb))

/-- **Theorem 9a (`b2m16_outboard_rejects_tampered_addr`):**
    `VerifiedB2m16Outboard.verifyNew` unconditionally rejects any `outboardBytes` whose
    `B2M16` content address differs from `expectedOutboardAddr`! -/
theorem b2m16_outboard_rejects_tampered_addr
    (root expectedOutboardAddr : Address) (byteLen : Nat) (outboardBytes : ByteArray)
    (hNe : Address.b2m16Pure outboardBytes ≠ expectedOutboardAddr) :
    VerifiedB2m16Outboard.verifyNew root expectedOutboardAddr byteLen outboardBytes =
      .error (.outboardAddrMismatch expectedOutboardAddr (Address.b2m16Pure outboardBytes)) := by
  unfold VerifiedB2m16Outboard.verifyNew
  have hbne : (Address.b2m16Pure outboardBytes != expectedOutboardAddr) = true :=
    addr_bne_of_ne hNe
  simp [hbne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- **Theorem 9b (`b2m16_stream_rejects_bad_size`):**
    A `B2m16StreamVerifier` at any leaf frame (`count ≤ 1`, `startChunk = nextChunk`)
    unconditionally rejects any chunk whose byte size differs from
    `Ix.Address.B2M16.chunkLen st.byteLen st.nextChunk`! -/
theorem b2m16_stream_rejects_bad_size (st : B2m16StreamVerifier)
    (frame : B2m16StackFrame) (rest : List B2m16StackFrame) (chunk : ByteArray)
    (hStack : st.stack = frame :: rest)
    (hLeaf : frame.count ≤ 1)
    (hIdx : frame.startChunk = st.nextChunk)
    (hBadSize : chunk.size ≠ Ix.Address.B2M16.chunkLen st.byteLen st.nextChunk) :
    st.verifyNextChunk chunk =
      .error (.chunkLengthMismatch st.nextChunk
        (Ix.Address.B2M16.chunkLen st.byteLen st.nextChunk) chunk.size) := by
  unfold B2m16StreamVerifier.verifyNextChunk
  rw [hStack]
  have hNotGt : ¬ (frame.count > 1) := Nat.not_lt.mpr hLeaf
  have hIdxBne : (frame.startChunk != st.nextChunk) = false := by
    simp [hIdx]
  have hSzBne : (chunk.size != Ix.Address.B2M16.chunkLen st.byteLen st.nextChunk) = true := by
    simp [bne_iff_ne, hBadSize]
  simp [B2m16StreamVerifier.descendAndVerify, hNotGt, hIdxBne, hSzBne, bind, Except.bind]

/-! ## 6. Compile-Time Axiom Audit & Zero-JSON Import Fences -/

#guard_module_axioms_under IxDE.Git

/-- info: 'IxDE.Git.Proof.ixPtrV10_base_size_152' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ixPtrV10_base_size_152

/-- info: 'IxDE.Git.Proof.ixPtrV10_decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ixPtrV10_decode_encode

/-- info: 'IxDE.Git.Proof.ixPtrV10_rejects_dev_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ixPtrV10_rejects_dev_version

/-- info: 'IxDE.Git.Proof.ixPtrV10_rejects_nonzero_reserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ixPtrV10_rejects_nonzero_reserved

/-- info: 'IxDE.Git.Proof.shouldInlineObject_ceiling_600KiB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shouldInlineObject_ceiling_600KiB

/-- info: 'IxDE.Git.Proof.shouldInlineObject_buildCache_never_inline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shouldInlineObject_buildCache_never_inline

/-- info: 'IxDE.Git.Proof.shouldInlineObject_heavyBlob_never_inline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shouldInlineObject_heavyBlob_never_inline

/-- info: 'IxDE.Git.Proof.shouldInlineObject_none_rejects_proofs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shouldInlineObject_none_rejects_proofs

/--
info: 'IxDE.Git.Proof.shouldInlineObject_anchored_milestone_requires_certiwhir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shouldInlineObject_anchored_milestone_requires_certiwhir

/--
info: 'IxDE.Git.Proof.shouldInlineObject_all_milestone_requires_certiwhir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shouldInlineObject_all_milestone_requires_certiwhir

/--
info: 'IxDE.Git.Proof.shouldInlineObject_over_64KiB_requires_certiwhir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shouldInlineObject_over_64KiB_requires_certiwhir

/-- info: 'IxDE.Git.Proof.validateRefName_rejects_nul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateRefName_rejects_nul

/-- info: 'IxDE.Git.Proof.validateRefName_rejects_dotdot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateRefName_rejects_dotdot

/-- info: 'IxDE.Git.Proof.validateRefName_rejects_lock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateRefName_rejects_lock

/-- info: 'IxDE.Git.Proof.b2m16_outboard_rejects_tampered_addr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b2m16_outboard_rejects_tampered_addr

/-- info: 'IxDE.Git.Proof.b2m16_stream_rejects_bad_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms b2m16_stream_rejects_bad_size

-- Compile-time Zero-JSON Import Fence across EVERY `IxDE.Git*` module!
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.Git == m || (`IxDE.Git).isPrefixOf m
  if mods.size < 4 then
    throwError m!"IxDE.Git zero-JSON fence: expected >= 4 IxDE.Git modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxDE.Git zero-JSON fence: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxDE.Git zero-JSON fence: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxDE.Git zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

end IxDE.Git.Proof
