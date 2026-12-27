import IxOS.Format
import IxOS.Monitor

/-!
# Pure-Ix Self-Hosted Native Monitor Core (`IxOS.NativeMonitor`)

Wraps the exact verified `IxOS.Monitor` (`MonitorState.init`, `MonitorState.step`) and
`IxOS.Format` (`decodeImage`, `canonicalImageBytes`, `validateImage`, `admitImage`,
`patchImageText`) into a pure continuation-passing reactor (`nativeMonitorInit`,
`nativeMonitorStep`) compilable directly by `IxCC` (`--ixos-slab --replay-only`) into a
freestanding x86-64 object (`monitor_core.o`) with zero Lean C runtime and zero libc
dependencies (the sole external symbol is `ixos_slab_alloc`).

## Structure
1. **Verified O(N), O(1)-Stack Fast Paths for `IxOS.Format`**:
   `takeBytesFast`, `decodeImageFast`, `canonicalImageBytesFast`, `checkRelocSitesFast`,
   `validateImageFast`, `admitImageFast`, `patchRelocsFast`, and `patchImageTextFast`,
   each proved propositionally equal to the corresponding `IxOS.Format` specification
   function using only standard Lean axioms.
2. **Bit-Exact C <-> IxCC Counted-Cells Boundary ABI**:
   `Word64`, `NativeInitCfg`, `NativeEvent`, `HwEffect`, `NativeAction`, `DaemonState`,
   and `NativeStepRes`, synchronized constructor-for-constructor with
   `IxOS/tender/native_monitor_abi.h`.
3. **Complete Verified Reactor (`nativeMonitorInit`, `nativeMonitorStep`)**:
   Full parity with `IxOSDaemon.Main` across all 19 `ixosctl` control-plane commands
   and all 23 worker RPCs (`REQ_DISPATCH`..`REQ_MONITOR_STATS`, `REQ_GPU_PIN_SLAB`,
   `REQ_GPU_UNPIN_SLAB`, `REQ_NET_PIN_SLAB`, `REQ_NET_UNPIN_SLAB`, `REQ_CTL_LINE`,
   `REQ_SHUTDOWN`), including capability-checked control-plane enforcement and multi-step
   host continuations (`LOAD`, `REQ_LOAD_CODE`, single-SIP and pair/bidir/fs-bidir/
   net-bidir/gpu-bidir spawns with full rollback on failure).
-/

set_option autoImplicit false

namespace IxOS.NativeMonitor

open IxOS
open IxOS.Format

/-! ## Part 1: Verified O(N), O(1)-Stack Fast Paths for `IxOS.Format` -/

/-- Tail-recursive list length (`O(N)` time, `O(1)` stack). -/
def lenFastGo {α : Type} (acc : Nat) : List α → Nat
  | [] => acc
  | _ :: xs => lenFastGo (acc + 1) xs

/-- Tail-recursive list length equal to `List.length`. -/
def lenFast {α : Type} (xs : List α) : Nat :=
  lenFastGo 0 xs

private theorem lenFastGo_eq {α : Type} (acc : Nat) (xs : List α) :
    lenFastGo acc xs = acc + xs.length := by
  induction xs generalizing acc with
  | nil => simp [lenFastGo]
  | cons _ xs ih =>
    simp only [lenFastGo, List.length_cons, ih]
    omega

theorem lenFast_eq {α : Type} (xs : List α) : lenFast xs = xs.length := by
  simp [lenFast, lenFastGo_eq]

/-- Tail-recursive list append (`O(xs.length)` time, `O(1)` stack). -/
def appendFast {α : Type} (xs ys : List α) : List α :=
  List.reverseAux (List.reverseAux xs []) ys

theorem appendFast_eq {α : Type} (xs ys : List α) : appendFast xs ys = xs ++ ys := by
  simp [appendFast]

/-- Tail-recursive `drop` (`O(n)` time, `O(1)` stack). -/
def dropFast {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, _ :: xs => dropFast n xs
  | _ + 1, [] => []

theorem dropFast_eq {α : Type} (n : Nat) (xs : List α) : dropFast n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => simp [dropFast]
  | succ n ih =>
    cases xs with
    | nil => simp [dropFast]
    | cons _ xs => simp [dropFast, ih]

/-- Tail-recursive `all` (`O(N)` time, `O(1)` stack). -/
def allFast {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allFast p xs else false

theorem allFast_eq {α : Type} (p : α → Bool) (xs : List α) : allFast p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allFast, List.all_cons, ih]
    cases p x <;> rfl

/-- Tail-recursive `(xs.map f).flatten` accumulator. -/
def flatMapRevAcc {α β : Type} (f : α → List β) (acc : List β) : List α → List β
  | [] => acc
  | x :: xs => flatMapRevAcc f (List.reverseAux (f x) acc) xs

/-- Tail-recursive `(xs.map f).flatten` (`O(total output)` time, `O(1)` stack). -/
def flatMapFast {α β : Type} (f : α → List β) (xs : List α) : List β :=
  List.reverseAux (flatMapRevAcc f [] xs) []

private theorem flatMapRevAcc_eq {α β : Type} (f : α → List β) (acc : List β) (xs : List α) :
    flatMapRevAcc f acc xs = ((xs.map f).flatten).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [flatMapRevAcc]
  | cons x xs ih =>
    rw [flatMapRevAcc, ih, List.reverseAux_eq, List.map_cons,
      List.flatten_cons, List.reverse_append, List.append_assoc]

theorem flatMapFast_eq {α β : Type} (f : α → List β) (xs : List α) :
    flatMapFast f xs = (xs.map f).flatten := by
  simp [flatMapFast, flatMapRevAcc_eq]

/-- Tail-recursive `takeBytes` accumulator. -/
def takeBytesFastGo : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, acc, bs => some (List.reverseAux acc [], bs)
  | n + 1, acc, b :: rest => takeBytesFastGo n (b :: acc) rest
  | _ + 1, _, [] => none

/-- Tail-recursive `O(n)`, `O(1)`-stack replacement for `Format.takeBytes`. -/
def takeBytesFast (n : Nat) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  takeBytesFastGo n [] bs

private theorem takeBytesFastGo_eq (n : Nat) (acc bs : List UInt8) :
    takeBytesFastGo n acc bs =
      match Format.takeBytes n bs with
      | some (xs, rem) => some (List.reverseAux acc xs, rem)
      | none => none := by
  induction n generalizing acc bs with
  | zero => rfl
  | succ n ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp only [takeBytesFastGo, Format.takeBytes]
      rw [ih (b :: acc) rest]
      cases Format.takeBytes n rest with
      | none => rfl
      | some p => rfl

theorem takeBytesFast_eq (n : Nat) (bs : List UInt8) :
    takeBytesFast n bs = Format.takeBytes n bs := by
  unfold takeBytesFast
  rw [takeBytesFastGo_eq]
  cases Format.takeBytes n bs with
  | none => rfl
  | some p => rfl

/-- Tail-recursive `getMany` accumulator. -/
def getManyFastGo {α : Type} (dec : Format.Decoder α) :
    Nat → List α → List UInt8 → Option (List α × List UInt8)
  | 0, acc, bs => some (List.reverseAux acc [], bs)
  | n + 1, acc, bs =>
    match dec bs with
    | none => none
    | some (x, r1) => getManyFastGo dec n (x :: acc) r1

/-- Tail-recursive `O(n)`, `O(1)`-stack replacement for `Format.getMany`. -/
def getManyFast {α : Type} (dec : Format.Decoder α) (n : Nat) (bs : List UInt8) :
    Option (List α × List UInt8) :=
  getManyFastGo dec n [] bs

private theorem getManyFastGo_eq {α : Type} (dec : Format.Decoder α)
    (n : Nat) (acc : List α) (bs : List UInt8) :
    getManyFastGo dec n acc bs =
      match Format.getMany dec n bs with
      | some (xs, rem) => some (List.reverseAux acc xs, rem)
      | none => none := by
  induction n generalizing acc bs with
  | zero => rfl
  | succ n ih =>
    simp only [getManyFastGo, Format.getMany]
    cases dec bs with
    | none => rfl
    | some p =>
      dsimp only
      rw [ih (p.1 :: acc) p.2]
      cases Format.getMany dec n p.2 with
      | none => rfl
      | some q => rfl

theorem getManyFast_eq {α : Type} (dec : Format.Decoder α) (n : Nat) (bs : List UInt8) :
    getManyFast dec n bs = Format.getMany dec n bs := by
  unfold getManyFast
  rw [getManyFastGo_eq]
  cases Format.getMany dec n bs with
  | none => rfl
  | some p => rfl

/-- Tail-recursive replacement for `Format.getEntrySpec`. -/
def getEntrySpecFast (bs : List UInt8) : Option (EntrySpec × List UInt8) :=
  match Format.getDigest bs with
  | none => none
  | some (ta, r1) =>
    match Format.getU32LE r1 with
    | none => none
    | some (off, r2) =>
      match Format.getByte r2 with
      | none => none
      | some (kb, r3) =>
        match EntryKind.ofUInt8? kb with
        | none => none
        | some kind =>
          match Format.getU32LE r3 with
          | none => none
          | some (pCnt, r4) =>
            match getManyFast Format.getParamSpec pCnt.toNat r4 with
            | none => none
            | some (params, r5) =>
              match Format.getDigest r5 with
              | none => none
              | some (retTy, r6) =>
                some ({ targetAddr := ta, textOffset := off, kind := kind,
                        params := params, retType := retTy }, r6)

private theorem getEntrySpecFast_eq : getEntrySpecFast = Format.getEntrySpec := by
  funext bs
  unfold getEntrySpecFast Format.getEntrySpec
  simp only [getManyFast_eq]
  rfl

/-- Tail-recursive replacement for `Format.getProofBody`. -/
def getProofBodyFast (tag : UInt8) (bs : List UInt8) : Option (AdmissionProof × List UInt8) :=
  match tag with
  | 0 => some (.devUnsigned, bs)
  | 1 =>
    match Format.getU32LE bs with
    | none => none
    | some (claimLen, r1) =>
      match takeBytesFast claimLen.toNat r1 with
      | none => none
      | some (claim, r2) =>
        match Format.getU32LE r2 with
        | none => none
        | some (certLen, r3) =>
          match takeBytesFast certLen.toNat r3 with
          | none => none
          | some (cert, r4) => some (.recheckCert claim cert, r4)
  | 2 =>
    match Format.getU32LE bs with
    | none => none
    | some (claimLen, r1) =>
      match takeBytesFast claimLen.toNat r1 with
      | none => none
      | some (claim, r2) =>
        match Format.getDigest r2 with
        | none => none
        | some (vk, r3) =>
          match Format.getU32LE r3 with
          | none => none
          | some (proofLen, r4) =>
            match takeBytesFast proofLen.toNat r4 with
            | none => none
            | some (proof, r5) => some (.starkProof claim vk proof, r5)
  | _ => none

private theorem getProofBodyFast_eq (tag : UInt8) (bs : List UInt8) :
    getProofBodyFast tag bs = Format.getProofBody tag bs := by
  unfold getProofBodyFast Format.getProofBody
  simp only [takeBytesFast_eq]
  rfl

/-- Tail-recursive `O(N)`, `O(1)`-stack `.ixsip` decoder equal to `Format.decodeImage`. -/
def decodeImageFast (bs : List UInt8) : Option IxSipImage :=
  match takeBytesFast 4 bs with
  | none => none
  | some (mg, r0) =>
    if mg != Format.magicBytes then none else
    match Format.getU16LE r0 with
    | none => none
    | some (ver, r1) =>
      match Format.getByte r1 with
      | none => none
      | some (isaB, r2) =>
        match IsaTier.ofUInt8? isaB with
        | none => none
        | some isa =>
          match Format.getByte r2 with
          | none => none
          | some (polB, r3) =>
            match CompilePolicyTag.ofUInt8? polB with
            | none => none
            | some pol =>
              match Format.getU32LE r3 with
              | none => none
              | some (initOff, r4) =>
                match Format.getU32LE r4 with
                | none => none
                | some (minStack, r5) =>
                  match Format.getDigest r5 with
                  | none => none
                  | some (envRoot, r6) =>
                    match Format.getU32LE r6 with
                    | none => none
                    | some (entryCnt, r7) =>
                      match Format.getU32LE r7 with
                      | none => none
                      | some (textLen, r8) =>
                        match Format.getU32LE r8 with
                        | none => none
                        | some (rodataLen, r9) =>
                          match Format.getU32LE r9 with
                          | none => none
                          | some (relocCnt, r10) =>
                            match Format.getU32LE r10 with
                            | none => none
                            | some (btCnt, r11) =>
                              match Format.getByte r11 with
                              | none => none
                              | some (proofTag, r12) =>
                                match takeBytesFast 7 r12 with
                                | none => none
                                | some (rsv, r13) =>
                                  if rsv != [0, 0, 0, 0, 0, 0, 0] then none else
                                  match takeBytesFast textLen.toNat r13 with
                                  | none => none
                                  | some (text, r14) =>
                                    match takeBytesFast rodataLen.toNat r14 with
                                    | none => none
                                    | some (rodata, r15) =>
                                      match getManyFast Format.getReloc relocCnt.toNat r15 with
                                      | none => none
                                      | some (relocs, r16) =>
                                        match getManyFast Format.getBoundaryType btCnt.toNat r16 with
                                        | none => none
                                        | some (bts, r17) =>
                                          match getManyFast getEntrySpecFast entryCnt.toNat r17 with
                                          | none => none
                                          | some (entries, r18) =>
                                            match getProofBodyFast proofTag r18 with
                                            | none => none
                                            | some (proof, rest) =>
                                              if rest.isEmpty then
                                                some
                                                  { version := ver
                                                    isa := isa
                                                    policy := pol
                                                    initOffset := initOff
                                                    minStackBytes := minStack
                                                    envRoot := envRoot
                                                    entries := entries
                                                    text := text
                                                    rodata := rodata
                                                    relocs := relocs
                                                    boundaryTypes := bts
                                                    proof := proof }
                                              else none

theorem decodeImageFast_eq (bs : List UInt8) :
    decodeImageFast bs = Format.decodeImage bs := by
  unfold decodeImageFast Format.decodeImage
  simp only [takeBytesFast_eq, getManyFast_eq, getEntrySpecFast_eq, getProofBodyFast_eq]
  rfl

/-- Tail-recursive `putEntrySpec` equal to `Format.putEntrySpec`. -/
def putEntrySpecFast (e : EntrySpec) : List UInt8 :=
  Format.putDigest e.targetAddr ++
  Format.putU32LE e.textOffset ++
  [e.kind.toUInt8] ++
  Format.putU32LE (UInt32.ofNat (lenFast e.params)) ++
  appendFast (flatMapFast Format.putParamSpec e.params) (Format.putDigest e.retType)

private theorem putEntrySpecFast_eq : putEntrySpecFast = Format.putEntrySpec := by
  funext e
  unfold putEntrySpecFast Format.putEntrySpec
  simp only [lenFast_eq, appendFast_eq, flatMapFast_eq, List.append_assoc]

/-- Tail-recursive `O(N)`, `O(1)`-stack replacement for `Format.canonicalImageBytes`. -/
def canonicalImageBytesFast (img : IxSipImage) : List UInt8 :=
  let hdr : List UInt8 :=
    Format.magicBytes ++
    Format.putU16LE img.version ++
    [img.isa.toUInt8, img.policy.toUInt8] ++
    Format.putU32LE img.initOffset ++
    Format.putU32LE img.minStackBytes ++
    Format.putDigest img.envRoot ++
    Format.putU32LE (UInt32.ofNat (lenFast img.entries)) ++
    Format.putU32LE (UInt32.ofNat (lenFast img.text)) ++
    Format.putU32LE (UInt32.ofNat (lenFast img.rodata)) ++
    Format.putU32LE (UInt32.ofNat (lenFast img.relocs)) ++
    Format.putU32LE (UInt32.ofNat (lenFast img.boundaryTypes))
  let relocsBytes := flatMapFast Format.putReloc img.relocs
  let btypesBytes := flatMapFast Format.putBoundaryType img.boundaryTypes
  let entriesBytes := flatMapFast putEntrySpecFast img.entries
  appendFast hdr
    (appendFast img.text
      (appendFast img.rodata
        (appendFast relocsBytes
          (appendFast btypesBytes entriesBytes))))

theorem canonicalImageBytesFast_eq (img : IxSipImage) :
    canonicalImageBytesFast img = Format.canonicalImageBytes img := by
  unfold canonicalImageBytesFast Format.canonicalImageBytes
  simp only [appendFast_eq, flatMapFast_eq, putEntrySpecFast_eq, lenFast_eq, List.append_assoc]

/-- Tail-recursive replacement for `Format.relocsStrictlyDisjoint`. -/
def relocsStrictlyDisjointFast : List StubReloc → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest =>
    if decide (r1.textOffset.toNat + 5 ≤ r2.textOffset.toNat) then
      relocsStrictlyDisjointFast (r2 :: rest)
    else false

theorem relocsStrictlyDisjointFast_eq (rs : List StubReloc) :
    relocsStrictlyDisjointFast rs = Format.relocsStrictlyDisjoint rs := by
  induction rs with
  | nil => rfl
  | cons r1 tl ih =>
    cases tl with
    | nil => rfl
    | cons r2 rest =>
      simp only [relocsStrictlyDisjointFast, Format.relocsStrictlyDisjoint, ih]
      cases decide (r1.textOffset.toNat + 5 ≤ r2.textOffset.toNat) <;> rfl

/-- Single-pass `O(textLen)` relocation-site checker exploiting strictly sorted `relocs`. -/
def checkRelocsFrom (cur : Nat) (rem : List UInt8) : List StubReloc → Bool
  | [] => true
  | r :: rs =>
    let off := r.textOffset.toNat
    if off < cur then false
    else
      match dropFast (off - cur) rem with
      | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
        if b0 == Format.callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0 then
          checkRelocsFrom (off + 5) rest rs
        else false
      | _ => false

/-- Single-pass `O(textLen)` check of all `E8 00 00 00 00` relocation sites. -/
def checkRelocSitesFast (text : List UInt8) (relocs : List StubReloc) : Bool :=
  checkRelocsFrom 0 text relocs

private def isCanonicalPrefix : List UInt8 → Bool
  | b0 :: b1 :: b2 :: b3 :: b4 :: _ =>
    b0 == Format.callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0
  | _ => false

private def relocsHeadGe (cur : Nat) : List StubReloc → Prop
  | [] => True
  | r :: _ => cur ≤ r.textOffset.toNat

private theorem relocSiteCanonical_of_drop (text : List UInt8) (r : StubReloc) :
    Format.relocSiteCanonical text r = isCanonicalPrefix (text.drop r.textOffset.toNat) := by
  unfold Format.relocSiteCanonical
  dsimp only
  have h0 : text[r.textOffset.toNat]? = (text.drop r.textOffset.toNat)[0]? := by
    simp [List.getElem?_drop]
  have h1 : text[r.textOffset.toNat + 1]? = (text.drop r.textOffset.toNat)[1]? := by
    simp [List.getElem?_drop]
  have h2 : text[r.textOffset.toNat + 2]? = (text.drop r.textOffset.toNat)[2]? := by
    simp [List.getElem?_drop]
  have h3 : text[r.textOffset.toNat + 3]? = (text.drop r.textOffset.toNat)[3]? := by
    simp [List.getElem?_drop]
  have h4 : text[r.textOffset.toNat + 4]? = (text.drop r.textOffset.toNat)[4]? := by
    simp [List.getElem?_drop]
  rw [h0, h1, h2, h3, h4]
  cases text.drop r.textOffset.toNat with
  | nil => rfl
  | cons b0 l1 =>
    cases l1 with
    | nil => rfl
    | cons b1 l2 =>
      cases l2 with
      | nil => rfl
      | cons b2 l3 =>
        cases l3 with
        | nil => rfl
        | cons b3 l4 =>
          cases l4 with
          | nil => rfl
          | cons b4 rest => rfl

private theorem relocsStrictlyDisjoint_tail {r : StubReloc} {rs : List StubReloc}
    (h : Format.relocsStrictlyDisjoint (r :: rs) = true) :
    Format.relocsStrictlyDisjoint rs = true ∧ relocsHeadGe (r.textOffset.toNat + 5) rs := by
  cases rs with
  | nil => exact ⟨rfl, trivial⟩
  | cons r2 rs' =>
    unfold Format.relocsStrictlyDisjoint at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.2, h.1⟩

private theorem checkRelocsFrom_eq (text : List UInt8) (rs : List StubReloc) :
    ∀ (cur : Nat) (rem : List UInt8),
      rem = text.drop cur →
      Format.relocsStrictlyDisjoint rs = true →
      relocsHeadGe cur rs →
      checkRelocsFrom cur rem rs = rs.all (Format.relocSiteCanonical text) := by
  induction rs with
  | nil =>
    intro cur rem _ _ _
    rfl
  | cons r rs ih =>
    intro cur rem hrem hdisj hle
    dsimp only [relocsHeadGe] at hle
    have hnotlt : ¬ (r.textOffset.toNat < cur) := by omega
    have hdrop : dropFast (r.textOffset.toNat - cur) rem = text.drop r.textOffset.toNat := by
      rw [dropFast_eq, hrem, List.drop_drop]
      congr 1
      omega
    unfold checkRelocsFrom
    simp only [hnotlt, ↓reduceIte, hdrop, List.all_cons]
    rw [relocSiteCanonical_of_drop text r]
    cases hd : text.drop r.textOffset.toNat with
    | nil => rfl
    | cons b0 l1 =>
      cases l1 with
      | nil => rfl
      | cons b1 l2 =>
        cases l2 with
        | nil => rfl
        | cons b2 l3 =>
          cases l3 with
          | nil => rfl
          | cons b3 l4 =>
            cases l4 with
            | nil => rfl
            | cons b4 rest =>
              have hrest : rest = text.drop (r.textOffset.toNat + 5) := by
                have h5 : (text.drop r.textOffset.toNat).drop 5 = rest := by rw [hd]; rfl
                rw [List.drop_drop] at h5
                exact h5.symm
              obtain ⟨hdisj', hle'⟩ := relocsStrictlyDisjoint_tail hdisj
              dsimp only [isCanonicalPrefix]
              cases hchk : (b0 == Format.callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0) with
              | false => rfl
              | true =>
                simp only [↓reduceIte, Bool.true_and]
                exact ih (r.textOffset.toNat + 5) rest hrest hdisj' hle'

theorem checkRelocSitesFast_eq (text : List UInt8) (relocs : List StubReloc)
    (hdisj : Format.relocsStrictlyDisjoint relocs = true) :
    checkRelocSitesFast text relocs = relocs.all (Format.relocSiteCanonical text) := by
  apply checkRelocsFrom_eq text relocs 0 text rfl hdisj
  cases relocs <;> simp [relocsHeadGe]

/-- `O(textLen + relocCount)`, `O(1)`-stack structural validator equal to `Format.validateImage`. -/
def validateImageFast (img : IxSipImage) : Bool :=
  let textLen := lenFast img.text
  let entriesLen := lenFast img.entries
  img.version == Format.currentVersion &&
  decide (0 < textLen) &&
  decide (textLen ≤ 1073741824) &&
  decide (img.initOffset.toNat < textLen) &&
  decide (0 < entriesLen) &&
  Format.entriesDistinctAddrs img.entries &&
  allFast (fun e => decide (e.textOffset.toNat < textLen)) img.entries &&
  decide (0 < img.minStackBytes.toNat) &&
  decide (img.minStackBytes.toNat % 16 == 0) &&
  allFast (fun t => t.firstOrder) img.boundaryTypes &&
  (if allFast (fun e => e.kind == .pure) img.entries
    then allFast (fun r => r.stub.isPureAllowed) img.relocs
    else true) &&
  relocsStrictlyDisjointFast img.relocs &&
  checkRelocSitesFast img.text img.relocs

theorem validateImageFast_eq (img : IxSipImage) :
    validateImageFast img = Format.validateImage img := by
  unfold validateImageFast Format.validateImage
  simp only [lenFast_eq, allFast_eq, relocsStrictlyDisjointFast_eq]
  have hpow : (1073741824 : Nat) = 2 ^ 30 := rfl
  rw [hpow]
  cases hdisj : Format.relocsStrictlyDisjoint img.relocs with
  | false => simp
  | true =>
    rw [checkRelocSitesFast_eq img.text img.relocs hdisj]

/-- Tail-recursive replacement for `Format.toAdmittedCodeModule` (`O(1)` stack on `.text`). -/
def toAdmittedCodeModuleFast (codeHash : Digest) (loadBase : UInt64)
    (img : IxSipImage) : CodeModule :=
  { id := 0
    elfHash := codeHash
    envRoot := img.envRoot
    targetAddr := (img.entries.head?.map (·.targetAddr)).getD img.envRoot
    codeBase := loadBase
    textSize := lenFast img.text
    ring0Admitted := true
    boundaryTypes := img.boundaryTypes
    entries := img.entries }

private theorem toAdmittedCodeModuleFast_eq (codeHash : Digest) (loadBase : UInt64)
    (img : IxSipImage) :
    toAdmittedCodeModuleFast codeHash loadBase img =
      Format.toAdmittedCodeModule codeHash loadBase img := by
  unfold toAdmittedCodeModuleFast Format.toAdmittedCodeModule
  simp only [lenFast_eq]

/-- `O(N)`, `O(1)`-stack `.ixsip` admission gate equal to `Format.admitImage`. -/
def admitImageFast (pol : AdmissionPolicy) (verifiers : AdmissionVerifiers)
    (cache : AdmissionCache) (codeHash : Digest) (loadBase : UInt64)
    (img : IxSipImage) : AdmitOutcome :=
  if !validateImageFast img then
    .rejected "invalid .ixsip image structure or relocations"
  else if !pol.hostIsa.compatible img.isa then
    .rejected "host ISA incompatible with .ixsip tier"
  else
    let key : AdmissionCacheKey :=
      { codeHash := codeHash
        verifierKeyHash := pol.pinnedVkHash
        isa := img.isa
        policy := img.policy }
    if cache.contains key then
      .admittedFromCache (toAdmittedCodeModuleFast codeHash loadBase img) cache
    else
      match img.proof with
      | .devUnsigned =>
        if pol.allowDevUnsigned then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) cache
        else
          .rejected "unsigned .ixsip refused under production admission policy"
      | .recheckCert claim cert =>
        if verifiers.verifyRecheck codeHash claim cert then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) (cache.insert key)
        else
          .rejected "recheck certificate verification failed"
      | .starkProof claim vk proof =>
        if vk != pol.pinnedVkHash then
          .rejected "STARK verifier key hash mismatch"
        else if verifiers.verifyStark codeHash claim vk proof then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) (cache.insert key)
        else
          .rejected "STARK proof verification failed"

theorem admitImageFast_eq (pol : AdmissionPolicy) (verifiers : AdmissionVerifiers)
    (cache : AdmissionCache) (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage) :
    admitImageFast pol verifiers cache codeHash loadBase img =
      Format.admitImage pol verifiers cache codeHash loadBase img := by
  unfold admitImageFast Format.admitImage
  rw [validateImageFast_eq, toAdmittedCodeModuleFast_eq]
  rfl

/-- Closure-free specialization of `admitImageFast` parameterized by two booleans
`(acceptRecheck, acceptStark)` so `IxCC` compiles `NativeMonitor` without dynamic
higher-order closure specialization blowup. -/
def admitImageFastConst (pol : AdmissionPolicy) (acceptRecheck acceptStark : Bool)
    (cache : AdmissionCache) (codeHash : Digest) (loadBase : UInt64)
    (img : IxSipImage) : AdmitOutcome :=
  if !validateImageFast img then
    .rejected "invalid .ixsip image structure or relocations"
  else if !pol.hostIsa.compatible img.isa then
    .rejected "host ISA incompatible with .ixsip tier"
  else
    let key : AdmissionCacheKey :=
      { codeHash := codeHash
        verifierKeyHash := pol.pinnedVkHash
        isa := img.isa
        policy := img.policy }
    if cache.contains key then
      .admittedFromCache (toAdmittedCodeModuleFast codeHash loadBase img) cache
    else
      match img.proof with
      | .devUnsigned =>
        if pol.allowDevUnsigned then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) cache
        else
          .rejected "unsigned .ixsip refused under production admission policy"
      | .recheckCert _ _ =>
        if acceptRecheck then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) (cache.insert key)
        else
          .rejected "recheck certificate verification failed"
      | .starkProof _ vk _ =>
        if vk != pol.pinnedVkHash then
          .rejected "STARK verifier key hash mismatch"
        else if acceptStark then
          .admittedVerified (toAdmittedCodeModuleFast codeHash loadBase img) (cache.insert key)
        else
          .rejected "STARK proof verification failed"

theorem admitImageFastConst_eq (pol : AdmissionPolicy) (acceptRecheck acceptStark : Bool)
    (cache : AdmissionCache) (codeHash : Digest) (loadBase : UInt64) (img : IxSipImage) :
    admitImageFastConst pol acceptRecheck acceptStark cache codeHash loadBase img =
      Format.admitImage pol
        { verifyRecheck := fun _ _ _ => acceptRecheck
          verifyStark   := fun _ _ _ _ => acceptStark }
        cache codeHash loadBase img := by
  unfold admitImageFastConst Format.admitImage
  rw [validateImageFast_eq, toAdmittedCodeModuleFast_eq]
  rfl

/-- Tail-recursive prefix transfer for single-pass relocation patching. -/
def splitAtAcc {α : Type} : Nat → List α → List α → Option (List α × List α)
  | 0, acc, xs => some (acc, xs)
  | n + 1, acc, x :: xs => splitAtAcc n (x :: acc) xs
  | _ + 1, _, [] => none

/-- Pure-`Nat` signed `rel32` displacement encoding (zero `Int` at runtime),
proved equivalent to `Format.fitsInt32` + `Format.int32ToU32`. -/
def rel32Bytes? (loadBase target : UInt64) (off : Nat) :
    Option (UInt8 × UInt8 × UInt8 × UInt8) :=
  let nextRip : Nat := loadBase.toNat + off + 5
  let tgt : Nat := target.toNat
  let w? : Option UInt32 :=
    if nextRip ≤ tgt then
      let diff := tgt - nextRip
      if diff < 2147483648 then some (UInt32.ofNat diff) else none
    else
      let neg := nextRip - tgt
      if neg ≤ 2147483648 then some (UInt32.ofNat (4294967296 - neg)) else none
  match w? with
  | none => none
  | some w =>
    let b0 := UInt8.ofNat (w.toNat % 256)
    let b1 := UInt8.ofNat ((w.toNat / 256) % 256)
    let b2 := UInt8.ofNat ((w.toNat / 65536) % 256)
    let b3 := UInt8.ofNat ((w.toNat / 16777216) % 256)
    some (b0, b1, b2, b3)

/-- Single-pass `O(textLen + relocCount)` tail-recursive relocation patcher. -/
def patchRelocsFrom (loadBase : UInt64) (stubTable : StubId → UInt64)
    (cur : Nat) (acc : List UInt8) (rem : List UInt8) : List StubReloc → Option (List UInt8)
  | [] => some (List.reverseAux acc rem)
  | r :: rs =>
    let off := r.textOffset.toNat
    if off < cur then none
    else
      match splitAtAcc (off - cur) acc rem with
      | none => none
      | some (acc', rem') =>
        match rem' with
        | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
          if b0 == Format.callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0 then
            match rel32Bytes? loadBase (stubTable r.stub) off with
            | none => none
            | some (d0, d1, d2, d3) =>
              patchRelocsFrom loadBase stubTable (off + 5)
                (d3 :: d2 :: d1 :: d0 :: b0 :: acc') rest rs
          else none
        | _ => none

/-- Single-pass `O(textLen + relocCount)`, `O(1)`-stack relocation list patcher. -/
def patchRelocsFast (loadBase : UInt64) (stubTable : StubId → UInt64)
    (text : List UInt8) (relocs : List StubReloc) : Option (List UInt8) :=
  patchRelocsFrom loadBase stubTable 0 [] text relocs

/-- Single-pass `O(textLen + relocCount)`, `O(1)`-stack load-time relocation patcher
equal to `Format.patchImageText`. -/
def patchImageTextFast (loadBase : UInt64) (stubTable : StubId → UInt64)
    (img : IxSipImage) : Option (List UInt8) :=
  if !validateImageFast img then none
  else patchRelocsFast loadBase stubTable img.text img.relocs

private theorem splitAtAcc_none_iff {α : Type} (k : Nat) (acc xs : List α) :
    splitAtAcc k acc xs = none ↔ xs.length < k := by
  induction k generalizing acc xs with
  | zero => simp [splitAtAcc]
  | succ k ih =>
    cases xs with
    | nil => simp [splitAtAcc]
    | cons x xs =>
      simp only [splitAtAcc, List.length_cons, ih]
      omega

private theorem splitAtAcc_some_props {α : Type} (k : Nat) (acc xs acc' rem' : List α)
    (h : splitAtAcc k acc xs = some (acc', rem')) :
    acc'.length = acc.length + k ∧
    List.reverseAux acc' rem' = List.reverseAux acc xs := by
  induction k generalizing acc xs with
  | zero =>
    simp only [splitAtAcc, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ k ih =>
    cases xs with
    | nil => simp [splitAtAcc] at h
    | cons x xs =>
      simp only [splitAtAcc] at h
      obtain ⟨hlen, hrev⟩ := ih (x :: acc) xs h
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons] at hlen
        omega
      · exact hrev

private theorem list_set_append_right {α : Type} (pre suf : List α) (j : Nat) (v : α) :
    (pre ++ suf).set (pre.length + j) v = pre ++ suf.set j v := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have h : (a :: pre).length + j = (pre.length + j) + 1 := by simp; omega
    rw [h, List.cons_append, List.set_cons_succ, ih, List.cons_append]

private theorem write4_append_site (pre rest : List UInt8) (b0 b1 b2 b3 b4 d0 d1 d2 d3 : UInt8) :
    Format.write4 (pre ++ b0 :: b1 :: b2 :: b3 :: b4 :: rest) (pre.length + 1) d0 d1 d2 d3 =
      pre ++ b0 :: d0 :: d1 :: d2 :: d3 :: rest := by
  unfold Format.write4
  have h1 : pre.length + 1 = pre.length + 1 := rfl
  have h2 : pre.length + 1 + 1 = pre.length + 2 := by omega
  have h3 : pre.length + 1 + 2 = pre.length + 3 := by omega
  have h4 : pre.length + 1 + 3 = pre.length + 4 := by omega
  rw [h2, h3, h4]
  rw [list_set_append_right pre (b0 :: b1 :: b2 :: b3 :: b4 :: rest) 1 d0]
  rw [list_set_append_right pre _ 2 d1]
  rw [list_set_append_right pre _ 3 d2]
  rw [list_set_append_right pre _ 4 d3]
  rfl

private theorem rel32Bytes?_eq (loadBase target : UInt64) (off : Nat) :
    rel32Bytes? loadBase target off =
      let nextRip : Int := (loadBase.toNat + off + 5 : Nat)
      let tgt : Int := target.toNat
      let delta : Int := tgt - nextRip
      if !Format.fitsInt32 delta then none
      else
        let w := Format.int32ToU32 delta
        let b0 := UInt8.ofNat (w.toNat % 256)
        let b1 := UInt8.ofNat ((w.toNat / 256) % 256)
        let b2 := UInt8.ofNat ((w.toNat / 65536) % 256)
        let b3 := UInt8.ofNat ((w.toNat / 16777216) % 256)
        some (b0, b1, b2, b3) := by
  unfold rel32Bytes? Format.fitsInt32 Format.int32ToU32
  dsimp only
  by_cases hle : loadBase.toNat + off + 5 ≤ target.toNat
  · simp only [hle, ↓reduceIte]
    have hge : ((target.toNat : Int) - ((loadBase.toNat + off + 5 : Nat) : Int)) ≥ 0 := by omega
    by_cases hlt : target.toNat - (loadBase.toNat + off + 5) < 2147483648
    · have hfit :
        (decide (-(2 ^ 31 : Int) ≤ (target.toNat : Int) - ↑(loadBase.toNat + off + 5)) &&
         decide ((target.toNat : Int) - ↑(loadBase.toNat + off + 5) < (2 ^ 31 : Int))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      have htoNat :
        ((target.toNat : Int) - ↑(loadBase.toNat + off + 5)).toNat =
          target.toNat - (loadBase.toNat + off + 5) := by omega
      simp only [hlt, ↓reduceIte, hfit, Bool.not_true, Bool.false_eq_true, hge, htoNat]
    · have hfit :
        (decide (-(2 ^ 31 : Int) ≤ (target.toNat : Int) - ↑(loadBase.toNat + off + 5)) &&
         decide ((target.toNat : Int) - ↑(loadBase.toNat + off + 5) < (2 ^ 31 : Int))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        right
        omega
      simp only [hlt, ↓reduceIte, hfit, Bool.not_false]
  · simp only [hle, ↓reduceIte]
    have hnotge : ¬ (((target.toNat : Int) - ((loadBase.toNat + off + 5 : Nat) : Int)) ≥ 0) := by
      omega
    by_cases hneg : (loadBase.toNat + off + 5) - target.toNat ≤ 2147483648
    · have hfit :
        (decide (-(2 ^ 31 : Int) ≤ (target.toNat : Int) - ↑(loadBase.toNat + off + 5)) &&
         decide ((target.toNat : Int) - ↑(loadBase.toNat + off + 5) < (2 ^ 31 : Int))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      have hnegToNat :
        (-((target.toNat : Int) - ↑(loadBase.toNat + off + 5))).toNat =
          (loadBase.toNat + off + 5) - target.toNat := by omega
      have hpow32 : (2 ^ 32 : Int).toNat = 4294967296 := rfl
      simp only [hneg, ↓reduceIte, hfit, Bool.not_true, Bool.false_eq_true, hnotge, hnegToNat, hpow32]
    · have hfit :
        (decide (-(2 ^ 31 : Int) ≤ (target.toNat : Int) - ↑(loadBase.toNat + off + 5)) &&
         decide ((target.toNat : Int) - ↑(loadBase.toNat + off + 5) < (2 ^ 31 : Int))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left
        omega
      simp only [hneg, ↓reduceIte, hfit, Bool.not_false]

private theorem patchRelocsFrom_eq (loadBase : UInt64) (stubTable : StubId → UInt64)
    (rs : List StubReloc) :
    ∀ (cur : Nat) (acc rem : List UInt8),
      acc.length = cur →
      Format.relocsStrictlyDisjoint rs = true →
      relocsHeadGe cur rs →
      patchRelocsFrom loadBase stubTable cur acc rem rs =
        Format.patchRelocsList loadBase stubTable (List.reverseAux acc rem) rs := by
  induction rs with
  | nil =>
    intro cur acc rem _ _ _
    rfl
  | cons r rs ih =>
    intro cur acc rem hlen hdisj hle
    dsimp only [relocsHeadGe] at hle
    have hnotlt : ¬ (r.textOffset.toNat < cur) := by omega
    unfold patchRelocsFrom Format.patchRelocsList
    simp only [hnotlt, ↓reduceIte]
    cases hsp : splitAtAcc (r.textOffset.toNat - cur) acc rem with
    | none =>
      have hshort : rem.length < r.textOffset.toNat - cur :=
        (splitAtAcc_none_iff (r.textOffset.toNat - cur) acc rem).mp hsp
      have htextLen : (List.reverseAux acc rem).length < r.textOffset.toNat := by
        rw [List.reverseAux_eq, List.length_append, List.length_reverse, hlen]
        omega
      have hdropNil : (List.reverseAux acc rem).drop r.textOffset.toNat = [] := by
        rw [List.drop_eq_nil_iff]
        omega
      have hcanon : Format.relocSiteCanonical (List.reverseAux acc rem) r = false := by
        rw [relocSiteCanonical_of_drop, hdropNil]
        rfl
      dsimp only
      unfold Format.patchOneReloc
      rw [hcanon]
      rfl
    | some p =>
      rcases p with ⟨acc', rem'⟩
      obtain ⟨hlen', hrev'⟩ := splitAtAcc_some_props (r.textOffset.toNat - cur) acc rem acc' rem' hsp
      have hpreLen : acc'.reverse.length = r.textOffset.toNat := by
        rw [List.length_reverse, hlen', hlen]
        omega
      have htextEq : List.reverseAux acc rem = acc'.reverse ++ rem' := by
        rw [← hrev', List.reverseAux_eq]
      have hdropEq : (List.reverseAux acc rem).drop r.textOffset.toNat = rem' := by
        rw [htextEq, ← hpreLen, List.drop_left]
      have hcanonEq : Format.relocSiteCanonical (List.reverseAux acc rem) r =
          isCanonicalPrefix rem' := by
        rw [relocSiteCanonical_of_drop, hdropEq]
      dsimp only
      cases rem' with
      | nil =>
        unfold Format.patchOneReloc
        rw [hcanonEq]
        rfl
      | cons b0 l1 =>
        cases l1 with
        | nil =>
          unfold Format.patchOneReloc
          rw [hcanonEq]
          rfl
        | cons b1 l2 =>
          cases l2 with
          | nil =>
            unfold Format.patchOneReloc
            rw [hcanonEq]
            rfl
          | cons b2 l3 =>
            cases l3 with
            | nil =>
              unfold Format.patchOneReloc
              rw [hcanonEq]
              rfl
            | cons b3 l4 =>
              cases l4 with
              | nil =>
                unfold Format.patchOneReloc
                rw [hcanonEq]
                rfl
              | cons b4 rest =>
                dsimp only [isCanonicalPrefix] at hcanonEq
                dsimp only
                cases hsite : (b0 == Format.callRel32Opcode && b1 == 0 && b2 == 0 && b3 == 0 && b4 == 0) with
                | false =>
                  rw [hsite] at hcanonEq
                  unfold Format.patchOneReloc
                  rw [hcanonEq]
                  rfl
                | true =>
                  rw [hsite] at hcanonEq
                  simp only [↓reduceIte]
                  unfold Format.patchOneReloc
                  rw [hcanonEq]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  rw [rel32Bytes?_eq loadBase (stubTable r.stub) r.textOffset.toNat]
                  dsimp only
                  cases hfit : Format.fitsInt32 ((stubTable r.stub).toNat - ↑(loadBase.toNat + r.textOffset.toNat + 5)) with
                  | false =>
                    simp
                  | true =>
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hlenNext : (UInt8.ofNat ((Format.int32ToU32 ((stubTable r.stub).toNat - ↑(loadBase.toNat + r.textOffset.toNat + 5))).toNat / 16777216 % 256) ::
                        UInt8.ofNat ((Format.int32ToU32 ((stubTable r.stub).toNat - ↑(loadBase.toNat + r.textOffset.toNat + 5))).toNat / 65536 % 256) ::
                        UInt8.ofNat ((Format.int32ToU32 ((stubTable r.stub).toNat - ↑(loadBase.toNat + r.textOffset.toNat + 5))).toNat / 256 % 256) ::
                        UInt8.ofNat ((Format.int32ToU32 ((stubTable r.stub).toNat - ↑(loadBase.toNat + r.textOffset.toNat + 5))).toNat % 256) ::
                        b0 :: acc').length = r.textOffset.toNat + 5 := by
                      simp only [List.length_cons]
                      omega
                    obtain ⟨hdisj', hle'⟩ := relocsStrictlyDisjoint_tail hdisj
                    rw [ih (r.textOffset.toNat + 5) _ rest hlenNext hdisj' hle']
                    congr 1
                    rw [htextEq, ← hpreLen, write4_append_site]
                    simp [List.reverseAux_eq, List.append_assoc]

theorem patchImageTextFast_eq (loadBase : UInt64) (stubTable : StubId → UInt64)
    (img : IxSipImage) :
    patchImageTextFast loadBase stubTable img =
      Format.patchImageText loadBase stubTable img := by
  unfold patchImageTextFast Format.patchImageText
  rw [validateImageFast_eq]
  cases hval : Format.validateImage img with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdisj : Format.relocsStrictlyDisjoint img.relocs = true := by
      unfold Format.validateImage at hval
      simp only [Bool.and_eq_true] at hval
      exact hval.1.2
    unfold patchRelocsFast
    have h := patchRelocsFrom_eq loadBase stubTable img.relocs 0 [] img.text rfl hdisj
      (by cases img.relocs <;> simp [relocsHeadGe])
    simpa [List.reverseAux] using h

/-! ## Part 2: Exact Bit-Exact Boundary ABI (`IxOS/tender/native_monitor_abi.h`) -/

/-- 64-bit unsigned word split into two `< 2^32` immediate `Nat` halves across the C <-> IxCC ABI. -/
structure Word64 where
  hi : Nat
  lo : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Monitor initialization configuration passed from C to `nativeMonitorInit`. -/
structure NativeInitCfg where
  numCores    : Nat
  numSlabs    : Nat
  sipQuota    : Nat
  devUnsigned : Nat
  windowBase  : Word64
  poolBase    : Word64
  vkW0        : Word64
  vkW1        : Word64
  vkW2        : Word64
  vkW3        : Word64
  deriving Repr, Inhabited

/-- Events delivered by the C platform tender into `nativeMonitorStep`. -/
inductive NativeEvent where
  | rpc (reqId : Word64) (kind coreId sipId : Nat)
        (a0 a1 a2 a3 a4 a5 : Word64) (payload : List UInt8)
  | fileRes (ok : Nat) (bytes : List UInt8)
  | blake3Res (w0 w1 w2 w3 : Word64)
  | loadBaseRes (loadBase : Word64)
  | mapRes (ok : Nat)
  | prepareRes (ok : Nat)
  | verifyProofRes (ok : Nat)
  deriving Repr, Inhabited

/-- Synchronous hardware side-effects emitted by the Monitor for the tender to apply. -/
inductive HwEffect where
  | slabProtect  (slabIdx protMode scrub : Nat)
  | setFsHolder  (hasHolder sipId : Nat)
  | destroySip   (sipId : Nat)
  | setNetHolder (hasHolder sipId : Nat)
  | setGpuHolder (hasHolder sipId : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Next host action requested by `nativeMonitorStep` (either a final `.reply` or a
synchronous platform-tender continuation request). -/
inductive NativeAction where
  | reply (reqId : Word64) (errNeg statusMag : Nat) (r0 r1 r2 : Word64)
          (text : List UInt8) (wakeWorkers stop : Nat)
  | readFile (path : List UInt8)
  | blake3 (bytes : List UInt8)
  | nextLoadBase (dummy : Nat)
  | mapModule (loadBase : Word64) (patchedText rodata : List UInt8)
  | prepareSip (sipId : Nat) (entryAddr initAddr regionBase : Word64)
               (stackSize : Nat) (a0 a1 a2 a3 a4 : Word64)
               (entryKind : Nat) (argBlob : List UInt8)
  | verifyProof (proofTag : Nat)
                (codeHashW0 codeHashW1 codeHashW2 codeHashW3 : Word64)
                (vkW0 vkW1 vkW2 vkW3 : Word64)
                (claim proof : List UInt8)
  deriving Repr, Inhabited

/-- Whether an in-flight code load originated from `ixosctl LOAD` or `REQ_LOAD_CODE`. -/
inductive LoadOrigin where
  | ctl
  | rpc (caller : SipId)
  deriving BEq, DecidableEq, Inhabited

/-- Whether an in-flight single-SIP spawn originated from `ixosctl` or a worker RPC. -/
inductive SpawnOrigin where
  | ctl
  | rpc
  deriving BEq, DecidableEq, Inhabited

/-- Which unique host-driver `IoCap` holder must be re-synchronized on spawn rollback. -/
inductive HolderSync where
  | none
  | fs
  | net
  | gpu
  deriving BEq, DecidableEq, Inhabited

/-- Explicit first-order continuation state for multi-step host-assisted operations. -/
inductive PendingOp where
  | idle
  | waitLoadFile (reqId : Word64) (path : List UInt8)
  | waitLoadBlake3 (reqId : Word64) (origin : LoadOrigin) (img : IxSipImage)
  | waitLoadBase (reqId : Word64) (origin : LoadOrigin) (img : IxSipImage) (codeHash : Digest)
  | waitLoadVerifyProof (reqId : Word64) (origin : LoadOrigin) (img : IxSipImage)
                        (codeHash : Digest) (loadBaseW : Word64)
  | waitLoadMap (reqId : Word64) (origin : LoadOrigin) (mod : CodeModule)
                (cache' : AdmissionCache) (initOffset : UInt32) (loadBase : UInt64)
  | waitPrepareSingle (reqId : Word64) (origin : SpawnOrigin)
                      (childSid ctxSlabId : Nat) (okMsg errMsg : List UInt8) (holderSync : HolderSync)
  | waitPreparePair1 (reqId : Word64) (sid1 sid2 ctx1 ctx2 : Nat)
                     (prep2 : NativeAction) (okMsg errMsg : List UInt8) (holderSync : HolderSync)
  | waitPreparePair2 (reqId : Word64) (sid1 sid2 ctx1 ctx2 : Nat)
                     (okMsg errMsg : List UInt8) (holderSync : HolderSync)
  deriving Inhabited

/-- Complete persistent state of the self-hosted IxOS Native Monitor. -/
structure DaemonState where
  st            : MonitorState
  cache         : AdmissionCache
  policy        : AdmissionPolicy
  windowBase    : UInt64
  poolBase      : UInt64
  numSlabs      : Nat
  numCores      : Nat
  yieldCount    : Nat := 0
  dispatchCount : Nat := 0
  initOffsets   : List (CodeId × UInt32) := []
  ctxSlabs      : List (SipId × SlabId) := []
  pending       : PendingOp := .idle
  deriving Inhabited

/-- Result returned by `nativeMonitorStep` across the C <-> IxCC ABI. -/
structure NativeStepRes where
  state   : DaemonState
  effects : List HwEffect
  action  : NativeAction
  deriving Inhabited

/-! ## Part 3: Pure-Ix Byte, Hex, Decimal & ABI Helpers -/

private def slabBytes : Nat := 65536

private def protNone : Nat := 0
private def protRead : Nat := 1
private def protRW   : Nat := 2

private def reqDispatch    : Nat := 1
private def reqYield       : Nat := 2
private def reqSlabAlloc   : Nat := 3
private def reqSlabFree    : Nat := 4
private def reqIpcSend     : Nat := 5
private def reqIpcRecv     : Nat := 6
private def reqFreezeArena : Nat := 7
private def reqDropArena   : Nat := 8
private def reqExitSip     : Nat := 9
private def reqLookupEntry : Nat := 10
private def reqSpawn       : Nat := 11
private def reqKillSip     : Nat := 12
private def reqLoadCode    : Nat := 13
private def reqOpenChan    : Nat := 14
private def reqSpawnTyped  : Nat := 15
private def reqIpcRecvAny  : Nat := 16
private def reqOpenChanPeer : Nat := 17
private def reqDropCaps    : Nat := 18
private def reqMonitorStats : Nat := 19
private def reqGpuPinSlab   : Nat := 20
private def reqGpuUnpinSlab : Nat := 21
private def reqNetPinSlab   : Nat := 22
private def reqNetUnpinSlab : Nat := 23
private def reqCtlLine     : Nat := 100
private def reqShutdown    : Nat := 255

private def Word64.zero : Word64 := { hi := 0, lo := 0 }

private def Word64.toUInt64 (w : Word64) : UInt64 :=
  ((UInt64.ofNat w.hi) <<< 32) ||| ((UInt64.ofNat w.lo) &&& 0xFFFFFFFF)

private def Word64.ofUInt64 (v : UInt64) : Word64 :=
  { hi := (v >>> 32).toNat, lo := (v &&& 0xFFFFFFFF).toNat }

private def Word64.ofNat (n : Nat) : Word64 :=
  Word64.ofUInt64 (UInt64.ofNat n)

private def Word64.toNat (w : Word64) : Nat :=
  w.toUInt64.toNat

private def Word64.isAllOnes (w : Word64) : Bool :=
  w.hi == 4294967295 && w.lo == 4294967295

/-- Zero-extern projection from a Lean `String` to its raw UTF-8 `List UInt8`
(used only for dynamic `reason : String` values returned by `MonitorState.step` / `admitImageFast`). -/
private def strBytes (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-- Compact 7-bit packed ASCII string cell (8 ASCII chars per 56-bit immediate `UInt64`)
so constant monitor messages never bloat ANF globals in `IxCC`. -/
private inductive PackStr where
  | nil
  | w1 (a : UInt64)
  | w2 (a b : UInt64)
  | w4 (a b c d : UInt64)
  | w8 (a b c d e f g h : UInt64) (rest : PackStr)
  | w16 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (rest : PackStr)

private def unpackWGo : Nat → UInt64 → List UInt8 → List UInt8
  | 0, _, accRev => accRev
  | k + 1, w, accRev =>
    if w == 0 then accRev
    else unpackWGo k (w >>> 7) ((w &&& 0x7F).toUInt8 :: accRev)

private def unpack4 (a b c d : UInt64) (accRev : List UInt8) : List UInt8 :=
  unpackWGo 8 d (unpackWGo 8 c (unpackWGo 8 b (unpackWGo 8 a accRev)))

private def unpackPackRev (accRev : List UInt8) : PackStr → List UInt8
  | .nil => accRev
  | .w1 a => unpackWGo 8 a accRev
  | .w2 a b => unpackWGo 8 b (unpackWGo 8 a accRev)
  | .w4 a b c d => unpack4 a b c d accRev
  | .w8 a b c d e f g h rest =>
    unpackPackRev (unpack4 e f g h (unpack4 a b c d accRev)) rest
  | .w16 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 rest =>
    let r1 := unpack4 a4 a5 a6 a7 (unpack4 a0 a1 a2 a3 accRev)
    let r2 := unpack4 b4 b5 b6 b7 (unpack4 b0 b1 b2 b3 r1)
    unpackPackRev r2 rest

private def unpackBytes (p : PackStr) : List UInt8 :=
  List.reverseAux (unpackPackRev [] p) []

-- Compile-time elaboration helpers (expanded away before kernel / Ixon sees any term).
private def packOneWord (bs : List UInt8) : UInt64 :=
  let rec go (sh acc : UInt64) : List UInt8 → UInt64
    | [] => acc
    | b :: rest => go (sh + 7) (acc ||| ((b.toUInt64 &&& 0x7F) <<< sh)) rest
  go 0 0 bs

private def packBytesToWords : List UInt8 → List UInt64
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    packOneWord [b0, b1, b2, b3, b4, b5, b6, b7] :: packBytesToWords rest
  | rem => [packOneWord rem]

private def checkAsciiNonNul : List UInt8 → Bool
  | [] => true
  | b :: rest => (b != 0 && b < 128) && checkAsciiNonNul rest

private def mkNumTerm (v : UInt64) : Lean.TSyntax `term :=
  Lean.Syntax.mkNumLit (toString v.toNat)

private def mkPackSyntax : List UInt64 → Lean.MacroM (Lean.TSyntax `term)
  | [] => `(PackStr.nil)
  | [a] => `(PackStr.w1 $(mkNumTerm a))
  | [a, b] => `(PackStr.w2 $(mkNumTerm a) $(mkNumTerm b))
  | [a, b, c] => `(PackStr.w4 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) 0)
  | [a, b, c, d] => `(PackStr.w4 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d))
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => do
    let r ← mkPackSyntax rest
    `(PackStr.w16 $(mkNumTerm a0) $(mkNumTerm a1) $(mkNumTerm a2) $(mkNumTerm a3)
                  $(mkNumTerm a4) $(mkNumTerm a5) $(mkNumTerm a6) $(mkNumTerm a7)
                  $(mkNumTerm b0) $(mkNumTerm b1) $(mkNumTerm b2) $(mkNumTerm b3)
                  $(mkNumTerm b4) $(mkNumTerm b5) $(mkNumTerm b6) $(mkNumTerm b7) $r)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest => do
    let r ← mkPackSyntax rest
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) $(mkNumTerm g) $(mkNumTerm h) $r)
  | [a, b, c, d, e] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) 0 0 0 PackStr.nil)
  | [a, b, c, d, e, f] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) 0 0 PackStr.nil)
  | [a, b, c, d, e, f, g] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) $(mkNumTerm g) 0 PackStr.nil)

local syntax:max "pb!" str : term
local macro_rules
  | `(pb! $s:str) => do
    let bs := s.getString.toByteArray.data.toList
    if !checkAsciiNonNul bs then
      Lean.Macro.throwError "pb! requires non-NUL 7-bit ASCII string"
    let p ← mkPackSyntax (packBytesToWords bs)
    `(unpackBytes $p)

private def natToBytesGo : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | k + 1, n, acc =>
    let d := UInt8.ofNat (48 + n % 10)
    if n < 10 then d :: acc
    else natToBytesGo k (n / 10) (d :: acc)

private def natToBytes (n : Nat) : List UInt8 :=
  natToBytesGo 32 n []

private def hexNibbleByte (nib : UInt64) : UInt8 :=
  let n := nib.toNat
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

private def u64ToHex16Go : Nat → UInt64 → List UInt8 → List UInt8
  | 0, _, acc => acc
  | k + 1, x, acc => u64ToHex16Go k (x >>> 4) (hexNibbleByte (x &&& 0xF) :: acc)

private def u64ToHex16Bytes (v : UInt64) : List UInt8 :=
  u64ToHex16Go 16 v []

private def digestToHexBytes (d : Digest) : List UInt8 :=
  u64ToHex16Bytes d.w0 ++ u64ToHex16Bytes d.w1 ++
  u64ToHex16Bytes d.w2 ++ u64ToHex16Bytes d.w3

private def hexDigitByte? (b : UInt8) : Option UInt64 :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30).toUInt64
  else if 0x61 ≤ b && b ≤ 0x66 then some (10 + (b - 0x61).toUInt64)
  else if 0x41 ≤ b && b ≤ 0x46 then some (10 + (b - 0x41).toUInt64)
  else none

private def parseHexN : Nat → UInt64 → List UInt8 → Option (UInt64 × List UInt8)
  | 0, acc, rest => some (acc, rest)
  | n + 1, acc, b :: rest =>
    match hexDigitByte? b with
    | none => none
    | some d => parseHexN n ((acc <<< 4) ||| d) rest
  | _ + 1, _, [] => none

private def parseDigestHexBytes? (raw : List UInt8) : Option Digest :=
  let s :=
    match raw with
    | 0x30 :: 0x78 :: rest => rest
    | 0x30 :: 0x58 :: rest => rest
    | _ => raw
  match parseHexN 16 0 s with
  | none => none
  | some (w0, r1) =>
    match parseHexN 16 0 r1 with
    | none => none
    | some (w1, r2) =>
      match parseHexN 16 0 r2 with
      | none => none
      | some (w2, r3) =>
        match parseHexN 16 0 r3 with
        | none => none
        | some (w3, r4) =>
          if r4.isEmpty then some { w0, w1, w2, w3 } else none

private def parseNatBytesGo (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: rest =>
    if 0x30 ≤ b && b ≤ 0x39 then
      parseNatBytesGo (acc * 10 + (b - 0x30).toNat) rest
    else none

private def parseNatBytes? : List UInt8 → Option Nat
  | [] => none
  | bs => parseNatBytesGo 0 bs

private def joinBytes (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => appendFast x (sep :: joinBytes sep xs)

private def isAsciiWs (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D || b == 0x0B || b == 0x0C

private def dropLeadingWs : List UInt8 → List UInt8
  | b :: rest => if isAsciiWs b then dropLeadingWs rest else b :: rest
  | [] => []

private def trimAsciiBytes (bs : List UInt8) : List UInt8 :=
  List.reverseAux (dropLeadingWs (List.reverseAux (dropLeadingWs bs) [])) []

private def splitSpacesGo (cur : List UInt8) (acc : List (List UInt8)) :
    List UInt8 → List (List UInt8)
  | [] =>
    let acc' := if cur.isEmpty then acc else List.reverseAux cur [] :: acc
    List.reverseAux acc' []
  | b :: rest =>
    if b == 0x20 then
      let acc' := if cur.isEmpty then acc else List.reverseAux cur [] :: acc
      splitSpacesGo [] acc' rest
    else
      splitSpacesGo (b :: cur) acc rest

private def tokenizeCtlLine (bs : List UInt8) : List (List UInt8) :=
  splitSpacesGo [] [] (trimAsciiBytes bs)

private def takeU64LE (bs : List UInt8) : UInt64 × List UInt8 :=
  let (b0, r0) := match bs with | b :: r => (b, r) | [] => (0, [])
  let (b1, r1) := match r0 with | b :: r => (b, r) | [] => (0, [])
  let (b2, r2) := match r1 with | b :: r => (b, r) | [] => (0, [])
  let (b3, r3) := match r2 with | b :: r => (b, r) | [] => (0, [])
  let (b4, r4) := match r3 with | b :: r => (b, r) | [] => (0, [])
  let (b5, r5) := match r4 with | b :: r => (b, r) | [] => (0, [])
  let (b6, r6) := match r5 with | b :: r => (b, r) | [] => (0, [])
  let (b7, r7) := match r6 with | b :: r => (b, r) | [] => (0, [])
  let v : UInt64 :=
    b0.toUInt64 |||
    (b1.toUInt64 <<< 8) |||
    (b2.toUInt64 <<< 16) |||
    (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) |||
    (b5.toUInt64 <<< 40) |||
    (b6.toUInt64 <<< 48) |||
    (b7.toUInt64 <<< 56)
  (v, r7)

private def takeDigest (bs : List UInt8) : Digest × List UInt8 :=
  let (w0, r1) := takeU64LE bs
  let (w1, r2) := takeU64LE r1
  let (w2, r3) := takeU64LE r2
  let (w3, r4) := takeU64LE r3
  ({ w0, w1, w2, w3 }, r4)

private def bytesToDigest (bs : List UInt8) : Digest :=
  (takeDigest bs).1

private def parseU64LEListGo (acc : List Nat) : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let v : UInt64 :=
      b0.toUInt64 |||
      (b1.toUInt64 <<< 8) |||
      (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) |||
      (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) |||
      (b7.toUInt64 <<< 56)
    parseU64LEListGo (v.toNat :: acc) rest
  | _ => List.reverseAux acc []

private def parseU64LEList (bs : List UInt8) : List Nat :=
  parseU64LEListGo [] bs

private def nthU64 : List UInt64 → Nat → UInt64
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthU64 xs n

private def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthNat xs n

private def fmtEntryKind : EntryKind → List UInt8
  | .pure        => pb! "IxOS.EntryKind.pure"
  | .monadic     => pb! "IxOS.EntryKind.monadic"
  | .monadicStep => pb! "IxOS.EntryKind.monadicStep"
  | .actor       => pb! "IxOS.EntryKind.actor"

private def fmtKillReason : KillReason → List UInt8
  | .oom           => pb! "IxOS.KillReason.oom"
  | .stackOverflow => pb! "IxOS.KillReason.stackOverflow"
  | .trap          => pb! "IxOS.KillReason.trap"
  | .fuelPolicy    => pb! "IxOS.KillReason.fuelPolicy"
  | .monitorKill   => pb! "IxOS.KillReason.monitorKill"

private def fmtNatListGo : List Nat → List UInt8
  | [] => []
  | [x] => natToBytes x
  | x :: xs => natToBytes x ++ pb! ", " ++ fmtNatListGo xs

private def fmtSipState : SipState → List UInt8
  | .runnable => pb! "IxOS.SipState.runnable"
  | .running c => pb! "IxOS.SipState.running " ++ natToBytes c
  | .blockedRecv c => pb! "IxOS.SipState.blockedRecv " ++ natToBytes c
  | .blockedRecvAny cs =>
    pb! "IxOS.SipState.blockedRecvAny [" ++ fmtNatListGo cs ++ pb! "]"
  | .blockedSend c => pb! "IxOS.SipState.blockedSend " ++ natToBytes c
  | .exited code => pb! "IxOS.SipState.exited " ++ natToBytes code.toNat
  | .killed r =>
    pb! "IxOS.SipState.killed (" ++ fmtKillReason r ++ pb! ")"

/-! ## Part 4: Shared Monitor Helpers & Hardware Effect Builders -/

private def slabIdOfAddr (poolBase : UInt64) (numSlabs : Nat) (addr : UInt64) : Option SlabId :=
  if addr < poolBase then none
  else
    let rel := addr - poolBase
    let sid := (rel >>> 16).toNat
    if sid < numSlabs && (rel &&& 65535) == 0 then some sid else none

private def slabAddrOfId (poolBase : UInt64) (sid : SlabId) : UInt64 :=
  poolBase + UInt64.ofNat (sid * slabBytes)

private def arenaBaseAddr (st : MonitorState) (poolBase : UInt64) (aid : ArenaId) : UInt64 :=
  match st.mem.findArena? aid with
  | some a =>
    match a.slabs.head? with
    | some sid => slabAddrOfId poolBase sid
    | none => 0
  | none => 0

private def stubAddr (windowBase : UInt64) (s : StubId) : UInt64 :=
  windowBase + UInt64.ofNat (16 * s.toUInt8.toNat)

private def computeInitAddr (initOffsets : List (CodeId × UInt32))
    (mod : CodeModule) (entry : EntrySpec) (allowZeroInit : Bool) : UInt64 :=
  let initOff := (initOffsets.find? (fun p => p.1 == mod.id)).map (·.2) |>.getD 0
  if initOff != entry.textOffset && (allowZeroInit || initOff != 0) then
    mod.codeBase + UInt64.ofNat initOff.toNat
  else 0

private def slabReclaimEffect (sOld sNew : Slab) : Option HwEffect :=
  if sNew.owner == .free then
    if sOld.owner != .free then some (.slabProtect sNew.id protRW 1) else none
  else
    match sOld.owner, sNew.owner with
    | .netDma _ _ _, .sipPrivate _ _ => some (.slabProtect sNew.id protRW 0)
    | _, _ => none

private def syncFreedSlabsGo (oldPool : MemPool) :
    List Slab → List Slab → List HwEffect → List HwEffect
  | sOld :: olds, sNew :: news, acc =>
    let eff? :=
      if sOld.id == sNew.id then slabReclaimEffect sOld sNew
      else
        match oldPool.findSlab? sNew.id with
        | some sO => slabReclaimEffect sO sNew
        | none => none
    let acc' := match eff? with | some e => e :: acc | none => acc
    syncFreedSlabsGo oldPool olds news acc'
  | [], sNew :: news, acc =>
    let eff? :=
      match oldPool.findSlab? sNew.id with
      | some sO => slabReclaimEffect sO sNew
      | none => none
    let acc' := match eff? with | some e => e :: acc | none => acc
    syncFreedSlabsGo oldPool [] news acc'
  | _, [], acc => List.reverseAux acc []

private def syncFreedSlabsEffects (oldSt newSt : MonitorState) : List HwEffect :=
  syncFreedSlabsGo oldSt.mem oldSt.mem.slabs newSt.mem.slabs []

private def syncFsHolderEffect (st : MonitorState) : HwEffect :=
  match st.fsMountHolder with
  | some sid => .setFsHolder 1 sid
  | none     => .setFsHolder 0 0

private def syncNetHolderEffect (st : MonitorState) : HwEffect :=
  match st.netHolder with
  | some sid => .setNetHolder 1 sid
  | none     => .setNetHolder 0 0

private def syncGpuHolderEffect (st : MonitorState) : HwEffect :=
  match st.gpuHolder with
  | some sid => .setGpuHolder 1 sid
  | none     => .setGpuHolder 0 0

private def rollbackHolderEffects (st : MonitorState) : HolderSync → List HwEffect
  | .none => []
  | .fs   => [syncFsHolderEffect st]
  | .net  => [syncNetHolderEffect st]
  | .gpu  => [syncGpuHolderEffect st]

private def mkReplyOk (reqId : Word64) (status : Nat)
    (r0 r1 r2 : UInt64) (text : List UInt8) (wake stop : Nat) : NativeAction :=
  .reply reqId 0 status (Word64.ofUInt64 r0) (Word64.ofUInt64 r1) (Word64.ofUInt64 r2)
    text wake stop

private def mkReplyErr (reqId : Word64) (errnoMag : Nat) (r0 : UInt64 := 0) : NativeAction :=
  .reply reqId 1 errnoMag (Word64.ofUInt64 r0) Word64.zero Word64.zero [] 0 0

private def mkReplyCtl (reqId : Word64) (text : List UInt8)
    (wake : Bool := false) (stop : Bool := false) : NativeAction :=
  .reply reqId 0 0 Word64.zero Word64.zero Word64.zero text
    (if wake then 1 else 0) (if stop then 1 else 0)

private def stepCtlReply (ds : DaemonState) (reqId : Word64) (text : List UInt8)
    (effects : List HwEffect := []) (wake : Bool := false) (stop : Bool := false) :
    NativeStepRes :=
  { state := { ds with pending := .idle }
    effects := effects
    action := mkReplyCtl reqId text wake stop }

private def fmtEntriesHex (entries : List EntrySpec) : List UInt8 :=
  joinBytes 0x2C (entries.map fun e => digestToHexBytes e.targetAddr)

private def fmtLoadOk (cid : CodeId) (dedup : Bool) (loadBase : UInt64)
    (entries : List EntrySpec) : List UInt8 :=
  if dedup then
    pb! "OK LOADED codeId=" ++ natToBytes cid ++
    pb! " dedup=true entries=" ++ fmtEntriesHex entries
  else
    pb! "OK LOADED codeId=" ++ natToBytes cid ++
    pb! " dedup=false loadBase=0x" ++ u64ToHex16Bytes loadBase ++
    pb! " entries=" ++ fmtEntriesHex entries

private def finishLoadError (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (msg : List UInt8) : NativeStepRes :=
  match origin with
  | .ctl => stepCtlReply ds reqId (pb! "ERR " ++ msg)
  | .rpc _ =>
    { state := { ds with pending := .idle }
      effects := []
      action := mkReplyErr reqId 13 }

private def startLoadFromBytes (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (raw : List UInt8) : NativeStepRes :=
  match decodeImageFast raw with
  | none => finishLoadError ds reqId origin (pb! "invalid .ixsip wire format")
  | some img =>
    let canon := canonicalImageBytesFast img
    { state := { ds with pending := .waitLoadBlake3 reqId origin img }
      effects := []
      action := .blake3 canon }

/-! ## Part 5: Control-Plane (`ixosctl`) Command Handlers (Factored Per Command) -/

private def parseNumericSpawnArgsGo (acc : List UInt64) :
    List (List UInt8) → Except (List UInt8) (List UInt64)
  | [] => .ok (List.reverseAux acc [])
  | s :: rest =>
    match parseNatBytes? s with
    | some n => parseNumericSpawnArgsGo (UInt64.ofNat n :: acc) rest
    | none => .error s

private def fmtPsLines (ds : DaemonState) : List UInt8 :=
  let hdr :=
    pb! "OK PS cores=" ++ natToBytes ds.numCores ++
    pb! " dispatches=" ++ natToBytes ds.dispatchCount ++
    pb! " yields=" ++ natToBytes ds.yieldCount ++
    pb! " runQueue=" ++ natToBytes ds.st.sched.runQueue.length
  let rows := ds.st.sched.sips.reverse.map fun r =>
    pb! "  sip=" ++ natToBytes r.id ++
    pb! " code=" ++ natToBytes r.codeId ++
    pb! " acc=" ++ natToBytes r.account ++
    pb! " state=" ++ fmtSipState r.state ++
    pb! " entry=" ++ digestToHexBytes r.entryAddr
  joinBytes 0x0A (hdr :: rows)

private def handleCtlMemstat (ds : DaemonState) (reqId : Word64) : NativeStepRes :=
  let total := ds.st.mem.slabs.length
  let free := ds.st.mem.freeSlabCount
  let frozen := (ds.st.mem.slabs.filter fun s =>
    match s.owner with | .frozenArena _ => true | _ => false).length
  let transit := (ds.st.mem.slabs.filter fun s =>
    match s.owner with | .inTransit _ => true | _ => false).length
  let netDma := (ds.st.mem.slabs.filter fun s =>
    match s.owner with | .netDma _ _ _ => true | _ => false).length
  let gpuDma := (ds.st.mem.slabs.filter fun s =>
    match s.owner with | .gpuDma _ _ _ => true | _ => false).length
  let priv := total - free - frozen - transit - netDma - gpuDma
  let msg :=
    pb! "OK MEMSTAT totalSlabs=" ++ natToBytes total ++
    pb! " free=" ++ natToBytes free ++
    pb! " private=" ++ natToBytes priv ++
    pb! " frozen=" ++ natToBytes frozen ++
    pb! " inTransit=" ++ natToBytes transit ++
    pb! " arenas=" ++ natToBytes ds.st.mem.arenas.length ++
    pb! " channels=" ++ natToBytes ds.st.ipc.channels.length ++
    pb! " modules=" ++ natToBytes ds.st.codeModules.length ++
    pb! " netDma=" ++ natToBytes netDma ++
    pb! " gpuDma=" ++ natToBytes gpuDma
  stepCtlReply ds reqId msg

private def handleCtlLookup (ds : DaemonState) (reqId : Word64) (arg1 : List UInt8) :
    NativeStepRes :=
  match parseDigestHexBytes? arg1 with
  | none => stepCtlReply ds reqId (pb! "ERR invalid 64-hex targetAddr")
  | some ta =>
    let (_, resp) := ds.st.step (.lookupEntry ta)
    match resp with
    | .entryFound cid e =>
      let msg :=
        pb! "OK FOUND codeId=" ++ natToBytes cid ++
        pb! " off=" ++ natToBytes e.textOffset.toNat ++
        pb! " kind=" ++ fmtEntryKind e.kind ++
        pb! " params=" ++ natToBytes e.params.length
      stepCtlReply ds reqId msg
    | .entryNotFound => stepCtlReply ds reqId (pb! "OK NOT_FOUND")
    | _ => stepCtlReply ds reqId (pb! "ERR unexpected response")

private def handleCtlKill (ds : DaemonState) (reqId : Word64) (arg1 : List UInt8) :
    NativeStepRes :=
  match parseNatBytes? arg1 with
  | some sid =>
    let (st', resp) := ds.st.step (.killSip sid .monitorKill)
    let effs := syncFreedSlabsEffects ds.st st' ++
      [syncFsHolderEffect st', syncNetHolderEffect st', syncGpuHolderEffect st', .destroySip sid]
    match resp with
    | .ok =>
      stepCtlReply { ds with st := st' } reqId
        (pb! "OK KILLED sip=" ++ natToBytes sid) effs true false
    | .rejected r =>
      stepCtlReply ds reqId (pb! "ERR " ++ strBytes r) effs false false
    | _ =>
      stepCtlReply ds reqId (pb! "ERR unexpected kill response") effs false false
  | none => stepCtlReply ds reqId (pb! "ERR usage: KILL <sipId>")

private def handleCtlKillAcc (ds : DaemonState) (reqId : Word64) (arg1 : List UInt8) :
    NativeStepRes :=
  match parseNatBytes? arg1 with
  | some acc =>
    let victims := ds.st.liveAccountSips acc
    let (st', _) := ds.st.step (.killAccount acc .monitorKill)
    let effs := syncFreedSlabsEffects ds.st st' ++
      [syncFsHolderEffect st', syncNetHolderEffect st', syncGpuHolderEffect st'] ++
      victims.map HwEffect.destroySip
    stepCtlReply { ds with st := st' } reqId
      (pb! "OK KILLED_ACCOUNT acc=" ++ natToBytes acc ++
        pb! " count=" ++ natToBytes victims.length)
      effs true false
  | none => stepCtlReply ds reqId (pb! "ERR usage: KILLACC <accountId>")

private def handleCtlAccount (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [pStr, qStr, wStr] =>
    match parseNatBytes? pStr, parseNatBytes? qStr, parseNatBytes? wStr with
    | some p, some q, some w =>
      let (st', resp) := ds.st.step (.createAccount p (Digest.ofNats p 1 2 3) none q w)
      match resp with
      | .accountCreated aid =>
        let msg :=
          pb! "OK ACCOUNT id=" ++ natToBytes aid ++
          pb! " principal=" ++ natToBytes p ++
          pb! " quota=" ++ natToBytes q
        stepCtlReply { ds with st := st' } reqId msg
      | .rejected r => stepCtlReply ds reqId (pb! "ERR " ++ strBytes r)
      | _ => stepCtlReply ds reqId (pb! "ERR unexpected response")
    | _, _, _ =>
      stepCtlReply ds reqId (pb! "ERR usage: ACCOUNT <principal> <slabQuota> <fuelWeight>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlOpenChan (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [sStr, rStr, taHex, capStr] =>
    match parseNatBytes? sStr, parseNatBytes? rStr,
          parseDigestHexBytes? taHex, parseNatBytes? capStr with
    | some s, some r, some ta, some cap =>
      let (st', resp) := ds.st.step (.openChannel s r ta cap)
      match resp with
      | .chanOpened cid =>
        let msg :=
          pb! "OK CHAN id=" ++ natToBytes cid ++
          pb! " " ++ natToBytes s ++ pb! "->" ++ natToBytes r ++
          pb! " cap=" ++ natToBytes cap
        stepCtlReply { ds with st := st' } reqId msg
      | .rejected reason => stepCtlReply ds reqId (pb! "ERR " ++ strBytes reason)
      | _ => stepCtlReply ds reqId (pb! "ERR unexpected response")
    | _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: OPENCHAN <senderSip> <recvSip> <typeAddrHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawn (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | accStr :: targetHex :: argStrs =>
    match parseNatBytes? accStr, parseDigestHexBytes? targetHex with
    | some acc, some ta =>
      match ds.st.lookupEntry? ta with
      | none => stepCtlReply ds reqId (pb! "ERR entrypoint not loaded")
      | some (mod, entry) =>
        let isStep := entry.kind == .monadicStep
        let isActor := entry.kind == .actor
        let isBlob := isStep || isActor
        let argBlob := if isBlob then joinBytes 0x0A argStrs else []
        let regArgsRes : Except (List UInt8) (List UInt64) :=
          if isBlob then .ok [] else parseNumericSpawnArgsGo [] argStrs
        match regArgsRes with
        | .error bad =>
          stepCtlReply ds reqId
            (pb! "ERR invalid numeric spawn arg '" ++ bad ++ pb! "'")
        | .ok regArgs =>
          let stackSz : Nat := if isBlob then 262144 else 65536
          let (st1, resp1) := ds.st.step (.spawnEntry none acc ta [] 10000 0 stackSz)
          match resp1 with
          | .sipSpawned childSid =>
            let (st2, resp2) := st1.step (.allocSlab childSid 1)
            match resp2 with
            | .slabAllocated ctxSlabId =>
              let regionBase := slabAddrOfId ds.poolBase ctxSlabId
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initAddr := computeInitAddr ds.initOffsets mod entry isBlob
              let a0 := nthU64 regArgs 0
              let a1 := nthU64 regArgs 1
              let a2 := if isBlob then UInt64.ofNat acc else nthU64 regArgs 2
              let a3 := nthU64 regArgs 3
              let a4 := nthU64 regArgs 4
              let kindTag : Nat := if isActor then 3 else if isStep then 2 else 0
              let okMsg :=
                pb! "OK SPAWNED sip=" ++ natToBytes childSid ++
                pb! " account=" ++ natToBytes acc ++
                pb! " codeId=" ++ natToBytes mod.id ++
                pb! " ctxSlab=" ++ natToBytes ctxSlabId
              let errMsg := pb! "ERR failed to allocate coroutine stack"
              { state :=
                  { ds with
                    st := st2
                    pending := .waitPrepareSingle reqId .ctl childSid ctxSlabId okMsg errMsg .none }
                effects := [.slabProtect ctxSlabId protRW 1]
                action := .prepareSip childSid
                  (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
                  (Word64.ofUInt64 regionBase) stackSz
                  (Word64.ofUInt64 a0) (Word64.ofUInt64 a1) (Word64.ofUInt64 a2)
                  (Word64.ofUInt64 a3) (Word64.ofUInt64 a4) kindTag argBlob }
            | .rejected reason =>
              let (stRoll, _) := st1.step (.killSip childSid .oom)
              stepCtlReply { ds with st := stRoll } reqId
                (pb! "ERR initial ctx slab failed: " ++ strBytes reason)
            | _ => stepCtlReply ds reqId (pb! "ERR unexpected slab alloc response")
          | .rejected reason =>
            stepCtlReply ds reqId (pb! "ERR spawn rejected: " ++ strBytes reason)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected spawn response")
    | _, _ =>
      stepCtlReply ds reqId (pb! "ERR usage: SPAWN <account> <targetHex64> [u64_args...]")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnPair (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [accStr, sTargetHex, rTargetHex, taHex, capStr] =>
    match parseNatBytes? accStr, parseDigestHexBytes? sTargetHex,
          parseDigestHexBytes? rTargetHex, parseDigestHexBytes? taHex,
          parseNatBytes? capStr with
    | some acc, some sTa, some rTa, some chanTa, some cap =>
      match ds.st.lookupEntry? sTa, ds.st.lookupEntry? rTa with
      | some (sMod, sEntry), some (rMod, rEntry) =>
        let sStep := sEntry.kind == .monadicStep
        let rStep := rEntry.kind == .monadicStep
        let sStackSz : Nat := if sStep then 262144 else 65536
        let rStackSz : Nat := if rStep then 262144 else 65536
        let (st1, resp1) := ds.st.step (.spawnEntry none acc sTa [] 10000 0 sStackSz)
        match resp1 with
        | .sipSpawned sSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc rTa [] 10000 0 rStackSz)
          match resp2 with
          | .sipSpawned rSid =>
            let (st3, resp3) := st2.step (.openChannel sSid rSid chanTa cap)
            match resp3 with
            | .chanOpened cid =>
              let (st4, resp4) := st3.step (.allocSlab sSid 1)
              let (st5, resp5) := st4.step (.allocSlab rSid 1)
              match resp4, resp5 with
              | .slabAllocated sCtx, .slabAllocated rCtx =>
                let sBase := slabAddrOfId ds.poolBase sCtx
                let rBase := slabAddrOfId ds.poolBase rCtx
                let sEntryAddr := sMod.codeBase + UInt64.ofNat sEntry.textOffset.toNat
                let rEntryAddr := rMod.codeBase + UInt64.ofNat rEntry.textOffset.toNat
                let sInit := computeInitAddr ds.initOffsets sMod sEntry sStep
                let rInit := computeInitAddr ds.initOffsets rMod rEntry rStep
                let chanHex := digestToHexBytes chanTa
                let prep1 : NativeAction := .prepareSip sSid
                  (Word64.ofUInt64 sEntryAddr) (Word64.ofUInt64 sInit)
                  (Word64.ofUInt64 sBase) sStackSz
                  (Word64.ofNat cid) (Word64.ofNat rSid) (Word64.ofNat acc)
                  Word64.zero Word64.zero (if sStep then 2 else 0)
                  (if sStep then chanHex else [])
                let prep2 : NativeAction := .prepareSip rSid
                  (Word64.ofUInt64 rEntryAddr) (Word64.ofUInt64 rInit)
                  (Word64.ofUInt64 rBase) rStackSz
                  (Word64.ofNat cid) (Word64.ofNat sSid) (Word64.ofNat acc)
                  Word64.zero Word64.zero (if rStep then 2 else 0)
                  (if rStep then chanHex else [])
                let okMsg :=
                  pb! "OK SPAWNPAIR sender=" ++ natToBytes sSid ++
                  pb! " receiver=" ++ natToBytes rSid ++
                  pb! " chan=" ++ natToBytes cid ++
                  pb! " cap=" ++ natToBytes cap
                let errMsg := pb! "ERR failed to allocate pair coroutine stacks"
                { state :=
                    { ds with
                      st := st5
                      pending := .waitPreparePair1 reqId sSid rSid sCtx rCtx prep2 okMsg errMsg .none }
                  effects := [.slabProtect sCtx protRW 1, .slabProtect rCtx protRW 1]
                  action := prep1 }
              | _, _ =>
                let (stK1, _) := st5.step (.killSip sSid .oom)
                let (stK2, _) := stK1.step (.killSip rSid .oom)
                let effs := syncFreedSlabsEffects st5 stK2
                stepCtlReply { ds with st := stK2 } reqId
                  (pb! "ERR pair initial ctx slab allocation failed") effs
            | .rejected r =>
              let (stK1, _) := st2.step (.killSip sSid .oom)
              let (stK2, _) := stK1.step (.killSip rSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR openChannel failed: " ++ strBytes r)
            | _ => stepCtlReply ds reqId (pb! "ERR unexpected openChannel response")
          | .rejected r =>
            let (stK, _) := st1.step (.killSip sSid .oom)
            stepCtlReply { ds with st := stK } reqId
              (pb! "ERR receiver spawn failed: " ++ strBytes r)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected receiver spawn response")
        | .rejected r =>
          stepCtlReply ds reqId (pb! "ERR sender spawn failed: " ++ strBytes r)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected sender spawn response")
      | _, _ =>
        stepCtlReply ds reqId (pb! "ERR sender or receiver entrypoint not loaded")
    | _, _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: SPAWNPAIR <acc> <senderHex64> <recvHex64> <typeHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnBidir (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match parseNatBytes? accStr, parseDigestHexBytes? aTargetHex,
          parseDigestHexBytes? bTargetHex, parseDigestHexBytes? reqTaHex,
          parseDigestHexBytes? respTaHex, parseNatBytes? capStr with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ds.st.lookupEntry? aTa, ds.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let bStep := bEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let bActor := bEntry.kind == .actor
        let aBlob := aStep || aActor
        let bBlob := bStep || bActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let bStackSz : Nat := if bBlob then 262144 else 65536
        let (st1, resp1) := ds.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 bStackSz)
          match resp2 with
          | .sipSpawned bSid =>
            let (st3, resp3) := st2.step (.openChannel aSid bSid reqTa cap)
            let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
            match resp3, resp4 with
            | .chanOpened reqCid, .chanOpened respCid =>
              let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
              let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
              match rAllocA, rAllocB with
              | .slabAllocated aCtx, .slabAllocated bCtx =>
                let aBase := slabAddrOfId ds.poolBase aCtx
                let bBase := slabAddrOfId ds.poolBase bCtx
                let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                let aInit := computeInitAddr ds.initOffsets aMod aEntry aBlob
                let bInit := computeInitAddr ds.initOffsets bMod bEntry bBlob
                let extraLines :=
                  if extraArgs.isEmpty then [] else (0x0A :: joinBytes 0x0A extraArgs)
                let bidirBlob :=
                  digestToHexBytes reqTa ++ [0x0A] ++ digestToHexBytes respTa ++ extraLines
                let aKind : Nat := if aActor then 3 else if aStep then 2 else 0
                let bKind : Nat := if bActor then 3 else if bStep then 2 else 0
                let prep1 : NativeAction := .prepareSip aSid
                  (Word64.ofUInt64 aEntryAddr) (Word64.ofUInt64 aInit)
                  (Word64.ofUInt64 aBase) aStackSz
                  (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                  Word64.zero Word64.zero aKind (if aBlob then bidirBlob else [])
                let prep2 : NativeAction := .prepareSip bSid
                  (Word64.ofUInt64 bEntryAddr) (Word64.ofUInt64 bInit)
                  (Word64.ofUInt64 bBase) bStackSz
                  (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                  Word64.zero Word64.zero bKind (if bBlob then bidirBlob else [])
                let okMsg :=
                  pb! "OK SPAWNBIDIR client=" ++ natToBytes aSid ++
                  pb! " server=" ++ natToBytes bSid ++
                  pb! " reqChan=" ++ natToBytes reqCid ++
                  pb! " respChan=" ++ natToBytes respCid
                let errMsg := pb! "ERR failed to allocate bidir coroutine stacks"
                { state :=
                    { ds with
                      st := st6
                      pending := .waitPreparePair1 reqId aSid bSid aCtx bCtx prep2 okMsg errMsg .none }
                  effects := [.slabProtect aCtx protRW 1, .slabProtect bCtx protRW 1]
                  action := prep1 }
              | _, _ =>
                let (stK1, _) := st6.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                let effs := syncFreedSlabsEffects st6 stK2
                stepCtlReply { ds with st := stK2 } reqId
                  (pb! "ERR bidir ctx slab allocation failed") effs
            | _, _ =>
              let (stK1, _) := st4.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR bidir openChannel failed")
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            stepCtlReply { ds with st := stK } reqId
              (pb! "ERR server spawn failed: " ++ strBytes r)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected server spawn response")
        | .rejected r =>
          stepCtlReply ds reqId (pb! "ERR client spawn failed: " ++ strBytes r)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected client spawn response")
      | _, _ =>
        stepCtlReply ds reqId (pb! "ERR client or server entrypoint not loaded")
    | _, _, _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: SPAWNBIDIR <acc> <clientHex64> <serverHex64> <reqTypeHex64> <respTypeHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnFs (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [accStr, fsHex] =>
    match parseNatBytes? accStr, parseDigestHexBytes? fsHex with
    | some acc, some fsTa =>
      match ds.st.lookupEntry? fsTa with
      | none => stepCtlReply ds reqId (pb! "ERR fs entrypoint not loaded")
      | some (mod, entry) =>
        let isStep := entry.kind == .monadicStep
        let isActor := entry.kind == .actor
        let isBlob := isStep || isActor
        let stackSz : Nat := if isBlob then 262144 else 131072
        let (st1, resp1) := ds.st.step (.spawnEntry none acc fsTa [] 10000 0 stackSz)
        match resp1 with
        | .sipSpawned fsSid =>
          let (st2, rGrant) := st1.step (.grantFsMount fsSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab fsSid 1)
            match rAlloc with
            | .slabAllocated fsCtx =>
              let fsBase := slabAddrOfId ds.poolBase fsCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initAddr := computeInitAddr ds.initOffsets mod entry isBlob
              let kindTag : Nat := if isActor then 3 else if isStep then 2 else 0
              let a0 := if isBlob then Word64.zero else Word64.ofNat acc
              let a2 := if isBlob then Word64.ofNat acc else Word64.zero
              let okMsg :=
                pb! "OK SPAWNFS sip=" ++ natToBytes fsSid ++
                pb! " account=" ++ natToBytes acc ++
                pb! " codeId=" ++ natToBytes mod.id
              let errMsg := pb! "ERR failed to allocate fs coroutine stack"
              { state :=
                  { ds with
                    st := st3
                    pending := .waitPrepareSingle reqId .ctl fsSid fsCtx okMsg errMsg .fs }
                effects := [.slabProtect fsCtx protRW 1, syncFsHolderEffect st3]
                action := .prepareSip fsSid
                  (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
                  (Word64.ofUInt64 fsBase) stackSz
                  a0 Word64.zero a2 Word64.zero Word64.zero kindTag [] }
            | _ =>
              let (stRoll, _) := st2.step (.killSip fsSid .oom)
              stepCtlReply { ds with st := stRoll } reqId
                (pb! "ERR fs ctx slab failed") [syncFsHolderEffect stRoll]
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip fsSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR grantFsMount rejected: " ++ strBytes reason)
          | _ =>
            let (stRoll, _) := st1.step (.killSip fsSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR unexpected grantFsMount response")
        | .rejected reason =>
          stepCtlReply ds reqId (pb! "ERR spawn fs rejected: " ++ strBytes reason)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected spawn fs response")
    | _, _ => stepCtlReply ds reqId (pb! "ERR usage: SPAWNFS <acc> <fsHex64>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnFsBidir (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match parseNatBytes? accStr, parseDigestHexBytes? aTargetHex,
          parseDigestHexBytes? bTargetHex, parseDigestHexBytes? reqTaHex,
          parseDigestHexBytes? respTaHex, parseNatBytes? capStr with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ds.st.lookupEntry? aTa, ds.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let bStep := bEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let bActor := bEntry.kind == .actor
        let aBlob := aStep || aActor
        let bBlob := bStep || bActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let bStackSz : Nat := if bBlob then 262144 else 131072
        let (st1, resp1) := ds.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 bStackSz)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantFsMount bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  let aBase := slabAddrOfId ds.poolBase aCtx
                  let bBase := slabAddrOfId ds.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInit := computeInitAddr ds.initOffsets aMod aEntry aBlob
                  let bInit := computeInitAddr ds.initOffsets bMod bEntry bBlob
                  let extraLines :=
                    if extraArgs.isEmpty then [] else (0x0A :: joinBytes 0x0A extraArgs)
                  let fsBlob :=
                    digestToHexBytes reqTa ++ [0x0A] ++ digestToHexBytes respTa
                  let clientBlob := fsBlob ++ extraLines
                  let aKind : Nat := if aActor then 3 else if aStep then 2 else 0
                  let bKind : Nat := if bActor then 3 else if bStep then 2 else 0
                  let prep1 : NativeAction := .prepareSip aSid
                    (Word64.ofUInt64 aEntryAddr) (Word64.ofUInt64 aInit)
                    (Word64.ofUInt64 aBase) aStackSz
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero aKind (if aBlob then clientBlob else [])
                  let prep2 : NativeAction := .prepareSip bSid
                    (Word64.ofUInt64 bEntryAddr) (Word64.ofUInt64 bInit)
                    (Word64.ofUInt64 bBase) bStackSz
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero bKind (if bBlob then fsBlob else [])
                  let okMsg :=
                    pb! "OK SPAWNFSBIDIR client=" ++ natToBytes aSid ++
                    pb! " fsSip=" ++ natToBytes bSid ++
                    pb! " reqChan=" ++ natToBytes reqCid ++
                    pb! " respChan=" ++ natToBytes respCid
                  let errMsg := pb! "ERR failed to allocate fs-bidir coroutine stacks"
                  { state :=
                      { ds with
                        st := st6
                        pending := .waitPreparePair1 reqId aSid bSid aCtx bCtx prep2 okMsg errMsg .fs }
                    effects := [.slabProtect aCtx protRW 1, .slabProtect bCtx protRW 1,
                                syncFsHolderEffect st6]
                    action := prep1 }
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  let effs := syncFreedSlabsEffects st6 stK2 ++ [syncFsHolderEffect stK2]
                  stepCtlReply { ds with st := stK2 } reqId
                    (pb! "ERR fs-bidir ctx slab allocation failed") effs
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                stepCtlReply { ds with st := stK2 } reqId
                  (pb! "ERR fs-bidir openChannel failed") [syncFsHolderEffect stK2]
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR grantFsMount rejected: " ++ strBytes reason)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR unexpected grantFsMount response")
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            stepCtlReply { ds with st := stK } reqId
              (pb! "ERR fs server spawn failed: " ++ strBytes r)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected fs server spawn response")
        | .rejected r =>
          stepCtlReply ds reqId (pb! "ERR client spawn failed: " ++ strBytes r)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected client spawn response")
      | _, _ =>
        stepCtlReply ds reqId (pb! "ERR client or fs server entrypoint not loaded")
    | _, _, _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: SPAWNFSBIDIR <acc> <clientHex64> <fsHex64> <reqTypeHex64> <respTypeHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnNet (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [accStr, netHex] =>
    match parseNatBytes? accStr, parseDigestHexBytes? netHex with
    | some acc, some netTa =>
      match ds.st.lookupEntry? netTa with
      | none => stepCtlReply ds reqId (pb! "ERR net entrypoint not loaded")
      | some (mod, entry) =>
        let (st1, resp1) := ds.st.step (.spawnEntry none acc netTa [] 10000 0 131072)
        match resp1 with
        | .sipSpawned netSid =>
          let (st2, rGrant) := st1.step (.grantNetDriver netSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab netSid 1)
            match rAlloc with
            | .slabAllocated netCtx =>
              let netBase := slabAddrOfId ds.poolBase netCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initAddr := computeInitAddr ds.initOffsets mod entry false
              let okMsg :=
                pb! "OK SPAWNNET sip=" ++ natToBytes netSid ++
                pb! " account=" ++ natToBytes acc ++
                pb! " codeId=" ++ natToBytes mod.id
              let errMsg := pb! "ERR failed to allocate net coroutine stack"
              { state :=
                  { ds with
                    st := st3
                    pending := .waitPrepareSingle reqId .ctl netSid netCtx okMsg errMsg .net }
                effects := [.slabProtect netCtx protRW 1, syncNetHolderEffect st3]
                action := .prepareSip netSid
                  (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
                  (Word64.ofUInt64 netBase) 131072
                  (Word64.ofNat acc) Word64.zero Word64.zero Word64.zero Word64.zero 0 [] }
            | _ =>
              let (stRoll, _) := st2.step (.killSip netSid .oom)
              stepCtlReply { ds with st := stRoll } reqId
                (pb! "ERR net ctx slab failed") [syncNetHolderEffect stRoll]
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip netSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR grantNetDriver rejected: " ++ strBytes reason)
          | _ =>
            let (stRoll, _) := st1.step (.killSip netSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR unexpected grantNetDriver response")
        | .rejected reason =>
          stepCtlReply ds reqId (pb! "ERR spawn net rejected: " ++ strBytes reason)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected spawn net response")
    | _, _ => stepCtlReply ds reqId (pb! "ERR usage: SPAWNNET <acc> <netHex64>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnNetBidir (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match parseNatBytes? accStr, parseDigestHexBytes? aTargetHex,
          parseDigestHexBytes? bTargetHex, parseDigestHexBytes? reqTaHex,
          parseDigestHexBytes? respTaHex, parseNatBytes? capStr with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ds.st.lookupEntry? aTa, ds.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let aBlob := aStep || aActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let (st1, resp1) := ds.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 131072)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantNetDriver bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  let aBase := slabAddrOfId ds.poolBase aCtx
                  let bBase := slabAddrOfId ds.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInit := computeInitAddr ds.initOffsets aMod aEntry aBlob
                  let bInit := computeInitAddr ds.initOffsets bMod bEntry false
                  let extraLines :=
                    if extraArgs.isEmpty then [] else (0x0A :: joinBytes 0x0A extraArgs)
                  let bidirBlob :=
                    digestToHexBytes reqTa ++ [0x0A] ++ digestToHexBytes respTa ++ extraLines
                  let aKind : Nat := if aActor then 3 else if aStep then 2 else 0
                  let prep1 : NativeAction := .prepareSip aSid
                    (Word64.ofUInt64 aEntryAddr) (Word64.ofUInt64 aInit)
                    (Word64.ofUInt64 aBase) aStackSz
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero aKind (if aBlob then bidirBlob else [])
                  let prep2 : NativeAction := .prepareSip bSid
                    (Word64.ofUInt64 bEntryAddr) (Word64.ofUInt64 bInit)
                    (Word64.ofUInt64 bBase) 131072
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero 0 []
                  let okMsg :=
                    pb! "OK SPAWNNETBIDIR client=" ++ natToBytes aSid ++
                    pb! " netSip=" ++ natToBytes bSid ++
                    pb! " reqChan=" ++ natToBytes reqCid ++
                    pb! " respChan=" ++ natToBytes respCid
                  let errMsg := pb! "ERR failed to allocate net-bidir coroutine stacks"
                  { state :=
                      { ds with
                        st := st6
                        pending := .waitPreparePair1 reqId aSid bSid aCtx bCtx prep2 okMsg errMsg .net }
                    effects := [.slabProtect aCtx protRW 1, .slabProtect bCtx protRW 1,
                                syncNetHolderEffect st6]
                    action := prep1 }
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  let effs := syncFreedSlabsEffects st6 stK2 ++ [syncNetHolderEffect stK2]
                  stepCtlReply { ds with st := stK2 } reqId
                    (pb! "ERR net-bidir ctx slab allocation failed") effs
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                stepCtlReply { ds with st := stK2 } reqId
                  (pb! "ERR net-bidir openChannel failed") [syncNetHolderEffect stK2]
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR grantNetDriver rejected: " ++ strBytes reason)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR unexpected grantNetDriver response")
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            stepCtlReply { ds with st := stK } reqId
              (pb! "ERR net server spawn failed: " ++ strBytes r)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected net server spawn response")
        | .rejected r =>
          stepCtlReply ds reqId (pb! "ERR client spawn failed: " ++ strBytes r)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected client spawn response")
      | _, _ =>
        stepCtlReply ds reqId (pb! "ERR client or net server entrypoint not loaded")
    | _, _, _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: SPAWNNETBIDIR <acc> <clientHex64> <netHex64> <reqTypeHex64> <respTypeHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnGpu (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | [accStr, gpuHex] =>
    match parseNatBytes? accStr, parseDigestHexBytes? gpuHex with
    | some acc, some gpuTa =>
      match ds.st.lookupEntry? gpuTa with
      | none => stepCtlReply ds reqId (pb! "ERR gpu entrypoint not loaded")
      | some (mod, entry) =>
        let (st1, resp1) := ds.st.step (.spawnEntry none acc gpuTa [] 10000 0 131072)
        match resp1 with
        | .sipSpawned gpuSid =>
          let (st2, rGrant) := st1.step (.grantGpuDevice gpuSid)
          match rGrant with
          | .ok =>
            let (st3, rAlloc) := st2.step (.allocSlab gpuSid 1)
            match rAlloc with
            | .slabAllocated gpuCtx =>
              let gpuBase := slabAddrOfId ds.poolBase gpuCtx
              let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
              let initAddr := computeInitAddr ds.initOffsets mod entry false
              let okMsg :=
                pb! "OK SPAWNGPU sip=" ++ natToBytes gpuSid ++
                pb! " account=" ++ natToBytes acc ++
                pb! " codeId=" ++ natToBytes mod.id
              let errMsg := pb! "ERR failed to allocate gpu coroutine stack"
              { state :=
                  { ds with
                    st := st3
                    pending := .waitPrepareSingle reqId .ctl gpuSid gpuCtx okMsg errMsg .gpu }
                effects := [.slabProtect gpuCtx protRW 1, syncGpuHolderEffect st3]
                action := .prepareSip gpuSid
                  (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
                  (Word64.ofUInt64 gpuBase) 131072
                  (Word64.ofNat acc) Word64.zero Word64.zero Word64.zero Word64.zero 0 [] }
            | _ =>
              let (stRoll, _) := st2.step (.killSip gpuSid .oom)
              stepCtlReply { ds with st := stRoll } reqId
                (pb! "ERR gpu ctx slab failed") [syncGpuHolderEffect stRoll]
          | .rejected reason =>
            let (stRoll, _) := st1.step (.killSip gpuSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR grantGpuDevice rejected: " ++ strBytes reason)
          | _ =>
            let (stRoll, _) := st1.step (.killSip gpuSid .oom)
            stepCtlReply { ds with st := stRoll } reqId
              (pb! "ERR unexpected grantGpuDevice response")
        | .rejected reason =>
          stepCtlReply ds reqId (pb! "ERR spawn gpu rejected: " ++ strBytes reason)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected spawn gpu response")
    | _, _ => stepCtlReply ds reqId (pb! "ERR usage: SPAWNGPU <acc> <gpuHex64>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtlSpawnGpuBidir (ds : DaemonState) (reqId : Word64)
    (rawLine : List UInt8) (rest : List (List UInt8)) : NativeStepRes :=
  match rest with
  | accStr :: aTargetHex :: bTargetHex :: reqTaHex :: respTaHex :: capStr :: extraArgs =>
    match parseNatBytes? accStr, parseDigestHexBytes? aTargetHex,
          parseDigestHexBytes? bTargetHex, parseDigestHexBytes? reqTaHex,
          parseDigestHexBytes? respTaHex, parseNatBytes? capStr with
    | some acc, some aTa, some bTa, some reqTa, some respTa, some cap =>
      match ds.st.lookupEntry? aTa, ds.st.lookupEntry? bTa with
      | some (aMod, aEntry), some (bMod, bEntry) =>
        let aStep := aEntry.kind == .monadicStep
        let aActor := aEntry.kind == .actor
        let aBlob := aStep || aActor
        let aStackSz : Nat := if aBlob then 262144 else 65536
        let (st1, resp1) := ds.st.step (.spawnEntry none acc aTa [] 10000 0 aStackSz)
        match resp1 with
        | .sipSpawned aSid =>
          let (st2, resp2) := st1.step (.spawnEntry none acc bTa [] 10000 0 131072)
          match resp2 with
          | .sipSpawned bSid =>
            let (st2g, rGrant) := st2.step (.grantGpuDevice bSid)
            match rGrant with
            | .ok =>
              let (st3, resp3) := st2g.step (.openChannel aSid bSid reqTa cap)
              let (st4, resp4) := st3.step (.openChannel bSid aSid respTa cap)
              match resp3, resp4 with
              | .chanOpened reqCid, .chanOpened respCid =>
                let (st5, rAllocA) := st4.step (.allocSlab aSid 1)
                let (st6, rAllocB) := st5.step (.allocSlab bSid 1)
                match rAllocA, rAllocB with
                | .slabAllocated aCtx, .slabAllocated bCtx =>
                  let aBase := slabAddrOfId ds.poolBase aCtx
                  let bBase := slabAddrOfId ds.poolBase bCtx
                  let aEntryAddr := aMod.codeBase + UInt64.ofNat aEntry.textOffset.toNat
                  let bEntryAddr := bMod.codeBase + UInt64.ofNat bEntry.textOffset.toNat
                  let aInit := computeInitAddr ds.initOffsets aMod aEntry aBlob
                  let bInit := computeInitAddr ds.initOffsets bMod bEntry false
                  let extraLines :=
                    if extraArgs.isEmpty then [] else (0x0A :: joinBytes 0x0A extraArgs)
                  let bidirBlob :=
                    digestToHexBytes reqTa ++ [0x0A] ++ digestToHexBytes respTa ++ extraLines
                  let aKind : Nat := if aActor then 3 else if aStep then 2 else 0
                  let prep1 : NativeAction := .prepareSip aSid
                    (Word64.ofUInt64 aEntryAddr) (Word64.ofUInt64 aInit)
                    (Word64.ofUInt64 aBase) aStackSz
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero aKind (if aBlob then bidirBlob else [])
                  let prep2 : NativeAction := .prepareSip bSid
                    (Word64.ofUInt64 bEntryAddr) (Word64.ofUInt64 bInit)
                    (Word64.ofUInt64 bBase) 131072
                    (Word64.ofNat reqCid) (Word64.ofNat respCid) (Word64.ofNat acc)
                    Word64.zero Word64.zero 0 []
                  let okMsg :=
                    pb! "OK SPAWNGPUBIDIR client=" ++ natToBytes aSid ++
                    pb! " gpuSip=" ++ natToBytes bSid ++
                    pb! " reqChan=" ++ natToBytes reqCid ++
                    pb! " respChan=" ++ natToBytes respCid
                  let errMsg := pb! "ERR failed to allocate gpu-bidir coroutine stacks"
                  { state :=
                      { ds with
                        st := st6
                        pending := .waitPreparePair1 reqId aSid bSid aCtx bCtx prep2 okMsg errMsg .gpu }
                    effects := [.slabProtect aCtx protRW 1, .slabProtect bCtx protRW 1,
                                syncGpuHolderEffect st6]
                    action := prep1 }
                | _, _ =>
                  let (stK1, _) := st6.step (.killSip aSid .oom)
                  let (stK2, _) := stK1.step (.killSip bSid .oom)
                  let effs := syncFreedSlabsEffects st6 stK2 ++ [syncGpuHolderEffect stK2]
                  stepCtlReply { ds with st := stK2 } reqId
                    (pb! "ERR gpu-bidir ctx slab allocation failed") effs
              | _, _ =>
                let (stK1, _) := st4.step (.killSip aSid .oom)
                let (stK2, _) := stK1.step (.killSip bSid .oom)
                stepCtlReply { ds with st := stK2 } reqId
                  (pb! "ERR gpu-bidir openChannel failed") [syncGpuHolderEffect stK2]
            | .rejected reason =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR grantGpuDevice rejected: " ++ strBytes reason)
            | _ =>
              let (stK1, _) := st2.step (.killSip aSid .oom)
              let (stK2, _) := stK1.step (.killSip bSid .oom)
              stepCtlReply { ds with st := stK2 } reqId
                (pb! "ERR unexpected grantGpuDevice response")
          | .rejected r =>
            let (stK, _) := st1.step (.killSip aSid .oom)
            stepCtlReply { ds with st := stK } reqId
              (pb! "ERR gpu server spawn failed: " ++ strBytes r)
          | _ => stepCtlReply ds reqId (pb! "ERR unexpected gpu server spawn response")
        | .rejected r =>
          stepCtlReply ds reqId (pb! "ERR client spawn failed: " ++ strBytes r)
        | _ => stepCtlReply ds reqId (pb! "ERR unexpected client spawn response")
      | _, _ =>
        stepCtlReply ds reqId (pb! "ERR client or gpu server entrypoint not loaded")
    | _, _, _, _, _, _ =>
      stepCtlReply ds reqId
        (pb! "ERR usage: SPAWNGPUBIDIR <acc> <clientHex64> <gpuHex64> <reqTypeHex64> <respTypeHex64> <cap>")
  | _ => stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

private def handleCtl (ds : DaemonState) (reqId : Word64) (rawLine : List UInt8) : NativeStepRes :=
  let parts := tokenizeCtlLine rawLine
  match parts with
  | [] => stepCtlReply ds reqId (pb! "ERR empty command")
  | [cmd] =>
    if cmd == pb! "PING" then
      stepCtlReply ds reqId (pb! "OK PONG")
    else if cmd == pb! "SHUTDOWN" then
      stepCtlReply ds reqId (pb! "OK SHUTTING_DOWN") [] false true
    else if cmd == pb! "PS" then
      stepCtlReply ds reqId (fmtPsLines ds)
    else if cmd == pb! "MEMSTAT" then
      handleCtlMemstat ds reqId
    else
      stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)
  | [cmd, arg1] =>
    if cmd == pb! "LOAD" then
      { state := { ds with pending := .waitLoadFile reqId arg1 }
        effects := []
        action := .readFile arg1 }
    else if cmd == pb! "LOOKUP" then
      handleCtlLookup ds reqId arg1
    else if cmd == pb! "KILL" then
      handleCtlKill ds reqId arg1
    else if cmd == pb! "KILLACC" then
      handleCtlKillAcc ds reqId arg1
    else
      stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)
  | cmd :: rest =>
    if cmd == pb! "ACCOUNT" then handleCtlAccount ds reqId rawLine rest
    else if cmd == pb! "OPENCHAN" then handleCtlOpenChan ds reqId rawLine rest
    else if cmd == pb! "SPAWN" then handleCtlSpawn ds reqId rawLine rest
    else if cmd == pb! "SPAWNPAIR" then handleCtlSpawnPair ds reqId rawLine rest
    else if cmd == pb! "SPAWNBIDIR" then handleCtlSpawnBidir ds reqId rawLine rest
    else if cmd == pb! "SPAWNFS" then handleCtlSpawnFs ds reqId rawLine rest
    else if cmd == pb! "SPAWNFSBIDIR" then handleCtlSpawnFsBidir ds reqId rawLine rest
    else if cmd == pb! "SPAWNNET" then handleCtlSpawnNet ds reqId rawLine rest
    else if cmd == pb! "SPAWNNETBIDIR" then handleCtlSpawnNetBidir ds reqId rawLine rest
    else if cmd == pb! "SPAWNGPU" then handleCtlSpawnGpu ds reqId rawLine rest
    else if cmd == pb! "SPAWNGPUBIDIR" then handleCtlSpawnGpuBidir ds reqId rawLine rest
    else stepCtlReply ds reqId (pb! "ERR unknown command: " ++ rawLine)

/-! ## Part 6: Typed Spawn Argument Parsing & Metadata Formatting (`REQ_SPAWN_TYPED`) -/

private def parseSpawnArgsGo (poolBase : UInt64) (numSlabs : Nat) :
    Nat → List UInt8 → List SpawnArg → Nat → Option (List SpawnArg × Nat)
  | 0, _, acc, lastChanOff => some (List.reverseAux acc [], lastChanOff)
  | n + 1, bs, acc, lastChanOff =>
    let (kU, r1) := takeU64LE bs
    let (a0U, r2) := takeU64LE r1
    let (offU, r3) := takeU64LE r2
    let (clsU, r4) := takeU64LE r3
    let (argTa, r5) := takeDigest r4
    let k := kU.toNat
    let off := offU.toNat
    let cls := clsU.toNat
    if k == 0 then
      parseSpawnArgsGo poolBase numSlabs n r5 (.inlineWord a0U argTa :: acc) lastChanOff
    else if k == 1 then
      parseSpawnArgsGo poolBase numSlabs n r5 (.frozen a0U.toNat off argTa :: acc) lastChanOff
    else if k == 2 then
      match slabIdOfAddr poolBase numSlabs a0U with
      | some sid =>
        parseSpawnArgsGo poolBase numSlabs n r5
          (.owned sid off argTa (if cls == 0 then 1 else cls) :: acc) lastChanOff
      | none => none
    else if k == 3 then
      parseSpawnArgsGo poolBase numSlabs n r5 (.chanSend a0U.toNat :: acc) off
    else if k == 4 then
      parseSpawnArgsGo poolBase numSlabs n r5 (.chanRecv a0U.toNat :: acc) lastChanOff
    else
      none

private def mkActorChanLines (idx : Nat) : List (Nat × Digest) → List (List UInt8)
  | [] => []
  | (c, ta) :: rest =>
    if idx < 4 then
      (pb! "ch" ++ natToBytes idx ++ pb! "=" ++ natToBytes c ++
        pb! ":" ++ digestToHexBytes ta) :: mkActorChanLines (idx + 1) rest
    else []

private def fmtPureSpawnBlob (poolBase : UInt64) (entry : EntrySpec)
    (sargs : List SpawnArg) (lastChanOff : Nat) : List UInt8 :=
  let (hasReply, replyCid, leanArgs) : Nat × Nat × List SpawnArg :=
    match sargs.reverse with
    | .chanSend cid :: revRest => (1, cid, revRest.reverse)
    | _ => (0, 0, sargs)
  let retOwned : Nat := if lastChanOff != 0 then 1 else 0
  let inOwnedSlab : UInt64 :=
    match leanArgs.head? with
    | some (.owned sid _ _ _) => slabAddrOfId poolBase sid
    | _ => 0
  let kindOf : SpawnArg → Nat
    | .inlineWord _ _ => 0
    | .frozen _ _ _   => 1
    | .owned _ _ _ _  => 2
    | _               => 3
  let ks := leanArgs.map kindOf
  digestToHexBytes entry.retType ++ pb! " " ++
  natToBytes hasReply ++ pb! " " ++
  natToBytes replyCid ++ pb! " " ++
  natToBytes retOwned ++ pb! " " ++
  natToBytes leanArgs.length ++ pb! " " ++
  u64ToHex16Bytes inOwnedSlab ++ pb! " " ++
  natToBytes (nthNat ks 0) ++ pb! " " ++
  natToBytes (nthNat ks 1) ++ pb! " " ++
  natToBytes (nthNat ks 2) ++ pb! " " ++
  natToBytes (nthNat ks 3)

private def fmtActorSpawnBlob (st2 : MonitorState) (poolBase : UInt64) (acc : Nat)
    (entry : EntrySpec) (sargs : List SpawnArg) : List UInt8 :=
  let zeroDigest := Digest.ofNats 0 0 0 0
  let unitDigest := Digest.ofNats 0 0 0 1
  let paired := entry.params.zip sargs
  let hasExplicitDone : Bool :=
    entry.retType != zeroDigest && entry.retType != unitDigest &&
    match paired.reverse with
    | (ParamSpec.chanSend dta, SpawnArg.chanSend _) :: _ => dta == entry.retType
    | _ => false
  let hasLegacyDone : Bool :=
    (entry.retType == zeroDigest || entry.retType == unitDigest) &&
    paired.length == 3 &&
    match paired.reverse with
    | (ParamSpec.chanSend _, SpawnArg.chanSend _) :: _ => true
    | _ => false
  let (chanPairs, doneLine) : List (ParamSpec × SpawnArg) × List UInt8 :=
    if hasExplicitDone || hasLegacyDone then
      match paired.reverse with
      | (ParamSpec.chanSend dta, SpawnArg.chanSend dcid) :: revRest =>
        (revRest.reverse,
          pb! "done=" ++ natToBytes dcid ++ pb! ":" ++ digestToHexBytes dta)
      | _ => (paired, [])
    else (paired, [])
  let cfgLine? : Option (List UInt8) :=
    chanPairs.findSome? fun
      | (ParamSpec.frozen cfgTa, SpawnArg.frozen aid off _) =>
        let ptr := arenaBaseAddr st2 poolBase aid + UInt64.ofNat off
        some (pb! "cfg=" ++ natToBytes aid ++ pb! ":" ++
          u64ToHex16Bytes ptr ++ pb! ":" ++ digestToHexBytes cfgTa)
      | _ => none
  let onlyChans : List (Nat × Digest) :=
    chanPairs.filterMap fun
      | (ParamSpec.chanSend cTa, SpawnArg.chanSend c) => some (c, cTa)
      | (ParamSpec.chanRecv cTa, SpawnArg.chanRecv c) => some (c, cTa)
      | _ => none
  let chanLines := mkActorChanLines 0 onlyChans
  let lines :=
    chanLines ++
    (match cfgLine? with | some cl => [cl] | none => []) ++
    [pb! "acc=" ++ natToBytes acc] ++
    (if doneLine.isEmpty then [] else [doneLine])
  joinBytes 0x0A lines

private def handleSpawnTyped (ds : DaemonState) (reqId : Word64) (sipId : Nat)
    (a0 a1 a2 : Word64) (payload : List UInt8) : NativeStepRes :=
  let acc := a0.toNat
  let nargs := a1.toNat
  let capMask := a2.toNat
  let childCaps := SipCap.ofMask acc capMask
  let (ta, restPayload) := takeDigest payload
  if !ds.st.sipHasCap sipId (.spawn acc) || !ds.st.sipCanDelegate sipId childCaps then
    { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else
  match ds.st.lookupEntry? ta with
  | none => { state := ds, effects := [], action := mkReplyErr reqId 2 }
  | some (mod, entry) =>
    if !(lenFast payload ≥ 32 + nargs * 64 && nargs ≤ 5) then
      { state := ds, effects := [], action := mkReplyErr reqId 22 }
    else
      match parseSpawnArgsGo ds.poolBase ds.numSlabs nargs restPayload [] 0 with
      | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
      | some (sargs, lastChanOff) =>
        let isPure := entry.kind == .pure
        let isActor := entry.kind == .actor
        let stackSz : Nat := if isPure || isActor then 262144 else 65536
        let (st1, resp1) :=
          ds.st.step (.spawnEntryWithCaps (some sipId) acc ta sargs childCaps 10000 0 stackSz)
        match resp1 with
        | .sipSpawned childSid =>
          let (st2, resp2) := st1.step (.allocSlab childSid 1)
          match resp2 with
          | .slabAllocated ctxSlabId =>
            let regionBase := slabAddrOfId ds.poolBase ctxSlabId
            let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
            let initAddr := computeInitAddr ds.initOffsets mod entry (isPure || isActor)
            let regVals : List UInt64 := sargs.map fun sa =>
              match sa with
              | .inlineWord val _   => val
              | .frozen aid off _   => arenaBaseAddr st2 ds.poolBase aid + UInt64.ofNat off
              | .owned sid off _ _  => slabAddrOfId ds.poolBase sid + UInt64.ofNat off
              | .chanSend cid       => UInt64.ofNat cid
              | .chanRecv cid       => UInt64.ofNat cid
            let (kindTag, extraBlob, a2Val, a3Val) : Nat × List UInt8 × UInt64 × UInt64 :=
              if isPure then
                (1, fmtPureSpawnBlob ds.poolBase entry sargs lastChanOff,
                  nthU64 regVals 2, nthU64 regVals 3)
              else if isActor then
                (3, fmtActorSpawnBlob st2 ds.poolBase acc entry sargs, UInt64.ofNat acc, 0)
              else
                (0, [], nthU64 regVals 2, nthU64 regVals 3)
            { state :=
                { ds with
                  st := st2
                  pending := .waitPrepareSingle reqId .rpc childSid ctxSlabId [] [] .none }
              effects := [.slabProtect ctxSlabId protRW 1]
              action := .prepareSip childSid
                (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
                (Word64.ofUInt64 regionBase) stackSz
                (Word64.ofUInt64 (nthU64 regVals 0))
                (Word64.ofUInt64 (nthU64 regVals 1))
                (Word64.ofUInt64 a2Val)
                (Word64.ofUInt64 a3Val)
                (Word64.ofUInt64 (nthU64 regVals 4))
                kindTag extraBlob }
          | _ =>
            let (stRoll, _) := st1.step (.killSip childSid .oom)
            let effs := syncFreedSlabsEffects st1 stRoll
            { state := { ds with st := stRoll }
              effects := effs
              action := mkReplyErr reqId 12 }
        | _ =>
          { state := ds, effects := [], action := mkReplyErr reqId 22 }

/-! ## Part 7: Worker RPC Handlers & Continuation Resume (Factored Per RPC) -/

private def handleRpcIpcSend (ds : DaemonState) (reqId : Word64) (sipId : Nat)
    (a0 a1 a2 a3 : Word64) (payload : List UInt8) : NativeStepRes :=
  let cid := a0.toNat
  let sendKind := a1.toNat
  let ta := bytesToDigest payload
  let sendErrMag : Nat :=
    match ds.st.ipc.find? cid with
    | some ch =>
      if ch.closed then 32
      else if ch.queue.length ≥ ch.capacity && ch.sender == sipId && ch.typeAddr == ta then
        11
      else 1
    | none => 1
  if sendKind == 0 then
    let (st', resp) := ds.st.step (.sendWord sipId cid a2.toUInt64 ta)
    match resp with
    | .ok =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
    | _ => { state := ds, effects := [], action := mkReplyErr reqId sendErrMag }
  else if sendKind == 1 then
    let (st', resp) := ds.st.step (.sendFrozen sipId cid a2.toNat a3.toNat ta)
    match resp with
    | .ok =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
    | _ => { state := ds, effects := [], action := mkReplyErr reqId sendErrMag }
  else if sendKind == 2 then
    match slabIdOfAddr ds.poolBase ds.numSlabs a2.toUInt64 with
    | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
    | some sid =>
      let (st', resp) := ds.st.step (.sendOwned sipId cid sid a3.toNat ta)
      match resp with
      | .ok =>
        { state := { ds with st := st' }
          effects := [.slabProtect sid protNone 0]
          action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
      | _ => { state := ds, effects := [], action := mkReplyErr reqId sendErrMag }
  else
    { state := ds, effects := [], action := mkReplyErr reqId 22 }

private def handleRpcIpcRecv (ds : DaemonState) (reqId : Word64) (sipId : Nat)
    (a0 a1 : Word64) : NativeStepRes :=
  let cid := a0.toNat
  let recvCls := let v := a1.toNat; if v == 0 then 1 else v
  let (st', resp) := ds.st.step (.recvMsg sipId cid recvCls)
  match resp with
  | .msgReceived msgPayload =>
    match msgPayload with
    | .inlineWord val _ =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 0 val 0 [] 0 0 }
    | .frozen aid off _ =>
      let ptr := arenaBaseAddr st' ds.poolBase aid + UInt64.ofNat off
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 1 ptr (UInt64.ofNat aid) [] 0 0 }
    | .owned sid off _ =>
      let ptr := slabAddrOfId ds.poolBase sid + UInt64.ofNat off
      { state := { ds with st := st' }
        effects := [.slabProtect sid protRW 0]
        action := mkReplyOk reqId 0 2 ptr (UInt64.ofNat sid) [] 0 0 }
  | .blocked _ =>
    { state := { ds with st := st' }
      effects := []
      action := mkReplyOk reqId 1 0 0 0 [] 0 0 }
  | .chanClosedEmpty =>
    { state := ds, effects := [], action := mkReplyErr reqId 104 }
  | _ =>
    { state := ds, effects := [], action := mkReplyErr reqId 1 }

private def handleRpcSpawn (ds : DaemonState) (reqId : Word64) (sipId : Nat)
    (a0 a1 a2 a3 : Word64) (payload : List UInt8) : NativeStepRes :=
  let ta := bytesToDigest payload
  let acc := a0.toNat
  if !ds.st.sipHasCap sipId (.spawn acc) then
    { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else
  match ds.st.lookupEntry? ta with
  | none => { state := ds, effects := [], action := mkReplyErr reqId 2 }
  | some (mod, entry) =>
    let isStep := entry.kind == .monadicStep
    let stackSz : Nat := if isStep then 262144 else 65536
    let (st1, resp1) := ds.st.step (.spawnEntry (some sipId) acc ta [] 10000 0 stackSz)
    match resp1 with
    | .sipSpawned childSid =>
      let (st2, resp2) := st1.step (.allocSlab childSid 1)
      match resp2 with
      | .slabAllocated ctxSlabId =>
        let regionBase := slabAddrOfId ds.poolBase ctxSlabId
        let entryAddr := mod.codeBase + UInt64.ofNat entry.textOffset.toNat
        let initAddr := computeInitAddr ds.initOffsets mod entry isStep
        let kindTag : Nat := if isStep then 2 else 0
        let a1U := a1.toUInt64
        let a2U := a2.toUInt64
        let a3U := a3.toUInt64
        let argBlob : List UInt8 :=
          if !isStep then []
          else if lenFast payload > 32 then
            dropFast 32 payload
          else if a3U != 0 then
            natToBytes a1U.toNat ++ [0x0A] ++ natToBytes a2U.toNat ++ [0x0A] ++ natToBytes a3U.toNat
          else if a2U != 0 then
            natToBytes a1U.toNat ++ [0x0A] ++ natToBytes a2U.toNat
          else
            natToBytes a1U.toNat
        { state :=
            { ds with
              st := st2
              pending := .waitPrepareSingle reqId .rpc childSid ctxSlabId [] [] .none }
          effects := [.slabProtect ctxSlabId protRW 1]
          action := .prepareSip childSid
            (Word64.ofUInt64 entryAddr) (Word64.ofUInt64 initAddr)
            (Word64.ofUInt64 regionBase) stackSz
            a1 a2 (if isStep then Word64.ofNat acc else a3)
            Word64.zero Word64.zero kindTag argBlob }
      | _ =>
        let (stRoll, _) := st1.step (.killSip childSid .oom)
        { state := { ds with st := stRoll }
          effects := []
          action := mkReplyErr reqId 12 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }

private def handleRpcIpcRecvAny (ds : DaemonState) (reqId : Word64) (sipId : Nat)
    (a0 : Word64) (payload : List UInt8) : NativeStepRes :=
  let recvCls := let v := a0.toNat; if v == 0 then 1 else v
  let cids := parseU64LEList payload
  let (st', resp) := ds.st.step (.recvAny sipId cids recvCls)
  match resp with
  | .msgReceivedFrom cid msgPayload =>
    let cidShift := (UInt64.ofNat cid) <<< 8
    match msgPayload with
    | .inlineWord val _ =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 (cidShift ||| 0) val 0 [] 0 0 }
    | .frozen aid off _ =>
      let ptr := arenaBaseAddr st' ds.poolBase aid + UInt64.ofNat off
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 (cidShift ||| 1) ptr (UInt64.ofNat aid) [] 0 0 }
    | .owned sid off _ =>
      let ptr := slabAddrOfId ds.poolBase sid + UInt64.ofNat off
      { state := { ds with st := st' }
        effects := [.slabProtect sid protRW 0]
        action := mkReplyOk reqId 0 (cidShift ||| 2) ptr (UInt64.ofNat sid) [] 0 0 }
  | .blockedAny =>
    { state := { ds with st := st' }
      effects := []
      action := mkReplyOk reqId 1 0 0 0 [] 0 0 }
  | .chanClosedFrom cid =>
    { state := ds, effects := [], action := mkReplyErr reqId 104 (UInt64.ofNat cid) }
  | _ =>
    { state := ds, effects := [], action := mkReplyErr reqId 22 }

private def handleRpcMem (ds : DaemonState) (reqId : Word64) (kind sipId : Nat)
    (a0 a1 : Word64) (payload : List UInt8) : NativeStepRes :=
  if kind == reqSlabAlloc then
    let cls := let v := a0.toNat; if v == 0 then 1 else v
    let (st', resp) := ds.st.step (.allocSlab sipId cls)
    match resp with
    | .slabAllocated sid =>
      { state := { ds with st := st' }
        effects := [.slabProtect sid protRW 1]
        action := mkReplyOk reqId 0 (slabAddrOfId ds.poolBase sid) (UInt64.ofNat sid) 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 12 }
  else if kind == reqSlabFree then
    match slabIdOfAddr ds.poolBase ds.numSlabs a0.toUInt64 with
    | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
    | some sid =>
      let (st1, _) := ds.st.step (.setSlabUsed sipId sid 0)
      let (st2, resp) := st1.step (.freeSlab sipId sid)
      match resp with
      | .ok =>
        { state := { ds with st := st2 }
          effects := syncFreedSlabsEffects ds.st st2
          action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
      | _ =>
        { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else if kind == reqFreezeArena then
    match slabIdOfAddr ds.poolBase ds.numSlabs a0.toUInt64 with
    | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
    | some sid =>
      let ta := bytesToDigest payload
      let (st', resp) := ds.st.step (.freezeSlab sipId sid ta)
      match resp with
      | .arenaFrozen aid =>
        { state := { ds with st := st' }
          effects := [.slabProtect sid protRead 0]
          action := mkReplyOk reqId 0 (UInt64.ofNat aid) 0 0 [] 0 0 }
      | _ =>
        { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else if kind == reqDropArena then
    let (st', resp) := ds.st.step (.dropArena sipId a0.toNat)
    match resp with
    | .ok =>
      { state := { ds with st := st' }
        effects := syncFreedSlabsEffects ds.st st'
        action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else if kind == reqGpuPinSlab then
    match slabIdOfAddr ds.poolBase ds.numSlabs a0.toUInt64 with
    | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
    | some sid =>
      let (st', resp) := ds.st.step (.pinSlabForGpu sipId sid a1.toNat)
      match resp with
      | .ok =>
        { state := { ds with st := st' }
          effects := [.slabProtect sid protNone 0]
          action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
      | _ =>
        { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else
    match slabIdOfAddr ds.poolBase ds.numSlabs a0.toUInt64 with
    | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
    | some sid =>
      let (st', resp) := ds.st.step (.unpinSlabFromGpu sipId sid a1.toNat)
      match resp with
      | .ok =>
        let scrub : Nat :=
          match st'.mem.findSlab? sid with
          | some s => if s.owner == .free then 1 else 0
          | none => 0
        { state := { ds with st := st' }
          effects := [.slabProtect sid protRW scrub]
          action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
      | _ =>
        { state := ds, effects := [], action := mkReplyErr reqId 1 }

private def handleRpcLifecycle (ds : DaemonState) (reqId : Word64) (kind sipId : Nat)
    (a0 a1 a2 : Word64) (payload : List UInt8) : NativeStepRes :=
  if kind == reqExitSip then
    let (st', _) := ds.st.step (.exitSip sipId (UInt8.ofNat a0.toNat))
    let effs := syncFreedSlabsEffects ds.st st' ++
      [syncFsHolderEffect st', syncNetHolderEffect st', syncGpuHolderEffect st', .destroySip sipId]
    { state := { ds with st := st' }
      effects := effs
      action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
  else if kind == reqLookupEntry then
    let ta := bytesToDigest payload
    let (_, resp) := ds.st.step (.lookupEntryBy sipId ta)
    match resp with
    | .entryFound cid e =>
      { state := ds
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat cid) e.textOffset.toUInt64 0 [] 0 0 }
    | .rejected _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 2 }
  else if kind == reqKillSip then
    let targetSid := a0.toNat
    let (st', resp) := ds.st.step (.killSipBy sipId targetSid .monitorKill)
    match resp with
    | .ok =>
      let effs := syncFreedSlabsEffects ds.st st' ++
        [syncFsHolderEffect st', syncNetHolderEffect st', syncGpuHolderEffect st', .destroySip targetSid]
      { state := { ds with st := st' }
        effects := effs
        action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
    | _ =>
      let errMag : Nat :=
        match ds.st.sched.findSip? targetSid with
        | some rec => if !ds.st.sipHasCap sipId (.kill rec.account) then 1 else 3
        | none => 3
      { state := ds, effects := [], action := mkReplyErr reqId errMag }
  else if kind == reqOpenChan then
    let receiver := if a0.isAllOnes then sipId else a0.toNat
    let cap := a1.toNat
    let ta := bytesToDigest payload
    let (st', resp) := ds.st.step (.openChannel sipId receiver ta cap)
    match resp with
    | .chanOpened cid =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat cid) 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 22 }
  else
    let viaChan := a0.toNat
    let senderIsCaller := a1.toUInt64 != 0
    let cap := a2.toNat
    let ta := bytesToDigest payload
    let (st', resp) := ds.st.step (.openChanToPeer sipId viaChan senderIsCaller ta cap)
    match resp with
    | .chanOpened cid =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat cid) 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 22 }

private def handleRpcCap (ds : DaemonState) (reqId : Word64) (kind sipId : Nat)
    (a0 : Word64) : NativeStepRes :=
  if kind == reqDropCaps then
    let acc := (ds.st.sched.findSip? sipId).map (·.account) |>.getD 0
    let dropList := SipCap.ofMask acc a0.toNat
    let (st', resp) := ds.st.step (.dropCaps sipId dropList)
    match resp with
    | .capsUpdated rem =>
      { state := { ds with st := st' }
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat (SipCap.toMask acc rem)) 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else
    let (_, resp) := ds.st.step (.queryMonitorStats sipId)
    match resp with
    | .monitorStats ms =>
      let packed : UInt64 :=
        ((UInt64.ofNat (ms.freeSlabs % 65536)) <<< 32) |||
        ((UInt64.ofNat (ms.liveSipCount % 65536)) <<< 16) |||
        (UInt64.ofNat (ms.moduleCount % 65536))
      { state := ds
        effects := []
        action := mkReplyOk reqId 0 packed 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }

private def handleRpcNet (ds : DaemonState) (reqId : Word64) (kind sipId : Nat)
    (a0 a1 : Word64) : NativeStepRes :=
  let ringId := a0.toNat
  let slabAddr := a1.toUInt64
  match slabIdOfAddr ds.poolBase ds.numSlabs slabAddr with
  | none => { state := ds, effects := [], action := mkReplyErr reqId 22 }
  | some sid =>
    if kind == reqNetPinSlab then
      let (st', resp) := ds.st.step (.pinSlabForNet sipId sid ringId)
      match resp with
      | .ok =>
        { state := { ds with st := st' }
          effects := [.slabProtect sid protRead 0]
          action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
      | _ =>
        let errMag : Nat :=
          if ds.st.netHolder != some sipId || !ds.st.isLiveSip sipId then 1 else 22
        { state := ds, effects := [], action := mkReplyErr reqId errMag }
    else
      let (st', resp) := ds.st.step (.unpinSlabFromNet sipId sid ringId)
      match resp with
      | .ok =>
        let scrub : Nat :=
          match st'.mem.findSlab? sid with
          | some s => if s.owner == .free then 1 else 0
          | none => 0
        { state := { ds with st := st' }
          effects := [.slabProtect sid protRW scrub]
          action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
      | _ =>
        let errMag : Nat :=
          if ds.st.netHolder != some sipId || !ds.st.isLiveSip sipId then 1 else 22
        { state := ds, effects := [], action := mkReplyErr reqId errMag }

private def handleRpc (ds : DaemonState) (reqId : Word64) (kind coreId sipId : Nat)
    (a0 a1 a2 a3 _a4 _a5 : Word64) (payload : List UInt8) : NativeStepRes :=
  if kind == reqShutdown then
    { state := ds, effects := [], action := mkReplyOk reqId 0 0 0 0 [] 1 1 }
  else if kind == reqCtlLine then
    handleCtl ds reqId payload
  else if kind == reqDispatch then
    let (st', resp) := ds.st.step (.dispatch coreId)
    match resp with
    | .dispatched sid =>
      { state := { ds with st := st', dispatchCount := ds.dispatchCount + 1 }
        effects := []
        action := mkReplyOk reqId 1 (UInt64.ofNat sid) 0 0 [] 0 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyOk reqId 0 0 0 0 [] 0 0 }
  else if kind == reqYield then
    let (st', resp) := ds.st.step (.yieldFuel coreId sipId)
    match resp with
    | .ok =>
      { state := { ds with st := st', yieldCount := ds.yieldCount + 1 }
        effects := []
        action := mkReplyOk reqId 0 0 0 0 [] 1 0 }
    | _ =>
      { state := ds, effects := [], action := mkReplyErr reqId 1 }
  else if kind == reqSlabAlloc || kind == reqSlabFree ||
          kind == reqFreezeArena || kind == reqDropArena ||
          kind == reqGpuPinSlab || kind == reqGpuUnpinSlab then
    handleRpcMem ds reqId kind sipId a0 a1 payload
  else if kind == reqIpcSend then
    handleRpcIpcSend ds reqId sipId a0 a1 a2 a3 payload
  else if kind == reqIpcRecv then
    handleRpcIpcRecv ds reqId sipId a0 a1
  else if kind == reqSpawn then
    handleRpcSpawn ds reqId sipId a0 a1 a2 a3 payload
  else if kind == reqLoadCode then
    if !ds.st.sipHasCap sipId .load then
      { state := ds, effects := [], action := mkReplyErr reqId 13 }
    else
      startLoadFromBytes ds reqId (.rpc sipId) payload
  else if kind == reqSpawnTyped then
    handleSpawnTyped ds reqId sipId a0 a1 a2 payload
  else if kind == reqIpcRecvAny then
    handleRpcIpcRecvAny ds reqId sipId a0 payload
  else if kind == reqExitSip || kind == reqLookupEntry || kind == reqKillSip ||
          kind == reqOpenChan || kind == reqOpenChanPeer then
    handleRpcLifecycle ds reqId kind sipId a0 a1 a2 payload
  else if kind == reqDropCaps || kind == reqMonitorStats then
    handleRpcCap ds reqId kind sipId a0
  else if kind == reqNetPinSlab || kind == reqNetUnpinSlab then
    handleRpcNet ds reqId kind sipId a0 a1
  else
    { state := ds, effects := [], action := mkReplyErr reqId 38 }

/-! ## Part 8: Exported Freestanding Entrypoints (`nativeMonitorInit`, `nativeMonitorStep`) -/

private def stepLoadBlake3 (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (img : IxSipImage) (w0 w1 w2 w3 : Word64) : NativeStepRes :=
  let codeHash : Digest :=
    { w0 := w0.toUInt64, w1 := w1.toUInt64, w2 := w2.toUInt64, w3 := w3.toUInt64 }
  match ds.st.findCodeByHash? codeHash with
  | some existing =>
    match origin with
    | .ctl =>
      stepCtlReply ds reqId (fmtLoadOk existing.id true existing.codeBase existing.entries)
    | .rpc _ =>
      { state := { ds with pending := .idle }
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat existing.id) 0 0 [] 0 0 }
  | none =>
    { state := { ds with pending := .waitLoadBase reqId origin img codeHash }
      effects := []
      action := .nextLoadBase 0 }

private def finishAdmitAndPatch (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (img : IxSipImage) (codeHash : Digest) (lbW : Word64)
    (acceptRecheck acceptStark : Bool) : NativeStepRes :=
  let loadBase := lbW.toUInt64
  match admitImageFastConst ds.policy acceptRecheck acceptStark ds.cache codeHash loadBase img with
  | .rejected reason =>
    finishLoadError ds reqId origin (pb! "admission rejected: " ++ strBytes reason)
  | .admittedFromCache mod cache' | .admittedVerified mod cache' =>
    match patchImageTextFast loadBase (stubAddr ds.windowBase) img with
    | none =>
      finishLoadError ds reqId origin
        (pb! "patchImageText failed (rel32 overflow or bad reloc)")
    | some patchedList =>
      { state :=
          { ds with pending := .waitLoadMap reqId origin mod cache' img.initOffset loadBase }
        effects := []
        action := .mapModule lbW patchedList img.rodata }

private def stepLoadBase (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (img : IxSipImage) (codeHash : Digest) (lbW : Word64) : NativeStepRes :=
  if !validateImageFast img || !ds.policy.hostIsa.compatible img.isa then
    finishAdmitAndPatch ds reqId origin img codeHash lbW false false
  else
    let key : AdmissionCacheKey :=
      { codeHash := codeHash
        verifierKeyHash := ds.policy.pinnedVkHash
        isa := img.isa
        policy := img.policy }
    if ds.cache.contains key then
      finishAdmitAndPatch ds reqId origin img codeHash lbW false false
    else
      match img.proof with
      | .devUnsigned =>
        finishAdmitAndPatch ds reqId origin img codeHash lbW false false
      | .recheckCert claim cert =>
        let vk := ds.policy.pinnedVkHash
        { state :=
            { ds with pending := .waitLoadVerifyProof reqId origin img codeHash lbW }
          effects := []
          action := .verifyProof 1
            (Word64.ofUInt64 codeHash.w0) (Word64.ofUInt64 codeHash.w1)
            (Word64.ofUInt64 codeHash.w2) (Word64.ofUInt64 codeHash.w3)
            (Word64.ofUInt64 vk.w0) (Word64.ofUInt64 vk.w1)
            (Word64.ofUInt64 vk.w2) (Word64.ofUInt64 vk.w3)
            claim cert }
      | .starkProof claim vk proof =>
        if vk != ds.policy.pinnedVkHash then
          finishAdmitAndPatch ds reqId origin img codeHash lbW false false
        else
          { state :=
              { ds with pending := .waitLoadVerifyProof reqId origin img codeHash lbW }
            effects := []
            action := .verifyProof 2
              (Word64.ofUInt64 codeHash.w0) (Word64.ofUInt64 codeHash.w1)
              (Word64.ofUInt64 codeHash.w2) (Word64.ofUInt64 codeHash.w3)
              (Word64.ofUInt64 vk.w0) (Word64.ofUInt64 vk.w1)
              (Word64.ofUInt64 vk.w2) (Word64.ofUInt64 vk.w3)
              claim proof }

private def stepLoadVerifyProof (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (img : IxSipImage) (codeHash : Digest) (lbW : Word64) (ok : Nat) : NativeStepRes :=
  let (accRecheck, accStark) :=
    if ok == 0 then (false, false)
    else
      match img.proof with
      | .recheckCert _ _ => (true, false)
      | .starkProof _ _ _ => (false, true)
      | .devUnsigned => (false, false)
  finishAdmitAndPatch ds reqId origin img codeHash lbW accRecheck accStark

private def stepLoadMap (ds : DaemonState) (reqId : Word64) (origin : LoadOrigin)
    (mod : CodeModule) (cache' : AdmissionCache) (initOff : UInt32) (loadBase : UInt64)
    (ok : Nat) : NativeStepRes :=
  if ok == 0 then
    finishLoadError ds reqId origin (pb! "failed to map code window slice")
  else
    let admitReq :=
      match origin with
      | .ctl        => MonitorReq.admitCode mod
      | .rpc caller => MonitorReq.admitCodeBy caller mod
    let (st', resp) := ds.st.step admitReq
    match resp with
    | .codeAdmitted cid dedup =>
      let ds' : DaemonState :=
        { ds with
          st := st'
          cache := cache'
          initOffsets := (cid, initOff) :: ds.initOffsets
          pending := .idle }
      match origin with
      | .ctl =>
        { state := ds'
          effects := []
          action := mkReplyCtl reqId (fmtLoadOk cid dedup loadBase mod.entries) }
      | .rpc _ =>
        { state := ds'
          effects := []
          action := mkReplyOk reqId 0 (UInt64.ofNat cid) 0 0 [] 0 0 }
    | .rejected reason =>
      finishLoadError ds reqId origin
        (pb! "monitor admitCode rejected: " ++ strBytes reason)
    | _ =>
      finishLoadError ds reqId origin (pb! "unexpected admitCode response")

private def stepPrepareSingle (ds : DaemonState) (reqId : Word64) (origin : SpawnOrigin)
    (childSid ctxSlabId : Nat) (okMsg errMsg : List UInt8) (holderSync : HolderSync) (ok : Nat) :
    NativeStepRes :=
  if ok == 0 then
    let (stRoll, _) := ds.st.step (.killSip childSid .oom)
    let effs := syncFreedSlabsEffects ds.st stRoll ++
      rollbackHolderEffects stRoll holderSync
    let ds' := { ds with st := stRoll, pending := .idle }
    match origin with
    | .ctl =>
      { state := ds', effects := effs, action := mkReplyCtl reqId errMsg }
    | .rpc =>
      { state := ds', effects := effs, action := mkReplyErr reqId 12 }
  else
    let ds' :=
      { ds with
        ctxSlabs := (childSid, ctxSlabId) :: ds.ctxSlabs
        pending := .idle }
    match origin with
    | .ctl =>
      { state := ds', effects := [], action := mkReplyCtl reqId okMsg true false }
    | .rpc =>
      { state := ds'
        effects := []
        action := mkReplyOk reqId 0 (UInt64.ofNat childSid) 0 0 [] 1 0 }

private def stepPreparePair1 (ds : DaemonState) (reqId : Word64)
    (sid1 sid2 ctx1 ctx2 : Nat) (prep2 : NativeAction) (okMsg errMsg : List UInt8)
    (holderSync : HolderSync) (ok : Nat) : NativeStepRes :=
  if ok == 0 then
    let (stK1, _) := ds.st.step (.killSip sid1 .oom)
    let (stK2, _) := stK1.step (.killSip sid2 .oom)
    let effs := syncFreedSlabsEffects ds.st stK2 ++
      rollbackHolderEffects stK2 holderSync
    stepCtlReply { ds with st := stK2 } reqId errMsg effs
  else
    { state :=
        { ds with
          pending := .waitPreparePair2 reqId sid1 sid2 ctx1 ctx2 okMsg errMsg holderSync }
      effects := []
      action := prep2 }

private def stepPreparePair2 (ds : DaemonState) (reqId : Word64)
    (sid1 sid2 ctx1 ctx2 : Nat) (okMsg errMsg : List UInt8)
    (holderSync : HolderSync) (ok : Nat) : NativeStepRes :=
  if ok == 0 then
    let (stK1, _) := ds.st.step (.killSip sid1 .oom)
    let (stK2, _) := stK1.step (.killSip sid2 .oom)
    let effs := syncFreedSlabsEffects ds.st stK2 ++
      rollbackHolderEffects stK2 holderSync ++ [.destroySip sid1]
    stepCtlReply { ds with st := stK2 } reqId errMsg effs
  else
    let ds' :=
      { ds with
        ctxSlabs := (sid1, ctx1) :: (sid2, ctx2) :: ds.ctxSlabs
        pending := .idle }
    { state := ds', effects := [], action := mkReplyCtl reqId okMsg true false }

/-- Initialize the self-hosted Native Monitor state from `NativeInitCfg`.
Calls `Nat.shiftLeft cfg.numCores 0` so `IxCC`'s `NatLib.neededOps?` discovers `.natShl`
when `Nat.pow` constants in `IxOS.Format` are strength-reduced. -/
def nativeMonitorInit (cfg : NativeInitCfg) : DaemonState :=
  let numCores := max 1 (Nat.shiftLeft cfg.numCores 0)
  let windowBase := cfg.windowBase.toUInt64
  let poolBase := cfg.poolBase.toUInt64
  let mem := MemPool.mkUniform poolBase slabBytes cfg.numSlabs cfg.sipQuota
  let initSt := MonitorState.init numCores mem
  let pinnedVk : Digest :=
    { w0 := cfg.vkW0.toUInt64
      w1 := cfg.vkW1.toUInt64
      w2 := cfg.vkW2.toUInt64
      w3 := cfg.vkW3.toUInt64 }
  let pol : AdmissionPolicy :=
    { allowDevUnsigned := cfg.devUnsigned != 0
      pinnedVkHash := pinnedVk
      hostIsa := .x86_64_avx2 }
  { st := initSt
    cache := AdmissionCache.empty
    policy := pol
    windowBase := windowBase
    poolBase := poolBase
    numSlabs := cfg.numSlabs
    numCores := numCores
    yieldCount := 0
    dispatchCount := 0
    initOffsets := []
    ctxSlabs := []
    pending := .idle }

/-- Execute one pure Monitor transition on `(ds, ev)`, returning the updated `DaemonState`,
ordered synchronous `HwEffect`s for the tender to apply, and the next `NativeAction`. -/
def nativeMonitorStep (ds : DaemonState) (ev : NativeEvent) : NativeStepRes :=
  match ds.pending, ev with
  | .idle, .rpc reqId kind coreId sipId a0 a1 a2 a3 a4 a5 payload =>
    handleRpc ds reqId kind coreId sipId a0 a1 a2 a3 a4 a5 payload
  | .waitLoadFile reqId path, .fileRes ok bytes =>
    if ok == 0 then
      let errSuffix := if bytes.isEmpty then pb! "io error" else bytes
      stepCtlReply ds reqId (pb! "ERR reading " ++ path ++ pb! ": " ++ errSuffix)
    else
      startLoadFromBytes ds reqId .ctl bytes
  | .waitLoadBlake3 reqId origin img, .blake3Res w0 w1 w2 w3 =>
    stepLoadBlake3 ds reqId origin img w0 w1 w2 w3
  | .waitLoadBase reqId origin img codeHash, .loadBaseRes lbW =>
    stepLoadBase ds reqId origin img codeHash lbW
  | .waitLoadVerifyProof reqId origin img codeHash lbW, .verifyProofRes ok =>
    stepLoadVerifyProof ds reqId origin img codeHash lbW ok
  | .waitLoadMap reqId origin mod cache' initOff loadBase, .mapRes ok =>
    stepLoadMap ds reqId origin mod cache' initOff loadBase ok
  | .waitPrepareSingle reqId origin childSid ctxSlabId okMsg errMsg holderSync, .prepareRes ok =>
    stepPrepareSingle ds reqId origin childSid ctxSlabId okMsg errMsg holderSync ok
  | .waitPreparePair1 reqId sid1 sid2 ctx1 ctx2 prep2 okMsg errMsg holderSync, .prepareRes ok =>
    stepPreparePair1 ds reqId sid1 sid2 ctx1 ctx2 prep2 okMsg errMsg holderSync ok
  | .waitPreparePair2 reqId sid1 sid2 ctx1 ctx2 okMsg errMsg holderSync, .prepareRes ok =>
    stepPreparePair2 ds reqId sid1 sid2 ctx1 ctx2 okMsg errMsg holderSync ok
  | _, _ =>
    -- Fail closed on any out-of-sequence event while preserving monitor state.
    { state := { ds with pending := .idle }
      effects := []
      action := mkReplyErr Word64.zero 22 }

end IxOS.NativeMonitor
