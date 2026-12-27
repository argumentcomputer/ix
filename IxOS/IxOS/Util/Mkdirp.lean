import IxOS.Util.Common

/-!
# `IxOS.Util.Mkdirp` — Pure-Ix Capability-Scoped Recursive Directory Creation (`ix-mkdirp`)

Capability-scoped `mkdir -p` utility (`capFsActorDyn`, `ConsoleFsStep` / `ConsoleFsEvent`,
`ch0 = DirCap.reqChan` (`FsReq`), `ch1 = DirCap.respChan` (`FsResp`)) that validates a relative
path received via `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _`, expands it into
cumulative prefixes (`"a/b/c"` → `["a", "a/b", "a/b/c"]`), creates each missing directory
component through the attenuated `DirCap`, verifies existing prefixes via `DirCap.statReq`
(failing closed with `ENOTDIR = 20` if any existing prefix is not a directory), and prints a
bounded summary line via `ConsoleFsStep.consoleWrite` (`tag 11`).

## Wire Protocol, Security & Slab Safety
- **Zero ambient authority & O(1) `PF_R` arenas:** Startup copies the path into owned
  `List UInt8` cells and freshly allocated cumulative prefixes (holding zero pointers into the
  startup `PF_R` `StreamConfig` arena). Every FS RPC uses `ch0`/`ch1`.
- **Fail-closed path validation (`parseMkdirpPrefixes`, O(249) structurally recursive,
  zero-`NatLib`, zero `UInt64` wraparound):** Rejects `""`, paths `> 249` bytes, leading `'/'`,
  trailing `'/'`, consecutive `"//"`, any component equal to `"."` or `".."`, backslash `'\\'`
  (`92`), ASCII control bytes (`< 32` or `127`), and non-ASCII bytes (`≥ 128`) with
  `exit errInval` (`22`) and **zero** FS RPCs.
- **FS response handling:** On `DirCap.mkdirReq`, both `FsResp.okUnit _` (emitted by
  `linux_fs_sip.c`) and `FsResp.okWrite _` count as directory creation and increment `created`.
  On `FsResp.err errExist` (`17`), issues `DirCap.statReq` for that prefix: `FsResp.okStat kind`
  with `kind = kindDir` (`2`) advances without incrementing `created`; any non-directory kind
  fails closed with `log 709 errNotDir 0` → `exit 20`. Any other `FsResp.err e` (e.g. `EACCES =
  13` on a read-only `DirCap`) logs `tag=709 v0=e v1=0` and exits `e`.
- **Bounded `consoleWrite`:** Output (`"created <n> dirs: <path>\n"` if `created ≠ 0`, else
  `"exists: <path>\n"`) is lazily sliced with `IxOS.Util.splitBytesSlice maxChunkBytes`,
  guaranteeing `text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093B`) unconditionally, then
  logs `tag=720 v0=created v1=totalPrefixes` and exits `0`.
-/

set_option autoImplicit false

namespace IxOS.Util.Mkdirp

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream
open IxOS.Util

/-! ## 1. Path Bound & Actor State Machine -/

/-- Maximum permitted path byte length for `ix-mkdirp` (`maxSafeFsPathBytes = 249`, strictly
below `linux_fs_sip.c`'s 250-byte limit and fitting comfortably inside a class-57 slab). -/
def maxMkdirpPathBytes : UInt64 := maxSafeFsPathBytes

/-- State machine for `runFsMkdirpDyn` (`init` MUST remain nullary constructor 0 / tag 0).
All non-`init` states hold only owned `List UInt8` / `List (List UInt8)` cells and immediate
`UInt64` counters (zero pointers into startup `PF_R` `StreamConfig` or `FsResp` arenas). -/
inductive MkdirpState where
  | init
  | waitMkdirSend (pathBytes cur : List UInt8) (rest : List (List UInt8))
                  (created total : UInt64)
  | waitMkdirResp (pathBytes cur : List UInt8) (rest : List (List UInt8))
                  (created total : UInt64)
  | waitStatSend  (pathBytes : List UInt8) (rest : List (List UInt8))
                  (created total : UInt64)
  | waitStatResp  (pathBytes : List UInt8) (rest : List (List UInt8))
                  (created total : UInt64)
  | afterWrite    (pending : List UInt8) (created total : UInt64)
  | done          (code : UInt64)

/-! ## 2. Tail-Recursive O(255) Path Validation, Prefix Expansion & Summary Formatting -/

/-- Reject non-printable/non-ASCII bytes (`< 32` or `≥ 127`) and backslash `'\\'` (`92`).
Printable ASCII (`32..126`, excluding `'\\'`) guarantees lossless `strOfBytes` roundtrip
with zero `'?'`-aliasing. Zero `NatLib`. -/
def isForbiddenPathByte (b : UInt8) : Bool :=
  u64Lt b.toUInt64 32 || !u64Lt b.toUInt64 127 || u8Eq b 92

/-- Check whether a byte component equals `"."` (`[46]`) or `".."` (`[46, 46]`).
Note both palindromes are invariant under reversal. Zero `NatLib`. -/
def isDotOrDotDot (bs : List UInt8) : Bool :=
  bytesEq bs [46] || bytesEq bs [46, 46]

private def parseMkdirpGo (rem : UInt64)
    (curCompRev curPrefixRev : List UInt8)
    (prefixesRev : List (List UInt8)) :
    List UInt8 → Option (List (List UInt8))
  | [] =>
    match curCompRev with
    | [] => none
    | _ :: _ =>
      if isDotOrDotDot curCompRev then none
      else some (revAcc [] (revAcc [] curPrefixRev :: prefixesRev))
  | b :: rest =>
    if u64Eq rem 0 then none
    else if isForbiddenPathByte b then none
    else if u8Eq b 47 then
      match curCompRev with
      | [] => none
      | _ :: _ =>
        if isDotOrDotDot curCompRev then none
        else
          let pfx := revAcc [] curPrefixRev
          parseMkdirpGo (rem - 1) [] (47 :: curPrefixRev) (pfx :: prefixesRev) rest
    else
      parseMkdirpGo (rem - 1) (b :: curCompRev) (b :: curPrefixRev) prefixesRev rest

/-- Tail-recursive, O(1)-stack, structurally recursive O(249) path validator and cumulative
prefix expander (`"a/b/c"` → `some ["a", "a/b", "a/b/c"]`). Zero `NatLib` and immune to
`UInt64` length wraparound (terminates in at most 250 steps on arbitrarily long inputs).

Returns `none` on empty input, `> 249` bytes, leading `'/'`, trailing `'/'`, consecutive `"//"`,
any `"."` or `".."` component, backslash `'\\'` (`92`), control bytes (`< 32` or `127`), or
non-ASCII bytes (`≥ 128`). -/
def parseMkdirpPrefixes (bs : List UInt8) : Option (List (List UInt8)) :=
  parseMkdirpGo maxMkdirpPathBytes [] [] [] bs

/-- Format the stdout summary line:
- `"created <created> dirs: <path>\n"` when `created ≠ 0`,
- `"exists: <path>\n"` when `created = 0`.
Tail-recursive, zero `NatLib`. -/
def formatMkdirpSummary (pathBytes : List UInt8) (created : UInt64) : List UInt8 :=
  if u64Eq created 0 then
    listApp [101, 120, 105, 115, 116, 115, 58, 32] (listApp pathBytes [10])
  else
    listApp [99, 114, 101, 97, 116, 101, 100, 32]
      (listApp (u64ToDecBytes created)
        (listApp [32, 100, 105, 114, 115, 58, 32]
          (listApp pathBytes [10])))

/-! ## 3. Pure-Ix Actor Driver (`runFsMkdirpDyn`) -/

private def emitWrite (pending : List UInt8) (created total : UInt64) :
    ConsoleFsStep MkdirpState :=
  let (hd, tl) := splitBytesSlice maxChunkBytes pending
  ConsoleFsStep.consoleWrite (strOfBytes hd) (MkdirpState.afterWrite tl created total)

private def advancePrefix (pathBytes : List UInt8) (rest : List (List UInt8))
    (created total : UInt64) : ConsoleFsStep MkdirpState :=
  match rest with
  | [] =>
    emitWrite (formatMkdirpSummary pathBytes created) created total
  | p :: more =>
    ConsoleFsStep.sendFrozen 0 (DirCap.mkdirReq (strOfBytes p))
      (MkdirpState.waitMkdirSend pathBytes p more created total)

/-- Pure-Ix **`ix-mkdirp` Capability-Scoped Recursive Directory Creation** actor driver
(`capFsActorDyn`):
- `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`, delivered as
  `ConsoleFsEvent.okReply` tag 4 by `tender.c`).
- Startup expects `ConsoleFsEvent.okCfg (StreamConfig.pattern path) _` with a valid path under
  `parseMkdirpPrefixes`; any other event, config variant, or rejected path fails closed with
  `ConsoleFsStep.exit errInval` (`22`) and zero FS RPCs.
- Walks cumulative prefixes `[p1, ..., pk]`:
  1. Sends `DirCap.mkdirReq (strOfBytes p)` on `ch0` and receives `FsResp` on `ch1`.
  2. On `FsResp.okUnit _` or `FsResp.okWrite _`, increments `created` and advances.
  3. On `FsResp.err errExist` (`17`), sends `DirCap.statReq (strOfBytes p)` on `ch0` and
     receives `FsResp` on `ch1`: `FsResp.okStat kind _ _` with `kind = kindDir` (`2`) advances
     without incrementing `created`; any non-directory kind fails closed with
     `log 709 errNotDir 0 (done errNotDir)` (`exit 20`); `FsResp.err es` logs `709 es 0` and
     exits `es`.
  4. On any other `FsResp.err e`, logs `tag=709 v0=e v1=0` and exits `e`.
- On completion, emits `formatMkdirpSummary` via lazy `splitBytesSlice maxChunkBytes`
  `consoleWrite` slices, logs `tag=720 v0=created v1=totalPrefixes`, and exits `0`.
- Fails closed with `exit 32` (`EPIPE`) on FS IPC channel errors and `exit 91` on unexpected
  events, unexpected `FsResp` variants, or `consoleWrite` errors. -/
def runFsMkdirpDyn (st : MkdirpState) (ev : ConsoleFsEvent) : ConsoleFsStep MkdirpState :=
  match st with
  | MkdirpState.init =>
    match ev with
    | ConsoleFsEvent.okCfg (StreamConfig.pattern path) _ =>
      let bs := path.toByteArray.data.toList
      match parseMkdirpPrefixes bs with
      | none => ConsoleFsStep.exit errInval
      | some prefixes =>
        match prefixes with
        | [] => ConsoleFsStep.exit errInval
        | p :: rest =>
          let total := listLenU64 prefixes
          ConsoleFsStep.sendFrozen 0 (DirCap.mkdirReq (strOfBytes p))
            (MkdirpState.waitMkdirSend bs p rest 0 total)
    | _ => ConsoleFsStep.exit errInval
  | MkdirpState.waitMkdirSend pathBytes cur rest created total =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (MkdirpState.waitMkdirResp pathBytes cur rest created total)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | MkdirpState.waitMkdirResp pathBytes cur rest created total =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okWrite _ | FsResp.okUnit _ =>
        advancePrefix pathBytes rest (created + 1) total
      | FsResp.err e =>
        if u64Eq e errExist then
          ConsoleFsStep.sendFrozen 0 (DirCap.statReq (strOfBytes cur))
            (MkdirpState.waitStatSend pathBytes rest created total)
        else
          ConsoleFsStep.log 709 e 0 (MkdirpState.done e)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | MkdirpState.waitStatSend pathBytes rest created total =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      ConsoleFsStep.recv 1 (MkdirpState.waitStatResp pathBytes rest created total)
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | MkdirpState.waitStatResp pathBytes rest created total =>
    match ev with
    | ConsoleFsEvent.okReply rep _ =>
      match rep with
      | FsResp.okStat kind _ _ =>
        if u64Eq kind kindDir then
          advancePrefix pathBytes rest created total
        else
          ConsoleFsStep.log 709 errNotDir 0 (MkdirpState.done errNotDir)
      | FsResp.err es =>
        ConsoleFsStep.log 709 es 0 (MkdirpState.done es)
      | _ => ConsoleFsStep.exit 91
    | ConsoleFsEvent.err _ => ConsoleFsStep.exit 32
    | _ => ConsoleFsStep.exit 91
  | MkdirpState.afterWrite pending created total =>
    match ev with
    | ConsoleFsEvent.okWord _ =>
      match pending with
      | [] =>
        ConsoleFsStep.log 720 created total (MkdirpState.done 0)
      | _ :: _ =>
        emitWrite pending created total
    | _ => ConsoleFsStep.exit 91
  | MkdirpState.done code =>
    ConsoleFsStep.exit code

/-! ## 4. Machine-Checked Soundness, Validation & Fail-Closed Proofs -/

private theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hx]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    | succ k =>
      rw [hx] at h
      cases h
  · intro h
    subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp
    simp

private theorem u64Eq_false_iff (a b : UInt64) : u64Eq a b = false ↔ a ≠ b := by
  cases h : u64Eq a b with
  | true =>
    have heq := (u64Eq_iff a b).mp h
    simp [heq]
  | false =>
    simp only [true_iff]
    intro heq
    have ht := (u64Eq_iff a b).mpr heq
    rw [h] at ht
    cases ht

private theorem u64_sub_one_toNat {x : UInt64} (hx : x ≠ 0) :
    (x - 1).toNat = x.toNat - 1 := by
  have hpos : 0 < x.toNat := by
    cases h : x.toNat with
    | zero => exact absurd (UInt64.toNat_inj.mp h) hx
    | succ _ => omega
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr hpos
  rw [UInt64.toNat_sub_of_le x 1 hle]
  rfl

private theorem isForbiddenPathByte_iff (b : UInt8) :
    isForbiddenPathByte b = true ↔ b.toNat < 32 ∨ 127 ≤ b.toNat ∨ b = 92 := by
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hlt32 : u64Lt b.toUInt64 32 = decide (b.toNat < 32) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  have hlt127 : u64Lt b.toUInt64 127 = decide (b.toNat < 127) := by
    rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
  unfold isForbiddenPathByte
  rw [hlt32, hlt127, u8Eq_eq_decide]
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    Nat.not_lt, or_assoc]

private theorem strOfBytes_size (bs : List UInt8) :
    (strOfBytes bs).toByteArray.size = bs.length := by
  have h := congrArg List.length (strOfBytes_toByteArray bs)
  rw [Array.length_toList, sanitizeAscii_length] at h
  exact h

private theorem parseMkdirpGo_some_inv (rem : UInt64)
    (curCompRev curPrefixRev : List UInt8) (prefixesRev : List (List UInt8))
    (bs : List UInt8) (ps : List (List UInt8))
    (h : parseMkdirpGo rem curCompRev curPrefixRev prefixesRev bs = some ps)
    (hRem : rem.toNat + curPrefixRev.length ≤ maxMkdirpPathBytes.toNat)
    (hComp : curCompRev.length ≤ curPrefixRev.length)
    (hPfxs : ∀ p ∈ prefixesRev,
      1 ≤ p.length ∧ p.length ≤ maxMkdirpPathBytes.toNat ∧
      ∃ suf, p ++ suf = curPrefixRev.reverse) :
    bs.length ≤ rem.toNat ∧
    (∀ b ∈ bs, isForbiddenPathByte b = false) ∧
    ps ≠ [] ∧
    (∃ init, ps = init ++ [curPrefixRev.reverse ++ bs]) ∧
    (∀ p ∈ ps,
      1 ≤ p.length ∧ p.length ≤ maxMkdirpPathBytes.toNat ∧
      ∃ suf, p ++ suf = curPrefixRev.reverse ++ bs) := by
  induction bs generalizing rem curCompRev curPrefixRev prefixesRev with
  | nil =>
    unfold parseMkdirpGo at h
    cases curCompRev with
    | nil => cases h
    | cons c cs =>
      dsimp only at h
      split at h
      · cases h
      · injection h with hps
        subst hps
        have hlenPos : 1 ≤ curPrefixRev.length := by
          simp only [List.length_cons] at hComp
          omega
        have hlenLe : curPrefixRev.length ≤ maxMkdirpPathBytes.toNat := by omega
        have hrev : revAcc [] (revAcc [] curPrefixRev :: prefixesRev) =
            prefixesRev.reverse ++ [curPrefixRev.reverse] := by
          simp [revAcc_eq]
        rw [hrev]
        refine ⟨Nat.zero_le _, (fun _ hm => nomatch hm), ?_, ⟨prefixesRev.reverse, by simp⟩, ?_⟩
        · intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen
        · intro p hp
          rw [List.mem_append, List.mem_reverse, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · rcases hPfxs p hp with ⟨h1, h2, suf, hsuf⟩
            exact ⟨h1, h2, suf, by simpa using hsuf⟩
          · exact ⟨by simpa using hlenPos, by simpa using hlenLe, [], by simp⟩
  | cons b rest ih =>
    unfold parseMkdirpGo at h
    cases hz : u64Eq rem 0 with
    | true =>
      rw [hz] at h
      cases h
    | false =>
      have hne0 : rem ≠ 0 := (u64Eq_false_iff rem 0).mp hz
      have hremPos : 0 < rem.toNat := by
        cases h0 : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h0) hne0
        | succ _ => omega
      have hsub : (rem - 1).toNat = rem.toNat - 1 := u64_sub_one_toNat hne0
      simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      cases hforb : isForbiddenPathByte b with
      | true =>
        simp only [hforb, ↓reduceIte] at h
        cases h
      | false =>
        simp only [hforb, Bool.false_eq_true, ↓reduceIte] at h
        cases hslash : u8Eq b 47 with
        | true =>
          have hb47 : b = 47 := by
            rw [u8Eq_eq_decide] at hslash
            exact of_decide_eq_true hslash
          simp only [hslash, ↓reduceIte] at h
          cases curCompRev with
          | nil => cases h
          | cons c cs =>
            dsimp only at h
            cases hdot : isDotOrDotDot (c :: cs) with
            | true =>
              simp only [hdot, ↓reduceIte] at h
              cases h
            | false =>
              simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
              have hlenPos : 1 ≤ curPrefixRev.length := by
                simp only [List.length_cons] at hComp
                omega
              have hlenLe : curPrefixRev.length ≤ maxMkdirpPathBytes.toNat := by omega
              have hRem' : (rem - 1).toNat + (47 :: curPrefixRev).length ≤ maxMkdirpPathBytes.toNat := by
                simp only [List.length_cons, hsub]
                omega
              have hPfxs' : ∀ p ∈ (revAcc [] curPrefixRev :: prefixesRev),
                  1 ≤ p.length ∧ p.length ≤ maxMkdirpPathBytes.toNat ∧
                  ∃ suf, p ++ suf = (47 :: curPrefixRev).reverse := by
                intro p hp
                cases hp with
                | head =>
                  refine ⟨by simpa [revAcc_eq] using hlenPos,
                          by simpa [revAcc_eq] using hlenLe,
                          [47], by simp [revAcc_eq]⟩
                | tail _ hm =>
                  rcases hPfxs p hm with ⟨h1, h2, suf, hsuf⟩
                  exact ⟨h1, h2, suf ++ [47], by
                    rw [List.reverse_cons, ← List.append_assoc, hsuf]⟩
              have ⟨hLenRest, hNoForbRest, hNe, ⟨init, hLast⟩, hAll⟩ :=
                ih (rem - 1) [] (47 :: curPrefixRev) (revAcc [] curPrefixRev :: prefixesRev)
                  h hRem' (Nat.zero_le _) hPfxs'
              have hCat : (47 :: curPrefixRev).reverse ++ rest =
                  curPrefixRev.reverse ++ (b :: rest) := by
                subst hb47
                simp [List.reverse_cons, List.append_assoc]
              rw [hCat] at hLast hAll
              refine ⟨by simp only [List.length_cons]; omega, ?_, hNe, ⟨init, hLast⟩, hAll⟩
              intro x hx
              cases hx with
              | head => exact hforb
              | tail _ hm => exact hNoForbRest x hm
        | false =>
          simp only [hslash, Bool.false_eq_true, ↓reduceIte] at h
          have hRem' : (rem - 1).toNat + (b :: curPrefixRev).length ≤ maxMkdirpPathBytes.toNat := by
            simp only [List.length_cons, hsub]
            omega
          have hComp' : (b :: curCompRev).length ≤ (b :: curPrefixRev).length := by
            simp only [List.length_cons]
            omega
          have hPfxs' : ∀ p ∈ prefixesRev,
              1 ≤ p.length ∧ p.length ≤ maxMkdirpPathBytes.toNat ∧
              ∃ suf, p ++ suf = (b :: curPrefixRev).reverse := by
            intro p hp
            rcases hPfxs p hp with ⟨h1, h2, suf, hsuf⟩
            exact ⟨h1, h2, suf ++ [b], by
              rw [List.reverse_cons, ← List.append_assoc, hsuf]⟩
          have ⟨hLenRest, hNoForbRest, hNe, ⟨init, hLast⟩, hAll⟩ :=
            ih (rem - 1) (b :: curCompRev) (b :: curPrefixRev) prefixesRev
              h hRem' hComp' hPfxs'
          have hCat : (b :: curPrefixRev).reverse ++ rest =
              curPrefixRev.reverse ++ (b :: rest) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hCat] at hLast hAll
          refine ⟨by simp only [List.length_cons]; omega, ?_, hNe, ⟨init, hLast⟩, hAll⟩
          intro x hx
          cases hx with
          | head => exact hforb
          | tail _ hm => exact hNoForbRest x hm

/-- Empty path `""` is rejected (`none`). -/
theorem parseMkdirpPrefixes_empty : parseMkdirpPrefixes [] = none := rfl

/-- Leading `'/'` (`47`) is rejected (`none`). -/
theorem parseMkdirpPrefixes_leading_slash (rest : List UInt8) :
    parseMkdirpPrefixes (47 :: rest) = none := rfl

private theorem parseMkdirpGo_after_slash_none (rem : UInt64)
    (curCompRev curPrefixRev : List UInt8) (prefixesRev : List (List UInt8))
    (pre tail : List UInt8)
    (htail : ∀ r pfx pfxs, parseMkdirpGo r [] pfx pfxs tail = none) :
    parseMkdirpGo rem curCompRev curPrefixRev prefixesRev (pre ++ 47 :: tail) = none := by
  induction pre generalizing rem curCompRev curPrefixRev prefixesRev with
  | nil =>
    simp only [List.nil_append]
    unfold parseMkdirpGo
    split
    · rfl
    · split
      · rfl
      · split
        · cases curCompRev with
          | nil => rfl
          | cons c cs =>
            dsimp only
            split
            · rfl
            · exact htail _ _ _
        · rename_i hne
          exact absurd (by decide : u8Eq 47 47 = true) hne
  | cons b rest ih =>
    simp only [List.cons_append]
    unfold parseMkdirpGo
    split
    · rfl
    · split
      · rfl
      · split
        · cases curCompRev with
          | nil => rfl
          | cons c cs =>
            dsimp only
            split
            · rfl
            · exact ih _ _ _ _
        · exact ih _ _ _ _

private theorem parseMkdirpGo_emptyComp_nil (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev [] = none := rfl

private theorem parseMkdirpGo_emptyComp_slash (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) (s : List UInt8) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev (47 :: s) = none := by
  unfold parseMkdirpGo
  split
  · rfl
  · rfl

/-- Trailing `'/'` (`47`) is rejected (`none`). -/
theorem parseMkdirpPrefixes_trailing_slash (pre : List UInt8) :
    parseMkdirpPrefixes (pre ++ [47]) = none :=
  parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] pre []
    parseMkdirpGo_emptyComp_nil

/-- Consecutive `"//"` anywhere in the path is rejected (`none`). -/
theorem parseMkdirpPrefixes_double_slash (pre suf : List UInt8) :
    parseMkdirpPrefixes (pre ++ [47, 47] ++ suf) = none := by
  simpa [parseMkdirpPrefixes, List.append_assoc] using
    parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] pre (47 :: suf)
      (fun r pfx pfxs => parseMkdirpGo_emptyComp_slash r pfx pfxs suf)

private theorem parseMkdirpGo_emptyComp_dot_end (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev [46] = none := by
  unfold parseMkdirpGo
  split
  · rfl
  · rfl

private theorem parseMkdirpGo_emptyComp_dot_slash (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) (s : List UInt8) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev (46 :: 47 :: s) = none := by
  unfold parseMkdirpGo
  split
  · rfl
  · simp only [show isForbiddenPathByte 46 = false by decide,
               show u8Eq 46 47 = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold parseMkdirpGo
    split
    · rfl
    · rfl

private theorem parseMkdirpGo_emptyComp_dotdot_end (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev [46, 46] = none := by
  unfold parseMkdirpGo
  split
  · rfl
  · simp only [show isForbiddenPathByte 46 = false by decide,
               show u8Eq 46 47 = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold parseMkdirpGo
    split
    · rfl
    · rfl

private theorem parseMkdirpGo_emptyComp_dotdot_slash (rem : UInt64)
    (curPrefixRev : List UInt8) (prefixesRev : List (List UInt8)) (s : List UInt8) :
    parseMkdirpGo rem [] curPrefixRev prefixesRev (46 :: 46 :: 47 :: s) = none := by
  unfold parseMkdirpGo
  split
  · rfl
  · simp only [show isForbiddenPathByte 46 = false by decide,
               show u8Eq 46 47 = false by decide, Bool.false_eq_true, ↓reduceIte]
    unfold parseMkdirpGo
    split
    · rfl
    · simp only [show isForbiddenPathByte 46 = false by decide,
                 show u8Eq 46 47 = false by decide, Bool.false_eq_true, ↓reduceIte]
      unfold parseMkdirpGo
      split
      · rfl
      · rfl

/-- Any path component equal to `"."` (`[46]`) — sole, leading, middle, or trailing — is
rejected (`none`). -/
theorem parseMkdirpPrefixes_dot (pre suf : List UInt8)
    (hpre : pre = [] ∨ ∃ p, pre = p ++ [47])
    (hsuf : suf = [] ∨ ∃ s, suf = 47 :: s) :
    parseMkdirpPrefixes (pre ++ [46] ++ suf) = none := by
  rcases hpre with rfl | ⟨p, rfl⟩
  · rcases hsuf with rfl | ⟨s, rfl⟩
    · exact parseMkdirpGo_emptyComp_dot_end maxMkdirpPathBytes [] []
    · exact parseMkdirpGo_emptyComp_dot_slash maxMkdirpPathBytes [] [] s
  · rcases hsuf with rfl | ⟨s, rfl⟩
    · simpa [parseMkdirpPrefixes, List.append_assoc] using
        parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] p [46]
          parseMkdirpGo_emptyComp_dot_end
    · simpa [parseMkdirpPrefixes, List.append_assoc] using
        parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] p (46 :: 47 :: s)
          (fun r pfx pfxs => parseMkdirpGo_emptyComp_dot_slash r pfx pfxs s)

/-- Any path component equal to `".."` (`[46, 46]`) — sole, leading, middle, or trailing — is
rejected (`none`). -/
theorem parseMkdirpPrefixes_dotdot (pre suf : List UInt8)
    (hpre : pre = [] ∨ ∃ p, pre = p ++ [47])
    (hsuf : suf = [] ∨ ∃ s, suf = 47 :: s) :
    parseMkdirpPrefixes (pre ++ [46, 46] ++ suf) = none := by
  rcases hpre with rfl | ⟨p, rfl⟩
  · rcases hsuf with rfl | ⟨s, rfl⟩
    · exact parseMkdirpGo_emptyComp_dotdot_end maxMkdirpPathBytes [] []
    · exact parseMkdirpGo_emptyComp_dotdot_slash maxMkdirpPathBytes [] [] s
  · rcases hsuf with rfl | ⟨s, rfl⟩
    · simpa [parseMkdirpPrefixes, List.append_assoc] using
        parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] p [46, 46]
          parseMkdirpGo_emptyComp_dotdot_end
    · simpa [parseMkdirpPrefixes, List.append_assoc] using
        parseMkdirpGo_after_slash_none maxMkdirpPathBytes [] [] [] p (46 :: 46 :: 47 :: s)
          (fun r pfx pfxs => parseMkdirpGo_emptyComp_dotdot_slash r pfx pfxs s)

/-- Any path containing backslash `'\\'` (`92`) is rejected (`none`). -/
theorem parseMkdirpPrefixes_backslash (bs : List UInt8) (h : (92 : UInt8) ∈ bs) :
    parseMkdirpPrefixes bs = none := by
  cases hp : parseMkdirpPrefixes bs with
  | none => rfl
  | some ps =>
    have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps hp
      (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
    have hf := hinv.2.1 92 h
    have ht : isForbiddenPathByte 92 = true := (isForbiddenPathByte_iff 92).mpr (Or.inr (Or.inr rfl))
    rw [hf] at ht
    cases ht

/-- Any path containing an ASCII control byte (`< 32` or `127`) is rejected (`none`). -/
theorem parseMkdirpPrefixes_control_byte (bs : List UInt8) (b : UInt8)
    (hmem : b ∈ bs) (hctrl : b.toNat < 32 ∨ b = 127) :
    parseMkdirpPrefixes bs = none := by
  cases hp : parseMkdirpPrefixes bs with
  | none => rfl
  | some ps =>
    have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps hp
      (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
    have hf := hinv.2.1 b hmem
    have ht : isForbiddenPathByte b = true :=
      (isForbiddenPathByte_iff b).mpr (match hctrl with
        | Or.inl h => Or.inl h
        | Or.inr h => Or.inr (Or.inl (by subst h; decide)))
    rw [hf] at ht
    cases ht

/-- Any path containing a non-ASCII byte (`≥ 128`) is rejected (`none`), preventing
`strOfBytes` `'?'`-aliasing onto unrelated sibling paths. -/
theorem parseMkdirpPrefixes_non_ascii (bs : List UInt8) (b : UInt8)
    (hmem : b ∈ bs) (hhi : 128 ≤ b.toNat) :
    parseMkdirpPrefixes bs = none := by
  cases hp : parseMkdirpPrefixes bs with
  | none => rfl
  | some ps =>
    have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps hp
      (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
    have hf := hinv.2.1 b hmem
    have ht : isForbiddenPathByte b = true :=
      (isForbiddenPathByte_iff b).mpr (Or.inr (Or.inl (by omega)))
    rw [hf] at ht
    cases ht

/-- Lossless `strOfBytes` roundtrip on every prefix emitted by `parseMkdirpPrefixes`:
no accepted path or cumulative prefix can ever be altered or aliased by ASCII sanitization. -/
theorem parseMkdirpPrefixes_strOfBytes_exact (bs : List UInt8) (ps : List (List UInt8))
    (h : parseMkdirpPrefixes bs = some ps) :
    ∀ p ∈ ps, (strOfBytes p).toByteArray.data.toList = p := by
  have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps h
    (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
  intro p hp
  rcases hinv.2.2.2.2 p hp with ⟨_, _, suf, hsuf⟩
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  have hmap : p.map sanitizeAsciiByte = p.map id := by
    apply List.map_congr_left
    intro b hb
    have hb_bs : b ∈ bs := by
      have : b ∈ p ++ suf := List.mem_append_left suf hb
      simpa [hsuf] using this
    have hf := hinv.2.1 b hb_bs
    have hlt127 : b.toNat < 127 := by
      by_cases hlt : b.toNat < 127
      · exact hlt
      · have ht : isForbiddenPathByte b = true :=
          (isForbiddenPathByte_iff b).mpr (Or.inr (Or.inl (by omega)))
        rw [hf] at ht; cases ht
    exact sanitizeAsciiByte_ascii (by omega)
  rw [hmap, List.map_id]

/-- Any path strictly longer than `maxMkdirpPathBytes` (`255` bytes) is rejected (`none`),
with zero `UInt64` length wraparound for arbitrary list lengths. -/
theorem parseMkdirpPrefixes_too_long (bs : List UInt8)
    (hlen : maxMkdirpPathBytes.toNat < bs.length) :
    parseMkdirpPrefixes bs = none := by
  cases hp : parseMkdirpPrefixes bs with
  | none => rfl
  | some ps =>
    have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps hp
      (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
    have hle := hinv.1
    omega

/-- **Prefix-expansion soundness & bounds:** whenever `parseMkdirpPrefixes bs = some ps`,
`bs.length ≤ 255`, `ps` is non-empty, `ps` ends in `bs`, and every prefix `p ∈ ps` has
`1 ≤ p.length ≤ 255` and is a prefix of `bs`. -/
theorem parseMkdirpPrefixes_bounds (bs : List UInt8) (ps : List (List UInt8))
    (h : parseMkdirpPrefixes bs = some ps) :
    bs.length ≤ maxMkdirpPathBytes.toNat ∧
    ps ≠ [] ∧
    (∃ init, ps = init ++ [bs]) ∧
    ∀ p ∈ ps, 1 ≤ p.length ∧ p.length ≤ maxMkdirpPathBytes.toNat ∧ ∃ suf, p ++ suf = bs := by
  have hinv := parseMkdirpGo_some_inv maxMkdirpPathBytes [] [] [] bs ps h
    (by simp) (Nat.le_refl _) (fun _ hm => nomatch hm)
  simpa using ⟨hinv.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩

private theorem emitWrite_consoleWrite_bounded (pending : List UInt8) (created total : UInt64)
    (text : String) (next : MkdirpState)
    (h : emitWrite pending created total = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  unfold emitWrite at h
  injection h with htext _
  subst htext
  rw [strOfBytes_size]
  exact splitBytesSlice_fst_length_le maxChunkBytes pending

private theorem advancePrefix_consoleWrite_bounded (pathBytes : List UInt8)
    (rest : List (List UInt8)) (created total : UInt64)
    (text : String) (next : MkdirpState)
    (h : advancePrefix pathBytes rest created total = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases rest with
  | nil => exact emitWrite_consoleWrite_bounded _ created total text next h
  | cons p more => simp [advancePrefix] at h

/-- **Bounded `consoleWrite` invariant on the executed `runFsMkdirpDyn`:** every
`ConsoleFsStep.consoleWrite text next` emitted by `runFsMkdirpDyn` across all states and events
satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (`4,093` bytes). -/
theorem runFsMkdirpDyn_consoleWrite_bounded (st : MkdirpState) (ev : ConsoleFsEvent)
    (text : String) (next : MkdirpState)
    (h : runFsMkdirpDyn st ev = ConsoleFsStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev with
    | okCfg cfg info =>
      cases cfg with
      | pattern path =>
        dsimp only [runFsMkdirpDyn] at h
        cases hp : parseMkdirpPrefixes path.toByteArray.data.toList with
        | none => rw [hp] at h; cases h
        | some prefixes =>
          rw [hp] at h
          cases prefixes <;> cases h
      | _ => simp [runFsMkdirpDyn] at h
    | _ => simp [runFsMkdirpDyn] at h
  | waitMkdirSend _ _ _ _ _ =>
    cases ev <;> simp [runFsMkdirpDyn] at h
  | waitMkdirResp pathBytes cur rest created total =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okWrite _ =>
        exact advancePrefix_consoleWrite_bounded pathBytes rest (created + 1) total text next h
      | okUnit _ =>
        exact advancePrefix_consoleWrite_bounded pathBytes rest (created + 1) total text next h
      | err e =>
        dsimp only [runFsMkdirpDyn] at h
        split at h <;> cases h
      | _ => simp [runFsMkdirpDyn] at h
    | _ => simp [runFsMkdirpDyn] at h
  | waitStatSend _ _ _ _ =>
    cases ev <;> simp [runFsMkdirpDyn] at h
  | waitStatResp pathBytes rest created total =>
    cases ev with
    | okReply rep _ =>
      cases rep with
      | okStat kind _ _ =>
        dsimp only [runFsMkdirpDyn] at h
        split at h
        · exact advancePrefix_consoleWrite_bounded pathBytes rest created total text next h
        · cases h
      | _ => simp [runFsMkdirpDyn] at h
    | _ => simp [runFsMkdirpDyn] at h
  | afterWrite pending created total =>
    cases ev with
    | okWord _ =>
      dsimp only [runFsMkdirpDyn] at h
      cases pending with
      | nil => cases h
      | cons b more =>
        exact emitWrite_consoleWrite_bounded (b :: more) created total text next h
    | _ => simp [runFsMkdirpDyn] at h
  | done _ =>
    simp [runFsMkdirpDyn] at h

/-- **Exact channel capability discipline:** every `sendFrozen` emitted by `runFsMkdirpDyn`
targets `ch0` (`DirCap.reqChan`), and every `recv` targets `ch1` (`DirCap.respChan`). -/
theorem runFsMkdirpDyn_chan_bounds (st : MkdirpState) (ev : ConsoleFsEvent) :
    (∀ ch req next, runFsMkdirpDyn st ev = ConsoleFsStep.sendFrozen ch req next → ch = 0) ∧
    (∀ ch next, runFsMkdirpDyn st ev = ConsoleFsStep.recv ch next → ch = 1) := by
  constructor
  · intro ch req next h
    cases st with
    | init =>
      cases ev with
      | okCfg cfg _ =>
        cases cfg with
        | pattern path =>
          dsimp only [runFsMkdirpDyn] at h
          cases hp : parseMkdirpPrefixes path.toByteArray.data.toList with
          | none => rw [hp] at h; cases h
          | some prefixes =>
            rw [hp] at h
            cases prefixes with
            | nil => cases h
            | cons p rest => injection h with hch; exact hch.symm
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | waitMkdirSend _ _ _ _ _ => cases ev <;> simp [runFsMkdirpDyn] at h
    | waitMkdirResp pathBytes cur rest created total =>
      cases ev with
      | okReply rep _ =>
        cases rep with
        | okWrite _ =>
          cases rest with
          | nil => simp [runFsMkdirpDyn, advancePrefix, emitWrite] at h
          | cons p more => simp [runFsMkdirpDyn, advancePrefix] at h; exact h.1.symm
        | okUnit _ =>
          cases rest with
          | nil => simp [runFsMkdirpDyn, advancePrefix, emitWrite] at h
          | cons p more => simp [runFsMkdirpDyn, advancePrefix] at h; exact h.1.symm
        | err e =>
          dsimp only [runFsMkdirpDyn] at h
          split at h
          · injection h with hch; exact hch.symm
          · cases h
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | waitStatSend _ _ _ _ => cases ev <;> simp [runFsMkdirpDyn] at h
    | waitStatResp pathBytes rest created total =>
      cases ev with
      | okReply rep _ =>
        cases rep with
        | okStat kind _ _ =>
          dsimp only [runFsMkdirpDyn] at h
          split at h
          · cases rest with
            | nil => simp [advancePrefix, emitWrite] at h
            | cons p more => simp [advancePrefix] at h; exact h.1.symm
          · cases h
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | afterWrite pending _ _ =>
      cases ev with
      | okWord _ =>
        cases pending <;> simp [runFsMkdirpDyn, emitWrite] at h
      | _ => simp [runFsMkdirpDyn] at h
    | done _ => simp [runFsMkdirpDyn] at h
  · intro ch next h
    cases st with
    | init =>
      cases ev with
      | okCfg cfg _ =>
        cases cfg with
        | pattern path =>
          dsimp only [runFsMkdirpDyn] at h
          cases hp : parseMkdirpPrefixes path.toByteArray.data.toList with
          | none => rw [hp] at h; cases h
          | some prefixes =>
            rw [hp] at h
            cases prefixes <;> cases h
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | waitMkdirSend _ _ _ _ _ =>
      cases ev <;> simp [runFsMkdirpDyn] at h
      exact h.1.symm
    | waitMkdirResp _ _ rest _ _ =>
      cases ev with
      | okReply rep _ =>
        cases rep with
        | okWrite _ => cases rest <;> simp [runFsMkdirpDyn, advancePrefix, emitWrite] at h
        | okUnit _ => cases rest <;> simp [runFsMkdirpDyn, advancePrefix, emitWrite] at h
        | err _ => dsimp only [runFsMkdirpDyn] at h; split at h <;> cases h
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | waitStatSend _ _ _ _ =>
      cases ev <;> simp [runFsMkdirpDyn] at h
      exact h.1.symm
    | waitStatResp _ rest _ _ =>
      cases ev with
      | okReply rep _ =>
        cases rep with
        | okStat _ _ _ =>
          dsimp only [runFsMkdirpDyn] at h
          split at h
          · cases rest <;> simp [advancePrefix, emitWrite] at h
          · cases h
        | _ => simp [runFsMkdirpDyn] at h
      | _ => simp [runFsMkdirpDyn] at h
    | afterWrite pending _ _ =>
      cases ev with
      | okWord _ => cases pending <;> simp [runFsMkdirpDyn, emitWrite] at h
      | _ => simp [runFsMkdirpDyn] at h
    | done _ => simp [runFsMkdirpDyn] at h

/-- **Fail-closed startup:** any non-`okCfg` event, non-`.pattern` `StreamConfig`, or path
rejected by `parseMkdirpPrefixes` immediately exits with `errInval` (`22`) and emits zero FS
RPCs. -/
theorem runFsMkdirpDyn_rejects_bad_cfg (ev : ConsoleFsEvent)
    (hbad : ∀ path info ps,
      ev = ConsoleFsEvent.okCfg (StreamConfig.pattern path) info →
      parseMkdirpPrefixes path.toByteArray.data.toList ≠ some ps) :
    runFsMkdirpDyn MkdirpState.init ev = ConsoleFsStep.exit errInval := by
  cases ev with
  | okCfg cfg info =>
    cases cfg with
    | pattern path =>
      dsimp only [runFsMkdirpDyn]
      cases hp : parseMkdirpPrefixes path.toByteArray.data.toList with
      | none => rfl
      | some ps => exact absurd hp (hbad path info ps rfl)
    | file _ => rfl
    | pair _ _ => rfl
  | init => rfl
  | okWord _ => rfl
  | okObj _ _ => rfl
  | err _ => rfl
  | okReply _ _ => rfl

/-- **`EEXIST` followed by non-directory `stat` fails closed:** when `mkdir` returns
`FsResp.err errExist` (`17`), `runFsMkdirpDyn` issues `DirCap.statReq` on the colliding prefix;
if `stat` returns `FsResp.okStat kind _ _` with `kind ≠ kindDir` (e.g., an existing regular
file `kindFile = 1`), it logs `tag=709 v0=errNotDir v1=0` and exits with `errNotDir` (`20`). -/
theorem runFsMkdirpDyn_eexist_non_dir_fails_closed
    (pathBytes cur : List UInt8) (rest : List (List UInt8))
    (created total info1 w info2 kind sz mtime : UInt64)
    (evDone : ConsoleFsEvent)
    (hNotDir : kind ≠ kindDir) :
    let st1 := MkdirpState.waitMkdirResp pathBytes cur rest created total
    let st2 := MkdirpState.waitStatSend pathBytes rest created total
    let st3 := MkdirpState.waitStatResp pathBytes rest created total
    runFsMkdirpDyn st1 (ConsoleFsEvent.okReply (FsResp.err errExist) info1) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq (strOfBytes cur)) st2 ∧
    runFsMkdirpDyn st2 (ConsoleFsEvent.okWord w) =
      ConsoleFsStep.recv 1 st3 ∧
    runFsMkdirpDyn st3 (ConsoleFsEvent.okReply (FsResp.okStat kind sz mtime) info2) =
      ConsoleFsStep.log 709 errNotDir 0 (MkdirpState.done errNotDir) ∧
    runFsMkdirpDyn (MkdirpState.done errNotDir) evDone =
      ConsoleFsStep.exit errNotDir := by
  have heqExist : u64Eq errExist errExist = true := (u64Eq_iff errExist errExist).mpr rfl
  have hneDir : u64Eq kind kindDir = false := (u64Eq_false_iff kind kindDir).mpr hNotDir
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp [runFsMkdirpDyn, heqExist]
  · simp [runFsMkdirpDyn, hneDir]

/-- **`EEXIST` followed by `kindDir` `stat` advances without incrementing `created`:** confirms
idempotent handling of pre-existing directory prefixes (moving to `mkdirReq` on the next
prefix when `rest = p :: more`, or starting summary output with unchanged `created` when
`rest = []`). -/
theorem runFsMkdirpDyn_eexist_dir_preserves_created
    (pathBytes cur : List UInt8) (rest : List (List UInt8))
    (created total info1 w info2 sz mtime : UInt64) :
    let st1 := MkdirpState.waitMkdirResp pathBytes cur rest created total
    let st2 := MkdirpState.waitStatSend pathBytes rest created total
    let st3 := MkdirpState.waitStatResp pathBytes rest created total
    runFsMkdirpDyn st1 (ConsoleFsEvent.okReply (FsResp.err errExist) info1) =
      ConsoleFsStep.sendFrozen 0 (DirCap.statReq (strOfBytes cur)) st2 ∧
    runFsMkdirpDyn st2 (ConsoleFsEvent.okWord w) =
      ConsoleFsStep.recv 1 st3 ∧
    (match rest with
     | [] =>
       let (hd, tl) := splitBytesSlice maxChunkBytes (formatMkdirpSummary pathBytes created)
       runFsMkdirpDyn st3 (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info2) =
         ConsoleFsStep.consoleWrite (strOfBytes hd) (MkdirpState.afterWrite tl created total)
     | p :: more =>
       runFsMkdirpDyn st3 (ConsoleFsEvent.okReply (FsResp.okStat kindDir sz mtime) info2) =
         ConsoleFsStep.sendFrozen 0 (DirCap.mkdirReq (strOfBytes p))
           (MkdirpState.waitMkdirSend pathBytes p more created total)) := by
  have heqExist : u64Eq errExist errExist = true := (u64Eq_iff errExist errExist).mpr rfl
  have heqDir : u64Eq kindDir kindDir = true := (u64Eq_iff kindDir kindDir).mpr rfl
  refine ⟨?_, rfl, ?_⟩
  · simp [runFsMkdirpDyn, heqExist]
  · cases rest with
    | nil => simp [runFsMkdirpDyn, heqDir, advancePrefix, emitWrite]
    | cons p more => simp [runFsMkdirpDyn, heqDir, advancePrefix]

/-- **Non-`EEXIST` `mkdir` FS error fails closed:** any `FsResp.err e` with `e ≠ errExist`
(such as `EACCES = 13` on a read-only `DirCap` or `ENOTDIR = 20`) logs `tag=709 v0=e v1=0`
and transitions to `MkdirpState.done e`, exiting with `e`. -/
theorem runFsMkdirpDyn_fs_err_fails_closed
    (pathBytes cur : List UInt8) (rest : List (List UInt8))
    (created total e info : UInt64) (evDone : ConsoleFsEvent)
    (hNeExist : e ≠ errExist) :
    runFsMkdirpDyn (MkdirpState.waitMkdirResp pathBytes cur rest created total)
      (ConsoleFsEvent.okReply (FsResp.err e) info) =
      ConsoleFsStep.log 709 e 0 (MkdirpState.done e) ∧
    runFsMkdirpDyn (MkdirpState.done e) evDone =
      ConsoleFsStep.exit e := by
  have hne : u64Eq e errExist = false := (u64Eq_false_iff e errExist).mpr hNeExist
  exact ⟨by simp [runFsMkdirpDyn, hne], rfl⟩

/-- **`stat` FS error fails closed:** if the follow-up `DirCap.statReq` returns `FsResp.err es`,
`runFsMkdirpDyn` logs `tag=709 v0=es v1=0` and exits with `es`. -/
theorem runFsMkdirpDyn_stat_err_fails_closed
    (pathBytes : List UInt8) (rest : List (List UInt8))
    (created total es info : UInt64) (evDone : ConsoleFsEvent) :
    runFsMkdirpDyn (MkdirpState.waitStatResp pathBytes rest created total)
      (ConsoleFsEvent.okReply (FsResp.err es) info) =
      ConsoleFsStep.log 709 es 0 (MkdirpState.done es) ∧
    runFsMkdirpDyn (MkdirpState.done es) evDone =
      ConsoleFsStep.exit es :=
  ⟨rfl, rfl⟩

/-- **IPC & console error fail-closed:** FS IPC channel errors exit `32` (`EPIPE`), and
`consoleWrite` errors exit `91`. -/
theorem runFsMkdirpDyn_ipc_err_fails_closed
    (pathBytes cur pending : List UInt8) (rest : List (List UInt8))
    (created total code : UInt64) :
    runFsMkdirpDyn (MkdirpState.waitMkdirSend pathBytes cur rest created total)
      (ConsoleFsEvent.err code) = ConsoleFsStep.exit 32 ∧
    runFsMkdirpDyn (MkdirpState.waitMkdirResp pathBytes cur rest created total)
      (ConsoleFsEvent.err code) = ConsoleFsStep.exit 32 ∧
    runFsMkdirpDyn (MkdirpState.waitStatSend pathBytes rest created total)
      (ConsoleFsEvent.err code) = ConsoleFsStep.exit 32 ∧
    runFsMkdirpDyn (MkdirpState.waitStatResp pathBytes rest created total)
      (ConsoleFsEvent.err code) = ConsoleFsStep.exit 32 ∧
    runFsMkdirpDyn (MkdirpState.afterWrite pending created total)
      (ConsoleFsEvent.err code) = ConsoleFsStep.exit 91 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Successful `mkdir` reply (`okUnit` or `okWrite`) increments `created` and advances:**
handles both `FsResp.okUnit _` (returned by `linux_fs_sip.c`) and `FsResp.okWrite _`. -/
theorem runFsMkdirpDyn_mkdir_ok_increments
    (pathBytes cur : List UInt8) (rest : List (List UInt8))
    (created total v info : UInt64) :
    let st := MkdirpState.waitMkdirResp pathBytes cur rest created total
    let expected :=
      match rest with
      | [] =>
        let (hd, tl) := splitBytesSlice maxChunkBytes (formatMkdirpSummary pathBytes (created + 1))
        ConsoleFsStep.consoleWrite (strOfBytes hd) (MkdirpState.afterWrite tl (created + 1) total)
      | p :: more =>
        ConsoleFsStep.sendFrozen 0 (DirCap.mkdirReq (strOfBytes p))
          (MkdirpState.waitMkdirSend pathBytes p more (created + 1) total)
    runFsMkdirpDyn st (ConsoleFsEvent.okReply (FsResp.okUnit v) info) = expected ∧
    runFsMkdirpDyn st (ConsoleFsEvent.okReply (FsResp.okWrite v) info) = expected := by
  cases rest <;> exact ⟨rfl, rfl⟩

end IxOS.Util.Mkdirp
