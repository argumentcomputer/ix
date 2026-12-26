import IxOS.Abi

/-!
# `IxOS.FsAbi` — Shared Actor ABI & `IxCC`-Safe Byte/String Helpers for Pure-Ix FS SIPs

Provides the exact `ixos_actor_entry` (`IxOS/tender/tender.c`) event (`tags 0..7`) and step
(`tags 0..38`) inductives shared across all pure-Ix Filesystem & Storage SIPs:
- `IxOS.FsServer` (100% pure-Ix Host-Mount Linux FS Driver SIP, MockFS, and MemFS actors),
- `IxOS.ObjectStore` (100% pure-Ix §2.7 BLAKE3 `StoreCap` & Typed-Object `PF_R` Cache SIP),

plus reusable `IxCC`-safe, zero-`NatLib`, structurally recursive `List UInt8` / `ByteArray` /
`String` / `Hash256` hex utilities with machine-checked UTF-8 validity proofs.
-/

set_option autoImplicit false

namespace IxOS.FsAbi

open IxOS.Fs
open IxOS.Abi

/-! ## 1. Extended FS Server Actor ABI (`evTag 0..7`, `stepTag 0..38`) -/

/-- Polymorphic extended actor event matching `IxOS/tender/tender.c` `ixos_actor_entry`
(`evTag 0..7` in exact constructor order):
- `0`: `init`
- `1`: `okWord (val : UInt64)`
- `2`: `okObj (obj : Obj) (info : UInt64)` — client request (for `recvAnyChan`, `info = readyCid`)
- `3`: `err (code : UInt64)` — positive errno, or `(1 << 32) | readyCid` on `recvAnyChan` EOF
- `4`: `okReply (rep : Rep) (info : UInt64)` — `freezeVal` `PF_R` pointer, `hostFsStat`, `recv 1`
- `5`: `okCfg (cfg : StreamConfig) (info : UInt64)`
- `6`: `okBytes (bs : ByteArray) (info : UInt64)` — `hostFsRead` / `hostFsReaddir` bytes
- `7`: `okAux (aux : Aux) (info : UInt64)` — secondary channel reply (e.g. backing `FsResp`) -/
inductive FsServerEvent (Obj Rep Aux : Type) where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : Obj) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : Rep) (info : UInt64)
  | okCfg   (cfg : StreamConfig) (info : UInt64)
  | okBytes (bs : ByteArray) (info : UInt64)
  | okAux   (aux : Aux) (info : UInt64)

/-- Extended actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` (`tag 0..38` in
exact constructor order: `0..27` match `IxOS.Shell.ExtendedActorStep` / `IxOS.Steward.CapActorStep`,
and `28..38` add multi-client `recvAnyChan`, `openChanPeer`, `freezeVal`, host-FS `fsMountHolder`
I/O ops, and `getChanId`). -/
inductive FsServerStep (S A B : Type) where
  | exit              (code : UInt64)
  | yield             (next : S)
  | log               (code v0 v1 : UInt64) (next : S)
  | sendFrozen        (chanIdx : UInt64) (val : A) (next : S)
  | sendOwned         (chanIdx : UInt64) (val : A) (next : S)
  | recv              (chanIdx : UInt64) (next : S)
  | callWord          (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen        (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | callOwned         (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | sendStream        (chanIdx : UInt64) (val : A) (next : S)
  | consoleReadLine   (next : S)
  | consoleWrite      (text : String) (next : S)
  | lookupEntry       (target : Hash256) (next : S)
  | readStoreChunk    (name : String) (offset : UInt64) (next : S)
  | loadCodeChunks    (chunks : List ByteArray) (next : S)
  | openChan          (typeHash : Hash256) (cap : UInt64) (next : S)
  | killSip           (sid : UInt64) (next : S)
  | spawnTyped        (target : Hash256) (args : List DynSpawnArg) (next : S)
  | callPureFrozen    (target argType retType : Hash256) (val : FsResp) (next : S)
  | sendChan          (cid : UInt64) (typeHash : Hash256) (val : A) (next : S)
  | recvChan          (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)
  | spawnRaw          (target : Hash256) (a0 a1 a2 : UInt64) (next : S)
  | sendAuxChan       (cid : UInt64) (typeHash : Hash256) (val : B) (next : S)
  | getBootInfo       (next : S)
  | stageCodeChunk    (chunk : ByteArray) (flags : UInt64) (next : S)
  | dropCaps          (mask : UInt64) (next : S)
  | queryMonitorStats (next : S)
  | spawnTypedCaps    (target : Hash256) (capMask : UInt64) (args : List DynSpawnArg) (next : S)
  -- Tag 28: multi-client `ixos_ipc_recv_any` across `cids` (up to 32 channels).
  | recvAnyChan       (cids : List UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)
  -- Tag 29: zero-SipId peer channel minting via `ixos_open_chan_peer`.
  | openChanPeer      (viaCid senderIsCaller : UInt64) (typeHash : Hash256) (cap : UInt64) (next : S)
  -- Tag 30: evacuate + seal (`rc=INT32_MIN`) + `mprotect(PROT_READ)` into a cached `PF_R` arena.
  | freezeVal         (typeHash : Hash256) (val : A) (next : S)
  -- Tags 31..37: capability-gated host `--mount` FS I/O ops (`fsMountHolder` SIP ONLY!).
  | hostFsStat        (path : String) (next : S)
  | hostFsRead        (path : String) (offset len : UInt64) (next : S)
  | hostFsWrite       (path : String) (offset flags : UInt64) (data : ByteArray) (next : S)
  | hostFsReaddir     (path : String) (next : S)
  | hostFsMkdir       (path : String) (next : S)
  | hostFsUnlink      (path : String) (isDir : UInt64) (next : S)
  | hostFsRename      (oldPath newPath : String) (next : S)
  -- Tag 38: read actor channel ID `chans[idx]` (`idx ∈ 0..3`).
  | getChanId         (idx : UInt64) (next : S)

/-- Bit 32 sentinel set on `FsServerEvent.err code` when `recvAnyChan` hits peer EOF (`-104`). -/
def recvAnyEofBit : UInt64 := 0x100000000

/-- Positive errno `EMFILE` (24) when `MountCap` table is full. -/
def errMFile : UInt64 := 24

/-- Positive errno `ENOSYS` (38). -/
def errNoSys : UInt64 := 38

/-- Positive errno `ENOTEMPTY` (39) when removing a non-empty directory. -/
def errNotEmpty : UInt64 := 39

/-! ## 2. Shared `IxCC`-Safe Pure-`Init` List, Byte, String & Hex Helpers (Zero `NatLib`) -/

theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

/-- Tail-recursive list reverse-append (`revAcc acc xs = xs.reverse ++ acc`). -/
def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

/-- Tail-recursive list reverse. -/
def listRev {α : Type} (xs : List α) : List α :=
  revAcc [] xs

/-- Tail-recursive reverse-prefix append (`appRev xs ys = xs.reverse ++ ys`). -/
def appRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appRev xs (x :: ys)

/-- Tail-recursive list append (O(N), zero stack overflow). -/
def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

/-- Measure list length as immediate `UInt64` (zero `NatLib`). -/
def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | [] => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

/-- Byte-list equality using branchless `u8Eq` (zero `NatLib`). -/
def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: xs, b :: ys => if u8Eq a b then bytesEq xs ys else false
  | _, _ => false

/-- Lexicographic byte-list comparison (`<`) using branchless `u8Eq`/`u64Lt` (zero `NatLib`). -/
def bytesLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
    if u8Eq a b then bytesLt xs ys else u64Lt a.toUInt64 b.toUInt64

/-- Extract raw bytes of a `String` as `List UInt8` (zero `NatLib`). -/
def bytesOfStr (s : String) : List UInt8 :=
  s.toByteArray.data.toList

/-- String equality using branchless `bytesEq` (zero `NatLib`). -/
def strEq (a b : String) : Bool :=
  bytesEq (bytesOfStr a) (bytesOfStr b)

/-- Build a `ByteArray` from `List UInt8`. -/
def byteArrayOfList (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

/-- Extract bytes of a `ByteArray` as `List UInt8`. -/
def listOfByteArray (bs : ByteArray) : List UInt8 :=
  bs.data.toList

theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

theorem listRev_eq {α : Type} (xs : List α) : listRev xs = xs.reverse := by
  simp [listRev, revAcc_eq]

theorem appRev_eq {α : Type} (xs ys : List α) :
    appRev xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [appRev, ih, List.reverse_cons, List.append_assoc]

theorem listApp_eq {α : Type} (xs ys : List α) :
    listApp xs ys = xs ++ ys := by
  simp [listApp, appRev_eq, revAcc_eq]

theorem u8Eq_iff (a b : UInt8) : u8Eq a b = true ↔ a = b := by
  unfold u8Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have h0 : a ^^^ b = 0 := UInt8.toNat_inj.mp hx
      have hxor : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h0
      have hcancel : (a ^^^ b) ^^^ b = a := by
        apply UInt8.toBitVec_inj.mp
        simp [BitVec.xor_assoc]
      have hzero : (0 : UInt8) ^^^ b = b := by
        apply UInt8.toBitVec_inj.mp
        simp
      rw [hcancel, hzero] at hxor
      exact hxor
    | succ k => rw [hx] at h; cases h
  · intro h
    subst h
    have h0 : (a ^^^ a).toNat = 0 := by
      have : a ^^^ a = 0 := by apply UInt8.toBitVec_inj.mp; simp
      rw [this]; rfl
    rw [h0]

theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have h0 : a ^^^ b = 0 := UInt64.toNat_inj.mp hx
      have hxor : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h0
      have hcancel : (a ^^^ b) ^^^ b = a := by
        apply UInt64.toBitVec_inj.mp
        simp [BitVec.xor_assoc]
      have hzero : (0 : UInt64) ^^^ b = b := by
        apply UInt64.toBitVec_inj.mp
        simp
      rw [hcancel, hzero] at hxor
      exact hxor
    | succ k => rw [hx] at h; cases h
  · intro h
    subst h
    have h0 : (a ^^^ a).toNat = 0 := by
      have : a ^^^ a = 0 := by apply UInt64.toBitVec_inj.mp; simp
      rw [this]; rfl
    rw [h0]

theorem bytesEq_iff (xs ys : List UInt8) : bytesEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [bytesEq]
  | cons a xs ih =>
    cases ys with
    | nil => simp [bytesEq]
    | cons b ys =>
      simp only [bytesEq]
      cases hab : u8Eq a b
      · have hne : a ≠ b := fun h => by rw [(u8Eq_iff a b).mpr h] at hab; cases hab
        simp [hne]
      · have heq : a = b := (u8Eq_iff a b).mp hab
        subst heq
        simp [ih ys]

theorem strEq_iff (a b : String) : strEq a b = true ↔ a = b := by
  unfold strEq bytesOfStr
  rw [bytesEq_iff]
  constructor
  · intro h
    have harr : a.toByteArray.data = b.toByteArray.data := Array.ext' h
    have hba : a.toByteArray = b.toByteArray := ByteArray.ext harr
    exact String.toByteArray_inj.mp hba
  · intro h
    subst h
    rfl

private def sanitizeAsciiByte (b : UInt8) : UInt8 :=
  if u64Lt b.toUInt64 128 then b else 63

private def sanitizeAsciiRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => sanitizeAsciiRev (sanitizeAsciiByte b :: acc) rest

private def sanitizeAscii (bs : List UInt8) : List UInt8 :=
  revAcc [] (sanitizeAsciiRev [] bs)

private theorem sanitizeAsciiByte_lt (b : UInt8) : (sanitizeAsciiByte b).toNat < 128 := by
  unfold sanitizeAsciiByte
  split
  · rename_i h
    by_cases hlt : b.toNat < 128
    · exact hlt
    · exfalso
      unfold u64Lt u64Eq at h
      have hb256 : b.toNat < 256 := b.toBitVec.isLt
      have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
      have h128 : (128 : UInt64).toNat = 128 := by decide
      cases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with
      | inl heq =>
        have hbeq : b.toUInt64 = 128 := UInt64.toNat_inj.mp (by omega)
        rw [hbeq] at h
        simp at h
      | inr hgt =>
        have hsub : ((128 : UInt64) - b.toUInt64).toNat = 2 ^ 64 - b.toNat + 128 := by
          rw [UInt64.toNat_sub, h64, h128, Nat.mod_eq_of_lt (by omega)]
        have hshr : ((128 : UInt64) - b.toUInt64).toNat >>> 63 = 1 := by
          rw [hsub, Nat.shiftRight_eq_div_pow]; omega
        simp [hshr] at h
  · decide

private theorem sanitizeAsciiRev_eq (acc bs : List UInt8) :
    sanitizeAsciiRev acc bs = (bs.map sanitizeAsciiByte).reverse ++ acc := by
  induction bs generalizing acc with
  | nil => simp [sanitizeAsciiRev]
  | cons b rest ih => simp [sanitizeAsciiRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

theorem sanitizeAscii_eq (bs : List UInt8) :
    sanitizeAscii bs = bs.map sanitizeAsciiByte := by
  simp [sanitizeAscii, revAcc_eq, sanitizeAsciiRev_eq]

private theorem flatMap_utf8EncodeChar_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    List.flatMap String.utf8EncodeChar (bs.map fun b => Char.ofNat b.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toNat < 128 := h b (List.mem_cons_self ..)
    have hch : (Char.ofNat b.toNat).val.toNat = b.toNat := by
      have hval : Nat.isValidChar b.toNat := Or.inl (Nat.lt_trans hb (by decide))
      simp [Char.ofNat, hval, Char.ofNatAux]
    have henc : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
      unfold String.utf8EncodeChar
      rw [hch]
      have hle : b.toNat ≤ 127 := Nat.le_of_lt_succ hb
      simp only [hle, ↓reduceIte, UInt8.ofNat_toNat]
    simp [List.flatMap_cons, henc, ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

private theorem utf8Encode_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    (bs.map fun b => Char.ofNat b.toNat).utf8Encode = ByteArray.mk bs.toArray := by
  unfold List.utf8Encode
  rw [flatMap_utf8EncodeChar_ascii bs h]
  apply ByteArray.ext
  simp

private inductive Step2 where
  | stop
  | go (dummy : UInt64) (next : Step2)

private def strOfBytesGo (f : Step2) (bs : List UInt8) : String :=
  match f with
  | Step2.stop =>
    String.ofByteArray (ByteArray.mk (sanitizeAscii bs).toArray)
      (ByteArray.IsValidUTF8.intro ((sanitizeAscii bs).map fun b => Char.ofNat b.toNat)
        (by
          rw [utf8Encode_ascii (sanitizeAscii bs)]
          intro b hb
          rw [sanitizeAscii_eq, List.mem_map] at hb
          rcases hb with ⟨x, _, rfl⟩
          exact sanitizeAsciiByte_lt x))
  | Step2.go _ s =>
    let r := strOfBytesGo s bs
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Construct a valid UTF-8 `String` from `List UInt8` (ASCII `< 128` preserved verbatim;
erased `IsValidUTF8` proof, zero `NatLib`, kept out-of-line for compact `IxCC` codegen). -/
def strOfBytes (bs : List UInt8) : String :=
  strOfBytesGo Step2.stop bs

theorem bytesOfStr_strOfBytes_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    bytesOfStr (strOfBytes bs) = bs := by
  unfold bytesOfStr strOfBytes strOfBytesGo
  change (sanitizeAscii bs).toArray.toList = bs
  rw [List.toList_toArray]
  rw [sanitizeAscii_eq]
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toNat < 128 := h b (List.mem_cons_self ..)
    have hlt : u64Lt b.toUInt64 128 = true := by
      unfold u64Lt u64Eq
      have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
      have h128 : (128 : UInt64).toNat = 128 := by decide
      have hsub : ((128 : UInt64) - b.toUInt64).toNat = 128 - b.toNat := by
        rw [UInt64.toNat_sub_of_le (128 : UInt64) b.toUInt64 (UInt64.le_iff_toNat_le.mpr (by omega)), h128, h64]
      have hshrNat : (128 - b.toUInt64).toNat >>> 63 = 0 := by
        rw [hsub, Nat.shiftRight_eq_div_pow]; omega
      have hne : (b.toUInt64 ^^^ 128).toNat ≠ 0 := by
        intro hz
        have heq : b.toUInt64 = 128 := (u64Eq_iff b.toUInt64 128).mp (by unfold u64Eq; rw [hz])
        have := congrArg UInt64.toNat heq
        omega
      cases hxn : (b.toUInt64 ^^^ 128).toNat with
      | zero => exact absurd hxn hne
      | succ _ => simp [hshrNat]
    have hsb : sanitizeAsciiByte b = b := by unfold sanitizeAsciiByte; simp [hlt]
    simp [List.map_cons, hsb, ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

/-- Lowercase ASCII hex digit for nibble `n < 16` (`'0'..'9'`, `'a'..'f'`, zero `NatLib`). -/
def hexNibble (n : UInt64) : UInt8 :=
  let v := n &&& 0xF
  if u64Lt v 10 then (48 + v).toUInt8 else (87 + v).toUInt8

/-- Append 8 lowercase hex bytes for a 32-bit lane `w` to `acc` in reverse order. -/
private def pushHex32Rev (w : UInt64) (acc : List UInt8) : List UInt8 :=
  let b0 := hexNibble (w >>> 28)
  let b1 := hexNibble (w >>> 24)
  let b2 := hexNibble (w >>> 20)
  let b3 := hexNibble (w >>> 16)
  let b4 := hexNibble (w >>> 12)
  let b5 := hexNibble (w >>> 8)
  let b6 := hexNibble (w >>> 4)
  let b7 := hexNibble w
  b7 :: b6 :: b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: acc

/-- Format a 256-bit `Hash256` as 64 lowercase hex ASCII bytes (zero `NatLib`). -/
def hash256ToHexBytes (h : Hash256) : List UInt8 :=
  let r := pushHex32Rev h.h7 (pushHex32Rev h.h6 (pushHex32Rev h.h5 (pushHex32Rev h.h4
    (pushHex32Rev h.h3 (pushHex32Rev h.h2 (pushHex32Rev h.h1 (pushHex32Rev h.h0 [])))))))
  revAcc [] r

/-- Format a 256-bit `Hash256` as a 64-character lowercase hex `String`. -/
def hash256ToHexStr (h : Hash256) : String :=
  strOfBytes (hash256ToHexBytes h)

/-- Format a `UInt64` `< 2^63` as decimal ASCII bytes (zero `NatLib`). -/
private def decBytesGo (rem : UInt64) (v : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    if u64Eq v 0 then acc
    else
      let d := v % 10
      let q := v / 10
      decBytesGo (rem - 1) q ((48 + d).toUInt8 :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Format a `UInt64` as decimal ASCII bytes (`0` -> `"0"`). -/
def u64ToDecBytes (v : UInt64) : List UInt8 :=
  if u64Eq v 0 then [48] else decBytesGo 20 v []

end IxOS.FsAbi
