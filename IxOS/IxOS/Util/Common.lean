import IxOS.Fs
import IxOS.Abi
import IxOS.Stream

/-!
# `IxOS.Util.Common` — Shared Pure-Ix `IxCC`-Safe Utility Helpers & Console Actor ABI

Provides common tail-recursive, O(1)-stack, zero-`NatLib`, `Init`-only primitives shared across
all pure-Ix IxOS shell utilities (`IxOS.Util.*`), together with machine-checked soundness
theorems (standard Lean axioms only):

- Tail-recursive list & byte helpers (`revAcc`, `listRev`, `appRev`, `listApp`, `listLenU64`,
  `bytesEq`, `splitLines`, `joinLines`) with exact algebraic specifications.
- Zero-`NatLib` decimal and hex encoding/decoding (`u64ToDecBytes`, `parseU64Bytes`,
  `u64ToHex16Bytes`, `u32ToHex8Bytes`) using `IxOS.Fs.{u8Eq, u64Eq, u64Lt}`.
- ASCII-safe `strOfBytes` carrying an erased `ByteArray.IsValidUTF8` proof (zero runtime
  UTF-8 validation cost).
- Exact `tender.c` actor ABI extensions (`ConsoleStreamStep`, `ConsoleFsStep`) exposing
  `consoleWrite` (`tag 11`) to stream sinks (`ix-print`, `ix-cksum`) and FS actors (`ix-tree`).
-/

set_option autoImplicit false

namespace IxOS.Util

open IxOS.Fs
open IxOS.Abi
open IxOS.Stream

/-! ## 1. `UInt64` Termination & Tail-Recursive List/Byte Helpers -/

theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

/-- Tail-recursive reverse-append (`xs.reverse ++ acc`). -/
def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

/-- Tail-recursive list reversal. -/
def listRev {α : Type} (xs : List α) : List α :=
  revAcc [] xs

/-- Tail-recursive append-via-reverse (`xs.reverse ++ ys`). -/
def appRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appRev xs (x :: ys)

/-- Tail-recursive list append (`xs ++ ys`). -/
def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

private def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | [] => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

/-- Tail-recursive `UInt64` list length (zero `Nat` arithmetic). -/
def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

/-- Tail-recursive byte-list equality using branchless `IxOS.Fs.u8Eq`. -/
def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => if u8Eq a b then bytesEq as bs else false
  | _, _ => false

theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

theorem listRev_eq {α : Type} (xs : List α) :
    listRev xs = xs.reverse := by
  simp [listRev, revAcc_eq]

theorem appRev_eq {α : Type} (xs ys : List α) :
    appRev xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [appRev, ih, List.reverse_cons, List.append_assoc]

theorem listApp_eq {α : Type} (xs ys : List α) :
    listApp xs ys = xs ++ ys := by
  simp [listApp, appRev_eq, revAcc_eq]

theorem bytesEq_iff (xs ys : List UInt8) :
    bytesEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [bytesEq]
  | cons a as ih =>
    cases ys with
    | nil => simp [bytesEq]
    | cons b bs =>
      simp only [bytesEq, u8Eq_eq_decide]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab]

theorem bytesEq_refl (xs : List UInt8) : bytesEq xs xs = true :=
  (bytesEq_iff xs xs).mpr rfl

/-! ## 2. Zero-`NatLib` Decimal & Hex Encoding/Decoding -/

private def u64ToDecGo (rem n : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    let q := n / 10
    let d := n - q * 10
    let acc' := ((48 : UInt8) + d.toUInt8) :: acc
    if u64Eq q 0 then acc' else u64ToDecGo (rem - 1) q acc'
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Render a `UInt64` as ASCII decimal bytes (up to 20 digits, pure `UInt64`/`UInt8`, zero `NatLib`). -/
def u64ToDecBytes (n : UInt64) : List UInt8 :=
  u64ToDecGo 20 n []

private def parseU64Go (acc : UInt64) : List UInt8 → Option UInt64
  | [] => some acc
  | b :: rest =>
    let v := b.toUInt64
    if u64Lt 47 v && u64Lt v 58 then
      parseU64Go (acc * 10 + (v - 48)) rest
    else none

/-- Parse a non-empty ASCII decimal byte list into `UInt64` (fails closed on empty or non-digit). -/
def parseU64Bytes : List UInt8 → Option UInt64
  | [] => none
  | bs => parseU64Go 0 bs

/-- Parse a decimal `String` into `UInt64`. -/
def parseU64Str (s : String) : Option UInt64 :=
  parseU64Bytes s.toByteArray.data.toList

private def hexDigitByte (nib : UInt64) : UInt8 :=
  if u64Lt nib 10 then (48 : UInt8) + nib.toUInt8
  else (87 : UInt8) + nib.toUInt8

private def u64ToHexNGo (rem x : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => u64ToHexNGo (rem - 1) (x >>> 4) (hexDigitByte (x &&& 15) :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Render a `UInt64` as 16 lowercase ASCII hex bytes. -/
def u64ToHex16Bytes (v : UInt64) : List UInt8 :=
  u64ToHexNGo 16 v []

/-- Render the low 32 bits of a `UInt64` as 8 lowercase ASCII hex bytes. -/
def u32ToHex8Bytes (v : UInt64) : List UInt8 :=
  u64ToHexNGo 8 v []

theorem hexDigitByte_lt_128 (nib : UInt64) :
    nib.toNat < 16 → (hexDigitByte nib).toNat < 128 := by
  intro hlt
  have h8 : nib.toUInt8.toNat = nib.toNat := by
    rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  unfold hexDigitByte
  split
  · rw [UInt8.toNat_add, h8]
    have h48 : (48 : UInt8).toNat = 48 := rfl
    rw [h48, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [UInt8.toNat_add, h8]
    have h87 : (87 : UInt8).toNat = 87 := rfl
    rw [h87, Nat.mod_eq_of_lt (by omega)]; omega

private theorem u64ToDec_digit_toNat (n : UInt64) :
    let q := n / 10
    let d := n - q * 10
    q.toNat = n.toNat / 10 ∧ ((48 : UInt8) + d.toUInt8).toNat = 48 + n.toNat % 10 := by
  have hn : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have hq : (n / 10).toNat = n.toNat / 10 := by
    rw [UInt64.toNat_div]; rfl
  have hmul : ((n / 10) * 10).toNat = (n.toNat / 10) * 10 := by
    rw [UInt64.toNat_mul, hq]
    have h10 : (10 : UInt64).toNat = 10 := rfl
    rw [h10, Nat.mod_eq_of_lt (by omega)]
  have hle : (n / 10) * 10 ≤ n := UInt64.le_iff_toNat_le.mpr (by rw [hmul]; omega)
  have hd : (n - (n / 10) * 10).toNat = n.toNat % 10 := by
    rw [UInt64.toNat_sub_of_le n ((n / 10) * 10) hle, hmul]; omega
  have hdu8 : (n - (n / 10) * 10).toUInt8.toNat = n.toNat % 10 := by
    rw [UInt64.toNat_toUInt8, hd, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hq, ?_⟩
  rw [UInt8.toNat_add, hdu8]
  have h48 : (48 : UInt8).toNat = 48 := rfl
  rw [h48, Nat.mod_eq_of_lt (by omega)]

private theorem u64ToDecGo_digits (rem n : UInt64) (acc : List UInt8)
    (hacc : ∀ b ∈ acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    ∀ b ∈ u64ToDecGo rem n acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction h : rem.toNat generalizing rem n acc with
  | zero =>
    unfold u64ToDecGo
    split
    · exact hacc
    · omega
  | succ k ih =>
    unfold u64ToDecGo
    split
    · omega
    · have hdig := (u64ToDec_digit_toNat n).2
      have hacc' : ∀ b ∈ (((48 : UInt8) + (n - (n / 10) * 10).toUInt8) :: acc),
          48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
        intro b hb
        cases hb with
        | head => omega
        | tail _ hm => exact hacc b hm
      by_cases hq : u64Eq (n / 10) 0 = true
      · simp only [hq, ↓reduceIte]; exact hacc'
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < rem.toNat := by omega
        have hsub : (rem - 1).toNat = k := by
          have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hpos
          rw [UInt64.toNat_sub_of_le rem 1 hle]; simp; omega
        exact ih (rem - 1) (n / 10) _ hacc' hsub

theorem u64ToDecBytes_digits (n : UInt64) :
    ∀ b ∈ u64ToDecBytes n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 :=
  u64ToDecGo_digits 20 n [] (fun _ h => nomatch h)

private theorem u64ToHexNGo_length (rem x : UInt64) (acc : List UInt8) :
    (u64ToHexNGo rem x acc).length = rem.toNat + acc.length := by
  induction h : rem.toNat generalizing rem x acc with
  | zero =>
    unfold u64ToHexNGo
    split
    · simp
    · rename_i _ hne; omega
  | succ k ih =>
    unfold u64ToHexNGo
    have hpos : 0 < rem.toNat := by omega
    have hsub : (rem - 1).toNat = k := by
      have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hpos
      rw [UInt64.toNat_sub_of_le rem 1 hle]
      simp; omega
    split
    · rename_i hz; omega
    · rw [ih (rem - 1) (x >>> 4) (hexDigitByte (x &&& 15) :: acc) hsub]
      simp; omega

theorem u64ToHex16Bytes_length (v : UInt64) : (u64ToHex16Bytes v).length = 16 := by
  simpa [u64ToHex16Bytes] using u64ToHexNGo_length 16 v []

theorem u32ToHex8Bytes_length (v : UInt64) : (u32ToHex8Bytes v).length = 8 := by
  simpa [u32ToHex8Bytes] using u64ToHexNGo_length 8 v []

theorem parseU64Bytes_nil : parseU64Bytes [] = none := rfl

/-! ## 3. ASCII-Safe `String` Construction (Zero Runtime UTF-8 Validation Cost) -/

/-- Map non-ASCII bytes (`≥ 128`) to `'?'` (`63`) while preserving ASCII bytes verbatim. -/
def sanitizeAsciiByte (b : UInt8) : UInt8 :=
  if u64Lt b.toUInt64 128 then b else 63

private def sanitizeAsciiRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => sanitizeAsciiRev (sanitizeAsciiByte b :: acc) rest

/-- Tail-recursive ASCII sanitization over a byte list. -/
def sanitizeAscii (bs : List UInt8) : List UInt8 :=
  revAcc [] (sanitizeAsciiRev [] bs)

theorem sanitizeAsciiByte_lt (b : UInt8) : (sanitizeAsciiByte b).toNat < 128 := by
  unfold sanitizeAsciiByte
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide (by omega) (by decide), h64]
  split
  · rename_i h; exact of_decide_eq_true h
  · decide

theorem sanitizeAsciiByte_ascii {b : UInt8} (hb : b.toNat < 128) :
    sanitizeAsciiByte b = b := by
  unfold sanitizeAsciiByte
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide (by omega) (by decide), h64]
  simp [hb]

private theorem sanitizeAsciiRev_eq (acc bs : List UInt8) :
    sanitizeAsciiRev acc bs = (bs.map sanitizeAsciiByte).reverse ++ acc := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih => simp [sanitizeAsciiRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

theorem sanitizeAscii_eq (bs : List UInt8) :
    sanitizeAscii bs = bs.map sanitizeAsciiByte := by
  simp [sanitizeAscii, revAcc_eq, sanitizeAsciiRev_eq]

theorem sanitizeAscii_length (bs : List UInt8) :
    (sanitizeAscii bs).length = bs.length := by
  rw [sanitizeAscii_eq, List.length_map]

theorem sanitizeAscii_idem (bs : List UInt8) :
    sanitizeAscii (sanitizeAscii bs) = sanitizeAscii bs := by
  rw [sanitizeAscii_eq, sanitizeAscii_eq, List.map_map]
  exact List.map_congr_left fun b _ => sanitizeAsciiByte_ascii (sanitizeAsciiByte_lt b)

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

/-- Construct a valid UTF-8 `String` from `List UInt8` (ASCII preserved verbatim, bytes `≥ 128`
mapped to `'?'`; carries an erased `ByteArray.IsValidUTF8` proof, zero `NatLib`). -/
def strOfBytes (bs : List UInt8) : String :=
  String.ofByteArray (ByteArray.mk (sanitizeAscii bs).toArray)
    (ByteArray.IsValidUTF8.intro ((sanitizeAscii bs).map fun b => Char.ofNat b.toNat)
      (by
        rw [utf8Encode_ascii (sanitizeAscii bs)]
        intro b hb
        rw [sanitizeAscii_eq, List.mem_map] at hb
        rcases hb with ⟨x, _, rfl⟩
        exact sanitizeAsciiByte_lt x))

theorem strOfBytes_toByteArray (bs : List UInt8) :
    (strOfBytes bs).toByteArray.data.toList = sanitizeAscii bs := by
  simp [strOfBytes]

/-! ## 4. Console-Capable Actor ABI (`tags 0..11`, Exact `tender.c` Alignment) -/

/-- Stream-sink actor step supporting `consoleWrite` (`tag 11`) in exact `tender.c`
constructor tag order (`0..11`). Used by `ix-print` and `ix-cksum`. -/
inductive ConsoleStreamStep (S : Type) where
  | exit            (code : UInt64)
  | yield           (next : S)
  | log             (code v0 v1 : UInt64) (next : S)
  | sendFrozen      (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | sendOwned       (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | recv            (chanIdx : UInt64) (next : S)
  | callWord        (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen      (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)
  | callOwned       (slotIdx : UInt64) (val : StreamMsg) (retOwned : UInt64) (next : S)
  | sendStream      (chanIdx : UInt64) (val : StreamMsg) (next : S)
  | consoleReadLine (next : S)
  | consoleWrite    (text : String) (next : S)

/-- FS-actor step supporting `consoleWrite` (`tag 11`) in exact `tender.c` constructor
tag order (`0..11`). `ch0` = `DirCap.reqChan` (`FsReq`), `ch1` = `DirCap.respChan` (`FsResp`).
Used by `ix-tree`. -/
inductive ConsoleFsStep (S : Type) where
  | exit            (code : UInt64)
  | yield           (next : S)
  | log             (code v0 v1 : UInt64) (next : S)
  | sendFrozen      (chanIdx : UInt64) (val : FsReq) (next : S)
  | sendOwned       (chanIdx : UInt64) (val : FsReq) (next : S)
  | recv            (chanIdx : UInt64) (next : S)
  | callWord        (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen      (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | callOwned       (slotIdx : UInt64) (val : FsResp) (retOwned : UInt64) (next : S)
  | sendStream      (chanIdx : UInt64) (val : FsReq) (next : S)
  | consoleReadLine (next : S)
  | consoleWrite    (text : String) (next : S)

/-- FS-actor event matching `tender.c` `ixos_actor_entry` (`evTag 0..5`):
`recv 1` delivers `okReply (rep : FsResp)` at `evTag 4`. -/
inductive ConsoleFsEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : FsResp) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : FsResp) (info : UInt64)
  | okCfg   (cfg : StreamConfig) (info : UInt64)

end IxOS.Util
