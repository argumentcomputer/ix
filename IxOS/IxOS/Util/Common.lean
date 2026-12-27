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

/-! ## 5. Reusable Bounded Slicer, Overflow-Checked `< 2^63` Parser, Escape Decoder & Lex Order -/

private def takeBytesSliceRev (rem : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: bs =>
    if u64Eq rem 0 then (acc, b :: bs)
    else takeBytesSliceRev (rem - 1) (b :: acc) bs

/-- Tail-recursive, structurally recursive O(1)-stack byte-list slicer (zero `NatLib`):
splits `bs` into `(hd, tl)` with `hd ++ tl = bs` and `hd.length ≤ cap.toNat`. -/
def splitBytesSlice (cap : UInt64) (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (hdRev, tl) := takeBytesSliceRev cap [] bs
  (revAcc [] hdRev, tl)

private theorem takeBytesSliceRev_len_ge (rem : UInt64) (acc bs : List UInt8) :
    acc.length ≤ (takeBytesSliceRev rem acc bs).1.length := by
  induction bs generalizing rem acc with
  | nil => simp [takeBytesSliceRev]
  | cons b rest ih =>
    unfold takeBytesSliceRev
    split
    · exact Nat.le_refl _
    · have h := ih (rem - 1) (b :: acc)
      simp only [List.length_cons] at h
      omega

private theorem takeBytesSliceRev_spec (rem : UInt64) (acc bs : List UInt8) :
    let r := takeBytesSliceRev rem acc bs
    r.1.reverse ++ r.2 = acc.reverse ++ bs ∧
    r.1.length ≤ acc.length + rem.toNat ∧
    (0 < rem.toNat → bs ≠ [] → acc.length < r.1.length) := by
  induction bs generalizing rem acc with
  | nil =>
    simp [takeBytesSliceRev]
  | cons b rest ih =>
    unfold takeBytesSliceRev
    by_cases hz : rem = 0
    · subst hz
      have heq : u64Eq 0 0 = true := by decide
      simp [heq]
    · have hpos : 0 < rem.toNat := by
        cases h : rem.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hne : u64Eq rem 0 = false := by
        unfold u64Eq
        have hx : (rem ^^^ 0).toNat = rem.toNat := by simp
        cases h : (rem ^^^ 0).toNat with
        | zero => omega
        | succ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hsub : (rem - 1).toNat = rem.toNat - 1 := by
        have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le rem 1 hle]; rfl
      have ⟨h1, h2, _⟩ := ih (rem - 1) (b :: acc)
      have hge := takeBytesSliceRev_len_ge (rem - 1) (b :: acc) rest
      simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at h1 h2 hge
      refine ⟨h1, by omega, fun _ _ => by omega⟩

theorem splitBytesSlice_append (cap : UInt64) (bs : List UInt8) :
    (splitBytesSlice cap bs).1 ++ (splitBytesSlice cap bs).2 = bs := by
  unfold splitBytesSlice
  have h := (takeBytesSliceRev_spec cap [] bs).1
  simpa [revAcc_eq] using h

theorem splitBytesSlice_fst_length_le (cap : UInt64) (bs : List UInt8) :
    (splitBytesSlice cap bs).1.length ≤ cap.toNat := by
  unfold splitBytesSlice
  have h := (takeBytesSliceRev_spec cap [] bs).2.1
  simpa [revAcc_eq] using h

theorem splitBytesSlice_fst_ne_nil (cap : UInt64) (hcap : 0 < cap.toNat)
    (bs : List UInt8) (hbs : bs ≠ []) :
    (splitBytesSlice cap bs).1 ≠ [] := by
  have h := (takeBytesSliceRev_spec cap [] bs).2.2 hcap hbs
  intro hnil
  simp only [splitBytesSlice] at hnil
  have hlen : (revAcc [] (takeBytesSliceRev cap [] bs).1).length = 0 := by rw [hnil]; rfl
  rw [revAcc_eq, List.append_nil, List.length_reverse] at hlen
  omega

theorem splitBytesSlice_snd_length_lt (cap : UInt64) (hcap : 0 < cap.toNat)
    (bs : List UInt8) (hbs : bs ≠ []) :
    (splitBytesSlice cap bs).2.length < bs.length := by
  have happ := congrArg List.length (splitBytesSlice_append cap bs)
  rw [List.length_append] at happ
  have hne := splitBytesSlice_fst_ne_nil cap hcap bs hbs
  cases h1 : (splitBytesSlice cap bs).1 with
  | nil => exact absurd h1 hne
  | cons _ _ =>
    rw [h1] at happ
    simp only [List.length_cons] at happ
    omega

/-- Overflow-checked `UInt64` decimal parser guaranteeing result `< 2^63` (zero `NatLib`).
Rejects empty input, non-digits, and any value `≥ 2^63`. -/
private def maxU63Div10 : UInt64 := 922337203685477580

private def parseU64Bound63Go (acc : UInt64) : List UInt8 → Option UInt64
  | [] => some acc
  | b :: rest =>
    let v := b.toUInt64
    if u64Lt 47 v && u64Lt v 58 then
      let d := v - 48
      if u64Lt maxU63Div10 acc then none
      else if u64Eq acc maxU63Div10 && u64Lt 7 d then none
      else parseU64Bound63Go (acc * 10 + d) rest
    else none

/-- Parse a non-empty ASCII decimal byte list into a `UInt64` strictly `< 2^63` (zero `NatLib`). -/
def parseU64Bound63 : List UInt8 → Option UInt64
  | [] => none
  | bs => parseU64Bound63Go 0 bs

/-- Parse a decimal `String` into a `UInt64` strictly `< 2^63`. -/
def parseU64StrBound63 (s : String) : Option UInt64 :=
  parseU64Bound63 s.toByteArray.data.toList

theorem parseU64Bound63_nil : parseU64Bound63 [] = none := rfl

private theorem parseU64Bound63Go_lt (acc : UInt64) (hacc : acc.toNat < 2 ^ 63)
    (bs : List UInt8) (v : UInt64) (h : parseU64Bound63Go acc bs = some v) :
    v.toNat < 2 ^ 63 := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseU64Bound63Go, Option.some.injEq] at h
    subst h
    exact hacc
  | cons b rest ih =>
    unfold parseU64Bound63Go at h
    dsimp only at h
    have hb256 : b.toNat < 256 := b.toBitVec.isLt
    have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
    have hmax : maxU63Div10.toNat = 922337203685477580 := by decide
    have h1 : u64Lt 47 b.toUInt64 = decide (47 < b.toNat) := by
      rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
    have h2 : u64Lt b.toUInt64 58 = decide (b.toNat < 58) := by
      rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
    rw [h1, h2] at h
    by_cases hdig : 47 < b.toNat ∧ b.toNat < 58
    · simp only [hdig.1, hdig.2, decide_true, Bool.and_self, ↓reduceIte] at h
      have hd : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
        have hle : (48 : UInt64) ≤ b.toUInt64 := UInt64.le_iff_toNat_le.mpr (by rw [hb64]; show 48 ≤ b.toNat; omega)
        rw [UInt64.toNat_sub_of_le b.toUInt64 48 hle, hb64]; rfl
      have h3 : u64Lt maxU63Div10 acc = decide (922337203685477580 < acc.toNat) := by
        rw [u64Lt_eq_decide (by omega) hacc, hmax]
      rw [h3] at h
      by_cases hgt : 922337203685477580 < acc.toNat
      · simp [hgt] at h
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        have h4 : u64Lt 7 (b.toUInt64 - 48) = decide (7 < b.toNat - 48) := by
          rw [u64Lt_eq_decide (by decide) (by omega), hd]; rfl
        rw [h4] at h
        have heq_iff : u64Eq acc maxU63Div10 = decide (acc.toNat = 922337203685477580) := by
          unfold u64Eq
          by_cases he : acc = maxU63Div10
          · subst he
            simp [hmax]
          · have hneNat : acc.toNat ≠ 922337203685477580 := fun hn =>
              he (UInt64.toNat_inj.mp (by omega))
            have hneXor : (acc ^^^ maxU63Div10).toNat ≠ 0 := by
              intro hz
              apply he
              apply UInt64.toNat_inj.mp
              apply Nat.eq_of_testBit_eq
              intro i
              have htb : (acc ^^^ maxU63Div10).toNat.testBit i = false := by simp [hz]
              rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
              cases ha : acc.toNat.testBit i <;> cases hb : maxU63Div10.toNat.testBit i <;> simp_all
            cases hx : (acc ^^^ maxU63Div10).toNat with
            | zero => exact absurd hx hneXor
            | succ _ => simp [hneNat]
        rw [heq_iff] at h
        by_cases hcap : acc.toNat = 922337203685477580 ∧ 7 < b.toNat - 48
        · simp [hcap.1, hcap.2] at h
        · have hcond : (decide (acc.toNat = 922337203685477580) && decide (7 < b.toNat - 48)) = false := by
            cases hca : decide (acc.toNat = 922337203685477580) <;>
            cases hcb : decide (7 < b.toNat - 48) <;> simp_all
          rw [hcond] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hmul : (acc * 10).toNat = acc.toNat * 10 := by
            rw [UInt64.toNat_mul]
            have h10 : (10 : UInt64).toNat = 10 := rfl
            rw [h10, Nat.mod_eq_of_lt (by omega)]
          have hadd : (acc * 10 + (b.toUInt64 - 48)).toNat = acc.toNat * 10 + (b.toNat - 48) := by
            rw [UInt64.toNat_add, hmul, hd, Nat.mod_eq_of_lt (by omega)]
          have hnext : (acc * 10 + (b.toUInt64 - 48)).toNat < 2 ^ 63 := by omega
          exact ih (acc * 10 + (b.toUInt64 - 48)) hnext h
    · have hcond : (decide (47 < b.toNat) && decide (b.toNat < 58)) = false := by
        by_cases ha : 47 < b.toNat <;> by_cases hb : b.toNat < 58 <;> simp_all
      rw [hcond] at h
      simp at h

theorem parseU64Bound63_lt (bs : List UInt8) (v : UInt64)
    (h : parseU64Bound63 bs = some v) : v.toNat < 2 ^ 63 := by
  cases bs with
  | nil => simp [parseU64Bound63] at h
  | cons b rest =>
    exact parseU64Bound63Go_lt 0 (by decide) (b :: rest) v h

private def unescapeBytesRev (acc : List UInt8) : List UInt8 → Option (List UInt8)
  | [] => some (revAcc [] acc)
  | b :: rest =>
    if u8Eq b 92 then
      match rest with
      | [] => none
      | c :: more =>
        if u8Eq c 110 then unescapeBytesRev (10 :: acc) more       -- \n
        else if u8Eq c 114 then unescapeBytesRev (13 :: acc) more  -- \r
        else if u8Eq c 116 then unescapeBytesRev (9 :: acc) more   -- \t
        else if u8Eq c 115 then unescapeBytesRev (32 :: acc) more  -- \s (space)
        else if u8Eq c 48 then unescapeBytesRev (0 :: acc) more    -- \0 (NUL)
        else if u8Eq c 92 then unescapeBytesRev (92 :: acc) more   -- \\
        else none
    else unescapeBytesRev (b :: acc) rest

/-- Tail-recursive escape decoder (`\n`, `\r`, `\t`, `\s`, `\0`, `\\`); fails closed (`none`)
on trailing `\` or unknown escape sequences. Zero `NatLib`. -/
def unescapeBytes (bs : List UInt8) : Option (List UInt8) :=
  unescapeBytesRev [] bs

private theorem unescapeBytesRev_no_bs (acc bs : List UInt8) (h : ∀ b ∈ bs, b ≠ 92) :
    some (acc.reverse ++ bs) = unescapeBytesRev acc bs := by
  induction bs generalizing acc with
  | nil => simp [unescapeBytesRev, revAcc_eq]
  | cons b rest ih =>
    have hb : b ≠ 92 := h b (List.mem_cons_self ..)
    have hne : u8Eq b 92 = false := by rw [u8Eq_eq_decide]; simp [hb]
    unfold unescapeBytesRev
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hrec := ih (b :: acc) (fun x hx => h x (List.mem_cons_of_mem b hx))
    simpa [List.reverse_cons, List.append_assoc] using hrec

theorem unescapeBytes_no_backslash (bs : List UInt8) (h : ∀ b ∈ bs, b ≠ 92) :
    unescapeBytes bs = some bs := by
  simpa [unescapeBytes] using (unescapeBytesRev_no_bs [] bs h).symm

private theorem unescapeBytesRev_length_le (acc bs out : List UInt8)
    (h : unescapeBytesRev acc bs = some out) :
    out.length ≤ acc.length + bs.length := by
  fun_induction unescapeBytesRev acc bs with
  | case1 acc =>
    simp only [revAcc_eq, List.append_nil, Option.some.injEq] at h
    subst h
    simp
  | case2 acc b _ =>
    simp at h
  | case3 acc b c more _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case4 acc b c more _ _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case5 acc b c more _ _ _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case6 acc b c more _ _ _ _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case7 acc b c more _ _ _ _ _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case8 acc b c more _ _ _ _ _ _ _ ih =>
    have hl := ih h; simp at hl ⊢; omega
  | case9 acc b c more _ _ _ _ _ _ _ =>
    simp at h
  | case10 acc b rest _ ih =>
    have hl := ih h; simp at hl ⊢; omega

theorem unescapeBytes_length_le (bs out : List UInt8)
    (h : unescapeBytes bs = some out) : out.length ≤ bs.length := by
  simpa [unescapeBytes] using unescapeBytesRev_length_le [] bs out h

/-- Tail-recursive lexicographical strict `<` on `List UInt8` using branchless `u8Eq`/`u64Lt`. -/
def bytesLexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if u8Eq a b then bytesLexLt as bs
    else u64Lt a.toUInt64 b.toUInt64

theorem bytesLexLt_irrefl (xs : List UInt8) : bytesLexLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [bytesLexLt, u8Eq_eq_decide, ih]

/-! ## 6. Overflow-Safe 63-Bit Addition & Lossless Printable-ASCII Path Validation -/

/-- Maximum non-negative signed 63-bit word (`2^63 - 1`), matching IxCC's unboxed immediate bound. -/
def maxU63 : UInt64 := 9223372036854775807

/-- Maximum safe relative path length strictly below `linux_fs_sip.c`'s 250-byte limit. -/
def maxSafeFsPathBytes : UInt64 := 249

/-- Check `x < 2^63` via bit-63 test (zero `NatLib`). -/
def u64Fits63 (x : UInt64) : Bool :=
  u64Eq (x >>> 63) 0

theorem u64Fits63_iff (x : UInt64) :
    u64Fits63 x = true ↔ x.toNat < 2 ^ 63 := by
  unfold u64Fits63 u64Eq
  have hsh : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
    have : (63 : UInt64).toNat = 63 := by decide
    rw [UInt64.toNat_shiftRight, this, Nat.shiftRight_eq_div_pow]
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  have hxor : ((x >>> 63) ^^^ 0).toNat = x.toNat / 2 ^ 63 := by
    rw [UInt64.xor_zero, hsh]
  rw [hxor]
  constructor
  · intro h
    cases h0 : x.toNat / 2 ^ 63 with
    | zero => omega
    | succ _ => simp [h0] at h
  · intro hlt
    have hz : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt
    simp [hz]

/-- Pre-addition overflow-checked 63-bit addition: verifies `a < 2^63`, `b < 2^63`, and
`b ≤ (2^63 - 1) - a` *before* evaluating `a + b` so IxCC's 63-bit tagged ABI never traps. -/
def u64AddChecked63 (a b : UInt64) : Option UInt64 :=
  if u64Fits63 a && u64Fits63 b then
    if u64Lt (maxU63 - a) b then none
    else some (a + b)
  else none

theorem u64AddChecked63_spec (a b : UInt64) :
    ∀ s, u64AddChecked63 a b = some s →
      a.toNat < 2 ^ 63 ∧ b.toNat < 2 ^ 63 ∧
      s.toNat = a.toNat + b.toNat ∧ s.toNat < 2 ^ 63 := by
  intro s hs
  unfold u64AddChecked63 at hs
  cases hfa : u64Fits63 a <;> cases hfb : u64Fits63 b
  · simp [hfa, hfb] at hs
  · simp [hfa, hfb] at hs
  · simp [hfa, hfb] at hs
  · simp only [hfa, hfb, Bool.and_self, ↓reduceIte] at hs
    have ha : a.toNat < 2 ^ 63 := (u64Fits63_iff a).mp hfa
    have hb : b.toNat < 2 ^ 63 := (u64Fits63_iff b).mp hfb
    have hmax : maxU63.toNat = 2 ^ 63 - 1 := by decide
    have hle : a ≤ maxU63 := UInt64.le_iff_toNat_le.mpr (by omega)
    have hsub : (maxU63 - a).toNat = maxU63.toNat - a.toNat := UInt64.toNat_sub_of_le maxU63 a hle
    have hlt : u64Lt (maxU63 - a) b = decide ((maxU63 - a).toNat < b.toNat) :=
      u64Lt_eq_decide (by omega) hb
    rw [hlt] at hs
    by_cases hgt : (maxU63 - a).toNat < b.toNat
    · simp [hgt] at hs
    · simp [hgt] at hs
      subst hs
      have hsum : (a + b).toNat = a.toNat + b.toNat := by
        rw [UInt64.toNat_add]
        exact Nat.mod_eq_of_lt (by omega)
      exact ⟨ha, hb, hsum, by omega⟩

theorem u64AddChecked63_eq_none_of_ge (a b : UInt64) (h : 2 ^ 63 ≤ a.toNat + b.toNat) :
    u64AddChecked63 a b = none := by
  cases hres : u64AddChecked63 a b with
  | none => rfl
  | some s =>
    have ⟨_, _, hsum, hlt⟩ := u64AddChecked63_spec a b s hres
    omega

/-- Printable ASCII byte safe in portable IxOS FS path components (`32..126`, excluding `\`,
control bytes `< 32` including NUL/`\r`/`\n`, DEL `127`, and non-ASCII `≥ 128`). -/
def isSafeAsciiPathByte (b : UInt8) : Bool :=
  u64Lt 31 b.toUInt64 && u64Lt b.toUInt64 127 && !u8Eq b 92

theorem isSafeAsciiPathByte_lt128 (b : UInt8) (h : isSafeAsciiPathByte b = true) :
    b.toNat < 128 := by
  unfold isSafeAsciiPathByte at h
  simp only [Bool.and_eq_true] at h
  have hb256 : b.toNat < 256 := b.toBitVec.isLt
  have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  have hlt := h.1.2
  rw [u64Lt_eq_decide (by omega) (by decide), hb64] at hlt
  have h127 : b.toNat < 127 := of_decide_eq_true hlt
  omega

private def allSafeChildBytes : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if u8Eq b 47 then false
    else if isSafeAsciiPathByte b then allSafeChildBytes rest
    else false

private theorem allSafeChildBytes_lt128 (bs : List UInt8) (h : allSafeChildBytes bs = true) :
    ∀ b ∈ bs, b.toNat < 128 := by
  induction bs with
  | nil => intro _ hm; cases hm
  | cons b rest ih =>
    unfold allSafeChildBytes at h
    split at h
    · cases h
    · split at h
      · next _ hsafe =>
        intro x hx
        cases hx with
        | head => exact isSafeAsciiPathByte_lt128 b hsafe
        | tail _ hm => exact ih h x hm
      · cases h

/-- Validate a single directory-entry child name: non-empty, not `.` or `..`, no `/`, and every
byte is printable ASCII (`32..126`, no `\`, no `\r`/`\n`/NUL, no non-ASCII `≥ 128`).
Uses branchless `u8Eq` instead of literal `UInt8` patterns so IxCC emits zero `Nat.beq` calls. -/
def validChildNameAscii : List UInt8 → Bool
  | [] => false
  | [b] => if u8Eq b 46 then false else allSafeChildBytes [b]
  | [b0, b1] => if u8Eq b0 46 && u8Eq b1 46 then false else allSafeChildBytes [b0, b1]
  | bs => allSafeChildBytes bs

theorem validChildNameAscii_lt128 (bs : List UInt8) (h : validChildNameAscii bs = true) :
    ∀ b ∈ bs, b.toNat < 128 := by
  cases bs with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | nil =>
      simp only [validChildNameAscii] at h
      split at h
      · cases h
      · exact allSafeChildBytes_lt128 [a] h
    | cons b more =>
      cases more with
      | nil =>
        simp only [validChildNameAscii] at h
        split at h
        · cases h
        · exact allSafeChildBytes_lt128 [a, b] h
      | cons c tail =>
        exact allSafeChildBytes_lt128 (a :: b :: c :: tail) (by simpa [validChildNameAscii] using h)

private def validRelPathGo (rem : UInt64) (segRev : List UInt8) : List UInt8 → Bool
  | [] => validChildNameAscii (revAcc [] segRev)
  | b :: rest =>
    if u64Eq rem 0 then false
    else if u8Eq b 47 then
      if validChildNameAscii (revAcc [] segRev) then validRelPathGo (rem - 1) [] rest
      else false
    else if isSafeAsciiPathByte b then validRelPathGo (rem - 1) (b :: segRev) rest
    else false

/-- Validate a relative FS path (`1 .. maxLen` bytes): rejects empty paths, paths `> maxLen`,
leading/trailing `/`, `//`, `.` and `..` segments, NUL/`\r`/`\n`/control bytes, `\`, and
non-ASCII `≥ 128` bytes (so `strOfBytes` is strictly lossless). Zero `NatLib`. -/
def validRelPathBytes (maxLen : UInt64) (bs : List UInt8) : Bool :=
  match bs with
  | [] => false
  | _ => validRelPathGo maxLen [] bs

private theorem validRelPathGo_lt128 (rem : UInt64) (segRev bs : List UInt8)
    (hseg : ∀ b ∈ segRev, b.toNat < 128)
    (h : validRelPathGo rem segRev bs = true) :
    ∀ b ∈ bs, b.toNat < 128 := by
  induction bs generalizing rem segRev with
  | nil => intro _ hm; cases hm
  | cons b rest ih =>
    unfold validRelPathGo at h
    split at h
    · cases h
    · split at h
      · next _ hsl =>
        have hb : b = 47 := by rw [u8Eq_eq_decide] at hsl; exact of_decide_eq_true hsl
        split at h
        · intro x hx
          cases hx with
          | head => subst hb; decide
          | tail _ hm => exact ih (rem - 1) [] (fun _ hm' => by cases hm') h x hm
        · cases h
      · split at h
        · next _ _ hsafe =>
          have hlt := isSafeAsciiPathByte_lt128 b hsafe
          intro x hx
          cases hx with
          | head => exact hlt
          | tail _ hm =>
            exact ih (rem - 1) (b :: segRev)
              (fun y hy => by cases hy with | head => exact hlt | tail _ m => exact hseg y m)
              h x hm
        · cases h

theorem validRelPathBytes_lt128 (maxLen : UInt64) (bs : List UInt8)
    (h : validRelPathBytes maxLen bs = true) :
    ∀ b ∈ bs, b.toNat < 128 := by
  cases bs with
  | nil => cases h
  | cons b rest =>
    exact validRelPathGo_lt128 maxLen [] (b :: rest) (fun _ hm => by cases hm) h

theorem validRelPathBytes_strOfBytes_exact (maxLen : UInt64) (bs : List UInt8)
    (h : validRelPathBytes maxLen bs = true) :
    (strOfBytes bs).toByteArray.data.toList = bs := by
  rw [strOfBytes_toByteArray, sanitizeAscii_eq]
  have hlt := validRelPathBytes_lt128 maxLen bs h
  have : bs.map sanitizeAsciiByte = bs.map id :=
    List.map_congr_left fun b hb => sanitizeAsciiByte_ascii (hlt b hb)
  simpa using this

end IxOS.Util
