import IxOS.Util.Common

/-!
# `IxOS.Util.Cksum` — Pure-Ix Streaming 64-Bit FNV-1a Checksum & Byte/Line Count Utility (`ix-cksum`)

Read-only `StreamIn → stdout` console sink (`capStreamWc`, zero filesystem write privileges;
works even under Shell `lock`) that computes the standard IETF 64-bit FNV-1a checksum together
with exact byte and `\n` line counts across arbitrary 4,093-byte `PF_R` stream chunks in
**strictly O(1) persistent state** (5 immediate `< 2^63` `UInt64` words, zero retained `PF_R`
slabs), validates `StreamMsg.eof` byte and chunk totals, and emits a bounded single-line
summary via `ConsoleStreamStep.consoleWrite` (`tag 11`).

## Output Format
- Verified `eof`: `"<hex16>  <bytes>B  <lines>L\n"` (`≤ 63` bytes), followed by
  `actor-log tag=713 v0=bytes v1=1` and `exit 0`.
- Mismatched `eof` counts: `"<hex16>  <bytes>B  <lines>L [eof-mismatch]\n"` (`≤ 78` bytes),
  followed by `actor-log tag=713 v0=bytes v1=0` and `exit 5`.

## `IxCC` `< 2^63` Tagged-Word Soundness (Zero `NatLib`, Zero `natOverflow`)
Under `IxCC`'s 63-bit tagged word ABI (`IxCC.Rt.Layout.natLimit = 2^63`), any tagged `UInt64`
result `≥ 2^63` traps with `natOverflow`, and closed literals `≥ 2^63` require `NatLib`.
Because the IETF 64-bit FNV-1a offset basis (`0xcbf29ce484222325`) and half of all 64-bit hash
states have bit 63 set, the executed streaming core stores the 64-bit hash as two `< 2^32`
limbs `Fnv64 := (hi, lo)` and multiplies by `0x00000100000001b3 = 0x100 * 2^32 + 0x1b3`:
- Every limb is `< 2^32` and every intermediate product/sum is strictly `< 2^42 ≪ 2^63`
  (proved by `Fnv64.step_intermediates_lt` and `Fnv64.step_valid`).
- Hex rendering uses `IxOS.Util.u32ToHex8Bytes` on each `< 2^32` limb (zero values `≥ 2^63`).
- `Fnv64.step_toUInt64` and `cksumAllList_hash64` prove bit-for-bit equality with the full
  64-bit `UInt64` specification `fnvStep` / `fnvUpdateList` / `fnvHashList` for all byte lists.

## Machine-Checked Formal Guarantees (Standard Lean Axioms Only)
- 64-bit FNV-1a spec & IETF test vectors: `fnvOffsetBasis_toNat`, `fnvPrime_toNat`,
  `fnvUpdateList_nil`, `fnvUpdateList_cons`, `fnvUpdateList_append`, `fnvHashList_empty`,
  `fnvHashList_a`, `fnvHashList_foobar`.
- 32-bit-limb refinement & `< 2^63` overflow freedom: `Fnv64.init_valid`, `Fnv64.init_toUInt64`,
  `Fnv64.step_valid`, `Fnv64.step_intermediates_lt`, `Fnv64.step_toUInt64`,
  `Fnv64.updateList_append`, `Fnv64.updateList_toUInt64`.
- Joint `(hashHi, hashLo, bytes, lines)` streaming core: `cksumStepList_nil`,
  `cksumStepList_cons`, `cksumStepList_append`, `cksumStepList_valid`, `cksumStepList_hash64`,
  `cksumStepList_bytes`, `cksumStepList_lines`, `cksumAllList_hash64`,
  `cksumAllList_eq_textStats`.
- Formatting & slab bounds: `u64DecBytes_digits`, `u64DecBytes_nonempty`,
  `u64DecBytes_length_le`, `u64DecBytes_zero`, `u64DecBytes_val`, `formatCksumLineBytes_eq`,
  `formatCksumLineBytes_length_le`, `formatCksumLine_size_le_78`, `formatCksumLine_size_le`,
  and executed IETF test vectors (`cksumAllList_empty`, `cksumAllList_a`, `cksumAllList_foobar`).
- Direct actor-driver proofs on `runStreamCksum`: fail-closed startup, empty-chunk handling,
  empty-stream & mismatch `eof` semantics, upstream `StreamMsg.err` propagation, `afterWrite`
  error fail-closed behavior, and `runStreamCksum_consoleWrite_bounded`.
-/

set_option autoImplicit false

namespace IxOS.Util.Cksum

open IxOS.Fs
open IxOS.Stream
open IxOS.Util

/-! ## 1. Executed `< 2^32`-Limb `IxCC`-Safe 64-Bit FNV-1a Streaming Core -/

/-- Low 32-bit mask (`0xFFFFFFFF < 2^32 < 2^63`). -/
def mask32 : UInt64 := 0xFFFFFFFF

/-- High 32 bits of the IETF 64-bit FNV-1a offset basis (`0xcbf29ce4 < 2^32`). -/
def fnvOffsetHi : UInt64 := 0xcbf29ce4

/-- Low 32 bits of the IETF 64-bit FNV-1a offset basis (`0x84222325 < 2^32`). -/
def fnvOffsetLo : UInt64 := 0x84222325

/-- High 32 bits of the IETF 64-bit FNV-1a prime (`0x00000100 = 256`). -/
def fnvPrimeHi : UInt64 := 0x100

/-- Low 32 bits of the IETF 64-bit FNV-1a prime (`0x000001b3 = 435`). -/
def fnvPrimeLo : UInt64 := 0x1b3

/-- Executed 64-bit FNV-1a hash represented as two `< 2^32` limbs `(hi, lo)` so every runtime
`UInt64` value and intermediate product/sum stays strictly `< 2^42 < 2^63` under `IxCC`. -/
structure Fnv64 where
  hi : UInt64
  lo : UInt64

namespace Fnv64

/-- Canonical limb invariant: both limbs fit strictly below `2^32` (`≪ 2^63`). -/
def Valid (x : Fnv64) : Prop :=
  x.hi.toNat < 2 ^ 32 ∧ x.lo.toNat < 2 ^ 32

/-- Recombine `(hi, lo)` into the full 64-bit `UInt64` hash (specification/proof bridge). -/
def toUInt64 (x : Fnv64) : UInt64 :=
  ((x.hi &&& mask32) <<< 32) ||| (x.lo &&& mask32)

/-- Initial IETF 64-bit FNV-1a offset basis (`0xcbf29ce4`, `0x84222325`). -/
def init : Fnv64 :=
  { hi := fnvOffsetHi, lo := fnvOffsetLo }

/-- Single-byte 64-bit FNV-1a step over `< 2^32` limbs: computes `(x ^^^ b) * (256 * 2^32 + 435)`
mod `2^64` with every intermediate value strictly `< 2^42 < 2^63`. -/
def step (x : Fnv64) (b : UInt8) : Fnv64 :=
  let lo1 := x.lo ^^^ b.toUInt64
  let loProd := lo1 * fnvPrimeLo
  let lo' := loProd &&& mask32
  let carry := loProd >>> 32
  let hi' := (x.hi * fnvPrimeLo + lo1 * fnvPrimeHi + carry) &&& mask32
  { hi := hi', lo := lo' }

/-- Tail-recursive O(1)-stack 64-bit FNV-1a update over `< 2^32` limbs. -/
def updateList (x : Fnv64) : List UInt8 → Fnv64
  | [] => x
  | b :: rest => updateList (step x b) rest

/-- Single-pass 64-bit FNV-1a hash over `< 2^32` limbs. -/
def hashList (bs : List UInt8) : Fnv64 :=
  updateList init bs

end Fnv64

/-- Streaming checksum & byte/line accumulator storing the 64-bit FNV-1a hash as two `< 2^32`
limbs `(hashHi, hashLo)` alongside exact `bytes` and `\n` `lines` counts. -/
structure CksumAcc where
  hashHi : UInt64
  hashLo : UInt64
  bytes  : UInt64
  lines  : UInt64

namespace CksumAcc

/-- Extract the 64-bit FNV-1a limb pair from `CksumAcc`. -/
def hash (acc : CksumAcc) : Fnv64 :=
  { hi := acc.hashHi, lo := acc.hashLo }

/-- Initial empty accumulator (`hash = 0xcbf29ce484222325`, `bytes = 0`, `lines = 0`). -/
def empty : CksumAcc :=
  { hashHi := fnvOffsetHi, hashLo := fnvOffsetLo, bytes := 0, lines := 0 }

/-- Single-byte accumulator update: advances 64-bit FNV-1a limbs, increments `bytes`, and
increments `lines` on ASCII `\n` (`10`, exact match to `IxOS.Fs.TextStats.lines`). -/
def stepByte (acc : CksumAcc) (b : UInt8) : CksumAcc :=
  let h' := Fnv64.step { hi := acc.hashHi, lo := acc.hashLo } b
  { hashHi := h'.hi
    hashLo := h'.lo
    bytes  := acc.bytes + 1
    lines  := if isNewlineByte b then acc.lines + 1 else acc.lines }

end CksumAcc

/-- Tail-recursive O(1)-stack streaming update of `(hashHi, hashLo, bytes, lines)` over a byte
list (exact same structure as `IxOS.Fs.TextStats.updateList`). -/
def cksumStepList (acc : CksumAcc) : List UInt8 → CksumAcc
  | [] => acc
  | b :: rest => cksumStepList (CksumAcc.stepByte acc b) rest

/-- Update `(hashHi, hashLo, bytes, lines)` across a `ByteArray` chunk (zero-copy over
`PF_R` slabs). -/
def cksumUpdateBytes (acc : CksumAcc) (bs : ByteArray) : CksumAcc :=
  cksumStepList acc bs.data.toList

/-- Single-pass checksum & byte/line count over a byte list starting from `CksumAcc.empty`. -/
def cksumAllList (bs : List UInt8) : CksumAcc :=
  cksumStepList CksumAcc.empty bs

/-- Single-pass checksum & byte/line count over a `ByteArray` starting from `CksumAcc.empty`. -/
def cksumAllBytes (bs : ByteArray) : CksumAcc :=
  cksumUpdateBytes CksumAcc.empty bs

/-! ## 2. Zero-`NatLib` Summary Formatting -/

private def u64DecGo (rem n : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    let q := n / 10
    let d := n - q * 10
    let acc' := ((48 : UInt8) + d.toUInt8) :: acc
    if u64Eq q 0 then acc' else u64DecGo (rem - 1) q acc'
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Render a `UInt64` as canonical ASCII decimal bytes (1..20 digits, pure `UInt64`/`UInt8`,
zero `NatLib`). -/
def u64DecBytes (n : UInt64) : List UInt8 :=
  u64DecGo 20 n []

/-- `"L\n"` suffix bytes for verified `eof` counts. -/
private def cksumSuffixOk : List UInt8 :=
  [76, 10]

/-- `"L [eof-mismatch]\n"` suffix bytes when `eof` byte/chunk counts disagree. -/
private def cksumSuffixMismatch : List UInt8 :=
  [76, 32, 91, 101, 111, 102, 45, 109, 105, 115, 109, 97, 116, 99, 104, 93, 10]

/-- Render the `ix-cksum` console summary line as ASCII bytes from `< 2^32` hash limbs
`(hashHi, hashLo)` via `IxOS.Util.u32ToHex8Bytes`:
- `ok = true`:  `"<hex16>  <bytes>B  <lines>L\n"` (`≤ 63` bytes)
- `ok = false`: `"<hex16>  <bytes>B  <lines>L [eof-mismatch]\n"` (`≤ 78` bytes). -/
def formatCksumLineBytes (hashHi hashLo bytes lines : UInt64) (ok : Bool) : List UInt8 :=
  let tail := if ok then cksumSuffixOk else cksumSuffixMismatch
  listApp (u32ToHex8Bytes hashHi)
    (listApp (u32ToHex8Bytes hashLo)
      (listApp [32, 32]
        (listApp (u64DecBytes bytes)
          (listApp [66, 32, 32]
            (listApp (u64DecBytes lines) tail)))))

/-- Render the `ix-cksum` console summary line as an ASCII-safe UTF-8 `String` via
`IxOS.Util.strOfBytes` (zero runtime UTF-8 validation cost, zero `NatLib`). -/
def formatCksumLine (hashHi hashLo bytes lines : UInt64) (ok : Bool) : String :=
  strOfBytes (formatCksumLineBytes hashHi hashLo bytes lines ok)

/-! ## 3. Streaming Console Sink State Machine & Actor Driver (`ix-cksum`) -/

/-- State machine for `runStreamCksum` (`init` MUST remain nullary constructor 0 / tag 0).
`waitIn` retains only 5 immediate `< 2^63` `UInt64` words (O(1) persistent state, zero pointers
into incoming `PF_R` chunk arenas). -/
inductive CksumState where
  | init
  | waitIn     (hashHi hashLo bytes lines chunks : UInt64)
  | afterWrite (bytes okFlag code : UInt64)
  | done       (code : UInt64)

/-- Pure-Ix **`ix-cksum` Streaming 64-Bit FNV-1a Checksum & Byte/Line Count Sink** actor driver:
- `ch0` = `StreamIn` (`StreamMsg`), receives `okObj msg _` (`evTag 2`).
- On `init` + `StreamActorEvent.init`: transitions to `waitIn fnvOffsetHi fnvOffsetLo 0 0 0`
  and issues `recv 0` (fails closed with `exit errInval` on any unexpected startup event).
- On `StreamMsg.chunk _ data`: updates `(hashHi, hashLo, bytes, lines)` via `cksumUpdateBytes`,
  increments `chunks`, and issues `recv 0` (O(1) state, zero retained slabs).
- On `StreamMsg.eof expBytes expChunks`: checks `ok := u64Eq bytes expBytes && u64Eq chunks expChunks`,
  formats `"<hex16>  <bytes>B  <lines>L\n"` (or appends `" [eof-mismatch]\n"` when `!ok`),
  and emits `ConsoleStreamStep.consoleWrite text (afterWrite bytes okFlag code)` (`code = 0` on
  `ok`, `5` on mismatch).
- On `afterWrite` + `okWord _`: logs `actor-log tag=713 v0=bytes v1=okFlag` and transitions to
  `done code` (fails closed `exit 91` on `consoleWrite` error or unexpected event).
- On `StreamMsg.err e`: logs `actor-log tag=709 v0=e v1=0` and exits `e`.
- On recv error or unexpected event in `waitIn`: fails closed with `exit 91`. -/
def runStreamCksum (st : CksumState) (ev : StreamActorEvent) :
    ConsoleStreamStep CksumState :=
  match st with
  | CksumState.init =>
    match ev with
    | StreamActorEvent.init =>
      ConsoleStreamStep.recv 0 (CksumState.waitIn fnvOffsetHi fnvOffsetLo 0 0 0)
    | _ =>
      ConsoleStreamStep.exit errInval
  | CksumState.waitIn hashHi hashLo bytes lines chunks =>
    match ev with
    | StreamActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        let acc := cksumUpdateBytes
          { hashHi := hashHi, hashLo := hashLo, bytes := bytes, lines := lines } data
        ConsoleStreamStep.recv 0
          (CksumState.waitIn acc.hashHi acc.hashLo acc.bytes acc.lines (chunks + 1))
      | StreamMsg.eof expBytes expChunks =>
        let ok : Bool := u64Eq bytes expBytes && u64Eq chunks expChunks
        let okFlag : UInt64 := if ok then 1 else 0
        let code : UInt64 := if ok then 0 else 5
        let text := formatCksumLine hashHi hashLo bytes lines ok
        ConsoleStreamStep.consoleWrite text (CksumState.afterWrite bytes okFlag code)
      | StreamMsg.err e =>
        ConsoleStreamStep.log 709 e 0 (CksumState.done e)
    | _ =>
      ConsoleStreamStep.exit 91
  | CksumState.afterWrite bytes okFlag code =>
    match ev with
    | StreamActorEvent.okWord _ =>
      ConsoleStreamStep.log 713 bytes okFlag (CksumState.done code)
    | _ =>
      ConsoleStreamStep.exit 91
  | CksumState.done code =>
    ConsoleStreamStep.exit code

/-! ## 4. Formal Soundness, Limb Refinement, Chunk-Boundary Invariance & Bounded-Write Proofs -/

/-- Standard IETF 64-bit FNV-1a offset basis (`0xcbf29ce484222325`), built from two `< 2^32`
literals (64-bit specification constant; executed code uses `< 2^32` limbs `fnvOffsetHi`/`fnvOffsetLo`). -/
def fnvOffsetBasis : UInt64 :=
  ((0xcbf29ce4 : UInt64) <<< 32) ||| (0x84222325 : UInt64)

/-- Standard IETF 64-bit FNV-1a prime (`0x00000100000001b3 = 2^40 + 2^8 + 0xb3 < 2^41 < 2^63`). -/
def fnvPrime : UInt64 :=
  0x00000100000001b3

/-- Single-byte 64-bit FNV-1a specification update: XOR byte into low 8 bits, then multiply
mod `2^64` by `fnvPrime`. -/
def fnvStep (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

/-- 64-bit FNV-1a specification update across a byte list. -/
def fnvUpdateList (h : UInt64) : List UInt8 → UInt64
  | [] => h
  | b :: rest => fnvUpdateList (fnvStep h b) rest

/-- Single-pass 64-bit FNV-1a specification hash of a byte list. -/
def fnvHashList (bs : List UInt8) : UInt64 :=
  fnvUpdateList fnvOffsetBasis bs

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ k => simp [h]

private theorem u64Eq_zero_iff (q : UInt64) : u64Eq q 0 = true ↔ q = 0 := by
  rw [u64Eq_eq_decide]
  simp

private theorem u64_sub_one_toNat {rem : UInt64} {k : Nat} (h : rem.toNat = k + 1) :
    (rem - 1).toNat = k := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hle : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by rw [h1, h]; omega)
  rw [UInt64.toNat_sub_of_le rem 1 hle, h1, h]
  omega

/-- Exact 64-bit value of `fnvOffsetBasis` (`0xcbf29ce484222325`). -/
theorem fnvOffsetBasis_toNat : fnvOffsetBasis.toNat = 0xcbf29ce484222325 := by
  decide

/-- Exact 64-bit value of `fnvPrime` (`0x00000100000001b3`). -/
theorem fnvPrime_toNat : fnvPrime.toNat = 0x00000100000001b3 := by
  decide

/-- Updating FNV-1a with an empty byte list leaves the state unchanged. -/
theorem fnvUpdateList_nil (h : UInt64) : fnvUpdateList h [] = h := rfl

/-- Single-byte unfolding equation for `fnvUpdateList`. -/
theorem fnvUpdateList_cons (h : UInt64) (b : UInt8) (rest : List UInt8) :
    fnvUpdateList h (b :: rest) = fnvUpdateList (fnvStep h b) rest := rfl

/-- **Chunk-boundary invariance of 64-bit FNV-1a:** hashing `xs ++ ys` in one pass produces the
exact same 64-bit state as hashing `xs` then continuing with `ys`. -/
theorem fnvUpdateList_append (h : UInt64) (xs ys : List UInt8) :
    fnvUpdateList h (xs ++ ys) = fnvUpdateList (fnvUpdateList h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons b rest ih => exact ih (fnvStep h b)

/-- IETF FNV-1a 64-bit test vector: `""` → `0xcbf29ce484222325`. -/
theorem fnvHashList_empty : (fnvHashList []).toNat = 0xcbf29ce484222325 :=
  fnvOffsetBasis_toNat

/-- IETF FNV-1a 64-bit test vector: `"a"` → `0xaf63dc4c8601ec8c`. -/
theorem fnvHashList_a : (fnvHashList [97]).toNat = 0xaf63dc4c8601ec8c := by
  decide

/-- IETF FNV-1a 64-bit test vector: `"foobar"` → `0x85944171f73967e8`. -/
theorem fnvHashList_foobar :
    (fnvHashList [102, 111, 111, 98, 97, 114]).toNat = 0x85944171f73967e8 := by
  decide

private theorem u64_and_mask32_toNat (x : UInt64) :
    (x &&& mask32).toNat = x.toNat % 2 ^ 32 := by
  have hM : mask32.toNat = 2 ^ 32 - 1 := by decide
  rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_and_mask32_lt (x : UInt64) :
    (x &&& mask32).toNat < 2 ^ 32 := by
  rw [u64_and_mask32_toNat]
  exact Nat.mod_lt _ (by decide)

private theorem testBit_lt_pow {n k i : Nat} (hn : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem mul_pow_or_add {a b : Nat} (hb : b < 2 ^ 32) :
    (a * 2 ^ 32) ||| b = a * 2 ^ 32 + b := by
  have hmul : a * 2 ^ 32 = a <<< 32 := by rw [Nat.shiftLeft_eq]
  rw [hmul]
  exact (Nat.shiftLeft_add_eq_or_of_lt hb a).symm

private theorem Fnv64_toUInt64_toNat (x : Fnv64) (hx : x.Valid) :
    x.toUInt64.toNat = x.hi.toNat * 2 ^ 32 + x.lo.toNat := by
  unfold Fnv64.toUInt64
  have hhi : (x.hi &&& mask32).toNat = x.hi.toNat := by
    rw [u64_and_mask32_toNat, Nat.mod_eq_of_lt hx.1]
  have hlo : (x.lo &&& mask32).toNat = x.lo.toNat := by
    rw [u64_and_mask32_toNat, Nat.mod_eq_of_lt hx.2]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hhi, hlo, h32, Nat.shiftLeft_eq]
  have hmulLt : x.hi.toNat * 2 ^ 32 < 2 ^ 64 := by
    have := hx.1; omega
  rw [Nat.mod_eq_of_lt hmulLt]
  exact mul_pow_or_add hx.2

/-- `Fnv64.init` satisfies the `< 2^32` limb invariant (`≪ 2^63`). -/
theorem Fnv64.init_valid : Fnv64.init.Valid := by
  constructor <;> decide

/-- `Fnv64.init` recombines to the exact 64-bit IETF offset basis `fnvOffsetBasis`. -/
theorem Fnv64.init_toUInt64 : Fnv64.init.toUInt64 = fnvOffsetBasis := by
  decide

/-- Every step of `Fnv64.step` unconditionally produces valid `< 2^32` limbs. -/
theorem Fnv64.step_valid (x : Fnv64) (b : UInt8) : (Fnv64.step x b).Valid := by
  unfold Fnv64.step Fnv64.Valid
  exact ⟨u64_and_mask32_lt _, u64_and_mask32_lt _⟩

/-- **Zero-`natOverflow` guarantee for `IxCC`:** whenever `x.Valid`, every single intermediate
`UInt64` value computed inside `Fnv64.step x b` is strictly below `2^42 < 2^63`. -/
theorem Fnv64.step_intermediates_lt (x : Fnv64) (hx : x.Valid) (b : UInt8) :
    let lo1 := x.lo ^^^ b.toUInt64
    let loProd := lo1 * fnvPrimeLo
    let carry := loProd >>> 32
    lo1.toNat < 2 ^ 32 ∧
    loProd.toNat < 2 ^ 42 ∧
    carry.toNat < 2 ^ 10 ∧
    (x.hi * fnvPrimeLo).toNat < 2 ^ 42 ∧
    (lo1 * fnvPrimeHi).toNat < 2 ^ 42 ∧
    (x.hi * fnvPrimeLo + lo1 * fnvPrimeHi + carry).toNat < 2 ^ 42 := by
  have hb : b.toUInt64.toNat < 2 ^ 32 := by
    have h8 : b.toNat < 256 := b.toBitVec.isLt
    rw [UInt8.toNat_toUInt64]; omega
  have hlo1 : (x.lo ^^^ b.toUInt64).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow hx.2 hb
  have hPLo : fnvPrimeLo.toNat = 435 := rfl
  have hPHi : fnvPrimeHi.toNat = 256 := rfl
  have hLoProd : ((x.lo ^^^ b.toUInt64) * fnvPrimeLo).toNat =
      (x.lo ^^^ b.toUInt64).toNat * 435 := by
    rw [UInt64.toNat_mul, hPLo, Nat.mod_eq_of_lt (by omega)]
  have hCarry : (((x.lo ^^^ b.toUInt64) * fnvPrimeLo) >>> 32).toNat =
      ((x.lo ^^^ b.toUInt64).toNat * 435) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, hLoProd, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hHiMul : (x.hi * fnvPrimeLo).toNat = x.hi.toNat * 435 := by
    rw [UInt64.toNat_mul, hPLo, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hLoHiMul : ((x.lo ^^^ b.toUInt64) * fnvPrimeHi).toNat =
      (x.lo ^^^ b.toUInt64).toNat * 256 := by
    rw [UInt64.toNat_mul, hPHi, Nat.mod_eq_of_lt (by omega)]
  have hSum1 : (x.hi * fnvPrimeLo + (x.lo ^^^ b.toUInt64) * fnvPrimeHi).toNat =
      x.hi.toNat * 435 + (x.lo ^^^ b.toUInt64).toNat * 256 := by
    rw [UInt64.toNat_add, hHiMul, hLoHiMul, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hSum2 : (x.hi * fnvPrimeLo + (x.lo ^^^ b.toUInt64) * fnvPrimeHi +
      (((x.lo ^^^ b.toUInt64) * fnvPrimeLo) >>> 32)).toNat =
      x.hi.toNat * 435 + (x.lo ^^^ b.toUInt64).toNat * 256 +
        ((x.lo ^^^ b.toUInt64).toNat * 435) / 2 ^ 32 := by
    rw [UInt64.toNat_add, hSum1, hCarry, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hhi := hx.1
  refine ⟨hlo1, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Exact bit-for-bit refinement theorem:** stepping the `< 2^32`-limb `Fnv64` state produces
the exact same 64-bit `UInt64` hash as the mathematical 64-bit `fnvStep`. -/
theorem Fnv64.step_toUInt64 (x : Fnv64) (hx : x.Valid) (b : UInt8) :
    (Fnv64.step x b).toUInt64 = fnvStep x.toUInt64 b := by
  apply UInt64.toNat_inj.mp
  have hStepValid : (Fnv64.step x b).Valid := Fnv64.step_valid x b
  rw [Fnv64_toUInt64_toNat (Fnv64.step x b) hStepValid]
  have hb : b.toUInt64.toNat < 2 ^ 32 := by
    have h8 : b.toNat < 256 := b.toBitVec.isLt
    rw [UInt8.toNat_toUInt64]; omega
  have hlo1Lt : (x.lo ^^^ b.toUInt64).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow hx.2 hb
  have hPLo : fnvPrimeLo.toNat = 435 := rfl
  have hPHi : fnvPrimeHi.toNat = 256 := rfl
  have hP : fnvPrime.toNat = 256 * 2 ^ 32 + 435 := by decide
  have hXor : (x.toUInt64 ^^^ b.toUInt64).toNat =
      x.hi.toNat * 2 ^ 32 + (x.lo ^^^ b.toUInt64).toNat := by
    rw [UInt64.toNat_xor, Fnv64_toUInt64_toNat x hx, ← mul_pow_or_add hx.2,
      ← mul_pow_or_add hlo1Lt]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, UInt64.toNat_xor]
    by_cases hi : i < 32
    · have hmul0 : (x.hi.toNat * 2 ^ 32).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr hi]
      simp [hmul0]
    · have hb0 : b.toNat.testBit i = false := by
        have h8 : b.toNat < 2 ^ 32 := by
          rw [← UInt8.toNat_toUInt64]; exact hb
        exact testBit_lt_pow h8 (by omega)
      have hlo0 : x.lo.toNat.testBit i = false := testBit_lt_pow hx.2 (by omega)
      simp [hb0, hlo0]
  have hRhs : (fnvStep x.toUInt64 b).toNat =
      ((x.hi.toNat * 2 ^ 32 + (x.lo ^^^ b.toUInt64).toNat) * (256 * 2 ^ 32 + 435)) % 2 ^ 64 := by
    unfold fnvStep
    rw [UInt64.toNat_mul, hXor, hP]
  have hLoProd : ((x.lo ^^^ b.toUInt64) * fnvPrimeLo).toNat =
      (x.lo ^^^ b.toUInt64).toNat * 435 := by
    rw [UInt64.toNat_mul, hPLo, Nat.mod_eq_of_lt (by omega)]
  have hCarry : (((x.lo ^^^ b.toUInt64) * fnvPrimeLo) >>> 32).toNat =
      ((x.lo ^^^ b.toUInt64).toNat * 435) / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, hLoProd, show (32 : UInt64).toNat % 64 = 32 by decide,
      Nat.shiftRight_eq_div_pow]
  have hHiMul : (x.hi * fnvPrimeLo).toNat = x.hi.toNat * 435 := by
    rw [UInt64.toNat_mul, hPLo, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hLoHiMul : ((x.lo ^^^ b.toUInt64) * fnvPrimeHi).toNat =
      (x.lo ^^^ b.toUInt64).toNat * 256 := by
    rw [UInt64.toNat_mul, hPHi, Nat.mod_eq_of_lt (by omega)]
  have hHiSum : (x.hi * fnvPrimeLo + (x.lo ^^^ b.toUInt64) * fnvPrimeHi +
      (((x.lo ^^^ b.toUInt64) * fnvPrimeLo) >>> 32)).toNat =
      x.hi.toNat * 435 + (x.lo ^^^ b.toUInt64).toNat * 256 +
        ((x.lo ^^^ b.toUInt64).toNat * 435) / 2 ^ 32 := by
    have hS1 : (x.hi * fnvPrimeLo + (x.lo ^^^ b.toUInt64) * fnvPrimeHi).toNat =
        x.hi.toNat * 435 + (x.lo ^^^ b.toUInt64).toNat * 256 := by
      rw [UInt64.toNat_add, hHiMul, hLoHiMul, Nat.mod_eq_of_lt (by have := hx.1; omega)]
    rw [UInt64.toNat_add, hS1, hCarry, Nat.mod_eq_of_lt (by have := hx.1; omega)]
  have hLhsHi : (Fnv64.step x b).hi.toNat =
      (x.hi.toNat * 435 + (x.lo ^^^ b.toUInt64).toNat * 256 +
        ((x.lo ^^^ b.toUInt64).toNat * 435) / 2 ^ 32) % 2 ^ 32 := by
    unfold Fnv64.step
    dsimp only
    rw [u64_and_mask32_toNat, hHiSum]
  have hLhsLo : (Fnv64.step x b).lo.toNat = ((x.lo ^^^ b.toUInt64).toNat * 435) % 2 ^ 32 := by
    unfold Fnv64.step
    dsimp only
    rw [u64_and_mask32_toNat, hLoProd]
  rw [hRhs, hLhsHi, hLhsLo]
  have hP32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  have hP64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hP32, hP64]
  omega

/-- Chunk-boundary invariance of `Fnv64.updateList`. -/
theorem Fnv64.updateList_append (x : Fnv64) (xs ys : List UInt8) :
    Fnv64.updateList x (xs ++ ys) = Fnv64.updateList (Fnv64.updateList x xs) ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons b rest ih => exact ih (Fnv64.step x b)

/-- Multi-byte refinement of `Fnv64.updateList` to `fnvUpdateList`. -/
theorem Fnv64.updateList_toUInt64 (x : Fnv64) (hx : x.Valid) (bs : List UInt8) :
    (Fnv64.updateList x bs).toUInt64 = fnvUpdateList x.toUInt64 bs := by
  induction bs generalizing x with
  | nil => rfl
  | cons b rest ih =>
    simp only [Fnv64.updateList, fnvUpdateList]
    rw [ih (Fnv64.step x b) (Fnv64.step_valid x b), Fnv64.step_toUInt64 x hx b]

/-- Updating `CksumAcc` with an empty byte list leaves `(hashHi, hashLo, bytes, lines)` unchanged. -/
theorem cksumStepList_nil (acc : CksumAcc) : cksumStepList acc [] = acc := rfl

/-- Single-byte unfolding equation for `cksumStepList`. -/
theorem cksumStepList_cons (acc : CksumAcc) (b : UInt8) (rest : List UInt8) :
    cksumStepList acc (b :: rest) = cksumStepList (CksumAcc.stepByte acc b) rest := rfl

/-- **Joint chunk-boundary invariance of `cksumStepList`:** updating `(hashHi, hashLo, bytes, lines)`
over `xs ++ ys` in one pass produces the exact same `CksumAcc` as streaming `xs` then `ys`. -/
theorem cksumStepList_append (acc : CksumAcc) (xs ys : List UInt8) :
    cksumStepList acc (xs ++ ys) = cksumStepList (cksumStepList acc xs) ys := by
  induction xs generalizing acc with
  | nil =>
    rw [List.nil_append, cksumStepList_nil]
  | cons b rest ih =>
    rw [List.cons_append, cksumStepList_cons, cksumStepList_cons]
    exact ih (CksumAcc.stepByte acc b)

/-- `cksumStepList` preserves the `< 2^32` limb validity invariant across arbitrary byte lists. -/
theorem cksumStepList_valid (acc : CksumAcc) (hvalid : acc.hash.Valid) (bs : List UInt8) :
    (cksumStepList acc bs).hash.Valid := by
  induction bs generalizing acc with
  | nil => rw [cksumStepList_nil]; exact hvalid
  | cons b rest ih =>
    rw [cksumStepList_cons]
    exact ih (CksumAcc.stepByte acc b) (Fnv64.step_valid acc.hash b)

/-- `cksumStepList` updates the hash limbs identically to `Fnv64.updateList`. -/
theorem cksumStepList_hash (acc : CksumAcc) (bs : List UInt8) :
    (cksumStepList acc bs).hash = Fnv64.updateList acc.hash bs := by
  induction bs generalizing acc with
  | nil => rw [cksumStepList_nil]; rfl
  | cons b rest ih =>
    rw [cksumStepList_cons]
    exact ih (CksumAcc.stepByte acc b)

/-- **End-to-end streaming hash refinement:** for any valid accumulator `acc`, the 64-bit hash
recombined from `cksumStepList acc bs` equals the mathematical 64-bit `fnvUpdateList`. -/
theorem cksumStepList_hash64 (acc : CksumAcc) (hvalid : acc.hash.Valid) (bs : List UInt8) :
    (cksumStepList acc bs).hash.toUInt64 = fnvUpdateList acc.hash.toUInt64 bs := by
  rw [cksumStepList_hash, Fnv64.updateList_toUInt64 acc.hash hvalid bs]

/-- Single-pass `cksumAllList` computes the exact mathematical 64-bit FNV-1a hash `fnvHashList`. -/
theorem cksumAllList_hash64 (bs : List UInt8) :
    (cksumAllList bs).hash.toUInt64 = fnvHashList bs := by
  unfold cksumAllList fnvHashList
  rw [cksumStepList_hash64 CksumAcc.empty Fnv64.init_valid bs]
  exact congrArg (fun h => fnvUpdateList h bs) Fnv64.init_toUInt64

/-- `cksumStepList` increments `bytes` by the exact list length `UInt64.ofNat bs.length`. -/
theorem cksumStepList_bytes (acc : CksumAcc) (bs : List UInt8) :
    (cksumStepList acc bs).bytes = acc.bytes + UInt64.ofNat bs.length := by
  induction bs generalizing acc with
  | nil =>
    rw [cksumStepList_nil]
    simp
  | cons b rest ih =>
    rw [cksumStepList_cons, ih]
    simp only [CksumAcc.stepByte, List.length_cons]
    have h1 : (1 : UInt64) + UInt64.ofNat rest.length = UInt64.ofNat (rest.length + 1) := by
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, Nat.add_comm]
    rw [UInt64.add_assoc, h1]

/-- `cksumStepList` increments `lines` by the exact number of ASCII `\n` bytes in `bs`. -/
theorem cksumStepList_lines (acc : CksumAcc) (bs : List UInt8) :
    (cksumStepList acc bs).lines = acc.lines + UInt64.ofNat (bs.filter isNewlineByte).length := by
  induction bs generalizing acc with
  | nil =>
    rw [cksumStepList_nil]
    simp
  | cons b rest ih =>
    rw [cksumStepList_cons, ih]
    simp only [CksumAcc.stepByte, List.filter_cons]
    cases hnl : isNewlineByte b with
    | false => simp
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have h1 : (1 : UInt64) + UInt64.ofNat (rest.filter isNewlineByte).length =
          UInt64.ofNat ((rest.filter isNewlineByte).length + 1) := by
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, Nat.add_comm]
      rw [UInt64.add_assoc, h1]

private theorem cksumStepList_eq_textStats_aux (acc : CksumAcc) (ts : TextStats) (bs : List UInt8)
    (hB : acc.bytes = ts.bytes) (hL : acc.lines = ts.lines) :
    (cksumStepList acc bs).bytes = (TextStats.updateList ts bs).bytes ∧
    (cksumStepList acc bs).lines = (TextStats.updateList ts bs).lines := by
  induction bs generalizing acc ts with
  | nil =>
    rw [cksumStepList_nil]
    exact ⟨hB, hL⟩
  | cons b rest ih =>
    rw [cksumStepList_cons]
    have hB' : (CksumAcc.stepByte acc b).bytes = (TextStats.stepByte ts b).bytes := by
      unfold CksumAcc.stepByte TextStats.stepByte
      cases isSpaceByte b <;> simp [hB]
    have hL' : (CksumAcc.stepByte acc b).lines = (TextStats.stepByte ts b).lines := by
      unfold CksumAcc.stepByte TextStats.stepByte
      cases isSpaceByte b <;> cases isNewlineByte b <;> simp [hL]
    exact ih (CksumAcc.stepByte acc b) (TextStats.stepByte ts b) hB' hL'

/-- Exact agreement between `cksumAllList` and `IxOS.Fs.TextStats` byte and `\n` line counts. -/
theorem cksumAllList_eq_textStats (bs : List UInt8) :
    (cksumAllList bs).bytes = (TextStats.updateList TextStats.empty bs).bytes ∧
    (cksumAllList bs).lines = (TextStats.updateList TextStats.empty bs).lines :=
  cksumStepList_eq_textStats_aux CksumAcc.empty TextStats.empty bs rfl rfl

private theorem u64Dec_digit_toNat (n : UInt64) :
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

private theorem u64DecGo_digits (rem n : UInt64) (acc : List UInt8)
    (hacc : ∀ b ∈ acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    ∀ b ∈ u64DecGo rem n acc, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction h : rem.toNat generalizing rem n acc with
  | zero =>
    unfold u64DecGo
    split
    · exact hacc
    · omega
  | succ k ih =>
    unfold u64DecGo
    split
    · omega
    · have hdig := (u64Dec_digit_toNat n).2
      have hacc' : ∀ b ∈ (((48 : UInt8) + (n - (n / 10) * 10).toUInt8) :: acc),
          48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
        intro b hb
        cases hb with
        | head => omega
        | tail _ hm => exact hacc b hm
      by_cases hq : u64Eq (n / 10) 0 = true
      · simp only [hq, ↓reduceIte]
        exact hacc'
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact ih (rem - 1) (n / 10) _ hacc' (u64_sub_one_toNat h)

/-- Every byte produced by `u64DecBytes` is an ASCII decimal digit (`'0'..'9'`). -/
theorem u64DecBytes_digits (n : UInt64) :
    ∀ b ∈ u64DecBytes n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 :=
  u64DecGo_digits 20 n [] (fun _ h => nomatch h)

private theorem u64DecGo_nonempty (rem n : UInt64) (acc : List UInt8)
    (h : 0 < rem.toNat ∨ acc ≠ []) : u64DecGo rem n acc ≠ [] := by
  induction hr : rem.toNat generalizing rem n acc with
  | zero =>
    unfold u64DecGo
    split
    · rcases h with hpos | hne
      · omega
      · exact hne
    · omega
  | succ k ih =>
    unfold u64DecGo
    split
    · omega
    · by_cases hq : u64Eq (n / 10) 0 = true
      · simp [hq]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact ih (rem - 1) (n / 10) _ (Or.inr (List.cons_ne_nil _ _)) (u64_sub_one_toNat hr)

/-- `u64DecBytes n` always produces at least one decimal digit. -/
theorem u64DecBytes_nonempty (n : UInt64) : u64DecBytes n ≠ [] :=
  u64DecGo_nonempty 20 n [] (Or.inl (by decide))

private theorem u64DecGo_length_le (rem n : UInt64) (acc : List UInt8) :
    (u64DecGo rem n acc).length ≤ rem.toNat + acc.length := by
  induction hr : rem.toNat generalizing rem n acc with
  | zero =>
    unfold u64DecGo
    split
    · simp
    · omega
  | succ k ih =>
    unfold u64DecGo
    split
    · omega
    · by_cases hq : u64Eq (n / 10) 0 = true
      · simp only [hq, ↓reduceIte, List.length_cons]
        omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hsub := u64_sub_one_toNat hr
        have hle := ih (rem - 1) (n / 10) (((48 : UInt8) + (n - (n / 10) * 10).toUInt8) :: acc) hsub
        rw [List.length_cons] at hle
        omega

/-- `u64DecBytes n` emits at most 20 ASCII decimal digits. -/
theorem u64DecBytes_length_le (n : UInt64) : (u64DecBytes n).length ≤ 20 := by
  have h := u64DecGo_length_le 20 n []
  have h20 : (20 : UInt64).toNat = 20 := rfl
  simpa [u64DecBytes, h20] using h

/-- Canonical decimal encoding of `0` is `"0"` (`[48]`). -/
theorem u64DecBytes_zero : u64DecBytes 0 = [48] := by
  unfold u64DecBytes u64DecGo
  have h0 : u64Eq 0 0 = true := rfl
  simp [h0]

private theorem u64DecGo_acc (rem n : UInt64) (acc : List UInt8) :
    u64DecGo rem n [] ++ acc = u64DecGo rem n acc := by
  induction hr : rem.toNat generalizing rem n acc with
  | zero =>
    unfold u64DecGo
    split
    · rfl
    · omega
  | succ k ih =>
    unfold u64DecGo
    split
    · omega
    · by_cases hq : u64Eq (n / 10) 0 = true
      · simp [hq]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hsub := u64_sub_one_toNat hr
        rw [← ih (rem - 1) (n / 10) (_ :: acc) hsub, ← ih (rem - 1) (n / 10) [_] hsub]
        simp [List.append_assoc]

private theorem u64DecGo_val (rem n : UInt64) (hpos : 0 < rem.toNat)
    (hlt : n.toNat < 10 ^ rem.toNat) :
    (u64DecGo rem n []).foldl (fun a b => a * 10 + (b.toNat - 48)) 0 = n.toNat := by
  induction hr : rem.toNat generalizing rem n with
  | zero => omega
  | succ k ih =>
    unfold u64DecGo
    split
    · omega
    · have ⟨hqNat, hdig⟩ := u64Dec_digit_toNat n
      by_cases hq : u64Eq (n / 10) 0 = true
      · simp only [hq, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        have hqz : n / 10 = 0 := (u64Eq_zero_iff (n / 10)).mp hq
        have hq0 : n.toNat / 10 = 0 := by rw [← hqNat, hqz]; rfl
        rw [hdig]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        have hsub := u64_sub_one_toNat hr
        have hqne : n / 10 ≠ 0 := fun hz => hq ((u64Eq_zero_iff (n / 10)).mpr hz)
        have hqpos : 0 < (n / 10).toNat :=
          Nat.pos_of_ne_zero fun hz => hqne (UInt64.toNat_inj.mp hz)
        have hqlt : (n / 10).toNat < 10 ^ k := by
          rw [hqNat]; rw [hr, Nat.pow_succ] at hlt; omega
        have hkpos : 0 < k := by
          cases k with
          | zero => simp at hqlt; omega
          | succ _ => omega
        rw [← u64DecGo_acc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih (rem - 1) (n / 10) (by omega) (by rw [hsub]; exact hqlt) hsub, hqNat, hdig]
        omega

/-- Exact base-10 value soundness of `u64DecBytes` for every `UInt64`. -/
theorem u64DecBytes_val (n : UInt64) :
    (u64DecBytes n).foldl (fun a b => a * 10 + (b.toNat - 48)) 0 = n.toNat := by
  have hlt : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have h20 : (20 : UInt64).toNat = 20 := rfl
  exact u64DecGo_val 20 n (by decide) (by rw [h20]; omega)

/-- Exact byte concatenation structure of `formatCksumLineBytes`. -/
theorem formatCksumLineBytes_eq (hashHi hashLo bytes lines : UInt64) (ok : Bool) :
    formatCksumLineBytes hashHi hashLo bytes lines ok =
      u32ToHex8Bytes hashHi ++ u32ToHex8Bytes hashLo ++ [32, 32] ++
        u64DecBytes bytes ++ [66, 32, 32] ++ u64DecBytes lines ++
          (if ok then [76, 10]
           else [76, 32, 91, 101, 111, 102, 45, 109, 105, 115, 109, 97, 116, 99, 104, 93, 10]) := by
  unfold formatCksumLineBytes cksumSuffixOk cksumSuffixMismatch
  simp only [listApp_eq, List.append_assoc]

/-- Tight byte-length bound on `formatCksumLineBytes` (`≤ 78` bytes for all `UInt64` inputs). -/
theorem formatCksumLineBytes_length_le (hashHi hashLo bytes lines : UInt64) (ok : Bool) :
    (formatCksumLineBytes hashHi hashLo bytes lines ok).length ≤ 78 := by
  rw [formatCksumLineBytes_eq]
  simp only [List.length_append]
  have hHi : (u32ToHex8Bytes hashHi).length = 8 := u32ToHex8Bytes_length hashHi
  have hLo : (u32ToHex8Bytes hashLo).length = 8 := u32ToHex8Bytes_length hashLo
  have hB : (u64DecBytes bytes).length ≤ 20 := u64DecBytes_length_le bytes
  have hL : (u64DecBytes lines).length ≤ 20 := u64DecBytes_length_le lines
  cases ok <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] <;> omega

/-- Tight UTF-8 byte-size bound on `formatCksumLine` (`≤ 78` bytes). -/
theorem formatCksumLine_size_le_78 (hashHi hashLo bytes lines : UInt64) (ok : Bool) :
    (formatCksumLine hashHi hashLo bytes lines ok).toByteArray.size ≤ 78 := by
  have hLen := congrArg List.length
    (strOfBytes_toByteArray (formatCksumLineBytes hashHi hashLo bytes lines ok))
  rw [Array.length_toList, sanitizeAscii_length] at hLen
  unfold formatCksumLine
  change (strOfBytes (formatCksumLineBytes hashHi hashLo bytes lines ok)).toByteArray.data.size ≤ 78
  rw [hLen]
  exact formatCksumLineBytes_length_le hashHi hashLo bytes lines ok

/-- **Slab-safe payload bound on `formatCksumLine`:** every formatted summary line fits well
within `maxChunkBytes` (`≤ 78 ≤ 4,093` bytes). -/
theorem formatCksumLine_size_le (hashHi hashLo bytes lines : UInt64) (ok : Bool) :
    (formatCksumLine hashHi hashLo bytes lines ok).toByteArray.size ≤ maxChunkBytes.toNat := by
  have h78 := formatCksumLine_size_le_78 hashHi hashLo bytes lines ok
  have hCap : maxChunkBytes.toNat = 4093 := rfl
  omega

/-- Executed IETF FNV-1a 64-bit test vector on `cksumAllList`: `""` → `0xcbf29ce4_84222325`,
`0B`, `0L`. -/
theorem cksumAllList_empty :
    cksumAllList [] = { hashHi := 0xcbf29ce4, hashLo := 0x84222325, bytes := 0, lines := 0 } :=
  rfl

/-- Executed IETF FNV-1a 64-bit test vector on `cksumAllList`: `"a"` → `0xaf63dc4c_8601ec8c`,
`1B`, `0L`. -/
theorem cksumAllList_a :
    cksumAllList [97] = { hashHi := 0xaf63dc4c, hashLo := 0x8601ec8c, bytes := 1, lines := 0 } := by
  rfl

/-- Executed IETF FNV-1a 64-bit test vector on `cksumAllList`: `"foobar"` → `0x85944171_f73967e8`,
`6B`, `0L`. -/
theorem cksumAllList_foobar :
    cksumAllList [102, 111, 111, 98, 97, 114] =
      { hashHi := 0x85944171, hashLo := 0xf73967e8, bytes := 6, lines := 0 } := by
  rfl

/-- Normal startup transitions from `CksumState.init` to `waitIn fnvOffsetHi fnvOffsetLo 0 0 0`
and issues `recv 0`. -/
theorem runStreamCksum_init_ok :
    runStreamCksum CksumState.init StreamActorEvent.init =
      ConsoleStreamStep.recv 0 (CksumState.waitIn fnvOffsetHi fnvOffsetLo 0 0 0) := rfl

/-- Fail-closed startup: any event other than `StreamActorEvent.init` exits `errInval` (`22`). -/
theorem runStreamCksum_init_fail_closed (ev : StreamActorEvent) (h : ev ≠ StreamActorEvent.init) :
    runStreamCksum CksumState.init ev = ConsoleStreamStep.exit errInval := by
  cases ev with
  | init => exact absurd rfl h
  | okWord _ | okObj _ _ | err _ | okReply _ _ | okCfg _ _ => rfl

/-- Empty `StreamMsg.chunk` leaves `(hashHi, hashLo, bytes, lines)` unchanged, increments
`chunks`, and issues `recv 0`. -/
theorem runStreamCksum_empty_chunk (hashHi hashLo bytes lines chunks seq info : UInt64) :
    runStreamCksum (CksumState.waitIn hashHi hashLo bytes lines chunks)
      (StreamActorEvent.okObj (StreamMsg.chunk seq ByteArray.empty) info) =
      ConsoleStreamStep.recv 0 (CksumState.waitIn hashHi hashLo bytes lines (chunks + 1)) := rfl

/-- Empty-stream `eof 0 0` emits the verified FNV-1a offset-basis summary line and prepares
`tag=713 v0=0 v1=1` with exit code `0`. -/
theorem runStreamCksum_eof_empty (info : UInt64) :
    runStreamCksum (CksumState.waitIn fnvOffsetHi fnvOffsetLo 0 0 0)
      (StreamActorEvent.okObj (StreamMsg.eof 0 0) info) =
      ConsoleStreamStep.consoleWrite (formatCksumLine fnvOffsetHi fnvOffsetLo 0 0 true)
        (CksumState.afterWrite 0 1 0) := by
  simp [runStreamCksum, u64Eq_eq_decide]

/-- Any `eof` byte-count or chunk-count mismatch marks `ok = false`, emits the
`[eof-mismatch]` line, and prepares `okFlag = 0` with exit code `5`. -/
theorem runStreamCksum_eof_mismatch
    (hashHi hashLo bytes lines chunks expBytes expChunks info : UInt64)
    (h : bytes ≠ expBytes ∨ chunks ≠ expChunks) :
    runStreamCksum (CksumState.waitIn hashHi hashLo bytes lines chunks)
      (StreamActorEvent.okObj (StreamMsg.eof expBytes expChunks) info) =
      ConsoleStreamStep.consoleWrite (formatCksumLine hashHi hashLo bytes lines false)
        (CksumState.afterWrite bytes 0 5) := by
  have hok : (u64Eq bytes expBytes && u64Eq chunks expChunks) = false := by
    rw [u64Eq_eq_decide, u64Eq_eq_decide]
    rcases h with hb | hc
    · simp [hb]
    · simp [hc]
  simp [runStreamCksum, hok]

/-- Upstream `StreamMsg.err e` logs `tag=709 v0=e v1=0` and transitions to `CksumState.done e`. -/
theorem runStreamCksum_err (hashHi hashLo bytes lines chunks e info : UInt64) :
    runStreamCksum (CksumState.waitIn hashHi hashLo bytes lines chunks)
      (StreamActorEvent.okObj (StreamMsg.err e) info) =
      ConsoleStreamStep.log 709 e 0 (CksumState.done e) := rfl

/-- Successful `consoleWrite` reply (`okWord`) logs `tag=713 (bytes, okFlag)` and transitions to
`done code`. -/
theorem runStreamCksum_afterWrite_ok (bytes okFlag code w : UInt64) :
    runStreamCksum (CksumState.afterWrite bytes okFlag code) (StreamActorEvent.okWord w) =
      ConsoleStreamStep.log 713 bytes okFlag (CksumState.done code) := rfl

/-- Failed `consoleWrite` (`StreamActorEvent.err`) fails closed with `exit 91`. -/
theorem runStreamCksum_afterWrite_err (bytes okFlag code e : UInt64) :
    runStreamCksum (CksumState.afterWrite bytes okFlag code) (StreamActorEvent.err e) =
      ConsoleStreamStep.exit 91 := rfl

/-- **Bounded `consoleWrite` invariant on the executed `runStreamCksum`:** every
`ConsoleStreamStep.consoleWrite text next` emitted by `runStreamCksum` across all states and
events satisfies `text.toByteArray.size ≤ maxChunkBytes.toNat` (`≤ 78 ≤ 4,093` bytes),
guaranteeing zero class-58 slab OOM and zero `tender.c:3272` truncation. -/
theorem runStreamCksum_consoleWrite_bounded (st : CksumState) (ev : StreamActorEvent)
    (text : String) (next : CksumState)
    (h : runStreamCksum st ev = ConsoleStreamStep.consoleWrite text next) :
    text.toByteArray.size ≤ maxChunkBytes.toNat := by
  cases st with
  | init =>
    cases ev <;> simp [runStreamCksum] at h
  | waitIn hashHi hashLo bytes lines chunks =>
    cases ev with
    | okObj msg info =>
      cases msg with
      | chunk _ _ => simp [runStreamCksum] at h
      | eof expBytes expChunks =>
        dsimp only [runStreamCksum] at h
        injection h with htext _
        subst htext
        exact formatCksumLine_size_le hashHi hashLo bytes lines
          (u64Eq bytes expBytes && u64Eq chunks expChunks)
      | err _ => simp [runStreamCksum] at h
    | init | okWord _ | err _ | okReply _ _ | okCfg _ _ =>
      simp [runStreamCksum] at h
  | afterWrite bytes okFlag code =>
    cases ev <;> simp [runStreamCksum] at h
  | done code =>
    simp [runStreamCksum] at h

end IxOS.Util.Cksum
