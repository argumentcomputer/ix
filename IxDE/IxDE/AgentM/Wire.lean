import Ix.Address
import Ix.TagRegistry
import Ix.Version

/-!
# `IxDE.AgentM.Wire` — Canonical Binary `IxON v6` & `64 B` `B2M16` Codecs (ZERO JSON)

Provides strictly canonical, fixed-width binary codecs and `Ix.TagRegistry` Bank `0xE9`
versioned envelope framing for `IxDE.AgentM` (`E9 0B` `eventsLog`, `E9 0D` `storedPlan`)
and `IxDE.Infra` (`E9 1F..23` `infraFleetSpec`, `infraStorageSpec`, `infraCostPolicy`,
`infraReceipt`, `infraWalEntry`):

- **Zero JSON:** No `Lean.Data.Json` anywhere.
- **Canonical fixed-width little-endian scalars:** Every `Bool`, `UInt8`, `UInt16`, `UInt32`,
  `UInt64`, `Int64`, `String`, `ByteArray`, and `64 B` `B2M16` `Address` has a unique canonical
  byte representation with fail-closed decoding (no overlong varints, no trailing bytes).
- **Ordered `B2M16` log chaining (Ontology Rule R8):** Ordered event logs use chained `B2M16`
  digests (`chainHashList`), never order-destroying sorted-dedup Merkle roots.
- **Zero `sorry`, zero `unsafe`, zero `partial`, standard axioms only.**
-/

set_option autoImplicit false

namespace IxDE.AgentM.Wire

/-! ## 1. `Ix.TagRegistry` Bank `0xE9` Constants & Versioned Envelope Framing -/

/-- Bank `0xE9` lead byte. -/
def TAG_E9_LEAD : UInt8 := 0xE9

/-- `E9 0B` (`eventsLog`) sub-tag byte. -/
def TAG_E9_EVENTS_LOG : UInt8 := 0x0B

/-- `E9 0D` (`storedPlan`) sub-tag byte. -/
def TAG_E9_STORED_PLAN : UInt8 := 0x0D

/-- `E9 1F` (`infraFleetSpec`) sub-tag byte (IxDE 0.7 §4.2). -/
def TAG_E9_INFRA_FLEET_SPEC : UInt8 := 0x1F

/-- `E9 20` (`infraStorageSpec`) sub-tag byte (IxDE 0.7 §4.2). -/
def TAG_E9_INFRA_STORAGE_SPEC : UInt8 := 0x20

/-- `E9 21` (`infraCostPolicy`) sub-tag byte (IxDE 0.7 §4.2). -/
def TAG_E9_INFRA_COST_POLICY : UInt8 := 0x21

/-- `E9 22` (`infraReceipt`) sub-tag byte (IxDE 0.7 §4.2). -/
def TAG_E9_INFRA_RECEIPT : UInt8 := 0x22

/-- `E9 23` (`infraWalEntry`) sub-tag byte (IxDE 0.7 §4.2). -/
def TAG_E9_INFRA_WAL_ENTRY : UInt8 := 0x23

/-- Canonical 4-byte `0xE9` versioned header `[0xE9, kind, major, minor]`. -/
def e9Header (kind : UInt8) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  [TAG_E9_LEAD, kind, ver.major, ver.minor]

/-- Validate and strip a 4-byte `0xE9` versioned header, rejecting wrong tags,
    `0xFF.*` dev versions, and unsupported `IxVersion` epochs fail-closed. -/
def stripE9Header (expectedKind : UInt8) (bytes : ByteArray) : Except String (List UInt8) :=
  match bytes.data.toList with
  | b0 :: b1 :: maj :: min :: rest =>
    if b0 != TAG_E9_LEAD || b1 != expectedKind then
      .error s!"wire: expected tag E9 {expectedKind}, got {b0} {b1}"
    else
      match Ix.IxVersion.validateProduction ⟨maj, min⟩ with
      | .ok _ => .ok rest
      | .error ve => .error s!"wire: invalid IxVersion: {ve.toMessage}"
  | _ => .error "wire: truncated 4-byte E9 header"

/-- Validate and strip a registered `Ix.TagRegistry.ObjectTag` header via
    `Ix.TagRegistry.peekHeader` (fail-closed on dev versions, retired/test-only tags). -/
def stripTagRegistryHeader (expected : Ix.TagRegistry.ObjectTag) (bytes : ByteArray) :
    Except String (List UInt8) :=
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
  | .error e => .error s!"wire: invalid TagRegistry header: {repr e}"
  | .ok h =>
    if h.tag != expected then
      .error s!"wire: expected tag {repr expected}, got {repr h.tag}"
    else
      .ok (bytes.extract h.payloadOffset bytes.size).data.toList

theorem stripE9Header_e9Header (kind : UInt8) (payload : List UInt8) :
    stripE9Header kind (ByteArray.mk (e9Header kind ++ payload).toArray) = .ok payload := by
  simp [stripE9Header, e9Header, TAG_E9_LEAD, Ix.IxVersion.current,
    Ix.IxVersion.validateProduction, Ix.IxVersion.MAJOR_CURRENT,
    Ix.IxVersion.MINOR_CURRENT, Ix.IxVersion.MAJOR_DEV]

theorem stripE9Header_rejects_dev (kind : UInt8) (min : UInt8) (payload : List UInt8) :
    (stripE9Header kind (ByteArray.mk ([0xE9, kind, 0xFF, min] ++ payload).toArray)).isOk = false := by
  simp [stripE9Header, TAG_E9_LEAD, Ix.IxVersion.validateProduction, Ix.IxVersion.MAJOR_DEV,
    Except.isOk, Except.toBool]

/-! ## 2. Canonical Binary Primitives -/

def encBool (b : Bool) : List UInt8 :=
  [if b then 1 else 0]

def decBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _ => none

theorem decBool_encBool (b : Bool) (rest : List UInt8) :
    decBool (encBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

def encU8 (b : UInt8) : List UInt8 := [b]

def decU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b :: rest => some (b, rest)
  | [] => none

theorem decU8_encU8 (b : UInt8) (rest : List UInt8) :
    decU8 (encU8 b ++ rest) = some (b, rest) := rfl

def encU16LE (w : UInt16) : List UInt8 :=
  [(w &&& 0xFF).toUInt8, ((w >>> 8) &&& 0xFF).toUInt8]

def decU16LE : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
    some (b0.toUInt16 ||| (b1.toUInt16 <<< 8), rest)
  | _ => none

def encU32LE (w : UInt32) : List UInt8 :=
  [ (w &&& 0xFF).toUInt8,
    ((w >>> 8) &&& 0xFF).toUInt8,
    ((w >>> 16) &&& 0xFF).toUInt8,
    ((w >>> 24) &&& 0xFF).toUInt8 ]

def decU32LE : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let w : UInt32 :=
      b0.toUInt32 ||| (b1.toUInt32 <<< 8) |||
      (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    some (w, rest)
  | _ => none

def encU64LE (w : UInt64) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8,
    (w >>> 32).toUInt8,
    (w >>> 40).toUInt8,
    (w >>> 48).toUInt8,
    (w >>> 56).toUInt8 ]

def decU64LE : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let w : UInt64 :=
      b0.toUInt64 ||| (b1.toUInt64 <<< 8) |||
      (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) |||
      (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
    some (w, rest)
  | _ => none

private theorem testBit_u64_byte_shift (w : UInt64) (s : UInt64) (hs : s.toNat < 64) (i : Nat) :
    ((((w >>> s).toUInt8).toUInt64 <<< s).toNat).testBit i =
      (decide (i < 64) && decide (s.toNat ≤ i) && decide (i - s.toNat < 8) &&
        w.toNat.testBit i) := by
  have hmod64 : (s.toNat % 64) = s.toNat := Nat.mod_eq_of_lt hs
  rw [UInt64.toNat_shiftLeft, hmod64, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, hmod64]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 64 <;> by_cases h2 : s.toNat ≤ i <;> by_cases h3 : i - s.toNat < 8
  · have heq : s.toNat + (i - s.toNat) = i := by omega
    simp [h1, h2, h3, heq]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

private theorem testBit_u64_byte0 (w : UInt64) (i : Nat) :
    (w.toUInt8.toUInt64.toNat).testBit i = (decide (i < 8) && w.toNat.testBit i) := by
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, Nat.testBit_mod_two_pow]

private theorem u64_byte_reassemble (w : UInt64) :
    (w.toUInt8.toUInt64 |||
     ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
     ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
     ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
     ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
     ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
     ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
     ((w >>> 56).toUInt8.toUInt64 <<< 56)) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [UInt64.toNat_or, Nat.testBit_or, testBit_u64_byte0,
    testBit_u64_byte_shift w 8 (by decide),
    testBit_u64_byte_shift w 16 (by decide),
    testBit_u64_byte_shift w 24 (by decide),
    testBit_u64_byte_shift w 32 (by decide),
    testBit_u64_byte_shift w 40 (by decide),
    testBit_u64_byte_shift w 48 (by decide),
    testBit_u64_byte_shift w 56 (by decide),
    show (8 : UInt64).toNat = 8 from rfl,
    show (16 : UInt64).toNat = 16 from rfl,
    show (24 : UInt64).toNat = 24 from rfl,
    show (32 : UInt64).toNat = 32 from rfl,
    show (40 : UInt64).toNat = 40 from rfl,
    show (48 : UInt64).toNat = 48 from rfl,
    show (56 : UInt64).toNat = 56 from rfl]
  by_cases hi : i < 64
  · have h8 : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
              (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
      omega
    rcases h8 with h | h | h | h | h | h | h | h
    · simp [hi, h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega, show ¬(48 ≤ i) by omega,
        show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show i - 8 < 8 by omega, show ¬(16 ≤ i) by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
        show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show i - 24 < 8 by omega, show ¬(32 ≤ i) by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show i - 32 < 8 by omega, show ¬(40 ≤ i) by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show i - 40 < 8 by omega,
        show ¬(48 ≤ i) by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
        show i - 48 < 8 by omega, show ¬(56 ≤ i) by omega]
    · simp [hi, h.1, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
        show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
        show ¬(i - 48 < 8) by omega, show i - 56 < 8 by omega]
  · have hlt : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hwf : w.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
    have h8 : ¬ (i < 8) := by omega
    simp [hi, h8, hwf]

theorem decU64LE_encU64LE (w : UInt64) (rest : List UInt8) :
    decU64LE (encU64LE w ++ rest) = some (w, rest) := by
  simp only [encU64LE, List.cons_append, List.nil_append, decU64LE]
  rw [u64_byte_reassemble]

def encNatU64 (n : Nat) : List UInt8 :=
  encU64LE (UInt64.ofNat n)

def decNatU64 (bs : List UInt8) : Option (Nat × List UInt8) :=
  (decU64LE bs).map fun (w, r) => (w.toNat, r)

theorem decNatU64_encNatU64 {n : Nat} (hn : n < UInt64.size) (rest : List UInt8) :
    decNatU64 (encNatU64 n ++ rest) = some (n, rest) := by
  simp only [decNatU64, encNatU64, decU64LE_encU64LE, Option.map_some, Option.some.injEq,
    Prod.mk.injEq, and_true]
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- Sign-magnitude canonical encoding for `Int` (1 sign byte `0 = ≥ 0`, `1 = < 0`, plus `u64` mag). -/
def encInt (z : Int) : List UInt8 :=
  if z < 0 then 1 :: encNatU64 (-z).toNat
  else 0 :: encNatU64 z.toNat

def decInt : List UInt8 → Option (Int × List UInt8)
  | 0 :: rest => (decNatU64 rest).map fun (n, r) => ((n : Int), r)
  | 1 :: rest => (decNatU64 rest).map fun (n, r) => (-(n : Int), r)
  | _ => none

def takeBytesAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | _ + 1, [], _ => none
  | n + 1, b :: rest, acc => takeBytesAux n rest (b :: acc)

private theorem takeBytesAux_append (xs rest acc : List UInt8) :
    takeBytesAux xs.length (xs ++ rest) acc = some (acc.reverse ++ xs, rest) := by
  induction xs generalizing acc with
  | nil => simp [takeBytesAux]
  | cons b bs ih =>
    simp only [List.length_cons, List.cons_append, takeBytesAux]
    rw [ih (b :: acc)]
    simp [List.append_assoc]

theorem takeBytesAux_exact (xs rest : List UInt8) :
    takeBytesAux xs.length (xs ++ rest) [] = some (xs, rest) := by
  simpa using takeBytesAux_append xs rest []

def encBytes (bs : ByteArray) : List UInt8 :=
  let raw := bs.data.toList
  encNatU64 raw.length ++ raw

def decBytes (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decNatU64 bs with
  | none => none
  | some (len, bs1) =>
    match takeBytesAux len bs1 [] with
    | none => none
    | some (raw, rest) => some (ByteArray.mk raw.toArray, rest)

theorem decBytes_encBytes (bs : ByteArray) (hsz : bs.size < UInt64.size) (rest : List UInt8) :
    decBytes (encBytes bs ++ rest) = some (bs, rest) := by
  unfold encBytes decBytes
  rw [List.append_assoc]
  have hlen : bs.data.toList.length = bs.size := Array.length_toList
  rw [decNatU64_encNatU64 (by omega)]
  dsimp only
  rw [takeBytesAux_exact]

def encString (s : String) : List UInt8 :=
  let raw := s.toUTF8.data.toList
  encNatU64 raw.length ++ raw

def decString (bs : List UInt8) : Option (String × List UInt8) :=
  match decNatU64 bs with
  | none => none
  | some (len, bs1) =>
    match takeBytesAux len bs1 [] with
    | none => none
    | some (raw, rest) =>
      match String.fromUTF8? (ByteArray.mk raw.toArray) with
      | some s => some (s, rest)
      | none => none

/-- Encode an exact `64 B` `B2M16` `Address` as 64 canonical bytes. -/
def encAddr64 (a : Address) : List UInt8 :=
  let bs := a.hash.data.toList
  if bs.length == 64 then bs
  else (bs ++ List.replicate 64 0).take 64

/-- Decode an exact `64 B` `B2M16` `Address`. -/
def decAddr64 (bs : List UInt8) : Option (Address × List UInt8) :=
  match takeBytesAux 64 bs [] with
  | none => none
  | some (raw, rest) => some (⟨ByteArray.mk raw.toArray⟩, rest)

theorem decAddr64_encAddr64 {a : Address} (hsz : a.hash.size = 64) (rest : List UInt8) :
    decAddr64 (encAddr64 a ++ rest) = some (a, rest) := by
  have hlen : a.hash.data.toList.length = 64 := by rw [Array.length_toList]; exact hsz
  unfold encAddr64 decAddr64
  simp only [hlen, beq_self_eq_true, ↓reduceIte]
  have ht := takeBytesAux_exact a.hash.data.toList rest
  rw [hlen] at ht
  rw [ht]

def encList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  let rec go : List α → List UInt8
    | [] => []
    | a :: rest => f a ++ go rest
  encNatU64 xs.length ++ go xs

def decListN {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match f bs with
    | none => none
    | some (a, bs1) => decListN f n bs1 (a :: acc)

def decList {α : Type} (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  match decNatU64 bs with
  | none => none
  | some (n, bs1) => decListN f n bs1 []

def encOpt {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => [0]
  | some a => 1 :: f a

def decOpt {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    List UInt8 → Option (Option α × List UInt8)
  | 0 :: rest => some (none, rest)
  | 1 :: rest => (f rest).map fun (a, r) => (some a, r)
  | _ => none

theorem decOpt_encOpt {α : Type} {f : α → List UInt8}
    {g : List UInt8 → Option (α × List UInt8)}
    (hfg : ∀ a rest, g (f a ++ rest) = some (a, rest))
    (o : Option α) (rest : List UInt8) :
    decOpt g (encOpt f o ++ rest) = some (o, rest) := by
  cases o with
  | none => rfl
  | some a => simp [encOpt, decOpt, hfg]

/-! ## 3. Deterministic Hex Formatting (`64`-Char `ClientToken` & `128`-Char `B2M16`) -/

private def hexNibble (n : UInt8) : Char :=
  let v := n.toNat % 16
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

def hexCharsOfList : List UInt8 → List Char
  | [] => []
  | b :: rest => hexNibble (b >>> 4) :: hexNibble (b &&& 0x0F) :: hexCharsOfList rest

theorem hexCharsOfList_length (bs : List UInt8) :
    (hexCharsOfList bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [hexCharsOfList, ih]; omega

/-- Lowercase hex string for arbitrary bytes. -/
def hexOfBytes (bs : ByteArray) : String :=
  String.ofList (hexCharsOfList bs.data.toList)

/-- Exact 64-character lowercase hex string derived from the first 32 bytes of a
    `64 B` `B2M16` `Address` (used for deterministic AWS `ClientToken`s). -/
def hex64OfAddr (a : Address) : String :=
  let bs32 := (a.hash.data.toList ++ List.replicate 32 0).take 32
  String.ofList (hexCharsOfList bs32)

/-- Exact 128-character lowercase hex string of a `64 B` `B2M16` `Address`. -/
def hex128OfAddr (a : Address) : String :=
  let bs64 := (a.hash.data.toList ++ List.replicate 64 0).take 64
  String.ofList (hexCharsOfList bs64)

theorem hex64OfAddr_length (a : Address) : (hex64OfAddr a).length = 64 := by
  unfold hex64OfAddr
  rw [String.length_ofList, hexCharsOfList_length]
  have htake : ((a.hash.data.toList ++ List.replicate 32 0).take 32).length = 32 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  omega

theorem hex128OfAddr_length (a : Address) : (hex128OfAddr a).length = 128 := by
  unfold hex128OfAddr
  rw [String.length_ofList, hexCharsOfList_length]
  have htake : ((a.hash.data.toList ++ List.replicate 64 0).take 64).length = 64 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  omega

/-! ## 4. Ordered `B2M16` Log Chaining (Ontology Rule R8) -/

/-- Domain-separated genesis hash for an ordered `B2M16` event chain. -/
def chainHashInit (domain : String) : Address :=
  Address.b2m16Pure (("IXDE-CHAIN-V6:" ++ domain).toUTF8)

/-- Append one ordered entry's `64 B` `B2M16` digest and ordinal index into a running chain
    hash (obeying Ontology Rule R8: order-sensitive, never sorted-dedup!). -/
def chainHashStep (prev : Address) (index : UInt64) (entryAddr : Address) : Address :=
  Address.b2m16Pure <| ByteArray.mk
    (("IXDE-STEP:".toUTF8.data.toList) ++ encAddr64 prev ++ encU64LE index ++ encAddr64 entryAddr).toArray

/-- Fold an ordered list of entry digests into an order-preserving `64 B` `B2M16` chain digest. -/
def chainHashList (domain : String) (entries : List Address) : Address :=
  let rec go (idx : UInt64) (acc : Address) : List Address → Address
    | [] => acc
    | a :: rest => go (idx + 1) (chainHashStep acc idx a) rest
  go 0 (chainHashInit domain) entries

/-- Require zero trailing bytes after decoding a complete binary envelope. -/
def requireNoTrailing {α : Type} (label : String) (res : Option (α × List UInt8)) :
    Except String α :=
  match res with
  | none => .error s!"{label}: truncated or malformed binary payload"
  | some (val, []) => .ok val
  | some (_, rem) => .error s!"{label}: {rem.length} unexpected trailing bytes"

end IxDE.AgentM.Wire
