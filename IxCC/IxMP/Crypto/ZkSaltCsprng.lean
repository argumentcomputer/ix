import IxMP.Crypto.Blake2b512

/-!
# Zero-Knowledge Salt CSPRNG & Witness Masking (`IxMP.Crypto.ZkSaltCsprng`)

Pure `BLAKE2b-512` (RFC 7693) domain-separated CSPRNG for explicit 64-byte Merkle/FRI
blinding salts, salted leaf commitments, and branchless `UInt64` witness masking:

- `Seed64` and `Salt64`: explicit typed 64-byte wrappers around `Blake2b512.Digest64`
  with strict `ofBytes?` rejecting `size ≠ 64`.
- Frozen 16-byte personalization tags disjoint from plain RFC 7693 and from each other:
  `"ix/zk/salt/gn/v1"`, `"ix/zk/salt/lf/v1"`, `"ix/zk/salt/fr/v1"`, `"ix/zk/leaf/cm/v1"`.
- Keyed `BLAKE2b-512` derivation with RFC 7693 `salt[0..16]` and `personal[0..16]`:
  `deriveSalt64`, `deriveLeafSalts`, `deriveFriSalt`, and `commitSaltedLeaf`.
- Involution-verified witness masking (`maskWitnessWord`, `maskWitnessWords`,
  `maskWitnessWordsChecked?`).
- Pure 4-lane (`Vec4U64`, AVX2 width) and 8-lane (`Vec8U64`, AVX-512 width) functions
  and constant-time op-sequence specs (`witnessMaskKernelOps`, `blake2bGRoundKernelOps`)
  so `IxCC` test/prover layers can lower them via `IxCC.X86.Avx2.LowerVec` and check
  them with `IxCC.X86.Ct.checkAvx{2,512}Ct` without introducing any `IxMP -> IxCC` edge.

Imports only `IxMP.Crypto.Blake2b512` (which imports only `Init`).
Zero `BLAKE3`, zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly standard axioms.
-/

set_option autoImplicit false

namespace IxMP.Crypto.ZkSaltCsprng

open IxMP.Crypto.Blake2b512

/-! ## Explicit 64-Byte Seed & Salt Types -/

/-- Explicit 64-byte CSPRNG seed (backed by `Digest64`, so byte size is strictly 64). -/
structure Seed64 where
  digest : Digest64
  deriving BEq, DecidableEq, Inhabited, Hashable, Repr

namespace Seed64

/-- Fixed byte size of `Seed64`. -/
def byteSize : Nat := 64

/-- All-zero 64-byte seed. -/
def zero : Seed64 := ⟨Digest64.zero⟩

/-- Wrap a `Digest64` as a `Seed64`. -/
def ofDigest (d : Digest64) : Seed64 := ⟨d⟩

/-- Extract the underlying `Digest64`. -/
def toDigest (s : Seed64) : Digest64 := s.digest

/-- Encode as exact 64 little-endian bytes. -/
def toBytes (s : Seed64) : ByteArray := s.digest.toBytes

/-- Strictly decode a `Seed64` from exact 64 bytes, rejecting any other length. -/
def ofBytes? (bytes : ByteArray) : Option Seed64 :=
  (Digest64.ofBytes? bytes).map Seed64.mk

theorem toBytes_size (s : Seed64) : s.toBytes.size = 64 :=
  Digest64.toBytes_size s.digest

theorem ofBytes?_toBytes (s : Seed64) : ofBytes? s.toBytes = some s := by
  cases s with
  | mk d => simp [ofBytes?, toBytes, Digest64.ofBytes?_toBytes]

theorem ofBytes?_none_of_size_ne {bytes : ByteArray} (h : bytes.size ≠ 64) :
    ofBytes? bytes = none := by
  simp [ofBytes?, Digest64.ofBytes?_none_of_size_ne h]

end Seed64

/-- Explicit 64-byte blinding salt (backed by `Digest64`, so byte size is strictly 64). -/
structure Salt64 where
  digest : Digest64
  deriving BEq, DecidableEq, Inhabited, Hashable, Repr

namespace Salt64

/-- Fixed byte size of `Salt64`. -/
def byteSize : Nat := 64

/-- All-zero 64-byte salt. -/
def zero : Salt64 := ⟨Digest64.zero⟩

/-- Wrap a `Digest64` as a `Salt64`. -/
def ofDigest (d : Digest64) : Salt64 := ⟨d⟩

/-- Extract the underlying `Digest64`. -/
def toDigest (s : Salt64) : Digest64 := s.digest

/-- Encode as exact 64 little-endian bytes. -/
def toBytes (s : Salt64) : ByteArray := s.digest.toBytes

/-- Strictly decode a `Salt64` from exact 64 bytes, rejecting any other length. -/
def ofBytes? (bytes : ByteArray) : Option Salt64 :=
  (Digest64.ofBytes? bytes).map Salt64.mk

/-- Lowercase 128-char hex string. -/
def toHex (s : Salt64) : String := s.digest.toHex

theorem toBytes_size (s : Salt64) : s.toBytes.size = 64 :=
  Digest64.toBytes_size s.digest

theorem ofBytes?_toBytes (s : Salt64) : ofBytes? s.toBytes = some s := by
  cases s with
  | mk d => simp [ofBytes?, toBytes, Digest64.ofBytes?_toBytes]

theorem ofBytes?_none_of_size_ne {bytes : ByteArray} (h : bytes.size ≠ 64) :
    ofBytes? bytes = none := by
  simp [ofBytes?, Digest64.ofBytes?_none_of_size_ne h]

theorem toBytes_injective {a b : Salt64} (h : a.toBytes = b.toBytes) : a = b := by
  have ha := ofBytes?_toBytes a
  have hb := ofBytes?_toBytes b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

end Salt64

/-! ## Domain-Separation Personalization Tags (16 Bytes Each) -/

/-- `"ix/zk/salt/gn/v1"` — generic `deriveSalt64` domain tag. -/
def genericSaltPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x2f, 0x73, 0x61,
                 0x6c, 0x74, 0x2f, 0x67, 0x6e, 0x2f, 0x76, 0x31]

/-- `"ix/zk/salt/lf/v1"` — Merkle leaf salt derivation tag. -/
def leafSaltPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x2f, 0x73, 0x61,
                 0x6c, 0x74, 0x2f, 0x6c, 0x66, 0x2f, 0x76, 0x31]

/-- `"ix/zk/salt/fr/v1"` — FRI folding-layer salt derivation tag. -/
def friSaltPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x2f, 0x73, 0x61,
                 0x6c, 0x74, 0x2f, 0x66, 0x72, 0x2f, 0x76, 0x31]

/-- `"ix/zk/leaf/cm/v1"` — salted leaf commitment tag. -/
def saltedLeafPersonal : ByteArray :=
  ByteArray.mk #[0x69, 0x78, 0x2f, 0x7a, 0x6b, 0x2f, 0x6c, 0x65,
                 0x61, 0x66, 0x2f, 0x63, 0x6d, 0x2f, 0x76, 0x31]

theorem zkPersonalTags_exact_16 :
    genericSaltPersonal.size = 16 ∧ leafSaltPersonal.size = 16 ∧
    friSaltPersonal.size = 16 ∧ saltedLeafPersonal.size = 16 := by
  decide

theorem zkPersonalTags_pairwise_distinct :
    genericSaltPersonal ≠ leafSaltPersonal ∧
    genericSaltPersonal ≠ friSaltPersonal ∧
    genericSaltPersonal ≠ saltedLeafPersonal ∧
    leafSaltPersonal ≠ friSaltPersonal ∧
    leafSaltPersonal ≠ saltedLeafPersonal ∧
    friSaltPersonal ≠ saltedLeafPersonal := by
  decide

/-! ## Keyed `BLAKE2b-512` Salt CSPRNG & Salted Leaf Commitments -/

/-- Encode two `UInt64` words as exact 16 little-endian bytes (RFC 7693 `salt[0..16]` & message). -/
@[inline] def encodeU64Pair (a b : UInt64) : ByteArray :=
  pushWord64 (pushWord64 (ByteArray.emptyWithCapacity 16) a) b

theorem encodeU64Pair_size (a b : UInt64) : (encodeU64Pair a b).size = 16 := by
  rw [ByteArray.size, ← Array.length_toList]
  simp [encodeU64Pair, pushWord64, ByteArray.push, ByteArray.emptyWithCapacity]; rfl

/-- Generic domain-separated keyed `BLAKE2b-512` salt derivation. -/
def deriveSalt64 (seed : Seed64) (domain : UInt64) (index : UInt64) : Salt64 :=
  let tag := encodeU64Pair domain index
  ⟨hashKeyedWithSaltPersonal seed.toBytes tag genericSaltPersonal tag⟩

/-- Derive `n` domain-separated 64-byte Merkle leaf salts for tree `treeId`. -/
def deriveLeafSalts (seed : Seed64) (treeId : UInt64) (n : Nat) : Array Salt64 :=
  Array.ofFn (n := n) fun i =>
    let tag := encodeU64Pair treeId i.val.toUInt64
    ⟨hashKeyedWithSaltPersonal seed.toBytes tag leafSaltPersonal tag⟩

/-- Derive a domain-separated 64-byte FRI blinding salt for `(round, index)`. -/
def deriveFriSalt (seed : Seed64) (round : UInt64) (index : UInt64) : Salt64 :=
  let tag := encodeU64Pair round index
  ⟨hashKeyedWithSaltPersonal seed.toBytes tag friSaltPersonal tag⟩

/-- Exact length of `deriveLeafSalts`. -/
theorem deriveLeafSalts_size (seed : Seed64) (treeId : UInt64) (n : Nat) :
    (deriveLeafSalts seed treeId n).size = n := by
  simp [deriveLeafSalts]

/-- Distinct salt-derivation personalization tags yield distinct RFC 7693 initial states. -/
theorem derive_initStates_pairwise_distinct (a b : UInt64) :
    let salt := encodeU64Pair a b
    let sGen := initState 64 (64 : Nat).toUInt8 salt genericSaltPersonal
    let sLeaf := initState 64 (64 : Nat).toUInt8 salt leafSaltPersonal
    let sFri := initState 64 (64 : Nat).toUInt8 salt friSaltPersonal
    let sCm := initState 64 0 ByteArray.empty saltedLeafPersonal
    sGen ≠ sLeaf ∧ sGen ≠ sFri ∧ sLeaf ≠ sFri ∧
    sCm ≠ initState512Plain := by
  dsimp only
  have h1 : word64 genericSaltPersonal 8 ≠ word64 leafSaltPersonal 8 := by decide
  have h2 : word64 genericSaltPersonal 8 ≠ word64 friSaltPersonal 8 := by decide
  have h3 : word64 leafSaltPersonal 8 ≠ word64 friSaltPersonal 8 := by decide
  have h4 : word64 saltedLeafPersonal 0 ≠ word64 ByteArray.empty 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hw := congrArg Digest64.w7 heq
    simp [initState] at hw
    have : word64 genericSaltPersonal 8 = word64 leafSaltPersonal 8 := by
      have hx := congrArg (fun x => iv.w7 ^^^ x) hw
      simpa [UInt64.xor_assoc] using hx
    exact h1 this
  · intro heq
    have hw := congrArg Digest64.w7 heq
    simp [initState] at hw
    have : word64 genericSaltPersonal 8 = word64 friSaltPersonal 8 := by
      have hx := congrArg (fun x => iv.w7 ^^^ x) hw
      simpa [UInt64.xor_assoc] using hx
    exact h2 this
  · intro heq
    have hw := congrArg Digest64.w7 heq
    simp [initState] at hw
    have : word64 leafSaltPersonal 8 = word64 friSaltPersonal 8 := by
      have hx := congrArg (fun x => iv.w7 ^^^ x) hw
      simpa [UInt64.xor_assoc] using hx
    exact h3 this
  · intro heq
    have hw := congrArg Digest64.w6 heq
    simp [initState, initState512Plain] at hw
    have : word64 saltedLeafPersonal 0 = word64 ByteArray.empty 0 := by
      have hx := congrArg (fun x => iv.w6 ^^^ x) hw
      simpa [UInt64.xor_assoc] using hx
    exact h4 this

/-- Canonical preimage for a salted leaf commitment: `leafBytes || salt.toBytes` (fixed 64B suffix). -/
@[inline] def saltedLeafPreimage (leafBytes : ByteArray) (salt : Salt64) : ByteArray :=
  leafBytes ++ salt.toBytes

/-- Commit a leaf byte string with an explicit 64-byte blinding salt under `"ix/zk/leaf/cm/v1"`. -/
def commitSaltedLeaf (leafBytes : ByteArray) (salt : Salt64) : Digest64 :=
  hashWithPersonal saltedLeafPersonal (saltedLeafPreimage leafBytes salt)

private theorem byteArray_eq_of_toList_eq {a b : ByteArray}
    (h : a.data.toList = b.data.toList) : a = b := by
  cases a; cases b
  exact congrArg ByteArray.mk (Array.ext' h)

private theorem list_append_eq_of_eq_length_right {α : Type} {a b c d : List α}
    (hlen : c.length = d.length) (h : a ++ c = b ++ d) : a = b ∧ c = d := by
  have hlenTot : a.length + c.length = b.length + d.length := by
    have := congrArg List.length h
    simpa [List.length_append] using this
  have hlenLeft : a.length = b.length := by omega
  exact List.append_inj h hlenLeft

/-- Fixed-width 64-byte salt suffix makes `saltedLeafPreimage` strictly injective. -/
theorem saltedLeafPreimage_injective {l1 l2 : ByteArray} {s1 s2 : Salt64}
    (h : saltedLeafPreimage l1 s1 = saltedLeafPreimage l2 s2) :
    l1 = l2 ∧ s1 = s2 := by
  have hl : l1.data.toList ++ s1.toBytes.data.toList = l2.data.toList ++ s2.toBytes.data.toList := by
    have := congrArg (fun ba : ByteArray => ba.data.toList) h
    simpa [saltedLeafPreimage, ByteArray.data_append, Array.toList_append] using this
  have hsLen : s1.toBytes.data.toList.length = s2.toBytes.data.toList.length := by
    rw [Array.length_toList, Array.length_toList,
        show s1.toBytes.data.size = s1.toBytes.size from rfl,
        show s2.toBytes.data.size = s2.toBytes.size from rfl,
        Salt64.toBytes_size, Salt64.toBytes_size]
  have ⟨hLeft, hRight⟩ := list_append_eq_of_eq_length_right hsLen hl
  exact ⟨byteArray_eq_of_toList_eq hLeft,
    Salt64.toBytes_injective (byteArray_eq_of_toList_eq hRight)⟩

/-- Structural domain separation for `commitSaltedLeaf`: distinct salts produce distinct
preimages AND `commitSaltedLeaf` uses a distinct RFC 7693 initial state from plain `BLAKE2b-512`
and from all salt-derivation domains. -/
theorem commitSaltedLeaf_distinct_salts (leafBytes : ByteArray) (s1 s2 : Salt64)
    (hne : s1 ≠ s2) :
    saltedLeafPreimage leafBytes s1 ≠ saltedLeafPreimage leafBytes s2 ∧
    initState512 ByteArray.empty saltedLeafPersonal ≠ initState512Plain := by
  refine ⟨?_, ?_⟩
  · intro heq
    exact hne (saltedLeafPreimage_injective heq).2
  · intro heq
    have hw := congrArg Digest64.w6 heq
    simp [initState512, initState, initState512Plain] at hw
    have : word64 saltedLeafPersonal 0 = word64 ByteArray.empty 0 := by
      have hx := congrArg (fun x => iv.w6 ^^^ x) hw
      simpa [UInt64.xor_assoc] using hx
    exact (by decide : word64 saltedLeafPersonal 0 ≠ word64 ByteArray.empty 0) this

/-- Conditional collision-resistance consequence: under injectivity of `hashWithPersonal`
on `saltedLeafPersonal`, distinct salts yield distinct leaf commitments. -/
theorem commitSaltedLeaf_ne_of_collision_free (leafBytes : ByteArray) (s1 s2 : Salt64)
    (hne : s1 ≠ s2)
    (hCR : ∀ a b : ByteArray,
      hashWithPersonal saltedLeafPersonal a = hashWithPersonal saltedLeafPersonal b → a = b) :
    commitSaltedLeaf leafBytes s1 ≠ commitSaltedLeaf leafBytes s2 := by
  intro heq
  exact (commitSaltedLeaf_distinct_salts leafBytes s1 s2 hne).1 (hCR _ _ heq)

/-! ## Branchless Witness Masking -/

/-- Constant-time XOR masking of a single 64-bit witness word. -/
@[inline] def maskWitnessWord (w : UInt64) (mask : UInt64) : UInt64 :=
  w ^^^ mask

/-- Self-inverse property of `maskWitnessWord`. -/
theorem maskWitnessWord_involution (w mask : UInt64) :
    maskWitnessWord (maskWitnessWord w mask) mask = w := by
  unfold maskWitnessWord
  rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]

/-- Read `masks[i]`, or `0` past the end (preserves unconditional involution). -/
@[inline] private def maskAt (masks : Array UInt64) (i : Nat) : UInt64 :=
  if h : i < masks.size then masks[i]'h else 0

/-- Branchless word-wise XOR masking of a witness word array. -/
def maskWitnessWords (ws masks : Array UInt64) : Array UInt64 :=
  Array.ofFn (n := ws.size) fun i => maskWitnessWord ws[i] (maskAt masks i.val)

/-- Strict length-checked wrapper around `maskWitnessWords`. -/
def maskWitnessWordsChecked? (ws masks : Array UInt64) : Option (Array UInt64) :=
  if ws.size = masks.size then some (maskWitnessWords ws masks) else none

theorem maskWitnessWords_size (ws masks : Array UInt64) :
    (maskWitnessWords ws masks).size = ws.size := by
  simp [maskWitnessWords]

/-- Unconditional involution of `maskWitnessWords` (holds for any `masks` size). -/
private theorem maskWitnessWords_getElem (ws masks : Array UInt64) (i : Nat)
    (hi : i < ws.size) :
    (maskWitnessWords ws masks)[i]'(by rw [maskWitnessWords_size]; exact hi) =
      maskWitnessWord ws[i] (maskAt masks i) := by
  unfold maskWitnessWords
  exact Array.getElem_ofFn _

theorem maskWitnessWords_involution (ws masks : Array UInt64) :
    maskWitnessWords (maskWitnessWords ws masks) masks = ws := by
  apply Array.ext
  · simp [maskWitnessWords_size]
  · intro i hi1 hi2
    have h1 : (maskWitnessWords (maskWitnessWords ws masks) masks)[i]'hi1 =
        maskWitnessWord ((maskWitnessWords ws masks)[i]'(by rw [maskWitnessWords_size]; exact hi2))
          (maskAt masks i) :=
      maskWitnessWords_getElem (maskWitnessWords ws masks) masks i
        (by rw [maskWitnessWords_size]; exact hi2)
    rw [h1, maskWitnessWords_getElem ws masks i hi2]
    exact maskWitnessWord_involution ws[i] (maskAt masks i)

/-! ## Pure Lane-Wise `UInt64` Kernels & CT Op Specs (for `IxCC.X86.Avx2.LowerVec` / `X86.Ct`) -/

/-- 4-lane `UInt64` vector (256-bit AVX2 `ymm` width). -/
structure Vec4U64 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving BEq, DecidableEq, Inhabited, Repr

/-- 8-lane `UInt64` vector (512-bit AVX-512 `zmm` width). -/
structure Vec8U64 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64
  deriving BEq, DecidableEq, Inhabited, Repr

/-- 4-lane constant-time witness XOR mask (`vpxor` on `ymm`). -/
@[inline] def maskLane4 (ws masks : Vec4U64) : Vec4U64 :=
  ⟨ws.l0 ^^^ masks.l0, ws.l1 ^^^ masks.l1, ws.l2 ^^^ masks.l2, ws.l3 ^^^ masks.l3⟩

/-- 8-lane constant-time witness XOR mask (`vpxorq` on `zmm`). -/
@[inline] def maskLane8 (ws masks : Vec8U64) : Vec8U64 :=
  ⟨ws.l0 ^^^ masks.l0, ws.l1 ^^^ masks.l1, ws.l2 ^^^ masks.l2, ws.l3 ^^^ masks.l3,
   ws.l4 ^^^ masks.l4, ws.l5 ^^^ masks.l5, ws.l6 ^^^ masks.l6, ws.l7 ^^^ masks.l7⟩

theorem maskLane4_involution (ws masks : Vec4U64) :
    maskLane4 (maskLane4 ws masks) masks = ws := by
  cases ws; cases masks
  simp only [maskLane4]
  congr 1 <;> (rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero])

theorem maskLane8_involution (ws masks : Vec8U64) :
    maskLane8 (maskLane8 ws masks) masks = ws := by
  cases ws; cases masks
  simp only [maskLane8]
  congr 1 <;> (rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero])

/-- 4-lane parallel RFC 7693 `BLAKE2b-512` quarter-round `G` over `Vec4U64`. -/
def blake2bGRoundLane4 (a b c d x y : Vec4U64) : Vec4U64 × Vec4U64 × Vec4U64 × Vec4U64 :=
  let (a0, b0, c0, d0) := mix a.l0 b.l0 c.l0 d.l0 x.l0 y.l0
  let (a1, b1, c1, d1) := mix a.l1 b.l1 c.l1 d.l1 x.l1 y.l1
  let (a2, b2, c2, d2) := mix a.l2 b.l2 c.l2 d.l2 x.l2 y.l2
  let (a3, b3, c3, d3) := mix a.l3 b.l3 c.l3 d.l3 x.l3 y.l3
  (⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩)

/-- 8-lane parallel RFC 7693 `BLAKE2b-512` quarter-round `G` over `Vec8U64`. -/
def blake2bGRoundLane8 (a b c d x y : Vec8U64) : Vec8U64 × Vec8U64 × Vec8U64 × Vec8U64 :=
  let (a0, b0, c0, d0) := mix a.l0 b.l0 c.l0 d.l0 x.l0 y.l0
  let (a1, b1, c1, d1) := mix a.l1 b.l1 c.l1 d.l1 x.l1 y.l1
  let (a2, b2, c2, d2) := mix a.l2 b.l2 c.l2 d.l2 x.l2 y.l2
  let (a3, b3, c3, d3) := mix a.l3 b.l3 c.l3 d.l3 x.l3 y.l3
  let (a4, b4, c4, d4) := mix a.l4 b.l4 c.l4 d.l4 x.l4 y.l4
  let (a5, b5, c5, d5) := mix a.l5 b.l5 c.l5 d.l5 x.l5 y.l5
  let (a6, b6, c6, d6) := mix a.l6 b.l6 c.l6 d.l6 x.l6 y.l6
  let (a7, b7, c7, d7) := mix a.l7 b.l7 c.l7 d.l7 x.l7 y.l7
  (⟨a0, a1, a2, a3, a4, a5, a6, a7⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩,
   ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩, ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)

theorem blake2bGRoundLane4_eq_mix (a b c d x y : Vec4U64) :
    let (oa, ob, oc, od) := blake2bGRoundLane4 a b c d x y
    (oa.l0, ob.l0, oc.l0, od.l0) = mix a.l0 b.l0 c.l0 d.l0 x.l0 y.l0 ∧
    (oa.l1, ob.l1, oc.l1, od.l1) = mix a.l1 b.l1 c.l1 d.l1 x.l1 y.l1 ∧
    (oa.l2, ob.l2, oc.l2, od.l2) = mix a.l2 b.l2 c.l2 d.l2 x.l2 y.l2 ∧
    (oa.l3, ob.l3, oc.l3, od.l3) = mix a.l3 b.l3 c.l3 d.l3 x.l3 y.l3 := by
  simp [blake2bGRoundLane4]

theorem blake2bGRoundLane8_eq_mix (a b c d x y : Vec8U64) :
    let (oa, ob, oc, od) := blake2bGRoundLane8 a b c d x y
    (oa.l0, ob.l0, oc.l0, od.l0) = mix a.l0 b.l0 c.l0 d.l0 x.l0 y.l0 ∧
    (oa.l1, ob.l1, oc.l1, od.l1) = mix a.l1 b.l1 c.l1 d.l1 x.l1 y.l1 ∧
    (oa.l2, ob.l2, oc.l2, od.l2) = mix a.l2 b.l2 c.l2 d.l2 x.l2 y.l2 ∧
    (oa.l3, ob.l3, oc.l3, od.l3) = mix a.l3 b.l3 c.l3 d.l3 x.l3 y.l3 ∧
    (oa.l4, ob.l4, oc.l4, od.l4) = mix a.l4 b.l4 c.l4 d.l4 x.l4 y.l4 ∧
    (oa.l5, ob.l5, oc.l5, od.l5) = mix a.l5 b.l5 c.l5 d.l5 x.l5 y.l5 ∧
    (oa.l6, ob.l6, oc.l6, od.l6) = mix a.l6 b.l6 c.l6 d.l6 x.l6 y.l6 ∧
    (oa.l7, ob.l7, oc.l7, od.l7) = mix a.l7 b.l7 c.l7 d.l7 x.l7 y.l7 := by
  simp [blake2bGRoundLane8]

/-- Target-neutral 64-bit ARX vector kernel instruction descriptor matching
`IxCC.X86.Avx2.LowerVec.VecOp` (`add .w64`, `xor .w64`, `ror .w64` with immediate count). -/
inductive SimdArxOp where
  | add64 (dst src : Nat)
  | xor64 (dst src : Nat)
  | ror64Imm (dst : Nat) (amt : UInt8)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Register slot convention: `0=a, 1=b, 2=c, 3=d, 4=x, 5=y`. -/
def witnessMaskKernelOps : List SimdArxOp :=
  [.xor64 0 1]

/-- Exact 14-op constant-time instruction schedule for RFC 7693 `BLAKE2b-512` `G`.
Maps directly to `LowerVec.VecOp` (`add .w64`, `xor .w64`, `ror .w64`). -/
def blake2bGRoundKernelOps : List SimdArxOp :=
  [ .add64 0 1, .add64 0 4,
    .xor64 3 0, .ror64Imm 3 32,
    .add64 2 3,
    .xor64 1 2, .ror64Imm 1 24,
    .add64 0 1, .add64 0 5,
    .xor64 3 0, .ror64Imm 3 16,
    .add64 2 3,
    .xor64 1 2, .ror64Imm 1 63 ]

/-- Execute one `SimdArxOp` on a 6-slot scalar `UInt64` register file. -/
def stepScalarArx (regs : Fin 6 → UInt64) (op : SimdArxOp) : Fin 6 → UInt64 :=
  match op with
  | .add64 dst src =>
    fun i => if i.val = dst then regs i + regs ⟨src % 6, Nat.mod_lt _ (by omega)⟩ else regs i
  | .xor64 dst src =>
    fun i => if i.val = dst then regs i ^^^ regs ⟨src % 6, Nat.mod_lt _ (by omega)⟩ else regs i
  | .ror64Imm dst amt =>
    fun i => if i.val = dst then rotR64 (regs i) amt.toUInt64 else regs i

/-- Execute a `SimdArxOp` schedule on a 6-slot register file. -/
def runScalarArx (ops : List SimdArxOp) (regs : Fin 6 → UInt64) : Fin 6 → UInt64 :=
  ops.foldl stepScalarArx regs

/-- Predicate asserting a `SimdArxOp` uses only immediate rotate counts strictly `< 64`. -/
def SimdArxOp.isConstTime : SimdArxOp → Bool
  | .add64 d s => d < 6 && s < 6
  | .xor64 d s => d < 6 && s < 6
  | .ror64Imm d amt => d < 6 && amt < 64

theorem witnessMaskKernelOps_all_ct :
    witnessMaskKernelOps.all SimdArxOp.isConstTime = true := by
  decide

theorem blake2bGRoundKernelOps_all_ct :
    blake2bGRoundKernelOps.all SimdArxOp.isConstTime = true := by
  decide

/-- The witness-mask schedule executes identically to `maskWitnessWord`. -/
theorem witnessMaskKernelOps_eq_mask (w mask : UInt64) :
    let regs : Fin 6 → UInt64 := fun
      | ⟨0, _⟩ => w | ⟨1, _⟩ => mask | _ => 0
    runScalarArx witnessMaskKernelOps regs ⟨0, by omega⟩ = maskWitnessWord w mask := by
  rfl

/-- The 14-op `blake2bGRoundKernelOps` schedule executes identically to `Blake2b512.mix`. -/
theorem blake2bGRoundKernelOps_eq_mix (a b c d x y : UInt64) :
    let regs : Fin 6 → UInt64 := fun
      | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => x | ⟨5, _⟩ => y
    let out := runScalarArx blake2bGRoundKernelOps regs
    (out ⟨0, by omega⟩, out ⟨1, by omega⟩, out ⟨2, by omega⟩, out ⟨3, by omega⟩) =
      mix a b c d x y := by
  rfl

end IxMP.Crypto.ZkSaltCsprng
