import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.AggregatePure
import IxCCAiur.Compression.WireBridge.DeployedReadU64
import IxCCAiur.Compression.CompressWrapSpec
import IxVMRefinement.Lib.Bytes

/-! # Addresses, address lists and claim contexts of `Aggregation` (`Refine.Aggregation`)

The aggregation shapes compute on 32-byte content addresses: the deployed program holds an
address as a pointer `Bytes::AddressRef = &[UInt8::U8; 32]` to a heap cell of 32 byte-valued
field elements; the mirror `AggregatePure` holds it as `StarkWire.DigestBytes`, four
little-endian words of eight bytes. This file fixes the correspondence:

* `addrDB a`: the mirror address of a library address `a : Aiur.Library.Bytes.Address`
  (bytes `0..7` are the first word, and so on);
* `RepAddr h d v`: `v` points in `h` to the 32 bytes of the mirror address `d`;
* `RepAddrList`, `RepOptAddr`, `RepCtx`: the deployed `Lists::List<Bytes::AddressRef>`,
  `Options::Option<Bytes::AddressRef>` and the claim context tuple
  `(spec, binding, axioms, validator)`;
* the mirror's byte readers on the bytes of a deployed stream (`readU8_ofBytes_cons`,
  `readDigest_ofBytes`). -/

set_option autoImplicit false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)

/-! ## Addresses -/

/-- The library's address type: 32 bytes. -/
abbrev Address := Aiur.Library.Bytes.Address

/-- The pointer type of a deployed `Bytes::AddressRef`. -/
abbrev addrTy : Aiur.Ty := .tuple (List.replicate 32 .field)

/-- **The mirror address of 32 bytes**: four little-endian words of eight bytes each. -/
def addrDB (a : Address) : DigestBytes :=
  { d0 := u64OfBytes a[0] a[1] a[2] a[3] a[4] a[5] a[6] a[7]
    d1 := u64OfBytes a[8] a[9] a[10] a[11] a[12] a[13] a[14] a[15]
    d2 := u64OfBytes a[16] a[17] a[18] a[19] a[20] a[21] a[22] a[23]
    d3 := u64OfBytes a[24] a[25] a[26] a[27] a[28] a[29] a[30] a[31] }

/-- 32 bytes as an address. -/
def addrOf (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22
    b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) : Address :=
  ⟨#[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], rfl⟩

/-- **A deployed address**: `v` points in `h` to the 32 bytes of the mirror address `d`. -/
def RepAddr (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  ∃ a : Address, d = addrDB a ∧ Aiur.Library.Bytes.RepAddressRef addrTy h a v

theorem repAddr_mono : HeapMono₂ RepAddr := by
  intro h₁ h₂ d v ext ⟨a, hd, ha⟩
  exact ⟨a, hd, Aiur.Library.Bytes.repAddressRef_heapMono₂ addrTy ext ha⟩

theorem RepAddr.mono {h₁ h₂ : Heap F} {d : DigestBytes} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepAddr h₁ d v) : RepAddr h₂ d v :=
  repAddr_mono ext r

/-- `addrDB` is injective: the mirror address determines the bytes. -/
theorem addrDB_inj {a b : Address} (h : addrDB a = addrDB b) : a = b := by
  simp only [addrDB, u64OfBytes, DigestBytes.mk.injEq, U64Bytes.mk.injEq] at h
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7⟩, ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩,
    ⟨e16, e17, e18, e19, e20, e21, e22, e23⟩, ⟨e24, e25, e26, e27, e28, e29, e30, e31⟩⟩ := h
  apply Vector.ext
  intro i hi
  have hu : ∀ {x y : UInt8}, x.toNat = y.toNat → x = y := fun e => UInt8.toNat_inj.mp e
  interval_cases i
  all_goals first
    | exact hu e0 | exact hu e1 | exact hu e2 | exact hu e3 | exact hu e4 | exact hu e5
    | exact hu e6 | exact hu e7 | exact hu e8 | exact hu e9 | exact hu e10 | exact hu e11
    | exact hu e12 | exact hu e13 | exact hu e14 | exact hu e15 | exact hu e16 | exact hu e17
    | exact hu e18 | exact hu e19 | exact hu e20 | exact hu e21 | exact hu e22 | exact hu e23
    | exact hu e24 | exact hu e25 | exact hu e26 | exact hu e27 | exact hu e28 | exact hu e29
    | exact hu e30 | exact hu e31

/-- Byte equality on mirror words is equality. -/
theorem u64BytesEq_eq (x y : U64Bytes) : u64BytesEq x y = if x = y then 1 else 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := x
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := y
  simp only [u64BytesEq, U64Bytes.mk.injEq, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> simp_all

/-- Byte equality on mirror addresses is equality. -/
theorem digestBytesEq_eq (x y : DigestBytes) : digestBytesEq x y = if x = y then 1 else 0 := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [digestBytesEq, u64BytesEq_eq, DigestBytes.mk.injEq]
  split_ifs <;> simp_all

theorem digestBytesEq_addrDB (a b : Address) :
    digestBytesEq (addrDB a) (addrDB b) = if a = b then 1 else 0 := by
  rw [digestBytesEq_eq]
  by_cases hab : a = b
  · subst hab; simp
  · rw [ite_eq_right_iff.mpr (fun e => absurd (addrDB_inj e) hab),
      ite_eq_right_iff.mpr (fun e => absurd e hab)]

/-! ## Lists and options of addresses -/

/-- The elements of a mirror address list. -/
def _root_.StarkWire.DigestBytesList.toL : DigestBytesList → List DigestBytes
  | .nil => []
  | .cons x xs => x :: xs.toL

/-- The mirror address list of a list. -/
def ofL : List DigestBytes → DigestBytesList
  | [] => .nil
  | x :: xs => .cons x (ofL xs)

@[simp] theorem toL_ofL (xs : List DigestBytes) : (ofL xs).toL = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ofL, DigestBytesList.toL, ih]

@[simp] theorem ofL_toL (xs : DigestBytesList) : ofL xs.toL = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [ofL, DigestBytesList.toL, ih]

/-- The enum of the deployed `Lists::List<Bytes::AddressRef>` nodes. -/
def addrNodeEnum : String := Aiur.Library.List.nodeEnumName (.ptr (.array .field 32))

/-- **A deployed `Lists::List<Bytes::AddressRef>`** holding the mirror addresses `xs`. -/
def RepAddrList (h : Heap F) (xs : DigestBytesList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList addrNodeEnum RepAddr h xs.toL ptr

theorem repAddrList_mono : HeapMono₂ RepAddrList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ addrNodeEnum repAddr_mono ext r

theorem RepAddrList.mono {h₁ h₂ : Heap F} {xs : DigestBytesList} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepAddrList h₁ xs v) : RepAddrList h₂ xs v :=
  repAddrList_mono ext r

/-- The enum of the deployed `Options::Option<Bytes::AddressRef>`. -/
def optAddrEnum : String := Aiur.Library.optionEnumName (.ptr (.array .field 32))

/-- **A deployed `Options::Option<Bytes::AddressRef>`** holding the mirror option `o`. -/
def RepOptAddr (h : Heap F) : OptAddr → SourceValue F → Prop
  | .none, v => v = .construct optAddrEnum "None" []
  | .some d, v => ∃ p, v = .construct optAddrEnum "Some" [p] ∧ RepAddr h d p

theorem RepOptAddr.mono {h₁ h₂ : Heap F} {o : OptAddr} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepOptAddr h₁ o v) : RepOptAddr h₂ o v := by
  cases o with
  | none => exact r
  | some d =>
    obtain ⟨p, rfl, hp⟩ := r
    exact ⟨p, rfl, hp.mono ext⟩

/-- **A deployed claim context** `(spec, binding, axioms, validator)`. -/
def RepCtx (h : Heap F) (c : CheckEnvCtx) (v : SourceValue F) : Prop :=
  ∃ s b o, v = .tuple [s, b, o, natV c.validator] ∧ RepAddr h c.spec s ∧ RepAddr h c.binding b ∧
    RepOptAddr h c.axioms o ∧ Canon c.validator

theorem RepCtx.mono {h₁ h₂ : Heap F} {c : CheckEnvCtx} {v : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (r : RepCtx h₁ c v) : RepCtx h₂ c v := by
  obtain ⟨s, b, o, rfl, hs, hb, ho, hc⟩ := r
  exact ⟨s, b, o, rfl, hs.mono ext, hb.mono ext, ho.mono ext, hc⟩

/-! ## The mirror's readers on stream bytes -/

theorem validBytes_ofBytes : ∀ l : List UInt8, CompressWrapSpec.ValidBytes (WireBridge.ofBytes l)
  | [] => trivial
  | b :: l => ⟨b.toNat_lt, validBytes_ofBytes l⟩

theorem toUInt8List_ofBytes : ∀ l : List UInt8,
    CompressWrapSpec.byteListToUInt8List (WireBridge.ofBytes l) = l
  | [] => rfl
  | b :: l => by
    simp [WireBridge.ofBytes, CompressWrapSpec.byteListToUInt8List, toUInt8List_ofBytes l]

/-- `readU8` on a byte followed by `rest` returns the byte and `rest`. -/
theorem readU8_ofBytes_cons (b : UInt8) (l : List UInt8) :
    readU8 (WireBridge.ofBytes (b :: l)) = { ok := 1, val := b.toNat, rest := WireBridge.ofBytes l } := by
  have hb : b.toNat < 256 := b.toNat_lt
  simp [readU8, readLeNatAux, WireBridge.ofBytes, hb]

/-- **`readDigest` on 32 bytes followed by `rest`** returns their mirror address and `rest`. -/
theorem readDigest_ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
    b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : UInt8) (rest : List UInt8) :
    readDigest (WireBridge.ofBytes (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 ::
      b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 ::
      b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest)) =
      { ok := 1
        val := addrDB (addrOf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
          b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31)
        rest := WireBridge.ofBytes rest } := by
  have e3 := WireBridge.Deployed.readU64LE_eight b24 b25 b26 b27 b28 b29 b30 b31 rest
  have e2 := WireBridge.Deployed.readU64LE_eight b16 b17 b18 b19 b20 b21 b22 b23
    (b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest)
  have e1 := WireBridge.Deployed.readU64LE_eight b8 b9 b10 b11 b12 b13 b14 b15
    (b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 ::
      b29 :: b30 :: b31 :: rest)
  have e0 := WireBridge.Deployed.readU64LE_eight b0 b1 b2 b3 b4 b5 b6 b7
    (b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: b16 :: b17 :: b18 :: b19 :: b20 ::
      b21 :: b22 :: b23 :: b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: rest)
  simp only [List.cons_append, List.nil_append] at e0 e1 e2 e3
  simp only [readDigest, e0, e1, e2, e3]
  rfl

end Refine.Aggregation
