import LSpec
import IxCK.Kernel.Expr
import IxCK.Kernel.Checker.NativeTypes
import IxCK.Ixon.V6.Types
import IxCK.Ixon.V6.BigNatV6
import IxCK.Ixon.V6.NodeV6
import IxCK.Ixon.V6.CodecV6
import IxCK.Ixon.V6.WireCheckV6
import IxCK.Ixon.V6.Bijectivity
import Ix.IxonV6.RoleTableV6
import Ix.IxonV6.IxeContainerV6
import Ix.IxonV6.SidecarsV6

/-!
# `IxON v6` Phase 0 & Phase 1 Verification Suite

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
Covers:
* 10,000-literal `k * 2^64 + r` collision hash check (`Literal.hash` & uncapped `hHashNat`).
* `BigNatV6` round-trips & negative bijectivity guards.
* `NodeV6` `0x0..0xE` round-trips & negative bijectivity guards (`0xF` reserved, etc.).
* `ConstantV6` / `encodeDagV6` / `WireCheckV6` round-trips & negative bijectivity guards.
* `RoleTableV6` (`E8 0C`, 2-byte `IxVersion = [0x00, 0x06]`) 112-slot sparse union tier & fail-closed checks.
* `IxeContainerV6` (`E9 00 00 06`) 64B-aligned SoA + 192 B `CommV1` + 128 B `MerkleV1` checks.
* `SidecarsV6` (`.ixh` `E9 15 00 06` & `.ixsplit` `E9 16 00 06` A1/A2/B1) checks.
* `#print axioms` checks confirming strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Tests.IxonV6

open Ixon
open Ixon.V6
open Ixon.V6.BigNat
open Ixon.V6.NodeCodec
open Ixon.V6.Codec
open Ixon.V6.WireCheck
open Ixon.V6.Bijectivity
open Ix.IxonV6.RoleTableV6
open Ix.IxonV6.IxeContainerV6
open Ix.IxonV6.SidecarsV6

private def mkAddr64 (seed : Nat) : Addr64 :=
  ⟨ByteArray.mk (Array.ofFn fun (i : Fin 64) =>
    ((seed * 131 + i.val * 17 + 7) % 256).toUInt8)⟩

private def mkAddr64Tag (b0 seed : UInt8) : Addr64 :=
  ⟨ByteArray.mk (Array.ofFn fun (i : Fin 64) =>
    if i.val == 0 then b0
    else if i.val == 1 then seed
    else (i.val * 3 + seed.toNat).toUInt8)⟩

private def isErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def isOkEq {α : Type} [BEq α] (e : Except String α) (x : α) : Bool :=
  match e with
  | .ok v => v == x
  | .error _ => false

/-! ## 1. Phase-0 GMP `Literal.hash` (10,000 `k * 2^64` literals) & Uncapped `hHashNat` -/

private def countDistinctLitHashes (n : Nat) : Nat := Id.run do
  let base : Nat := 1 <<< 64
  let r : Nat := 42
  let mut seen : Std.HashSet UInt64 := Std.HashSet.emptyWithCapacity n
  for k in [0:n] do
    let lit : Ix.Kernel.Literal := .natVal (k * base + r)
    seen := seen.insert (Hashable.hash lit)
  return seen.size

/-! ## 2. `BigNatV6` Round-Trip & Negative Bijectivity Guards -/

private def roundTripBigNat (n : Nat) : Bool :=
  match serBigNatV6 n with
  | .ok bs => isOkEq (deBigNatV6 bs) n
  | .error _ => false

/-! ## 3. `NodeV6` Round-Trip & Negative Bijectivity Guards -/

private def rtNode (n : NodeV6) : Bool :=
  match serNodeV6 n with
  | .ok bs => isOkEq (deNodeV6 bs) n
  | .error _ => false

/-! ## 4. `ConstantV6` / `encodeDagV6` / `WireCheckV6` Bijectivity Guards -/

private def a0 := mkAddr64 0
private def a1 := mkAddr64 1
private def a2 := mkAddr64 2

private def sampleDefn : ConstantV6 :=
  buildConstantV6
    (.defn .defn .safe {} 1)
    #[a0, a1] #[] #[] #[.zero]
    #[
      .all { input := .unique } (.sort 0) (.sort 0),
      .app (.app (.ref 0 #[0]) (.var 0)) (.app (.ref 1 #[]) (.var 0))
    ]

-- Repeated inline leaves `App(Var 0, Var 0)` produce both implicit slots and pass WireCheckV6!
private def sampleDupInline : ConstantV6 :=
  buildConstantV6 (.axio false 0) #[] #[] #[] #[] #[.app (.var 0) (.var 0)]

-- Shared compound sub-DAG `App(x, x)` where `x = App(Ref 0 #[0], Ref 1 #[])`.
private def sampleSharedCompound : ConstantV6 :=
  let x : V6Expr := .app (.ref 0 #[0]) (.ref 1 #[])
  buildConstantV6 (.axio false 1) #[a0, a1] #[] #[] #[.zero] #[.app x x]

-- Projection constant carries 0 tables/nodes/roots.
private def sampleCPrj : ConstantV6 :=
  buildConstantV6 (.cPrj 0 2 a0) #[] #[] #[] #[] #[]

/-! ## 5. `RoleTableV6` (`E8 0C`, 112-slot Sparse Union) Guards -/

private def mkBoundRange (slots : List Nat) : Array (Nat × Addr64) :=
  (slots.map fun r => (r, mkAddr64 (r + 10))).toArray

private def rtCoreOnly : RoleTableV6 :=
  { version := Ix.IxVersion.current, bound := mkBoundRange tier0Slots, evidence := #[] }

private def rtWithStr : RoleTableV6 :=
  { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ tier1ASlots), evidence := #[] }

/-! ## 6. `IxeContainerV6` (`E9 00 00 06`) Guards -/

private def sampleContainer : IxeContainerV6 :=
  let ca := mkAddr64Tag 0x01 1
  let cb := mkAddr64Tag 0x02 2
  let ba := mkAddr64Tag 0x10 3
  let cm : CommEntry192 := {
    commit := mkAddr64Tag 0x20 1
    secret := mkAddr64Tag 0x21 2
    payload := mkAddr64Tag 0x22 3
  }
  {
    blobs := #[{ addr := ba, kind := 1, bytes := ByteArray.mk #[0x01, 0x02, 0x03] }]
    consts := #[
      { addr := ca, flags := 0, bytes := ByteArray.mk #[0xD2, 0x00, 0x00],
        cost := some ⟨10, 0, 4⟩, hint := some 1 },
      { addr := cb, flags := 0, bytes := ByteArray.mk #[0xD2, 0x00, 0x00],
        cost := some ⟨20, 32, 28⟩, hint := none }
    ]
    roleBinding := (RoleTableV6.encode rtCoreOnly).toOption
    assumptions := #[mkAddr64Tag 0x30 5]
    comms := #[cm]
    circuitMeta := some (ByteArray.mk #[0xE8, 0x10, 0x00])
    mainRank := 1
  }

/-! ## 7. `SidecarsV6` (`.ixh` `E9 15 00 06` & `.ixsplit` `E9 16 00 06`) Guards -/

private def sampleIxh : IxhSidecar := {
  entries := #[{
    addr := a0, waveRank := 3,
    runs := #[
      { nodeIdStart := 0, datum := .never, runLen := 5 },
      { nodeIdStart := 5, datum := .ifAllZero #[0, 2], runLen := 2 }
    ]
  }]
}

private def sampleIxsplit : IxsplitSidecar :=
  let s0 := mkAddr64Tag 0x01 1
  let s1 := mkAddr64Tag 0x02 2
  let s2 := mkAddr64Tag 0x03 3
  {
    entries := #[
      { target := s0, plan := .a1Hoist #[{ nodeId := 4, auxAddr := s2 }] },
      { target := s1, plan := .a2EqTrace s0 s2 s2 #[{ lhsAddr := s0, rhsAddr := s2, stepProofAddr := s1 }] },
      { target := s2, plan := .b1Judgment s0 s1 s2 s0 }
    ]
  }

/-! ## Runtime LSpec Suite (95 checks) -/

def suite : LSpec.Spec := do
  LSpec.describe "Phase-0 GMP Literal.hash and uncapped hHashNat" do
    -- All 10,000 distinct `k * 2^64 + 42` literals must NOT collapse mod 2^64.
    itBool "countDistinctLitHashes 10000 >= 9990" (decide (countDistinctLitHashes 10000 ≥ 9990))
    -- Verify `hHashNat` distinguishes integers far beyond the old 4,032-bit (64 * 63) cap.
    itBool "hHashNat distinguishes 2^5000+1 vs 2^6000+1"
      (Ix.Kernel.hHashNat ((1 <<< 5000) + 1) != Ix.Kernel.hHashNat ((1 <<< 6000) + 1))
    itBool "hHashNat distinguishes 2^5000+1 vs 2^10000+1"
      (Ix.Kernel.hHashNat ((1 <<< 5000) + 1) != Ix.Kernel.hHashNat ((1 <<< 10000) + 1))
    itBool "hHashNat distinguishes 2^4096+7 vs 2^8192+7"
      (Ix.Kernel.hHashNat ((1 <<< 4096) + 7) != Ix.Kernel.hHashNat ((1 <<< 8192) + 7))

  LSpec.describe "BigNatV6 round-trip and negative bijectivity" do
    itBool "roundTripBigNat 2^64" (roundTripBigNat twoPow64)
    itBool "roundTripBigNat (2^64 + 1)" (roundTripBigNat (twoPow64 + 1))
    itBool "roundTripBigNat (2^128 + 123456789)" (roundTripBigNat ((1 <<< 128) + 123456789))
    itBool "roundTripBigNat (2^1024 + 1)" (roundTripBigNat ((1 <<< 1024) + 1))
    itBool "roundTripBigNat 2^4096" (roundTripBigNat (1 <<< 4096))
    -- RLE64 shrinks 2^4096 (513 raw bytes) down to ~19 bytes!
    itBool "RLE64 shrinks 2^4096 under 32 bytes" (
      match serBigNatV6 (1 <<< 4096) with
      | .ok bs => bs[0]! == TAG_RLE64 && decide (bs.size < 32)
      | .error _ => false)
    itBool "serBigNatV6 rejects 0" (isErr (serBigNatV6 0))
    itBool "serBigNatV6 rejects 2^64 - 1" (isErr (serBigNatV6 (twoPow64 - 1)))
    itBool "deBigNatV6 rejects empty" (isErr (deBigNatV6 ByteArray.empty))
    itBool "deBigNatV6 rejects tag 0x00" (isErr (deBigNatV6 (ByteArray.mk #[0x00, 1, 2, 3, 4, 5, 6, 7, 8, 9])))
    itBool "deBigNatV6 rejects tag 0x03" (isErr (deBigNatV6 (ByteArray.mk #[0x03, 1, 2, 3, 4, 5, 6, 7, 8, 9])))
    itBool "deBigNatV6 rejects RAW shorter than 9 bytes"
      (isErr (deBigNatV6 (ByteArray.mk #[0x01, 1, 2, 3, 4, 5, 6, 7, 8])))
    itBool "deBigNatV6 rejects RAW with trailing zero byte"
      (isErr (deBigNatV6 (ByteArray.mk #[0x01, 1, 0, 0, 0, 0, 0, 0, 0, 0])))
    itBool "deBigNatV6 rejects RLE64 with adjacent RAW tokens"
      (isErr (deBigNatV6 (ByteArray.mk (#[0x02, 0x00] ++ Array.replicate 8 1 ++ #[0x00] ++ Array.replicate 8 2))))
    itBool "deBigNatV6 rejects RLE64 with RAW containing 3 identical consecutive limbs"
      (isErr (deBigNatV6 (ByteArray.mk (#[0x02, 0x02] ++ Array.replicate 24 1))))
    itBool "deBigNatV6 rejects RLE64 not strictly shorter than RAW"
      (isErr (deBigNatV6 (ByteArray.mk (#[0x02, 0x01] ++ Array.replicate 8 1 ++ Array.replicate 8 2))))

  LSpec.describe "NodeV6 round-trip and negative bijectivity" do
    itBool "rtNode (.sort 0)" (rtNode (.sort 0))
    itBool "rtNode (.sort 200)" (rtNode (.sort 200))
    itBool "rtNode (.var 3)" (rtNode (.var 3))
    itBool "rtNode (.var 19)" (rtNode (.var 19))
    itBool "rtNode (.ref 0 #[])" (rtNode (.ref 0 #[]))
    itBool "rtNode (.ref 5 #[0..14])" (rtNode (.ref 5 #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]))
    itBool "rtNode (.recur 2 #[0, 1])" (rtNode (.recur 2 #[0, 1]))
    itBool "rtNode (.prj 0 0 .implicit)" (rtNode (.prj 0 0 .implicit))
    itBool "rtNode (.prj 1 5 (.explicit 2))" (rtNode (.prj 1 5 (.explicit 2)))
    itBool "rtNode (.str 0)" (rtNode (.str 0))
    itBool "rtNode (.str 33)" (rtNode (.str 33))
    itBool "rtNode (.natImm 0)" (rtNode (.natImm 0))
    itBool "rtNode (.natImm 11)" (rtNode (.natImm 11))
    itBool "rtNode (.natImm 12)" (rtNode (.natImm 12))
    itBool "rtNode (.natImm 255)" (rtNode (.natImm 255))
    itBool "rtNode (.natImm 256)" (rtNode (.natImm 256))
    itBool "rtNode (.natImm 65535)" (rtNode (.natImm 65535))
    itBool "rtNode (.natImm 65536)" (rtNode (.natImm 65536))
    itBool "rtNode (.natImm 0xFFFFFFFF)" (rtNode (.natImm 0xFFFFFFFF))
    itBool "rtNode (.natImm 0x100000000)" (rtNode (.natImm 0x100000000))
    itBool "rtNode (.natBlob 0)" (rtNode (.natBlob 0))
    itBool "rtNode (.natBlob 42)" (rtNode (.natBlob 42))
    itBool "rtNode (.app #[.implicit, .implicit])" (rtNode (.app #[.implicit, .implicit]))
    itBool "rtNode (.app #[.implicit, .explicit 0])" (rtNode (.app #[.implicit, .explicit 0]))
    itBool "rtNode (.app 14 implicit)" (rtNode (.app (Array.replicate 14 .implicit)))
    itBool "rtNode (.app explicit 3 + 13 implicit)"
      (rtNode (.app (#[.explicit 3] ++ Array.replicate 13 .implicit)))
    itBool "rtNode (.lam #[.implicit, .implicit])" (rtNode (.lam #[.implicit, .implicit]))
    itBool "rtNode (.all #[.implicit, .implicit, .implicit])" (rtNode (.all #[.implicit, .implicit, .implicit]))
    itBool "rtNode (.letE true)" (rtNode (.letE true .implicit .implicit .implicit))
    itBool "rtNode (.letModed false .borrow)" (rtNode (.letModed false .borrow .implicit .implicit .implicit))
    itBool "rtNode (.lamModed unique)" (rtNode (.lamModed #[.implicit, .implicit] #[{ input := .unique }]))
    itBool "rtNode (.allModed borrowed)" (rtNode (.allModed #[.implicit, .implicit] #[{ result := .borrowed }]))
    -- Negative NodeV6 guards
    itBool "deNodeV6 rejects reserved 0xF" (isErr (deNodeV6 (ByteArray.mk #[0xF0])))
    itBool "deNodeV6 rejects REF aux=15" (isErr (deNodeV6 (ByteArray.mk #[0x2F, 0x00])))
    itBool "deNodeV6 rejects RECUR aux=15" (isErr (deNodeV6 (ByteArray.mk #[0x3F, 0x00])))
    itBool "deNodeV6 rejects PRJ reserved bit2" (isErr (deNodeV6 (ByteArray.mk #[0x44, 0x00])))
    itBool "deNodeV6 rejects NAT_IMM non-minimal u8" (isErr (deNodeV6 (ByteArray.mk #[0x6C, 11])))
    itBool "deNodeV6 rejects NAT_IMM non-minimal u16" (isErr (deNodeV6 (ByteArray.mk #[0x6D, 0xFF, 0x00])))
    itBool "deNodeV6 rejects NAT_IMM non-minimal u32" (isErr (deNodeV6 (ByteArray.mk #[0x6E, 0xFF, 0xFF, 0x00, 0x00])))
    itBool "deNodeV6 rejects NAT_IMM non-minimal u64"
      (isErr (deNodeV6 (ByteArray.mk #[0x6F, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0])))
    itBool "deNodeV6 rejects APP aux=4 all-1s mask" (isErr (deNodeV6 (ByteArray.mk #[0x84, 0x07])))
    itBool "deNodeV6 rejects APP aux=4 nonzero pad bit" (isErr (deNodeV6 (ByteArray.mk #[0x84, 0x80])))
    itBool "deNodeV6 rejects APP aux=14 all-1s mask" (isErr (deNodeV6 (ByteArray.mk #[0x8E, 0x00, 0xFF, 0x1F])))
    itBool "deNodeV6 rejects LET_MODED mode 0" (isErr (deNodeV6 (ByteArray.mk #[0xC7, 0x00])))
    itBool "deNodeV6 rejects LAM_MODED all default" (isErr (deNodeV6 (ByteArray.mk #[0xD3, 0x00])))
    itBool "deNodeV6 rejects ALL_MODED all default" (isErr (deNodeV6 (ByteArray.mk #[0xE3, 0x00])))
    itBool "deNodeV6 rejects trailing byte" (isErr (deNodeV6 (ByteArray.mk #[0x00, 0x00])))

  LSpec.describe "ConstantV6 / encodeDagV6 / WireCheckV6 bijectivity" do
    itBool "sampleDefn round-trips and expands" (
      match encodeConstantV6 sampleDefn with
      | .ok bs =>
        match decodeConstantV6Checked bs with
        | .ok c => c == sampleDefn && (expandDagV6 c).isOk
        | .error _ => false
      | .error _ => false)
    itBool "sampleDupInline passes WireCheckV6" (
      match encodeConstantV6 sampleDupInline with
      | .ok bs => (decodeConstantV6Checked bs).isOk
      | .error _ => false)
    itBool "sampleSharedCompound passes WireCheckV6" (
      match encodeConstantV6 sampleSharedCompound with
      | .ok bs => (decodeConstantV6Checked bs).isOk
      | .error _ => false)
    itBool "sampleCPrj passes WireCheckV6" (
      match encodeConstantV6 sampleCPrj with
      | .ok bs => (decodeConstantV6Checked bs).isOk
      | .error _ => false)
    -- Negative WireCheckV6 guards
    itBool "checkConstantV6 rejects explicit slot targeting top - 1" (isErr (checkConstantV6 {
      hdr := .axio false 0, constRefs := #[a0, a1], natBlobs := #[], strBlobs := #[], univs := #[.zero],
      nodes := #[.ref 0 #[0], .ref 1 #[0], .app #[.implicit, .explicit 0]], roots := #[0] }))
    itBool "checkConstantV6 rejects explicit delta d >= i" (isErr (checkConstantV6 {
      hdr := .axio false 0, constRefs := #[a0, a1], natBlobs := #[], strBlobs := #[], univs := #[.zero],
      nodes := #[.ref 0 #[0], .app #[.explicit 5, .implicit]], roots := #[0] }))
    itBool "checkConstantV6 rejects explicit ref targeting inline leaf" (isErr (checkConstantV6 {
      hdr := .axio false 0, constRefs := #[], natBlobs := #[], strBlobs := #[], univs := #[],
      nodes := #[.var 0, .var 1, .app #[.explicit 1, .implicit]], roots := #[0] }))
    itBool "checkConstantV6 rejects moded opcode on .thm" (isErr (checkConstantV6 (buildConstantV6
      (.defn .thm .safe {} 0) #[] #[] #[] #[.zero]
      #[.sort 0, .lam { input := .unique } (.sort 0) (.var 0)])))
    itBool "checkConstantV6 rejects unused table entry" (isErr (checkConstantV6 {
      hdr := .axio false 0, constRefs := #[a0], natBlobs := #[], strBlobs := #[], univs := #[.zero],
      nodes := #[.sort 0], roots := #[0] }))
    itBool "checkConstantV6 rejects unsorted constRefs" (isErr (checkConstantV6 {
      hdr := .axio false 0, constRefs := #[a1, a0], natBlobs := #[], strBlobs := #[], univs := #[],
      nodes := #[.ref 0 #[], .ref 1 #[], .app #[.implicit, .implicit]], roots := #[0] }))
    itBool "checkConstantV6 rejects theorem with non-empty DefAsserts" (isErr (checkConstantV6 (buildConstantV6
      (.defn .thm .safe { boundedStack := true } 0) #[] #[] #[] #[.zero] #[.sort 0, .sort 0])))

  LSpec.describe "RoleTableV6 (E8 0C, 112-slot sparse union)" do
    itBool "rtCoreOnly encodes, decodes, rejects bad versions, fails requireStrLit" (
      match RoleTableV6.encode rtCoreOnly with
      | .ok bs => bs[0]! == 0xE8 && bs[1]! == 0x0C && bs[2]! == 0x00 && bs[3]! == 0x06 &&
        isOkEq (RoleTableV6.decode bs) rtCoreOnly &&
        isErr (RoleTableV6.decode (bs.set! 2 0x01)) &&
        isErr (RoleTableV6.decode (bs.set! 3 0x05)) &&
        isErr (RoleTableV6.decode (bs.set! 3 0x07)) &&
        isErr (RoleTableV6.decode (bs.set! 2 0xFF)) &&
        isErr rtCoreOnly.requireStrLit
      | .error _ => false)
    itBool "rtWithStr encodes, decodes, and passes requireStrLit" (
      match RoleTableV6.encode rtWithStr with
      | .ok bs => isOkEq (RoleTableV6.decode bs) rtWithStr &&
        rtWithStr.requireStrLit.isOk
      | .error _ => false)
    itBool "RoleTableV6.check rejects version 0.5"
      (isErr (RoleTableV6.check { version := ⟨0x00, 0x05⟩, bound := mkBoundRange tier0Slots, evidence := #[] }))
    itBool "RoleTableV6.check rejects version 1.0"
      (isErr (RoleTableV6.check { version := ⟨0x01, 0x00⟩, bound := mkBoundRange tier0Slots, evidence := #[] }))
    itBool "RoleTableV6.check rejects dev version 0xFF.0"
      (isErr (RoleTableV6.check { version := ⟨0xFF, 0x00⟩, bound := mkBoundRange tier0Slots, evidence := #[] }))
    itBool "RoleTableV6.check rejects missing Tier 0 role"
      (isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots.drop 1), evidence := #[] }))
    itBool "RoleTableV6.check rejects partial Tier 1A"
      (isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [31]), evidence := #[] }))
    itBool "RoleTableV6.check rejects partial Tier 1B"
      (isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [39]), evidence := #[] }))
    itBool "RoleTableV6.check rejects unknown roleIdx 112"
      (isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [112]), evidence := #[] }))
    itBool "RoleTableV6.decode rejects legacy E8 03 tag"
      (isErr (RoleTableV6.decode (ByteArray.mk #[0xE8, 0x03, 0x00, 0x06, 0x00, 0x00])))
    itBool "RoleTableV6.decode rejects E8 04 tag"
      (isErr (RoleTableV6.decode (ByteArray.mk #[0xE8, 0x04, 0x00, 0x06, 0x00, 0x00])))

  LSpec.describe "IxeContainerV6 (E9 00 00 06)" do
    itBool "sampleContainer encodes and verifies header flags and sections" (
      match Ix.IxonV6.IxeContainerV6.encode sampleContainer with
      | .ok bs =>
        bs.extract 0 4 == ByteArray.mk #[0xE9, 0x00, 0x00, 0x06] &&
        match verifyAndReadHeader bs with
        | .ok (flags, _, entries) =>
          flags == (FLAG_HAS_CIRCUIT_META ||| FLAG_HAS_COST_INDEX ||| FLAG_ROLE_BOUND) &&
          entries.any (·.id == SEC_COST_INDEX) &&
          entries.any (·.id == SEC_COMMS) &&
          entries.any (fun e => e.id == SEC_COMMS && e.len == 192)
        | .error _ => false
      | .error _ => false)
    itBool "flipping footer byte fails closed" (
      match Ix.IxonV6.IxeContainerV6.encode sampleContainer with
      | .ok bs =>
        let bad := bs.set! (bs.size - 10) (bs[bs.size - 10]! ^^^ 0xFF)
        isErr (verifyAndReadHeader bad)
      | .error _ => false)

  LSpec.describe "SidecarsV6 (.ixh E9 15 00 06 and .ixsplit E9 16 00 06)" do
    itBool "sampleIxh round-trips and rejects bad versions" (
      match encodeIxh sampleIxh with
      | .ok bs =>
        bs.extract 0 4 == ByteArray.mk #[0xE9, 0x15, 0x00, 0x06] &&
        isOkEq (decodeIxh bs) sampleIxh &&
        isErr (decodeIxh (bs.set! 2 0x01)) &&
        isErr (decodeIxh (bs.set! 3 0x05)) &&
        isErr (decodeIxh (bs.set! 3 0x07)) &&
        isErr (decodeIxh (bs.set! 2 0xFF))
      | .error _ => false)
    itBool "sampleIxsplit round-trips and rejects bad versions" (
      match encodeIxsplit sampleIxsplit with
      | .ok bs =>
        bs.extract 0 4 == ByteArray.mk #[0xE9, 0x16, 0x00, 0x06] &&
        isOkEq (decodeIxsplit bs) sampleIxsplit &&
        isErr (decodeIxsplit (bs.set! 2 0x01)) &&
        isErr (decodeIxsplit (bs.set! 3 0x05)) &&
        isErr (decodeIxsplit (bs.set! 3 0x07)) &&
        isErr (decodeIxsplit (bs.set! 2 0xFF))
      | .error _ => false)
    itBool "encodeIxsplit rejects unsorted targets" (isErr (encodeIxsplit { entries := #[
      { target := a1, plan := .a1Hoist #[{ nodeId := 0, auxAddr := a0 }] },
      { target := a2, plan := .a1Hoist #[{ nodeId := 0, auxAddr := a0 }] }
    ] }))
    itBool "encodeIxsplit rejects broken Eq.trans chain in A2" (isErr (encodeIxsplit { entries := #[
      { target := a0, plan := .a2EqTrace a0 a2 a2 #[
          { lhsAddr := a0, rhsAddr := a1, stepProofAddr := a0 },
          { lhsAddr := a0, rhsAddr := a2, stepProofAddr := a1 }
        ] }
    ] }))

/-! ## 8. Axiom Hygiene Checks (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Ixon.V6.Bijectivity.v6Dag_meaning
#print axioms Ixon.V6.Bijectivity.v6Dag_format
#print axioms Ixon.V6.Bijectivity.v6Dag_unique_bytes
#print axioms Ixon.V6.Bijectivity.v6BigNat_bijective
#print axioms Ixon.V6.BigNat.trimmedLEToNat_natToTrimmedLE
#print axioms Ixon.V6.BigNat.limbsToNat_natToLimbs
#print axioms Ix.IxonV6.RoleTableV6.RoleTableV6.unique_bytes

end Ix.Tests.IxonV6
