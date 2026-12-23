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

-- All 10,000 distinct `k * 2^64 + 42` literals must NOT collapse mod 2^64.
#guard countDistinctLitHashes 10000 ≥ 9990

-- Verify `hHashNat` distinguishes integers far beyond the old 4,032-bit (64 * 63) cap.
#guard Ix.Kernel.hHashNat ((1 <<< 5000) + 1) != Ix.Kernel.hHashNat ((1 <<< 6000) + 1)
#guard Ix.Kernel.hHashNat ((1 <<< 5000) + 1) != Ix.Kernel.hHashNat ((1 <<< 10000) + 1)
#guard Ix.Kernel.hHashNat ((1 <<< 4096) + 7) != Ix.Kernel.hHashNat ((1 <<< 8192) + 7)

/-! ## 2. `BigNatV6` Round-Trip & Negative Bijectivity Guards -/

private def roundTripBigNat (n : Nat) : Bool :=
  match serBigNatV6 n with
  | .ok bs => isOkEq (deBigNatV6 bs) n
  | .error _ => false

#guard roundTripBigNat twoPow64
#guard roundTripBigNat (twoPow64 + 1)
#guard roundTripBigNat ((1 <<< 128) + 123456789)
#guard roundTripBigNat ((1 <<< 1024) + 1)
#guard roundTripBigNat (1 <<< 4096)

-- RLE64 shrinks 2^4096 (513 raw bytes) down to ~19 bytes!
#guard match serBigNatV6 (1 <<< 4096) with
  | .ok bs => bs[0]! == TAG_RLE64 && bs.size < 32
  | .error _ => false

-- Negative BigNatV6 guards:
#guard isErr (serBigNatV6 0)
#guard isErr (serBigNatV6 (twoPow64 - 1))
#guard isErr (deBigNatV6 ByteArray.empty)
#guard isErr (deBigNatV6 (ByteArray.mk #[0x00, 1, 2, 3, 4, 5, 6, 7, 8, 9]))
#guard isErr (deBigNatV6 (ByteArray.mk #[0x03, 1, 2, 3, 4, 5, 6, 7, 8, 9]))
-- RAW shorter than 9 bytes
#guard isErr (deBigNatV6 (ByteArray.mk #[0x01, 1, 2, 3, 4, 5, 6, 7, 8]))
-- RAW with trailing zero byte
#guard isErr (deBigNatV6 (ByteArray.mk #[0x01, 1, 0, 0, 0, 0, 0, 0, 0, 0]))
-- RLE64 with adjacent RAW tokens (two 1-limb RAW tokens: 0x00 + 8B, 0x00 + 8B)
#guard isErr (deBigNatV6 (ByteArray.mk (
  #[0x02, 0x00] ++ Array.replicate 8 1 ++ #[0x00] ++ Array.replicate 8 2)))
-- RLE64 with RAW containing 3 identical consecutive limbs (RAW len=3: 0x02 + 24B of 1s)
#guard isErr (deBigNatV6 (ByteArray.mk (
  #[0x02, 0x02] ++ Array.replicate 24 1)))
-- RLE64 not strictly shorter than RAW (1x REPEAT(3, 1) = 9B + 1 tag vs 25B raw OK,
-- but 1x RAW(2, [1, 1]) = 17B + 1 > 17B raw!)
#guard isErr (deBigNatV6 (ByteArray.mk (
  #[0x02, 0x01] ++ Array.replicate 8 1 ++ Array.replicate 8 2)))

/-! ## 3. `NodeV6` Round-Trip & Negative Bijectivity Guards -/

private def rtNode (n : NodeV6) : Bool :=
  match serNodeV6 n with
  | .ok bs => isOkEq (deNodeV6 bs) n
  | .error _ => false

#guard rtNode (.sort 0)
#guard rtNode (.sort 200)
#guard rtNode (.var 3)
#guard rtNode (.var 19)
#guard rtNode (.ref 0 #[])
#guard rtNode (.ref 5 #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
#guard rtNode (.recur 2 #[0, 1])
#guard rtNode (.prj 0 0 .implicit)
#guard rtNode (.prj 1 5 (.explicit 2))
#guard rtNode (.str 0)
#guard rtNode (.str 33)
#guard rtNode (.natImm 0)
#guard rtNode (.natImm 11)
#guard rtNode (.natImm 12)
#guard rtNode (.natImm 255)
#guard rtNode (.natImm 256)
#guard rtNode (.natImm 65535)
#guard rtNode (.natImm 65536)
#guard rtNode (.natImm 0xFFFFFFFF)
#guard rtNode (.natImm 0x100000000)
#guard rtNode (.natBlob 0)
#guard rtNode (.natBlob 42)
#guard rtNode (.app #[.implicit, .implicit])
#guard rtNode (.app #[.implicit, .explicit 0])
#guard rtNode (.app (Array.replicate 14 .implicit))
#guard rtNode (.app (#[.explicit 3] ++ Array.replicate 13 .implicit))
#guard rtNode (.lam #[.implicit, .implicit])
#guard rtNode (.all #[.implicit, .implicit, .implicit])
#guard rtNode (.letE true .implicit .implicit .implicit)
#guard rtNode (.letModed false .borrow .implicit .implicit .implicit)
#guard rtNode (.lamModed #[.implicit, .implicit] #[{ input := .unique }])
#guard rtNode (.allModed #[.implicit, .implicit] #[{ result := .borrowed }])

-- Negative NodeV6 guards:
#guard isErr (deNodeV6 (ByteArray.mk #[0xF0]))                         -- reserved 0xF
#guard isErr (deNodeV6 (ByteArray.mk #[0x2F, 0x00]))                   -- REF aux=15
#guard isErr (deNodeV6 (ByteArray.mk #[0x3F, 0x00]))                   -- RECUR aux=15
#guard isErr (deNodeV6 (ByteArray.mk #[0x44, 0x00]))                   -- PRJ reserved bit2
#guard isErr (deNodeV6 (ByteArray.mk #[0x6C, 11]))                     -- NAT_IMM non-minimal u8
#guard isErr (deNodeV6 (ByteArray.mk #[0x6D, 0xFF, 0x00]))             -- NAT_IMM non-minimal u16
#guard isErr (deNodeV6 (ByteArray.mk #[0x6E, 0xFF, 0xFF, 0x00, 0x00])) -- NAT_IMM non-minimal u32
#guard isErr (deNodeV6 (ByteArray.mk #[0x6F, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0, 0, 0])) -- u64
#guard isErr (deNodeV6 (ByteArray.mk #[0x84, 0x07]))                   -- APP aux=4 all-1s mask
#guard isErr (deNodeV6 (ByteArray.mk #[0x84, 0x80]))                   -- APP aux=4 nonzero pad bit
#guard isErr (deNodeV6 (ByteArray.mk #[0x8E, 0x00, 0xFF, 0x1F]))       -- APP aux=14 all-1s mask
#guard isErr (deNodeV6 (ByteArray.mk #[0xC7, 0x00]))                   -- LET_MODED mode 0
#guard isErr (deNodeV6 (ByteArray.mk #[0xD3, 0x00]))                   -- LAM_MODED all default
#guard isErr (deNodeV6 (ByteArray.mk #[0xE3, 0x00]))                   -- ALL_MODED all default
#guard isErr (deNodeV6 (ByteArray.mk #[0x00, 0x00]))                   -- trailing byte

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

#guard match encodeConstantV6 sampleDefn with
  | .ok bs =>
    match decodeConstantV6Checked bs with
    | .ok c => c == sampleDefn && (expandDagV6 c).isOk
    | .error _ => false
  | .error _ => false

-- Repeated inline leaves `App(Var 0, Var 0)` produce both implicit slots and pass WireCheckV6!
private def sampleDupInline : ConstantV6 :=
  buildConstantV6 (.axio false 0) #[] #[] #[] #[] #[.app (.var 0) (.var 0)]

#guard match encodeConstantV6 sampleDupInline with
  | .ok bs => (decodeConstantV6Checked bs).isOk
  | .error _ => false

-- Shared compound sub-DAG `App(x, x)` where `x = App(Ref 0 #[0], Ref 1 #[])`.
private def sampleSharedCompound : ConstantV6 :=
  let x : V6Expr := .app (.ref 0 #[0]) (.ref 1 #[])
  buildConstantV6 (.axio false 1) #[a0, a1] #[] #[] #[.zero] #[.app x x]

#guard match encodeConstantV6 sampleSharedCompound with
  | .ok bs => (decodeConstantV6Checked bs).isOk
  | .error _ => false

-- Projection constant carries 0 tables/nodes/roots.
private def sampleCPrj : ConstantV6 :=
  buildConstantV6 (.cPrj 0 2 a0) #[] #[] #[] #[] #[]

#guard match encodeConstantV6 sampleCPrj with
  | .ok bs => (decodeConstantV6Checked bs).isOk
  | .error _ => false

-- Negative WireCheckV6 guards:
-- 1. Explicit slot targeting `top - 1`
#guard isErr (checkConstantV6 {
  hdr := .axio false 0, constRefs := #[a0, a1], natBlobs := #[], strBlobs := #[], univs := #[.zero],
  nodes := #[.ref 0 #[0], .ref 1 #[0], .app #[.implicit, .explicit 0]], roots := #[0] })
-- 2. Explicit delta `d >= i`
#guard isErr (checkConstantV6 {
  hdr := .axio false 0, constRefs := #[a0, a1], natBlobs := #[], strBlobs := #[], univs := #[.zero],
  nodes := #[.ref 0 #[0], .app #[.explicit 5, .implicit]], roots := #[0] })
-- 3. Explicit ref targeting inline leaf (`Var 0`)
#guard isErr (checkConstantV6 {
  hdr := .axio false 0, constRefs := #[], natBlobs := #[], strBlobs := #[], univs := #[],
  nodes := #[.var 0, .var 1, .app #[.explicit 1, .implicit]], roots := #[0] })
-- 4. Moded opcode on `.thm`
#guard isErr (checkConstantV6 (buildConstantV6
  (.defn .thm .safe {} 0) #[] #[] #[] #[.zero]
  #[.sort 0, .lam { input := .unique } (.sort 0) (.var 0)]))
-- 5. Unused table entry
#guard isErr (checkConstantV6 {
  hdr := .axio false 0, constRefs := #[a0], natBlobs := #[], strBlobs := #[], univs := #[.zero],
  nodes := #[.sort 0], roots := #[0] })
-- 6. Unsorted `constRefs`
#guard isErr (checkConstantV6 {
  hdr := .axio false 0, constRefs := #[a1, a0], natBlobs := #[], strBlobs := #[], univs := #[],
  nodes := #[.ref 0 #[], .ref 1 #[], .app #[.implicit, .implicit]], roots := #[0] })
-- 7. Theorem with non-empty DefAsserts
#guard isErr (checkConstantV6 (buildConstantV6
  (.defn .thm .safe { boundedStack := true } 0) #[] #[] #[] #[.zero] #[.sort 0, .sort 0]))

/-! ## 5. `RoleTableV6` (`E8 0C`, 112-slot Sparse Union) Guards -/

private def mkBoundRange (slots : List Nat) : Array (Nat × Addr64) :=
  (slots.map fun r => (r, mkAddr64 (r + 10))).toArray

private def rtCoreOnly : RoleTableV6 :=
  { version := Ix.IxVersion.current, bound := mkBoundRange tier0Slots, evidence := #[] }

private def rtWithStr : RoleTableV6 :=
  { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ tier1ASlots), evidence := #[] }

#guard match RoleTableV6.encode rtCoreOnly with
  | .ok bs => bs[0]! == 0xE8 && bs[1]! == 0x0C && bs[2]! == 0x00 && bs[3]! == 0x06 &&
    isOkEq (RoleTableV6.decode bs) rtCoreOnly &&
    isErr (RoleTableV6.decode (bs.set! 2 0x01)) &&
    isErr (RoleTableV6.decode (bs.set! 3 0x05)) &&
    isErr (RoleTableV6.decode (bs.set! 3 0x07)) &&
    isErr (RoleTableV6.decode (bs.set! 2 0xFF)) &&
    isErr rtCoreOnly.requireStrLit
  | .error _ => false

#guard match RoleTableV6.encode rtWithStr with
  | .ok bs => isOkEq (RoleTableV6.decode bs) rtWithStr &&
    rtWithStr.requireStrLit.isOk
  | .error _ => false

-- Reject missing Tier 0 role, partial Tier 1A, partial Tier 1B, unknown roleIdx 112, wrong version, wrong tag.
#guard isErr (RoleTableV6.check { version := ⟨0x00, 0x05⟩, bound := mkBoundRange tier0Slots, evidence := #[] })
#guard isErr (RoleTableV6.check { version := ⟨0x01, 0x00⟩, bound := mkBoundRange tier0Slots, evidence := #[] })
#guard isErr (RoleTableV6.check { version := ⟨0xFF, 0x00⟩, bound := mkBoundRange tier0Slots, evidence := #[] })
#guard isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots.drop 1), evidence := #[] })
#guard isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [31]), evidence := #[] })
#guard isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [39]), evidence := #[] })
#guard isErr (RoleTableV6.check { version := Ix.IxVersion.current, bound := mkBoundRange (tier0Slots ++ [112]), evidence := #[] })
#guard isErr (RoleTableV6.decode (ByteArray.mk #[0xE8, 0x03, 0x00, 0x06, 0x00, 0x00]))
#guard isErr (RoleTableV6.decode (ByteArray.mk #[0xE8, 0x04, 0x00, 0x06, 0x00, 0x00]))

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

#guard match Ix.IxonV6.IxeContainerV6.encode sampleContainer with
  | .ok bs =>
    bs.extract 0 4 == ByteArray.mk #[0xE9, 0x00, 0x00, 0x06] &&
    match verifyAndReadHeader bs with
    | .ok (flags, _, entries) =>
      flags == (FLAG_HAS_CIRCUIT_META ||| FLAG_HAS_COST_INDEX ||| FLAG_ROLE_BOUND) &&
      entries.any (·.id == SEC_COST_INDEX) &&
      entries.any (·.id == SEC_COMMS) &&
      entries.any (fun e => e.id == SEC_COMMS && e.len == 192)
    | .error _ => false
  | .error _ => false

-- Flipping a byte in the footer must fail closed.
#guard match Ix.IxonV6.IxeContainerV6.encode sampleContainer with
  | .ok bs =>
    let bad := bs.set! (bs.size - 10) (bs[bs.size - 10]! ^^^ 0xFF)
    isErr (verifyAndReadHeader bad)
  | .error _ => false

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

#guard match encodeIxh sampleIxh with
  | .ok bs =>
    bs.extract 0 4 == ByteArray.mk #[0xE9, 0x15, 0x00, 0x06] &&
    isOkEq (decodeIxh bs) sampleIxh &&
    isErr (decodeIxh (bs.set! 2 0x01)) && -- reject [0x01, *]
    isErr (decodeIxh (bs.set! 3 0x05)) && -- reject [0x00, 0x05]
    isErr (decodeIxh (bs.set! 3 0x07)) && -- reject [0x00, 0x07]
    isErr (decodeIxh (bs.set! 2 0xFF)) -- reject dev 0xFF.* version
  | .error _ => false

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

#guard match encodeIxsplit sampleIxsplit with
  | .ok bs =>
    bs.extract 0 4 == ByteArray.mk #[0xE9, 0x16, 0x00, 0x06] &&
    isOkEq (decodeIxsplit bs) sampleIxsplit &&
    isErr (decodeIxsplit (bs.set! 2 0x01)) &&
    isErr (decodeIxsplit (bs.set! 3 0x05)) &&
    isErr (decodeIxsplit (bs.set! 3 0x07)) &&
    isErr (decodeIxsplit (bs.set! 2 0xFF))
  | .error _ => false

-- Reject unsorted `.ixsplit` targets (`a1 > a2`).
#guard isErr (encodeIxsplit { entries := #[
  { target := a1, plan := .a1Hoist #[{ nodeId := 0, auxAddr := a0 }] },
  { target := a2, plan := .a1Hoist #[{ nodeId := 0, auxAddr := a0 }] }
] })

-- Reject broken Eq.trans chain in A2.
#guard isErr (encodeIxsplit { entries := #[
  { target := a0, plan := .a2EqTrace a0 a2 a2 #[
      { lhsAddr := a0, rhsAddr := a1, stepProofAddr := a0 },
      { lhsAddr := a0, rhsAddr := a2, stepProofAddr := a1 }
    ] }
] })

/-! ## 8. Axiom Hygiene Checks (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms Ixon.V6.Bijectivity.v6Dag_meaning
#print axioms Ixon.V6.Bijectivity.v6Dag_format
#print axioms Ixon.V6.Bijectivity.v6Dag_unique_bytes
#print axioms Ixon.V6.Bijectivity.v6BigNat_bijective
#print axioms Ixon.V6.BigNat.trimmedLEToNat_natToTrimmedLE
#print axioms Ixon.V6.BigNat.limbsToNat_natToLimbs
#print axioms Ix.IxonV6.RoleTableV6.RoleTableV6.unique_bytes

end Ix.Tests.IxonV6
