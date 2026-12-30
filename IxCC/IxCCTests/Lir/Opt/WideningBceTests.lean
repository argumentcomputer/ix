import IxCC.Lir.Opt.Driver
import IxCC.Lir.Opt.TagUnswitch
import IxCC.Lir.Opt.Check
import IxCC.Lir.WellFormed
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# End-to-End Tests: Validated Load/Store Widening, Masked/Variable-Step/Fuel BCE, and `stripMine4Program` in `Lir.Opt.run`

Exercises every pass and validation rule added on top of `Lir.Opt`:
1. Little-endian byte-load widening (`w8×2 → w16`, `w8×4 → w32` with `.or` and `.add`,
   `w8×8 → w64` with permuted lanes, plus non-widening across intervening stores).
2. Little-endian byte-store widening (`w8×4 → w32` with interleaved shifts, `w8×8 → w64`,
   constant-byte packing, post-store load snapshot reuse, and combined load+store widening).
3. Masked-range BCE (`and_ult_trans` for `x &&& m < len` and `(x &&& m) >>> 1 < len`) via
   `condFromFactsEx`, `TagUnswitch.peelAndBceSpecialLoop`, `checkFuncWithPlan`, and `Lir.Opt.run`.
4. Variable-step (`isEvenStep`), decrementing (`ultSubBound`), and affine-fuel (`ultAddBound`)
   BCE via `condFromFactsEx`, `TagUnswitch.peelAndBceOneLoop` / `peelAndBceSpecialLoop`,
   `checkFuncWithPlan`, and `Lir.Opt.run`.
5. `Unroll.stripMine4Program` wired directly into `Lir.Opt.run`, checking 4-lane straight-line
   emission, `Program.wellFormed`, and bit-exact `Lir.eval` parity on boundary trip counts.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Lir.Opt.WideningBceTests

open IxCC IxCC.Lir IxCC.Lir.Opt IxCCTests.Lir

private def countLoadsOfWidth (F : Func) (w : Width) : Nat :=
  F.blocks.toList.foldl (init := 0) fun acc b =>
    b.body.toList.foldl (init := acc) fun a s =>
      match s with
      | .assign _ (.load w' .zero _) => if w' == w then a + 1 else a
      | _ => a

private def countStoresOfWidth (F : Func) (w : Width) : Nat :=
  F.blocks.toList.foldl (init := 0) fun acc b =>
    b.body.toList.foldl (init := acc) fun a s =>
      match s with
      | .store w' _ _ => if w' == w then a + 1 else a
      | _ => a

private def memWithBytes (base : Word) (bs : List UInt8) : X86.Memory :=
  let m := Region.initial 16
  bs.zipIdx.foldl (init := m) fun acc (b, i) =>
    match acc.write? .w8 (base + UInt64.ofNat i) b.toUInt64 with
    | .ok acc' => acc'
    | .error _ => acc

private def readBytes (m : X86.Memory) (base : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    match m.read? .w8 (base + UInt64.ofNat i) with
    | .ok w => w.toUInt8
    | .error _ => 0

private def memWithArrayU32 (base : Word) (vals : List UInt32) (m0 : X86.Memory := Region.initial 16) :
    X86.Memory :=
  let m1 := match m0.write? .w64 (base + 8) (UInt64.ofNat vals.length) with
    | .ok m => m | .error _ => m0
  vals.zipIdx.foldl (init := m1) fun acc (v, i) =>
    match acc.write? .w32 (base + 24 + UInt64.ofNat (i * 4)) v.toUInt64 with
    | .ok m => m | .error _ => acc

private def readArrayU32 (m : X86.Memory) (base : Word) (n : Nat) : List UInt32 :=
  (List.range n).map fun i =>
    match m.read? .w32 (base + 24 + UInt64.ofNat (i * 4)) with
    | .ok w => w.toUInt32
    | .error _ => 0

private def evalVal (p : Program) (args : List Word) (mem : X86.Memory) (fuel : Nat := 2000) :
    Option Word :=
  match Lir.eval p fuel args mem 0 with
  | .ok ([v], _) => some v
  | _ => none

private def evalMemBytes (p : Program) (args : List Word) (mem : X86.Memory)
    (base : Word) (n : Nat) (fuel : Nat := 2000) : Option (Word × List UInt8) :=
  match Lir.eval p fuel args mem 0 with
  | .ok ([v], m') => some (v, readBytes m' base n)
  | _ => none

private def evalMemU32s (p : Program) (args : List Word) (mem : X86.Memory)
    (base : Word) (n : Nat) (fuel : Nat := 4000) : Option (Word × List UInt32) :=
  match Lir.eval p fuel args mem 0 with
  | .ok ([v], m') => some (v, readArrayU32 m' base n)
  | _ => none

/-! ## 1. Validated Byte-Load Widening (`w8×2 → w16`, `w8×4 → w32`, `w8×8 → w64`) -/

/-- `w8×2 → w16` LE load widening via `.or`. -/
private def fnLoadW16 : Func :=
  { params := [0], results := 1
    blocks := #[{
      params := []
      body := #[
        .assign 1 (.load .w8 .zero { base := some (.v 0), index := none, disp := 0 }),
        .assign 2 (.load .w8 .zero { base := some (.v 0), index := none, disp := 1 }),
        .assign 3 (.bin .shl .w64 (.v 2) (.imm 8)),
        .assign 4 (.bin .or .w64 (.v 1) (.v 3))
      ]
      term := .ret [.v 4]
    }] }

private def _guard_1 (_ : Unit) : Bool :=
  let g := gvnFunc fnLoadW16
  let p : Program := { funcs := #[fnLoadW16], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithBytes Region.heap [0x34, 0x12, 0x78, 0x56]
  countLoadsOfWidth g .w16 == 1 &&
  countLoadsOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnLoadW16 g (inferFuncPlan fnLoadW16 g) &&
  q.wellFormed &&
  countLoadsOfWidth q.funcs[0]! .w16 == 1 &&
  evalVal p [Region.heap] mem == some 0x1234 &&
  evalVal q [Region.heap] mem == evalVal p [Region.heap] mem

/-- `w8×4 → w32` LE load widening via `.add` with redundant `& 0xff` masks and outer `^ k`
(verifying structural `exprEquivWide` recursion). -/
private def fnLoadW32AddXor : Func :=
  { params := [0], results := 1
    blocks := #[{
      params := []
      body := #[
        .assign 1 (.load .w8 .zero { base := some (.v 0), index := none, disp := 4 }),
        .assign 2 (.bin .and .w64 (.v 1) (.imm 0xff)),
        .assign 3 (.load .w8 .zero { base := some (.v 0), index := none, disp := 5 }),
        .assign 4 (.bin .shl .w32 (.v 3) (.imm 8)),
        .assign 5 (.load .w8 .zero { base := some (.v 0), index := none, disp := 6 }),
        .assign 6 (.bin .shl .w32 (.v 5) (.imm 16)),
        .assign 7 (.load .w8 .zero { base := some (.v 0), index := none, disp := 7 }),
        .assign 8 (.bin .shl .w32 (.v 7) (.imm 24)),
        .assign 9 (.bin .add .w32 (.v 2) (.v 4)),
        .assign 10 (.bin .add .w32 (.v 6) (.v 8)),
        .assign 11 (.bin .add .w32 (.v 9) (.v 10)),
        .assign 12 (.bin .xor .w32 (.v 11) (.imm 0xa5a5a5a5))
      ]
      term := .ret [.v 12]
    }] }

private def _guard_2 (_ : Unit) : Bool :=
  let g := gvnFunc fnLoadW32AddXor
  let p : Program := { funcs := #[fnLoadW32AddXor], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithBytes Region.heap [0, 0, 0, 0, 0x78, 0x56, 0x34, 0x12]
  countLoadsOfWidth g .w32 == 1 &&
  countLoadsOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnLoadW32AddXor g (inferFuncPlan fnLoadW32AddXor g) &&
  q.wellFormed &&
  countLoadsOfWidth q.funcs[0]! .w32 == 1 &&
  evalVal p [Region.heap] mem == some (0x12345678 ^^^ 0xa5a5a5a5) &&
  evalVal q [Region.heap] mem == evalVal p [Region.heap] mem

/-- `w8×8 → w64` LE load widening in permuted lane order using mixed `.or`/`.add`. -/
private def fnLoadW64Permuted : Func :=
  { params := [0], results := 1
    blocks := #[{
      params := []
      body := #[
        .assign 10 (.load .w8 .zero { base := some (.v 0), index := none, disp := 7 }),
        .assign 11 (.bin .shl .w64 (.v 10) (.imm 56)),
        .assign 12 (.load .w8 .zero { base := some (.v 0), index := none, disp := 0 }),
        .assign 13 (.load .w8 .zero { base := some (.v 0), index := none, disp := 3 }),
        .assign 14 (.bin .shl .w64 (.v 13) (.imm 24)),
        .assign 15 (.load .w8 .zero { base := some (.v 0), index := none, disp := 2 }),
        .assign 16 (.bin .shl .w64 (.v 15) (.imm 16)),
        .assign 17 (.load .w8 .zero { base := some (.v 0), index := none, disp := 1 }),
        .assign 18 (.bin .shl .w64 (.v 17) (.imm 8)),
        .assign 19 (.load .w8 .zero { base := some (.v 0), index := none, disp := 4 }),
        .assign 20 (.bin .shl .w64 (.v 19) (.imm 32)),
        .assign 21 (.load .w8 .zero { base := some (.v 0), index := none, disp := 5 }),
        .assign 22 (.bin .shl .w64 (.v 21) (.imm 40)),
        .assign 23 (.load .w8 .zero { base := some (.v 0), index := none, disp := 6 }),
        .assign 24 (.bin .shl .w64 (.v 23) (.imm 48)),
        .assign 30 (.bin .or .w64 (.v 12) (.v 18)),
        .assign 31 (.bin .or .w64 (.v 16) (.v 14)),
        .assign 32 (.bin .add .w64 (.v 30) (.v 31)),
        .assign 33 (.bin .or .w64 (.v 20) (.v 22)),
        .assign 34 (.bin .or .w64 (.v 24) (.v 11)),
        .assign 35 (.bin .add .w64 (.v 33) (.v 34)),
        .assign 36 (.bin .or .w64 (.v 32) (.v 35))
      ]
      term := .ret [.v 36]
    }] }

private def _guard_3 (_ : Unit) : Bool :=
  let g := gvnFunc fnLoadW64Permuted
  let p : Program := { funcs := #[fnLoadW64Permuted], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithBytes Region.heap [0xef, 0xcd, 0xab, 0x90, 0x78, 0x56, 0x34, 0x12]
  countLoadsOfWidth g .w64 == 1 &&
  countLoadsOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnLoadW64Permuted g (inferFuncPlan fnLoadW64Permuted g) &&
  q.wellFormed &&
  countLoadsOfWidth q.funcs[0]! .w64 == 1 &&
  evalVal p [Region.heap] mem == some 0x1234567890abcdef &&
  evalVal q [Region.heap] mem == evalVal p [Region.heap] mem

/-- Negative safety test: an intervening store between byte loads prevents widening across the store. -/
private def fnLoadAcrossStore : Func :=
  { params := [0, 1], results := 1
    blocks := #[{
      params := []
      body := #[
        .assign 2 (.load .w8 .zero { base := some (.v 0), index := none, disp := 0 }),
        .store .w8 { base := some (.v 1), index := none, disp := 0 } (.imm 0x99),
        .assign 3 (.load .w8 .zero { base := some (.v 0), index := none, disp := 1 }),
        .assign 4 (.bin .shl .w64 (.v 3) (.imm 8)),
        .assign 5 (.bin .or .w64 (.v 2) (.v 4))
      ]
      term := .ret [.v 5]
    }] }

private def _guard_4 (_ : Unit) : Bool :=
  let g := gvnFunc fnLoadAcrossStore
  let p : Program := { funcs := #[fnLoadAcrossStore], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithBytes Region.heap [0x11, 0x22]
  countLoadsOfWidth g .w16 == 0 &&
  evalVal q [Region.heap, Region.heap] mem == some 0x2211 &&
  evalVal q [Region.heap, Region.heap + 1] mem == some 0x9911

/-! ## 2. Validated Byte-Store Widening (`w8×4 → w32`, `w8×8 → w64`, constant pack) -/

/-- `w8×4 → w32` LE byte store with interleaved shifts + post-store load in same segment
(verifying `writesEquiv` snapshot interning). -/
private def fnStoreW32WithPostLoad : Func :=
  { params := [0, 1], results := 1
    blocks := #[{
      params := []
      body := #[
        .store .w8 { base := some (.v 0), index := none, disp := 0 } (.v 1),
        .assign 2 (.bin .shr .w64 (.v 1) (.imm 8)),
        .store .w8 { base := some (.v 0), index := none, disp := 1 } (.v 2),
        .assign 3 (.bin .shr .w64 (.v 1) (.imm 16)),
        .assign 4 (.bin .and .w64 (.v 3) (.imm 0xff)),
        .store .w8 { base := some (.v 0), index := none, disp := 2 } (.v 4),
        .assign 5 (.bin .shr .w64 (.v 1) (.imm 24)),
        .store .w8 { base := some (.v 0), index := none, disp := 3 } (.v 5),
        .assign 6 (.load .w32 .zero { base := some (.v 0), index := none, disp := 0 })
      ]
      term := .ret [.v 6]
    }] }

private def _guard_5 (_ : Unit) : Bool :=
  let g := gvnFunc fnStoreW32WithPostLoad
  let p : Program := { funcs := #[fnStoreW32WithPostLoad], main := 0 }
  let q := Lir.Opt.run p
  let mem := Region.initial 16
  countStoresOfWidth g .w32 == 1 &&
  countStoresOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnStoreW32WithPostLoad g (inferFuncPlan fnStoreW32WithPostLoad g) &&
  q.wellFormed &&
  countStoresOfWidth q.funcs[0]! .w32 == 1 &&
  evalMemBytes p [Region.heap, 0xdeadbeef] mem Region.heap 4 ==
    some (0xdeadbeef, [0xef, 0xbe, 0xad, 0xde]) &&
  evalMemBytes q [Region.heap, 0xdeadbeef] mem Region.heap 4 ==
    evalMemBytes p [Region.heap, 0xdeadbeef] mem Region.heap 4

/-- `w8×8 → w64` LE byte store sequence. -/
private def fnStoreW64 : Func :=
  { params := [0, 1], results := 1
    blocks := #[{
      params := []
      body := #[
        .store .w8 { base := some (.v 0), index := none, disp := 0 } (.v 1),
        .assign 2 (.bin .shr .w64 (.v 1) (.imm 8)),
        .store .w8 { base := some (.v 0), index := none, disp := 1 } (.v 2),
        .assign 3 (.bin .shr .w64 (.v 1) (.imm 16)),
        .store .w8 { base := some (.v 0), index := none, disp := 2 } (.v 3),
        .assign 4 (.bin .shr .w64 (.v 1) (.imm 24)),
        .store .w8 { base := some (.v 0), index := none, disp := 3 } (.v 4),
        .assign 5 (.bin .shr .w64 (.v 1) (.imm 32)),
        .store .w8 { base := some (.v 0), index := none, disp := 4 } (.v 5),
        .assign 6 (.bin .shr .w64 (.v 1) (.imm 40)),
        .store .w8 { base := some (.v 0), index := none, disp := 5 } (.v 6),
        .assign 7 (.bin .shr .w64 (.v 1) (.imm 48)),
        .store .w8 { base := some (.v 0), index := none, disp := 6 } (.v 7),
        .assign 8 (.bin .shr .w64 (.v 1) (.imm 56)),
        .store .w8 { base := some (.v 0), index := none, disp := 7 } (.v 8)
      ]
      term := .ret [.imm 0]
    }] }

private def _guard_6 (_ : Unit) : Bool :=
  let g := gvnFunc fnStoreW64
  let p : Program := { funcs := #[fnStoreW64], main := 0 }
  let q := Lir.Opt.run p
  let mem := Region.initial 16
  let val : Word := 0x0123456789abcdef
  countStoresOfWidth g .w64 == 1 &&
  countStoresOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnStoreW64 g (inferFuncPlan fnStoreW64 g) &&
  q.wellFormed &&
  countStoresOfWidth q.funcs[0]! .w64 == 1 &&
  evalMemBytes q [Region.heap, val] mem Region.heap 8 ==
    evalMemBytes p [Region.heap, val] mem Region.heap 8

/-- `w8×4 → w32` constant-byte store packing. -/
private def fnStoreW32Const : Func :=
  { params := [0], results := 1
    blocks := #[{
      params := []
      body := #[
        .store .w8 { base := some (.v 0), index := none, disp := 2 } (.imm 0x33),
        .store .w8 { base := some (.v 0), index := none, disp := 0 } (.imm 0x11),
        .store .w8 { base := some (.v 0), index := none, disp := 3 } (.imm 0x44),
        .store .w8 { base := some (.v 0), index := none, disp := 1 } (.imm 0x22)
      ]
      term := .ret [.imm 1]
    }] }

private def _guard_7 (_ : Unit) : Bool :=
  let g := gvnFunc fnStoreW32Const
  let p : Program := { funcs := #[fnStoreW32Const], main := 0 }
  let q := Lir.Opt.run p
  let mem := Region.initial 16
  countStoresOfWidth g .w32 == 1 &&
  countStoresOfWidth g .w8 == 0 &&
  checkFuncWithPlan fnStoreW32Const g (inferFuncPlan fnStoreW32Const g) &&
  q.wellFormed &&
  evalMemBytes q [Region.heap] mem Region.heap 4 == some (1, [0x11, 0x22, 0x33, 0x44])

/-- Combined byte-load widening + XOR + byte-store widening in one segment
(`w8×4 load → w32 load`, `w8×4 store → w32 store`). -/
private def fnLoadXorStoreW32 : Func :=
  { params := [0, 1], results := 1 -- src, dst
    blocks := #[{
      params := []
      body := #[
        .assign 2 (.load .w8 .zero { base := some (.v 0), index := none, disp := 0 }),
        .assign 3 (.load .w8 .zero { base := some (.v 0), index := none, disp := 1 }),
        .assign 4 (.bin .shl .w32 (.v 3) (.imm 8)),
        .assign 5 (.load .w8 .zero { base := some (.v 0), index := none, disp := 2 }),
        .assign 6 (.bin .shl .w32 (.v 5) (.imm 16)),
        .assign 7 (.load .w8 .zero { base := some (.v 0), index := none, disp := 3 }),
        .assign 8 (.bin .shl .w32 (.v 7) (.imm 24)),
        .assign 9 (.bin .or .w32 (.v 2) (.v 4)),
        .assign 10 (.bin .or .w32 (.v 6) (.v 8)),
        .assign 11 (.bin .or .w32 (.v 9) (.v 10)),
        .assign 12 (.bin .xor .w32 (.v 11) (.imm 0x0f0f0f0f)),
        .store .w8 { base := some (.v 1), index := none, disp := 0 } (.v 12),
        .assign 13 (.bin .shr .w32 (.v 12) (.imm 8)),
        .store .w8 { base := some (.v 1), index := none, disp := 1 } (.v 13),
        .assign 14 (.bin .shr .w32 (.v 12) (.imm 16)),
        .store .w8 { base := some (.v 1), index := none, disp := 2 } (.v 14),
        .assign 15 (.bin .shr .w32 (.v 12) (.imm 24)),
        .store .w8 { base := some (.v 1), index := none, disp := 3 } (.v 15)
      ]
      term := .ret [.v 12]
    }] }

private def _guard_8 (_ : Unit) : Bool :=
  let g := gvnFunc fnLoadXorStoreW32
  let p : Program := { funcs := #[fnLoadXorStoreW32], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithBytes Region.heap [0x11, 0x22, 0x33, 0x44]
  let dst := Region.heap + 16
  countLoadsOfWidth g .w32 == 1 &&
  countStoresOfWidth g .w32 == 1 &&
  countLoadsOfWidth g .w8 == 0 &&
  countStoresOfWidth g .w8 == 0 &&
  evalMemBytes p [Region.heap, dst] mem dst 4 == some (0x44332211 ^^^ 0x0f0f0f0f, [0x1e, 0x2d, 0x3c, 0x4b]) &&
  evalMemBytes q [Region.heap, dst] mem dst 4 == evalMemBytes p [Region.heap, dst] mem dst 4

/-! ## 3. Direct Checker Tests for `and_ult_trans`, `ultAddBound`, and `ultSubBound` -/

private def _guard_9 (_ : Unit) : Bool :=
  -- `and_ult_trans` (raw): `m < hi ⇒ (x &&& m) < hi`
  let f : PFact := { cond := .ult, width := .w64, lhs := .reg 1, rhs := .reg 2, result := true }
  condFromFactsEx [f] .ult .w64 (.bin .and .w64 (.reg 0) (.reg 1)) (.reg 2) == some true &&
  -- `and_ult_trans` (tagged-to-raw): `(m >>> 1) < hi ⇒ ((x &&& m) >>> 1) < hi`
  let fShr : PFact :=
    { cond := .ult, width := .w64, lhs := .bin .shr .w64 (.reg 1) (.imm 1), rhs := .reg 2, result := true }
  condFromFactsEx [fShr] .ult .w64
    (.bin .shr .w64 (.bin .and .w64 (.reg 0) (.reg 1)) (.imm 1)) (.reg 2) == some true &&
  -- `ultAddBound`: `a + b ≤ hi ∧ b > 0 ∧ a + b ≥ a ⇒ a < hi`
  let fSum : PFact :=
    { cond := .ule, width := .w64, lhs := .bin .add .w64 (.reg 0) (.reg 1), rhs := .reg 2, result := true }
  let fPos : PFact := { cond := .ugt, width := .w64, lhs := .reg 1, rhs := .imm 0, result := true }
  let fNoWrap : PFact :=
    { cond := .uge, width := .w64, lhs := .bin .add .w64 (.reg 0) (.reg 1), rhs := .reg 0, result := true }
  condFromFactsEx [fSum, fPos, fNoWrap] .ult .w64 (.reg 0) (.reg 2) == some true &&
  -- `ultSubBound`: `b ≤ a ∧ b > 0 ∧ a ≤ hi ⇒ a - b < hi`
  let fLeA : PFact := { cond := .ule, width := .w64, lhs := .reg 1, rhs := .reg 0, result := true }
  let fALeHi : PFact := { cond := .ule, width := .w64, lhs := .reg 0, rhs := .reg 2, result := true }
  condFromFactsEx [fLeA, fPos, fALeHi] .ult .w64 (.bin .sub .w64 (.reg 0) (.reg 1)) (.reg 2) == some true

/-! ## 4. Masked-Range BCE Loop (`and_ult_trans` + `TagUnswitch.peelAndBceSpecialLoop`) -/

/-- Sum `n` elements of `arr` indexed by `(i * 3) &&& mask`, checking `[arr + 8]` on every iteration. -/
private def fnMaskedLoop : Func :=
  { params := [0, 1, 2], results := 1 -- arr, n, mask
    blocks := #[
      -- b0: preheader → jump b1(i=0, acc=0)
      { params := [], body := #[], term := .jump { target := 1, args := [.imm 0, .imm 0] } },
      -- b1: loop header (i=10, acc=11): if i < n goto b2 else b4
      { params := [10, 11]
        body := #[]
        term := .br .ult .w64 (.v 10) (.v 1) { target := 2 } { target := 4 } },
      -- b2: load len=[arr+8], idx = (i*3) &&& mask, if idx < len goto b3 else b5(trap)
      { params := []
        body := #[
          .assign 12 (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 }),
          .assign 13 (.bin .mul .w64 (.v 10) (.imm 3)),
          .assign 14 (.bin .and .w64 (.v 13) (.v 2))
        ]
        term := .br .ult .w64 (.v 14) (.v 12) { target := 3 } { target := 5 } },
      -- b3: load val=[arr + idx*4 + 24], acc' = acc + val, i' = i + 1, jump b1
      { params := []
        body := #[
          .assign 15 (.load .w32 .zero { base := some (.v 0), index := some (14, .four), disp := 24 }),
          .assign 16 (.bin .add .w64 (.v 11) (.v 15)),
          .assign 17 (.bin .add .w64 (.v 10) (.imm 1))
        ]
        term := .jump { target := 1, args := [.v 17, .v 16] } },
      -- b4: exit
      { params := [], body := #[], term := .ret [.v 11] },
      -- b5: OOB trap
      { params := [], body := #[], term := .trap, cold := true }
    ] }

private def _guard_10 (_ : Unit) : Bool :=
  let g := TagUnswitch.unswitchFunc fnMaskedLoop
  let p : Program := { funcs := #[fnMaskedLoop], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithArrayU32 Region.heap [10, 20, 30, 40, 50, 60, 70, 80]
  -- Fast loop exists with 0 header loads and 0 traps!
  TagUnswitch.countFastLoopsBelow g 1 ≥ 1 &&
  checkFuncWithPlan fnMaskedLoop g (inferFuncPlan fnMaskedLoop g) &&
  q.wellFormed &&
  -- Parity on fast path (`mask = 7 < len = 8`) AND slow path (`mask = 15`, `n = 1` still in-bounds)
  evalVal p [Region.heap, 12, 7] mem == evalVal q [Region.heap, 12, 7] mem &&
  evalVal p [Region.heap, 12, 7] mem == some (10 + 40 + 70 + 20 + 50 + 80 + 30 + 60 + 10 + 40 + 70 + 20) &&
  evalVal p [Region.heap, 1, 15] mem == evalVal q [Region.heap, 1, 15] mem

/-! ## 5. Variable Even-Step Tagged Loop BCE (`isEvenStep` in `TagUnswitch.peelAndBceOneLoop`) -/

/-- Tagged fixnum loop `iv = 1, 1 + 2*s, ... < lim` (variable even step `stepR = s <<< 1`) writing
`arr[iv >>> 1] := iv` with per-iteration `[arr + 8]` bounds check. -/
private def fnVarStepTaggedLoop : Func :=
  { params := [0, 1, 2], results := 1 -- arr, lim (tagged odd), rawStep
    blocks := #[
      -- b0: compute `stepR = rawStep <<< 1`, jump b1
      { params := []
        body := #[.assign 3 (.bin .shl .w64 (.v 2) (.imm 1))]
        term := .jump { target := 1 } },
      -- b1: empty dedicated preheader → jump b2(iv=1)
      { params := [], body := #[], term := .jump { target := 2, args := [.imm 1] } },
      -- b2: header (iv=10): if iv < lim goto b3 else b5
      { params := [10]
        body := #[]
        term := .br .ult .w64 (.v 10) (.v 1) { target := 3 } { target := 5 } },
      -- b3: load len=[arr+8], rawIdx = iv >>> 1, if rawIdx < len goto b4 else b6
      { params := []
        body := #[
          .assign 11 (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 }),
          .assign 12 (.bin .shr .w64 (.v 10) (.imm 1))
        ]
        term := .br .ult .w64 (.v 12) (.v 11) { target := 4 } { target := 6 } },
      -- b4: store arr[rawIdx] := iv, iv' = iv + stepR, jump b2
      { params := []
        body := #[
          .store .w32 { base := some (.v 0), index := some (12, .four), disp := 24 } (.v 10),
          .assign 13 (.bin .add .w64 (.v 10) (.v 3))
        ]
        term := .jump { target := 2, args := [.v 13] } },
      -- b5: exit
      { params := [], body := #[], term := .ret [.imm 0] },
      -- b6: trap
      { params := [], body := #[], term := .trap, cold := true }
    ] }

private def _guard_11 (_ : Unit) : Bool :=
  let g := TagUnswitch.unswitchFunc fnVarStepTaggedLoop
  let p : Program := { funcs := #[fnVarStepTaggedLoop], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithArrayU32 Region.heap [0, 0, 0, 0, 0, 0, 0, 0]
  TagUnswitch.countFastLoopsBelow g 1 ≥ 1 &&
  checkFuncWithPlan fnVarStepTaggedLoop g (inferFuncPlan fnVarStepTaggedLoop g) &&
  q.wellFormed &&
  -- Test variable steps `s = 1, 2, 3` with `lim = 17` (`raw lim = 8`)
  evalMemU32s p [Region.heap, 17, 1] mem Region.heap 8 ==
    evalMemU32s q [Region.heap, 17, 1] mem Region.heap 8 &&
  evalMemU32s p [Region.heap, 17, 2] mem Region.heap 8 ==
    evalMemU32s q [Region.heap, 17, 2] mem Region.heap 8 &&
  evalMemU32s p [Region.heap, 17, 3] mem Region.heap 8 ==
    evalMemU32s q [Region.heap, 17, 3] mem Region.heap 8

/-! ## 6. Decrementing / Affine-Fuel Loop BCE (`ultSubBound` + `TagUnswitch.peelAndBceSpecialLoop`) -/

/-- Decrementing fuel loop: `rem` counts down from `n` to `0`, indexing `idx = n - rem`
(`rem ≤ n ∧ rem > 0 ⇒ n - rem < n ≤ len`) and summing `arr[idx]`. -/
private def fnFuelSubLoop : Func :=
  { params := [0, 1], results := 1 -- arr, n
    blocks := #[
      -- b0: preheader → jump b1(rem = n, acc = 0)
      { params := [], body := #[], term := .jump { target := 1, args := [.v 1, .imm 0] } },
      -- b1: header (rem=10, acc=11): if rem > 0 goto b2 else b5
      { params := [10, 11]
        body := #[]
        term := .br .ugt .w64 (.v 10) (.imm 0) { target := 2 } { target := 5 } },
      -- b2: if rem ≤ n goto b3 else b7
      { params := []
        body := #[]
        term := .br .ule .w64 (.v 10) (.v 1) { target := 3 } { target := 7 } },
      -- b3: idx = n - rem, load len = [arr+8], if idx < len goto b4 else b6
      { params := []
        body := #[
          .assign 12 (.bin .sub .w64 (.v 1) (.v 10)),
          .assign 13 (.load .w64 .zero { base := some (.v 0), index := none, disp := 8 })
        ]
        term := .br .ult .w64 (.v 12) (.v 13) { target := 4 } { target := 6 } },
      -- b4: acc' = acc + arr[idx], rem' = rem - 1, jump b1
      { params := []
        body := #[
          .assign 14 (.load .w32 .zero { base := some (.v 0), index := some (12, .four), disp := 24 }),
          .assign 15 (.bin .add .w64 (.v 11) (.v 14)),
          .assign 16 (.bin .sub .w64 (.v 10) (.imm 1))
        ]
        term := .jump { target := 1, args := [.v 16, .v 15] } },
      -- b5: exit (rem == 0)
      { params := [], body := #[], term := .ret [.v 11] },
      -- b6: trap
      { params := [], body := #[], term := .trap, cold := true },
      -- b7: exit (rem > n)
      { params := [], body := #[], term := .ret [.v 11], cold := true }
    ] }

private def _guard_12 (_ : Unit) : Bool :=
  let g := TagUnswitch.unswitchFunc fnFuelSubLoop
  let p : Program := { funcs := #[fnFuelSubLoop], main := 0 }
  let q := Lir.Opt.run p
  let mem := memWithArrayU32 Region.heap [3, 5, 7, 11, 13, 17]
  p.wellFormed &&
  TagUnswitch.countFastLoopsBelow g 1 ≥ 1 &&
  checkFuncWithPlan fnFuelSubLoop g (inferFuncPlan fnFuelSubLoop g) &&
  q.wellFormed &&
  evalVal p [Region.heap, 6] mem == some (3 + 5 + 7 + 11 + 13 + 17) &&
  evalVal q [Region.heap, 6] mem == evalVal p [Region.heap, 6] mem &&
  evalVal q [Region.heap, 0] mem == evalVal p [Region.heap, 0] mem

/-! ## 7. `Unroll.stripMine4Program` Wired Live Through `Lir.Opt.run` -/

/-- 2-array elementwise `u32` XOR loop (`dst[i] = src[i] ^ 0x5a5a5a5a`, raw step = 1),
testing that `Lir.Opt.run` directly invokes `stripMine4Program` and emits a 4-lane strip-mined
fast loop with bit-exact `Lir.eval` parity on both disjoint and overlapping buffers. -/
private def fnVecXorLoop : Func :=
  { params := [0, 1, 2], results := 1 -- dst, src, n
    blocks := #[
      -- b0: preheader → jump b1(i = 0)
      { params := [], body := #[], term := .jump { target := 1, args := [.imm 0] } },
      -- b1: header (i = 10): if i < n goto b2 else b3
      { params := [10]
        body := #[]
        term := .br .ult .w64 (.v 10) (.v 2) { target := 2 } { target := 3 } },
      -- b2: body: dst[i] := src[i] ^ 0x5a5a5a5a; i' = i + 1; jump b1
      { params := []
        body := #[
          .assign 11 (.load .w32 .zero { base := some (.v 1), index := some (10, .four), disp := 24 }),
          .assign 12 (.bin .xor .w32 (.v 11) (.imm 0x5a5a5a5a)),
          .store .w32 { base := some (.v 0), index := some (10, .four), disp := 24 } (.v 12),
          .assign 13 (.bin .add .w64 (.v 10) (.imm 1))
        ]
        term := .jump { target := 1, args := [.v 13] } },
      -- b3: exit
      { params := [], body := #[], term := .ret [.imm 0] }
    ] }

private def _guard_13 (_ : Unit) : Bool :=
  let p : Program := { funcs := #[fnVecXorLoop], main := 0 }
  let q := Lir.Opt.run p
  let qF := q.funcs[0]!
  -- Verify `Lir.Opt.run` actually emitted a 4-lane strip-mined fast loop block (≥ 4 w32 loads + ≥ 4 w32 stores)
  let has4LaneBlock := qF.blocks.toList.any fun b =>
    let ld32 := b.body.toList.countP fun | .assign _ (.load .w32 .zero _) => true | _ => false
    let st32 := b.body.toList.countP fun | .store .w32 _ _ => true | _ => false
    ld32 ≥ 4 && st32 ≥ 4
  let srcBase := Region.heap
  let dstBase := Region.heap + 256
  let srcVals : List UInt32 := (List.range 15).map fun i => UInt32.ofNat (i * 17 + 3)
  let mem0 := memWithArrayU32 srcBase srcVals (Region.initial 16)
  let mem := memWithArrayU32 dstBase (List.replicate 15 0) mem0
  p.wellFormed &&
  q.wellFormed &&
  has4LaneBlock &&
  -- Disjoint buffers across boundary trip counts `0, 1, 3, 4, 5, 7, 8, 9, 13, 15`
  ([0, 1, 3, 4, 5, 7, 8, 9, 13, 15] : List Nat).all (fun n =>
    evalMemU32s p [dstBase, srcBase, UInt64.ofNat n] mem dstBase 15 ==
    evalMemU32s q [dstBase, srcBase, UInt64.ofNat n] mem dstBase 15) &&
  -- Overlapping buffers (`dst = src + 4`) exercises guarded scalar fallback!
  evalMemU32s p [srcBase + 4, srcBase, 10] mem srcBase 12 ==
    evalMemU32s q [srcBase + 4, srcBase, 10] mem srcBase 12


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Lir.Opt.WideningBceTests"
  r.check "L103" (_guard_1 ())
  r.check "L139" (_guard_2 ())
  r.check "L184" (_guard_3 ())
  r.check "L212" (_guard_4 ())
  r.check "L243" (_guard_5 ())
  r.check "L283" (_guard_6 ())
  r.check "L311" (_guard_7 ())
  r.check "L351" (_guard_8 ())
  r.check "L366" (_guard_9 ())
  r.check "L421" (_guard_10 ())
  r.check "L472" (_guard_11 ())
  r.check "L528" (_guard_12 ())
  r.check "L568" (_guard_13 ())
  r.finish

end IxCCTests.Lir.Opt.WideningBceTests
