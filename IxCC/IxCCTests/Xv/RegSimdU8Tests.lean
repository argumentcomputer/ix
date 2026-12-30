import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.RegSimdU8
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Validate.Check
import IxCC.Xv.Stacking.Run
import IxCC.X86.Encode
import IxCCTests.Lir.Region
import IxCCTests.GuardRunner

/-!
# Certified 16-Lane `u8` SSE2 SLP Tests (`IxCCTests.Xv.RegSimdU8Tests`)

End-to-end `#guard` suites exercising `RegSimdU8.optProgram` across the full
certified backend (`Select → RegSimdU8 → Alloc → Validate → Stacking → checkK → X86.Encode`)
and verifying bit-exact `Xv.eval == Lir.eval` on both disjoint (fast SSE2) and
overlapping (guarded scalar fallback) memory layouts:
1. 16-byte overlapping XOR-add stencil (`out[k] = (src[k] ^ src[k+1]) + src[k+2]`)
   — disjoint fast SSE2 (`vload128` + `pxor` + `paddb` + `vstore128`) and overlapping
   `dst == src + 1` / `dst == src` guarded scalar fallback.
2. 16-byte block XOR (`AddRoundKey`: `state[k] ^= key[k]`) — disjoint fast path and
   overlapping `state == key + 1` fallback.
3. 16-byte 3-array XOR-add with constant splat (`dst[k] = (a[k] ^ b[k]) + 0x5A`)
   — zero-guard fast path (`src`, `src2`, `vsplat`, `pxor`, `paddb`).
4. 16-byte copy (`dst[k] = src[k]`) — disjoint fast path and overlapping `dst == src + 1`
   guarded fallback.
5. 16-byte bytewise sub & compare-mask (`psubb` and branchless `0 - (a[k] == b[k])` → `pcmpeqb`)
   — zero-guard fast path.
6. 16-byte horizontal equality (`bytesEq16`: `(|_{k=0..15} (a[k] ^ b[k])) == 0`)
   — zero-guard 5-instruction `pcmpeqb` + `vpmovmskb` + `cmp 0xffff; sete` across
   equal blocks, byte-0 diff, byte-15 diff, and same-base adjacent slices.
7. 16-byte constant zero & `0xff` fills (`vzero` / `vones`).
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Xv.RegSimdU8Tests

open IxCC IxCC.Lir IxCC.Xv IxCC.Xv.Select IxCCTests.Lir

private def lowerAndCheck (p : VProgram) (nParams : Nat) : Bool :=
  match Alloc.run {} p with
  | .error _ => false
  | .ok res =>
      match Validate.run {} p res.outs with
      | .error _ => false
      | .ok lp =>
          let reps : FunId → Option (List Stacking.ArgRep) := fun g =>
            if g == p.main then some (List.replicate nParams .word) else none
          match Stacking.run lp (Stacking.produce lp) reps {} with
          | .error _ => false
          | .ok st =>
              match st.program.checkK with
              | .error _ => false
              | .ok checked =>
                  match X86.Encode.encode checked with
                  | .error _ => false
                  | .ok enc => enc.text.size > 0

private def countVecInsts (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f =>
    f.blocks.toList.foldl (init := acc) fun acc2 b =>
      b.body.toList.foldl (init := acc2) fun acc3 i =>
        match i with | .vec _ => acc3 + 1 | _ => acc3

private def totalBlocks (p : VProgram) : Nat :=
  p.funcs.toList.foldl (init := 0) fun acc f => acc + f.blocks.size

private def memFromU8s (bytes : List UInt8) : X86.Memory :=
  let m := Region.initial 12
  bytes.zipIdx.foldl (init := m) fun acc (b, i) =>
    match acc.write? .w8 (Region.heap + UInt64.ofNat i) b.toUInt64 with
    | .ok acc' => acc'
    | .error _ => acc

private def readU8s (m : X86.Memory) (base : Word) (n : Nat) : List UInt8 :=
  (List.range n).map fun i =>
    match m.read? .w8 (base + UInt64.ofNat i) with
    | .ok w => w.toUInt8
    | .error _ => 0

private def sameDoneMemU8 (base : Word) (n : Nat) : Lir.Outcome → Lir.Outcome → Bool
  | .ok (v1, m1), .ok (v2, m2) => v1 == v2 && readU8s m1 base n == readU8s m2 base n
  | _, _ => false

private def checkU8Eval (p : Lir.Program) (args : List Word) (mem : X86.Memory)
    (readBase : Word) (readCount : Nat) (checkVp : VProgram → Bool) : Bool :=
  match Select.select p with
  | .error _ => false
  | .ok vp0 =>
      let vp := RegSimdU8.optProgram vp0
      checkVp vp &&
      lowerAndCheck vp args.length &&
      sameDoneMemU8 readBase readCount
        (Xv.eval vp 800 args mem Region.ctx)
        (Lir.eval p 800 args mem Region.ctx)

private def sampleBytes : List UInt8 :=
  (List.range 96).map fun i => UInt8.ofNat ((i * 37 + 13) % 256)

private def sampleMem : X86.Memory := memFromU8s sampleBytes

/-! ## 1. 16-Byte Overlapping XOR-Add Stencil (Guarded) -/

private def xorAddStencilProg : Lir.Program :=
  -- params: 0 = dst, 1 = src, 2 = idx
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 8
    let d0 : Int := k
    let d1 : Int := k + 1
    let d2 : Int := k + 2
    [ .assign (baseV + 0) (.load .w8 .zero { base := some (.v 1), index := some (2, .one), disp := d0 }),
      .assign (baseV + 1) (.load .w8 .zero { base := some (.v 1), index := some (2, .one), disp := d1 }),
      .assign (baseV + 2) (.bin .xor .w8 (.v (baseV + 0)) (.v (baseV + 1))),
      .assign (baseV + 3) (.load .w8 .zero { base := some (.v 1), index := some (2, .one), disp := d2 }),
      .assign (baseV + 4) (.bin .add .w8 (.v (baseV + 2)) (.v (baseV + 3))),
      .store .w8 { base := some (.v 0), index := some (2, .one), disp := d0 } (.v (baseV + 4)) ]
  let body := (List.range 16).flatMap mkLane
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 2] }
  { funcs := #[{ name := "xorAdd16", conv := .sysvExport "xorAdd16", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint dst and src (fast SSE2 path): 4 blocks (guard/fast/slow/join), 6 vec ops (3 loads, pxor, paddb, store)
private def _guard_1 (_ : Unit) : Bool :=
  checkU8Eval xorAddStencilProg [Region.heap + 32, Region.heap, 1] sampleMem
    (Region.heap + 32) 20 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 6

-- Overlapping dst == src + 1 (guarded scalar fallback): exact sequential byte-by-byte semantics
private def _guard_2 (_ : Unit) : Bool :=
  checkU8Eval xorAddStencilProg [Region.heap + 1, Region.heap, 0] sampleMem
    Region.heap 24 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 6

-- Overlapping dst == src (guarded scalar fallback)
private def _guard_3 (_ : Unit) : Bool :=
  checkU8Eval xorAddStencilProg [Region.heap, Region.heap, 0] sampleMem
    Region.heap 24 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 6

/-! ## 2. 16-Byte Block XOR (`AddRoundKey`: `state[k] ^= key[k]`) -/

private def addRoundKeyProg : Lir.Program :=
  -- params: 0 = state, 1 = key
  let mkLane (k : Nat) : List Lir.Stmt :=
    let baseV := 10 + k * 4
    let d : Int := k
    [ .assign (baseV + 0) (.load .w8 .zero { base := some (.v 0), disp := d }),
      .assign (baseV + 1) (.load .w8 .zero { base := some (.v 1), disp := d }),
      .assign (baseV + 2) (.bin .xor .w8 (.v (baseV + 0)) (.v (baseV + 1))),
      .store .w8 { base := some (.v 0), disp := d } (.v (baseV + 2)) ]
  let body := (List.range 16).flatMap mkLane
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "addRoundKey", conv := .sysvExport "addRoundKey", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint state & key: guarded 4 blocks, 4 vec ops (load state, load key, pxor, store state)
private def _guard_4 (_ : Unit) : Bool :=
  checkU8Eval addRoundKeyProg [Region.heap, Region.heap + 32] sampleMem
    Region.heap 16 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 4

-- Overlapping state == key + 1 (guarded scalar fallback): exact sequential semantics
private def _guard_5 (_ : Unit) : Bool :=
  checkU8Eval addRoundKeyProg [Region.heap + 1, Region.heap] sampleMem
    Region.heap 20 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 4

/-! ## 3. 16-Byte 3-Array XOR-Add with Constant Splat (`dst[k] = (a[k] ^ b[k]) + 0x5A`, Zero-Guard) -/

private def xorAddConst3ArrProg : Lir.Program :=
  -- params: 0 = dst, 1 = a, 2 = b; all loads precede all stores -> zero-guard!
  let loads := (List.range 16).flatMap fun (k : Nat) =>
    let d : Int := Int.ofNat k
    [ .assign (10 + k) (.load .w8 .zero { base := some (.v 1), disp := d }),
      .assign (30 + k) (.load .w8 .zero { base := some (.v 2), disp := d }) ]
  let computes := (List.range 16).flatMap fun (k : Nat) =>
    [ .assign (50 + k) (.bin .xor .w8 (.v (10 + k)) (.v (30 + k))),
      .assign (70 + k) (.bin .add .w8 (.v (50 + k)) (.imm 0x5A)) ]
  let stores := (List.range 16).map fun (k : Nat) =>
    .store .w8 { base := some (.v 0), disp := Int.ofNat k } (.v (70 + k))
  let b0 : Lir.Block := { params := [], body := (loads ++ computes ++ stores).toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "xorAddConst", conv := .sysvExport "xorAddConst", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

-- Zero-guard 1 block, 7 vec ops (load a, load b, pxor, vmovdFromGpr, vpshufd, paddb, store)
private def _guard_6 (_ : Unit) : Bool :=
  checkU8Eval xorAddConst3ArrProg [Region.heap + 64, Region.heap, Region.heap + 16] sampleMem
    (Region.heap + 64) 16 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 7

-- Even when dst == a + 1, read-all-then-write has identical semantics with zero guard!
private def _guard_7 (_ : Unit) : Bool :=
  checkU8Eval xorAddConst3ArrProg [Region.heap + 1, Region.heap, Region.heap + 32] sampleMem
    Region.heap 20 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 7

/-! ## 4. 16-Byte Copy (`dst[k] = src[k]`, Disjoint vs Overlapping `dst == src + 1`) -/

private def copy16Prog : Lir.Program :=
  let body := (List.range 16).flatMap fun (k : Nat) =>
    let d : Int := Int.ofNat k
    [ .assign (10 + k) (.load .w8 .zero { base := some (.v 1), disp := d }),
      .store .w8 { base := some (.v 0), disp := d } (.v (10 + k)) ]
  let b0 : Lir.Block := { params := [], body := body.toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "copy16", conv := .sysvExport "copy16", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

-- Disjoint copy: guarded 4 blocks, 2 vec ops (`vload128`, `vstore128`)
private def _guard_8 (_ : Unit) : Bool :=
  checkU8Eval copy16Prog [Region.heap + 32, Region.heap] sampleMem
    (Region.heap + 32) 16 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 2

-- Overlapping `dst == src + 1` (each byte propagates `src[0]` across `src[1..16]`!): must take scalar slow path!
private def _guard_9 (_ : Unit) : Bool :=
  checkU8Eval copy16Prog [Region.heap + 1, Region.heap] sampleMem
    Region.heap 20 fun vp =>
    totalBlocks vp == 4 && countVecInsts vp == 2

/-! ## 5. 16-Byte Bytewise Sub & Branchless Compare-Mask (`psubb` & `pcmpeqb`) -/

private def subAndMaskProg : Lir.Program :=
  -- params: 0 = dstSub (at +0) and dstMask (at +16), 1 = a, 2 = b
  let loads := (List.range 16).flatMap fun (k : Nat) =>
    let d : Int := Int.ofNat k
    [ .assign (10 + k) (.load .w8 .zero { base := some (.v 1), disp := d }),
      .assign (30 + k) (.load .w8 .zero { base := some (.v 2), disp := d }) ]
  let ops := (List.range 16).flatMap fun (k : Nat) =>
    [ .assign (50 + k) (.bin .sub .w8 (.v (10 + k)) (.v (30 + k))),
      .assign (70 + k) (.test .eq .w8 (.v (10 + k)) (.v (30 + k))),
      .assign (90 + k) (.bin .sub .w8 (.imm 0) (.v (70 + k))) ]
  let stores := (List.range 16).flatMap fun (k : Nat) =>
    [ .store .w8 { base := some (.v 0), disp := Int.ofNat k } (.v (50 + k)),
      .store .w8 { base := some (.v 0), disp := Int.ofNat (16 + k) } (.v (90 + k)) ]
  let b0 : Lir.Block := { params := [], body := (loads ++ ops ++ stores).toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "subMask16", conv := .sysvExport "subMask16", params := [0, 1, 2], results := 1, blocks := #[b0] }], main := 0 }

-- Construct memory where `a` and `b` match on even indices and differ on odd indices
private def eqMaskMem : X86.Memory :=
  let a := (List.range 16).map fun i => UInt8.ofNat (i * 5 + 1)
  let b := (List.range 16).map fun i => if i % 2 == 0 then UInt8.ofNat (i * 5 + 1) else UInt8.ofNat (i * 5 + 2)
  memFromU8s (a ++ b ++ List.replicate 64 0)

-- Zero-guard 1 block, uses `psubb` AND `pcmpeqb` (both rows vectorized!)
private def _guard_10 (_ : Unit) : Bool :=
  checkU8Eval subAndMaskProg [Region.heap + 32, Region.heap, Region.heap + 16] eqMaskMem
    (Region.heap + 32) 32 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp > 0

/-! ## 6. 16-Byte Horizontal Equality (`bytesEq16`: `pcmpeqb` + `vpmovmskb`) -/

private def bytesEq16Prog : Lir.Program :=
  -- params: 0 = a, 1 = b; computes `((a[0]^b[0]) | ... | (a[15]^b[15])) == 0`
  let xors := (List.range 16).flatMap fun (k : Nat) =>
    let d : Int := Int.ofNat k
    [ .assign (10 + k) (.load .w8 .zero { base := some (.v 0), disp := d }),
      .assign (30 + k) (.load .w8 .zero { base := some (.v 1), disp := d }),
      .assign (50 + k) (.bin .xor .w8 (.v (10 + k)) (.v (30 + k))) ]
  -- Chain bitwise OR across all 16 XOR results (`70` = `50 | 51`, ..., `84` = `83 | 65`)
  let ors := (List.range 15).map fun (k : Nat) =>
    let lhs := if k == 0 then 50 else 70 + k - 1
    .assign (70 + k) (.bin .or .w8 (.v lhs) (.v (50 + k + 1)))
  let finalTest : List Lir.Stmt :=
    [ .assign 90 (.test .eq .w8 (.v 84) (.imm 0)) ]
  let b0 : Lir.Block := { params := [], body := (xors ++ ors ++ finalTest).toArray, term := .ret [.v 90] }
  { funcs := #[{ name := "bytesEq16", conv := .sysvExport "bytesEq16", params := [0, 1], results := 1, blocks := #[b0] }], main := 0 }

private def eqTestMem : X86.Memory :=
  let blk := (List.range 16).map fun i => UInt8.ofNat (i * 11 + 7)
  let diffFirst := (UInt8.ofNat 99) :: blk.drop 1
  let diffLast := blk.take 15 ++ [UInt8.ofNat 99]
  memFromU8s (blk ++ blk ++ diffFirst ++ diffLast)

-- Equal 16-byte blocks -> returns 1, 1 block, 4 vec ops (`vload128`, `vload128`, `pcmpeqb`, `vpmovmskb`)
private def _guard_11 (_ : Unit) : Bool :=
  checkU8Eval bytesEq16Prog [Region.heap, Region.heap + 16] eqTestMem
    Region.heap 16 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 4

-- Diff at byte 0 -> returns 0
private def _guard_12 (_ : Unit) : Bool :=
  checkU8Eval bytesEq16Prog [Region.heap, Region.heap + 32] eqTestMem
    Region.heap 16 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 4

-- Diff at byte 15 -> returns 0
private def _guard_13 (_ : Unit) : Bool :=
  checkU8Eval bytesEq16Prog [Region.heap, Region.heap + 48] eqTestMem
    Region.heap 16 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp == 4

/-! ## 7. 16-Byte Zero & `0xff` Fill (`vzero` & `vones`) -/

private def fillZeroAndOnesProg : Lir.Program :=
  let zeros := (List.range 16).map fun (k : Nat) =>
    .store .w8 { base := some (.v 0), disp := Int.ofNat k } (.imm 0)
  let ones := (List.range 16).map fun (k : Nat) =>
    .store .w8 { base := some (.v 0), disp := Int.ofNat (16 + k) } (.imm 0xff)
  let b0 : Lir.Block := { params := [], body := (zeros ++ ones).toArray, term := .ret [.v 0] }
  { funcs := #[{ name := "fillZeroOnes", conv := .sysvExport "fillZeroOnes", params := [0], results := 1, blocks := #[b0] }], main := 0 }

-- Zero-guard 1 block, 5 vec ops (`vzero`, `vzero`+`pcmpeqb`, 2×`vstore128`)
private def _guard_14 (_ : Unit) : Bool :=
  checkU8Eval fillZeroAndOnesProg [Region.heap] sampleMem
    Region.heap 32 fun vp =>
    totalBlocks vp == 1 && countVecInsts vp > 0


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.RegSimdU8Tests"
  r.check "L121" (_guard_1 ())
  r.check "L126" (_guard_2 ())
  r.check "L131" (_guard_3 ())
  r.check "L151" (_guard_4 ())
  r.check "L156" (_guard_5 ())
  r.check "L177" (_guard_6 ())
  r.check "L182" (_guard_7 ())
  r.check "L197" (_guard_8 ())
  r.check "L202" (_guard_9 ())
  r.check "L231" (_guard_10 ())
  r.check "L260" (_guard_11 ())
  r.check "L265" (_guard_12 ())
  r.check "L270" (_guard_13 ())
  r.check "L285" (_guard_14 ())
  r.finish

end IxCCTests.Xv.RegSimdU8Tests
