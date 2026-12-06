import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.SinkJump
import IxCC.Xv.Select.RegSimd

/-!
# Post-selection 16-byte SSE2 vectorization (`Xv.Select.Vec16`)

Two pure, kernel-evaluable passes on `Xv.Func VReg` that fuse contiguous
16-byte scalar instruction patterns into `Inst.vec16` instructions (lowered by
`Xv.Stacking.Emit` to baseline x86-64 SSE2 `movdqu`, `pxor`, `pand`, `por`,
`paddb`, `paddd` using scratch `xmm0`/`xmm1`), while preserving the exact
identity clock map (`optProgram_eval_eq`, `optProgram_sim : Sem.Sim Eq id`):

## Pass 1 (`optProgramLinear`): Straight-line 16-byte fusion
1. **`zero16` (immediate & register-zero)**:
   - `N` contiguous zero-immediate stores (`mov [dst + k*s], 0` for
     `(w, N) ∈ [(.w64, 2), (.w32, 4), (.w16, 8), (.w8, 16)]`).
   - `zero z` followed by `N` contiguous `mov [dst + k*s], z` stores
     (`(w, N) ∈ [(.w64, 2), (.w32, 4), (.w8, 16)]`) with dead `z`.
2. **`copy16` and binary 16-byte ops (`xor16`, `and16`, `or16`, `add8x16`,
   `add32x4`) with `move`-forwarding and deferred store-free producer matching**:
   - `N` contiguous load or load+ALU lanes (`load`, `load + alu.RM`,
     `load + load + alu.MR`, or `movzx8 + movzx8 + alu.MR .w32 + movzx8`),
   - optionally followed by a bounded store-free, call-free sequence `mid`
     that neither reads the eliminated temps nor clobbers the source/dest
     address registers or temps,
   - followed by `N` contiguous stores (`mov [dst + k*s], x` or
     `m = move x; mov [dst + k*s], m`),
   rewritten to `mid ++ [.vec16 vop dst (some src1) src2]`. All reads precede
   all writes, so arbitrary aliasing is preserved unconditionally.

## Pass 2 (`optProgramGuard`): Forward-only guarded interleaved 16-byte fusion
Matches interleaved straight-line 16-byte loops (`load_k; [alu_k]; [move_k];
store_k` for `k = 0 .. N - 1`, such as unrolled in-place XOR or copy windows).
- When every source equals `dst` syntactically, emits `.vec16` directly.
- Otherwise emits a **forward-only** (0 clock ticks, no critical edges,
  strictly monotone block renumbering) runtime non-overlap diamond checking
  `31 ≤ (dst - src) + 15` (unsigned 64-bit) for each distinct source `src ≠ dst`,
  taking the single `Inst.vec16` on the fast path and the exact original scalar
  sequence on the cold overlapping fallback path.

Dead temporary registers eliminated by fusion are checked globally with
`blockAvoids` before committing, so `Xv.Select.Proof.Vec16` needs no soundness
proof for heuristic use-counts. -/

namespace IxCC.Xv.Select.Vec16

open IxCC.Lir (VReg Label Word)
open IxCC.Xv

/-! ## Helpers -/

/-- Number of lanes of width `w` covering 16 bytes. -/
def laneCount : X86.Width → Nat
  | .w64 => 2
  | .w32 => 4
  | .w16 => 8
  | .w8 => 16

/-- Shift an addressing mode's displacement by `off` bytes, rejecting signed
32-bit overflow. -/
def shiftAmode? (a : Amode VReg) (off : Nat) : Option (Amode VReg) :=
  let d : Int := a.disp.toInt + (off : Int)
  if -2147483648 ≤ d && d ≤ 2147483647 then
    some { a with disp := Int32.ofInt d }
  else none

/-- Pairwise distinctness of a register list. -/
def distinctRegs : List VReg → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinctRegs xs

/-- Map a scalar `(width, mnemonic)` pair to its 16-byte SSE2 op. -/
def binVecOp? : X86.Width → X86.Mnemonic → Option X86.Vec16Op
  | _, .xor => some .xor16
  | _, .and => some .and16
  | _, .or => some .or16
  | .w8, .add => some .add8x16
  | .w32, .add => some .add32x4
  | _, _ => none

/-- Count uses of each virtual register across an Xv function (heuristic only;
soundness is enforced by the global `blockAvoids` check). -/
def xvCountUses (m : NatMap Nat) (xs : List VReg) : NatMap Nat :=
  xs.foldl (fun acc x => acc.insert x (acc.getD x 0 + 1)) m

def xvUseCounts (f : Func VReg) : NatMap Nat :=
  f.blocks.toList.foldl (init := {}) fun m b =>
    xvCountUses m (b.body.toList.flatMap Inst.uses ++ b.term.uses ++ b.term.edgeUses)

/-- Whether all registers in `ts` are pairwise distinct, disjoint from `live`,
and have heuristic use-count 1 in `uses`. -/
def tempsOk (uses : NatMap Nat) (live ts : List VReg) : Bool :=
  distinctRegs ts && ts.all fun t => !live.contains t && uses.getD t 0 == 1

/-- Whether two register lists are disjoint. -/
def regsDisjoint (xs ys : List VReg) : Bool :=
  xs.all fun x => !ys.contains x

/-! ## Scalar instruction matchers -/

/-- Match `mov [dst], 0` at width `w`. -/
def matchZeroStore? : Inst VReg → Option (X86.Width × Amode VReg)
  | .op { mn := .mov, w, form := .MI, src } [] [.m dst, .i 0] =>
      if src == w then some (w, dst) else none
  | _ => none

/-- Match a zero-extending load `x := [src]` at width `.w64`, `.w32`, or `.w8`. -/
def matchLoad? : Inst VReg → Option (X86.Width × VReg × Amode VReg)
  | .op { mn := .mov, w := .w64, form := .RM, src := .w64 } [x] [.m src] => some (.w64, x, src)
  | .op { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m src] => some (.w32, x, src)
  | .op { mn := .movzx, w := .w32, form := .RM, src := .w8 } [x] [.m src] => some (.w8, x, src)
  | _ => none

/-- Match `mov [dst], y` at width `.w64`, `.w32`, or `.w8`. -/
def matchStoreReg? : Inst VReg → Option (X86.Width × Amode VReg × VReg)
  | .op { mn := .mov, w, form := .MR, src } [] [.m dst, .r y] =>
      if src == w && (w == .w64 || w == .w32 || w == .w8) then some (w, dst, y) else none
  | _ => none

/-- Match `dst := a op [src]` (`alu.load` RM form) at width `.w64` or `.w32`. -/
def matchAluRM? : Inst VReg → Option (X86.Mnemonic × X86.Width × VReg × VReg × Amode VReg)
  | .op { mn, w, form := .RM, src } [dst] [.r a, .m am] =>
      if src == w && (w == .w64 || w == .w32) &&
          (mn == .xor || mn == .and || mn == .or || mn == .add) then
        some (mn, w, dst, a, am)
      else none
  | _ => none

/-- Match `dst := a op b` (`alu.rr` MR form) at width `.w64` or `.w32`. -/
def matchAluRR? : Inst VReg → Option (X86.Mnemonic × X86.Width × VReg × VReg × VReg)
  | .op { mn, w, form := .MR, src } [dst] [.r a, .r b] =>
      if src == w && (w == .w64 || w == .w32) &&
          (mn == .xor || mn == .and || mn == .or || mn == .add) then
        some (mn, w, dst, a, b)
      else none
  | _ => none

/-- Match `dst := movzx.32.8 a` (narrow byte truncation emitted by `selectAlu`). -/
def matchMovzx8R? : Inst VReg → Option (VReg × VReg)
  | .op { mn := .movzx, w := .w32, form := .RM, src := .w8 } [dst] [.r a] => some (dst, a)
  | _ => none

/-- Syntactic check that an instruction neither modifies memory nor calls:
covers moves, zeroes, loads, register/memory/immediate ALU ops, `movzx8`,
`lea`, and immediate moves. -/
def instReadOnly : Inst VReg → Bool
  | .move _ _ => true
  | .zero _ => true
  | .op { mn := .lea, w := .w64, form := .RM, src := .w64 } [_] [.m _] => true
  | .op { mn := .mov, w := .w32, form := .OI, src := .w32 } [_] [.i _] => true
  | .op { mn := .mov, w := .w64, form := .OI, src := .w64 } [_] [.i _] => true
  | .op { mn := .mov, w := .w64, form := .MI, src := .w64 } [_] [.i _] => true
  | .op { mn, w, form, src } [_] [.r _, .i _] =>
      src == w && (w == .w32 || w == .w64) && (form == .MI8 || form == .MI) &&
        (mn == .add || mn == .sub || mn == .and || mn == .or || mn == .xor)
  | i =>
      (matchLoad? i).isSome || (matchAluRM? i).isSome ||
        (matchAluRR? i).isSome || (matchMovzx8R? i).isSome

/-! ## Pass 1: Contiguous & deferred straight-line 16-byte window matchers -/

/-- Consume `rem` contiguous zero-immediate stores starting at lane index `k`
of width `w` from base `dst0`, returning the remaining instructions. -/
def takeZeroStores (w : X86.Width) (dst0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg))
  | _, 0, rest => some rest
  | k, rem + 1, i :: rest => do
      let (w', dst') ← matchZeroStore? i
      guard (w' == w)
      let expected ← shiftAmode? dst0 (k * w.bytes)
      guard (dst' == expected)
      takeZeroStores w dst0 (k + 1) rem rest
  | _, _ + 1, [] => none

/-- Consume `rem` contiguous stores of a single zeroed register `z` starting at
lane index `k` of width `w` from base `dst0`. -/
def takeZeroRegStores (w : X86.Width) (dst0 : Amode VReg) (z : VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg))
  | _, 0, rest => some rest
  | k, rem + 1, i :: rest => do
      let (w', dst', y) ← matchStoreReg? i
      guard (w' == w && y == z)
      let expected ← shiftAmode? dst0 (k * w.bytes)
      guard (dst' == expected)
      takeZeroRegStores w dst0 z (k + 1) rem rest
  | _, _ + 1, [] => none

/-- Consume `rem` contiguous loads at width `w` starting at lane index `k` from
`src0`, returning the defined registers (in lane order) and remaining instructions. -/
def takeLoads (w : X86.Width) (src0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List VReg × List (Inst VReg))
  | _, 0, rest => some ([], rest)
  | k, rem + 1, i :: rest => do
      let (w', x, src') ← matchLoad? i
      guard (w' == w)
      let expected ← shiftAmode? src0 (k * w.bytes)
      guard (src' == expected)
      let (xs, rest') ← takeLoads w src0 (k + 1) rem rest
      some (x :: xs, rest')
  | _, _ + 1, [] => none

/-- Peek the store width and base addressing mode at the head of a store sequence
(either direct `mov [dst], y` or `m = move x; mov [dst], m`). -/
def peekStoreStart? : List (Inst VReg) → Option (X86.Width × Amode VReg)
  | .move m _ :: st :: _ =>
      match matchStoreReg? st with
      | some (w, dst, y) => if y == m then some (w, dst) else none
      | none => none
  | st :: _ =>
      match matchStoreReg? st with
      | some (w, dst, _) => some (w, dst)
      | none => none
  | [] => none

/-- Consume contiguous register stores for registers `xs` at width `w` starting
at lane index `k` from `dst0`, tolerating a single `m = move x` copy before any
store. Returns `(moveTemps, remainingInsts)`. -/
def takeStores (w : X86.Width) (dst0 : Amode VReg) :
    Nat → List VReg → List (Inst VReg) → Option (List VReg × List (Inst VReg))
  | _, [], rest => some ([], rest)
  | k, x :: xs, .move m src :: st :: rest => do
      guard (src == x)
      let (w', dst', y) ← matchStoreReg? st
      guard (w' == w && y == m)
      let expected ← shiftAmode? dst0 (k * w.bytes)
      guard (dst' == expected)
      let (ms, rest') ← takeStores w dst0 (k + 1) xs rest
      some (m :: ms, rest')
  | k, x :: xs, i :: rest => do
      let (w', dst', y) ← matchStoreReg? i
      guard (w' == w && y == x)
      let expected ← shiftAmode? dst0 (k * w.bytes)
      guard (dst' == expected)
      takeStores w dst0 (k + 1) xs rest
  | _, _ :: _, [] => none

/-- Consume `rem` contiguous folded-load binary lanes (`load w a, [src1+k*s];
alu.RM mn w c, a, [src2+k*s]`) for `w ∈ {.w64, .w32}`.
Returns `(resultRegs, allTempRegs, remainingInsts)`. -/
def takeBinMemLanes (mn : X86.Mnemonic) (w : X86.Width) (src1 src2 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List VReg × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: rest => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == w)
      let exp1 ← shiftAmode? src1 (k * w.bytes)
      guard (s1 == exp1)
      let (mn', w2, c, a', s2) ← matchAluRM? i2
      guard (mn' == mn && w2 == w && a' == a)
      let exp2 ← shiftAmode? src2 (k * w.bytes)
      guard (s2 == exp2)
      let (cs, ts, rest') ← takeBinMemLanes mn w src1 src2 (k + 1) rem rest
      some (c :: cs, a :: c :: ts, rest')
  | _, _ + 1, _ => none

/-- Consume `rem` contiguous register-ALU binary lanes for `w ∈ {.w64, .w32}`
(`load w a, [src1+k*s]; load w b, [src2+k*s]; alu.MR mn w c, a, b`). -/
def takeBinRegLanesWide (mn : X86.Mnemonic) (w : X86.Width) (src1 src2 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List VReg × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: i3 :: rest => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == w)
      let exp1 ← shiftAmode? src1 (k * w.bytes)
      guard (s1 == exp1)
      let (w2, b, s2) ← matchLoad? i2
      guard (w2 == w)
      let exp2 ← shiftAmode? src2 (k * w.bytes)
      guard (s2 == exp2)
      let (mn', w3, c, a', b') ← matchAluRR? i3
      guard (mn' == mn && w3 == w && a' == a && b' == b)
      let (cs, ts, rest') ← takeBinRegLanesWide mn w src1 src2 (k + 1) rem rest
      some (c :: cs, a :: b :: c :: ts, rest')
  | _, _ + 1, _ => none

/-- Consume `rem` contiguous byte-ALU binary lanes (`movzx8 a, [src1+k];
movzx8 b, [src2+k]; alu.MR mn .w32 t, a, b; movzx8 c, t`). -/
def takeBinRegLanesByte (mn : X86.Mnemonic) (src1 src2 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List VReg × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: i3 :: i4 :: rest => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == .w8)
      let exp1 ← shiftAmode? src1 k
      guard (s1 == exp1)
      let (w2, b, s2) ← matchLoad? i2
      guard (w2 == .w8)
      let exp2 ← shiftAmode? src2 k
      guard (s2 == exp2)
      let (mn', w3, t, a', b') ← matchAluRR? i3
      guard (mn' == mn && w3 == .w32 && a' == a && b' == b)
      let (c, t') ← matchMovzx8R? i4
      guard (t' == t)
      let (cs, ts, rest') ← takeBinRegLanesByte mn src1 src2 (k + 1) rem rest
      some (c :: cs, a :: b :: t :: c :: ts, rest')
  | _, _ + 1, _ => none

/-- Maximum number of store-free, call-free instructions scanned between a
16-byte producer group and its matching contiguous 16-byte store group. -/
def maxDeferredMid : Nat := 64

/-- Try matching a contiguous 16-byte store group for `cs` starting at `cur`,
optionally skipping up to `fuel` store-free, call-free instructions `mid` that
neither use `ts` nor redefine `ts ++ srcRegs ++ dst0.regs`.
Returns `(mid, dst0, moveTemps, rest)`. -/
def findDeferredStores (uses : NatMap Nat) (w : X86.Width) (srcRegs cs ts : List VReg) :
    Nat → List (Inst VReg) → Option (List (Inst VReg) × Amode VReg × List VReg × List (Inst VReg))
  | fuel, cur =>
      let tryHere : Option (List (Inst VReg) × Amode VReg × List VReg × List (Inst VReg)) := do
        let (ws, dst0) ← peekStoreStart? cur
        guard (ws == w && !dst0.hitsProtectedCtx 16)
        let (ms, rest) ← takeStores w dst0 0 cs cur
        guard (tempsOk uses (srcRegs ++ dst0.regs) (ts ++ ms))
        some ([], dst0, ms, rest)
      match tryHere with
      | some r => some r
      | none =>
        match fuel, cur with
        | 0, _ => none
        | _, [] => none
        | fuel' + 1, m :: restCur =>
            if instReadOnly m && regsDisjoint m.uses ts && regsDisjoint m.defs (ts ++ srcRegs) then
              match findDeferredStores uses w srcRegs cs ts fuel' restCur with
              | some (mid, dst0, ms, rest) =>
                  if regsDisjoint m.uses ms && regsDisjoint m.defs (ms ++ dst0.regs) then
                    some (m :: mid, dst0, ms, rest)
                  else none
              | none => none
            else none

/-- Try matching a 16-byte immediate `zero16` window at the head of `is`. -/
def tryZero16 (is : List (Inst VReg)) : Option (List (Inst VReg) × List VReg × List (Inst VReg)) := do
  let i0 :: _ := is | none
  let (w, dst0) ← matchZeroStore? i0
  guard (!dst0.hitsProtectedCtx 16)
  let rest ← takeZeroStores w dst0 0 (laneCount w) is
  some ([.vec16 .zero16 dst0 none none], [], rest)

/-- Try matching `zero z` followed by `N` contiguous `mov [dst+k*s], z` stores. -/
def tryZeroReg16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (List (Inst VReg) × List VReg × List (Inst VReg)) := do
  let .zero z :: st0 :: rest0 := is | none
  let (w, dst0, y) ← matchStoreReg? st0
  guard (y == z && !dst0.hitsProtectedCtx 16 && !dst0.regs.contains z)
  guard (uses.getD z 0 == laneCount w)
  let rest ← takeZeroRegStores w dst0 z 0 (laneCount w) (st0 :: rest0)
  some ([.vec16 .zero16 dst0 none none], [z], rest)

/-- Try matching a 16-byte `copy16` window (adjacent or deferred across
store-free instructions, with optional `move` before stores) at the head of `is`. -/
def tryCopy16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (List (Inst VReg) × List VReg × List (Inst VReg)) := do
  let i0 :: _ := is | none
  let (w, _, src0) ← matchLoad? i0
  let (ts, afterLoads) ← takeLoads w src0 0 (laneCount w) is
  let (mid, dst0, ms, rest) ← findDeferredStores uses w src0.regs ts ts maxDeferredMid afterLoads
  some (mid ++ [.vec16 .copy16 dst0 (some src0) none], ts ++ ms, rest)

/-- Try matching a 16-byte folded-load binary window (`xor16`/`and16`/`or16`/`add32x4`)
at the head of `is`, allowing store-free intervening instructions and `move`-bridged stores. -/
def tryBinMem16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (List (Inst VReg) × List VReg × List (Inst VReg)) := do
  let i0 :: i1 :: _ := is | none
  let (w, _, src1) ← matchLoad? i0
  guard (w == .w64 || w == .w32)
  let (mn, w2, _, _, src2) ← matchAluRM? i1
  guard (w2 == w)
  let vop ← binVecOp? w mn
  let (cs, ts, afterCalc) ← takeBinMemLanes mn w src1 src2 0 (laneCount w) is
  let (mid, dst0, ms, rest) ←
    findDeferredStores uses w (src1.regs ++ src2.regs) cs ts maxDeferredMid afterCalc
  some (mid ++ [.vec16 vop dst0 (some src1) (some src2)], ts ++ ms, rest)

/-- Try matching a 16-byte register-ALU binary window (`xor16`/`and16`/`or16`/
`add8x16`/`add32x4`) at the head of `is`, allowing store-free intervening
instructions and `move`-bridged stores. -/
def tryBinReg16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (List (Inst VReg) × List VReg × List (Inst VReg)) := do
  let i0 :: i1 :: i2 :: _ := is | none
  let (w, _, src1) ← matchLoad? i0
  let (w2, _, src2) ← matchLoad? i1
  guard (w2 == w)
  let (mn, _, _, _, _) ← matchAluRR? i2
  let vop ← binVecOp? w mn
  let (cs, ts, afterCalc) ←
    if w == .w8 then
      takeBinRegLanesByte mn src1 src2 0 16 is
    else
      takeBinRegLanesWide mn w src1 src2 0 (laneCount w) is
  let (mid, dst0, ms, rest) ←
    findDeferredStores uses w (src1.regs ++ src2.regs) cs ts maxDeferredMid afterCalc
  some (mid ++ [.vec16 vop dst0 (some src1) (some src2)], ts ++ ms, rest)

/-- Try all Pass 1 straight-line 16-byte SSE2 fusion patterns at the head of `is`. -/
def matchWindow? (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (List (Inst VReg) × List VReg × List (Inst VReg)) :=
  match tryZero16 is with
  | some r => some r
  | none =>
  match tryZeroReg16 uses is with
  | some r => some r
  | none =>
  match tryCopy16 uses is with
  | some r => some r
  | none =>
  match tryBinMem16 uses is with
  | some r => some r
  | none => tryBinReg16 uses is

/-- Fuel-bounded greedy scan of a block body, returning `(rewrittenBody,
eliminatedDeadRegs)`. Structurally recursive on `fuel` for kernel evaluation. -/
def optBodyFuel (uses : NatMap Nat) : Nat → List (Inst VReg) → List (Inst VReg) × List VReg
  | 0, is => (is, [])
  | _fuel + 1, [] => ([], [])
  | fuel + 1, i :: rest =>
      match matchWindow? uses (i :: rest) with
      | some (tseg, dead, after) =>
          let (out, dead') := optBodyFuel uses fuel after
          (tseg ++ out, dead ++ dead')
      | none =>
          let (out, dead') := optBodyFuel uses fuel rest
          (i :: out, dead')

/-- Rewrite a single block body and report any eliminated temporary registers. -/
def optBlock (uses : NatMap Nat) (b : Block VReg) : Block VReg × List VReg :=
  let (body', dead) := optBodyFuel uses b.body.toList.length b.body.toList
  ({ b with body := body'.toArray }, dead)

/-- Whether a list of instructions reads none of the registers in `dead`. -/
def instsAvoid (dead : List VReg) (is : List (Inst VReg)) : Bool :=
  is.all fun i => i.uses.all fun x => !dead.contains x

/-- Whether a terminator and its edge arguments read none of the registers in `dead`. -/
def termAvoids (dead : List VReg) (t : Term VReg) : Bool :=
  (t.uses ++ t.edgeUses).all fun x => !dead.contains x

/-- Whether a block reads none of the registers in `dead` (body instructions,
terminator, and edge arguments). -/
def blockAvoids (dead : List VReg) (b : Block VReg) : Bool :=
  instsAvoid dead b.body.toList && termAvoids dead b.term

/-- Fast syntactic check: a block can only contain a 16-byte window if it has
at least 2 instructions and at least one `mov` or `movzx` memory op. -/
def hasVecCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    match b.body.toList with
    | _ :: _ :: _ =>
        b.body.toList.any fun
          | .op { mn := .mov, .. } _ _ | .op { mn := .movzx, .. } _ _ => true
          | _ => false
    | _ => false

/-- True iff `f` already contains any register-resident 128-bit `vec` instruction. -/
def funcHasVec (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b => b.body.toList.any fun | .vec _ => true | _ => false

/-- Pass 1: rewrite a function's straight-line block bodies, committing only if
no rewritten block reads any eliminated temporary register (`blockAvoids`). -/
def optFuncLinear (f : Func VReg) : Func VReg :=
  if !hasVecCandidate f || funcHasVec f then f
  else
    let uses := xvUseCounts f
    let res := f.blocks.toList.map (optBlock uses)
    let dead := res.flatMap (·.2)
    let blocks := res.map (·.1)
    if blocks.all (blockAvoids dead) then
      { f with blocks := blocks.toArray }
    else
      f

/-- Pass 1 over every function of an Xv program. -/
def optProgramLinear (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFuncLinear).toArray }

/-! ## Pass 2: Forward-only guarded interleaved 16-byte fusion -/

/-- Consume one lane store for register `x` at `(w, expected)` (optionally
preceded by `m = move x`). Returns `(consumedInsts, optMoveTemp, rest)`. -/
def takeOneStore (w : X86.Width) (expected : Amode VReg) (x : VReg) :
    List (Inst VReg) → Option (List (Inst VReg) × List VReg × List (Inst VReg))
  | .move m src :: st :: rest => do
      guard (src == x)
      let (w', dst', y) ← matchStoreReg? st
      guard (w' == w && y == m && dst' == expected)
      some ([.move m src, st], [m], rest)
  | st :: rest => do
      let (w', dst', y) ← matchStoreReg? st
      guard (w' == w && y == x && dst' == expected)
      some ([st], [], rest)
  | [] => none

/-- Consume `rem` interleaved copy lanes (`load w x, [src+k*s]; [move]; store w [dst+k*s]`).
Returns `(consumedInsts, temps, rest)`. -/
def takeInterleavedCopy (w : X86.Width) (src0 dst0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg) × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: rest1 => do
      let (w1, x, s1) ← matchLoad? i1
      guard (w1 == w)
      let expS ← shiftAmode? src0 (k * w.bytes)
      guard (s1 == expS)
      let expD ← shiftAmode? dst0 (k * w.bytes)
      let (stInsts, mTmp, rest2) ← takeOneStore w expD x rest1
      let (seg', ts', rest') ← takeInterleavedCopy w src0 dst0 (k + 1) rem rest2
      some (i1 :: stInsts ++ seg', x :: mTmp ++ ts', rest')
  | _, _ + 1, [] => none

/-- Consume `rem` interleaved folded-load binary lanes (`load; alu.RM; [move]; store`)
for `w ∈ {.w64, .w32}`. -/
def takeInterleavedBinMem (mn : X86.Mnemonic) (w : X86.Width) (src1 src2 dst0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg) × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: rest1 => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == w)
      let exp1 ← shiftAmode? src1 (k * w.bytes)
      guard (s1 == exp1)
      let (mn', w2, c, a', s2) ← matchAluRM? i2
      guard (mn' == mn && w2 == w && a' == a)
      let exp2 ← shiftAmode? src2 (k * w.bytes)
      guard (s2 == exp2)
      let expD ← shiftAmode? dst0 (k * w.bytes)
      let (stInsts, mTmp, rest2) ← takeOneStore w expD c rest1
      let (seg', ts', rest') ← takeInterleavedBinMem mn w src1 src2 dst0 (k + 1) rem rest2
      some (i1 :: i2 :: stInsts ++ seg', a :: c :: mTmp ++ ts', rest')
  | _, _ + 1, _ => none

/-- Consume `rem` interleaved register-ALU binary lanes for `w ∈ {.w64, .w32}`
(`load; load; alu.MR; [move]; store`). -/
def takeInterleavedBinRegWide (mn : X86.Mnemonic) (w : X86.Width) (src1 src2 dst0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg) × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: i3 :: rest1 => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == w)
      let exp1 ← shiftAmode? src1 (k * w.bytes)
      guard (s1 == exp1)
      let (w2, b, s2) ← matchLoad? i2
      guard (w2 == w)
      let exp2 ← shiftAmode? src2 (k * w.bytes)
      guard (s2 == exp2)
      let (mn', w3, c, a', b') ← matchAluRR? i3
      guard (mn' == mn && w3 == w && a' == a && b' == b)
      let expD ← shiftAmode? dst0 (k * w.bytes)
      let (stInsts, mTmp, rest2) ← takeOneStore w expD c rest1
      let (seg', ts', rest') ← takeInterleavedBinRegWide mn w src1 src2 dst0 (k + 1) rem rest2
      some (i1 :: i2 :: i3 :: stInsts ++ seg', a :: b :: c :: mTmp ++ ts', rest')
  | _, _ + 1, _ => none

/-- Consume `rem` interleaved byte-ALU binary lanes (`movzx8; movzx8; alu.MR .w32;
movzx8; [move]; store .w8`). -/
def takeInterleavedBinRegByte (mn : X86.Mnemonic) (src1 src2 dst0 : Amode VReg) :
    Nat → Nat → List (Inst VReg) → Option (List (Inst VReg) × List VReg × List (Inst VReg))
  | _, 0, rest => some ([], [], rest)
  | k, rem + 1, i1 :: i2 :: i3 :: i4 :: rest1 => do
      let (w1, a, s1) ← matchLoad? i1
      guard (w1 == .w8)
      let exp1 ← shiftAmode? src1 k
      guard (s1 == exp1)
      let (w2, b, s2) ← matchLoad? i2
      guard (w2 == .w8)
      let exp2 ← shiftAmode? src2 k
      guard (s2 == exp2)
      let (mn', w3, t, a', b') ← matchAluRR? i3
      guard (mn' == mn && w3 == .w32 && a' == a && b' == b)
      let (c, t') ← matchMovzx8R? i4
      guard (t' == t)
      let expD ← shiftAmode? dst0 k
      let (stInsts, mTmp, rest2) ← takeOneStore .w8 expD c rest1
      let (seg', ts', rest') ← takeInterleavedBinRegByte mn src1 src2 dst0 (k + 1) rem rest2
      some (i1 :: i2 :: i3 :: i4 :: stInsts ++ seg', a :: b :: t :: c :: mTmp ++ ts', rest')
  | _, _ + 1, _ => none

/-- A matched interleaved 16-byte window ready for forward-only guarded emission. -/
structure InterleavedHit where
  vop : X86.Vec16Op
  dst : Amode VReg
  src1 : Amode VReg
  src2 : Option (Amode VReg)
  seg : List (Inst VReg)
  dead : List VReg
  rest : List (Inst VReg)

def InterleavedHit.vecInst (h : InterleavedHit) : Inst VReg :=
  .vec16 h.vop h.dst (some h.src1) h.src2

/-- Distinct source addressing modes that differ syntactically from `h.dst` and
therefore require a runtime 16-byte non-overlap check. -/
def InterleavedHit.checkSrcs (h : InterleavedHit) : List (Amode VReg) :=
  let l1 := if h.src1 == h.dst then [] else [h.src1]
  match h.src2 with
  | none => l1
  | some s2 => if s2 == h.dst || s2 == h.src1 then l1 else l1 ++ [s2]

def tryInterleavedCopy16 (uses : NatMap Nat) (is : List (Inst VReg)) : Option InterleavedHit := do
  let i0 :: rest0 := is | none
  let (w, _, src0) ← matchLoad? i0
  let (ws, dst0) ← peekStoreStart? rest0
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  let (seg, ts, rest) ← takeInterleavedCopy w src0 dst0 0 (laneCount w) is
  guard (tempsOk uses (src0.regs ++ dst0.regs) ts)
  some { vop := .copy16, dst := dst0, src1 := src0, src2 := none, seg, dead := ts, rest }

def tryInterleavedBinMem16 (uses : NatMap Nat) (is : List (Inst VReg)) : Option InterleavedHit := do
  let i0 :: i1 :: rest0 := is | none
  let (w, _, src1) ← matchLoad? i0
  guard (w == .w64 || w == .w32)
  let (mn, w2, _, _, src2) ← matchAluRM? i1
  guard (w2 == w)
  let vop ← binVecOp? w mn
  let (ws, dst0) ← peekStoreStart? rest0
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  let (seg, ts, rest) ← takeInterleavedBinMem mn w src1 src2 dst0 0 (laneCount w) is
  guard (tempsOk uses (src1.regs ++ src2.regs ++ dst0.regs) ts)
  some { vop, dst := dst0, src1, src2 := some src2, seg, dead := ts, rest }

def tryInterleavedBinReg16 (uses : NatMap Nat) (is : List (Inst VReg)) : Option InterleavedHit := do
  let i0 :: i1 :: i2 :: rest0 := is | none
  let (w, _, src1) ← matchLoad? i0
  let (w2, _, src2) ← matchLoad? i1
  guard (w2 == w)
  let (mn, _, _, _, _) ← matchAluRR? i2
  let vop ← binVecOp? w mn
  let restForStore := if w == .w8 then rest0.drop 1 else rest0
  let (ws, dst0) ← peekStoreStart? restForStore
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  let (seg, ts, rest) ←
    if w == .w8 then
      takeInterleavedBinRegByte mn src1 src2 dst0 0 16 is
    else
      takeInterleavedBinRegWide mn w src1 src2 dst0 0 (laneCount w) is
  guard (tempsOk uses (src1.regs ++ src2.regs ++ dst0.regs) ts)
  some { vop, dst := dst0, src1, src2 := some src2, seg, dead := ts, rest }

def matchInterleaved? (uses : NatMap Nat) (is : List (Inst VReg)) : Option InterleavedHit :=
  match tryInterleavedCopy16 uses is with
  | some h => some h
  | none =>
  match tryInterleavedBinMem16 uses is with
  | some h => some h
  | none => tryInterleavedBinReg16 uses is

/-- Find the first interleaved 16-byte window in a block body, returning
`(prefixInsts, hit)`. -/
def findInterleaved (uses : NatMap Nat) : List (Inst VReg) → Option (List (Inst VReg) × InterleavedHit)
  | [] => none
  | i :: rest =>
      match matchInterleaved? uses (i :: rest) with
      | some h => some ([], h)
      | none =>
          match findInterleaved uses rest with
          | some (pfx, h) => some (i :: pfx, h)
          | none => none

/-- Maximum virtual register named anywhere in an Xv function. -/
def maxXvVReg (f : Func VReg) : VReg :=
  let blockMax (b : Block VReg) : VReg :=
    (b.params ++ b.body.toList.flatMap (fun i => i.uses ++ i.defs) ++
      b.term.uses ++ b.term.defs ++ b.term.edgeUses).foldl max 0
  f.blocks.toList.foldl (fun m b => max m (blockMax b)) (f.params.foldl max 0)

/-- Instructions computing `rOff := (dst - src) + 15` (unsigned 64-bit) using
4 fresh virtual registers. When `31 ≤ rOff`, `[dst, dst+16)` and `[src, src+16)`
are disjoint modulo `2^64`. -/
def guardInsts (dst src : Amode VReg) (rD rS rDiff rOff : VReg) : List (Inst VReg) :=
  [ .op { mn := .lea, w := .w64, form := .RM } [rD] [.m dst],
    .op { mn := .lea, w := .w64, form := .RM } [rS] [.m src],
    .op { mn := .sub, w := .w64, form := .MR } [rDiff] [.r rD, .r rS],
    .op { mn := .add, w := .w64, form := .MI8 } [rOff] [.r rDiff, .i 15] ]

/-- Terminator branching to `fast` if `31 ≤ rOff` (non-overlapping) and `slow`
otherwise. -/
def guardTerm (rOff : VReg) (fast slow : Label) : Term VReg :=
  .jcc { mn := .cmp, w := .w64, form := .MI8 } [.r rOff, .i 31] [] .unsignedGe
    { target := fast, args := [] } { target := slow, args := [] }

/-- Remap target labels of an edge. -/
def remapEdge (off : Label → Label) (e : Edge VReg) : Edge VReg :=
  { e with target := off e.target }

/-- Remap target labels of a terminator. -/
def remapTerm (off : Label → Label) : Term VReg → Term VReg
  | .jmp e => .jmp (remapEdge off e)
  | .jcc p pa d c t e => .jcc p pa d c (remapEdge off t) (remapEdge off e)
  | t => t

/-- Number of blocks produced when expanding block `b` with optional split `sp`. -/
def splitBlockCount : Option (List (Inst VReg) × InterleavedHit) → Nat
  | none => 1
  | some (_, h) =>
      match h.checkSrcs with
      | [] => 1
      | [_] => 4
      | _ => 7

/-- Compute strictly monotone starting block labels for a list of block plans. -/
def computeOffsets : List (Block VReg × Option (List (Inst VReg) × InterleavedHit)) → Nat → List Nat
  | [], _ => []
  | (_, sp) :: rest, cur => cur :: computeOffsets rest (cur + splitBlockCount sp)

/-- Emit the expanded block(s) for one original block `b` at starting label
`baseLbl`, using fresh guard registers starting at `fresh` and label map `off`. -/
def emitSplitBlocks (off : Label → Label) (b : Block VReg) (baseLbl : Label) (fresh : VReg) :
    Option (List (Inst VReg) × InterleavedHit) → List (Block VReg)
  | none =>
      [{ b with term := remapTerm off b.term }]
  | some (pfx, h) =>
      match h.checkSrcs with
      | [] =>
          [{ b with body := (pfx ++ [h.vecInst] ++ h.rest).toArray, term := remapTerm off b.term }]
      | [s] =>
          let r0 := fresh; let r1 := fresh + 1; let r2 := fresh + 2; let r3 := fresh + 3
          let head : Block VReg :=
            { params := b.params, body := (pfx ++ guardInsts h.dst s r0 r1 r2 r3).toArray,
              term := guardTerm r3 (baseLbl + 1) (baseLbl + 2), cold := b.cold }
          let fast : Block VReg :=
            { params := [], body := #[h.vecInst],
              term := .jmp { target := baseLbl + 3, args := [] }, cold := b.cold }
          let slow : Block VReg :=
            { params := [], body := h.seg.toArray,
              term := .jmp { target := baseLbl + 3, args := [] }, cold := true }
          let join : Block VReg :=
            { params := [], body := h.rest.toArray,
              term := remapTerm off b.term, cold := b.cold }
          [head, fast, slow, join]
      | s1 :: s2 :: _ =>
          let r0 := fresh; let r1 := fresh + 1; let r2 := fresh + 2; let r3 := fresh + 3
          let r4 := fresh + 4; let r5 := fresh + 5; let r6 := fresh + 6; let r7 := fresh + 7
          let check1 : Block VReg :=
            { params := b.params, body := (pfx ++ guardInsts h.dst s1 r0 r1 r2 r3).toArray,
              term := guardTerm r3 (baseLbl + 1) (baseLbl + 3), cold := b.cold }
          let check2 : Block VReg :=
            { params := [], body := (guardInsts h.dst s2 r4 r5 r6 r7).toArray,
              term := guardTerm r7 (baseLbl + 2) (baseLbl + 4), cold := b.cold }
          let fast : Block VReg :=
            { params := [], body := #[h.vecInst],
              term := .jmp { target := baseLbl + 6, args := [] }, cold := b.cold }
          let slow1 : Block VReg :=
            { params := [], body := #[],
              term := .jmp { target := baseLbl + 5, args := [] }, cold := true }
          let slow2 : Block VReg :=
            { params := [], body := #[],
              term := .jmp { target := baseLbl + 5, args := [] }, cold := true }
          let slow : Block VReg :=
            { params := [], body := h.seg.toArray,
              term := .jmp { target := baseLbl + 6, args := [] }, cold := true }
          let join : Block VReg :=
            { params := [], body := h.rest.toArray,
              term := remapTerm off b.term, cold := b.cold }
          [check1, check2, fast, slow1, slow2, slow, join]

/-- Whether an original block (with its split plan) avoids reading `dead` outside
its own matched `seg`. -/
def planAvoids (dead : List VReg) : Block VReg × Option (List (Inst VReg) × InterleavedHit) → Bool
  | (b, none) => blockAvoids dead b
  | (b, some (pfx, h)) =>
      instsAvoid dead pfx && instsAvoid dead [h.vecInst] && instsAvoid dead h.rest &&
        termAvoids dead b.term

/-- Pass 2: rewrite interleaved 16-byte windows in a function using forward-only
runtime non-overlap diamonds (0 clock ticks, no critical edges). -/
def optFuncGuard (f : Func VReg) : Func VReg :=
  if !hasVecCandidate f || funcHasVec f then f
  else
    let uses := xvUseCounts f
    let plans := f.blocks.toList.map fun b => (b, findInterleaved uses b.body.toList)
    if plans.all (fun p => p.2.isNone) then f
    else
      let dead := plans.flatMap fun p => match p.2 with | some (_, h) => h.dead | none => []
      if plans.all (planAvoids dead) then
        let offs := (computeOffsets plans 0).toArray
        let offFn : Label → Label := fun l => offs.getD l l
        let freshBase := maxXvVReg f + 1
        let newBlocks := (plans.zipIdx.flatMap fun ((b, sp), idx) =>
          emitSplitBlocks offFn b (offFn idx) (freshBase + 8 * idx) sp)
        { f with blocks := newBlocks.toArray }
      else
        f

/-- Pass 2 over every function of an Xv program. -/
def optProgramGuard (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFuncGuard).toArray }

/-! ## Combined entry points -/

/-- Rewrite a single function: Pass 1 (straight-line), Pass 2 (guarded interleaved),
Pass 3 (sole-predecessor straight-line block sinking), then Pass 4 (register-resident 128-bit SLP). -/
def optFunc (f : Func VReg) : Func VReg :=
  RegSimd.optFunc (SinkJump.optFunc (optFuncGuard (optFuncLinear f)))

/-- Rewrite every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.Vec16
