import IxCC.Xv.Select.Basic

/-!
# Post-selection 16-byte SSE2 vectorization (`Xv.Select.Vec16`)

A pure, kernel-evaluable straight-line peephole pass on `Xv.Func VReg` that
fuses contiguous 16-byte scalar instruction windows into single `Inst.vec16`
instructions (lowered by `Xv.Stacking.Emit` to baseline x86-64 SSE2 `movdqu`,
`pxor`, `pand`, `por`, `paddb`, `paddd` using scratch `xmm0`/`xmm1`):

1. **`zero16`**: `N` contiguous zero-immediate stores (`mov [dst + k*s], 0` for
   `(w, N) ∈ [(.w64, 2), (.w32, 4), (.w16, 8), (.w8, 16)]`).
2. **`copy16`**: `N` contiguous loads (`mov`/`movzx`) followed by `N` contiguous
   stores (`mov [dst + k*s], t_k`) with single-use temps (`(w, N) ∈ [(.w64, 2),
   (.w32, 4), (.w8, 16)]`). All loads precede all stores, so aliasing between
   `src` and `dst` is preserved exactly.
3. **Binary 16-byte ops (`xor16`, `and16`, `or16`, `add8x16`, `add32x4`)**:
   `N` contiguous load-compute lanes (either `load + alu.RM` folded-load form,
   `load + load + alu.MR` form for `.w64`/`.w32`, or `movzx8 + movzx8 + alu.MR
   .w32 + movzx8` form for `.w8`) followed by `N` contiguous stores, with
   single-use temps. All reads precede all writes, so arbitrary aliasing between
   `dst`, `src1`, and `src2` is preserved exactly.

Dead temporary registers eliminated by fusion are checked globally with
`Block.avoids` before committing the rewritten blocks, so the soundness proof
(`Xv.Select.Proof.Vec16`) needs no analysis soundness proof for use-counts. -/

namespace IxCC.Xv.Select.Vec16

open IxCC.Lir (VReg Word)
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
soundness is enforced by the global `Block.avoids` check in `optFunc`). -/
def xvCountUses (m : NatMap Nat) (xs : List VReg) : NatMap Nat :=
  xs.foldl (fun acc x => acc.insert x (acc.getD x 0 + 1)) m

def xvUseCounts (f : Func VReg) : NatMap Nat :=
  f.blocks.toList.foldl (init := {}) fun m b =>
    xvCountUses m (b.body.toList.flatMap Inst.uses ++ b.term.uses ++ b.term.edgeUses)

/-- Whether all registers in `ts` are pairwise distinct, disjoint from `live`,
and have heuristic use-count 1 in `uses`. -/
def tempsOk (uses : NatMap Nat) (live ts : List VReg) : Bool :=
  distinctRegs ts && ts.all fun t => !live.contains t && uses.getD t 0 == 1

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

/-! ## Contiguous 16-byte window matchers -/

/-- Consume `rem` contiguous zero stores starting at lane index `k` of width `w`
from base `dst0`, returning the remaining instructions. -/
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

/-- Consume contiguous register stores for registers `xs` at width `w` starting
at lane index `k` from `dst0`, returning the remaining instructions. -/
def takeStores (w : X86.Width) (dst0 : Amode VReg) :
    Nat → List VReg → List (Inst VReg) → Option (List (Inst VReg))
  | _, [], rest => some rest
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

/-- Try matching a 16-byte `zero16` window at the head of `is`. -/
def tryZero16 (is : List (Inst VReg)) : Option (Inst VReg × List VReg × List (Inst VReg)) := do
  let i0 :: _ := is | none
  let (w, dst0) ← matchZeroStore? i0
  guard (!dst0.hitsProtectedCtx 16)
  let rest ← takeZeroStores w dst0 0 (laneCount w) is
  some (.vec16 .zero16 dst0 none none, [], rest)

/-- Try matching a 16-byte `copy16` window at the head of `is`. -/
def tryCopy16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (Inst VReg × List VReg × List (Inst VReg)) := do
  let i0 :: _ := is | none
  let (w, _, src0) ← matchLoad? i0
  let (ts, afterLoads) ← takeLoads w src0 0 (laneCount w) is
  let st0 :: _ := afterLoads | none
  let (ws, dst0, _) ← matchStoreReg? st0
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  guard (tempsOk uses (src0.regs ++ dst0.regs) ts)
  let rest ← takeStores w dst0 0 ts afterLoads
  some (.vec16 .copy16 dst0 (some src0) none, ts, rest)

/-- Try matching a 16-byte folded-load binary window (`xor16`/`and16`/`or16`/`add32x4`)
at the head of `is`. -/
def tryBinMem16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (Inst VReg × List VReg × List (Inst VReg)) := do
  let i0 :: i1 :: _ := is | none
  let (w, _, src1) ← matchLoad? i0
  guard (w == .w64 || w == .w32)
  let (mn, w2, _, _, src2) ← matchAluRM? i1
  guard (w2 == w)
  let vop ← binVecOp? w mn
  let (cs, ts, afterCalc) ← takeBinMemLanes mn w src1 src2 0 (laneCount w) is
  let st0 :: _ := afterCalc | none
  let (ws, dst0, _) ← matchStoreReg? st0
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  guard (tempsOk uses (src1.regs ++ src2.regs ++ dst0.regs) ts)
  let rest ← takeStores w dst0 0 cs afterCalc
  some (.vec16 vop dst0 (some src1) (some src2), ts, rest)

/-- Try matching a 16-byte register-ALU binary window (`xor16`/`and16`/`or16`/
`add8x16`/`add32x4`) at the head of `is`. -/
def tryBinReg16 (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (Inst VReg × List VReg × List (Inst VReg)) := do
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
  let st0 :: _ := afterCalc | none
  let (ws, dst0, _) ← matchStoreReg? st0
  guard (ws == w && !dst0.hitsProtectedCtx 16)
  guard (tempsOk uses (src1.regs ++ src2.regs ++ dst0.regs) ts)
  let rest ← takeStores w dst0 0 cs afterCalc
  some (.vec16 vop dst0 (some src1) (some src2), ts, rest)

/-- Try all 16-byte SSE2 fusion patterns at the head of `is`. -/
def matchWindow? (uses : NatMap Nat) (is : List (Inst VReg)) :
    Option (Inst VReg × List VReg × List (Inst VReg)) :=
  match tryZero16 is with
  | some r => some r
  | none =>
  match tryCopy16 uses is with
  | some r => some r
  | none =>
  match tryBinMem16 uses is with
  | some r => some r
  | none => tryBinReg16 uses is

/-! ## Block, function, and program drivers -/

/-- Fuel-bounded greedy scan of a block body, returning `(rewrittenBody,
eliminatedDeadRegs)`. Structurally recursive on `fuel` for kernel evaluation. -/
def optBodyFuel (uses : NatMap Nat) : Nat → List (Inst VReg) → List (Inst VReg) × List VReg
  | 0, is => (is, [])
  | _fuel + 1, [] => ([], [])
  | fuel + 1, i :: rest =>
      match matchWindow? uses (i :: rest) with
      | some (vinst, dead, after) =>
          let (out, dead') := optBodyFuel uses fuel after
          (vinst :: out, dead ++ dead')
      | none =>
          let (out, dead') := optBodyFuel uses fuel rest
          (i :: out, dead')

/-- Rewrite a single block body and report any eliminated temporary registers. -/
def optBlock (uses : NatMap Nat) (b : Block VReg) : Block VReg × List VReg :=
  let (body', dead) := optBodyFuel uses b.body.toList.length b.body.toList
  ({ b with body := body'.toArray }, dead)

/-- Whether a block reads none of the registers in `dead` (body instructions,
terminator, and edge arguments). -/
def blockAvoids (dead : List VReg) (b : Block VReg) : Bool :=
  b.body.toList.all (fun i => i.uses.all fun x => !dead.contains x) &&
    (b.term.uses ++ b.term.edgeUses).all fun x => !dead.contains x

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

/-- Rewrite a function's blocks, committing the result only if no rewritten
block reads any eliminated temporary register (`blockAvoids`). -/
def optFunc (f : Func VReg) : Func VReg :=
  if !hasVecCandidate f then f
  else
    let uses := xvUseCounts f
    let res := f.blocks.toList.map (optBlock uses)
    let dead := res.flatMap (·.2)
    let blocks := res.map (·.1)
    if blocks.all (blockAvoids dead) then
      { f with blocks := blocks.toArray }
    else
      f

/-- Rewrite every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

end IxCC.Xv.Select.Vec16
