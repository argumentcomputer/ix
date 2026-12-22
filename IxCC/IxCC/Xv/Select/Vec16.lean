import IxCC.Xv.Select.Basic
import IxCC.Xv.Select.SinkJump
import IxCC.Xv.Select.RegSimd
import IxCC.Xv.Select.RegSimdMulti
import IxCC.Xv.Select.RegSimdU8
import IxCC.Xv.Select.RegSimdU64
import IxCC.Xv.Select.LoopXmm
import IxCC.Xv.Select.CarryChain
import IxCC.Xv.Select.Schedule

/-!
# Post-selection portable `.base` SIMD, carry-chain, and scheduling pipeline (`Xv.Select.Vec16`)

Orchestrates the nine certified post-selection passes on `Xv.Func VReg` while
preserving the exact identity clock map (`optProgram_eval_eq`, `optProgram_sim`):

1. **`optFuncLinear` (`zero16`)**: coalesces `N` contiguous zero-immediate stores
   (`mov [dst + k*s], 0` for `(w, N) ∈ [(.w64, 2), (.w32, 4), (.w16, 8), (.w8, 16)]`)
   into a single `Inst.vec16 .zero16 dst none none` (lowered by `Xv.Stacking.Emit`
   to baseline x86-64 SSE2 `pxor xmm0, xmm0; movdqu [dst], xmm0`).
2. **`SinkJump.optFunc`**: sole-predecessor straight-line block sinking.
3. **`RegSimd.optFunc`**: register-resident 128-bit SSE2 SLP vectorization.
4. **`RegSimdMulti.optFunc`**: multi-base / indexed / overlapping-read-window
   128-bit SSE2 SLP vectorization (zero-guard fast path + 3-inst strict-SSA
   non-overlap guard when needed).
5. **`RegSimdU8.optFunc`**: 16-lane `u8` 128-bit SSE2 SLP vectorization.
6. **`RegSimdU64.optFunc`**: 2-lane `u64` 128-bit SSE2 SLP vectorization.
7. **`LoopXmm.optFunc`**: cross-block `XMM` loop promotion for invariant 16-byte rows.
8. **`CarryChain.optFunc`**: multi-limb carry/borrow chain fusion up to `X86.maxChain`.
9. **`Schedule.optFunc`**: translation-validated intra-block DAG instruction scheduling. -/

namespace IxCC.Xv.Select.Vec16

open IxCC.Lir (VReg)
open IxCC.Xv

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

/-- Match `mov [dst], 0` at width `w`. -/
def matchZeroStore? : Inst VReg → Option (X86.Width × Amode VReg)
  | .op { mn := .mov, w, form := .MI, src } [] [.m dst, .i 0] =>
      if src == w then some (w, dst) else none
  | _ => none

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

/-- Match `laneCount w` contiguous zero-immediate stores and replace them with
`Inst.vec16 .zero16 dst0 none none`. -/
def tryZero16 : List (Inst VReg) → Option (List (Inst VReg) × List (Inst VReg))
  | i0 :: rest => do
      let (w, dst0) ← matchZeroStore? i0
      let after ← takeZeroStores w dst0 0 (laneCount w) (i0 :: rest)
      some ([.vec16 .zero16 dst0 none none], after)
  | [] => none

/-- Fuel-bounded straight-line `zero16` rewriter over a block body. -/
def optBodyFuel : Nat → List (Inst VReg) → List (Inst VReg)
  | 0, is => is
  | _fuel + 1, [] => []
  | fuel + 1, i :: rest =>
      match tryZero16 (i :: rest) with
      | some (tseg, after) => tseg ++ optBodyFuel fuel after
      | none => i :: optBodyFuel fuel rest

/-- Rewrite a single block body with `zero16` coalescing. -/
def optBlock (b : Block VReg) : Block VReg :=
  { b with body := (optBodyFuel b.body.toList.length b.body.toList).toArray }

/-- Fast syntactic check: a block can only contain a 16-byte zero window if it
has at least 2 instructions and at least one zero-immediate store. -/
def hasZeroCandidate (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b =>
    match b.body.toList with
    | _ :: _ :: _ => b.body.toList.any fun i => (matchZeroStore? i).isSome
    | _ => false

/-- True iff `f` already contains any register-resident 128-bit `vec` instruction. -/
def funcHasVec (f : Func VReg) : Bool :=
  f.blocks.toList.any fun b => b.body.toList.any fun | .vec _ => true | _ => false

/-- Pass 1: coalesce contiguous 16-byte zero-immediate stores in a function. -/
def optFuncLinear (f : Func VReg) : Func VReg :=
  if !hasZeroCandidate f || funcHasVec f then f
  else { f with blocks := (f.blocks.toList.map optBlock).toArray }

/-- Pass 1 over every function of an Xv program. -/
def optProgramLinear (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFuncLinear).toArray }

/-! ## Combined entry points -/

/-- Rewrite a single function: `zero16` coalescing, sole-predecessor block
sinking (`SinkJump`), register-resident 128-bit SLP (`RegSimd`, `RegSimdMulti`,
`RegSimdU8`, `RegSimdU64`), cross-block `XMM` loop promotion (`LoopXmm`),
multi-limb carry-chain fusion (`CarryChain`), and DAG scheduling (`Schedule`). -/
def optFunc (f : Func VReg) : Func VReg :=
  Schedule.optFunc
    (CarryChain.optFunc
      (LoopXmm.optFunc
        (RegSimdU64.optFunc
          (RegSimdU8.optFunc
            (RegSimdMulti.optFunc
              (RegSimd.optFunc
                (SinkJump.optFunc
                  (optFuncLinear f))))))))

/-- Rewrite every function of an Xv program. -/
def optProgram (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map optFunc).toArray }

/-- ISA-aware pre-scheduling variant of `optFunc`: runs passes 1–8 (`zero16`, `SinkJump`,
`RegSimd.optFuncWith isa`, `RegSimdMulti`, `RegSimdU8`, `RegSimdU64`, `LoopXmm`, `CarryChain`),
leaving `Schedule.optFunc` to run after target ISA retargeting (`BMI2`/`ADX`). -/
def optFuncPreSchedWith (isa : IsaTarget) (f : Func VReg) : Func VReg :=
  CarryChain.optFunc
    (LoopXmm.optFunc
      (RegSimdU64.optFunc
        (RegSimdU8.optFunc
          (RegSimdMulti.optFunc
            (RegSimd.optFuncWith isa
              (SinkJump.optFunc
                (optFuncLinear f)))))))

/-- ISA-aware pre-scheduling variant of `optProgram`. -/
def optProgramPreSchedWith (isa : IsaTarget) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map (optFuncPreSchedWith isa)).toArray }

/-- ISA-aware variant of `optFunc`: threads `isa` into `RegSimd.optFuncWith` so
`modern`/`avx512` lower byte-aligned 4×32-bit lane rotates to SSSE3 `pshufb`. -/
def optFuncWith (isa : IsaTarget) (f : Func VReg) : Func VReg :=
  Schedule.optFunc (optFuncPreSchedWith isa f)

/-- ISA-aware variant of `optProgram`. -/
def optProgramWith (isa : IsaTarget) (p : VProgram) : VProgram :=
  { p with funcs := (p.funcs.toList.map (optFuncWith isa)).toArray }

end IxCC.Xv.Select.Vec16
