import IxCC.Xv.Stacking.Emit

/-!
# Arbitrary-arity (`> 7` arguments) stack tail calls

Extends stacking's direct tail-call path to arbitrary argument counts (`N > 7`)
by transferring register arguments (`0..6`, `rdi rsi rdx rcx r8 r9 r10`) and
incoming stack arguments (`7..N-1`, `[rsp + layout.size + 8 + 8*k]`) in
parallel before running `epilogue` and emitting a direct `.tailCall` jump
(`jmp rel32`, D20 compliant, zero indirect jumps, `O(1)` stack growth).

Parallel moves over overlapping register and incoming-stack slots are resolved
by topological draining of ready moves (`pickReadyMove`) plus cycle breaking
with two caller-saved scratch registers (`tailScratch = r11`,
`tailCycleScratch = rax`). Because `tailCycleScratch` is never a destination,
pigeonhole guarantees it cannot appear as a live source whenever only cycles
remain, so `.reg .rax` is even permitted as a tail-call argument source.

Everything here is kernel-evaluable (D17): structural recursion on `Nat` and
`List`, with no `partial` or `unsafe` definitions.
-/

set_option autoImplicit false

namespace IxCC.Xv.Stacking

/-! ## Scratch registers and frame offsets -/

/-- Primary caller-saved scratch register for memory-to-memory moves (`r11`). -/
def tailScratch : X86.GPR := .r11

/-- Secondary caller-saved scratch register for breaking parallel-move cycles (`rax`). -/
def tailCycleScratch : X86.GPR := .rax

/-- Byte offset from the caller body's `rsp` to incoming stack argument `k`:
`[rsp + layout.size + 8 + 8*k]`. After `epilogue` adds `layout.size` to `rsp`,
this becomes `[rsp₀ + 8 + 8*k]` at callee entry. -/
def inArgOff (l : FrameLayout) (k : Nat) : Nat :=
  l.size + 8 + 8 * k

/-- Byte offset from the caller body's `rsp` of a stack cell, matching `FnCtx.cell`. -/
def cellOff? (l : FrameLayout) (callerInArgs : Nat) : Loc → Option Nat
  | .slot i => l.slotOff[i]?
  | .outArg i => if i < l.outArgs then some (8 * i) else none
  | .inArg i => if i < callerInArgs then some (inArgOff l i) else none
  | .reg _ => none

/-- Whether a location is a valid tail-call argument source before `epilogue`:
a non-reserved GPR other than `tailScratch`, or an in-bounds stack cell. -/
def sourceValid (l : FrameLayout) (callerInArgs : Nat) : Loc → Bool
  | .reg r => !Xl.reserved r && r != tailScratch
  | c => (cellOff? l callerInArgs c).isSome

/-! ## Transfer plan and eligibility validator -/

/-- A stack-reusing tail-call transfer plan from a caller body to a direct callee. -/
structure StackTailPlan where
  /-- Caller's frame layout. -/
  layout : FrameLayout
  /-- Caller's incoming stack-argument slot count (`max 0 (callerArity - 7)`). -/
  callerInArgs : Nat
  /-- Source location of each callee argument `0 .. N - 1`, in parameter order. -/
  args : List Loc
  /-- Direct callee entry block ID (D20: symbolic direct `jmp` target only). -/
  target : X86.BlockId
  deriving DecidableEq, Repr, Inhabited

namespace StackTailPlan

/-- Number of stack arguments required by the callee (`max 0 (N - 7)`). -/
def calleeInArgs (p : StackTailPlan) : Nat :=
  p.args.length - Xl.nArgRegs

/-- Parallel assignment `(dst, src)` mapping each callee parameter location
(`argRegs[0..6]`, then `.inArg 0 .. .inArg (calleeInArgs - 1)`) to its source. -/
def moves (p : StackTailPlan) : List (Loc × Loc) :=
  p.args.zipIdx.map fun (src, i) => (Xl.paramLoc i, src)

end StackTailPlan

/-- Decidable eligibility and safety validator for a stack-reusing tail-call plan.
Checks:
- `p.layout.check a`: valid, minimal, 16-byte-aligned caller frame layout;
- `p.callerInArgs == a.inArgs`: matches caller incoming stack-arg area;
- `p.calleeInArgs ≤ p.callerInArgs`: callee stack args fit strictly inside caller's
  incoming stack-arg area without overwriting the return address or caller's caller;
- `p.layout.size + 8 + 8 * p.callerInArgs < 2 ^ 31`: every `rsp`-relative cell
  displacement fits in signed `disp32`;
- every source in `p.args` is a valid non-reserved non-`r11` register or in-bounds cell. -/
def checkStackTailTransfer (a : Facts) (p : StackTailPlan) : Bool :=
  p.layout.check a &&
  p.callerInArgs == a.inArgs &&
  decide (p.calleeInArgs ≤ p.callerInArgs) &&
  decide (p.layout.size + 8 + 8 * p.callerInArgs < 2 ^ 31) &&
  p.args.all (sourceValid p.layout p.callerInArgs)

/-! ## Parallel-move resolution and x86-64 emission -/

/-- Emit 0, 1, or 2 x86-64 instructions for a single 64-bit move `dst ← src`,
using `tailScratch` (`r11`) when both endpoints are stack cells. -/
def emitSingleMove (l : FrameLayout) (callerInArgs : Nat) (dst src : Loc) : List X86.Instr :=
  if dst == src then []
  else match dst, src with
    | .reg d, .reg s => [X86.Instr.mov .w64 d (.reg s)]
    | .reg d, _ =>
        match cellOff? l callerInArgs src with
        | some o => [X86.Instr.load .w64 d (rspAt o)]
        | none => []
    | _, .reg s =>
        match cellOff? l callerInArgs dst with
        | some o => [X86.Instr.store .w64 (rspAt o) s]
        | none => []
    | _, _ =>
        match cellOff? l callerInArgs src, cellOff? l callerInArgs dst with
        | some os, some od =>
            [X86.Instr.load .w64 tailScratch (rspAt os),
             X86.Instr.store .w64 (rspAt od) tailScratch]
        | _, _ => []

/-- Remove the first ready move `(d, s)` whose destination `d` does not appear as
the source of any move in `all`. Returns `none` iff every remaining destination
is also a remaining source (a disjoint union of cycles). -/
def pickReadyMove (all : List (Loc × Loc)) :
    List (Loc × Loc) → Option ((Loc × Loc) × List (Loc × Loc))
  | [] => none
  | (d, s) :: rest =>
      if !all.any (fun p => p.2 == d) then
        some ((d, s), rest)
      else
        match pickReadyMove all rest with
        | some (picked, rest') => some (picked, (d, s) :: rest')
        | none => none

/-- Structural-recursion parallel-move scheduler. Each step removes one move from
`pending` (either a ready leaf move, or the head of a cycle saved into
`tailCycleScratch` and immediately overwritten), so `fuel = pending.length`
always finishes every move. -/
def scheduleParallelMoves (l : FrameLayout) (callerInArgs : Nat) :
    Nat → List (Loc × Loc) → List X86.Instr
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, pending =>
      match pickReadyMove pending pending with
      | some ((d, s), rest) =>
          emitSingleMove l callerInArgs d s ++
            scheduleParallelMoves l callerInArgs fuel rest
      | none =>
          match pending with
          | [] => []
          | (d₀, s₀) :: rest =>
              let save := emitSingleMove l callerInArgs (.reg tailCycleScratch) d₀
              let move0 := emitSingleMove l callerInArgs d₀ s₀
              let rest' := rest.map fun (d, s) =>
                (d, if s == d₀ then .reg tailCycleScratch else s)
              save ++ move0 ++ scheduleParallelMoves l callerInArgs fuel rest'

/-- Emit the parallel-move-safe argument transfer instructions for `p`. -/
def emitTailMoves (p : StackTailPlan) : List X86.Instr :=
  let active := p.moves.filter fun (d, s) => d != s
  scheduleParallelMoves p.layout p.callerInArgs active.length active

/-- Emit the complete stack-reusing tail-call sequence: parallel argument transfer
into register args `0..6` and incoming stack slots `[rsp + layout.size + 8 + 8*k]`,
followed by `epilogue p.layout` (restoring callee-saved registers and `rsp₀`),
terminated by a direct `.tailCall p.target` (`jmp rel32`, D20 compliant). -/
def emitStackTailTransfer (p : StackTailPlan) : List X86.Instr × X86.Terminator :=
  (emitTailMoves p ++ epilogue p.layout, .tailCall p.target)

end IxCC.Xv.Stacking
