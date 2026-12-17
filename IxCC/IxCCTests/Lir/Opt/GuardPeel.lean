import IxCC.Lir.Opt.Driver
import IxCCTests.Lir.Props
import IxCCTests.Lir.Region

/-!
# Tests of the set-guard peeling producer (`Lir.Opt.GuardPeel`)

A loop in the shape the plain-RC route gives IxMP's kernels: it reads `src[i]` (empty-array test
and bounds test to a trap) and writes `dst.set i acc` (empty-array test, then the erased `set`'s
guard `i < 2·size dst + 1` on tagged values, whose false arm skips the store):

1. `TagUnswitch` versions it on the two tags; `GuardPeel.peelFunc` on that unswitch (without
   `TagUnswitch.peelAndBceFastLoops`) peels one iteration and versions the copy on
   `n ≤ 2·size dst + 1`; the trusted checker `checkProgramWithPlan` accepts
   the result with the plan the producer ships (whether the default inference `Lir.Opt.check`
   also does is printed), the result is well formed, its fast loop has no set
   guard left, and `Lir.eval` agrees with the source on every input (in bounds, `n` past the
   length of `dst` with the no-op `set`s, empty loops, a trap); the live unswitch
   (`unswitchFunc`, whose `peelAndBceFastLoops` peels the fast loop itself) leaves no more guards,
   so `GuardPeel.produce` ships no plan for this loop;
2. three wrong variants — the version guard dropped, compared the wrong way round, and the
   `2^58` guard dropped — are rejected by the trusted checker (with the shipped plan and with a
   re-inferred one); the first is shown wrong by evaluation (it stores past `dst`'s length);
3. a loop whose `set` writes into an array other than the one it guards is left unchanged;
4. the stage of `Lir.Opt.run` (`runLoopVersion`) keeps the live unswitch's function, and the proved
   jump coalescing after it (`mergeJumpPassLoop` on the changed functions) removes relay blocks
   with `Lir.eval` still agreeing.
-/

namespace IxCCTests.Lir.Opt.GuardPeel

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCCTests.Lir.Props (digest)

private def mkProg (f : Func) : Program := { funcs := #[f], main := 0 }

/-- Inputs are `[dst, 2n + 1, src, size dst, size src]` (and optionally a sixth, see below): the program gets the first three, the
lengths are written into the arrays' length words of the initial memory. -/
private def evalDigests (p : Program) (inps : List (List Word)) : List IxCCTests.Lir.Props.Digest :=
  inps.map fun inp =>
    let mem0 := ((IxCCTests.Lir.Region.initial 0).write64 (inp.getD 0 0 + 8) (inp.getD 3 0)).write64
      (inp.getD 2 0 + 8) (inp.getD 4 0)
    -- a sixth input `1`: `src`'s elements are zero (so the sums the loop stores are known)
    let mem := if inp.getD 5 0 == 0 then mem0 else
      (List.range (inp.getD 4 0).toNat).foldl (init := mem0) fun m i =>
        m.write64 (inp.getD 2 0 + 24 + UInt64.ofNat (8 * i)) 0
    digest (Lir.eval p 6000 (inp.take 3) mem IxCCTests.Lir.Region.ctx)

/-- `dst[i] := src[0] + … + src[i]` for tagged `i < n` (`v1 = 2n + 1`). Parameters: `v0` dst,
`v1` the tagged bound, `v12` src. With `other`, the `set` guard tests `dst`'s length but the
store goes into `src` (not a `set` of the guarded array: the producer must leave it). -/
def setLoop (other : Bool := false) : Program := mkProg
  { name := "setLoop", params := [0, 1, 12], results := 1, blocks := #[
    -- b0: the loop with `i = 1` (tagged 0), `acc = 0`
    { body := #[], term := .jump ⟨1, [.imm 1, .imm 0]⟩ },
    -- b1 (header)
    { params := [2, 3], term := .br .ult .w64 (.v 2) (.v 1) ⟨2, []⟩ ⟨9, []⟩ },
    -- b2: `src` empty → trap
    { term := .br .tnz .w64 (.v 12) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    { term := .jump ⟨8, []⟩, cold := true },
    -- b4: `src` bounds
    { body := #[.assign 4 (.bin .shr .w64 (.v 2) (.imm 1)),
                .assign 5 (.load .w64 .zero { base := some (.v 12), disp := 8 })]
      term := .br .uge .w64 (.v 4) (.v 5) ⟨5, []⟩ ⟨6, []⟩ },
    { term := .jump ⟨8, []⟩, cold := true },
    -- b6: read, accumulate; `dst` empty → the `set` is a no-op
    { body := #[.assign 6 (.load .w64 .zero { base := some (.v 12), index := some (4, .eight), disp := 24 }),
                .assign 7 (.bin .add .w64 (.v 3) (.v 6))]
      term := .br .tnz .w64 (.v 0) (.imm 1) ⟨7, []⟩ ⟨10, []⟩ },
    { body := #[.assign 15 (.bin .add .w64 (.v 2) (.imm 2))], term := .jump ⟨1, [.v 15, .v 7]⟩ },
    { term := .trap, cold := true },
    { term := .ret [.v 3] },
    -- b10: the `set` guard `i < 2·size dst + 1`
    { body := #[.assign 8 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
                .assign 9 (.addr { base := some (.v 8), index := some (8, .one), disp := 1 })]
      term := .br .ult .w64 (.v 2) (.v 9) ⟨11, []⟩ ⟨12, []⟩ },
    -- b11: the store, next
    { body := #[.store .w64 { base := some (.v (if other then 12 else 0)), index := some (4, .eight), disp := 24 } (.v 7),
                .assign 10 (.bin .add .w64 (.v 2) (.imm 2))]
      term := .jump ⟨1, [.v 10, .v 7]⟩ },
    -- b12: no store, next
    { body := #[.assign 11 (.bin .add .w64 (.v 2) (.imm 2))], term := .jump ⟨1, [.v 11, .v 7]⟩ }] }

private def heap : Word := IxCCTests.Lir.Region.heap

/-- `[dst, 2n + 1, src, size dst, size src]`: in bounds, `n` past `size dst` (no-op `set`s),
empty loops, and `n` past `size src` (trap). -/
private def inputs : List (List Word) :=
  [[heap, 1, heap + 512, 4, 6], [heap, 3, heap + 512, 4, 6], [heap, 9, heap + 512, 4, 6],
   [heap, 13, heap + 512, 6, 6], [heap, 11, heap + 512, 3, 7], [heap, 15, heap + 512, 2, 9],
   [heap, 15, heap + 512, 9, 4], [heap + 64, 7, heap + 256, 5, 5],
   -- `src`'s length word is `dst[6]`, its elements are zero: the source overwrites the length with
   -- 0 at `i = 6` and traps at `i = 7`
   [heap, 19, heap + 64, 9, 50, 1]]

private def need (cond : Bool) (label : String) : IO Unit := do
  unless cond do throw (IO.userError s!"GuardPeel test failed: {label}")

/-- The blocks of `G` ending in `br c .w64 lim (.imm k)` or `br c .w64 lim (.v _)` as built by
`peelAt`'s relays, rewritten by `mk`. -/
private def mutateTerm (q : Program) (pick : Term → Bool) (mk : Term → Term) : Program :=
  match q.funcs[0]? with
  | none => q
  | some G =>
    let blocks := G.blocks.map fun blk => if pick blk.term then { blk with term := mk blk.term } else blk
    { q with funcs := q.funcs.set! 0 { G with blocks } }

private def isVersionGuard : Term → Bool
  | .br .ule .w64 (.v 1) (.v _) _ _ => true
  | _ => false

private def is58Guard : Term → Bool
  | .br .ult .w64 (.v 1) (.imm k) _ _ => k == GuardPeel.lim58
  | _ => false

/-- A `br` replaced by a jump to its true arm (a guard dropped). -/
private def dropBr : Term → Term
  | .br _ _ _ _ t _ => .jump t
  | t => t

/-- A `br` whose condition is replaced by `uge` (the version guard the wrong way round). -/
private def flipBr : Term → Term
  | .br _ w a b t f => .br .uge w a b t f
  | t => t

/-- The blocks of `q`'s function satisfying `pick`, their terminator rewritten by `mk`. -/
private def mutateBlock (q : Program) (pick : Block → Bool) (mk : Term → Term) : Program :=
  match q.funcs[0]? with
  | none => q
  | some G =>
    let blocks := G.blocks.map fun blk => if pick blk then { blk with term := mk blk.term } else blk
    { q with funcs := q.funcs.set! 0 { G with blocks } }

/-- A ring-gap guard of a source array (`peelAt`'s relays: no body, `br uge.64 t, u` on two
registers; the first is `(s + 8) - (arr + 24) ≥ (lim >>> 1) <<< 3`). -/
private def isRingGuard (blk : Block) : Bool :=
  blk.body.isEmpty && match blk.term with
    | .br .uge .w64 (.v _) (.v _) _ _ => true
    | _ => false

/-- The second ring-gap guard (`(arr + 24) - (s + 8) ≥ 8`). -/
private def isRingGuard8 (blk : Block) : Bool :=
  blk.body.isEmpty && match blk.term with
    | .br .uge .w64 (.v _) (.imm 8) _ _ => true
    | _ => false

/-- Loads of array `a`'s length word `[a + 8]`. -/
private def lenLoads (a : VReg) (G : Func) : Nat :=
  G.blocks.foldl (init := 0) fun n blk =>
    n + (blk.body.toList.filter fun s => GuardPeel.lenLoad? s |>.any (·.2 == a)).length

/-- Blocks holding a `set` guard (`tl := addr [lr + lr + 1]` of a length load). -/
private def setGuards (G : Func) : Nat :=
  G.blocks.foldl (init := 0) fun n blk =>
    if blk.body.any (fun s => match s with
      | .assign _ (.addr { base := some (.v a), index := some (b, .one), disp := 1 }) => a == b
      | _ => false) then n + 1 else n

def run : IO Unit := do
  let p := setLoop
  need p.wellFormed s!"the source loop is well formed: {p.check}"
  let F := p.funcs[0]!
  -- 1. fires, and the shipped plan is accepted by the trusted checker
  -- the tag unswitch without its own peel of the fast loops (`TagUnswitch.peelAndBceFastLoops`)
  let G0 := gvnFunc (TagUnswitch.unswitchLoops (2 * F.blocks.size + TagUnswitch.maxGrowth) id
    (TagUnswitch.loopHeaders F) F)
  need (G0 != F) "the tag unswitch fires first"
  let q : Program := { p with funcs := #[G0] }
  let some (H, pl) := GuardPeel.peelFunc F G0
    | throw (IO.userError "GuardPeel test failed: the producer fires on the unswitched loop")
  let r : Program := { p with funcs := #[H] }
  let plan : ProgPlan := { funcs := #[some pl] }
  need (r != q) "the peel changes the unswitched program"
  need r.wellFormed s!"the peeled program is well formed: {r.check}"
  need (checkProgramWithPlan p r plan) "checkProgramWithPlan accepts it with the shipped plan"
  let defaultFinds := Lir.Opt.check p r
  need (checkFuncWithPlan F H (inferFuncPlanAllDefs F H)) "checkFuncWithPlan accepts it with inferFuncPlanAllDefs"
  need ((r.funcs[0]!.blocks.filter fun blk => is58Guard blk.term).size == 1) "one `lim < 2^58` guard"
  need ((r.funcs[0]!.blocks.filter fun blk => isVersionGuard blk.term).size == 1) "one version guard"
  -- set guards left: the original loop, the slow copy, the peeled iteration (the fast loop has none)
  need (setGuards H == setGuards (q.funcs[0]!) + 1) s!"the fast loop has no set guard ({setGuards H} vs {setGuards (q.funcs[0]!)})"
  -- C1: the source array's length is versioned too (the fast loop loads no `[src + 8]`)
  need (lenLoads 12 H == lenLoads 12 (q.funcs[0]!) + 1)
    s!"the fast loop does not load src's length ({lenLoads 12 H} vs {lenLoads 12 (q.funcs[0]!)})"
  need ((H.blocks.filter isRingGuard).size == 1 && (H.blocks.filter isRingGuard8).size == 1)
    "one pair of ring-gap guards"
  need (evalDigests p inputs == evalDigests r inputs) "Lir.eval agrees on every input"
  IO.println s!"  [ok] fires after the tag unswitch: {F.blocks.size} → {q.funcs[0]!.blocks.size} → {H.blocks.size} blocks, shipped plan accepted (the default inference alone: {defaultFinds}), eval parity on {inputs.length} inputs"
  -- the live unswitch peels the fast loop itself: it leaves as many set guards and loads of src's
  -- length as the peel above (none in its fast loop), so `GuardPeel.produce` ships no plan
  let u := TagUnswitch.unswitchProgram p
  let U := u.funcs[0]!
  need (setGuards U == setGuards H && lenLoads 12 U == lenLoads 12 H)
    s!"the live unswitch's fast loop has no set guard nor load of src's length ({setGuards U}, {lenLoads 12 U} vs {setGuards H}, {lenLoads 12 H})"
  need ((GuardPeel.produce p).2.isNone && (GuardPeel.produce p).1 == u)
    "after the live unswitch's own peel, GuardPeel.produce finds nothing to peel"
  need (evalDigests p inputs == evalDigests u inputs) "Lir.eval agrees with the live unswitch"
  IO.println s!"  [ok] the live unswitch peels the fast loop itself: {U.blocks.size} blocks, GuardPeel.produce ships no plan"
  -- 2. wrong variants are rejected by the trusted checker
  let dropped := mutateTerm r isVersionGuard dropBr
  need (dropped != r) "mutant 1 built"
  need (!checkProgramWithPlan p dropped plan) "the shipped plan does not validate the version guard dropped"
  need (!checkFuncWithPlan F dropped.funcs[0]! (inferFuncPlanAllDefs F dropped.funcs[0]!)) "nor a re-inferred plan"
  need (evalDigests p inputs != evalDigests dropped inputs) "the guard-dropped variant is wrong (stores past size dst)"
  let flipped := mutateTerm r isVersionGuard flipBr
  need (flipped != r) "mutant 2 built"
  need (!checkProgramWithPlan p flipped plan) "the shipped plan does not validate the guard the wrong way round"
  need (!checkFuncWithPlan F flipped.funcs[0]! (inferFuncPlanAllDefs F flipped.funcs[0]!)) "nor a re-inferred plan"
  let no58 := mutateTerm r is58Guard dropBr
  need (no58 != r) "mutant 3 built"
  need (!checkProgramWithPlan p no58 plan) "the shipped plan does not validate the 2^58 guard dropped"
  need (!checkFuncWithPlan F no58.funcs[0]! (inferFuncPlanAllDefs F no58.funcs[0]!)) "nor a re-inferred plan"
  IO.println "  [ok] 3/3 wrong variants (version guard dropped, reversed, 2^58 guard dropped) rejected by the trusted checker"
  let noRing := mutateBlock r isRingGuard dropBr
  need (noRing != r) "mutant 4 built"
  need (!checkProgramWithPlan p noRing plan) "the shipped plan does not validate the ring-gap guard dropped"
  need (!checkFuncWithPlan F noRing.funcs[0]! (inferFuncPlanAllDefs F noRing.funcs[0]!)) "nor a re-inferred plan"
  need (evalDigests p inputs != evalDigests noRing inputs)
    "the ring-gap-guard-dropped variant is wrong (a stale length of src after a store over it)"
  let noRing8 := mutateBlock r isRingGuard8 dropBr
  need (noRing8 != r) "mutant 5 built"
  need (!checkProgramWithPlan p noRing8 plan) "the shipped plan does not validate the second ring-gap guard dropped"
  need (!checkFuncWithPlan F noRing8.funcs[0]! (inferFuncPlanAllDefs F noRing8.funcs[0]!)) "nor a re-inferred plan"
  IO.println "  [ok] C1: the source length is versioned; 2/2 ring-gap mutants rejected, the first shown wrong by eval"
  -- 3. a store into another array than the guarded one: left to `TagUnswitch` alone
  let p2 := setLoop (other := true)
  need p2.wellFormed "the other-array loop is well formed"
  need ((GuardPeel.produce p2).2.isNone) "a set guard on one array with the store into another is not peeled"
  IO.println "  [ok] a guard on one array with the store into another is left to the tag unswitch"
  -- 4. the stage of `Lir.Opt.run`: `runLoopVersion`, then the proved jump coalescing
  let v := runLoopVersion p
  need (v != p) "runLoopVersion versions the loop"
  need v.wellFormed s!"runLoopVersion's result is well formed: {v.check}"
  need (v.funcs[0]! == U) "runLoopVersion keeps the live unswitch's function"
  let m := mergeJumpPassLoop mergeJumpPassFuel (sameFuncs p v) v
  need m.wellFormed s!"the coalesced program is well formed: {m.check}"
  need (m.funcs[0]!.blocks.size ≤ v.funcs[0]!.blocks.size) "the jump coalescing does not grow the peeled function"
  need (evalDigests p inputs == evalDigests m inputs) "Lir.eval agrees after both stages"
  let v2 := runLoopVersion p2
  need (v2 != p2 && v2.funcs[0]! == TagUnswitch.unswitchFunc p2.funcs[0]!)
    "runLoopVersion on the other-array loop is the tag unswitch alone"
  -- where the unswitch alone changed a function, the default inference validates the merges, and the
  -- coalescing removes the relays the unswitch leaves (on a peeled function it is refused, harmlessly)
  let m2 := loopStages p2
  need m2.wellFormed s!"the coalesced unswitch-only program is well formed: {m2.check}"
  need (m2.funcs[0]!.blocks.size < v2.funcs[0]!.blocks.size) "the jump coalescing removes relay blocks after the unswitch alone"
  need (evalDigests p2 inputs == evalDigests m2 inputs) "Lir.eval agrees on the unswitch-only program after both stages"
  let plain := mkProg { name := "noLoop", params := [0], results := 1, blocks := #[{ term := .ret [.v 0] }] }
  need (runLoopVersion plain == plain) "runLoopVersion leaves a function without a loop unchanged"
  IO.println s!"  [ok] Lir.Opt.run's stages: runLoopVersion {v.funcs[0]!.blocks.size} blocks, after the jump coalescing {m.funcs[0]!.blocks.size}; unswitch alone {v2.funcs[0]!.blocks.size} → coalesced {m2.funcs[0]!.blocks.size}; eval parity"

end IxCCTests.Lir.Opt.GuardPeel
