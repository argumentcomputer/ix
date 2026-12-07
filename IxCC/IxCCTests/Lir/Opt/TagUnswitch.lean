import IxCC.Lir.Opt.Driver
import IxCCTests.Lir.Props
import IxCCTests.Lir.Region

/-!
# Tests of the pointer-tag unswitching producer (`Lir.Opt.TagUnswitch`)

A loop over an array in the shape `Cfg.Rc.ArrayInline` emits (an empty-array test `br tnz arr, 1`
and a bounds test, both to one trap block behind critical-edge relays):

1. the producer fires, the proved validator (`Lir.Opt.check`, `checkFuncWithPlan`) accepts the
   result, it is well formed, the copied loop no longer tests the tag, and `Lir.eval` agrees with
   the original on pointers, on the empty-array immediate (trap) and on empty loops;
2. three wrong variants of the transformation — the guard dropped, the guard on another register,
   the guard inverted — are each rejected by the validator, and the first is shown wrong by
   evaluation: the validator, not this producer, is what makes the result sound;
3. a loop with no array test, and a read-only array loop (the producer's profitability condition:
   the loop must store into an array it guards), are left unchanged.
-/

namespace IxCCTests.Lir.Opt.TagUnswitch

open IxCC IxCC.Lir IxCC.Lir.Opt
open IxCCTests.Lir.Props (digest)

private def mkProg (f : Func) : Program := { funcs := #[f], main := 0 }

private def flatMem : X86.Memory := IxCCTests.Lir.Region.initial 0

private def evalDigests (p : Program) (argss : List (List Word)) : List IxCCTests.Lir.Props.Digest :=
  argss.map fun args => digest (Lir.eval p 4000 args flatMem IxCCTests.Lir.Region.ctx)

/-- The loop over `a[0, n)` in `ArrayInline`'s access shape, `v0` the array, `v1` the bound; with
`store`, `a[i] := a[0] + … + a[i]` (prefix sums in place), otherwise read only (`sum a[0, n)`). -/
def arrayLoop (store : Bool) : Program := mkProg
  { name := if store then "prefixLoop" else "sumLoop", params := [0, 1], results := 1, blocks := #[
    -- b0 (entry, dedicated preheader)
    { body := #[], term := .jump ⟨1, [.imm 0, .imm 0]⟩ },
    -- b1 (header): i = v2, acc = v3
    { params := [2, 3], term := .br .ult .w64 (.v 2) (.v 1) ⟨2, []⟩ ⟨8, []⟩ },
    -- b2: the empty-array immediate traps (through a relay)
    { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨3, []⟩ ⟨4, []⟩ },
    { term := .jump ⟨7, []⟩, cold := true },
    -- b4: bounds test against the stored length
    { body := #[.assign 4 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
      term := .br .uge .w64 (.v 2) (.v 4) ⟨5, []⟩ ⟨6, []⟩ },
    { term := .jump ⟨7, []⟩, cold := true },
    -- b6: load, accumulate, (store), next
    { body := #[
        .assign 5 (.load .w64 .zero { base := some (.v 0), index := some (2, .eight), disp := 24 }),
        .assign 6 (.bin .add .w64 (.v 3) (.v 5))] ++
        (if store then #[.store .w64 { base := some (.v 0), index := some (2, .eight), disp := 24 } (.v 6)]
         else #[]) ++
        #[.assign 7 (.bin .add .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { term := .trap, cold := true },
    { term := .ret [.v 3] }] }

/-- The writing loop (the producer's profitability condition holds). -/
def sumLoop : Program := arrayLoop true

/-- The read-only loop (a search-like loop: the producer leaves it). -/
def scanLoop : Program := arrayLoop false

/-- The writing loop with `k ≥ 1` extra hot relay blocks on its back path (a loop of `4 + k`
blocks; the two trap relays are cold and outside the loop). -/
def longArrayLoop (k : Nat) : Program :=
  match (arrayLoop true).funcs[0]? with
  | none => arrayLoop true
  | some F =>
    let n := F.blocks.size
    let relay (i : Nat) : Block :=
      { term := if i + 1 < k then .jump ⟨n + i + 1, []⟩ else .jump ⟨1, [.v 7, .v 6]⟩ }
    match F.blocks[6]? with
    | none => arrayLoop true
    | some b6 =>
      mkProg { F with blocks :=
        (F.blocks.set! 6 { b6 with term := .jump ⟨n, []⟩ }) ++ ((List.range k).map relay).toArray }

/-- The same loop without the empty-array test (nothing to unswitch). -/
def plainLoop : Program := mkProg
  { name := "plainLoop", params := [0, 1], results := 1, blocks := #[
    { body := #[], term := .jump ⟨1, [.imm 0, .imm 0]⟩ },
    { params := [2, 3], term := .br .ult .w64 (.v 2) (.v 1) ⟨2, []⟩ ⟨3, []⟩ },
    { body := #[
        .assign 5 (.load .w64 .zero { base := some (.v 0), index := some (2, .eight), disp := 24 }),
        .assign 6 (.bin .add .w64 (.v 3) (.v 5)),
        .assign 7 (.bin .add .w64 (.v 2) (.imm 1))]
      term := .jump ⟨1, [.v 7, .v 6]⟩ },
    { term := .ret [.v 3] }] }

private def heap : Word := IxCCTests.Lir.Region.heap

/-- Inputs: arrays at two heap addresses, the empty-array immediate `1`, and empty loops. -/
private def inputs : List (List Word) :=
  [[heap, 0], [heap, 1], [heap, 3], [heap + 64, 5], [1, 0], [1, 2], [heap, 7]]

private def need (cond : Bool) (label : String) : IO Unit := do
  unless cond do throw (IO.userError s!"TagUnswitch test failed: {label}")

/-- Replace the guard `br tz (.v arr) 1 t f` of block `b` by `t'`. -/
private def mutateGuard (q : Program) (b : Label) (mk : Edge → Edge → Term) : Program :=
  match q.funcs[0]? with
  | none => q
  | some G =>
    match G.blocks[b]? with
    | some blk =>
      match blk.term with
      | .br .tz .w64 (.v _) (.imm 1) t f =>
        { q with funcs := q.funcs.set! 0 { G with blocks := G.blocks.set! b { blk with term := mk t f } } }
      | _ => q
    | none => q

/-- Count `br tnz/tz v, 1` terminators testing `v` in blocks `≥ from`. -/
private def tagTestsFrom (G : Func) (v : VReg) (from_ : Nat) : Nat :=
  (List.range G.blocks.size).foldl (init := 0) fun n b =>
    if b < from_ then n
    else match G.blocks[b]? with
      | some blk =>
        match TagUnswitch.tagTest? blk.term with
        | some a => if a == v then n + 1 else n
        | none => n
      | none => n

/-- Straight-line call-free function whose entry tests `v1`'s pointer tag (`b0`), followed by
repeated tag tests on `v0` and `v1` with stores into `v0`. -/
private def straightLineArrays : Program :=
  let blocks : Array Block := #[
    { term := .br .tnz .w64 (.v 1) (.imm 1) ⟨1, []⟩ ⟨2, []⟩ },
    { term := .jump ⟨3, [.imm 1]⟩ },
    { body := #[.assign 2 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
      term := .jump ⟨3, [.v 2]⟩ },
    { params := [3], term := .br .tnz .w64 (.v 0) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
    { term := .jump ⟨6, [.imm 0]⟩ },
    { body := #[
        .store .w32 { base := some (.v 0), disp := 24 } (.imm 7),
        .assign 4 (.load .w32 .zero { base := some (.v 0), disp := 24 })]
      term := .jump ⟨6, [.v 4]⟩ },
    { params := [5], term := .br .tnz .w64 (.v 0) (.imm 1) ⟨7, []⟩ ⟨8, []⟩ },
    { term := .jump ⟨9, [.imm 0]⟩ },
    { body := #[
        .store .w32 { base := some (.v 0), disp := 28 } (.imm 9),
        .assign 6 (.load .w32 .zero { base := some (.v 0), disp := 28 })]
      term := .jump ⟨9, [.v 6]⟩ },
    { params := [7], term := .br .tnz .w64 (.v 0) (.imm 1) ⟨10, []⟩ ⟨11, []⟩ },
    { term := .jump ⟨12, [.imm 0]⟩ },
    { body := #[.assign 8 (.load .w32 .zero { base := some (.v 0), disp := 24 })]
      term := .jump ⟨12, [.v 8]⟩ },
    { params := [9], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨13, []⟩ ⟨14, []⟩ },
    { term := .jump ⟨15, [.imm 0]⟩ },
    { body := #[.assign 10 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
      term := .jump ⟨15, [.v 10]⟩ },
    { params := [11],
      body := #[
        .assign 12 (.bin .add .w64 (.v 3) (.v 5)),
        .assign 13 (.bin .add .w64 (.v 12) (.v 7)),
        .assign 14 (.bin .add .w64 (.v 13) (.v 9)),
        .assign 15 (.bin .add .w64 (.v 14) (.v 11))]
      term := .ret [.v 15] }]
  { funcs := #[{ name := "straight_arrays", params := [0, 1], results := 1, blocks }], main := 0 }

/-- Three-array odd-IV limb-addition kernel (`dst[i] = src1[i] + src2[i]` for `i < n`), matching
the post-`Lir.Opt.run` shape with per-iteration tag checks, `[arr + 8]` header reloads, raw trap
bounds checks on `src1`/`src2`, and tagged store-bounds check on `dst`. -/
private def threeArrayAddLoop : Program :=
  -- params: v0=dst, v1=src1, v2=src2, v3=taggedN (odd), v4=initI (odd)
  let blocks : Array Block := #[
    { body := #[.assign 20 (.bin .and .w64 (.v 3) (.v 4))]
      term := .br .tnz .w64 (.v 20) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
    { term := .ret [.v 0] },
    { term := .jump ⟨3, [.v 4, .imm 0]⟩ },
    { params := [5, 6], term := .br .ult .w64 (.v 5) (.v 3) ⟨5, []⟩ ⟨4, []⟩ },
    { term := .ret [.v 6] },
    { body := #[.assign 7 (.bin .shr .w64 (.v 5) (.imm 1))]
      term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, []⟩ ⟨7, []⟩ },
    { term := .trap, cold := true },
    { body := #[.assign 8 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
      term := .br .uge .w64 (.v 7) (.v 8) ⟨8, []⟩ ⟨9, []⟩ },
    { term := .trap, cold := true },
    { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨10, []⟩ ⟨11, []⟩ },
    { term := .trap, cold := true },
    { body := #[.assign 9 (.load .w64 .zero { base := some (.v 2), disp := 8 })]
      term := .br .uge .w64 (.v 7) (.v 9) ⟨12, []⟩ ⟨13, []⟩ },
    { term := .trap, cold := true },
    { body := #[
        .assign 10 (.load .w64 .zero { base := some (.v 1), index := some (7, .eight), disp := 24 }),
        .assign 11 (.load .w64 .zero { base := some (.v 2), index := some (7, .eight), disp := 24 }),
        .limb 12 13 (.addCarry64 (.v 10) (.v 11) (.v 6))]
      term := .br .tnz .w64 (.v 0) (.imm 1) ⟨14, []⟩ ⟨15, []⟩ },
    { term := .jump ⟨16, [.imm 1]⟩ },
    { body := #[
        .assign 14 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
        .assign 15 (.addr { base := some (.v 14), index := some (14, .one), disp := 1 })]
      term := .jump ⟨16, [.v 15]⟩ },
    { params := [16], term := .br .ult .w64 (.v 5) (.v 16) ⟨17, []⟩ ⟨18, []⟩ },
    { body := #[
        .store .w64 { base := some (.v 0), index := some (7, .eight), disp := 24 } (.v 12),
        .assign 17 (.bin .add .w64 (.v 5) (.imm 2))]
      term := .jump ⟨3, [.v 17, .v 13]⟩ },
    { body := #[.assign 18 (.bin .add .w64 (.v 5) (.imm 2))]
      term := .jump ⟨3, [.v 18, .v 13]⟩ }]
  { funcs := #[{ name := "three_arr_add", params := [0, 1, 2, 3, 4], results := 1, blocks }], main := 0 }

def run : IO Unit := do
  let p := sumLoop
  need p.wellFormed "the source loop is well formed"
  let F := p.funcs[0]!
  -- 1. fires and is accepted
  let q := TagUnswitch.unswitchProgram p
  let G := q.funcs[0]!
  need (G != F) "the producer fires on the array loop"
  need q.wellFormed s!"the unswitched program is well formed: {q.check}"
  need (Lir.Opt.check p q) "Lir.Opt.check accepts the unswitched program"
  need (checkFuncWithPlan F G (inferFuncPlan F G)) "checkFuncWithPlan accepts it"
  need ((Lir.Opt.validateCert p q).toOption.isSome) "validateCert accepts it"
  -- the guard sits in the preheader (block 0); the copy (appended) has no tag test left
  let guarded := match G.blocks[0]!.term with
    | .br .tz .w64 (.v 0) (.imm 1) _ _ => true
    | _ => false
  need guarded "block 0 ends in the guard `br tz v0, 1`"
  -- the copy is appended after the original blocks (moved up by the inserted relay)
  need (tagTestsFrom G 0 (F.blocks.size + 1) == 0) "the fast copy no longer tests the tag"
  need (evalDigests p inputs == evalDigests q inputs) "Lir.eval agrees on every input"
  IO.println s!"  [ok] fires on an array loop: {F.blocks.size} → {G.blocks.size} blocks, validator accepts, eval parity on {inputs.length} inputs"
  -- 2. wrong variants are rejected by the validator
  let dropped := mutateGuard q 0 fun t _ => .jump t
  need (dropped != q) "mutant 1 built"
  need (!Lir.Opt.check p dropped) "the validator rejects the guard dropped"
  need (evalDigests p inputs != evalDigests dropped inputs) "the guard-dropped variant is wrong (eval differs on the immediate)"
  let wrongReg := mutateGuard q 0 fun t f => .br .tz .w64 (.v 1) (.imm 1) t f
  need (wrongReg != q) "mutant 2 built"
  need (!Lir.Opt.check p wrongReg) "the validator rejects a guard on another register"
  let inverted := mutateGuard q 0 fun t f => .br .tnz .w64 (.v 0) (.imm 1) t f
  need (inverted != q) "mutant 3 built"
  need (!Lir.Opt.check p inverted) "the validator rejects an inverted guard"
  IO.println "  [ok] 3/3 wrong variants (guard dropped, wrong register, inverted) rejected by Lir.Opt.check"
  -- 3. nothing to do
  let p2 := plainLoop
  need p2.wellFormed "the plain loop is well formed"
  need (TagUnswitch.unswitchProgram p2 == p2) "a loop without an array tag test is unchanged"
  IO.println "  [ok] a loop without an empty-array test is left unchanged"
  let p3 := scanLoop
  need p3.wellFormed "the read-only loop is well formed"
  need (TagUnswitch.unswitchProgram p3 == p3) "a read-only array loop is unchanged (profitability)"
  IO.println "  [ok] a read-only array loop (no store into a guarded array) is left unchanged"
  -- 4. a loop longer than 32 blocks but within the hot-block cap qualifies; one beyond it does not
  let pL := longArrayLoop 40
  need pL.wellFormed "the long loop is well formed"
  let qL := TagUnswitch.unswitchProgram pL
  need (qL != pL) "the producer fires on a 44-block loop"
  need qL.wellFormed "the unswitched long loop is well formed"
  need (Lir.Opt.check pL qL) "Lir.Opt.check accepts the unswitched long loop"
  need (evalDigests pL inputs == evalDigests qL inputs) "Lir.eval agrees on the long loop"
  let pXL := longArrayLoop 100
  need pXL.wellFormed "the very long loop is well formed"
  need (TagUnswitch.unswitchProgram pXL == pXL) "a loop over the hot-block cap is unchanged"
  IO.println "  [ok] a 44-block loop is unswitched (validator accepts, eval parity); a 104-block loop is left unchanged"
  -- 5. straight-line entry pointer-tag + base-disjointness unswitching + negative control
  let pS := straightLineArrays
  need pS.wellFormed "straight-line entry source is well formed"
  let qS := TagUnswitch.unswitchProgram pS
  let gS := qS.funcs[0]!
  need (gS != pS.funcs[0]!) "straight-line entry unswitching fires"
  need qS.wellFormed s!"straight-line entry result is well formed: {qS.check}"
  need (Lir.Opt.check pS qS) "Lir.Opt.check accepts straight-line entry unswitching"
  need ((Lir.Opt.validateCert pS qS).toOption.isSome) "validateCert accepts straight-line entry unswitching"
  let fastFromS := pS.funcs[0]!.blocks.size + 6
  need (tagTestsFrom gS 0 fastFromS == 0) "straight-line fast copy drops v0 tag tests"
  need (tagTestsFrom gS 1 fastFromS == 0) "straight-line fast copy drops v1 tag tests"
  let hdrLoadsFastS := (gS.blocks.toList.drop fastFromS).foldl (init := 0) fun acc blk =>
    acc + blk.body.toList.countP fun
      | .assign _ (.load .w64 .zero { base := some (.v 1), index := none, disp := 8 }) => true
      | _ => false
  need (hdrLoadsFastS == 1) s!"straight-line fast copy eliminates second [v1+8] reload (got {hdrLoadsFastS})"
  let sInputs : List (List Word) := [[heap, heap], [heap, heap + 64], [heap, 1], [1, heap], [1, 1]]
  need (evalDigests pS sInputs == evalDigests qS sInputs) "Lir.eval parity on straight-line entry unswitching"
  let sDropped := mutateGuard qS 1 fun t _ => .jump t
  need (sDropped != qS) "straight-line guard-dropped mutant built"
  need (!Lir.Opt.check pS sDropped) "validator rejects straight-line guard dropped"
  need (evalDigests pS sInputs != evalDigests sDropped sInputs) "straight-line guard-dropped mutant wrong under eval"
  IO.println "  [ok] straight-line entry unswitching + disjointness: fast copy drops all tag tests & duplicate header loads"
  -- 6. 3-array limb loop: tag unswitching + iter-0 peel + disjointness/BCE versioning end-to-end
  let p3A := threeArrayAddLoop
  need p3A.wellFormed s!"3-array loop source well formed ({p3A.check})"
  let q3A := TagUnswitch.unswitchProgram p3A
  let g3A := q3A.funcs[0]!
  need (g3A != p3A.funcs[0]!) "3-array loop unswitching + peeling fires"
  need q3A.wellFormed s!"3-array loop result well formed ({q3A.check})"
  need (Lir.Opt.check p3A q3A) "Lir.Opt.check accepts 3-array peeled+BCE loop against unoptimized source"
  need ((Lir.Opt.validateCert p3A q3A).toOption.isSome) "validateCert accepts 3-array peeled+BCE loop"
  -- Confirm the innermost peeled fast loop has 0 header loads and 0 traps!
  let hs3A := TagUnswitch.loopHeaders g3A
  let hasCleanFastLoop := hs3A.any fun h =>
    let doms := g3A.dominators
    let preds := g3A.preds
    let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
    let lnodes := Lir.Opt.naturalLoopNodes g3A.blocks.size preds h backs
    let lblks := (lnodes.toList.map Prod.fst).filterMap fun b => g3A.blocks[b]?
    let hasHdr := lblks.any fun blk => blk.body.any fun
      | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => true
      | _ => false
    let hasTrap := lblks.any fun blk => match blk.term with | .trap => true | _ => false
    let hasTag := lblks.any fun blk => (TagUnswitch.tagTest? blk.term).isSome
    !hasHdr && !hasTrap && !hasTag
  need hasCleanFastLoop "3-array fast loop has 0 header reloads, 0 traps, and 0 tag tests"
  -- Parity on distinct arrays, aliased arrays, zero-trip, 1-trip, and multi-trip
  let a0 : Word := heap
  let a1 : Word := heap + 128
  let a2 : Word := heap + 256
  let w64 (m : X86.Memory) (a v : Word) : X86.Memory :=
    match m.write? .w64 a v with | .ok m' => m' | .error _ => m
  let m3A : X86.Memory :=
    let m0 := IxCCTests.Lir.Region.initial 0
    let m1 := w64 (w64 (w64 m0 (a0 + 8) 4) (a1 + 8) 4) (a2 + 8) 4
    let m2 := w64 (w64 (w64 m1 (a1 + 24) 10) (a1 + 32) 20) (a1 + 40) 30
    w64 (w64 (w64 m2 (a2 + 24) 1) (a2 + 32) 2) (a2 + 40) 3
  let evalWith (p : Program) (args : List Word) :=
    digest (Lir.eval p 4000 args m3A IxCCTests.Lir.Region.ctx)
  let aInputs : List (List Word) :=
    [[a0, a1, a2, 7, 1], [a0, a1, a2, 3, 1], [a0, a1, a2, 1, 1],
     [a0, a0, a2, 7, 1], [a0, a1, a0, 7, 1], [1, a1, a2, 7, 1]]
  need (aInputs.all fun args => evalWith p3A args == evalWith q3A args)
    "3-array loop Lir.eval parity on distinct, aliased, 0-trip, 1-trip, and empty inputs"
  IO.println s!"  [ok] 3-array limb loop: {p3A.funcs[0]!.blocks.size} → {g3A.blocks.size} blocks, fast loop has 0 hdr loads/0 traps/0 tag checks, validator accepts, eval parity"
  let hasCleanLoop (G : Func) : Bool :=
    (TagUnswitch.loopHeaders G).any fun h =>
      let doms := G.dominators
      let preds := G.preds
      let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
      let lnodes := Lir.Opt.naturalLoopNodes G.blocks.size preds h backs
      let lblks := (lnodes.toList.map Prod.fst).filterMap fun b => G.blocks[b]?
      let hasHdr := lblks.any fun blk => blk.body.any fun
        | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => true
        | _ => false
      let hasTrap := lblks.any fun blk => match blk.term with | .trap => true | _ => false
      let hasTag := lblks.any fun blk => (TagUnswitch.tagTest? blk.term).isSome
      let hasOvf := lblks.any fun blk => match blk.term with | .brOvf .. => true | _ => false
      !hasHdr && !hasTrap && !hasTag && !hasOvf
  -- 7. Two-ByteArray loop (`scale = .one`, `diffBaseDisjoint` sh=0)
  let mkProgNoCrit (f : Func) : Program := mkProg f.splitCriticalEdges
  let byteXorLoop : Program := mkProgNoCrit
    { name := "byte_xor", params := [0, 1, 2], results := 1, blocks := #[
      -- v0=dst, v1=src, v2=initI (odd), lim=9 (4 bytes)
      { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 0] },
      { term := .jump ⟨3, [.v 2]⟩ },
      { params := [3], term := .br .ult .w64 (.v 3) (.imm 9) ⟨5, []⟩ ⟨4, []⟩ },
      { term := .ret [.v 0] },
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨6, []⟩ ⟨7, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 4 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .assign 5 (.addr { base := some (.v 4), index := some (4, .one), disp := 1 })]
        term := .br .uge .w64 (.v 3) (.v 5) ⟨6, []⟩ ⟨8, []⟩ },
      { body := #[
          .assign 6 (.bin .shr .w64 (.v 3) (.imm 1)),
          .assign 7 (.load .w8 .zero { base := some (.v 0), index := some (6, .one), disp := 24 })]
        term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, []⟩ ⟨9, []⟩ },
      { body := #[
          .assign 8 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
          .assign 9 (.addr { base := some (.v 8), index := some (8, .one), disp := 1 })]
        term := .br .ult .w64 (.v 3) (.v 9) ⟨10, []⟩ ⟨6, []⟩ },
      { body := #[
          .assign 10 (.load .w8 .zero { base := some (.v 1), index := some (6, .one), disp := 24 }),
          .assign 11 (.bin .xor .w8 (.v 7) (.v 10)),
          .assign 12 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
        term := .br .uge .w64 (.v 6) (.v 12) ⟨6, []⟩ ⟨11, []⟩ },
      { body := #[
          .store .w8 { base := some (.v 0), index := some (6, .one), disp := 24 } (.v 11),
          .assign 13 (.bin .add .w64 (.v 3) (.imm 2))]
        term := .jump ⟨3, [.v 13]⟩ }] }
  need byteXorLoop.wellFormed s!"byte_xor source well formed ({byteXorLoop.check})"
  let qByte := TagUnswitch.unswitchProgram byteXorLoop
  need qByte.wellFormed s!"byte_xor opt well formed ({qByte.check})"
  need (Lir.Opt.check byteXorLoop qByte) "Lir.Opt.check accepts 2-ByteArray peeled+BCE loop"
  need (hasCleanLoop qByte.funcs[0]!) "2-ByteArray fast loop has 0 hdr loads/0 traps/0 tag checks"
  let bInputs : List (List Word) := [[a0, a1, 1], [a0, a0, 1], [a0, a1, 7], [a0, a1, 9], [1, a1, 1]]
  need (bInputs.all fun args => evalWith byteXorLoop args == evalWith qByte args)
    "2-ByteArray loop eval parity on distinct, aliased, 1-trip, 0-trip, empty"
  IO.println "  [ok] 2-ByteArray loop: diffBaseDisjoint sh=0 + peelAndBceFastLoops, 0 hdr loads/0 traps, eval parity"
  -- 8. Header-loaded limit + offset-indexed limb loop (`dst[off + i] += src[i]`, `addMul1In` shape)
  let offsetAddMulLoop : Program := mkProgNoCrit
    { name := "offset_addmul", params := [0, 1, 2, 3, 4], results := 1, blocks := #[
      -- v0=dst, v1=off (odd), v2=src, v3=initI (odd), v4=carry
      { term := .br .tnz .w64 (.v 3) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 0] },
      { term := .jump ⟨3, [.v 3, .v 4]⟩ },
      -- b3 (header): load [src+8], check iv < 2*src.len + 1
      { params := [5, 6]
        term := .br .tnz .w64 (.v 2) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
      { term := .ret [.v 0] },
      { body := #[
          .assign 7 (.load .w64 .zero { base := some (.v 2), disp := 8 }),
          .assign 8 (.addr { base := some (.v 7), index := some (7, .one), disp := 1 })]
        term := .br .ult .w64 (.v 5) (.v 8) ⟨6, []⟩ ⟨4, []⟩ },
      -- b6: dstIdx = off + (iv - 1)
      { body := #[.assign 9 (.bin .sub .w64 (.v 5) (.imm 1))]
        term := .brOvf .addC 10 (.v 1) (.v 9) ⟨8, []⟩ ⟨7, []⟩ },
      { term := .fail .natOverflow, cold := true },
      -- b8: check dst tag & dstIdx < 2*dst.len + 1 & (dstIdx >>> 1) < dst.len
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨4, []⟩ ⟨9, []⟩ },
      { body := #[
          .assign 11 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .assign 12 (.addr { base := some (.v 11), index := some (11, .one), disp := 1 })]
        term := .br .ult .w64 (.v 10) (.v 12) ⟨10, []⟩ ⟨4, []⟩ },
      { body := #[.assign 13 (.bin .shr .w64 (.v 10) (.imm 1))]
        term := .br .uge .w64 (.v 13) (.v 11) ⟨11, []⟩ ⟨12, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 14 (.bin .shr .w64 (.v 5) (.imm 1)),
          .assign 15 (.load .w64 .zero { base := some (.v 0), index := some (13, .eight), disp := 24 }),
          .assign 16 (.load .w64 .zero { base := some (.v 2), index := some (14, .eight), disp := 24 }),
          .limb 17 18 (.addCarry64 (.v 15) (.v 16) (.v 6)),
          .store .w64 { base := some (.v 0), index := some (13, .eight), disp := 24 } (.v 17),
          .assign 19 (.bin .add .w64 (.v 5) (.imm 2))]
        term := .jump ⟨3, [.v 19, .v 18]⟩ }] }
  need offsetAddMulLoop.wellFormed s!"offset_addmul source well formed ({offsetAddMulLoop.check})"
  let qOff := TagUnswitch.unswitchProgram offsetAddMulLoop
  need qOff.wellFormed s!"offset_addmul opt well formed ({qOff.check})"
  need (Lir.Opt.check offsetAddMulLoop qOff) "Lir.Opt.check accepts offset-indexed header-limit loop"
  need (hasCleanLoop qOff.funcs[0]!) "offset-indexed fast loop has 0 hdr loads/0 traps/0 tag checks/0 brOvf"
  let mOff : X86.Memory :=
    let m0 := w64 (w64 m3A (a0 + 8) 6) (a1 + 8) 3
    w64 (w64 m0 (a0 + 24) 100) (a0 + 32) 200
  let evalOff (p : Program) (args : List Word) :=
    digest (Lir.eval p 4000 args mOff IxCCTests.Lir.Region.ctx)
  let oInputs : List (List Word) :=
    [[a0, 3, a1, 1, 0], [a0, 1, a1, 1, 0], [a0, 7, a1, 1, 0],
     [a0, 3, a0, 1, 0], [1, 3, a1, 1, 0], [a0, 2, a1, 1, 0]]
  need (oInputs.all fun args => evalOff offsetAddMulLoop args == evalOff qOff args)
    "offset-indexed loop eval parity on in-bounds, OOB, aliased, empty, even-off"
  IO.println "  [ok] offset-indexed + header-loaded limit loop: 0 hdr loads/0 traps/0 tag checks/0 brOvf, eval parity"
  -- 9. Constant-offset multi-store loop (`unswitchCore` disjGuards + narrow `load.8 & 255` elision)
  let constDisjRoundLoop : Program := mkProgNoCrit
    { name := "const_disj_round", params := [0, 1, 2], results := 1, blocks := #[
      { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 0] },
      { term := .jump ⟨3, [.imm 1]⟩ },
      { params := [3], term := .br .ult .w64 (.v 3) (.v 2) ⟨5, []⟩ ⟨4, []⟩ },
      { term := .ret [.v 0] },
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨6, []⟩ ⟨7, []⟩ },
      { term := .trap, cold := true },
      { body := #[.assign 4 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
        term := .br .uge .w64 (.imm 1) (.v 4) ⟨6, []⟩ ⟨8, []⟩ },
      { term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, []⟩ ⟨9, []⟩ },
      { body := #[.assign 5 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
        term := .br .uge .w64 (.imm 0) (.v 5) ⟨6, []⟩ ⟨10, []⟩ },
      { body := #[
          .assign 6 (.load .w8 .zero { base := some (.v 1), disp := 24 }),
          .assign 7 (.bin .and .w64 (.v 6) (.imm 255)),
          .store .w8 { base := some (.v 0), disp := 24 } (.v 7),
          .assign 8 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
        term := .br .uge .w64 (.imm 1) (.v 8) ⟨6, []⟩ ⟨11, []⟩ },
      { body := #[
          .assign 9 (.load .w8 .zero { base := some (.v 1), disp := 25 }),
          .assign 10 (.bin .and .w64 (.v 9) (.imm 255)),
          .assign 11 (.bin .xor .w64 (.v 7) (.v 10)),
          .store .w8 { base := some (.v 0), disp := 25 } (.v 11),
          .assign 12 (.bin .add .w64 (.v 3) (.imm 2))]
        term := .jump ⟨3, [.v 12]⟩ }] }
  need constDisjRoundLoop.wellFormed s!"const_disj_round source well formed ({constDisjRoundLoop.check})"
  let qConstU := TagUnswitch.unswitchProgram constDisjRoundLoop
  need qConstU.wellFormed s!"const_disj_round unswitch well formed ({qConstU.check})"
  need (Lir.Opt.check constDisjRoundLoop qConstU) "Lir.Opt.check accepts const-offset disjGuards + mask-elim loop"
  let qConst := Lir.Opt.run constDisjRoundLoop
  need qConst.wellFormed s!"const_disj_round opt well formed ({qConst.check})"
  let hasReducedConstLoop (G : Func) : Bool :=
    let doms := G.dominators
    let preds := G.preds
    (TagUnswitch.loopHeaders G).any fun h =>
      let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
      let lnodes := Lir.Opt.naturalLoopNodes G.blocks.size preds h backs
      let lblks := (lnodes.toList.map Prod.fst).filterMap fun b => G.blocks[b]?
      let hdrCount := lblks.foldl (init := 0) fun acc blk =>
        acc + blk.body.foldl (init := 0) (fun n s => match s with
          | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => n + 1
          | _ => n)
      let hasMask255 := lblks.any fun blk => blk.body.any fun
        | .assign _ (.bin .and .w64 _ (.imm 255)) => true
        | _ => false
      hdrCount ≤ 2 && !hasMask255
  need (hasReducedConstLoop qConstU.funcs[0]! && hasReducedConstLoop qConst.funcs[0]!)
    "const-offset fast loop eliminates second src header reload and `& 255` masks"
  let cInputs : List (List Word) := [[a0, a1, 5], [a0, a0, 5], [1, a1, 5], [a0, a1, 1]]
  need (cInputs.all fun args => evalWith constDisjRoundLoop args == evalWith qConst args)
    "const-offset disjGuards loop eval parity on distinct, aliased, empty, 0-trip"
  IO.println "  [ok] const-offset disjGuards + narrow load `& 255` elision, eval parity"
  -- 10. Multi-array writing loop with invariant array block params (`licmPureFunc` + `Licm` defer + `TagUnswitch`)
  let invParamLoop : Program := mkProgNoCrit
    { name := "inv_param_loop", params := [0, 1, 2], results := 1, blocks := #[
      { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 0] },
      { term := .jump ⟨3, [.v 0, .v 1, .v 2]⟩ },
      { params := [3, 4, 5], term := .br .tnz .w64 (.v 4) (.imm 1) ⟨4, []⟩ ⟨5, []⟩ },
      { term := .ret [.v 3] },
      { body := #[
          .assign 6 (.load .w64 .zero { base := some (.v 4), disp := 8 }),
          .assign 7 (.addr { base := some (.v 6), index := some (6, .one), disp := 1 })]
        term := .br .ult .w64 (.v 5) (.v 7) ⟨6, []⟩ ⟨4, []⟩ },
      { term := .br .tnz .w64 (.v 3) (.imm 1) ⟨7, []⟩ ⟨8, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 8 (.load .w64 .zero { base := some (.v 3), disp := 8 }),
          .assign 9 (.bin .shr .w64 (.v 5) (.imm 1))]
        term := .br .uge .w64 (.v 9) (.v 8) ⟨7, []⟩ ⟨9, []⟩ },
      { body := #[
          .assign 10 (.load .w64 .zero { base := some (.v 4), index := some (9, .eight), disp := 24 }),
          .assign 11 (.load .w64 .zero { base := some (.v 3), index := some (9, .eight), disp := 24 }),
          .assign 12 (.bin .add .w64 (.v 10) (.v 11)),
          .store .w64 { base := some (.v 3), index := some (9, .eight), disp := 24 } (.v 12),
          .assign 13 (.bin .add .w64 (.v 5) (.imm 2))]
        term := .jump ⟨3, [.v 3, .v 4, .v 13]⟩ }] }
  need invParamLoop.wellFormed s!"inv_param_loop source well formed ({invParamLoop.check})"
  let qInv := Lir.Opt.run invParamLoop
  need qInv.wellFormed s!"inv_param_loop opt well formed ({qInv.check})"
  need (hasCleanLoop qInv.funcs[0]!) "invariant-param multi-array fast loop has 0 hdr loads/0 traps/0 tag checks"
  let iInputs : List (List Word) := [[a0, a1, 1], [a0, a0, 1], [1, a1, 1], [a0, 1, 1], [a0, a1, 9]]
  need (iInputs.all fun args => evalWith invParamLoop args == evalWith qInv args)
    "invariant-param multi-array loop eval parity on distinct, aliased, empty, 0-trip"
  IO.println "  [ok] invariant-param multi-array writing loop: full Lir.Opt.run 0 hdr loads/0 traps/0 tag checks, eval parity"

  -- 11. Full Lir.Opt.run: 2-array limb addCarry64 loop → BCE + 4× strip-mine straight-line block
  let addCarryLimbLoop : Program := mkProgNoCrit
    { name := "add_carry_limb", params := [0, 1, 2, 3], results := 1, blocks := #[
      -- v0=dst, v1=src, v2=lim (odd), v3=carry
      { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 3] },
      { term := .jump ⟨3, [.imm 1, .v 3]⟩ },
      { params := [4, 5], term := .br .ult .w64 (.v 4) (.v 2) ⟨5, []⟩ ⟨4, []⟩ },
      { term := .ret [.v 5] },
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨6, []⟩ ⟨7, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 6 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .assign 7 (.bin .shr .w64 (.v 4) (.imm 1))]
        term := .br .uge .w64 (.v 7) (.v 6) ⟨6, []⟩ ⟨8, []⟩ },
      { term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, []⟩ ⟨9, []⟩ },
      { body := #[.assign 8 (.load .w64 .zero { base := some (.v 1), disp := 8 })]
        term := .br .uge .w64 (.v 7) (.v 8) ⟨6, []⟩ ⟨10, []⟩ },
      { body := #[
          .assign 9 (.load .w64 .zero { base := some (.v 0), index := some (7, .eight), disp := 24 }),
          .assign 10 (.load .w64 .zero { base := some (.v 1), index := some (7, .eight), disp := 24 }),
          .limb 11 12 (.addCarry64 (.v 9) (.v 10) (.v 5)),
          .store .w64 { base := some (.v 0), index := some (7, .eight), disp := 24 } (.v 11),
          .assign 13 (.bin .add .w64 (.v 4) (.imm 2))]
        term := .jump ⟨3, [.v 13, .v 12]⟩ }] }
  need addCarryLimbLoop.wellFormed s!"add_carry_limb source well formed ({addCarryLimbLoop.check})"
  let qAC := Lir.Opt.run addCarryLimbLoop
  need qAC.wellFormed s!"add_carry_limb opt well formed ({qAC.check})"
  let gAC := qAC.funcs[0]!
  let has4xStraightLineAddCarry (G : Func) : Bool :=
    let doms := G.dominators
    let preds := G.preds
    (TagUnswitch.loopHeaders G).any fun h =>
      let backs := (preds[h]?.getD []).filter fun b => Lir.Func.dominates doms h b
      let lnodes := Lir.Opt.naturalLoopNodes G.blocks.size preds h backs
      let lblks := (lnodes.toList.map Prod.fst).filterMap fun b => G.blocks[b]?
      lblks.length == 2 &&
      lblks.any fun blk =>
        let nAdc := blk.body.toList.countP fun
          | .limb _ _ (.addCarry64 ..) => true | _ => false
        let nShr := blk.body.toList.countP fun
          | .assign _ (.bin .shr .w64 _ (.imm 1)) => true | _ => false
        let nHdr := blk.body.toList.countP fun
          | .assign _ (.load .w64 .zero { base := some (.v _), index := none, disp := 8 }) => true | _ => false
        let hasDisp48 := blk.body.any fun
          | .store .w64 { base := some (.v _), index := some (_, .eight), disp := 48 } _ => true | _ => false
        nAdc == 4 && nShr ≤ 1 && nHdr == 0 && hasDisp48
  need (has4xStraightLineAddCarry gAC)
    s!"add_carry_limb 4x strip-mine did not produce 1 straight-line 4-addCarry block (blocks={gAC.blocks.size})"
  let m12 : X86.Memory :=
    let b0 := w64 (w64 (IxCCTests.Lir.Region.initial 0) (a0 + 8) 12) (a1 + 8) 12
    (List.range 12).foldl (init := b0) fun m i =>
      let off := UInt64.ofNat (24 + i * 8)
      w64 (w64 m (a0 + off) (UInt64.ofNat (100 + i))) (a1 + off) (UInt64.ofNat (0xFFFFFFFFFFFFFFFC + i))
  let eval12 (p : Program) (args : List Word) :=
    digest (Lir.eval p 8000 args m12 IxCCTests.Lir.Region.ctx)
  let acInputs : List (List Word) :=
    [[a0, a1, 1, 0], [a0, a1, 3, 0], [a0, a1, 5, 1], [a0, a1, 7, 0], [a0, a1, 9, 1],
     [a0, a1, 11, 0], [a0, a1, 15, 1], [a0, a1, 17, 0], [a0, a1, 19, 1],
     [a0, a0, 17, 0], [1, a1, 9, 0], [a0, 1, 9, 0]]
  need (acInputs.all fun args => eval12 addCarryLimbLoop args == eval12 qAC args)
    "add_carry_limb 4x strip-mine Lir.eval parity on lengths 0..9, aliased, empty"
  IO.println "  [ok] 4x strip-mine addCarry64 loop: 1 straight-line block with 4 addCarry64, ≤1 shr, disp +24..+48, eval parity"
  -- 12. 3-point stencil loop (`outerLim` + `outerPlus2` + clamped `i-1`/`i+1`, full Lir.Opt.run)
  let stencilLoop : Program := mkProgNoCrit
    { name := "stencil_1d", params := [0, 1, 2, 3], results := 1, blocks := #[
      -- v0=out, v1=inp, v2=lim (odd), v3=outerLim (odd)
      { term := .br .tnz .w64 (.v 2) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ },
      { term := .ret [.v 0] },
      { term := .br .tnz .w64 (.v 3) (.imm 1) ⟨3, []⟩ ⟨1, []⟩ },
      { term := .jump ⟨4, [.imm 1]⟩ },
      -- b4 (header): iv = v4
      { params := [4], term := .br .ult .w64 (.v 4) (.v 2) ⟨6, []⟩ ⟨5, []⟩ },
      { term := .ret [.v 0] },
      -- b6: outerLim check on iv
      { term := .br .ult .w64 (.v 4) (.v 3) ⟨7, []⟩ ⟨5, []⟩ },
      -- b7: inp tag + len check at iv
      { term := .br .tnz .w64 (.v 1) (.imm 1) ⟨8, []⟩ ⟨9, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 5 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
          .assign 6 (.bin .shr .w64 (.v 4) (.imm 1))]
        term := .br .uge .w64 (.v 6) (.v 5) ⟨8, []⟩ ⟨10, []⟩ },
      -- b10: load inp[i], check iv+2 < outerLim and (iv+2)>>>1 < inp.len
      { body := #[
          .assign 7 (.load .w64 .zero { base := some (.v 1), index := some (6, .eight), disp := 24 }),
          .assign 8 (.bin .add .w64 (.v 4) (.imm 2))]
        term := .br .ult .w64 (.v 8) (.v 3) ⟨11, []⟩ ⟨5, []⟩ },
      { body := #[.assign 9 (.bin .shr .w64 (.v 8) (.imm 1))]
        term := .br .uge .w64 (.v 9) (.v 5) ⟨8, []⟩ ⟨12, []⟩ },
      -- b12: load inp[i+1], check out tag + len, store out[i] = inp[i] + inp[i+1]
      { body := #[.assign 10 (.load .w64 .zero { base := some (.v 1), index := some (9, .eight), disp := 24 })]
        term := .br .tnz .w64 (.v 0) (.imm 1) ⟨8, []⟩ ⟨13, []⟩ },
      { body := #[.assign 11 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
        term := .br .uge .w64 (.v 6) (.v 11) ⟨8, []⟩ ⟨14, []⟩ },
      { body := #[
          .assign 12 (.bin .add .w64 (.v 7) (.v 10)),
          .store .w64 { base := some (.v 0), index := some (6, .eight), disp := 24 } (.v 12)]
        term := .jump ⟨4, [.v 8]⟩ }] }
  need stencilLoop.wellFormed s!"stencil_1d source well formed ({stencilLoop.check})"
  let qSt := Lir.Opt.run stencilLoop
  need qSt.wellFormed s!"stencil_1d opt well formed ({qSt.check})"
  need (hasCleanLoop qSt.funcs[0]!)
    s!"stencil_1d outerPlus2 fast loop should have 0 hdr loads/0 traps/0 tag checks (blocks={qSt.funcs[0]!.blocks.size})"
  let stInputs : List (List Word) :=
    [[a0, a1, 1, 23], [a0, a1, 3, 23], [a0, a1, 9, 23], [a0, a1, 17, 23],
     [a0, a1, 17, 11], [a0, a0, 17, 23], [1, a1, 9, 23], [a0, 1, 9, 23]]
  need (stInputs.all fun args => eval12 stencilLoop args == eval12 qSt args)
    "stencil_1d outerPlus2 Lir.eval parity"
  IO.println "  [ok] stencil_1d outerLim + outerPlus2 loop: full Lir.Opt.run clean fast loop + eval parity"
  -- 13. Non-header `br tnz arr, 1 -> b_empty(1) / b_load(2*len+1) -> b_join(lenTag)` loop (`keepNonDom` fix)
  let nonHdrJoinLoop : Program := mkProgNoCrit
    { name := "non_hdr_join", params := [0, 1], results := 1, blocks := #[
      -- v0=dst, v1=src
      { term := .jump ⟨1, [.imm 1]⟩ },
      -- b1 (header): iv = v2; compute src.lenTag via non-header join b4(v5)
      { params := [2], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨2, []⟩ ⟨3, []⟩ },
      { term := .jump ⟨4, [.imm 1]⟩ },
      { body := #[
          .assign 3 (.load .w64 .zero { base := some (.v 1), disp := 8 }),
          .assign 4 (.addr { base := some (.v 3), index := some (3, .one), disp := 1 })]
        term := .jump ⟨4, [.v 4]⟩ },
      -- b4 (non-header join): lenTag = v5
      { params := [5], term := .br .ult .w64 (.v 2) (.v 5) ⟨6, []⟩ ⟨5, []⟩ },
      { term := .ret [.v 0] },
      { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨7, []⟩ ⟨8, []⟩ },
      { term := .trap, cold := true },
      { body := #[
          .assign 6 (.load .w64 .zero { base := some (.v 0), disp := 8 }),
          .assign 7 (.bin .shr .w64 (.v 2) (.imm 1))]
        term := .br .uge .w64 (.v 7) (.v 6) ⟨7, []⟩ ⟨9, []⟩ },
      { body := #[
          .assign 8 (.load .w64 .zero { base := some (.v 0), index := some (7, .eight), disp := 24 }),
          .assign 9 (.load .w64 .zero { base := some (.v 1), index := some (7, .eight), disp := 24 }),
          .assign 10 (.bin .add .w64 (.v 8) (.v 9)),
          .store .w64 { base := some (.v 0), index := some (7, .eight), disp := 24 } (.v 10),
          .assign 11 (.bin .add .w64 (.v 2) (.imm 2))]
        term := .jump ⟨1, [.v 11]⟩ }] }
  need nonHdrJoinLoop.wellFormed s!"non_hdr_join source well formed ({nonHdrJoinLoop.check})"
  let qNJ := Lir.Opt.run nonHdrJoinLoop
  need qNJ.wellFormed s!"non_hdr_join opt well formed ({qNJ.check})"
  need (hasCleanLoop qNJ.funcs[0]!)
    s!"non_hdr_join fast loop should have 0 hdr loads/0 traps/0 tag checks (blocks={qNJ.funcs[0]!.blocks.size})"
  let njInputs : List (List Word) := [[a0, a1], [a0, a0], [1, a1], [a0, 1]]
  need (njInputs.all fun args => eval12 nonHdrJoinLoop args == eval12 qNJ args)
    "non_hdr_join Lir.eval parity"
  IO.println "  [ok] non-header join lenTag loop: full Lir.Opt.run clean fast loop + eval parity"

end IxCCTests.Lir.Opt.TagUnswitch
