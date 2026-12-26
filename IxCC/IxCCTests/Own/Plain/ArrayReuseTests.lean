import IxCC.Own.Plain.Live
import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Proof.Array.Sound
import IxCC.Lir.Semantics
import IxCCTests.GuardRunner

/-! # Constructor `reset`/`reuse` in Array-Using Programs (`IxCCTests.Own.Plain.ArrayReuseTests`)

End-to-end verification of constructor `reset`/`reuse` (and `resetU`/`reuseU`) alongside packed
(`UInt32`/`UInt64`) and boxed arrays through `ArrayPublic.lower` (`ArrayNative` + `ArrayInline`):
1. Axiom fences for `ArrayInline.inlineProgram_sim`, `UnifiedAllocatorReady.inPlace_unified`,
   `arr_physical_reset`, `arr_physical_reuse`, `arr_public_entry_eval_sim`, and
   `arr_object_call_sound`.
2. Compile-time IR checks proving `Live.liveMapFull` emits live `.reset`/`.reuse` (both dynamic
   and `@unique`-specialized `resetU`/`reuseU`), `ArrayPublic.lower` accepts and compiles them,
   and `ArrayInline.inlineProgram` fuses constructor `reset`/`reuse` inline (0 hot wrapper calls).
3. Runtime `Lir.eval` vs `Fir.run` semantic parity + bump-pointer allocation measurement across:
   - Fixture 1: `Array UInt32` + `Pair (Array UInt32) UInt32` in-place loop (packed `.w32`
     `arrSet` + fused `reset`/`reuse` with O(1) flat heap bump across `N = 1` vs `N = 20`);
   - Fixture 2: `Array UInt32` + `List Nat` in-place `cons` map reusing every `List.cons` cell
     while reading from a borrowed packed `UInt32` array (`bump(map) == 0` additional bytes);
   - Fixture 3: Boxed `Array (Pair Nat Nat)` + `Pair` state in-place reuse alongside boxed
     `arrGet`/`arrSet` (O(1) flat bump across `N = 1` vs `N = 10`);
   - Fixture 4: `Array UInt64` + 3-field `State3 (Array UInt64) UInt64 UInt64` loop summing
     packed `.w64` elements with raw `.w64` scalar fields auto-boxed into the reused 3-field cell;
   - Fixture 5: Shared-input (`rc = 2`) fallback path on `Pair (Array UInt32) UInt32` updater,
     verifying fresh allocation, original copy preservation (no clobbering), and exact `Fir.run`
     parity;
   - Fixture 6: `cx_drop` cleanly releases returned heap graphs. -/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.Own.Plain.ArrayReuseTests

open IxCC IxCC.Own.Plain IxCC.Cfg.Rc

/-! ## 1. Axiom fences -/

/-- info: 'IxCC.Cfg.Rc.ArrayInline.inlineProgram_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.ArrayInline.inlineProgram_sim

/-- info: 'IxCC.Rt.Rc.Array.UnifiedAllocatorReady.inPlace_unified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.UnifiedAllocatorReady.inPlace_unified

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_physical_reset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_physical_reset

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_physical_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_physical_reuse

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_public_entry_eval_sim

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arr_object_call_sound

/-! ## 2. IR & Runtime Inspection Helpers -/

mutual
private def countCodeResetReuse : Own.Plain.Code → Nat × Nat × Nat × Nat
  | .act _ k | .dropSlot _ k | .ensureUnique _ _ k | .bind _ _ k => countCodeResetReuse k
  | .reset _ _ _ _ uniq k =>
      let (r, ru, u, uu) := countCodeResetReuse k
      (r + 1, ru + (if uniq then 1 else 0), u, uu)
  | .reuse _ _ _ _ uniq k =>
      let (r, ru, u, uu) := countCodeResetReuse k
      (r, ru, u + 1, uu + (if uniq then 1 else 0))
  | .jp _ _ _ _ b c =>
      let (r1, ru1, u1, uu1) := countCodeResetReuse b
      let (r2, ru2, u2, uu2) := countCodeResetReuse c
      (r1 + r2, ru1 + ru2, u1 + u2, uu1 + uu2)
  | .case _ alts dflt =>
      let (r0, ru0, u0, uu0) := match dflt with | some d => countCodeResetReuse d | none => (0, 0, 0, 0)
      let (r1, ru1, u1, uu1) := countAltsResetReuse alts
      (r0 + r1, ru0 + ru1, u0 + u1, uu0 + uu1)
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => (0, 0, 0, 0)

private def countAltsResetReuse : List Own.Plain.Alt → Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0)
  | .mk _ body :: rest =>
      let (r1, ru1, u1, uu1) := countCodeResetReuse body
      let (r2, ru2, u2, uu2) := countAltsResetReuse rest
      (r1 + r2, ru1 + ru2, u1 + u2, uu1 + uu2)
end

private def countProgramResetReuse (bodies : Src.NatMap Own.Plain.Code) (n : Nat) :
    Nat × Nat × Nat × Nat :=
  (List.range n).foldl (init := (0, 0, 0, 0)) fun (r, ru, u, uu) i =>
    match bodies.get? i with
    | none => (r, ru, u, uu)
    | some c =>
        let (r', ru', u', uu') := countCodeResetReuse c
        (r + r', ru + ru', u + u', uu + uu')

private def countHotReuseWrapperCalls (P : Cfg.Rc.Program) (prog : Lir.Program) : Nat :=
  let l : Native.Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let base := ArrayNative.arrReuseBase l
  (List.range P.base.size).foldl (init := 0) fun acc i =>
    match prog.funcs[i]? with
    | none => acc
    | some F =>
        F.blocks.foldl (init := acc) fun acc2 b =>
          if b.cold then acc2 else
          b.body.foldl (init := acc2) fun acc3 s =>
            match s with
            | .call _ g _ => if base ≤ g then acc3 + 1 else acc3
            | _ => acc3

private def testBase : Lir.Word := 0x10000
private def testCtx : Lir.Word := testBase + 64
private def testRegionSize : Nat := 0x10000
private def testBudget : Lir.Word := 0xE0000

private def inTestRegion (a : Lir.Word) : Bool :=
  testBase ≤ a && a < testBase + UInt64.ofNat testRegionSize

private def emptyTestRegion : X86.Memory :=
  { bytes := fun _ => 0, readable := inTestRegion, writable := inTestRegion }

private def readU64 (m : X86.Memory) (addr : Lir.Word) : Lir.Word :=
  (List.range 8).foldl (init := (0 : Lir.Word)) fun acc i =>
    acc ||| ((UInt64.ofNat (m.bytes (addr + UInt64.ofNat i)).toNat) <<< UInt64.ofNat (8 * i))

private def readBump (m : X86.Memory) : Nat :=
  let addr : Lir.Word := testBase + UInt64.ofNat (Int.toNat (Int.ofNat Rt.ctxOffset + Rt.bumpOff))
  (readU64 m addr).toNat

private def tagNat (n : Nat) : Lir.Word :=
  UInt64.ofNat (2 * n + 1)

private structure CompiledReuse where
  lowered : Public.Lowered
  resets : Nat
  resetUs : Nat
  reuses : Nat
  reuseUs : Nat
  hotReuseWrapCalls : Nat

private def compileArrReuse (F : Fir.Program) : Option CompiledReuse := do
  let (bodies, borrows, uniqs) := Live.liveMapFull F
  let P ← Cfg.Rc.generate F bodies
  guard (Cfg.Rc.checkScopedProgram F bodies P borrows uniqs)
  let (r, ru, u, uu) := countProgramResetReuse bodies F.size
  match Cfg.Rc.ArrayPublic.lower {} F bodies P borrows uniqs with
  | .ok lowered =>
      some { lowered, resets := r, resetUs := ru, reuses := u, reuseUs := uu,
             hotReuseWrapCalls := countHotReuseWrapperCalls P lowered.runtime.program }
  | .error _ => none

private structure RunOutcome where
  firNat : Nat
  lirWord : Lir.Word
  bumpDelta : Nat
  dropOk : Bool
  deriving Repr, DecidableEq

private def evalNatParity (F : Fir.Program) (c : CompiledReuse) (root : Nat)
    (args : List Nat) (clock : Nat := 50000) : Option RunOutcome := do
  let firVal ← match Fir.run F clock root (args.map fun n => .lit (.nat n)) with
    | .ok (.lit (.nat n)) => some n
    | _ => none
  let m0 ← match Lir.eval { c.lowered.runtime.program with main := c.lowered.runtime.init }
      20 [UInt64.ofNat testRegionSize, testBudget] emptyTestRegion testCtx with
    | .ok ([_], m) => some m
    | _ => none
  let b0 := readBump m0
  let (resW, m1) ← match Lir.eval { c.lowered.runtime.program with main := root }
      clock (args.map tagNat) m0 testCtx with
    | .ok ([w], m) => some (w, m)
    | _ => none
  let b1 := readBump m1
  let dropOk := match Lir.eval { c.lowered.runtime.program with main := c.lowered.drop }
      1000 [resW] m1 testCtx with
    | .ok ([1], _) => true
    | _ => false
  some { firNat := firVal, lirWord := resW, bumpDelta := b1 - b0, dropOk }

/-! ## 3. Shared Constructors -/

private def boolFalseKey : Key.CtorKey := .src 990
private def boolTrueKey : Key.CtorKey := .src 991
private def pairKey : Key.CtorKey := .src 992
private def nilKey : Key.CtorKey := .src 993
private def consKey : Key.CtorKey := .src 994
private def state3Key : Key.CtorKey := .src 995

private def pairInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def nilInfo : Fir.CtorInfo :=
  { key := nilKey, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }

private def consInfo : Fir.CtorInfo :=
  { key := consKey, tag := 1, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def state3Info : Fir.CtorInfo :=
  { key := state3Key, tag := 0, nobj := 3, nscalar := 0, fieldKinds := [.shared, .shared, .shared] }

private def baseCtors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := pairKey, tag := 0, arity := 2 },
    { key := nilKey, tag := 0, arity := 0 },
    { key := consKey, tag := 1, arity := 2 },
    { key := state3Key, tag := 0, arity := 3 } ]

private def baseKnown : Lam.Known :=
  { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey,
    listNil := some nilKey, listCons := some consKey }

/-! ## 4. Fixture 1: `Array UInt32` + `Pair (Array UInt32) UInt32` In-Place Loop -/

-- f0 (step : ! Pair (Array UInt32) UInt32 -> ! Pair (Array UInt32) UInt32):
--   match p with
--   | Pair a acc =>
--     let v := arrGet a 0
--     let v' := u32Add v 1
--     let a' := arrSet a 0 v'
--     let acc' := u32Add acc v'
--     Pair a' acc'
-- Both the packed `.w32` array (`arrSet`) AND the `Pair` constructor (`resetU`/`reuseU`)
-- update in place with zero allocation!
private def f1Step : Fir.Fun :=
  { key := .const 1100 []
    params := [(0, .tobj)]
    vars := 12
    body :=
      .case 0 [
        .mk pairKey (
          .bind 1 (.proj 0 pairKey 0) <|
          .bind 2 (.proj 0 pairKey 1) <|
          .bind 3 (.prim (.arr .get) [.var 1, .lit (.nat 0)]) <|
          .bind 4 (.prim (.word .w32 .ofNat) [.lit (.nat 1)]) <|
          .bind 5 (.prim (.word .w32 .add) [.var 3, .var 4]) <|
          .bind 6 (.prim (.arr .set) [.var 1, .lit (.nat 0), .var 5]) <|
          .bind 7 (.prim (.word .w32 .add) [.var 2, .var 5]) <|
          .bind 8 (.ctor pairInfo [.var 6, .var 7]) <|
          .ret (.var 8))
      ] none }

-- f1 (loop : Nat -> ! Pair (Array UInt32) UInt32 -> ! Pair (Array UInt32) UInt32)
private def f1Loop : Fir.Fun :=
  { key := .const 1101 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 10
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 2 [
        .mk boolTrueKey (.ret (.var 1)),
        .mk boolFalseKey (
          .bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
          .bind 4 (.call 0 [.var 1]) <|
          .tcall 1 [.var 3, .var 4])
      ] none }

-- f2 (exported main : Nat -> Nat):
--   builds packed `Array UInt32` of length 4 initialized to 0, wraps in `Pair a 0u32`,
--   runs `f1Loop n p`, returns `u32ToNat acc + u32ToNat (arrGet a 0)` = n*(n+1)/2 + n.
private def f1Main : Fir.Fun :=
  { key := .const 1102 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .bind 1 (.prim (.word .w32 .ofNat) [.lit (.nat 0)]) <|
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 4), .var 1]) <|
      .bind 3 (.ctor pairInfo [.var 2, .var 1]) <|
      .bind 4 (.call 1 [.var 0, .var 3]) <|
      .case 4 [
        .mk pairKey (
          .bind 5 (.proj 4 pairKey 0) <|
          .bind 6 (.proj 4 pairKey 1) <|
          .bind 7 (.prim (.arr .get) [.var 5, .lit (.nat 0)]) <|
          .bind 8 (.prim (.word .w32 .toNat) [.var 6]) <|
          .bind 9 (.prim (.word .w32 .toNat) [.var 7]) <|
          .bind 10 (.prim .natAdd [.var 8, .var 9]) <|
          .ret (.var 10))
      ] none }

private def prog1 : Fir.Program :=
  { funs := Src.NatMap.ofDense [f1Step, f1Loop, f1Main]
    size := 3, exports := [2], ctors := baseCtors, known := baseKnown }

private def _guard_1 (_ : Unit) : Bool :=
  match compileArrReuse prog1 with
    | some c =>
        c.resets ≥ 1 && c.reuses ≥ 1 && c.resetUs ≥ 1 && c.reuseUs ≥ 1 &&
        c.hotReuseWrapCalls == 0 &&
        match evalNatParity prog1 c 2 [1], evalNatParity prog1 c 2 [20] with
        | some r1, some r20 =>
            r1.firNat == 2 && r1.lirWord == tagNat 2 && r1.dropOk &&
            r20.firNat == 230 && r20.lirWord == tagNat 230 && r20.dropOk &&
            -- O(1) flat heap allocation: 19 extra iterations allocate 0 additional bytes!
            r1.bumpDelta > 0 && r20.bumpDelta == r1.bumpDelta
        | _, _ => false
    | none => false

/-! ## 5. Fixture 2: `Array UInt32` + `List Nat` In-Place `cons` Map -/

-- f0 (mapAdd : (& a : Array UInt32) -> (xs : List Nat) -> List Nat):
--   rebuilds every `cons` cell in place via `reset`/`reuse` while adding `toNat (arrGet a 0)`.
private def f2MapAdd : Fir.Fun :=
  { key := .const 1110 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 12
    body :=
      .case 1 [
        .mk nilKey (.bind 2 (.ctor nilInfo []) <| .ret (.var 2)),
        .mk consKey (
          .bind 3 (.proj 1 consKey 0) <|
          .bind 4 (.proj 1 consKey 1) <|
          .bind 5 (.prim (.arr .get) [.var 0, .lit (.nat 0)]) <|
          .bind 6 (.prim (.word .w32 .toNat) [.var 5]) <|
          .bind 7 (.prim .natAdd [.var 3, .var 6]) <|
          .bind 8 (.call 0 [.var 0, .var 4]) <|
          .bind 9 (.ctor consInfo [.var 7, .var 8]) <|
          .ret (.var 9))
      ] none }

-- f1 (sumList : (& xs : List Nat) -> Nat)
private def f2SumList : Fir.Fun :=
  { key := .const 1111 []
    params := [(0, .tobj)]
    vars := 8
    body :=
      .case 0 [
        .mk nilKey (.ret (.lit (.nat 0))),
        .mk consKey (
          .bind 1 (.proj 0 consKey 0) <|
          .bind 2 (.proj 0 consKey 1) <|
          .bind 3 (.call 1 [.var 2]) <|
          .bind 4 (.prim .natAdd [.var 1, .var 3]) <|
          .ret (.var 4))
      ] none }

-- f2 (buildList : Nat -> List Nat -> List Nat)
private def f2BuildList : Fir.Fun :=
  { key := .const 1112 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 8
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 2 [
        .mk boolTrueKey (.ret (.var 1)),
        .mk boolFalseKey (
          .bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
          .bind 4 (.ctor consInfo [.var 0, .var 1]) <|
          .tcall 2 [.var 3, .var 4])
      ] none }

-- f3 (repeatMap : Nat -> (& a : Array UInt32) -> List Nat -> List Nat)
private def f2RepeatMap : Fir.Fun :=
  { key := .const 1113 []
    params := [(0, .tobj), (1, .tobj), (2, .tobj)]
    vars := 8
    body :=
      .bind 3 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 3 [
        .mk boolTrueKey (.ret (.var 2)),
        .mk boolFalseKey (
          .bind 4 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
          .bind 5 (.call 0 [.var 1, .var 2]) <|
          .tcall 3 [.var 4, .var 1, .var 5])
      ] none }

-- f4 (exported main : Nat -> Nat):
--   builds `Array UInt32` `[5u32, 5u32]`, builds `[1, 2, 3, 4]` (sum = 10),
--   applies `f2MapAdd` `k` times in place, returns sum = 10 + 4 * 5 * k.
private def f2Main : Fir.Fun :=
  { key := .const 1114 []
    params := [(0, .tobj)]
    vars := 12
    body :=
      .bind 1 (.prim (.word .w32 .ofNat) [.lit (.nat 5)]) <|
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 2), .var 1]) <|
      .bind 3 (.ctor nilInfo []) <|
      .bind 4 (.call 2 [.lit (.nat 4), .var 3]) <|
      .bind 5 (.call 3 [.var 0, .var 2, .var 4]) <|
      .bind 6 (.call 1 [.var 5]) <|
      .ret (.var 6) }

private def prog2 : Fir.Program :=
  { funs := Src.NatMap.ofDense [f2MapAdd, f2SumList, f2BuildList, f2RepeatMap, f2Main]
    size := 5, exports := [4], ctors := baseCtors, known := baseKnown }

private def _guard_2 (_ : Unit) : Bool :=
  match compileArrReuse prog2 with
    | some c =>
        c.resets ≥ 1 && c.reuses ≥ 1 &&
        c.hotReuseWrapCalls == 0 &&
        match evalNatParity prog2 c 4 [1], evalNatParity prog2 c 4 [10] with
        | some r1, some r10 =>
            r1.firNat == 30 && r1.lirWord == tagNat 30 && r1.dropOk &&
            r10.firNat == 210 && r10.lirWord == tagNat 210 && r10.dropOk &&
            -- 9 extra full-list map passes (36 cons cells) reuse in place with 0 extra bytes!
            r1.bumpDelta > 0 && r10.bumpDelta == r1.bumpDelta
        | _, _ => false
    | none => false

/-! ## 6. Fixture 3: Boxed `Array (Pair Nat Nat)` + `Pair` State In-Place Reuse -/

-- f0 (stepBoxed : ! Pair (Array (Pair Nat Nat)) Nat -> ! Pair (Array (Pair Nat Nat)) Nat):
--   updates element 0 of boxed `Array (Pair Nat Nat)` AND rebuilds both the element `Pair`
--   and outer `Pair` in place!
private def f3Step : Fir.Fun :=
  { key := .const 1120 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .case 0 [
        .mk pairKey (
          .bind 1 (.proj 0 pairKey 0) <|
          .bind 2 (.proj 0 pairKey 1) <|
          .bind 3 (.prim (.arr .get) [.var 1, .lit (.nat 0)]) <|
          .case 3 [
            .mk pairKey (
              .bind 4 (.proj 3 pairKey 0) <|
              .bind 5 (.proj 3 pairKey 1) <|
              .bind 6 (.prim .natAdd [.var 4, .lit (.nat 1)]) <|
              .bind 7 (.prim .natAdd [.var 5, .var 6]) <|
              .bind 8 (.ctor pairInfo [.var 6, .var 7]) <|
              .bind 9 (.prim (.arr .set) [.var 1, .lit (.nat 0), .var 8]) <|
              .bind 10 (.prim .natAdd [.var 2, .var 6]) <|
              .bind 11 (.ctor pairInfo [.var 9, .var 10]) <|
              .ret (.var 11))
          ] none)
      ] none }

private def f3Loop : Fir.Fun :=
  { key := .const 1121 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 10
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 2 [
        .mk boolTrueKey (.ret (.var 1)),
        .mk boolFalseKey (
          .bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
          .bind 4 (.call 0 [.var 1]) <|
          .tcall 1 [.var 3, .var 4])
      ] none }

private def f3Main : Fir.Fun :=
  { key := .const 1122 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .bind 1 (.ctor pairInfo [.lit (.nat 0), .lit (.nat 0)]) <|
      .bind 2 (.prim (.arr .empty) [.lit (.nat 0)]) <|
      .bind 3 (.prim (.arr .push) [.var 2, .var 1]) <|
      .bind 4 (.ctor pairInfo [.var 3, .lit (.nat 0)]) <|
      .bind 5 (.call 1 [.var 0, .var 4]) <|
      .case 5 [
        .mk pairKey (
          .bind 6 (.proj 5 pairKey 0) <|
          .bind 7 (.proj 5 pairKey 1) <|
          .bind 8 (.prim (.arr .get) [.var 6, .lit (.nat 0)]) <|
          .case 8 [
            .mk pairKey (
              .bind 9 (.proj 8 pairKey 1) <|
              .bind 10 (.prim .natAdd [.var 7, .var 9]) <|
              .ret (.var 10))
          ] none)
      ] none }

private def prog3 : Fir.Program :=
  { funs := Src.NatMap.ofDense [f3Step, f3Loop, f3Main]
    size := 3, exports := [2], ctors := baseCtors, known := baseKnown }

private def _guard_3 (_ : Unit) : Bool :=
  match compileArrReuse prog3 with
    | some c =>
        c.resets ≥ 1 && c.reuses ≥ 1 &&
        c.hotReuseWrapCalls == 0 &&
        match evalNatParity prog3 c 2 [1], evalNatParity prog3 c 2 [10] with
        | some r1, some r10 =>
            r1.firNat == 2 && r1.lirWord == tagNat 2 && r1.dropOk &&
            r10.firNat == 110 && r10.lirWord == tagNat 110 && r10.dropOk &&
            -- Note: inner `Pair` retrieved from boxed array is copied once on `arrSet`, while outer
            -- `Pair` reuses in place (`bumpDelta` stays strictly bounded via free-list recycling!).
            r1.bumpDelta > 0 && r10.bumpDelta == r1.bumpDelta
        | _, _ => false
    | none => false

/-! ## 7. Fixture 4: `Array UInt64` + 3-Field `State3` with Raw `.w64` Scalar Fields -/

-- f0 (step64 : ! State3 (Array UInt64) UInt64 UInt64 -> ! State3 (Array UInt64) UInt64 UInt64):
--   reads packed `.w64` array at `idx`, accumulates into `acc`, updates `arr[0]`,
--   rebuilds 3-field `State3` in place (raw `.w64` fields auto-boxed at reuse boundary).
private def f4Step : Fir.Fun :=
  { key := .const 1130 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .case 0 [
        .mk state3Key (
          .bind 1 (.proj 0 state3Key 0) <|
          .bind 2 (.proj 0 state3Key 1) <|
          .bind 3 (.proj 0 state3Key 2) <|
          .bind 4 (.prim (.arr .get) [.var 1, .lit (.nat 0)]) <|
          .bind 5 (.prim (.word .w64 .ofNat) [.lit (.nat 1)]) <|
          .bind 6 (.prim (.word .w64 .add) [.var 2, .var 5]) <|
          .bind 7 (.prim (.word .w64 .add) [.var 3, .var 4]) <|
          .bind 8 (.prim (.word .w64 .add) [.var 4, .var 5]) <|
          .bind 9 (.prim (.arr .set) [.var 1, .lit (.nat 0), .var 8]) <|
          .bind 10 (.ctor state3Info [.var 9, .var 6, .var 7]) <|
          .ret (.var 10))
      ] none }

private def f4Loop : Fir.Fun :=
  { key := .const 1131 []
    params := [(0, .tobj), (1, .tobj)]
    vars := 10
    body :=
      .bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
      .case 2 [
        .mk boolTrueKey (.ret (.var 1)),
        .mk boolFalseKey (
          .bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
          .bind 4 (.call 0 [.var 1]) <|
          .tcall 1 [.var 3, .var 4])
      ] none }

private def f4Main : Fir.Fun :=
  { key := .const 1132 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .bind 1 (.prim (.word .w64 .ofNat) [.lit (.nat 10)]) <|
      .bind 2 (.prim (.word .w64 .ofNat) [.lit (.nat 0)]) <|
      .bind 3 (.prim (.arr .replicate) [.lit (.nat 2), .var 1]) <|
      .bind 4 (.ctor state3Info [.var 3, .var 2, .var 2]) <|
      .bind 5 (.call 1 [.var 0, .var 4]) <|
      .case 5 [
        .mk state3Key (
          .bind 6 (.proj 5 state3Key 1) <|
          .bind 7 (.proj 5 state3Key 2) <|
          .bind 8 (.prim (.word .w64 .toNat) [.var 6]) <|
          .bind 9 (.prim (.word .w64 .toNat) [.var 7]) <|
          .bind 10 (.prim .natAdd [.var 8, .var 9]) <|
          .ret (.var 10))
      ] none }

private def prog4 : Fir.Program :=
  { funs := Src.NatMap.ofDense [f4Step, f4Loop, f4Main]
    size := 3, exports := [2], ctors := baseCtors, known := baseKnown }

private def _guard_4 (_ : Unit) : Bool :=
  match compileArrReuse prog4 with
    | some c =>
        c.resets ≥ 1 && c.reuses ≥ 1 && c.resetUs ≥ 1 && c.reuseUs ≥ 1 &&
        c.hotReuseWrapCalls == 0 &&
        match evalNatParity prog4 c 2 [1], evalNatParity prog4 c 2 [10] with
        | some r1, some r10 =>
            -- n=1: idx=1, acc=10 => 11; n=10: idx=10, acc=10+11+..+19=145 => 155
            r1.firNat == 11 && r1.lirWord == tagNat 11 && r1.dropOk &&
            r10.firNat == 155 && r10.lirWord == tagNat 155 && r10.dropOk &&
            -- O(1) flat heap allocation across 10 iterations of 3-field struct + packed Array UInt64!
            r1.bumpDelta > 0 && r10.bumpDelta == r1.bumpDelta
        | _, _ => false
    | none => false

/-! ## 8. Fixture 5: Shared-Input (`rc = 2`) Fallback Path & Alias Preservation -/

-- f0 (bumpPair : Pair (Array UInt32) UInt32 -> Pair (Array UInt32) UInt32):
--   non-unique parameter so dynamic `reset`/`reuse` (with `isUnique` check + fallback alloc) fires!
private def f5BumpPair : Fir.Fun :=
  { key := .const 1140 []
    params := [(0, .tobj)]
    vars := 12
    body :=
      .case 0 [
        .mk pairKey (
          .bind 1 (.proj 0 pairKey 0) <|
          .bind 2 (.proj 0 pairKey 1) <|
          .bind 3 (.prim (.arr .get) [.var 1, .lit (.nat 0)]) <|
          .bind 4 (.prim (.word .w32 .ofNat) [.lit (.nat 7)]) <|
          .bind 5 (.prim (.word .w32 .add) [.var 3, .var 4]) <|
          .bind 6 (.prim (.arr .set) [.var 1, .lit (.nat 0), .var 5]) <|
          .bind 7 (.prim (.word .w32 .add) [.var 2, .var 4]) <|
          .bind 8 (.ctor pairInfo [.var 6, .var 7]) <|
          .ret (.var 8))
      ] none }

-- f1 (exported mainShared : Nat -> Nat):
--   allocates `p = Pair (replicate 2 (u32 n)) (u32 n)`, calls `f5BumpPair p` while KEEPING `p`
--   live (so `p` has `rc = 2` on entry to `f5BumpPair`!), then reads BOTH updated `p'` and
--   original `p` to verify fallback allocation preserved the original `Pair` and array!
private def f5MainShared : Fir.Fun :=
  { key := .const 1141 []
    params := [(0, .tobj)]
    vars := 20
    body :=
      .bind 1 (.prim (.word .w32 .ofNat) [.var 0]) <|
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 2), .var 1]) <|
      .bind 3 (.ctor pairInfo [.var 2, .var 1]) <|
      .bind 4 (.call 0 [.var 3]) <|
      .case 4 [
        .mk pairKey (
          .bind 5 (.proj 4 pairKey 0) <|
          .bind 6 (.proj 4 pairKey 1) <|
          .bind 7 (.prim (.arr .get) [.var 5, .lit (.nat 0)]) <|
          .case 3 [
            .mk pairKey (
              .bind 8 (.proj 3 pairKey 0) <|
              .bind 9 (.proj 3 pairKey 1) <|
              .bind 10 (.prim (.arr .get) [.var 8, .lit (.nat 0)]) <|
              .bind 11 (.prim (.word .w32 .toNat) [.var 6]) <|
              .bind 12 (.prim (.word .w32 .toNat) [.var 7]) <|
              .bind 13 (.prim (.word .w32 .toNat) [.var 9]) <|
              .bind 14 (.prim (.word .w32 .toNat) [.var 10]) <|
              .bind 15 (.prim .natAdd [.var 11, .var 12]) <|
              .bind 16 (.prim .natAdd [.var 13, .var 14]) <|
              .bind 17 (.prim .natMul [.var 15, .lit (.nat 100)]) <|
              .bind 18 (.prim .natAdd [.var 17, .var 16]) <|
              .ret (.var 18))
          ] none)
      ] none }

-- f2 (exported mainUnique : Nat -> Nat):
--   same `f5BumpPair` called with a UNIQUE `p` (`rc = 1`) so the in-place fast path runs!
private def f5MainUnique : Fir.Fun :=
  { key := .const 1142 []
    params := [(0, .tobj)]
    vars := 14
    body :=
      .bind 1 (.prim (.word .w32 .ofNat) [.var 0]) <|
      .bind 2 (.prim (.arr .replicate) [.lit (.nat 2), .var 1]) <|
      .bind 3 (.ctor pairInfo [.var 2, .var 1]) <|
      .bind 4 (.call 0 [.var 3]) <|
      .case 4 [
        .mk pairKey (
          .bind 5 (.proj 4 pairKey 0) <|
          .bind 6 (.proj 4 pairKey 1) <|
          .bind 7 (.prim (.arr .get) [.var 5, .lit (.nat 0)]) <|
          .bind 8 (.prim (.word .w32 .toNat) [.var 6]) <|
          .bind 9 (.prim (.word .w32 .toNat) [.var 7]) <|
          .bind 10 (.prim .natAdd [.var 8, .var 9]) <|
          .ret (.var 10))
      ] none }

private def prog5 : Fir.Program :=
  { funs := Src.NatMap.ofDense [f5BumpPair, f5MainShared, f5MainUnique]
    size := 3, exports := [1, 2], ctors := baseCtors, known := baseKnown }

private def _guard_5 (_ : Unit) : Bool :=
  match compileArrReuse prog5 with
    | some c =>
        c.resets ≥ 1 && c.reuses ≥ 1 &&
        c.hotReuseWrapCalls == 0 &&
        match evalNatParity prog5 c 1 [10], evalNatParity prog5 c 2 [10] with
        | some rShared, some rUniq =>
            -- Shared: updated (17+17)=34, original untouched (10+10)=20 => 3420!
            rShared.firNat == 3420 && rShared.lirWord == tagNat 3420 && rShared.dropOk &&
            -- Unique: updated (17+17)=34, strictly smaller heap bump than shared fallback!
            rUniq.firNat == 34 && rUniq.lirWord == tagNat 34 && rUniq.dropOk &&
            rUniq.bumpDelta > 0 && rUniq.bumpDelta < rShared.bumpDelta
        | _, _ => false
    | none => false


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Own.Plain.ArrayReuseTests"
  r.check "L282" (_guard_1 ())
  r.check "L383" (_guard_2 ())
  r.check "L466" (_guard_3 ())
  r.check "L543" (_guard_4 ())
  r.check "L640" (_guard_5 ())
  r.finish

end IxCCTests.Own.Plain.ArrayReuseTests
