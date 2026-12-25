import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCC.Recheck.Codec.Own
import IxCC.Cfg.Rc.Scoped

/-! # Ownership in the big-`Nat` mode (`IxCCTests.Own.Plain.NatCellsOwnTests`)

The liveness producer in the big-`Nat` mode (`Live.liveMap F true`) against the checker in the mode,
on small programs whose naturals pass `2^63` (literals from `2^70`, products of such, a word's
`toNat`):

* positive: the producer's map, written under `formatNatCells` (`proposalNatCells`), is admitted by
  `admitNatCells`, and the scoped gate in the mode (`checkScopedProgramN true`) accepts the program
  `generate` builds from it;
* negative controls: the same map with one release of a dead `Nat` result removed (a leak) or
  duplicated (a double release) is refused in the mode; the default mode's map, in which a `Nat`
  result takes no token, is refused in the mode; the default admission `admit` refuses the mode's
  tag, and `admitNatCells` refuses a default-mode certificate;
* `Nat.succ`'s field is an owned predecessor in the mode, released after its read; and the gate in
  the mode refuses a body that builds a `Nat.succ` cell, which the default gate accepts;
* the default mode is unchanged: the producer's map at `false` is the immediate-only placement, and
  `admit` accepts it. -/

set_option autoImplicit false

namespace IxCCTests.Own.Plain.NatCellsOwnTests

open IxCC IxCC.Own.Plain

private def boolFalseKey : Key.CtorKey := .src 980
private def boolTrueKey : Key.CtorKey := .src 981
private def pairKey : Key.CtorKey := .src 982

private def pairInfo : Fir.CtorInfo :=
  { key := pairKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def ctors : List Lam.CtorInfo :=
  [ { key := boolFalseKey, tag := 0, arity := 0 },
    { key := boolTrueKey, tag := 1, arity := 0 },
    { key := pairKey, tag := 0, arity := 2 } ]

private def known : Lam.Known := { boolFalse := some boolFalseKey, boolTrue := some boolTrueKey }

/-- A literal past the immediate range. -/
private def big : Nat := 2 ^ 70

private def one (body : Fir.Code) (params : List Fir.Var) (vars : Nat) (joins : Nat := 0) :
    Fir.Program :=
  { funs := Src.NatMap.ofDense
      [{ key := .const 970 [], params := params.map (·, .tobj), body, vars, joins }]
    size := 1, exports := [0], ctors, known }

/-- `f a := let c := a * a; let d := c + 2^70; let _ := d == a; d`: the result `c` dies at `d`. -/
private def straightBody : Fir.Code :=
  .bind 1 (.prim .natMul [.var 0, .var 0]) <|
  .bind 2 (.prim .natAdd [.var 1, .lit (.nat big)]) <|
  .bind 3 (.prim .natBeq [.var 2, .var 0]) <|
  .ret (.var 2)

private def straight : Fir.Program := one straightBody [0] 4

/-- `f n acc := if n == 0 then acc else f (n - 1) (acc * n)`: a loop by tail call, both operands
read in one arm and one of them dropped in the other. -/
private def loop : Fir.Program :=
  one (.bind 2 (.prim .natBeq [.var 0, .lit (.nat 0)]) <|
    .case 2
      [ .mk boolFalseKey
          (.bind 3 (.prim .natSub [.var 0, .lit (.nat 1)]) <|
           .bind 4 (.prim .natMul [.var 1, .var 0]) <|
           .tcall 0 [.var 3, .var 4]),
        .mk boolTrueKey (.ret (.var 1)) ] none) [0, 1] 5

/-- `f a := join j p := p + p in j (a * 2^70)`: a `Nat` result passed as a join parameter. -/
private def joined : Fir.Program :=
  one (.jp 0 [1] false
      (.bind 2 (.prim .natAdd [.var 1, .var 1]) (.ret (.var 2)))
      (.bind 3 (.prim .natMul [.var 0, .lit (.nat big)]) (.jmp 0 [.var 3]))) [0] 4 1

/-- `f a := let c := a + 1; (c, c)`: a `Nat` result stored twice into a constructor. -/
private def stored : Fir.Program :=
  one (.bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) <|
    .bind 2 (.ctor pairInfo [.var 1, .var 1]) <|
    .ret (.var 2)) [0] 3

/-- `f a := let w := UInt64.ofNat a; let n := w.toNat; let b := n == a; b`: a word converted to a
`Nat` (an owned result, a cell from `2^63` on) and dropped after its one read. -/
private def widened : Fir.Program :=
  one (.bind 1 (.prim (.word .w64 .ofNat) [.var 0]) <|
    .bind 2 (.prim (.word .w64 .toNat) [.var 1]) <|
    .bind 3 (.prim .natBeq [.var 2, .var 0]) <|
    .ret (.var 3)) [0] 4

private def programs : List Fir.Program := [straight, loop, joined, stored, widened]

/-- Admission in the mode of `bodies`, written under the mode's tag. -/
private def admitsCells (F : Fir.Program) (bodies : Src.NatMap Code) : Bool :=
  match Certificate.admitNatCells F (Certificate.proposalNatCells F bodies .leaf .leaf) with
  | .ok _ => true
  | .error _ => false

/-- The scoped gate in the mode on the program `generate` builds from `bodies`. -/
private def gateCells (F : Fir.Program) (bodies : Src.NatMap Code) : Bool :=
  match Cfg.Rc.generate F bodies with
  | some P => Cfg.Rc.checkScopedProgramN true F bodies P
  | none => false

/-! ## The producer's map is accepted in the mode -/

#guard programs.all fun F => admitsCells F (Live.liveMap F true)
#guard programs.all fun F => gateCells F (Live.liveMap F true)

/-! ## Negative controls -/

/-- Whether `c` releases `x` on its straight-line prefix. -/
private def releases (x : Fir.Var) : Code → Bool
  | .act (.dec y) k => y == x || releases x k
  | .act _ k | .bind _ _ k => releases x k
  | _ => false

/-- `c` with the first release of `x` on its straight-line prefix removed. -/
private def dropRelease (x : Fir.Var) : Code → Code
  | .act (.dec y) k => if y == x then k else .act (.dec y) (dropRelease x k)
  | .act a k => .act a (dropRelease x k)
  | .bind y r k => .bind y r (dropRelease x k)
  | c => c

/-- `c` with the first release of `x` on its straight-line prefix doubled. -/
private def doubleRelease (x : Fir.Var) : Code → Code
  | .act (.dec y) k =>
    if y == x then .act (.dec y) (.act (.dec y) k) else .act (.dec y) (doubleRelease x k)
  | .act a k => .act a (doubleRelease x k)
  | .bind y r k => .bind y r (doubleRelease x k)
  | c => c

private def cellsMap : Src.NatMap Code := Live.liveMap straight true

-- The product `v1` of `straight` is dead after `v2` and released there.
#guard (cellsMap.get? 0).any (releases 1)

-- (i) Its release removed: the cell leaks, and the checker in the mode refuses.
#guard !admitsCells straight (cellsMap.map (dropRelease 1))

-- (ii) Its release doubled: the second release has no token, and the checker refuses.
#guard !admitsCells straight (cellsMap.map (doubleRelease 1))

-- (iii) The default mode's map takes no token for a `Nat` result, so it never releases `v1`, and
-- the checker in the mode refuses it.
#guard !admitsCells straight (Live.liveMap straight)
#guard !gateCells straight (Live.liveMap straight)

-- (iv) The default admission refuses the mode's tag.
#guard match Certificate.admit straight (Certificate.proposalNatCells straight cellsMap .leaf .leaf) with
  | .ok _ => false
  | .error _ => true

-- A word's `toNat` is a `Nat` result: the producer releases it after its read, and the map with
-- that release removed leaks and is refused.
#guard ((Live.liveMap widened true).get? 0).any (releases 2)
#guard !admitsCells widened ((Live.liveMap widened true).map (dropRelease 2))

-- The mode's admission refuses a default-mode certificate of the same map.
#guard match Certificate.admitNatCells straight (Certificate.proposalFull straight cellsMap .leaf .leaf) with
  | .ok _ => false
  | .error _ => true

/-! ## The field of a `Nat.succ`

In the mode a natural is a literal or a natural cell, so `Nat.succ`'s field is the predecessor, a
fresh owned `Nat` result: the producer releases it after its last read, and the checker refuses
the map without that release. A body that builds a `Nat.succ` cell is refused by the gate in the
mode. -/

private def natZeroKey : Key.CtorKey := .src 983
private def natSuccKey : Key.CtorKey := .src 984

private def natSuccInfo : Fir.CtorInfo :=
  { key := natSuccKey, tag := 1, nobj := 1, nscalar := 0, fieldKinds := [.shared] }

/-- `one` with `Nat`'s constructors in the table and in `known`. -/
private def oneNat (body : Fir.Code) (params : List Fir.Var) (vars : Nat) : Fir.Program :=
  { one body params vars with
    ctors := ctors ++ [{ key := natZeroKey, tag := 0, arity := 0 },
      { key := natSuccKey, tag := 1, arity := 1 }]
    known := { known with natZero := some natZeroKey, natSucc := some natSuccKey } }

/-- `f n := let p := n.succ-field; let b := p == n; b`: the predecessor read once and dropped. -/
private def peeled : Fir.Program :=
  oneNat (.bind 1 (.proj 0 natSuccKey 0) <|
    .bind 2 (.prim .natBeq [.var 1, .var 0]) <|
    .ret (.var 2)) [0] 3

/-- `f n := Nat.succ n`: a `Nat.succ` cell built by a constructor. -/
private def built : Fir.Program :=
  oneNat (.bind 1 (.ctor natSuccInfo [.var 0]) (.ret (.var 1))) [0] 2

#guard admitsCells peeled (Live.liveMap peeled true)
#guard gateCells peeled (Live.liveMap peeled true)
#guard ((Live.liveMap peeled true).get? 0).any (releases 1)
#guard !admitsCells peeled ((Live.liveMap peeled true).map (dropRelease 1))

-- In the default mode the field is a borrowed projection: no release, and `admit` accepts it.
#guard !((Live.liveMap peeled).get? 0).any (releases 1)
#guard match Certificate.admit peeled (Certificate.proposalFull peeled (Live.liveMap peeled) .leaf .leaf) with
  | .ok _ => true
  | .error _ => false

#guard !gateCells built (Live.liveMap built true)
#guard match Cfg.Rc.generate built (Live.liveMap built) with
  | some P => Cfg.Rc.checkScopedProgramN false built (Live.liveMap built) P
  | none => false

/-! ## The placements, written out

In the mode, `v1` is released after its last read and the parameter `v0` after its own; the `Bool`
`v3` is an immediate. In the default mode every operand and result of a primitive is an immediate,
so the map has no action at all. Compared through the bytes of the annotation trees (`skelOf`),
which keep every action and the control shape. -/

private def sameCode (a b : Code) : Bool :=
  Recheck.Codec.Own.putSkel (Certificate.skelOf [] a) ==
    Recheck.Codec.Own.putSkel (Certificate.skelOf [] b)

private def straightCells : Code :=
  .bind 1 (.prim .natMul [.var 0, .var 0]) <|
  .bind 2 (.prim .natAdd [.var 1, .lit (.nat big)]) <| .act (.dec 1) <|
  .bind 3 (.prim .natBeq [.var 2, .var 0]) <| .act (.dec 0) <|
  .ret (.var 2)

private def straightDefault : Code :=
  .bind 1 (.prim .natMul [.var 0, .var 0]) <|
  .bind 2 (.prim .natAdd [.var 1, .lit (.nat big)]) <|
  .bind 3 (.prim .natBeq [.var 2, .var 0]) <|
  .ret (.var 2)

#guard (cellsMap.get? 0).any (sameCode · straightCells)
#guard ((Live.liveMap straight).get? 0).any (sameCode · straightDefault)
#guard ((Live.liveMap straight false).get? 0).any (sameCode · straightDefault)

/-! ## The default mode is unchanged -/

#guard programs.all fun F =>
  match Certificate.admit F (Certificate.proposalFull F (Live.liveMap F) .leaf .leaf) with
  | .ok _ => true
  | .error _ => false

/-! ## FBIP `liveMapCellsFull` regression: `Nat.succ` + `.jp` and `reset`/`reuse` across `natBlt`

Regression tests for the two counted-cells (`natCells := true`) ownership bugs that previously
blocked FBIP reuse on `rbmap_fbip`:
1. `inferJUniq`/`inferDun` must thread `natCells := true` so a `Nat.succ` predecessor passed into
   a `.jp` loop is tracked as an owned fresh `Nat` cell rather than a borrowed projection.
2. `canFuseReset`/`sinkOneReset` must sink `reset` across `scalarImmResult` primitives (`natBlt`,
   `natBle`, `natBeq`) under `natCells := true` so tree/zipper constructors after a key comparison
   reuse the scrutinee cell in place. -/

private def nodeKey : Key.CtorKey := .src 985
private def nodeInfo : Fir.CtorInfo :=
  { key := nodeKey, tag := 0, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def fbipTreeProg : Fir.Program :=
  let body : Fir.Code :=
    .case 0
      [ .mk nodeKey
          (.bind 2 (.proj 0 nodeKey 0) <|
           .bind 3 (.proj 0 nodeKey 1) <|
           .bind 4 (.prim .natBlt [.var 1, .var 2]) <|
           .case 4
             [ .mk boolTrueKey
                 (.bind 5 (.ctor nodeInfo [.var 1, .var 3]) <| .ret (.var 5)),
               .mk boolFalseKey
                 (.bind 6 (.ctor nodeInfo [.var 2, .var 1]) <| .ret (.var 6)) ] none) ]
      (some (.ret (.var 0)))
  { funs := Src.NatMap.ofDense
      [{ key := .const 971 [], params := [(0, .tobj), (1, .tobj)], body, vars := 7, joins := 0 }]
    size := 1, exports := [0]
    ctors := ctors ++ [{ key := nodeKey, tag := 0, arity := 2 }]
    known }

private def succJpProg : Fir.Program :=
  let body : Fir.Code :=
    .jp 0 [2] false
      (.bind 3 (.prim .natAdd [.var 2, .lit (.nat 1)]) <| .ret (.var 3))
      (.case 0
        [ .mk natSuccKey
            (.bind 1 (.proj 0 natSuccKey 0) <| .jmp 0 [.var 1]),
          .mk natZeroKey (.ret (.lit (.nat 0))) ] none)
  { oneNat body [0] 4 with
    funs := Src.NatMap.ofDense
      [{ key := .const 972 [], params := [(0, .tobj)], body, vars := 4, joins := 1 }] }

mutual
private def hasResetReuse : Code → Bool
  | .reset .. | .reuse .. => true
  | .act _ k | .bind _ _ k | .dropSlot _ k | .ensureUnique _ _ k => hasResetReuse k
  | .jp _ _ _ _ b k => hasResetReuse b || hasResetReuse k
  | .case _ alts d => hasResetReuseAlts alts || hasResetReuseOpt d
  | _ => false

private def hasResetReuseAlts : List Alt → Bool
  | [] => false
  | .mk _ body :: rest => hasResetReuse body || hasResetReuseAlts rest

private def hasResetReuseOpt : Option Code → Bool
  | none => false
  | some c => hasResetReuse c
end

private def admitsCellsFull (F : Fir.Program) : Bool :=
  let (bodies, borrows, uniqs) := Live.liveMapCellsFull F
  match Certificate.admitNatCells F (Certificate.proposalNatCells F bodies borrows uniqs) with
  | .ok p =>
    match Cfg.Rc.generate F p.bodies with
    | some cfg => Cfg.Rc.checkScopedProgramN true F p.bodies cfg p.borrows p.uniqs
    | none => false
  | .error _ => false

#guard admitsCellsFull fbipTreeProg
#guard ((Live.liveMapCellsFull fbipTreeProg).1.get? 0).any hasResetReuse
#guard admitsCellsFull succJpProg

end IxCCTests.Own.Plain.NatCellsOwnTests
