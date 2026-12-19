import IxCC.Cfg.Rc.PtrEq
import IxCC.Cfg.Rc.ArrayInline
import IxCC.Cfg.Rc.Auto
import IxCC.Own.Plain.Live
import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.UntailBorrow
import IxCC.Own.Plain.WordToNatFuse

/-! # Certified `ptrEq` Reflexivity Discovery & LIR Entry-Guard Tests (`IxCCTests.Cfg.Rc.PtrEqTests`)

Exercises `IxCC.Cfg.Rc.PtrEq` and its wiring in `IxCC.Cfg.Rc.ArrayInline.lowerNative` on both
plain-RC (`natCells := false`) and counted-cells (`natCells := true`):
1. 2-arg `[a, b]` borrowed recursive AST `exprEq : Expr → Expr → Bool` (`leaf Nat | node Expr Expr`):
   discovered (`prefixLen = 0`), eligible (`ownedTaggedIdx = []`), and lowered to
   Block `0`: `br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩`,
   Block `1` (`cold := true`, 0 statements): `ret [.imm (Rt.ctor0Word trueTag)]`.
2. 3-arg `[mode, a, b]` `Mode`-indexed recursive AST `exprEqFO : Mode → Expr → Expr → Bool`:
   discovered (`prefixLen = 1`), eligible (`ownedTaggedIdx = []`), and lowered with Block `0`
   comparing parameters `1` (`rsi`) and `2` (`rdx`).
3. Owned-param reflexive equality (`borrows := .leaf`):
   eligible with `ownedTaggedIdx = [0, 1]`, emitting two `l.decWrapper` calls on Block `1`
   prior to `ArrayInline.inlineProgram` and inlined RC release blocks after `lowerNative`.
4. Negative controls:
   - non-reflexive function returning `false` on `leaf`/`leaf` is rejected;
   - exported root reflexivity function is skipped by `buildPlan`;
   - non-injective nullary tags are rejected by `dataWordInj`;
   - pure arithmetic program has `ptrClockScale == 1` (zero clock overhead). -/

set_option autoImplicit false

namespace IxCCTests.Cfg.Rc.PtrEqTests

open IxCC IxCC.Cfg.Rc

private def kFalse : Key.CtorKey := .src 10
private def kTrue  : Key.CtorKey := .src 11
private def kLeaf  : Key.CtorKey := .src 12
private def kNode  : Key.CtorKey := .src 13
private def kMode0 : Key.CtorKey := .src 14
private def kMode1 : Key.CtorKey := .src 15

private def baseCtors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kLeaf,  tag := 2, arity := 1 },
   { key := kNode,  tag := 3, arity := 2 },
   { key := kMode0, tag := 4, arity := 0 },
   { key := kMode1, tag := 5, arity := 0 }]

private def baseKnown : Lam.Known :=
  { boolFalse := some kFalse, boolTrue := some kTrue }

private def falseInfo : Fir.CtorInfo :=
  { key := kFalse, tag := 0, nobj := 0, nscalar := 0, fieldKinds := [] }

private def trueInfo : Fir.CtorInfo :=
  { key := kTrue, tag := 1, nobj := 0, nscalar := 0, fieldKinds := [] }

private def leafInfo : Fir.CtorInfo :=
  { key := kLeaf, tag := 2, nobj := 1, nscalar := 0, fieldKinds := [.shared] }

private def nodeInfo : Fir.CtorInfo :=
  { key := kNode, tag := 3, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def mode0Info : Fir.CtorInfo :=
  { key := kMode0, tag := 4, nobj := 0, nscalar := 0, fieldKinds := [] }

private def mkFalseRet (z : Nat) : Fir.Code :=
  .bind z (.ctor falseInfo []) (.ret (.var z))

private def mkTrueRet (z : Nat) : Fir.Code :=
  .bind z (.ctor trueInfo []) (.ret (.var z))

/-- Recursive 2-arg AST structural equality:
```
exprEq a b :=
  match a with
  | leaf x => match b with | leaf y => Nat.beq x y | node _ _ => false
  | node al ar => match b with
    | leaf _ => false
    | node bl br =>
      match exprEq al bl with
      | true => exprEq ar br
      | false => false
``` -/
private def exprEqFun (fid : Nat) : Fir.Fun :=
  let a := 0; let b := 1
  let x := 2; let y := 3; let eqxy := 4
  let al := 5; let ar := 6; let bl := 7; let br := 8; let eql := 9
  let rf1 := 10; let rf2 := 11; let rf3 := 12
  let body : Fir.Code :=
    .case a [
      .mk kLeaf (.bind x (.proj a kLeaf 0) (
        .case b [
          .mk kLeaf (.bind y (.proj b kLeaf 0) (
            .bind eqxy (.prim .natBeq [.var x, .var y]) (.ret (.var eqxy)))),
          .mk kNode (mkFalseRet rf1)
        ] none)),
      .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
        .case b [
          .mk kLeaf (mkFalseRet rf2),
          .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
            .bind eql (.call fid [.var al, .var bl]) (
              .case eql [
                .mk kTrue (.tcall fid [.var ar, .var br]),
                .mk kFalse (mkFalseRet rf3)
              ] none))))
        ] none)))
    ] none
  { key := .const fid [], params := [(a, .tobj), (b, .tobj)], body, vars := 13, joins := 0 }

/-- Recursive 3-arg `Mode`-indexed AST structural equality (`prefixLen = 1`):
`exprEqFO (m : Mode) (a b : Expr) : Bool`. -/
private def exprEqFOFun (fid : Nat) : Fir.Fun :=
  let m := 0; let a := 1; let b := 2
  let x := 3; let y := 4; let eqxy := 5
  let al := 6; let ar := 7; let bl := 8; let br := 9; let eql := 10
  let rf1 := 11; let rf2 := 12; let rf3 := 13
  let body : Fir.Code :=
    .case a [
      .mk kLeaf (.bind x (.proj a kLeaf 0) (
        .case b [
          .mk kLeaf (.bind y (.proj b kLeaf 0) (
            .bind eqxy (.prim .natBeq [.var x, .var y]) (.ret (.var eqxy)))),
          .mk kNode (mkFalseRet rf1)
        ] none)),
      .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
        .case b [
          .mk kLeaf (mkFalseRet rf2),
          .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
            .bind eql (.call fid [.var m, .var al, .var bl]) (
              .case eql [
                .mk kTrue (.tcall fid [.var m, .var ar, .var br]),
                .mk kFalse (mkFalseRet rf3)
              ] none))))
        ] none)))
    ] none
  { key := .const fid [], params := [(m, .tobj), (a, .tobj), (b, .tobj)], body, vars := 14,
    joins := 0 }

/-- Non-reflexive control: returns `false` even when both sides are `leaf`. -/
private def nonReflEqFun (fid : Nat) : Fir.Fun :=
  let a := 0; let b := 1; let rf1 := 2; let rf2 := 3
  let body : Fir.Code :=
    .case a [
      .mk kLeaf (mkFalseRet rf1),
      .mk kNode (mkTrueRet rf2)
    ] none
  { key := .const fid [], params := [(a, .tobj), (b, .tobj)], body, vars := 4, joins := 0 }

/-- Shared DAG builder: `mkDag n acc := if n == 0 then acc else mkDag (n - 1) (node acc acc)`. -/
private def mkDagFun (fid : Nat) : Fir.Fun :=
  let n := 0; let acc := 1; let isZ := 2; let n1 := 3; let next := 4
  let body : Fir.Code :=
    .bind isZ (.prim .natBeq [.var n, .lit (.nat 0)]) (
      .case isZ [
        .mk kTrue (.ret (.var acc)),
        .mk kFalse (
          .bind n1 (.prim .natSub [.var n, .lit (.nat 1)]) (
            .bind next (.ctor nodeInfo [.var acc, .var acc]) (
              .tcall fid [.var n1, .var next])))
      ] none)
  { key := .const fid [], params := [(n, .tobj), (acc, .tobj)], body, vars := 5, joins := 0 }

/-- Root `main (n : Nat) : Bool`: builds shared DAG `t := mkDag n (leaf 7)` and returns
`if exprEq t t then exprEqFO m0 t t else false`. -/
private def mainFun (fid mkDagId eq2Id eq3Id : Nat) : Fir.Fun :=
  let n := 0; let l0 := 1; let t := 2; let r1 := 3; let m0 := 4; let r2 := 5; let rf := 6
  let body : Fir.Code :=
    .bind l0 (.ctor leafInfo [.lit (.nat 7)]) (
      .bind t (.call mkDagId [.var n, .var l0]) (
        .bind r1 (.call eq2Id [.var t, .var t]) (
          .case r1 [
            .mk kTrue (
              .bind m0 (.ctor mode0Info []) (
                .bind r2 (.call eq3Id [.var m0, .var t, .var t]) (
                  .ret (.var r2)))),
            .mk kFalse (mkFalseRet rf)
          ] none)))
  { key := .const fid [], params := [(n, .tobj)], body, vars := 7, joins := 0 }

private def kLeaf0 : Key.CtorKey := .src 16
private def kLeaf1 : Key.CtorKey := .src 17
private def kWrap  : Key.CtorKey := .src 18

private def treeCtors : List Lam.CtorInfo :=
  [{ key := kFalse, tag := 0, arity := 0 },
   { key := kTrue,  tag := 1, arity := 0 },
   { key := kLeaf0, tag := 2, arity := 0 },
   { key := kLeaf1, tag := 3, arity := 0 },
   { key := kWrap,  tag := 4, arity := 1 },
   { key := kNode,  tag := 5, arity := 2 },
   { key := kMode0, tag := 6, arity := 0 },
   { key := kMode1, tag := 7, arity := 0 }]

private def leaf0Info : Fir.CtorInfo :=
  { key := kLeaf0, tag := 2, nobj := 0, nscalar := 0, fieldKinds := [] }

private def wrapInfo : Fir.CtorInfo :=
  { key := kWrap, tag := 4, nobj := 1, nscalar := 0, fieldKinds := [.shared] }

private def treeNodeInfo : Fir.CtorInfo :=
  { key := kNode, tag := 5, nobj := 2, nscalar := 0, fieldKinds := [.shared, .shared] }

private def treeMode0Info : Fir.CtorInfo :=
  { key := kMode0, tag := 6, nobj := 0, nscalar := 0, fieldKinds := [] }

/-- 2-arg structural equality on `Tree := leaf0 | leaf1 | wrap Tree | node Tree Tree`
(no `Nat` prims; exercises nullary tag injectivity + multi-ctor heap recursion on `nat-cells`). -/
private def treeEqFun (fid : Nat) : Fir.Fun :=
  let a := 0; let b := 1
  let al := 2; let ar := 3; let bl := 4; let br := 5; let eql := 6
  let aw := 16; let bw := 17
  let r1 := 7; let r2 := 8; let r3 := 9; let r4 := 10; let r5 := 11; let r6 := 12; let r7 := 13
  let r8 := 14; let r9 := 15; let r10 := 18; let r11 := 19; let r12 := 20; let r13 := 21
  let r14 := 22; let r15 := 23
  let body : Fir.Code :=
    .case a [
      .mk kLeaf0 (.case b [.mk kLeaf0 (mkTrueRet r1), .mk kLeaf1 (mkFalseRet r2),
        .mk kWrap (mkFalseRet r10), .mk kNode (mkFalseRet r3)] none),
      .mk kLeaf1 (.case b [.mk kLeaf0 (mkFalseRet r4), .mk kLeaf1 (mkTrueRet r5),
        .mk kWrap (mkFalseRet r11), .mk kNode (mkFalseRet r6)] none),
      .mk kWrap (.bind aw (.proj a kWrap 0) (
        .case b [
          .mk kLeaf0 (mkFalseRet r12),
          .mk kLeaf1 (mkFalseRet r13),
          .mk kWrap (.bind bw (.proj b kWrap 0) (.tcall fid [.var aw, .var bw])),
          .mk kNode (mkFalseRet r14)
        ] none)),
      .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
        .case b [
          .mk kLeaf0 (mkFalseRet r7),
          .mk kLeaf1 (mkFalseRet r8),
          .mk kWrap (mkFalseRet r15),
          .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
            .bind eql (.call fid [.var al, .var bl]) (
              .case eql [
                .mk kTrue (.tcall fid [.var ar, .var br]),
                .mk kFalse (mkFalseRet r9)
              ] none))))
        ] none)))
    ] none
  { key := .const fid [], params := [(a, .tobj), (b, .tobj)], body, vars := 24, joins := 0 }

/-- 3-arg `Mode`-indexed structural equality on `Tree`. -/
private def treeEqFOFun (fid : Nat) : Fir.Fun :=
  let m := 0; let a := 1; let b := 2
  let al := 3; let ar := 4; let bl := 5; let br := 6; let eql := 7
  let aw := 17; let bw := 18
  let r1 := 8; let r2 := 9; let r3 := 10; let r4 := 11; let r5 := 12; let r6 := 13; let r7 := 14
  let r8 := 15; let r9 := 16; let r10 := 19; let r11 := 20; let r12 := 21; let r13 := 22
  let r14 := 23; let r15 := 24
  let body : Fir.Code :=
    .case a [
      .mk kLeaf0 (.case b [.mk kLeaf0 (mkTrueRet r1), .mk kLeaf1 (mkFalseRet r2),
        .mk kWrap (mkFalseRet r10), .mk kNode (mkFalseRet r3)] none),
      .mk kLeaf1 (.case b [.mk kLeaf0 (mkFalseRet r4), .mk kLeaf1 (mkTrueRet r5),
        .mk kWrap (mkFalseRet r11), .mk kNode (mkFalseRet r6)] none),
      .mk kWrap (.bind aw (.proj a kWrap 0) (
        .case b [
          .mk kLeaf0 (mkFalseRet r12),
          .mk kLeaf1 (mkFalseRet r13),
          .mk kWrap (.bind bw (.proj b kWrap 0) (.tcall fid [.var m, .var aw, .var bw])),
          .mk kNode (mkFalseRet r14)
        ] none)),
      .mk kNode (.bind al (.proj a kNode 0) (.bind ar (.proj a kNode 1) (
        .case b [
          .mk kLeaf0 (mkFalseRet r7),
          .mk kLeaf1 (mkFalseRet r8),
          .mk kWrap (mkFalseRet r15),
          .mk kNode (.bind bl (.proj b kNode 0) (.bind br (.proj b kNode 1) (
            .bind eql (.call fid [.var m, .var al, .var bl]) (
              .case eql [
                .mk kTrue (.tcall fid [.var m, .var ar, .var br]),
                .mk kFalse (mkFalseRet r9)
              ] none))))
        ] none)))
    ] none
  { key := .const fid [], params := [(m, .tobj), (a, .tobj), (b, .tobj)], body, vars := 25,
    joins := 0 }

private def chainDag (curVar : Nat) : Nat → (Nat → Fir.Code) → Fir.Code
  | 0, k => k curVar
  | d + 1, k =>
    let nxt := curVar + 1
    .bind nxt (.ctor treeNodeInfo [.var curVar, .var curVar]) (chainDag nxt d k)

private def treeProg : Fir.Program :=
  let main : Fir.Fun :=
    let depth := 10
    let body : Fir.Code :=
      .bind 1 (.ctor leaf0Info []) (
      .bind 2 (.ctor wrapInfo [.var 1]) (
        chainDag 2 depth fun t =>
          .bind (t + 1) (.call 1 [.var t, .var t]) (
            .case (t + 1) [
              .mk kTrue (
                .bind (t + 2) (.ctor treeMode0Info []) (
                  .bind (t + 3) (.call 2 [.var (t + 2), .var t, .var t]) (.ret (.var (t + 3))))),
              .mk kFalse (mkFalseRet (t + 4))
            ] none)))
    { key := .const 0 [], params := [(0, .tobj)], body, vars := 2 + depth + 6, joins := 0 }
  let funs := [main, treeEqFun 1, treeEqFOFun 2]
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports := [0]
    ctors := treeCtors
    known := baseKnown }

private def exprProg : Fir.Program :=
  let funs := [mainFun 0 1 2 3, mkDagFun 1, exprEqFun 2, exprEqFOFun 3]
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports := [0]
    ctors := baseCtors
    known := baseKnown }

private def nonReflProg : Fir.Program :=
  let main : Fir.Fun :=
    let n := 0; let l0 := 1; let r := 2
    { key := .const 0 [], params := [(n, .tobj)], vars := 3, joins := 0
      body := .bind l0 (.ctor leafInfo [.var n]) (
        .bind r (.call 1 [.var l0, .var l0]) (.ret (.var r))) }
  let funs := [main, nonReflEqFun 1]
  { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
    size := funs.length
    exports := [0]
    ctors := baseCtors
    known := baseKnown }

private def exportedEqProg : Fir.Program :=
  { exprProg with exports := [0, 2] }

private def arithProg : Fir.Program :=
  let f0 : Fir.Fun :=
    { key := .const 0 [], params := [(0, .tobj)], vars := 2, joins := 0
      body := .bind 1 (.prim .natAdd [.var 0, .lit (.nat 1)]) (.ret (.var 1)) }
  { funs := Src.NatMap.ofList [(0, f0)]
    size := 1
    exports := [0]
    ctors := baseCtors
    known := baseKnown }

private def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL PtrEqTests: {label}")
  IO.println s!"PASS PtrEqTests: {label}"

private def certLower (F : Fir.Program) (natCells : Bool)
    (forceOwned : Bool := false) (ll : Rt.Rc.Array.ListLayout := {}) :
    IO (Own.Plain.BorrowSigs × Rt.Lowered) := do
  let (bodies, borrows, uniqs) :=
    if forceOwned then (Own.Plain.Live.liveMap F natCells, .leaf, .leaf)
    else Own.Plain.Live.liveMapFull F
  let some P := generate F bodies
    | throw (IO.userError "FAIL PtrEqTests: Cfg.Rc.generate failed")
  match ArrayInline.lowerNative { names := ["main"] } F bodies P borrows uniqs ll natCells {} with
  | .error e => throw (IO.userError s!"FAIL PtrEqTests: lowerNative (natCells={natCells}): {e}")
  | .ok lowered => pure (borrows, lowered)

private def isPtrEqBranch (fn : Lir.Func) (idxA idxB : Nat) : Bool :=
  match fn.blocks[0]?, fn.params[idxA]?, fn.params[idxB]? with
  | some b0, some pa, some pb =>
    b0.body.isEmpty && b0.term == .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩
  | _, _, _ => false

private def termTargets (t : Lir.Term) (lbl : Nat) : Bool :=
  match t with
  | .jump e => e.target == lbl
  | .br _ _ _ _ t1 t2 => t1.target == lbl || t2.target == lbl
  | .brOvf _ _ _ _ t1 t2 => t1.target == lbl || t2.target == lbl
  | .ret _ | .tail _ _ | .fail _ | .trap => false

mutual
private def hasWordToNatCode : Fir.Code → Bool
  | .bind _ (.prim (.word _ .toNat) _) _ => true
  | .bind _ _ k => hasWordToNatCode k
  | .jp _ _ _ b k => hasWordToNatCode b || hasWordToNatCode k
  | .case _ alts d => hasWordToNatAlts alts || hasWordToNatOpt d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => false

private def hasWordToNatAlts : List Fir.Alt → Bool
  | [] => false
  | .mk _ c :: rest => hasWordToNatCode c || hasWordToNatAlts rest

private def hasWordToNatOpt : Option Fir.Code → Bool
  | none => false
  | some c => hasWordToNatCode c
end

private def isLoopPtrEqGuard (fn : Lir.Func) (idxA idxB : Nat) (exactBody3 : Bool := true) : Bool :=
  let entryOk :=
    match fn.blocks[0]? with
    | some b0 => b0.body.isEmpty && b0.term == .jump ⟨1, fn.params.map .v⟩
    | none => false
  let (headerOk, bodyLbl) :=
    match fn.blocks[1]? with
    | some b1 =>
      match b1.params[idxA]?, b1.params[idxB]? with
      | some ga, some gb =>
        if b1.params.length == fn.params.length && b1.body.isEmpty then
          match b1.term with
          | .br .eq .w64 (.v x) (.v y) fastE bodyE =>
            let ok := x == ga && y == gb && fastE == ⟨2, []⟩ &&
              bodyE.args == b1.params.map .v &&
              (if exactBody3 then bodyE.target == 3 else bodyE.target ≥ 3)
            (ok, bodyE.target)
          | _ => (false, 3)
        else (false, 3)
      | _, _ => (false, 3)
    | none => (false, 3)
  let backedgeHits1 := (fn.blocks.toList.drop bodyLbl).any (fun b => termTargets b.term 1)
  entryOk && headerOk && backedgeHits1

private def isZeroDecFastRet (fn : Lir.Func) (blkIdx trueTag : Nat) : Bool :=
  match fn.blocks[blkIdx]? with
  | some b =>
    b.cold && b.body.isEmpty && b.term == .ret [.imm (Rt.ctor0Word trueTag)]
  | none => false

def tests : IO Unit := do
  -- 1. Automatic discovery on 2-arg `exprEq` (fid 2) and 3-arg `exprEqFO` (fid 3).
  let arrL := ArrayNative.verifiedArrLayout exprProg
  let cands := PtrEq.discoverPtrEqCandsCtorBounded exprProg arrL.cert
  expect "discover finds 2-arg exprEq (prefixLen=0)"
    (cands.any fun c => c.fid == 2 && c.prefixLen == 0 && c.trueCtor == kTrue)
  expect "discover finds 3-arg exprEqFO (prefixLen=1)"
    (cands.any fun c => c.fid == 3 && c.prefixLen == 1 && c.trueCtor == kTrue)
  expect "discover skips non-equality main and mkDag"
    (cands.all fun c => c.fid == 2 || c.fid == 3)

  -- 2. Plain-RC borrowed (`liveMapFull`): `ownedTaggedIdx = []`, 0-stmt fast-path return.
  let (borrows, loweredPlain) ← certLower exprProg false (forceOwned := false)
  let planPlain := PtrEq.buildPlan exprProg arrL borrows
  expect "plain-RC borrowed: plan contains 2-arg exprEq (hasSelfTail=true, ownedTaggedIdx=[])"
    (match PtrEq.lookupEntry planPlain 2 with
     | some e => e.prefixLen == 0 && e.trueTag == 1 && e.hasSelfTail && e.ownedTaggedIdx.isEmpty
     | none => false)
  expect "plain-RC borrowed: plan contains 3-arg exprEqFO (hasSelfTail=true, ownedTaggedIdx=[])"
    (match PtrEq.lookupEntry planPlain 3 with
     | some e => e.prefixLen == 1 && e.trueTag == 1 && e.hasSelfTail && e.ownedTaggedIdx.isEmpty
     | none => false)
  let some fn2 := loweredPlain.program.funcs[2]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 2 (plain-RC)")
  let some fn3 := loweredPlain.program.funcs[3]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 3 (plain-RC)")
  expect "plain-RC borrowed: self-tail exprEq guards loop header Block 1 (backedges hit Block 1)"
    (isLoopPtrEqGuard fn2 0 1)
  expect "plain-RC borrowed: exprEq Block 2 is cold 0-stmt `ret [ctor0Word 1]`"
    (isZeroDecFastRet fn2 2 1)
  expect "plain-RC borrowed: self-tail exprEqFO guards loop header Block 1 on p1 == p2"
    (isLoopPtrEqGuard fn3 1 2)
  expect "plain-RC borrowed: exprEqFO Block 2 is cold 0-stmt `ret [ctor0Word 1]`"
    (isZeroDecFastRet fn3 2 1)

  -- 3. Owned-param reflexive eq (`borrows := .leaf`) on plain-RC (`exprProg`) and counted-cells
  -- (`treeProg`, matching the `CellsProduce` path): `ownedTaggedIdx = [0, 1]` and inlined decs.
  let arrLC := ArrayNative.verifiedArrLayoutCells treeProg
  let lCells : Native.Layout :=
    ⟨treeProg.size, treeProg.ctors.filter (fun c => c.arity > 0)⟩
  let WCells := WordDefs.checkedWordDefs
    { funs := .leaf, size := treeProg.size, exports := treeProg.exports,
      ctors := treeProg.ctors, known := treeProg.known } lCells arrLC
  let effLCells := NatCells.cellsLayout WCells arrLC
  let (_, treeBorrows, _) := Own.Plain.Live.liveMapFull treeProg
  expect "nat-cells borrowed plan: treeEq & treeEqFO both have ownedTaggedIdx = []"
    (let p := PtrEq.buildPlan treeProg effLCells treeBorrows
     (match PtrEq.lookupEntry p 1 with
      | some e => e.prefixLen == 0 && e.ownedTaggedIdx.isEmpty | none => false) &&
     (match PtrEq.lookupEntry p 2 with
      | some e => e.prefixLen == 1 && e.ownedTaggedIdx.isEmpty | none => false))

  let checkOwned (mode : String) (prog : Fir.Program) (effL : Raw.ArrLayout)
      (eq2Id eq3Id : Nat) (natCells : Bool) : IO Unit := do
    let (ownedBorrows, ownedLowered) ← certLower prog natCells (forceOwned := true)
    let ownedPlan := PtrEq.buildPlan prog effL ownedBorrows
    expect s!"{mode}: 2-arg eq has ownedTaggedIdx = [0, 1]"
      (match PtrEq.lookupEntry ownedPlan eq2Id with
       | some e => e.ownedTaggedIdx == [0, 1]
       | none => false)
    expect s!"{mode}: 3-arg eqFO ownedTaggedIdx covers compared params 1 and 2"
      (match PtrEq.lookupEntry ownedPlan eq3Id with
       | some e => e.ownedTaggedIdx == [1, 2] || e.ownedTaggedIdx == [0, 1, 2]
       | none => false)
    let some ownedFn2 := ownedLowered.program.funcs[eq2Id]?
      | throw (IO.userError s!"FAIL PtrEqTests: missing owned func {eq2Id} ({mode})")
    let some ownedFn3 := ownedLowered.program.funcs[eq3Id]?
      | throw (IO.userError s!"FAIL PtrEqTests: missing owned func {eq3Id} ({mode})")
    expect s!"{mode}: 2-arg self-tail eq guards loop header Block 1 on pa == pb"
      (isLoopPtrEqGuard ownedFn2 0 1 (exactBody3 := false))
    expect s!"{mode}: 3-arg self-tail eqFO guards loop header Block 1 on p1 == p2"
      (isLoopPtrEqGuard ownedFn3 1 2 (exactBody3 := false))
    expect s!"{mode}: loop fast path expands dec wrappers inline (Block 2 tests tag bit 1)"
      (match ownedFn2.blocks[2]? with
       | some b2 =>
         b2.cold &&
         match b2.term with
         | .br .tnz .w64 _ (.imm 1) _ _ => true
         | _ => false
       | none => false)

  checkOwned "plain-RC owned" exprProg arrL 2 3 false
  checkOwned "nat-cells owned" treeProg effLCells 1 2 true

  -- 4. Negative controls.
  let nonReflL := ArrayNative.verifiedArrLayout nonReflProg
  expect "negative: non-reflexive function rejected by discover"
    (PtrEq.discoverPtrEqCandsCtorBounded nonReflProg nonReflL.cert).isEmpty
  let expL := ArrayNative.verifiedArrLayout exportedEqProg
  let (_, expBorrows, _) := Own.Plain.Live.liveMapFull exportedEqProg
  let expPlan := PtrEq.buildPlan exportedEqProg expL expBorrows
  expect "negative: exported root fid 2 skipped by buildPlan"
    (PtrEq.lookupEntry expPlan 2).isNone
  expect "negative: non-exported fid 3 still accepted when fid 2 is exported"
    (PtrEq.lookupEntry expPlan 3).isSome
  let badTagsProg : Fir.Program :=
    { exprProg with
      ctors := baseCtors.map fun c => if c.key == kMode1 then { c with tag := 4 } else c }
  expect "negative: colliding nullary tags rejected by nullaryTagsInjective"
    (!PtrEq.nullaryTagsInjective badTagsProg [kMode0, kMode1])
  let arithL := ArrayNative.verifiedArrLayout arithProg
  expect "control: pure arithmetic program has ptrClockScale == 1"
    (PtrEq.ptrClockScale arithProg arithL.cert 65536 == 1)

  -- 5. PtrEq-v2: shape-independent `.any`-shaped params via `entryCaseWordInj`.
  let anyMain : Fir.Fun :=
    let a := 0; let b := 1; let r := 2
    { key := .const 0 [], params := [(a, .tobj), (b, .tobj)], vars := 3, joins := 0
      body := .bind r (.call 1 [.var a, .var b]) (.ret (.var r)) }
  let anyExprProg : Fir.Program :=
    let funs := [anyMain, exprEqFun 1]
    { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
      size := funs.length
      exports := [0]
      ctors := baseCtors
      known := baseKnown }
  let anyArrL := ArrayNative.verifiedArrLayout anyExprProg
  expect "v2 .any-params: ShapeCert infers `.any` on fid 1 params"
    ((anyArrL.cert.fn 1).var 0 == .any && (anyArrL.cert.fn 1).var 1 == .any)
  let anyCands := PtrEq.discoverPtrEqCandsCtorBounded anyExprProg anyArrL.cert
  expect "v2 .any-params: discover accepts .any-shaped exprEq"
    (anyCands.any fun c => c.fid == 1 && c.prefixLen == 0 && !c.natMeasure && c.trueCtor == kTrue)
  let (anyBorrows, anyLowered) ← certLower anyExprProg false (forceOwned := false)
  let anyPlan := PtrEq.buildPlan anyExprProg anyArrL anyBorrows
  expect "v2 .any-params: buildPlan accepts .any-shaped exprEq via entryCaseWordInj"
    (PtrEq.lookupEntry anyPlan 1).isSome
  let some anyFn1 := anyLowered.program.funcs[1]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 1 (v2 .any-params)")
  expect "v2 .any-params: self-tail lowered exprEq guards loop header Block 1"
    (isLoopPtrEqGuard anyFn1 0 1)

  -- 6. PtrEq-v2: `.prim (.arr .toList)` + `UInt8.toNat` array equality (`arrToListEq`).
  let kNil : Key.CtorKey := .src 30
  let kCons : Key.CtorKey := .src 31
  let kArrBox : Key.CtorKey := .src 32
  let kNatZero : Key.CtorKey := .src 33
  let kNatSucc : Key.CtorKey := .src 34
  let arrV2Ctors : List Lam.CtorInfo :=
    [{ key := kFalse, tag := 0, arity := 0 },
     { key := kTrue,  tag := 1, arity := 0 },
     { key := kNil,   tag := 2, arity := 0 },
     { key := kCons,  tag := 3, arity := 2 },
     { key := kArrBox, tag := 4, arity := 1 },
     { key := kNatZero, tag := 5, arity := 0 },
     { key := kNatSucc, tag := 6, arity := 1 }]
  let arrV2Known : Lam.Known :=
    { boolFalse := some kFalse, boolTrue := some kTrue,
      listNil := some kNil, listCons := some kCons,
      natZero := some kNatZero, natSucc := some kNatSucc }
  -- `byteListEq a b` compares lists of UInt8 via `word .w8 .toNat` + `natBeq`.
  let byteListEqFun (fid : Nat) : Fir.Fun :=
    let a := 0; let b := 1
    let ah := 2; let at_ := 3; let bh := 4; let bt_ := 5
    let an := 6; let bn := 7; let eqh := 8
    let r1 := 9; let r2 := 10; let r3 := 11; let r4 := 12
    { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 13, joins := 0
      body :=
        .case a [
          .mk kNil (.case b [.mk kNil (mkTrueRet r1), .mk kCons (mkFalseRet r2)] none),
          .mk kCons (.bind ah (.proj a kCons 0) (.bind at_ (.proj a kCons 1) (
            .case b [
              .mk kNil (mkFalseRet r3),
              .mk kCons (.bind bh (.proj b kCons 0) (.bind bt_ (.proj b kCons 1) (
                .bind an (.prim (.word .w8 .toNat) [.var ah]) (
                  .bind bn (.prim (.word .w8 .toNat) [.var bh]) (
                    .bind eqh (.prim .natBeq [.var an, .var bn]) (
                      .case eqh [
                        .mk kTrue (.tcall fid [.var at_, .var bt_]),
                        .mk kFalse (mkFalseRet r4)
                      ] none))))))
            ] none)))
        ] none }
  let arrToListEqFun (fid listEqId : Nat) : Fir.Fun :=
    let a := 0; let b := 1; let aa := 2; let ba := 3; let la := 4; let lb := 5
    { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 6, joins := 0
      body :=
        .bind aa (.proj a kArrBox 0) (
          .bind ba (.proj b kArrBox 0) (
            .bind la (.prim (.arr .toList) [.var aa]) (
              .bind lb (.prim (.arr .toList) [.var ba]) (
                .tcall listEqId [.var la, .var lb])))) }
  let arrToListMain : Fir.Fun :=
    let a := 0; let b := 1; let r := 2
    { key := .const 0 [], params := [(a, .tobj), (b, .tobj)], vars := 3, joins := 0
      body := .bind r (.call 2 [.var a, .var b]) (.ret (.var r)) }
  let arrToListProg : Fir.Program :=
    let funs := [arrToListMain, byteListEqFun 1, arrToListEqFun 2 1]
    { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
      size := funs.length
      exports := [0]
      ctors := arrV2Ctors
      known := arrV2Known }
  let arrToListL := ArrayNative.verifiedArrLayout arrToListProg
  let arrToListCands := PtrEq.discoverPtrEqCandsCtorBounded arrToListProg arrToListL.cert
  expect "v2 arr.toList: discover accepts byteListEq (fid 1) and arrToListEq (fid 2)"
    ((arrToListCands.any fun c => c.fid == 1 && !c.natMeasure) &&
     (arrToListCands.any fun c => c.fid == 2 && !c.natMeasure))
  let arrV2LL : Rt.Rc.Array.ListLayout := { nilTag := 2, consTag := 3 }
  let (arrTLBorrows, arrTLLowered) ← certLower arrToListProg false (forceOwned := false) (ll := arrV2LL)
  let arrTLPlan := PtrEq.buildPlan arrToListProg arrToListL arrTLBorrows
  expect "v2 arr.toList: buildPlan includes arrToListEq (fid 2) via entryCaseWordInj (.proj)"
    (PtrEq.lookupEntry arrTLPlan 2).isSome
  let some arrTLFn2 := arrTLLowered.program.funcs[2]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 2 (v2 arr.toList)")
  expect "v2 arr.toList: lowered arrToListEq block 0 is `br .eq .w64 p0 p1 1 2`"
    (isPtrEqBranch arrTLFn2 0 1)

  -- 7. PtrEq-v2: zero-alloc 3-arg `bytesEqRev` (`natMeasure = true`) + `keyEqArr` (`natMeasure = false`),
  -- plus negative safety control rejecting unguarded `.arr .get`.
  let bytesEqRevFun (fid : Nat) (guarded : Bool) : Fir.Fun :=
    let i := 0; let a := 1; let b := 2
    let j := 3; let sa := 4; let sb := 5; let ina := 6; let xa := 7
    let inb := 8; let xb := 9; let na := 10; let nb := 11; let eqb := 12
    let rt := 13; let rf := 14
    let stepBody : Fir.Code :=
      if guarded then
        .bind sa (.prim (.arr .size) [.var a]) (
          .bind sb (.prim (.arr .size) [.var b]) (
            .bind ina (.prim .natBlt [.var j, .var sa]) (
              .jp 0 [xa] false
                (.bind inb (.prim .natBlt [.var j, .var sb]) (
                  .jp 1 [xb] false
                    (.bind na (.prim (.word .w8 .toNat) [.var xa]) (
                      .bind nb (.prim (.word .w8 .toNat) [.var xb]) (
                        .bind eqb (.prim .natBeq [.var na, .var nb]) (
                          .case eqb [
                            .mk kTrue (.tcall fid [.var j, .var a, .var b]),
                            .mk kFalse (mkFalseRet rf)
                          ] none))))
                    (.case inb [
                      .mk kTrue (.bind 21 (.prim (.arr .get) [.var b, .var j]) (.jmp 1 [.var 21])),
                      .mk kFalse (.jmp 1 [.lit (.nat 0)])
                    ] none)))
                (.case ina [
                  .mk kTrue (.bind 20 (.prim (.arr .get) [.var a, .var j]) (.jmp 0 [.var 20])),
                  .mk kFalse (.jmp 0 [.lit (.nat 0)])
                ] none))))
      else
        .bind xa (.prim (.arr .get) [.var a, .var j]) (
          .bind xb (.prim (.arr .get) [.var b, .var j]) (
            .bind na (.prim (.word .w8 .toNat) [.var xa]) (
              .bind nb (.prim (.word .w8 .toNat) [.var xb]) (
                .bind eqb (.prim .natBeq [.var na, .var nb]) (
                  .case eqb [
                    .mk kTrue (.tcall fid [.var j, .var a, .var b]),
                    .mk kFalse (mkFalseRet rf)
                  ] none)))))
    { key := .const fid [], params := [(i, .tobj), (a, .tobj), (b, .tobj)], vars := 25, joins := 2
      body :=
        .case i [
          .mk kNatZero (mkTrueRet rt),
          .mk kNatSucc (.bind j (.proj i kNatSucc 0) stepBody)
        ] none }
  let keyEqArrFun (fid revId : Nat) : Fir.Fun :=
    let a := 0; let b := 1; let aa := 2; let ba := 3
    let sa := 4; let sb := 5; let eqs := 6; let rf := 7
    { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 8, joins := 0
      body :=
        .bind aa (.proj a kArrBox 0) (
          .bind ba (.proj b kArrBox 0) (
            .bind sa (.prim (.arr .size) [.var aa]) (
              .bind sb (.prim (.arr .size) [.var ba]) (
                .bind eqs (.prim .natBeq [.var sa, .var sb]) (
                  .case eqs [
                    .mk kTrue (.tcall revId [.var sa, .var aa, .var ba]),
                    .mk kFalse (mkFalseRet rf)
                  ] none))))) }
  let keyArrMain : Fir.Fun :=
    let a := 0; let b := 1; let r := 2
    { key := .const 0 [], params := [(a, .tobj), (b, .tobj)], vars := 3, joins := 0
      body := .bind r (.call 2 [.var a, .var b]) (.ret (.var r)) }
  let keyArrProg : Fir.Program :=
    let funs := [keyArrMain, bytesEqRevFun 1 true, keyEqArrFun 2 1]
    { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
      size := funs.length
      exports := [0]
      ctors := arrV2Ctors
      known := arrV2Known }
  let keyArrL := ArrayNative.verifiedArrLayout keyArrProg
  let keyArrCands := PtrEq.discoverPtrEqCandsCtorBounded keyArrProg keyArrL.cert
  expect "v2 zero-alloc arr: discover finds bytesEqRev (prefixLen=1, natMeasure=true) & keyEqArr (prefixLen=0, natMeasure=false)"
    ((keyArrCands.any fun c => c.fid == 1 && c.prefixLen == 1 && c.natMeasure) &&
     (keyArrCands.any fun c => c.fid == 2 && c.prefixLen == 0 && !c.natMeasure))
  let (keyArrBorrows, keyArrLowered) ← certLower keyArrProg false (forceOwned := false) (ll := arrV2LL)
  let keyArrPlan := PtrEq.buildPlan keyArrProg keyArrL keyArrBorrows
  expect "v2 zero-alloc arr: buildPlan skips natMeasure helper (fid 1) and guards keyEqArr (fid 2)"
    ((PtrEq.lookupEntry keyArrPlan 1).isNone && (PtrEq.lookupEntry keyArrPlan 2).isSome)
  let some keyArrFn2 := keyArrLowered.program.funcs[2]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 2 (v2 zero-alloc arr)")
  expect "v2 zero-alloc arr: lowered keyEqArr block 0 is `br .eq .w64 p0 p1 1 2`"
    (isPtrEqBranch keyArrFn2 0 1)

  let unguardedArrProg : Fir.Program :=
    let funs := [keyArrMain, bytesEqRevFun 1 false, keyEqArrFun 2 1]
    { funs := Src.NatMap.ofList (funs.zipIdx.map fun (fd, i) => (i, fd))
      size := funs.length
      exports := [0]
      ctors := arrV2Ctors
      known := arrV2Known }
  let unguardedArrL := ArrayNative.verifiedArrLayout unguardedArrProg
  expect "v2 negative safety: unguarded `.arr .get` without dominating `natBlt` rejected"
    (PtrEq.discoverPtrEqCandsCtorBounded unguardedArrProg unguardedArrL.cert).isEmpty

  -- 8. Counted-cells (`natCells := true`) borrows, `@unique`, FBIP `reset`/`reuse`,
  --    `canBorrowProj` `.case`-arm cache probe, and inline immortal skip (`slt 0 → joinLbl`).
  let (cellsBodies, cellsBorrows, cellsUniqs) := Own.Plain.Live.liveMapCellsFull treeProg
  let cellsProp := Own.Plain.Certificate.proposalNatCells treeProg cellsBodies cellsBorrows cellsUniqs
  let cellsAdmitted ← match Own.Plain.Certificate.admitNatCells treeProg cellsProp with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL PtrEqTests: admitNatCells(treeProg): {e}")
  expect "nat-cells liveMapCellsFull: treeEq & treeEqFO inferred fully borrowed"
    (cellsAdmitted.borrows.getD 1 [] == [true, true] &&
     cellsAdmitted.borrows.getD 2 [] == [true, true, true])
  let some cellsCfg := generate treeProg cellsAdmitted.bodies
    | throw (IO.userError "FAIL PtrEqTests: generate(treeProg, natCells) failed")
  expect "nat-cells liveMapCellsFull: checkScopedProgramN true accepts borrowed treeProg"
    (checkScopedProgramN true treeProg cellsAdmitted.bodies cellsCfg
      cellsAdmitted.borrows cellsAdmitted.uniqs)
  let cellsLowered ← match ArrayInline.lowerNative { names := ["main"] } treeProg
      cellsAdmitted.bodies cellsCfg cellsAdmitted.borrows cellsAdmitted.uniqs {} true {} with
    | .ok l => pure l
    | .error e => throw (IO.userError s!"FAIL PtrEqTests: lowerNative(treeProg, natCells): {e}")
  let some cellsFn1 := cellsLowered.program.funcs[1]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 1 (nat-cells borrowed)")
  let some cellsFn2 := cellsLowered.program.funcs[2]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 2 (nat-cells borrowed)")
  expect "nat-cells borrowed: self-tail treeEq guards Block 1 & Block 2 is cold 0-stmt `ret [ctor0Word 1]`"
    (isLoopPtrEqGuard cellsFn1 0 1 && isZeroDecFastRet cellsFn1 2 1)
  expect "nat-cells borrowed: self-tail treeEqFO guards Block 1 & Block 2 is cold 0-stmt `ret [ctor0Word 1]`"
    (isLoopPtrEqGuard cellsFn2 1 2 && isZeroDecFastRet cellsFn2 2 1)

  -- `liveMapCellsFull` on `exprProg` (with `Nat` prims `natBeq`/`natSub`) passes `admitNatCells`
  -- and marks `exprEq` / `exprEqFO` borrowed.
  let (eCellsB, eCellsBrw, eCellsU) := Own.Plain.Live.liveMapCellsFull exprProg
  let eCellsProp := Own.Plain.Certificate.proposalNatCells exprProg eCellsB eCellsBrw eCellsU
  let eCellsAdm ← match Own.Plain.Certificate.admitNatCells exprProg eCellsProp with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL PtrEqTests: admitNatCells(exprProg): {e}")
  expect "nat-cells liveMapCellsFull: exprProg (with Nat prims) borrows exprEq & exprEqFO"
    (eCellsAdm.borrows.getD 2 [] == [true, true] &&
     eCellsAdm.borrows.getD 3 [] == [true, true, true])

  -- `canBorrowProj` across `.case` arms (`arrGet` cache probe emits 0 RC on `none` miss arm).
  let kNone : Key.CtorKey := .src 40
  let kSome : Key.CtorKey := .src 41
  let probeCtors : List Lam.CtorInfo :=
    [{ key := kFalse, tag := 0, arity := 0 },
     { key := kTrue,  tag := 1, arity := 0 },
     { key := kNone,  tag := 2, arity := 0 },
     { key := kSome,  tag := 3, arity := 1 }]
  let probeFun : Fir.Fun :=
    let arr := 0; let idx := 1; let v := 2; let x := 3
    { key := .const 1 [], params := [(arr, .tobj), (idx, .tobj)], vars := 4, joins := 0
      body :=
        .bind v (.prim (.arr .get) [.var arr, .var idx]) (
          .case v [
            .mk kNone (.ret (.lit (.nat 0))),
            .mk kSome (.bind x (.proj v kSome 0) (.ret (.var x)))
          ] none) }
  let probeMain : Fir.Fun :=
    let arr := 0; let idx := 1; let r := 2
    { key := .const 0 [], params := [(arr, .tobj), (idx, .tobj)], vars := 3, joins := 0
      body := .bind r (.call 1 [.var arr, .var idx]) (.ret (.var r)) }
  let probeProg : Fir.Program :=
    { funs := Src.NatMap.ofList [(0, probeMain), (1, probeFun)]
      size := 2, exports := [0], ctors := probeCtors, known := baseKnown }
  let (probeBodies, probeBorrows, probeUniqs) := Own.Plain.Live.liveMapCellsFull probeProg
  let probeProp := Own.Plain.Certificate.proposalNatCells probeProg probeBodies probeBorrows probeUniqs
  let probeAdm ← match Own.Plain.Certificate.admitNatCells probeProg probeProp with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL PtrEqTests: admitNatCells(probeProg): {e}")
  let probeMissZeroRc : Bool :=
    match probeAdm.bodies.get? 1 with
    | some (.bind 2 (.prim (.arr .get) _) (.case 2 (.mk k (.ret _) :: _) _)) => k == kNone
    | _ => false
  expect "nat-cells canBorrowProj .case: arrGet cache probe emits 0 RC before case and on none arm"
    (probeAdm.borrows.getD 1 [] == [true, true] && probeMissZeroRc)

  -- FBIP `reset`/`reuse` + `@unique` under `natCells := true`.
  let swapTreeFun : Fir.Fun :=
    let t := 0; let l := 1; let r := 2; let res := 3
    { key := .const 1 [], params := [(t, .tobj)], vars := 4, joins := 0
      body :=
        .case t [
          .mk kLeaf0 (.ret (.var t)),
          .mk kNode (.bind l (.proj t kNode 0) (.bind r (.proj t kNode 1) (
            .bind res (.ctor treeNodeInfo [.var r, .var l]) (.ret (.var res)))))
        ] none }
  let swapMain : Fir.Fun :=
    let n := 0; let a := 1; let b := 2; let t := 3; let r := 4
    { key := .const 0 [], params := [(n, .tobj)], vars := 5, joins := 0
      body :=
        .bind a (.ctor leaf0Info []) (
        .bind b (.ctor wrapInfo [.var a]) (
        .bind t (.ctor treeNodeInfo [.var a, .var b]) (
        .bind r (.call 1 [.var t]) (.ret (.var r))))) }
  let swapProg : Fir.Program :=
    { funs := Src.NatMap.ofList [(0, swapMain), (1, swapTreeFun)]
      size := 2, exports := [0], ctors := treeCtors, known := baseKnown }
  let (swapBodies, swapBorrows, swapUniqs) := Own.Plain.Live.liveMapCellsFull swapProg
  let swapProp := Own.Plain.Certificate.proposalNatCells swapProg swapBodies swapBorrows swapUniqs
  let swapAdm ← match Own.Plain.Certificate.admitNatCells swapProg swapProp with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"FAIL PtrEqTests: admitNatCells(swapProg): {e}")
  expect "nat-cells liveMapCellsFull: FBIP reset/reuse + @unique admitted on swapTree"
    (Own.Plain.Certificate.hasReuseMap swapAdm.bodies &&
     swapAdm.uniqs.getD 1 ([], false) == ([true], true))

  -- Stage 2: inline RC `.inc` and `.dec` fast paths skip immortal (`rc < 0`) inline via
  -- `.br .slt .w32 (.v t0) (.imm 0) ⟨joinLbl, []⟩ ⟨cur + 2, []⟩` (not jumping to a cold block).
  let hasInlineImmortalSkip (fn : Lir.Func) : Bool :=
    fn.blocks.any fun blk =>
      match blk.term with
      | .br .slt .w32 _ (.imm 0) ⟨joinLbl, _⟩ _ =>
        match fn.blocks[joinLbl]? with
        | some joinBlk => !joinBlk.cold
        | none => false
      | _ => false
  let some mainFnCells := cellsLowered.program.funcs[0]?
    | throw (IO.userError "FAIL PtrEqTests: missing func 0 (nat-cells)")
  expect "ArrayInline.stepSingle: inline RC uses hot `slt .w32 rc 0 → non-cold joinLbl` immortal skip"
    (hasInlineImmortalSkip mainFnCells)

  -- 9. Regression tests for Gems #2 (`UntailBorrow`), #3 (immediate RC elision), #4 (`WordToNatFuse`).
  -- 9a. Gem #3: scalar/immediate shapes (`Bool` return of recursive `treeEq`, `Mode` param of `treeEqFO`)
  --     produce zero `decWrapper` calls in `cellsFn1` / `cellsFn2` (borrowed `treeEq` / `treeEqFO`).
  let decWrapId :=
    (Native.Layout.mk cellsCfg.base.size (cellsCfg.base.ctors.filter (·.arity > 0))).decWrapper
  let callsDec (fn : Lir.Func) : Bool :=
    fn.blocks.any fun blk =>
      blk.body.any fun stmt =>
        match stmt with
        | .call _ callee _ => callee == decWrapId
        | _ => false
  expect "Gem #3 (immediate RC elision): borrowed treeEq has 0 decWrapper calls on Bool return"
    (!callsDec cellsFn1 && !callsDec cellsFn2)
  -- Also verify Gem #3 elides an owned `.enum`-shaped prefix parameter (`Bool`) from `PtrEq` fast-path decs:
  let boolPrefixMain : Fir.Fun :=
    let depth := 4
    let body : Fir.Code :=
      .bind 1 (.ctor leaf0Info []) (
      .bind 2 (.ctor wrapInfo [.var 1]) (
        chainDag 2 depth fun t =>
          .bind (t + 1) (.ctor trueInfo []) (
            .bind (t + 2) (.call 1 [.var (t + 1), .var t, .var t]) (.ret (.var (t + 2))))))
    { key := .const 0 [], params := [(0, .tobj)], body, vars := 2 + depth + 5, joins := 0 }
  let boolPrefixProg : Fir.Program :=
    { funs := Src.NatMap.ofList [(0, boolPrefixMain), (1, treeEqFOFun 1)]
      size := 2, exports := [0], ctors := treeCtors, known := baseKnown }
  let bpArrL := ArrayNative.verifiedArrLayoutCells boolPrefixProg
  let bpPlan := PtrEq.buildPlan boolPrefixProg bpArrL .leaf
  expect "Gem #3 (immediate RC elision): owned Bool prefix param elided from PtrEq ownedTaggedIdx ([1, 2])"
    (match PtrEq.lookupEntry bpPlan 1 with
     | some e => e.ownedTaggedIdx == [1, 2]
     | none => false)

  -- 9b. Gem #2 (`UntailBorrow`): a non-self acyclic tail call from `wrapper` passing a newly
  --     allocated local `Tree` into `treeEq` would poison `treeEq`'s borrow signature without
  --     `UntailBorrow`; after `Own.Plain.UntailBorrow.run`, the tail call is untailed and
  --     `liveMapCellsFull` marks BOTH params of `treeEq` borrowed (`[true, true]`).
  let untailWrapper : Fir.Fun :=
    let a := 0; let l0 := 1; let b := 2
    { key := .const 1 [], params := [(a, .tobj)], vars := 3, joins := 0
      body :=
        .bind l0 (.ctor leaf0Info []) (
          .bind b (.ctor wrapInfo [.var l0]) (
            .tcall 2 [.var a, .var b])) }
  let untailMain : Fir.Fun :=
    let a := 0; let r := 1
    { key := .const 0 [], params := [(a, .tobj)], vars := 2, joins := 0
      body := .bind r (.call 1 [.var a]) (.ret (.var r)) }
  let untailProg : Fir.Program :=
    { funs := Src.NatMap.ofList [(0, untailMain), (1, untailWrapper), (2, treeEqFun 2)]
      size := 3, exports := [0], ctors := treeCtors, known := baseKnown }
  let (_, brwBefore, _) := Own.Plain.Live.liveMapCellsFull untailProg
  let untailOpt := Own.Plain.UntailBorrow.run untailProg
  let (_, brwAfter, _) := Own.Plain.Live.liveMapCellsFull untailOpt
  expect "Gem #2 (UntailBorrow): raw non-self tcall with local alloc poisons treeEq param 1"
    (brwBefore.getD 2 [] == [true, false])
  expect "Gem #2 (UntailBorrow): UntailBorrow untails acyclic tcall and restores [true, true] borrow"
    (brwAfter.getD 2 [] == [true, true])

  -- 9b-ii. Gem #2 (`UntailBorrow` canBorrows/mustBorrows): mirrors `hexprEqFO` where the callee
  --        allocates a temporary constructor from param 0 (safe when callers keep param 0 live),
  --        while a moved-param caller passes a `jmp`-used parameter via acyclic `tcall`.
  let keptCtorEq : Fir.Fun :=
    let a := 0; let b := 1; let tmp := 2; let r := 3
    { key := .const 2 [], params := [(a, .tobj), (b, .tobj)], vars := 4, joins := 0
      body :=
        .bind tmp (.ctor wrapInfo [.var a]) (
          .case tmp [
            .mk kWrap (.bind r (.call 3 [.var a, .var b]) (.ret (.var r)))
          ] none) }
  let movedTcaller : Fir.Fun :=
    let x := 0; let y := 1; let p := 2
    { key := .const 1 [], params := [(x, .tobj), (y, .tobj)], vars := 3, joins := 1
      body :=
        .jp 0 [p] false (.tcall 2 [.var p, .var y]) (
          .jmp 0 [.var x]) }
  let keptMain : Fir.Fun :=
    let a := 0; let b := 1; let l0 := 2; let m := 3; let r1 := 4; let r2 := 5; let pair := 6
    { key := .const 0 [], params := [(a, .tobj), (b, .tobj)], vars := 7, joins := 0
      body :=
        .bind l0 (.ctor leaf0Info []) (
          .bind m (.ctor wrapInfo [.var l0]) (
            .bind r1 (.call 1 [.var m, .var b]) (
              .bind r2 (.call 2 [.var a, .var b]) (
                .bind pair (.ctor nodeInfo [.var a, .var b]) (.ret (.var pair)))))) }
  let keptProg : Fir.Program :=
    { funs := Src.NatMap.ofList
        [(0, keptMain), (1, movedTcaller), (2, keptCtorEq), (3, treeEqFun 3)]
      size := 4, exports := [0], ctors := treeCtors, known := baseKnown }
  let (_, keptBrwBefore, _) := Own.Plain.Live.liveMapCellsFull keptProg
  let keptOpt := Own.Plain.UntailBorrow.run keptProg
  let (_, keptBrwAfter, _) := Own.Plain.Live.liveMapCellsFull keptOpt
  expect "Gem #2 (UntailBorrow can/must): moved-caller tcall poisons kept-live ctor-allocating callee"
    (keptBrwBefore.getD 2 [] == [false, true])
  expect "Gem #2 (UntailBorrow can/must): UntailBorrow untails and restores [true, true] borrow"
    (keptBrwAfter.getD 2 [] == [true, true])

  -- 9c. Gem #4 (`WordToNatFuse`): `word .w64 .toNat` feeding `natBeq` is fused directly to
  --     `natBeq h1 h2` with 0 `.toNat` prims remaining, and `PtrEq` still certifies reflexivity.
  let kHashLeaf : Key.CtorKey := .src 50
  let kHashNode : Key.CtorKey := .src 51
  let hashCtors : List Lam.CtorInfo :=
    [{ key := kFalse, tag := 0, arity := 0 },
     { key := kTrue,  tag := 1, arity := 0 },
     { key := kHashLeaf, tag := 2, arity := 0 },
     { key := kHashNode, tag := 3, arity := 3 }]
  let hashEqFun (fid : Nat) : Fir.Fun :=
    let a := 0; let b := 1
    let ha := 2; let hb := 3; let hna := 4; let hnb := 5; let eqh := 6
    let al := 7; let ar := 8; let bl := 9; let br := 10; let eql := 11
    let rt := 12; let rf1 := 13; let rf2 := 14; let rf3 := 15; let rf4 := 16
    { key := .const fid [], params := [(a, .tobj), (b, .tobj)], vars := 17, joins := 0
      body :=
        .case a [
          .mk kHashLeaf (.case b [.mk kHashLeaf (mkTrueRet rt), .mk kHashNode (mkFalseRet rf1)] none),
          .mk kHashNode (.case b [
            .mk kHashLeaf (mkFalseRet rf2),
            .mk kHashNode (
              .bind ha (.proj a kHashNode 2) (
                .bind hb (.proj b kHashNode 2) (
                  .bind hna (.prim (.word .w64 .toNat) [.var ha]) (
                    .bind hnb (.prim (.word .w64 .toNat) [.var hb]) (
                      .bind eqh (.prim .natBeq [.var hna, .var hnb]) (
                        .case eqh [
                          .mk kFalse (mkFalseRet rf3),
                          .mk kTrue (
                            .bind al (.proj a kHashNode 0) (
                              .bind ar (.proj a kHashNode 1) (
                                .bind bl (.proj b kHashNode 0) (
                                  .bind br (.proj b kHashNode 1) (
                                    .bind eql (.call fid [.var al, .var bl]) (
                                      .case eql [
                                        .mk kTrue (.tcall fid [.var ar, .var br]),
                                        .mk kFalse (mkFalseRet rf4)
                                      ] none))))))
                        ] none))))))
          ] none)
        ] none }
  let hashMain : Fir.Fun :=
    let a := 0; let b := 1; let r := 2
    { key := .const 0 [], params := [(a, .tobj), (b, .tobj)], vars := 3, joins := 0
      body := .bind r (.call 1 [.var a, .var b]) (.ret (.var r)) }
  let hashProg : Fir.Program :=
    { funs := Src.NatMap.ofList [(0, hashMain), (1, hashEqFun 1)]
      size := 2, exports := [0], ctors := hashCtors, known := baseKnown }
  let hashOpt := Own.Plain.WordToNatFuse.run hashProg
  let fusedBodyNoToNat : Bool :=
    match hashOpt.fun? 1 with
    | some fd => !hasWordToNatCode fd.body
    | none => false
  let hashArrL := ArrayNative.verifiedArrLayout hashOpt
  let hashCands := PtrEq.discoverPtrEqCandsCtorBounded hashOpt hashArrL.cert
  expect "Gem #4 (WordToNatFuse): fuses UInt64.toNat + natBeq with 0 .toNat prims remaining"
    fusedBodyNoToNat
  expect "Gem #4 (WordToNatFuse): fused hashEq still certified reflexive by PtrEq discover"
    (hashCands.any fun c => c.fid == 1 && c.prefixLen == 0 && c.trueCtor == kTrue)

end IxCCTests.Cfg.Rc.PtrEqTests
