import IxCC.Rt.Lower
import IxCC.Rt.NatCells.LowerRaw

/-!
# Clean First-Order `Cfg → Lir` Raw-Aware Lowering (`IxCC.Bootstrap.SelfHost.RtLowerClean`)

Self-hostable, zero-`StateT`, zero-continuation-closure, zero-`List.mapM` mirror of
`IxCC.Rt.LowerRaw.functions` (supporting full raw unboxed 64/32/16/8-bit scalar words,
hardware limb primitives, tagged `Nat`, native arrays via `ArrayNative.consumeAll`,
ADTs, closures, RC, and fused boolean switches).

Replaces `IxCC.Rt.Lower.M := StateT St (Except Error)` and higher-order combinators
(`check`, `withCoercedArgs`, `divMod`'s `zero` callback) with direct concrete state
passing (`St → RRes α`), cutting P8 closure keys from ~1,047 (`dw = 5,770M`) down to ~0.
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.RtLowerClean

open IxCC.Fir (FunId)
open IxCC.Lir (VReg Label Word)
open IxCC.Rt
open IxCC.Rt.Lower (Tables Tgt PEdge PTerm PBlock St ctxAt mem retag tagMask compareOf
  unsnoc KeyKind keyKind zeroEdge succEdge boolEdge useCounts fusable chunkBlocks
  chunkStarts resolveChunks reachable reachClosed pruneWith misordered maxVar)
open IxCC.Rt.LowerRaw (RawTables lirWidth isRawVar hasRawVar edgeNeedsCoerce isNatRaw64
  mulImm? mulImmBound mulImmRhs capBound)

private inductive RRes (α : Type) where
  | ok (val : α) (st : St)
  | err (msg : String)

/-! ## Pure State Transformers (Zero `StateT`) -/

private def emit (s : IxCC.Lir.Stmt) (st : St) : St :=
  { st with acc := s :: st.acc }

private def freshReg (st : St) : VReg × St :=
  (st.fresh, { st with fresh := st.fresh + 1 })

private def newLabel (st : St) : Nat × St :=
  (st.next, { st with next := st.next + 1 })

private def put (l : Nat) (b : PBlock) (st : St) : St :=
  { st with done := st.done.insert l b }

private def close (t : PTerm) (st : St) : St :=
  { st with
    done := st.done.insert st.cur { params := st.params, body := st.acc.reverse, term := t }
    params := [], acc := [] }

private def openAt (l : Nat) (params : List VReg := []) (st : St) : St :=
  { st with cur := l, params, acc := [] }

private def coldBlock (t : PTerm) (st : St) : Nat × St :=
  let (l, st1) := newLabel st
  (l, put l { term := t, cold := true } st1)

private def loc (l : Nat) : PEdge := ⟨.loc l, []⟩

private def assign (x : VReg) (r : IxCC.Lir.Rhs) (st : St) : St :=
  emit (.assign x r) st

private def temp (r : IxCC.Lir.Rhs) (st : St) : IxCC.Lir.Arg × St :=
  let (t, st1) := freshReg st
  (.v t, assign t r st1)

private def bin (o : IxCC.Lir.BinOp) (a b : IxCC.Lir.Arg) (st : St) : IxCC.Lir.Arg × St :=
  temp (.bin o .w64 a b) st

private def checkBr (r : IxCC.Sem.Resource) (c : IxCC.Lir.Cond) (a b : IxCC.Lir.Arg)
    (failOnTrue : Bool) (st : St) : St :=
  let (bad, st1) := coldBlock (.fail r) st
  let (cont, st2) := newLabel st1
  let term :=
    if failOnTrue then PTerm.br c a b (loc bad) (loc cont)
    else PTerm.br c a b (loc cont) (loc bad)
  openAt cont [] (close term st2)

private def checkBrOvf (r : IxCC.Sem.Resource) (o : IxCC.Lir.Ovf) (x : VReg)
    (a b : IxCC.Lir.Arg) (st : St) : St :=
  let (bad, st1) := coldBlock (.fail r) st
  let (cont, st2) := newLabel st1
  openAt cont [] (close (.brOvf o x a b (loc cont) (loc bad)) st2)

/-! ## Operands & Coercions -/

private def operandClean (f : FunId) : IxCC.Fir.Arg → Except String (Option IxCC.Lir.Arg)
  | .var x => .ok (some (.v x))
  | .lit (.nat n) => .ok ((natWord n).map .imm)
  | .lit (.str _) => .error s!"rt.string: function {f} uses a string literal"
  | .erased => .ok (some (.imm erasedWord))

private def rawOperandClean (f : FunId) : IxCC.Fir.Arg → Except String (Option IxCC.Lir.Arg)
  | .var x => .ok (some (.v x))
  | .lit (.nat n) => .ok (if n < 2 ^ 64 then some (.imm (UInt64.ofNat n)) else none)
  | .lit (.str _) => .error s!"rt.string: function {f} uses a string literal"
  | .erased => .ok none

private def operandsAtClean (f : FunId) :
    List Bool → List IxCC.Fir.Arg → Except String (Option (List IxCC.Lir.Arg))
  | _, [] => .ok (some [])
  | raw, a :: as =>
      let first : Except String (Option IxCC.Lir.Arg) := match a with
        | .var x => .ok (some (.v x))
        | _ => if raw.headD false then rawOperandClean f a else operandClean f a
      match first with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some la) =>
          match operandsAtClean f raw.tail as with
          | .error e => .error e
          | .ok none => .ok none
          | .ok (some las) => .ok (some (la :: las))

private def checked64 (x : VReg) (r : IxCC.Lir.Arg) (st : St) : St :=
  let st1 := checkBr .natOverflow .ugt r (.imm 0x7fffffffffffffff) true st
  assign x (retag r) st1

private def toRaw (f : FunId) (R : RawTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      if (R.varWidth f y).isSome then .ok (some (.v y)) st
      else
        let (u, st1) := bin .shr (.v y) (.imm 1) st
        .ok (some u) st1
  | .lit (.nat n) =>
      .ok (if n < 2 ^ 64 then some (.imm (UInt64.ofNat n)) else none) st
  | .lit (.str _) => .err s!"rt.string: function {f} uses a string literal"
  | .erased => .ok none st

private def toTagged (f : FunId) (R : RawTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      match R.varWidth f y with
      | none => .ok (some (.v y)) st
      | some .w64 =>
          let (t, st1) := freshReg st
          let st2 := checked64 t (.v y) st1
          .ok (some (.v t)) st2
      | some _ =>
          let (t, st1) := temp (retag (.v y)) st
          .ok (some t) st1
  | _ =>
      match operandClean f a with
      | .error e => .err e
      | .ok r => .ok r st

private def coerceArgs (f : FunId) (R : RawTables) :
    List (Option IxCC.Src.Width) → List IxCC.Fir.Arg → St → RRes (Option (List IxCC.Lir.Arg))
  | _, [], st => .ok (some []) st
  | ws, a :: as, st =>
      let one := match ws.headD none with
        | some _ => toRaw f R a st
        | none => toTagged f R a st
      match one with
      | .err e => .err e
      | .ok none st1 => .ok none st1
      | .ok (some la) st1 =>
          match coerceArgs f R ws.tail as st1 with
          | .err e => .err e
          | .ok none st2 => .ok none st2
          | .ok (some las) st2 => .ok (some (la :: las)) st2

private def deliverRaw (x : VReg) (want : Option IxCC.Src.Width) (srcW : IxCC.Src.Width)
    (r : IxCC.Lir.Arg) (st : St) : St :=
  match want with
  | some _ => assign x (.arg r) st
  | none =>
      match srcW with
      | .w64 => checked64 x r st
      | _ => assign x (retag r) st

/-! ## Primitives (Tagged + Raw Word + Raw Nat) -/

private def untag (a : IxCC.Lir.Arg) (st : St) : IxCC.Lir.Arg × St :=
  match a with
  | .imm w => (.imm (w >>> 1), st)
  | _ => bin .shr a (.imm 1) st

private def divModVar (x : VReg) (o : IxCC.Lir.BinOp) (isMod : Bool)
    (a b : IxCC.Lir.Arg) (st : St) : St :=
  let (nz, st1) := newLabel st
  let (fast32, st2) := newLabel st1
  let (slow64, st3) := newLabel st2
  let (zBlk, st4) := newLabel st3
  let (join, st5) := newLabel st4
  let st6 := openAt nz [] (close (.br .eq b (.imm 1) (loc zBlk) (loc nz)) st5)
  let (u, st7) := untag a st6
  let (y, st8) := untag b st7
  let (uy, st9) := bin .or u y st8
  let (hi, st10) := bin .shr uy (.imm 32) st9
  let st11 := close (.br .ne hi (.imm 0) (loc slow64) (loc fast32)) st10
  let (q32, st12) := freshReg st11
  let (r32, st13) := freshReg st12
  let st14 := put fast32 {
    body := [.assign q32 (.bin o .w32 u y), .assign r32 (retag (.v q32))]
    term := .jump ⟨.loc join, [.v r32]⟩ } st13
  let (q64, st15) := freshReg st14
  let (r64, st16) := freshReg st15
  let st17 := put slow64 {
    body := [.assign q64 (.bin o .w64 u y), .assign r64 (retag (.v q64))]
    term := .jump ⟨.loc join, [.v r64]⟩
    cold := true } st16
  let zVal := if isMod then a else .imm 1
  let st18 := put zBlk { term := .jump ⟨.loc join, [zVal]⟩, cold := true } st17
  openAt join [x] st18

private def divMod (x : VReg) (o : IxCC.Lir.BinOp) (isMod : Bool)
    (a b : IxCC.Lir.Arg) (st : St) : St :=
  match b with
  | .imm w =>
      if w == 1 then assign x (.arg (if isMod then a else .imm 1)) st
      else if w == 3 then
        if !isMod then assign x (.arg a) st else assign x (.arg (.imm 1)) st
      else if w == 5 then
        if !isMod then
          let (u, st1) := untag a st
          assign x (.bin .or .w64 u (.imm 1)) st1
        else assign x (.bin .and .w64 a (.imm 3)) st
      else if w == 9 then
        if !isMod then
          let (u, st1) := bin .shr a (.imm 2) st
          assign x (.bin .or .w64 u (.imm 1)) st1
        else assign x (.bin .and .w64 a (.imm 7)) st
      else
        let (u, st1) := untag a st
        let (q, st2) := bin o u (.imm (w >>> 1)) st1
        assign x (retag q) st2
  | _ => divModVar x o isMod a b st

private def clz64Code (x : VReg) (u : IxCC.Lir.Arg) (tagged : Bool) (st : St) : St :=
  let (zBlk, st1) := newLabel st
  let (nzBlk, st2) := newLabel st1
  let (join, st3) := newLabel st2
  let st4 := close (.br .eq u (.imm 0) (loc zBlk) (loc nzBlk)) st3
  let st5 := put zBlk { term := .jump ⟨.loc join, [.imm (if tagged then 129 else 64)]⟩, cold := true } st4
  let (b, st6) := freshReg st5
  let (r, st7) := freshReg st6
  let st8 :=
    if tagged then
      let (t, st7a) := freshReg st7
      put nzBlk {
        body := [.assign b (.bsr64 u), .assign r (.bin .sub .w64 (.imm 63) (.v b)), .assign t (retag (.v r))]
        term := .jump ⟨.loc join, [.v t]⟩ } st7a
    else
      put nzBlk {
        body := [.assign b (.bsr64 u), .assign r (.bin .sub .w64 (.imm 63) (.v b))]
        term := .jump ⟨.loc join, [.v r]⟩ } st7
  openAt join [x] st8

private def wordCount (w : IxCC.Src.Width) (b : IxCC.Lir.Arg) (st : St) : IxCC.Lir.Arg × St :=
  let (y, st1) := bin .shr b (.imm 1) st
  bin .and y (.imm (UInt64.ofNat (w.bits - 1))) st1

private def word64 (f : FunId) (x : VReg) (op : IxCC.Src.WordOp)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, as with
  | .add, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (v, st2) := bin .shr b (.imm 1) st1
      let (r, st3) := bin .add u v st2
      .ok () (checked64 x r st3)
  | .sub, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (v, st2) := bin .shr b (.imm 1) st1
      let (r, st3) := bin .sub u v st2
      .ok () (checked64 x r st3)
  | .mul, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (v, st2) := bin .shr b (.imm 1) st1
      let (r, st3) := bin .mul u v st2
      .ok () (checked64 x r st3)
  | .shiftLeft, [a, b] =>
      let (s, st1) := wordCount .w64 b st
      let (u, st2) := bin .shr a (.imm 1) st1
      let (r, st3) := bin .shl u s st2
      .ok () (checked64 x r st3)
  | .complement, [a] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (r, st2) := bin .xor u (.imm 0xFFFFFFFFFFFFFFFF) st1
      .ok () (checked64 x r st2)
  | .neg, [a] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (r, st2) := bin .sub (.imm 0) u st1
      .ok () (checked64 x r st2)
  | .ofNat, [a] => .ok () (assign x (.arg a) st)
  | .clz64, [a] =>
      let (u, st1) := bin .shr a (.imm 1) st
      .ok () (clz64Code x u true st1)
  | .mulWideLo, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (v, st2) := bin .shr b (.imm 1) st1
      let (lo, st3) := freshReg st2
      let (hi, st4) := freshReg st3
      .ok () (checked64 x (.v lo) (emit (.limb lo hi (.mulWide64 u v)) st4))
  | .mulWideHi, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (v, st2) := bin .shr b (.imm 1) st1
      let (lo, st3) := freshReg st2
      let (hi, st4) := freshReg st3
      .ok () (checked64 x (.v hi) (emit (.limb lo hi (.mulWide64 u v)) st4))
  | .divWideQ, [hi, lo, d] =>
      let (uhi, st1) := bin .shr hi (.imm 1) st
      let (ulo, st2) := bin .shr lo (.imm 1) st1
      let (ud, st3) := bin .shr d (.imm 1) st2
      let (q, st4) := freshReg st3
      let (r, st5) := freshReg st4
      .ok () (checked64 x (.v q) (emit (.limb q r (.divWide64 uhi ulo ud)) st5))
  | .divWideR, [hi, lo, d] =>
      let (uhi, st1) := bin .shr hi (.imm 1) st
      let (ulo, st2) := bin .shr lo (.imm 1) st1
      let (ud, st3) := bin .shr d (.imm 1) st2
      let (q, st4) := freshReg st3
      let (r, st5) := freshReg st4
      .ok () (checked64 x (.v r) (emit (.limb q r (.divWide64 uhi ulo ud)) st5))
  | .addCarryLo, [a, b, c] =>
      let (ua, st1) := bin .shr a (.imm 1) st
      let (ub, st2) := bin .shr b (.imm 1) st1
      let (uc, st3) := bin .shr c (.imm 1) st2
      let (s, st4) := freshReg st3
      let (co, st5) := freshReg st4
      .ok () (checked64 x (.v s) (emit (.limb s co (.addCarry64 ua ub uc)) st5))
  | .addCarryOut, [a, b, c] =>
      let (ua, st1) := bin .shr a (.imm 1) st
      let (ub, st2) := bin .shr b (.imm 1) st1
      let (uc, st3) := bin .shr c (.imm 1) st2
      let (s, st4) := freshReg st3
      let (co, st5) := freshReg st4
      .ok () (assign x (retag (.v co)) (emit (.limb s co (.addCarry64 ua ub uc)) st5))
  | .subBorrowLo, [a, b, c] =>
      let (ua, st1) := bin .shr a (.imm 1) st
      let (ub, st2) := bin .shr b (.imm 1) st1
      let (uc, st3) := bin .shr c (.imm 1) st2
      let (d, st4) := freshReg st3
      let (bo, st5) := freshReg st4
      .ok () (checked64 x (.v d) (emit (.limb d bo (.subBorrow64 ua ub uc)) st5))
  | .subBorrowOut, [a, b, c] =>
      let (ua, st1) := bin .shr a (.imm 1) st
      let (ub, st2) := bin .shr b (.imm 1) st1
      let (uc, st3) := bin .shr c (.imm 1) st2
      let (d, st4) := freshReg st3
      let (bo, st5) := freshReg st4
      .ok () (assign x (retag (.v bo)) (emit (.limb d bo (.subBorrow64 ua ub uc)) st5))
  | _, _ => .err s!"rt.prim: function {f}: unsupported w64 word op"

private def wordNarrow (f : FunId) (x : VReg) (w : IxCC.Src.Width) (op : IxCC.Src.WordOp)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, as with
  | .add, [a, b] =>
      let (s, st1) := bin .add a b st
      let (t, st2) := bin .sub s (.imm 1) st1
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st2)
  | .sub, [a, b] =>
      let (d, st1) := bin .sub a b st
      let (t, st2) := bin .or d (.imm 1) st1
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st2)
  | .mul, [a, b] =>
      let (u, st1) := bin .shr a (.imm 1) st
      let (c, st2) := bin .sub b (.imm 1) st1
      let (m, st3) := bin .mul u c st2
      let (t, st4) := bin .or m (.imm 1) st3
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st4)
  | .shiftLeft, [a, b] =>
      let (s, st1) := wordCount w b st
      let (c, st2) := bin .sub a (.imm 1) st1
      let (m, st3) := bin .shl c s st2
      let (t, st4) := bin .or m (.imm 1) st3
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st4)
  | .complement, [a] =>
      let (t, st1) := bin .xor a (.imm (tagMask w - 1)) st
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st1)
  | .neg, [a] =>
      let (t, st1) := bin .sub (.imm 2) a st
      .ok () (assign x (.bin .and .w64 t (.imm (tagMask w))) st1)
  | .ofNat, [a] => .ok () (assign x (.bin .and .w64 a (.imm (tagMask w))) st)
  | _, _ => .err s!"rt.prim: function {f}: unsupported narrow word op"

private def wordTagged (f : FunId) (x : VReg) (w : IxCC.Src.Width) (op : IxCC.Src.WordOp)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, as with
  | .div, [a, b] => .ok () (divMod x .udiv false a b st)
  | .mod, [a, b] => .ok () (divMod x .urem true a b st)
  | .land, [a, b] => .ok () (assign x (.bin .and .w64 a b) st)
  | .lor, [a, b] => .ok () (assign x (.bin .or .w64 a b) st)
  | .xor, [a, b] =>
      let (d, st1) := bin .xor a b st
      .ok () (assign x (.bin .or .w64 d (.imm 1)) st1)
  | .shiftRight, [a, b] =>
      let (s, st1) := wordCount w b st
      let (r, st2) := bin .shr a s st1
      .ok () (assign x (.bin .or .w64 r (.imm 1)) st2)
  | .toNat, [a] => .ok () (assign x (.arg a) st)
  | .convert w', [a] =>
      if w.bits ≤ w'.bits then .ok () (assign x (.arg a) st)
      else .ok () (assign x (.bin .and .w64 a (.imm (tagMask w'))) st)
  | _, _ =>
      match w with
      | .w64 => word64 f x op as st
      | _ => wordNarrow f x w op as st

private def primitive (f : FunId) (T : Tables) (x : VReg) (op : IxCC.Lam.Prim)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, as with
  | .natAdd, [a, b] =>
      let (a', b', st1) := match a, b with
        | a, .imm w => (a, IxCC.Lir.Arg.imm (w - 1), st)
        | .imm w, b => (b, IxCC.Lir.Arg.imm (w - 1), st)
        | a, b => let (b1, st') := bin .sub b (.imm 1) st; (a, b1, st')
      .ok () (checkBrOvf .natOverflow .addC x a' b' st1)
  | .natSub, [a, b] =>
      let (d, st1) := bin .sub a b st
      let (r, st2) := bin .or d (.imm 1) st1
      .ok () (assign x (.select .ult .w64 a b (.imm 1) r) st2)
  | .natMul, [a, b] =>
      let mulGen (st0 : St) : St :=
        let (u, st1) := untag a st0
        let (t, st2) := bin .sub b (.imm 1) st1
        let (p, st3) := freshReg st2
        let st4 := checkBrOvf .natOverflow .mulOvf p u t st3
        assign x (.bin .or .w64 (.v p) (.imm 1)) st4
      match a with
      | .imm w =>
          if w == 5 then
            let st1 := checkBr .natOverflow .ugt b (.imm 0x7fffffffffffffff) true st
            match b with
            | .imm wb => .ok () (assign x (.arg (.imm (2 * wb - 1))) st1)
            | .v y => .ok () (assign x (.addr { base := some (.v y), index := some (y, .one), disp := -1 }) st1)
          else if w == 7 then
            let st1 := checkBr .natOverflow .ugt b (.imm 0x5555555555555555) true st
            match b with
            | .imm wb => .ok () (assign x (.arg (.imm (3 * wb - 2))) st1)
            | .v y => .ok () (assign x (.addr { base := some (.v y), index := some (y, .two), disp := -2 }) st1)
          else .ok () (mulGen st)
      | .v ya =>
          match b with
          | .v yb =>
              if ya == yb then
                let st1 := checkBr .natOverflow .ugt (.v ya) (.imm 0x16a09e667) true st
                let (u, st2) := bin .shr (.v ya) (.imm 1) st1
                let (t, st3) := bin .sub (.v ya) (.imm 1) st2
                let (p, st4) := bin .mul u t st3
                .ok () (assign x (.bin .or .w64 p (.imm 1)) st4)
              else .ok () (mulGen st)
          | _ => .ok () (mulGen st)
  | .natDiv, [a, b] => .ok () (divMod x .udiv false a b st)
  | .natMod, [a, b] => .ok () (divMod x .urem true a b st)
  | .natBeq, [a, b] =>
      match T.bools with
      | none => .err s!"rt.bool: function {f}: missing Bool pins"
      | some (t, e) => .ok () (assign x (.select .eq .w64 a b (.imm t) (.imm e)) st)
  | .natBle, [a, b] =>
      match T.bools with
      | none => .err s!"rt.bool: function {f}: missing Bool pins"
      | some (t, e) => .ok () (assign x (.select .ule .w64 a b (.imm t) (.imm e)) st)
  | .natBlt, [a, b] =>
      match T.bools with
      | none => .err s!"rt.bool: function {f}: missing Bool pins"
      | some (t, e) => .ok () (assign x (.select .ult .w64 a b (.imm t) (.imm e)) st)
  | .natLand, [a, b] => .ok () (assign x (.bin .and .w64 a b) st)
  | .natLor, [a, b] => .ok () (assign x (.bin .or .w64 a b) st)
  | .natXor, [a, b] =>
      let (d, st1) := bin .xor a b st
      .ok () (assign x (.bin .or .w64 d (.imm 1)) st1)
  | .natPred, [a] =>
      let (d, st1) := bin .sub a (.imm 2) st
      .ok () (assign x (.select .eq .w64 a (.imm 1) (.imm 1) d) st1)
  | .natShr, [a, b] =>
      let (y, st1) := untag b st
      let (s, st2) := bin .shr a y st1
      let (r, st3) := bin .or s (.imm 1) st2
      .ok () (assign x (.select .ugt .w64 y (.imm 63) (.imm 1) r) st3)
  | .natShl, [a, b] =>
      let (y, st1) := untag b st
      let (t, st2) := bin .sub a (.imm 1) st1
      let (s, st3) := bin .shl t y st2
      let (back, st4) := bin .shr s y st3
      let (c1, st5) := temp (.test .ne .w64 back t) st4
      let (c2, st6) := temp (.test .ugt .w64 y (.imm 63)) st5
      let (c3, st7) := bin .or c1 c2 st6
      let (c4, st8) := temp (.test .ne .w64 t (.imm 0)) st7
      let (c, st9) := bin .and c3 c4 st8
      let st10 := checkBr .natOverflow .ne c (.imm 0) true st9
      .ok () (assign x (.bin .or .w64 s (.imm 1)) st10)
  | .natPow, [a, b] => .ok () (emit (.call [x] T.natPow [a, b]) st)
  | .natGcd, [a, b] => .ok () (emit (.call [x] T.natGcd [a, b]) st)
  | .word w o, as => wordTagged f x w o as st
  | op, _ => .err s!"rt.prim: function {f}: {op.name} unsupported"

private def divModRaw64 (x : VReg) (o : IxCC.Lir.BinOp) (isMod : Bool)
    (a b : IxCC.Lir.Arg) (st : St) : St :=
  let (bv, st1) := temp (.arg b) st
  let (nz, st2) := newLabel st1
  let (zBlk, st3) := newLabel st2
  let (fast, st4) := newLabel st3
  let (slow, st5) := newLabel st4
  let (join, st6) := newLabel st5
  let st7 := close (.br .eq bv (.imm 0) (loc zBlk) (loc nz)) st6
  let (ab, st8) := freshReg st7
  let (hi, st9) := freshReg st8
  let st10 := put nz {
    body := [.assign ab (.bin .or .w64 a bv), .assign hi (.bin .shr .w64 (.v ab) (.imm 32))]
    term := .br .ne (.v hi) (.imm 0) (loc slow) (loc fast) } st9
  let (q, st11) := freshReg st10
  let st12 := put fast {
    body := [.assign q (.bin o .w32 a bv)]
    term := .jump ⟨.loc join, [.v q]⟩ } st11
  let (q', st13) := freshReg st12
  let st14 := put slow {
    body := [.assign q' (.bin o .w64 a bv)]
    term := .jump ⟨.loc join, [.v q']⟩
    cold := true } st13
  let st15 := put zBlk { term := .jump ⟨.loc join, [if isMod then a else .imm 0]⟩, cold := true } st14
  openAt join [x] st15

private def divModRawW (w : IxCC.Src.Width) (x : VReg) (o : IxCC.Lir.BinOp) (isMod : Bool)
    (a b : IxCC.Lir.Arg) (st : St) : St :=
  match w with
  | .w64 => divModRaw64 x o isMod a b st
  | _ =>
      let lw := lirWidth w
      let (bt, st1) := temp (.bin .and .w64 b (.imm (UInt64.ofNat (w.size - 1)))) st
      let (nz, st2) := newLabel st1
      let (zBlk, st3) := newLabel st2
      let (join, st4) := newLabel st3
      let st5 := close (.br .eq bt (.imm 0) (loc zBlk) (loc nz)) st4
      let (q, st6) := freshReg st5
      let st7 := put nz {
        body := [.assign q (.bin o lw a bt)]
        term := .jump ⟨.loc join, [.v q]⟩ } st6
      let st8 :=
        if isMod then
          let (za, st7a) := freshReg st7
          put zBlk {
            body := [.assign za (.bin .and .w64 a (.imm (UInt64.ofNat (w.size - 1))))]
            term := .jump ⟨.loc join, [.v za]⟩
            cold := true } st7a
        else
          put zBlk { term := .jump ⟨.loc join, [.imm 0]⟩, cold := true } st7
      openAt join [x] st8

private def wordRawW (f : FunId) (x : VReg) (w : IxCC.Src.Width) (op : IxCC.Src.WordOp)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  let lw := lirWidth w
  match op, as with
  | .add, [a, b] => .ok () (assign x (.bin .add lw a b) st)
  | .sub, [a, b] => .ok () (assign x (.bin .sub lw a b) st)
  | .mul, [a, b] => .ok () (assign x (.bin .mul lw a b) st)
  | .div, [a, b] => .ok () (divModRawW w x .udiv false a b st)
  | .mod, [a, b] => .ok () (divModRawW w x .urem true a b st)
  | .land, [a, b] => .ok () (assign x (.bin .and lw a b) st)
  | .lor, [a, b] => .ok () (assign x (.bin .or lw a b) st)
  | .xor, [a, b] => .ok () (assign x (.bin .xor lw a b) st)
  | .shiftLeft, [a, b] =>
      match w with
      | .w32 | .w64 => .ok () (assign x (.bin .shl lw a b) st)
      | _ =>
          let (c, st1) := temp (.bin .and .w64 b (.imm (UInt64.ofNat (w.bits - 1)))) st
          .ok () (assign x (.bin .shl lw a c) st1)
  | .shiftRight, [a, b] =>
      match w with
      | .w32 | .w64 => .ok () (assign x (.bin .shr lw a b) st)
      | _ =>
          let (c, st1) := temp (.bin .and .w64 b (.imm (UInt64.ofNat (w.bits - 1)))) st
          .ok () (assign x (.bin .shr lw a c) st1)
  | .complement, [a] => .ok () (assign x (.bin .xor lw a (.imm (UInt64.ofNat (w.size - 1)))) st)
  | .neg, [a] => .ok () (assign x (.bin .sub lw (.imm 0) a) st)
  | .ofNat, [a] | .toNat, [a] =>
      match w with
      | .w64 => .ok () (assign x (.arg a) st)
      | _ => .ok () (assign x (.bin .and .w64 a (.imm (UInt64.ofNat (w.size - 1)))) st)
  | .convert w', [a] =>
      let m := min w.size w'.size
      if m == 2 ^ 64 then .ok () (assign x (.arg a) st)
      else .ok () (assign x (.bin .and .w64 a (.imm (UInt64.ofNat (m - 1)))) st)
  | .clz64, [a] =>
      match w with
      | .w64 => .ok () (clz64Code x a false st)
      | _ => .err s!"rt.prim: function {f}: clz64 requires w64"
  | .mulWideLo, [a, b] =>
      match w with
      | .w64 => let (hi, st1) := freshReg st; .ok () (emit (.limb x hi (.mulWide64 a b)) st1)
      | _ => .err s!"rt.prim: function {f}: mulWideLo requires w64"
  | .mulWideHi, [a, b] =>
      match w with
      | .w64 => let (lo, st1) := freshReg st; .ok () (emit (.limb lo x (.mulWide64 a b)) st1)
      | _ => .err s!"rt.prim: function {f}: mulWideHi requires w64"
  | .divWideQ, [hi, lo, d] =>
      match w with
      | .w64 => let (r, st1) := freshReg st; .ok () (emit (.limb x r (.divWide64 hi lo d)) st1)
      | _ => .err s!"rt.prim: function {f}: divWideQ requires w64"
  | .divWideR, [hi, lo, d] =>
      match w with
      | .w64 => let (q, st1) := freshReg st; .ok () (emit (.limb q x (.divWide64 hi lo d)) st1)
      | _ => .err s!"rt.prim: function {f}: divWideR requires w64"
  | .addCarryLo, [a, b, c] =>
      match w with
      | .w64 => let (co, st1) := freshReg st; .ok () (emit (.limb x co (.addCarry64 a b c)) st1)
      | _ => .err s!"rt.prim: function {f}: addCarryLo requires w64"
  | .addCarryOut, [a, b, c] =>
      match w with
      | .w64 => let (s, st1) := freshReg st; .ok () (emit (.limb s x (.addCarry64 a b c)) st1)
      | _ => .err s!"rt.prim: function {f}: addCarryOut requires w64"
  | .subBorrowLo, [a, b, c] =>
      match w with
      | .w64 => let (bo, st1) := freshReg st; .ok () (emit (.limb x bo (.subBorrow64 a b c)) st1)
      | _ => .err s!"rt.prim: function {f}: subBorrowLo requires w64"
  | .subBorrowOut, [a, b, c] =>
      match w with
      | .w64 => let (d, st1) := freshReg st; .ok () (emit (.limb d x (.subBorrow64 a b c)) st1)
      | _ => .err s!"rt.prim: function {f}: subBorrowOut requires w64"
  | _, _ => .err s!"rt.prim: function {f}: unsupported raw word op"

private def natRaw64At (f : FunId) (x : VReg) (checked : Bool) (cap : Option Word)
    (op : IxCC.Lam.Prim) (las : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, las with
  | .natAdd, [a, b] =>
      if checked then .ok () (checkBrOvf .natOverflow .addC x a b st)
      else .ok () (assign x (.bin .add .w64 a b) st)
  | .natMul, [a, b] =>
      if checked then
        match mulImm? a b with
        | some (y, k) =>
            let bound := match cap with | some c => capBound c k | none => mulImmBound k
            let st1 := checkBr .natOverflow .ugt y (.imm bound) true st
            .ok () (assign x (mulImmRhs y k) st1)
        | none => .ok () (checkBrOvf .natOverflow .mulOvf x a b st)
      else .ok () (assign x (.bin .mul .w64 a b) st)
  | .natSub, [a, b] =>
      let (d, st1) := temp (.bin .sub .w64 a b) st
      .ok () (assign x (.select .ult .w64 a b (.imm 0) d) st1)
  | .natDiv, [a, .imm k] =>
      if k == 0 then .ok () (assign x (.arg (.imm 0)) st)
      else .ok () (assign x (.bin .udiv .w64 a (.imm k)) st)
  | .natDiv, [a, b] => .ok () (divModRawW .w64 x .udiv false a b st)
  | .natMod, [a, .imm k] =>
      if k == 0 then .ok () (assign x (.arg a) st)
      else .ok () (assign x (.bin .urem .w64 a (.imm k)) st)
  | .natMod, [a, b] => .ok () (divModRawW .w64 x .urem true a b st)
  | .natPred, [a] =>
      let (d, st1) := temp (.bin .sub .w64 a (.imm 1)) st
      .ok () (assign x (.select .eq .w64 a (.imm 0) (.imm 0) d) st1)
  | .natLand, [a, b] => .ok () (assign x (.bin .and .w64 a b) st)
  | .natLor, [a, b] => .ok () (assign x (.bin .or .w64 a b) st)
  | .natXor, [a, b] => .ok () (assign x (.bin .xor .w64 a b) st)
  | .natShr, [a, .imm k] =>
      if k.toNat < 64 then .ok () (assign x (.bin .shr .w64 a (.imm k)) st)
      else .ok () (assign x (.arg (.imm 0)) st)
  | .natShr, [a, b] =>
      let (s, st1) := temp (.bin .shr .w64 a b) st
      .ok () (assign x (.select .uge .w64 b (.imm 64) (.imm 0) s) st1)
  | op, _ => .err s!"rt.prim: function {f}: {op.name} unsupported in natRaw64"

/-! ## Allocation, Projection, Instructions -/

private def storeFields (x : VReg) : List IxCC.Lir.Arg → Nat → St → St
  | [], _, st => st
  | a :: rest, i, st => storeFields x rest (i + 1) (emit (.store .w64 (mem x (fieldOffset i)) a) st)

private def allocClean (f : FunId) (T : Tables) (x : VReg) (c : IxCC.Fir.CtorInfo)
    (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  if T.known.natZero == some c.key || T.known.natSucc == some c.key then
    .err s!"rt.layout: function {f}: Nat constructor cell"
  else if c.nscalar != 0 then
    .err s!"rt.layout: function {f}: scalar fields unsupported"
  else if as.length != c.arity then
    .err s!"rt.form: function {f}: allocation arity mismatch"
  else if IxCC.Fir.CtorInfo.ofKey T.ctors c.key != some c then
    .err s!"rt.form: function {f}: allocation info not in table"
  else if as.any (· == .v x) then
    .err s!"rt.form: function {f}: allocation reads its destination"
  else if c.tag > maxTag then
    .err s!"rt.layout: function {f}: tag {c.tag} above {maxTag}"
  else if c.fieldless then
    .ok () (assign x (.arg (.imm (ctor0Word c.tag))) st)
  else if c.arity > maxFields then
    .err s!"rt.layout: function {f}: {c.arity} fields above {maxFields}"
  else
    let st1 := assign x (.load .w64 .zero (ctxAt bumpOff)) st
    let (e, st2) := freshReg st1
    let st3 := assign e (.addr (mem x (cellBytes c.arity))) st2
    let (l, st4) := temp (.load .w64 .zero (ctxAt limitOff)) st3
    let st5 := checkBr .heap .ugt (.v e) l true st4
    let st6 := emit (.store .w64 (ctxAt bumpOff) (.v e)) st5
    let st7 := emit (.store .w32 (mem x 0) (.imm (UInt64.ofNat (headerLow c.arity 0 c.tag)))) st6
    let st8 := emit (.store .w32 (mem x 4) (.imm (UInt64.ofNat immortalRc))) st7
    .ok () (storeFields x as 0 st8)

private def projClean (f : FunId) (T : Tables) (x y : VReg) (c : IxCC.Key.CtorKey)
    (i : Nat) (st : St) : RRes Unit :=
  if T.known.natSucc == some c then
    if i == 0 then .ok () (assign x (.bin .sub .w64 (.v y) (.imm 2)) st)
    else .err s!"rt.form: function {f}: projection past Nat.succ"
  else if T.known.natZero == some c then
    .err s!"rt.form: function {f}: projection of Nat.zero"
  else match IxCC.Fir.CtorInfo.ofKey T.ctors c with
    | some info =>
        if i < info.arity then .ok () (assign x (.load .w64 .zero (mem y (fieldOffset i))) st)
        else .err s!"rt.form: function {f}: field {i} out of range"
    | none => .err s!"rt.form: function {f}: projection key outside table"

private def instrRaw (f : FunId) (R : RawTables) (ins : IxCC.Cfg.Instr) (st : St) : RRes Bool :=
  match ins with
  | .bind x (.fir (.arg a)) =>
      match coerceArgs f R [R.varWidth f x] [a] st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some [la]) st1 => .ok true (assign x (.arg la) st1)
      | .ok (some _) st1 => .ok true st1
  | .bind x (.fir (.prim (.word w op) as)) =>
      match coerceArgs f R (List.replicate as.length (some w)) as st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          if (R.varWidth f x).isSome then
            match wordRawW f x w op las st1 with
            | .err e => .err e
            | .ok () st2 => .ok true st2
          else
            let (r, st2) := freshReg st1
            match wordRawW f r w op las st2 with
            | .err e => .err e
            | .ok () st3 => .ok true (deliverRaw x none (op.resultWidth w) (.v r) st3)
  | .bind x (.fir (.prim op as)) =>
      match compareOf op, as with
      | some c, [a, b] =>
          if hasRawVar R f [a, b] then
            match coerceArgs f R [some .w64, some .w64] [a, b] st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some [la, lb]) st1 =>
                match R.base.bools with
                | none => .err s!"rt.bool: function {f}: missing Bool pins"
                | some (t, e) => .ok true (assign x (.select c .w64 la lb (.imm t) (.imm e)) st1)
            | .ok (some _) st1 => .ok true st1
          else
            match coerceArgs f R [none, none] [a, b] st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some las) st1 =>
                match primitive f R.base x op las st1 with
                | .err e => .err e
                | .ok () st2 => .ok true st2
      | _, _ =>
          if (R.varWidth f x).isSome && isNatRaw64 op as then
            match coerceArgs f R (List.replicate as.length (some .w64)) as st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some las) st1 =>
                match natRaw64At f x (R.checkedVar f x) (R.mulCap f x) op las st1 with
                | .err e => .err e
                | .ok () st2 => .ok true st2
          else
            match coerceArgs f R (List.replicate as.length none) as st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some las) st1 =>
                if (R.varWidth f x).isSome then
                  let (t, st2) := freshReg st1
                  match primitive f R.base t op las st2 with
                  | .err e => .err e
                  | .ok () st3 => .ok true (assign x (.bin .shr .w64 (.v t) (.imm 1)) st3)
                else
                  match primitive f R.base x op las st1 with
                  | .err e => .err e
                  | .ok () st2 => .ok true st2
  | .bind x (.fir (.call g as)) =>
      match coerceArgs f R (R.paramWidths g 0) as st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          match R.varWidth f x, R.retWidth g with
          | some _, some _ | none, none => .ok true (emit (.call [x] g las) st1)
          | some _, none =>
              let (t, st2) := freshReg st1
              let st3 := emit (.call [t] g las) st2
              .ok true (assign x (.bin .shr .w64 (.v t) (.imm 1)) st3)
          | none, some w =>
              let (t, st2) := freshReg st1
              let st3 := emit (.call [t] g las) st2
              .ok true (deliverRaw x none w (.v t) st3)
  | .bind _ (.fir (.ctor ..)) => .err s!"rt.form: function {f}: Fir ctor in Cfg"
  | .bind _ (.fir (.proj ..)) => .err s!"rt.form: function {f}: Fir proj in Cfg"
  | .bind x (.alloc c as _) =>
      match coerceArgs f R (List.replicate as.length none) as st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          match allocClean f R.base x c las st1 with
          | .err e => .err e
          | .ok () st2 => .ok true st2
  | .bind x (.proj y c i) =>
      if R.base.known.natSucc == some c && (R.varWidth f y).isSome then
        if i == 0 then
          match R.varWidth f x with
          | some _ => .ok true (assign x (.bin .sub .w64 (.v y) (.imm 1)) st)
          | none =>
              let (t, st1) := freshReg st
              let st2 := assign t (.bin .sub .w64 (.v y) (.imm 1)) st1
              .ok true (deliverRaw x none ((R.varWidth f y).getD .w64) (.v t) st2)
        else .err s!"rt.form: function {f}: projection past Nat.succ"
      else if (R.varWidth f x).isSome then
        let (t, st1) := freshReg st
        match projClean f R.base t y c i st1 with
        | .err e => .err e
        | .ok () st2 => .ok true (assign x (.bin .shr .w64 (.v t) (.imm 1)) st2)
      else
        match projClean f R.base x y c i st with
        | .err e => .err e
        | .ok () st1 => .ok true st1

private def instrsRaw (f : FunId) (R : RawTables) : List IxCC.Cfg.Instr → St → RRes Bool
  | [], st => .ok true st
  | i :: is, st =>
      match instrRaw f R i st with
      | .err e => .err e
      | .ok false st1 => .ok false st1
      | .ok true st1 => instrsRaw f R is st1

/-! ## Edges, Switches & Terminators -/

private def edgeDirect (f : FunId) (R : RawTables) (src : Nat) (e : IxCC.Cfg.Edge) (st : St) :
    RRes PEdge :=
  if e.back != decide (e.target ≤ src) then
    .err s!"rt.edge: function {f} block {src}: edge back flag disagrees with order"
  else
    let ws := R.paramWidths f e.target
    let rawFlags := ws.map Option.isSome
    match operandsAtClean f rawFlags e.args with
    | .error err => .err err
    | .ok (some as) => .ok ⟨.blk e.target, as⟩ st
    | .ok none =>
        let (cb, st1) := coldBlock (.fail .natOverflow) st
        .ok (loc cb) st1

private def edgeRaw (f : FunId) (R : RawTables) (src : Nat) (e : IxCC.Cfg.Edge) (st : St) :
    RRes PEdge :=
  if e.back != decide (e.target ≤ src) then
    .err s!"rt.edge: function {f} block {src}: edge back flag disagrees with order"
  else
    let ws := R.paramWidths f e.target
    if !edgeNeedsCoerce R f ws e.args then edgeDirect f R src e st
    else
      let savedCur := st.cur
      let savedParams := st.params
      let savedAcc := st.acc
      let (tramp, st1) := newLabel st
      let st2 := openAt tramp [] st1
      match coerceArgs f R ws e.args st2 with
      | .err err => .err err
      | .ok none st3 =>
          let st4 := close (.fail .natOverflow) st3
          .ok (loc tramp) { st4 with cur := savedCur, params := savedParams, acc := savedAcc }
      | .ok (some las) st3 =>
          let st4 := close (.jump ⟨.blk e.target, las⟩) st3
          .ok (loc tramp) { st4 with cur := savedCur, params := savedParams, acc := savedAcc }

private def chainRaw (f : FunId) (R : RawTables) (src : Nat) (x : IxCC.Lir.Arg) :
    List (IxCC.Lir.Arg × IxCC.Cfg.Edge) → IxCC.Cfg.Edge → St → RRes Unit
  | [], els, st =>
      match edgeRaw f R src els st with
      | .err e => .err e
      | .ok pels st1 => .ok () (close (.jump pels) st1)
  | [(w, e)], els, st =>
      match edgeRaw f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          match edgeRaw f R src els st1 with
          | .err err => .err err
          | .ok pels st2 => .ok () (close (.br .eq x w pe pels) st2)
  | (w, e) :: rest, els, st =>
      match edgeRaw f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          let (l, st2) := newLabel st1
          let st3 := openAt l [] (close (.br .eq x w pe (loc l)) st2)
          chainRaw f R src x rest els st3

private def chainOrRaw (f : FunId) (R : RawTables) (src : Nat) (x : IxCC.Lir.Arg)
    (tests : List (IxCC.Lir.Arg × IxCC.Cfg.Edge)) (d : Option IxCC.Cfg.Edge) (st : St) : RRes Unit :=
  match d with
  | some els => chainRaw f R src x tests els st
  | none =>
      match unsnoc tests with
      | some (init, (_, last)) => chainRaw f R src x init last st
      | none => .ok () (close .trap st)

private def switchKinds (f : FunId) (R : RawTables) (src : Nat) :
    List (IxCC.Key.CtorKey × IxCC.Cfg.Edge) → Except String (List (KeyKind × IxCC.Cfg.Edge))
  | [] => .ok []
  | (k, e) :: rest =>
      match keyKind R.base k with
      | none => .error s!"rt.switch: function {f} block {src}: key outside ctor table"
      | some kk =>
          match switchKinds f R src rest with
          | .error err => .error err
          | .ok ks => .ok ((kk, e) :: ks)

private def lowerKindEdges (f : FunId) (R : RawTables) (src : Nat) :
    List (KeyKind × IxCC.Cfg.Edge) → St → RRes (List (KeyKind × PEdge))
  | [], st => .ok [] st
  | (kk, e) :: rest, st =>
      match edgeRaw f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          match lowerKindEdges f R src rest st1 with
          | .err err => .err err
          | .ok ps st2 => .ok ((kk, pe) :: ps) st2

private def natSwitchClean (x : VReg) (isRaw : Bool)
    (es : List (KeyKind × PEdge)) (dd : Option PEdge) (st : St) : St :=
  let zeroW : Word := if isRaw then 0 else 1
  match zeroEdge es, succEdge es, dd with
  | some ez, some es', _ => close (.br .eq (.v x) (.imm zeroW) ez es') st
  | some ez, none, some ed => close (.br .eq (.v x) (.imm zeroW) ez ed) st
  | none, some es', some ed => close (.br .eq (.v x) (.imm zeroW) ed es') st
  | some e, none, none | none, some e, none | none, none, some e => close (.jump e) st
  | none, none, none => close .trap st

private def switchRaw (f : FunId) (R : RawTables) (src : Nat) (x : VReg)
    (alts : List (IxCC.Key.CtorKey × IxCC.Cfg.Edge)) (d : Option IxCC.Cfg.Edge) (st : St) :
    RRes Unit :=
  match switchKinds f R src alts with
  | .error e => .err e
  | .ok es =>
      let nats := es.filter (·.1.isNat)
      if !nats.isEmpty then
        if nats.length != es.length then
          .err s!"rt.switch: function {f} block {src}: Nat keys mixed with other keys"
        else
          match lowerKindEdges f R src es st with
          | .err e => .err e
          | .ok es' st1 =>
              let ddRes : RRes (Option PEdge) :=
                match d with
                | none => .ok none st1
                | some de =>
                    match edgeRaw f R src de st1 with
                    | .err e => .err e
                    | .ok pe st2 => .ok (some pe) st2
              match ddRes with
              | .err e => .err e
              | .ok dd st2 => .ok () (natSwitchClean x (R.varWidth f x).isSome es' dd st2)
      else
        let cells := es.filterMap fun (k, e) =>
          match k with | .cell t => some (IxCC.Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
        let imms := es.filterMap fun (k, e) =>
          match k with | .imm w => some (IxCC.Lir.Arg.imm w, e) | _ => none
        match cells, imms, d with
        | [], imms, dd => chainOrRaw f R src (.v x) imms dd st
        | cells, [], none =>
            let (tag, st1) := temp (.load .w16 .zero (mem x tagOffset)) st
            chainOrRaw f R src tag cells none st1
        | cells, imms, dd =>
            let (p, st1) := newLabel st
            let (i, st2) := newLabel st1
            let st3 := openAt p [] (close (.br .tz (.v x) (.imm 1) (loc p) (loc i)) st2)
            let (tag, st4) := temp (.load .w16 .zero (mem x tagOffset)) st3
            match chainOrRaw f R src tag cells dd st4 with
            | .err e => .err e
            | .ok () st5 => chainOrRaw f R src (.v x) imms dd (openAt i [] st5)

private def fusedSwitchRaw (f : FunId) (R : RawTables) (src : Nat) (c : IxCC.Lir.Cond)
    (a b : IxCC.Lir.Arg) (alts : List (IxCC.Key.CtorKey × IxCC.Cfg.Edge))
    (d : Option IxCC.Cfg.Edge) (st : St) : RRes Unit :=
  let teRes : RRes (Option PEdge) :=
    match boolEdge alts d R.base.known.boolTrue with
    | none => .ok none st
    | some e => match edgeRaw f R src e st with | .err err => .err err | .ok pe st1 => .ok (some pe) st1
  match teRes with
  | .err e => .err e
  | .ok te st1 =>
      let feRes : RRes (Option PEdge) :=
        match boolEdge alts d R.base.known.boolFalse with
        | none => .ok none st1
        | some e => match edgeRaw f R src e st1 with | .err err => .err err | .ok pe st2 => .ok (some pe) st2
      match feRes with
      | .err e => .err e
      | .ok fe st2 =>
          match te, fe with
          | some t, some e => .ok () (close (.br c a b t e) st2)
          | some t, none | none, some t => .ok () (close (.jump t) st2)
          | none, none => .ok () (close .trap st2)

private def termRaw (f : FunId) (R : RawTables) (src : Nat) (t : IxCC.Cfg.Term) (st : St) :
    RRes Unit :=
  match t with
  | .jump e =>
      if e.back != decide (e.target ≤ src) then
        .err s!"rt.edge: function {f} block {src}: back flag disagrees with order"
      else match coerceArgs f R (R.paramWidths f e.target) e.args st with
        | .err err => .err err
        | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
        | .ok (some las) st1 => .ok () (close (.jump ⟨.blk e.target, las⟩) st1)
  | .switch x alts d => switchRaw f R src x alts d st
  | .ret a =>
      match coerceArgs f R [R.retWidth f] [a] st with
      | .err err => .err err
      | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
      | .ok (some [la]) st1 => .ok () (close (.ret la) st1)
      | .ok (some _) st1 => .ok () st1
  | .tcall g as =>
      match coerceArgs f R (R.paramWidths g 0) as st with
      | .err err => .err err
      | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          match R.retWidth f, R.retWidth g with
          | some _, some _ | none, none => .ok () (close (.tail g las) st1)
          | some _, none =>
              let (t1, st2) := freshReg st1
              let st3 := emit (.call [t1] g las) st2
              let (u, st4) := bin .shr (.v t1) (.imm 1) st3
              .ok () (close (.ret u) st4)
          | none, some w =>
              let (t1, st2) := freshReg st1
              let st3 := emit (.call [t1] g las) st2
              let (r, st4) := freshReg st3
              let st5 := deliverRaw r none w (.v t1) st4
              .ok () (close (.ret (.v r)) st5)
  | .trap => .ok () (close .trap st)

private def blockRaw (f : FunId) (R : RawTables) (uses : IxCC.Src.NatMap Nat)
    (src : Nat) (entry : Bool) (b : IxCC.Cfg.Block) (st : St) : RRes Unit :=
  let st0 := openAt 0 (if entry then [] else b.params.map (·.1)) st
  match fusable R.base uses b with
  | some (init, c, a, a') =>
      match instrsRaw f R init st0 with
      | .err e => .err e
      | .ok false st1 => .ok () st1
      | .ok true st1 =>
          let ws : List (Option IxCC.Src.Width) :=
            if hasRawVar R f [a, a'] then [some .w64, some .w64] else [none, none]
          match coerceArgs f R ws [a, a'] st1 with
          | .err e => .err e
          | .ok none st2 => .ok () (close (.fail .natOverflow) st2)
          | .ok (some [la, la']) st2 =>
              match b.term with
              | .switch _ alts d => fusedSwitchRaw f R src c la la' alts d st2
              | t => termRaw f R src t st2
          | .ok (some _) st2 => .ok () st2
  | none =>
      match instrsRaw f R b.body st0 with
      | .err e => .err e
      | .ok false st1 => .ok () st1
      | .ok true st1 => termRaw f R src b.term st1

private def chunksRaw (f : FunId) (R : RawTables) (uses : IxCC.Src.NatMap Nat) (merged : Bool) :
    List (IxCC.Cfg.Block × Nat) → VReg → Except String (List (List PBlock) × VReg)
  | [], fr => .ok ([], fr)
  | (b, i) :: bs, fr =>
      match blockRaw f R uses i (merged && i == 0) b { fresh := fr } with
      | .err e => .error e
      | .ok () st =>
          match chunkBlocks f st with
          | .error e => .error e.render
          | .ok blocks =>
              match chunksRaw f R uses merged bs st.fresh with
              | .error e => .error e
              | .ok (rest, fr') => .ok (blocks :: rest, fr')

/-! ## Linear-Time First-Order Critical-Edge Splitting (`O(V + E)`) -/

private def predCountsSuccs (preds : Array Nat) : List Label → Array Nat
  | [] => preds
  | s :: rest =>
      let preds' :=
        if h : s < preds.size then preds.set s (preds[s] + 1)
        else preds
      predCountsSuccs preds' rest

private def predCountsBlocks (blocks : Array IxCC.Lir.Block) (n : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, preds => preds
  | rem + 1, b, preds =>
      if h : b < blocks.size then
        predCountsBlocks blocks n rem (b + 1) (predCountsSuccs preds blocks[b].term.succs)
      else preds

private def countCritEdges (preds : Array Nat) : List IxCC.Lir.Edge → Nat → Nat
  | [], acc => acc
  | e :: rest, acc =>
      let inc :=
        if h : e.target < preds.size then if preds[e.target] ≥ 2 then 1 else 0
        else 0
      countCritEdges preds rest (acc + inc)

private def buildSplitLabels (blocks : Array IxCC.Lir.Block) (preds : Array Nat) :
    Nat → Nat → Nat → Array Nat → Array Nat × Nat
  | 0, _, offset, labels => (labels, offset)
  | rem + 1, b, offset, labels =>
      if h : b < blocks.size then
        let labels' := labels.push (b + offset)
        let es := blocks[b].term.edges
        let cnt := if es.length ≥ 2 then countCritEdges preds es 0 else 0
        buildSplitLabels blocks preds rem (b + 1) (offset + cnt) labels'
      else (labels, offset)

private def splitBlockEdgesClean (preds labels : Array Nat) (total : Nat)
    (multi : Bool) (first : Label) :
    List IxCC.Lir.Edge → List IxCC.Lir.Edge → List IxCC.Lir.Edge → Nat →
    List IxCC.Lir.Edge × List IxCC.Lir.Edge
  | [], revEdges, revPending, _ => (revEdges.reverse, revPending.reverse)
  | e :: rest, revEdges, revPending, pendLen =>
      let isCrit :=
        multi &&
          if h : e.target < preds.size then preds[e.target] ≥ 2 else false
      if isCrit then
        let newE : IxCC.Lir.Edge := { target := first + pendLen, args := [] }
        splitBlockEdgesClean preds labels total multi first rest
          (newE :: revEdges) (e :: revPending) (pendLen + 1)
      else
        let t' := if h : e.target < labels.size then labels[e.target] else e.target + total
        let newE : IxCC.Lir.Edge := { e with target := t' }
        splitBlockEdgesClean preds labels total multi first rest
          (newE :: revEdges) revPending pendLen

private def pushSplitPending (blocks : Array IxCC.Lir.Block) (labels : Array Nat) (total : Nat)
    (srcCold : Bool) : List IxCC.Lir.Edge → Array IxCC.Lir.Block → Array IxCC.Lir.Block
  | [], out => out
  | e :: rest, out =>
      let targetCold := if h : e.target < blocks.size then blocks[e.target].cold else false
      let t' := if h : e.target < labels.size then labels[e.target] else e.target + total
      let blk : IxCC.Lir.Block :=
        { term := .jump { e with target := t' }, cold := srcCold || targetCold }
      pushSplitPending blocks labels total srcCold rest (out.push blk)

private def emitSplitBlocks (blocks : Array IxCC.Lir.Block) (preds labels : Array Nat)
    (total : Nat) : Nat → Nat → Array IxCC.Lir.Block → Array IxCC.Lir.Block
  | 0, _, out => out
  | rem + 1, b, out =>
      let nextB := b + 1
      match blocks[b]? with
      | some blk =>
          let lbl := match labels[b]? with | some l => l | none => b + total
          let es := blk.term.edges
          let (edges, pending) :=
            splitBlockEdgesClean preds labels total (es.length ≥ 2) (lbl + 1) es [] [] 0
          let out1 := out.push { blk with term := blk.term.setEdges edges }
          let out2 := pushSplitPending blocks labels total blk.cold pending out1
          emitSplitBlocks blocks preds labels total rem nextB out2
      | none => out

/-- Linear-time `O(V + E)` critical-edge splitter, bit-for-bit identical to
`IxCC.Lir.Func.splitCriticalEdges`. -/
def splitCriticalEdgesClean (f : IxCC.Lir.Func) : IxCC.Lir.Func :=
  let n := f.blocks.size
  if n == 0 then f
  else
    let preds := predCountsBlocks f.blocks n n 0 (Array.replicate n 0)
    let (labels, total) := buildSplitLabels f.blocks preds n 0 0 (Array.mkEmpty n)
    if total == 0 then f
    else
      let out := emitSplitBlocks f.blocks preds labels total n 0 (Array.mkEmpty (n + total))
      { f with blocks := out }

private def splitProgramLoop (funcs : Array IxCC.Lir.Func) :
    Nat → Nat → Array IxCC.Lir.Func → Array IxCC.Lir.Func
  | 0, _, out => out
  | rem + 1, i, out =>
      if h : i < funcs.size then
        splitProgramLoop funcs rem (i + 1) (out.push (splitCriticalEdgesClean funcs[i]))
      else out

/-- Linear-time `O(V + E)` program-wide critical-edge splitter, bit-for-bit identical to
`IxCC.Lir.Program.splitCriticalEdges`. -/
def splitCriticalEdgesProgramClean (p : IxCC.Lir.Program) : IxCC.Lir.Program :=
  let n := p.funcs.size
  { p with funcs := splitProgramLoop p.funcs n 0 (Array.mkEmpty n) }

private def functionRaw (R : RawTables) (f : FunId) (fd : IxCC.Cfg.Fun)
    (conv : IxCC.Lir.Conv) : Except String IxCC.Lir.Func :=
  match fd.blocks.head? with
  | none => .error s!"rt.missing: function {f} has no block 0"
  | some b0 =>
      match misordered fd with
      | some b => .error s!"rt.edge: function {f} block {b}: misordered"
      | none =>
          let merged := !(fd.blocks.any fun b => b.term.edges.any (·.target == 0))
          let supply := max fd.vars (maxVar fd + 1)
          let arity := b0.params.length
          let (params, supply) :=
            if merged then (b0.params.map (·.1), supply)
            else ((List.range arity).map (supply + ·), supply + arity)
          let uses := useCounts fd
          match chunksRaw f R uses merged fd.blocks.zipIdx supply with
          | .error e => .error e
          | .ok (cs, _) =>
              if !((cs.headD []).all (fun b => b.term.noLoc0)) then
                .error s!"rt.internal: function {f}: chunk 0 targets local label 0"
              else
                let (starts, _) := chunkStarts (if merged then 0 else 1) cs
                match resolveChunks f starts cs.zipIdx with
                | .error e => .error e.render
                | .ok body =>
                    let entry : List IxCC.Lir.Block :=
                      if merged then []
                      else [{ term := .jump { target := starts.getD 0 1, args := params.map .v } }]
                    let raw := entry ++ body
                    let seen := reachable raw
                    if !reachClosed raw seen then
                      .error s!"rt.internal: function {f}: reached block has unreached successor"
                    else
                      .ok (splitCriticalEdgesClean
                        { name := s!"f{f}", params, results := 1,
                          blocks := (pruneWith seen raw).toArray, conv })

/-- Clean first-order mirror of `IxCC.Rt.LowerRaw.functions`. -/
def functions (R : RawTables) (P : IxCC.Cfg.Program) (roots : List (FunId × String)) :
    List Nat → Except String (List IxCC.Lir.Func)
  | [] => .ok []
  | f :: fs =>
      match P.fun? f with
      | none => .error s!"rt.missing: function {f} is absent"
      | some fd =>
          let conv : IxCC.Lir.Conv := match roots.lookup f with
            | some s => .sysvExport s
            | none => .internal
          match functionRaw R f fd conv with
          | .error e => .error e
          | .ok fn =>
              match functions R P roots fs with
              | .error e => .error e
              | .ok rest => .ok (fn :: rest)

/-! ## Clean First-Order Counted-Cells Lowering (Mirror of `IxCC.Rt.NatCells.functions`) -/

open IxCC.Rt.NatCells (NatSlow CellTables isNatPrim untested leafCountedStmts countedLitStmts
  isElidedRcCall litFold wideDecision isLit bigLitTagged compareOp fusedTested satWord
  libraryStops decidedTerm)

private def emitAll : List IxCC.Lir.Stmt → St → St
  | [], st => st
  | s :: ss, st => emitAll ss (emit s st)

private def natLitCellsClean (f : FunId) (n : Nat) (st : St) : RRes (Option IxCC.Lir.Arg) :=
  match natWord n with
  | some w => .ok (some (.imm w)) st
  | none => .err s!"rt.internal: function {f}: natural literal >= 2^63 at tagged position"

private def checked64CellsClean (alloc? : Option FunId) (x : VReg) (r : IxCC.Lir.Arg)
    (st : St) : St :=
  match alloc? with
  | none => checked64 x r st
  | some alloc =>
      let (c, st1) := freshReg st
      let (small, st2) := newLabel st1
      let (big, st3) := newLabel st2
      let (join, st4) := newLabel st3
      let st5 := close (.br .ugt r (.imm 0x7fffffffffffffff) (loc big) (loc small)) st4
      let st6 := put big {
        body := leafCountedStmts alloc c [r]
        term := .jump ⟨.loc join, [.v c]⟩
        cold := true } st5
      let st7 := openAt small [] st6
      let (t, st8) := temp (retag r) st7
      openAt join [x] (close (.jump ⟨.loc join, [t]⟩) st8)

private def deliverCellsClean (alloc? : Option FunId) (x : VReg) (want : Option IxCC.Src.Width)
    (srcW : IxCC.Src.Width) (r : IxCC.Lir.Arg) (st : St) : St :=
  if want.isNone && srcW == .w64 then checked64CellsClean alloc? x r st
  else deliverRaw x want srcW r st

private def incOperandsClean (inc : FunId) :
    List IxCC.Lir.Arg → St → List IxCC.Lir.Stmt × St
  | [], st => ([], st)
  | .v x :: rest, st =>
      let (r, st1) := freshReg st
      let (more, st2) := incOperandsClean inc rest st1
      (.call [r] inc [.v x, .imm 3] :: more, st2)
  | .imm _ :: rest, st => incOperandsClean inc rest st

private def slowBlockClean (S : NatSlow) (op : IxCC.Lam.Prim) (as : List IxCC.Lir.Arg)
    (join : Nat) (st : St) : Nat × St :=
  match S.entry op, S.inc, S.unique with
  | some g, some inc, some unique =>
      let (incs, st1) := incOperandsClean inc as st
      let (r, st2) := freshReg st1
      let (u, st3) := freshReg st2
      let (l, st4) := newLabel st3
      let st5 := put l {
        body := incs ++ [.call [r] g as, .call [u] unique [.v r]]
        term := .jump ⟨.loc join, [.v u]⟩
        cold := true } st4
      (l, st5)
  | _, _, _ => coldBlock (.fail .natOverflow) st

private def redirectOverflowRange (slow : Nat) :
    Nat → Nat → IxCC.Src.NatMap PBlock → IxCC.Src.NatMap PBlock
  | 0, _, d => d
  | fuel + 1, l, d =>
      let d' := match d.get? l with
        | some b => match b.term with
          | .fail .natOverflow => d.insert l { b with term := .jump (loc slow) }
          | _ => d
        | none => d
      redirectOverflowRange slow fuel (l + 1) d'

private def redirectOverflows (start slow : Nat) (st : St) : St :=
  { st with done := redirectOverflowRange slow (st.next - start) start st.done }

private def andAllArgs (a : IxCC.Lir.Arg) : List IxCC.Lir.Arg → St → IxCC.Lir.Arg × St
  | [], st => (a, st)
  | b :: rest, st =>
      let (t, st1) := bin .and a b st
      andAllArgs t rest st1

private def tagTestClean (ts : List IxCC.Lir.Arg) (slow : Nat) (st : St) : St :=
  match ts with
  | [] => st
  | a :: rest =>
      let (t, st1) := andAllArgs a rest st
      let (fast, st2) := newLabel st1
      openAt fast [] (close (.br .tz t (.imm 1) (loc slow) (loc fast)) st2)

private def primCellsFast (f : FunId) (T : Tables) (slow? : Option Nat) (r : VReg)
    (op : IxCC.Lam.Prim) (as : List IxCC.Lir.Arg) (st : St) : RRes Unit :=
  match op, as, slow? with
  | .natAdd, [a, b], some slow =>
      let (a', b', st1) := match a, b with
        | a, .imm w => (a, IxCC.Lir.Arg.imm (w - 1), st)
        | .imm w, b => (b, IxCC.Lir.Arg.imm (w - 1), st)
        | a, b => let (b1, st') := bin .sub b (.imm 1) st; (a, b1, st')
      let (ok, st2) := newLabel st1
      .ok () (openAt ok [] (close (.brOvf .addC r a' b' (loc ok) (loc slow)) st2))
  | _, _, some slow =>
      let start := st.next
      match primitive f T r op as st with
      | .err e => .err e
      | .ok () st1 => .ok () (redirectOverflows start slow st1)
  | _, _, none => primitive f T r op as st

private def primCellsClean (f : FunId) (T : Tables) (S : NatSlow) (x : VReg)
    (op : IxCC.Lam.Prim) (as : List IxCC.Lir.Arg) (known : List Bool) (st : St) : RRes Unit :=
  if !isNatPrim op then primitive f T x op as st
  else if op == .natPow && (S.entry op).isSome then
    let (join, st1) := newLabel st
    let (slow, st2) := slowBlockClean S op as join st1
    .ok () (openAt join [x] (close (.jump (loc slow)) st2))
  else
    let ts := untested op as known
    match S.entry op with
    | none =>
        let st1 :=
          if ts.isEmpty then st
          else
            let (bad, st0) := coldBlock (.fail .natOverflow) st
            tagTestClean ts bad st0
        primCellsFast f T none x op as st1
    | some _ =>
        let (join, st1) := newLabel st
        let (slow, st2) := slowBlockClean S op as join st1
        let st3 := tagTestClean ts slow st2
        let (r, st4) := freshReg st3
        match primCellsFast f T (some slow) r op as st4 with
        | .err e => .err e
        | .ok () st5 => .ok () (openAt join [x] (close (.jump ⟨.loc join, [.v r]⟩) st5))

private def projCellsClean (f : FunId) (R : CellTables) (x y : VReg)
    (c : IxCC.Key.CtorKey) (i : Nat) (st : St) : RRes Unit :=
  if R.base.known.natSucc == some c && !R.immVar f y then
    match R.slow.entry .natPred with
    | none =>
        let (bad, st1) := coldBlock (.fail .natOverflow) st
        let st2 := tagTestClean [.v y] bad st1
        projClean f R.base x y c i st2
    | some _ =>
        let (join, st1) := newLabel st
        let (slow, st2) := slowBlockClean R.slow .natPred [.v y] join st1
        let st3 := tagTestClean [.v y] slow st2
        let (r, st4) := freshReg st3
        match projClean f R.base r y c i st4 with
        | .err e => .err e
        | .ok () st5 => .ok () (openAt join [x] (close (.jump ⟨.loc join, [.v r]⟩) st5))
  else
    projClean f R.base x y c i st

private def untagWClean (w : IxCC.Src.Width) (t : VReg) (failBlk? : Option Nat) (st : St) :
    IxCC.Lir.Arg × St :=
  if w != .w64 then bin .shr (.v t) (.imm 1) st
  else
    let (r, st1) := freshReg st
    let (u, st2) := freshReg st1
    let (n, st3) := freshReg st2
    let (l, st4) := freshReg st3
    let (imm, st5) := newLabel st4
    let (cell, st6) := newLabel st5
    let (one, st7) := newLabel st6
    let (join, st8) := newLabel st7
    let (bad, st9) := match failBlk? with
      | some b => (b, st8)
      | none => coldBlock (.fail .natOverflow) st8
    let st10 := close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm)) st9
    let st11 := put imm {
      body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
      term := .jump ⟨.loc join, [.v u]⟩ } st10
    let st12 := put cell {
      body := [.assign n (.load .w64 .zero
        { base := some (.v t), disp := IxCC.Rt.Rc.Array.arraySizeOffset })]
      term := .br .ne (.v n) (.imm 1) (loc bad) (loc one)
      cold := true } st11
    let st13 := put one {
      body := [.assign l (.load .w64 .zero
        { base := some (.v t), disp := IxCC.Rt.Rc.Array.arrayPayloadOffset })]
      term := .jump ⟨.loc join, [.v l]⟩
      cold := true } st12
    (.v r, openAt join [r] st13)

private def untagSatClean (t : VReg) (st : St) : IxCC.Lir.Arg × St :=
  let (r, st1) := freshReg st
  let (u, st2) := freshReg st1
  let (n, st3) := freshReg st2
  let (l, st4) := freshReg st3
  let (imm, st5) := newLabel st4
  let (cell, st6) := newLabel st5
  let (one, st7) := newLabel st6
  let (join, st8) := newLabel st7
  let (big, st9) := coldBlock (.jump ⟨.loc join, [.imm satWord]⟩) st8
  let st10 := close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm)) st9
  let st11 := put imm {
    body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
    term := .jump ⟨.loc join, [.v u]⟩ } st10
  let st12 := put cell {
    body := [.assign n (.load .w64 .zero
      { base := some (.v t), disp := IxCC.Rt.Rc.Array.arraySizeOffset })]
    term := .br .ne (.v n) (.imm 1) (loc big) (loc one)
    cold := true } st11
  let st13 := put one {
    body := [.assign l (.load .w64 .zero
      { base := some (.v t), disp := IxCC.Rt.Rc.Array.arrayPayloadOffset })]
    term := .jump ⟨.loc join, [.v l]⟩
    cold := true } st12
  (.v r, openAt join [r] st13)

private def untagLowClean (t : VReg) (st : St) : IxCC.Lir.Arg × St :=
  let (r, st1) := freshReg st
  let (u, st2) := freshReg st1
  let (l, st3) := freshReg st2
  let (imm, st4) := newLabel st3
  let (cell, st5) := newLabel st4
  let (join, st6) := newLabel st5
  let st7 := close (.br .tz (.v t) (.imm 1) (loc cell) (loc imm)) st6
  let st8 := put imm {
    body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
    term := .jump ⟨.loc join, [.v u]⟩ } st7
  let st9 := put cell {
    body := [.assign l (.load .w64 .zero
      { base := some (.v t), disp := IxCC.Rt.Rc.Array.arrayPayloadOffset })]
    term := .jump ⟨.loc join, [.v l]⟩
    cold := true } st8
  (.v r, openAt join [r] st9)

private def toRawCells (f : FunId) (R : CellTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      if (R.varWidth f y).isNone && !R.immVar f y then
        let (u, st1) := untagWClean .w64 y none st
        .ok (some u) st1
      else toRaw f R.toRawTables (.var y) st
  | _ => toRaw f R.toRawTables a st

private def toRawLowCells (f : FunId) (R : CellTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      if (R.varWidth f y).isNone && !R.immVar f y then
        let (u, st1) := untagLowClean y st
        .ok (some u) st1
      else toRaw f R.toRawTables (.var y) st
  | .lit (.nat n) => .ok (some (.imm (UInt64.ofNat n))) st
  | _ => toRaw f R.toRawTables a st

private def toRawSatCells (f : FunId) (R : CellTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      if (R.varWidth f y).isNone && !R.immVar f y then
        let (u, st1) := untagSatClean y st
        .ok (some u) st1
      else toRaw f R.toRawTables (.var y) st
  | .lit (.nat n) => .ok (some (.imm (UInt64.ofNat (min n (2 ^ 64 - 1))))) st
  | _ => toRaw f R.toRawTables a st

private def toRawLowArgsCells (f : FunId) (R : CellTables) :
    List IxCC.Fir.Arg → St → RRes (Option (List IxCC.Lir.Arg))
  | [], st => .ok (some []) st
  | a :: as, st =>
      match toRawLowCells f R a st with
      | .err e => .err e
      | .ok none st1 => .ok none st1
      | .ok (some la) st1 =>
          match toRawLowArgsCells f R as st1 with
          | .err e => .err e
          | .ok none st2 => .ok none st2
          | .ok (some las) st2 => .ok (some (la :: las)) st2

private def toTaggedCells (f : FunId) (R : CellTables) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .lit (.nat n) => natLitCellsClean f n st
  | _ => toTagged f R.toRawTables a st

private def coerceAtCells (f : FunId) (R : CellTables) (want : Option IxCC.Src.Width)
    (a : IxCC.Fir.Arg) (st : St) : RRes (Option IxCC.Lir.Arg) :=
  match want with
  | some _ => toRawCells f R a st
  | none => toTaggedCells f R a st

private def coerceArgsCells (f : FunId) (R : CellTables) :
    List (Option IxCC.Src.Width) → List IxCC.Fir.Arg → St → RRes (Option (List IxCC.Lir.Arg))
  | _, [], st => .ok (some []) st
  | ws, a :: as, st =>
      match coerceAtCells f R (ws.headD none) a st with
      | .err e => .err e
      | .ok none st1 => .ok none st1
      | .ok (some la) st1 =>
          match coerceArgsCells f R ws.tail as st1 with
          | .err e => .err e
          | .ok none st2 => .ok none st2
          | .ok (some las) st2 => .ok (some (la :: las)) st2

private def coerceArgsSatCells (f : FunId) (R : CellTables) :
    List (Option IxCC.Src.Width) → List Bool → List IxCC.Fir.Arg → St →
    RRes (Option (List IxCC.Lir.Arg))
  | _, _, [], st => .ok (some []) st
  | ws, sats, a :: as, st =>
      let want := ws.headD none
      let sat := sats.headD false
      let one :=
        if sat && want == some .w64 then toRawSatCells f R a st
        else coerceAtCells f R want a st
      match one with
      | .err e => .err e
      | .ok none st1 => .ok none st1
      | .ok (some la) st1 =>
          match coerceArgsSatCells f R ws.tail sats.tail as st1 with
          | .err e => .err e
          | .ok none st2 => .ok none st2
          | .ok (some las) st2 => .ok (some (la :: las)) st2

private def toRawOrCells (f : FunId) (R : CellTables) (big : Nat) (a : IxCC.Fir.Arg) (st : St) :
    RRes (Option IxCC.Lir.Arg) :=
  match a with
  | .var y =>
      if R.wideOperand f (.var y) then
        let (u, st1) := untagWClean .w64 y (some big) st
        .ok (some u) st1
      else toRawCells f R (.var y) st
  | _ => toRawCells f R a st

private def foldCellsClean (alloc? : Option FunId) (x : VReg) (m : Nat) (st : St) : RRes Bool :=
  match natWord m, alloc? with
  | some w, _ => .ok true (assign x (.arg (.imm w)) st)
  | none, some alloc => .ok true (emitAll (countedLitStmts alloc x m) st)
  | none, none => .ok false (close (.fail .natOverflow) st)

private def foldRawClean (w : IxCC.Src.Width) (x : VReg) (m : Nat) (st : St) : RRes Bool :=
  if m < w.size then .ok true (assign x (.arg (.imm (UInt64.ofNat m))) st)
  else .ok false (close (.fail .natOverflow) st)

private def compareWideClean (f : FunId) (R : CellTables) (x : VReg) (c : IxCC.Lir.Cond)
    (a b : IxCC.Fir.Arg) (left : Bool) (st : St) : RRes Bool :=
  match R.base.bools with
  | none => .err s!"rt.bool: function {f}: missing Bool pins"
  | some (t, e) =>
      let k : IxCC.Lir.Arg := .imm (if wideDecision c left then t else e)
      if isLit (if left then a else b) then
        .ok true (assign x (.arg k) st)
      else
        let (join, st1) := newLabel st
        let (big, st2) := coldBlock (.jump ⟨.loc join, [k]⟩) st1
        match toRawOrCells f R big a st2 with
        | .err err => .err err
        | .ok la? st3 =>
            match toRawOrCells f R big b st3 with
            | .err err => .err err
            | .ok lb? st4 =>
                match la?, lb? with
                | some la, some lb =>
                    let (r, st5) := freshReg st4
                    let st6 := assign r (.select c .w64 la lb (.imm t) (.imm e)) st5
                    .ok true (openAt join [x] (close (.jump ⟨.loc join, [.v r]⟩) st6))
                | _, _ => .ok false (close (.fail .natOverflow) st4)

private def edgeRawCells (f : FunId) (R : CellTables) (src : Nat) (e : IxCC.Cfg.Edge)
    (st : St) : RRes PEdge :=
  if e.back != decide (e.target ≤ src) then
    .err s!"rt.edge: function {f} block {src}: edge back flag disagrees with order"
  else
    let ws := R.paramWidths f e.target
    if !edgeNeedsCoerce R.toRawTables f ws e.args && !bigLitTagged ws e.args then
      edgeDirect f R.toRawTables src e st
    else
      let savedCur := st.cur
      let savedParams := st.params
      let savedAcc := st.acc
      let (tramp, st1) := newLabel st
      let st2 := openAt tramp [] st1
      match coerceArgsCells f R ws e.args st2 with
      | .err err => .err err
      | .ok none st3 =>
          let st4 := close (.fail .natOverflow) st3
          .ok (loc tramp) { st4 with cur := savedCur, params := savedParams, acc := savedAcc }
      | .ok (some las) st3 =>
          let st4 := close (.jump ⟨.blk e.target, las⟩) st3
          .ok (loc tramp) { st4 with cur := savedCur, params := savedParams, acc := savedAcc }

private def instrRawCells (f : FunId) (R : CellTables) (ins : IxCC.Cfg.Instr) (st : St) :
    RRes Bool :=
  match ins with
  | .bind x (.fir (.arg a)) =>
      match coerceArgsCells f R [R.varWidth f x] [a] st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some [la]) st1 => .ok true (assign x (.arg la) st1)
      | .ok (some _) st1 => .ok true st1
  | .bind x (.fir (.prim (.word w op) as)) =>
      let lasRes :=
        if op == .ofNat then toRawLowArgsCells f R as st
        else coerceArgsCells f R (List.replicate as.length (some w)) as st
      match lasRes with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          if (R.varWidth f x).isSome then
            match wordRawW f x w op las st1 with
            | .err e => .err e
            | .ok () st2 => .ok true st2
          else
            let (r, st2) := freshReg st1
            match wordRawW f r w op las st2 with
            | .err e => .err e
            | .ok () st3 =>
                let st4 :=
                  if op == .toNat then deliverCellsClean R.leafAlloc x none (op.resultWidth w) (.v r) st3
                  else deliverRaw x none (op.resultWidth w) (.v r) st3
                .ok true st4
  | .bind x (.fir (.prim op as)) =>
      match compareOf op, as with
      | some c, [a, b] =>
          if R.rawCompare f a b then
            match R.wideSide f a b with
            | some left => compareWideClean f R x c a b left st
            | none =>
                match coerceArgsCells f R [some .w64, some .w64] [a, b] st with
                | .err e => .err e
                | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
                | .ok (some [la, lb]) st1 =>
                    match R.base.bools with
                    | none => .err s!"rt.bool: function {f}: missing Bool pins"
                    | some (t, e) => .ok true (assign x (.select c .w64 la lb (.imm t) (.imm e)) st1)
                | .ok (some _) st1 => .ok true st1
          else
            match coerceArgsCells f R [none, none] [a, b] st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some las) st1 =>
                match primCellsClean f R.base R.slow x op las [R.known f a, R.known f b] st1 with
                | .err e => .err e
                | .ok () st2 => .ok true st2
      | _, _ =>
          if R.rawNat64 f x op as then
            match coerceArgsCells f R (List.replicate as.length (some .w64)) as st with
            | .err e => .err e
            | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
            | .ok (some las) st1 =>
                match natRaw64At f x (R.checkedVar f x) (R.mulCap f x) op las st1 with
                | .err e => .err e
                | .ok () st2 => .ok true st2
          else
            match R.varWidth f x, litFold op as with
            | some w, some m => foldRawClean w x m st
            | none, some m => foldCellsClean R.leafAlloc x m st
            | some w, none =>
                match coerceArgsCells f R (List.replicate as.length none) as st with
                | .err e => .err e
                | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
                | .ok (some las) st1 =>
                    let (t, st2) := freshReg st1
                    match primCellsClean f R.base R.slow t op las (as.map (R.known f)) st2 with
                    | .err e => .err e
                    | .ok () st3 =>
                        let (u, st4) := untagWClean w t none st3
                        .ok true (assign x (.arg u) st4)
            | none, none =>
                match coerceArgsCells f R (List.replicate as.length none) as st with
                | .err e => .err e
                | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
                | .ok (some las) st1 =>
                    match primCellsClean f R.base R.slow x op las (as.map (R.known f)) st1 with
                    | .err e => .err e
                    | .ok () st2 => .ok true st2
  | .bind x (.fir (.call g as)) =>
      if isElidedRcCall R f g as then .ok true st
      else
        match coerceArgsSatCells f R (R.paramWidths g 0) (R.satParams g) as st with
        | .err e => .err e
        | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
        | .ok (some las) st1 =>
            match R.varWidth f x, R.retWidth g with
            | some _, some _ | none, none => .ok true (emit (.call [x] g las) st1)
            | some w, none =>
                let (t, st2) := freshReg st1
                let st3 := emit (.call [t] g las) st2
                let (u, st4) := untagWClean w t none st3
                .ok true (assign x (.arg u) st4)
            | none, some w =>
                let (t, st2) := freshReg st1
                let st3 := emit (.call [t] g las) st2
                .ok true (deliverRaw x none w (.v t) st3)
  | .bind _ (.fir (.ctor ..)) => .err s!"rt.form: function {f}: Fir ctor in Cfg"
  | .bind _ (.fir (.proj ..)) => .err s!"rt.form: function {f}: Fir proj in Cfg"
  | .bind x (.alloc c as _) =>
      match coerceArgsCells f R (List.replicate as.length none) as st with
      | .err e => .err e
      | .ok none st1 => .ok false (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          match allocClean f R.base x c las st1 with
          | .err e => .err e
          | .ok () st2 => .ok true st2
  | .bind x (.proj y c i) =>
      if R.base.known.natSucc == some c && (R.varWidth f y).isSome then
        if i == 0 then
          match R.varWidth f x with
          | some _ => .ok true (assign x (.bin .sub .w64 (.v y) (.imm 1)) st)
          | none =>
              let (t, st1) := freshReg st
              let st2 := assign t (.bin .sub .w64 (.v y) (.imm 1)) st1
              .ok true (deliverCellsClean R.leafAlloc x none ((R.varWidth f y).getD .w64) (.v t) st2)
        else .err s!"rt.form: function {f}: projection past Nat.succ"
      else match R.varWidth f x with
      | some w =>
          let (t, st1) := freshReg st
          match projCellsClean f R t y c i st1 with
          | .err e => .err e
          | .ok () st2 =>
              let (u, st3) := untagWClean w t none st2
              .ok true (assign x (.arg u) st3)
      | none =>
          match projCellsClean f R x y c i st with
          | .err e => .err e
          | .ok () st1 => .ok true st1

private def instrsRawCells (f : FunId) (R : CellTables) : List IxCC.Cfg.Instr → St → RRes Bool
  | [], st => .ok true st
  | i :: is, st =>
      match instrRawCells f R i st with
      | .err e => .err e
      | .ok false st1 => .ok false st1
      | .ok true st1 => instrsRawCells f R is st1

private def chainRawCells (f : FunId) (R : CellTables) (src : Nat) (x : IxCC.Lir.Arg) :
    List (IxCC.Lir.Arg × IxCC.Cfg.Edge) → IxCC.Cfg.Edge → St → RRes Unit
  | [], els, st =>
      match edgeRawCells f R src els st with
      | .err e => .err e
      | .ok pels st1 => .ok () (close (.jump pels) st1)
  | [(w, e)], els, st =>
      match edgeRawCells f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          match edgeRawCells f R src els st1 with
          | .err err => .err err
          | .ok pels st2 => .ok () (close (.br .eq x w pe pels) st2)
  | (w, e) :: rest, els, st =>
      match edgeRawCells f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          let (l, st2) := newLabel st1
          let st3 := openAt l [] (close (.br .eq x w pe (loc l)) st2)
          chainRawCells f R src x rest els st3

private def chainOrRawCells (f : FunId) (R : CellTables) (src : Nat) (x : IxCC.Lir.Arg)
    (tests : List (IxCC.Lir.Arg × IxCC.Cfg.Edge)) (d : Option IxCC.Cfg.Edge) (st : St) :
    RRes Unit :=
  match d with
  | some els => chainRawCells f R src x tests els st
  | none =>
      match unsnoc tests with
      | some (init, (_, last)) => chainRawCells f R src x init last st
      | none => .ok () (close .trap st)

private def lowerKindEdgesCells (f : FunId) (R : CellTables) (src : Nat) :
    List (KeyKind × IxCC.Cfg.Edge) → St → RRes (List (KeyKind × PEdge))
  | [], st => .ok [] st
  | (kk, e) :: rest, st =>
      match edgeRawCells f R src e st with
      | .err err => .err err
      | .ok pe st1 =>
          match lowerKindEdgesCells f R src rest st1 with
          | .err err => .err err
          | .ok ps st2 => .ok ((kk, pe) :: ps) st2

private def switchRawCells (f : FunId) (R : CellTables) (src : Nat) (x : VReg)
    (alts : List (IxCC.Key.CtorKey × IxCC.Cfg.Edge)) (d : Option IxCC.Cfg.Edge) (st : St) :
    RRes Unit :=
  match switchKinds f R.toRawTables src alts with
  | .error e => .err e
  | .ok es =>
      let nats := es.filter (·.1.isNat)
      if !nats.isEmpty then
        if nats.length != es.length then
          .err s!"rt.switch: function {f} block {src}: Nat keys mixed with other keys"
        else
          match lowerKindEdgesCells f R src es st with
          | .err e => .err e
          | .ok es' st1 =>
              let ddRes : RRes (Option PEdge) :=
                match d with
                | none => .ok none st1
                | some de =>
                    match edgeRawCells f R src de st1 with
                    | .err e => .err e
                    | .ok pe st2 => .ok (some pe) st2
              match ddRes with
              | .err e => .err e
              | .ok dd st2 => .ok () (natSwitchClean x (R.varWidth f x).isSome es' dd st2)
      else
        let cells := es.filterMap fun (k, e) =>
          match k with | .cell t => some (IxCC.Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
        let imms := es.filterMap fun (k, e) =>
          match k with | .imm w => some (IxCC.Lir.Arg.imm w, e) | _ => none
        match cells, imms, d with
        | [], imms, dd => chainOrRawCells f R src (.v x) imms dd st
        | cells, [], none =>
            let (tag, st1) := temp (.load .w16 .zero (mem x tagOffset)) st
            chainOrRawCells f R src tag cells none st1
        | cells, imms, dd =>
            let (p, st1) := newLabel st
            let (i, st2) := newLabel st1
            let st3 := openAt p [] (close (.br .tz (.v x) (.imm 1) (loc p) (loc i)) st2)
            let (tag, st4) := temp (.load .w16 .zero (mem x tagOffset)) st3
            match chainOrRawCells f R src tag cells dd st4 with
            | .err e => .err e
            | .ok () st5 => chainOrRawCells f R src (.v x) imms dd (openAt i [] st5)

private def lowerOptEdgeCells (f : FunId) (R : CellTables) (src : Nat) :
    Option IxCC.Cfg.Edge → St → RRes (Option PEdge)
  | none, st => .ok none st
  | some e, st =>
      match edgeRawCells f R src e st with
      | .err err => .err err
      | .ok pe st1 => .ok (some pe) st1

private def fusedSwitchRawCells (f : FunId) (R : CellTables) (src : Nat) (c : IxCC.Lir.Cond)
    (a b : IxCC.Lir.Arg) (alts : List (IxCC.Key.CtorKey × IxCC.Cfg.Edge))
    (d : Option IxCC.Cfg.Edge) (st : St) : RRes Unit :=
  match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolTrue) st with
  | .err e => .err e
  | .ok te st1 =>
      match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolFalse) st1 with
      | .err e => .err e
      | .ok fe st2 =>
          match te, fe with
          | some t, some e => .ok () (close (.br c a b t e) st2)
          | some t, none | none, some t => .ok () (close (.jump t) st2)
          | none, none => .ok () (close .trap st2)

private def fusedWideRawCells (f : FunId) (R : CellTables) (src : Nat) (c : IxCC.Lir.Cond)
    (a a' : IxCC.Fir.Arg) (left : Bool) (alts : List (IxCC.Key.CtorKey × IxCC.Cfg.Edge))
    (d : Option IxCC.Cfg.Edge) (st : St) : RRes Unit :=
  let dec := wideDecision c left
  if isLit (if left then a else a') then
    match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolTrue) st with
    | .err e => .err e
    | .ok te st1 =>
        match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolFalse) st1 with
        | .err e => .err e
        | .ok fe st2 => .ok () (close (decidedTerm dec te fe) st2)
  else
    let (big, st1) := newLabel st
    match toRawOrCells f R big a st1 with
    | .err e => .err e
    | .ok la? st2 =>
        match toRawOrCells f R big a' st2 with
        | .err e => .err e
        | .ok la'? st3 =>
            match la?, la'? with
            | some la, some la' =>
                match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolTrue) st3 with
                | .err e => .err e
                | .ok te st4 =>
                    match lowerOptEdgeCells f R src (boolEdge alts d R.base.known.boolFalse) st4 with
                    | .err e => .err e
                    | .ok fe st5 =>
                        let st6 := put big { term := decidedTerm dec te fe, cold := true } st5
                        match te, fe with
                        | some t, some e => .ok () (close (.br c la la' t e) st6)
                        | some t, none | none, some t => .ok () (close (.jump t) st6)
                        | none, none => .ok () (close .trap st6)
            | _, _ =>
                let st4 := put big { term := .fail .natOverflow, cold := true } st3
                .ok () (close (.fail .natOverflow) st4)

private def termRawCells (f : FunId) (R : CellTables) (src : Nat) (t : IxCC.Cfg.Term)
    (st : St) : RRes Unit :=
  match t with
  | .jump e =>
      if e.back != decide (e.target ≤ src) then
        .err s!"rt.edge: function {f} block {src}: back flag disagrees with order"
      else match coerceArgsCells f R (R.paramWidths f e.target) e.args st with
        | .err err => .err err
        | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
        | .ok (some las) st1 => .ok () (close (.jump ⟨.blk e.target, las⟩) st1)
  | .switch x alts d => switchRawCells f R src x alts d st
  | .ret a =>
      match coerceArgsCells f R [R.retWidth f] [a] st with
      | .err err => .err err
      | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
      | .ok (some [la]) st1 => .ok () (close (.ret la) st1)
      | .ok (some _) st1 => .ok () st1
  | .tcall g as =>
      match coerceArgsCells f R (R.paramWidths g 0) as st with
      | .err err => .err err
      | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
      | .ok (some las) st1 =>
          match R.retWidth f, R.retWidth g with
          | some _, some _ | none, none => .ok () (close (.tail g las) st1)
          | some w, none =>
              let (t1, st2) := freshReg st1
              let st3 := emit (.call [t1] g las) st2
              let (u, st4) := untagWClean w t1 none st3
              .ok () (close (.ret u) st4)
          | none, some w =>
              let (t1, st2) := freshReg st1
              let st3 := emit (.call [t1] g las) st2
              let (r, st4) := freshReg st3
              let st5 := deliverRaw r none w (.v t1) st4
              .ok () (close (.ret (.v r)) st5)
  | .trap => .ok () (close .trap st)

private def fusedEndRawCells (f : FunId) (R : CellTables) (src : Nat) (b : IxCC.Cfg.Block)
    (c : IxCC.Lir.Cond) (a a' : IxCC.Fir.Arg) (st : St) : RRes Unit :=
  let raw := R.rawCompare f a a'
  match (if raw then R.wideSide f a a' else none), b.term with
  | some left, .switch _ alts d => fusedWideRawCells f R src c a a' left alts d st
  | _, _ =>
      let ws : List (Option IxCC.Src.Width) := if raw then [some .w64, some .w64] else [none, none]
      match coerceArgsCells f R ws [a, a'] st with
      | .err e => .err e
      | .ok none st1 => .ok () (close (.fail .natOverflow) st1)
      | .ok (some [la, la']) st1 =>
          let st2 :=
            if !raw then
              let ts := untested (compareOp c) [la, la'] [R.known f a, R.known f a']
              if ts.isEmpty then st1
              else
                let (bad, st0) := coldBlock (.fail .natOverflow) st1
                tagTestClean ts bad st0
            else st1
          match b.term with
          | .switch _ alts d => fusedSwitchRawCells f R src c la la' alts d st2
          | t => termRawCells f R src t st2
      | .ok (some _) st1 => .ok () st1

private def blockRawCells (f : FunId) (R : CellTables) (uses : IxCC.Src.NatMap Nat)
    (src : Nat) (entry : Bool) (b : IxCC.Cfg.Block) (st : St) : RRes Unit :=
  let st0 := openAt 0 (if entry then [] else b.params.map (·.1)) st
  match fusable R.base uses b with
  | some (init, c, a, a') =>
      if fusedTested f R c a a' && (R.slow.entry (compareOp c)).isSome then
        match instrsRawCells f R b.body st0 with
        | .err e => .err e
        | .ok false st1 => .ok () st1
        | .ok true st1 => termRawCells f R src b.term st1
      else
        match instrsRawCells f R init st0 with
        | .err e => .err e
        | .ok false st1 => .ok () st1
        | .ok true st1 => fusedEndRawCells f R src b c a a' st1
  | none =>
      match instrsRawCells f R b.body st0 with
      | .err e => .err e
      | .ok false st1 => .ok () st1
      | .ok true st1 => termRawCells f R src b.term st1

private def chunksRawCells (f : FunId) (R : CellTables) (uses : IxCC.Src.NatMap Nat)
    (merged : Bool) :
    List (IxCC.Cfg.Block × Nat) → VReg → Except String (List (List PBlock) × VReg)
  | [], fr => .ok ([], fr)
  | (b, i) :: bs, fr =>
      match blockRawCells f R uses i (merged && i == 0) b { fresh := fr } with
      | .err e => .error e
      | .ok () st =>
          match chunkBlocks f st with
          | .error e => .error e.render
          | .ok blocks =>
              match chunksRawCells f R uses merged bs st.fresh with
              | .error e => .error e
              | .ok (rest, fr') => .ok (blocks :: rest, fr')

private def functionCells (R : CellTables) (f : FunId) (fd : IxCC.Cfg.Fun)
    (conv : IxCC.Lir.Conv) : Except String IxCC.Lir.Func :=
  let lib := R.slow.library f
  let R' := if lib then { R with slow := { library := R.slow.library } } else R
  match fd.blocks.head? with
  | none => .error s!"rt.missing: function {f} has no block 0"
  | some b0 =>
      match misordered fd with
      | some b => .error s!"rt.edge: function {f} block {b}: misordered"
      | none =>
          let merged := !(fd.blocks.any fun b => b.term.edges.any (·.target == 0))
          let supply := max fd.vars (maxVar fd + 1)
          let arity := b0.params.length
          let (params, supply) :=
            if merged then (b0.params.map (·.1), supply)
            else ((List.range arity).map (supply + ·), supply + arity)
          let uses := useCounts fd
          match chunksRawCells f R' uses merged fd.blocks.zipIdx supply with
          | .error e => .error e
          | .ok (cs, _) =>
              if !((cs.headD []).all (fun b => b.term.noLoc0)) then
                .error s!"rt.internal: function {f}: chunk 0 targets local label 0"
              else
                let (starts, _) := chunkStarts (if merged then 0 else 1) cs
                match resolveChunks f starts cs.zipIdx with
                | .error e => .error e.render
                | .ok body =>
                    let entry : List IxCC.Lir.Block :=
                      if merged then []
                      else [{ term := .jump { target := starts.getD 0 1, args := params.map .v } }]
                    let raw0 := entry ++ body
                    let raw := if lib then libraryStops raw0 else raw0
                    let seen := reachable raw
                    if !reachClosed raw seen then
                      .error s!"rt.internal: function {f}: reached block has unreached successor"
                    else
                      .ok (splitCriticalEdgesClean
                        { name := s!"f{f}", params, results := 1,
                          blocks := (pruneWith seen raw).toArray, conv })

/-- Clean first-order mirror of `IxCC.Rt.NatCells.functions` (zero `StateT`, zero callbacks). -/
def functionsCells (R : CellTables) (P : IxCC.Cfg.Program) :
    List Nat → Except String (List IxCC.Lir.Func)
  | [] => .ok []
  | f :: fs =>
      match P.fun? f with
      | none => .error s!"rt.missing: function {f} is absent"
      | some fd =>
          match functionCells R f fd .internal with
          | .error e => .error e
          | .ok fn =>
              match functionsCells R P fs with
              | .error e => .error e
              | .ok rest => .ok (fn :: rest)

end IxCC.Bootstrap.SelfHost.RtLowerClean
