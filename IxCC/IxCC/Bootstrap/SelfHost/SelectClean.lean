import IxCC.Xv.Syntax
import IxCC.X86.Basic
import IxCC.Src.NatMap

/-!
# Clean First-Order Scalar x86-64 Instruction Selection (`IxCC.Bootstrap.SelfHost.SelectClean`)

Self-hostable, zero-closure, zero-`ReaderT`/`StateT`/`Except`, zero-`Mnemonic.beq`,
zero-`Vec16`, zero-`Std.Format` mirror of `IxCC.Xv.Select.selectFor (some .base)` (scalar
portable `x86_64-base` instruction selection).

Designed specifically to eliminate the `ReaderT (StateT (Except))` closure explosion and
80-constructor `Mnemonic.match_on_same_ctor` overhead during IxCC P8 defunctionalization
while preserving full instruction selection coverage:
- All ALU, multiply, shift, rotate, unsigned div/rem, `bsr64`, `select` (`cmovcc`),
  `test` (`setcc`), load (zero/sign-extended), store, `lea` address folding, load sinking,
  and narrow zero-extension elision rules.
- Full multi-result 64-bit limb primitives (`mulWide64` via portable `mul r/m64`,
  `divWide64`, `addCarry64`, `subBorrow64`, `mulAddCarry64`).
- All terminators (`jump`, `br`, `brOvf` for `addC`/`subB`/`mulOvf`, `ret`, `tail`,
  `fail`, `trap`).
-/

set_option autoImplicit false

namespace IxCC.Bootstrap.SelfHost.SelectClean

open IxCC.Lir (VReg Label FunId)
open IxCC.Xv
open IxCC.X86

abbrev NatMap (α : Type) := IxCC.Src.NatMap α

/-- Context for selecting one LIR block. -/
structure SelCtx where
  fn      : FunId
  label   : Label
  size    : Nat
  uses    : NatMap Nat
  defs    : NatMap (Nat × IxCC.Lir.Rhs)
  effects : List Nat
  site    : Option Nat := none
  body    : List IxCC.Lir.Stmt := []
  useMulx : Bool := false

/-- Minimal selection state (no firing statistics map). -/
structure SelSt where
  next     : VReg
  consumed : List Nat := []

/-- Concrete first-order selection result (zero polymorphic monad dictionaries). -/
inductive SelRes (α : Type) where
  | ok (val : α) (st : SelSt)
  | err (msg : String)

/-! ## Tiny Concrete Predicates (Zero `Mnemonic.beq` / `Op.beq`) -/

private def isAndOp : IxCC.Lir.BinOp → Bool
  | .and => true
  | _ => false

private def isW64 : Width → Bool
  | .w64 => true
  | _ => false

private def isNarrow : Width → Bool
  | .w8 | .w16 => true
  | _ => false

private def isSubOp : IxCC.Lir.BinOp → Bool
  | .sub => true
  | _ => false

private def isAddOrSubOp : IxCC.Lir.BinOp → Bool
  | .add | .sub => true
  | _ => false

private def isShlOp : IxCC.Lir.BinOp → Bool
  | .shl => true
  | _ => false

private def isImmZero : IxCC.Lir.Arg → Bool
  | .imm k => k == 0
  | .v _ => false

private def isAddC : IxCC.Lir.Ovf → Bool
  | .addC => true
  | _ => false

private def isTzCond : IxCC.Lir.Cond → Bool
  | .tz => true
  | _ => false

private def baseEq : Base VReg → Base VReg → Bool
  | .r x, .r y => x == y
  | .ctx, .ctx => true
  | _, _ => false

private def shiftMask : Width → Word
  | .w64 => 63
  | _ => 31

private def row (mn : Mnemonic) (w : Width) (form : OpEn) (src : Width := w) : Op :=
  { mn, w, form, src }

private def leaRow : Op := row .lea .w64 .RM

private def fresh (st : SelSt) : VReg × SelSt :=
  (st.next, { st with next := st.next + 1 })

private def consume (j : Nat) (st : SelSt) : SelSt :=
  { st with consumed := j :: st.consumed }

private def useCount (c : SelCtx) (x : VReg) : Nat :=
  c.uses.getD x 0

private def singleUse (c : SelCtx) (x : VReg) : Bool :=
  useCount c x == 1

private def sitePos (c : SelCtx) : Nat :=
  c.site.getD c.size

private def stableFrom (x : VReg) (r : IxCC.Lir.Rhs) : List IxCC.Lir.Stmt → Bool
  | [] => true
  | s :: rest =>
      s.defs.all (fun d => !r.uses.contains d) &&
        rest.all fun t => t.defs.all fun d => d != x && !r.uses.contains d

private def defStmt? (c : SelCtx) (st : SelSt) (x : VReg) : Option (Nat × IxCC.Lir.Rhs) :=
  match c.defs.get? x with
  | none => none
  | some (j, r) =>
      let site := sitePos c
      if j < site && !st.consumed.contains j &&
          stableFrom x r ((c.body.drop j).take (site - j)) then
        some (j, r)
      else
        none

private def pureBetween (c : SelCtx) (j i : Nat) : Bool :=
  c.effects.all fun p => p ≤ j || i ≤ p

/-! ## Immediates & Truncation -/

private def imm8? (w : Width) (k : Word) : Option Word :=
  if fitsImm8 w k then some (ImmKind.imm8.norm k) else none

private def immFull? (w : Width) (k : Word) : Option Word :=
  let c := (Table.fullImm w).norm k
  if w.truncate c == w.truncate k then some c else none

private def movImm (x : VReg) (k : Word) : List (Inst VReg) :=
  if k == 0 then
    [.zero x]
  else if k.toNat < 2 ^ 32 then
    [.op (row .mov .w32 .OI) [x] [.i (ImmKind.imm32.norm k)]]
  else if ImmKind.imm32.norm k == k then
    [.op (row .mov .w64 .MI) [x] [.i k]]
  else
    [.op (row .mov .w64 .OI) [x] [.i k]]

private def materialize (k : Word) (st : SelSt) : VReg × List (Inst VReg) × SelSt :=
  let (x, st1) := fresh st
  (x, movImm x k, st1)

private def argReg (a : IxCC.Lir.Arg) (st : SelSt) : VReg × List (Inst VReg) × SelSt :=
  match a with
  | .v x => (x, [], st)
  | .imm k => materialize k st

private def argRegs : List IxCC.Lir.Arg → SelSt → List VReg × List (Inst VReg) × SelSt
  | [], st => ([], [], st)
  | a :: as, st =>
      let (v, pre, st1) := argReg a st
      let (vs, pres, st2) := argRegs as st1
      (v :: vs, pre ++ pres, st2)

private def truncTo (w : Width) (x src : VReg) : List (Inst VReg) :=
  match w with
  | .w64 => [.move x src]
  | .w32 => [.op (row .mov .w32 .RM) [x] [.r src]]
  | w => [.op (row .movzx .w32 .RM w) [x] [.r src]]

private def argTrunc (w : Width) (a : IxCC.Lir.Arg) (st : SelSt) :
    VReg × List (Inst VReg) × SelSt :=
  match a with
  | .imm k => materialize (w.truncate k) st
  | .v y =>
      if isW64 w then (y, [], st)
      else
        let (x, st1) := fresh st
        (x, truncTo w x y, st1)

/-! ## Conditions -/

private def condX86 : IxCC.Lir.Cond → Option Condition
  | .eq => some .eq
  | .ne => some .ne
  | .ult => some .unsignedLt
  | .ule => some .unsignedLe
  | .ugt => some .unsignedGt
  | .uge => some .unsignedGe
  | .slt => some .signedLt
  | .sle => some .signedLe
  | .sgt => some .signedGt
  | .sge => some .signedGe
  | .tz | .tnz => none

private def swapCond : Condition → Condition
  | .eq => .eq
  | .ne => .ne
  | .unsignedLt => .unsignedGt
  | .unsignedLe => .unsignedGe
  | .unsignedGt => .unsignedLt
  | .unsignedGe => .unsignedLe
  | .signedLt => .signedGt
  | .signedLe => .signedGe
  | .signedGt => .signedLt
  | .signedGe => .signedLe

/-! ## Known-Zero Upper Bits (`Narrow`) -/

private def narrowFuel : Nat := 4

private def argFits (c : SelCtx) (bits : Nat) : Nat → IxCC.Lir.Arg → Bool
  | _, .imm k => decide (k.toNat < 2 ^ bits)
  | 0, .v _ => false
  | fuel + 1, .v y =>
      match c.defs.get? y with
      | none => false
      | some (j, r) =>
          let site := sitePos c
          decide (j < site) &&
            stableFrom y r ((c.body.drop j).take (site - j)) &&
            match r with
            | .arg a => argFits c bits fuel a
            | .bin .and w a b =>
                decide (w.bits ≤ bits) || argFits c bits fuel a || argFits c bits fuel b
            | .bin _ w _ _ => decide (w.bits ≤ bits)
            | .load w .zero _ =>
                decide (w.bits ≤ bits) && c.effects.all fun p => p ≤ j || site ≤ p
            | .test .. => decide (1 ≤ bits)
            | .select _ _ _ _ t f => argFits c bits fuel t && argFits c bits fuel f
            | _ => false

private def aluFits (c : SelCtx) (o : IxCC.Lir.BinOp) (w : Width)
    (a b : IxCC.Lir.Arg) : Bool :=
  match o with
  | .and => argFits c w.bits narrowFuel a || argFits c w.bits narrowFuel b
  | .or | .xor => argFits c w.bits narrowFuel a && argFits c w.bits narrowFuel b
  | _ => false

/-! ## Addressing Modes & Load Sinking (`Amode`) -/

private structure Lin where
  terms : List (Base VReg × UInt64) := []
  disp  : UInt64 := 0
  deriving Inhabited

private def Lin.add (a b : Lin) : Lin :=
  { terms := a.terms ++ b.terms, disp := a.disp + b.disp }

private def Lin.scale (k : UInt64) (a : Lin) : Lin :=
  { terms := a.terms.map fun (t, m) => (t, k * m), disp := k * a.disp }

private def Lin.ofArg : IxCC.Lir.Arg → Lin
  | .v x => { terms := [(.r x, 1)] }
  | .imm k => { disp := k }

private def intToU64 (d : Int) : UInt64 :=
  let pos : UInt64 := UInt64.ofNat (if d ≥ 0 then d.toNat else 0)
  let neg : UInt64 := UInt64.ofNat (if d < 0 then (-d).toNat else 0)
  pos - neg

private def Lin.ofAddr (m : IxCC.Lir.Addr) : Lin :=
  { terms :=
      (match m.base with
        | some (.v x) => [(.r x, 1)]
        | some .ctx => [(.ctx, 1)]
        | none => []) ++
      (match m.index with
        | some (x, s) => [(.r x, s.word)]
        | none => [])
    disp := intToU64 m.disp }

private def signed32? (d : UInt64) : Option Int32 :=
  if d < 0x80000000 then some (Int32.ofInt (Int.ofNat d.toNat))
  else if d ≥ 0xFFFFFFFF80000000 then
    let neg := (0 - d).toNat
    some (Int32.ofInt (Int.negOfNat neg))
  else none

private def scaleOf (m : UInt64) : Option Scale :=
  if m == 1 then some .one
  else if m == 2 then some .two
  else if m == 4 then some .four
  else if m == 8 then some .eight
  else none

private def regIndex : Base VReg × UInt64 → Option (VReg × Scale)
  | (.r x, m) =>
      match scaleOf m with
      | some sc => some (x, sc)
      | none => none
  | (.ctx, _) => none

private def encodeTerms (terms : List (Base VReg × UInt64)) (disp : UInt64) : Option (Amode VReg) :=
  match signed32? disp with
  | none => none
  | some disp32 =>
    let ts := terms.filter fun (_, m) => m != 0
    match ts with
    | [] => some { disp := disp32 }
    | [(b, 1)] => some { base := some b, disp := disp32 }
    | [t] =>
        match regIndex t with
        | some idx => some { index := some idx, disp := disp32 }
        | none => none
    | [(b, 1), t] =>
        match regIndex t with
        | some idx => some { base := some b, index := some idx, disp := disp32 }
        | none => none
    | [t, (b, 1)] =>
        match regIndex t with
        | some idx => some { base := some b, index := some idx, disp := disp32 }
        | none => none
    | _ => none

private def mergeTerms (terms : List (Base VReg × UInt64)) : List (Base VReg × UInt64) :=
  terms.foldl (init := []) fun acc (t, m) =>
    match acc.find? (fun p => baseEq p.1 t) with
    | some _ => acc.map fun (u, n) => if baseEq u t then (u, n + m) else (u, n)
    | none => acc ++ [(t, m)]

private def Lin.encode (l : Lin) : Option (Amode VReg) :=
  match encodeTerms l.terms l.disp with
  | some a => some a
  | none => encodeTerms (mergeTerms l.terms) l.disp

private def rhsLin : IxCC.Lir.Rhs → Option Lin
  | .addr m => some (Lin.ofAddr m)
  | .arg a => some (Lin.ofArg a)
  | .bin .add .w64 a b => some ((Lin.ofArg a).add (Lin.ofArg b))
  | .bin .sub .w64 a (.imm k) => some ((Lin.ofArg a).add { disp := 0 - k })
  | .bin .shl .w64 a (.imm s) =>
      let s := (s &&& shiftMask .w64).toNat
      if s == 0 then some ((Lin.ofArg a).scale 1)
      else if s == 1 then some ((Lin.ofArg a).scale 2)
      else if s == 2 then some ((Lin.ofArg a).scale 4)
      else if s == 3 then some ((Lin.ofArg a).scale 8)
      else none
  | .bin .mul .w64 a (.imm k) | .bin .mul .w64 (.imm k) a =>
      if k == 1 || k == 2 || k == 4 || k == 8 then some ((Lin.ofArg a).scale k) else none
  | _ => none

private def sumU64 : List UInt64 → UInt64
  | [] => 0
  | x :: xs => x + sumU64 xs

private def foldOne (c : SelCtx) (st : SelSt) (l : Lin) (used : List Nat) :
    List (Base VReg × UInt64) → Option (Lin × Nat)
  | [] => none
  | (t, _) :: rest =>
      let attempt : Option (Lin × Nat) :=
        match t with
        | .ctx => none
        | .r x =>
            if !singleUse c x then none
            else match defStmt? c st x with
            | none => none
            | some (j, rhs) =>
                if used.contains j then none
                else match rhsLin rhs with
                | none => none
                | some sub =>
                    let mult := sumU64 ((l.terms.filter fun p => baseEq p.1 t).map (·.2))
                    let cand := ({ l with terms := l.terms.filter fun p => !baseEq p.1 t } : Lin).add
                      (sub.scale mult)
                    if cand.encode.isSome then some (cand, j) else none
      match attempt with
      | some r => some r
      | none => foldOne c st l used rest

private def foldLinFuel (c : SelCtx) (st : SelSt) :
    Nat → Lin → List Nat → Lin × List Nat
  | 0, l, used => (l, used)
  | fuel + 1, l, used =>
      match foldOne c st l used l.terms with
      | some (l', j) => foldLinFuel c st fuel l' (j :: used)
      | none => (l, used)

private def foldLin (c : SelCtx) (st : SelSt) (l : Lin) : Lin × List Nat :=
  foldLinFuel c st 4 l []

private def commitFold (used : List Nat) (st : SelSt) : SelSt :=
  used.foldl (fun s j => consume j s) st

private def buildAmode (c : SelCtx) (m : IxCC.Lir.Addr) (st : SelSt) : SelRes (Amode VReg) :=
  let (l, used) := foldLin c st (Lin.ofAddr m)
  match l.encode with
  | some a => .ok a (commitFold used st)
  | none =>
      match (Lin.ofAddr m).encode with
      | some a => .ok a st
      | none => .err s!"select f{c.fn} b{c.label}: address displacement {m.disp} does not fit int32"

private def sinkLoad? (c : SelCtx) (y : VReg) (i bytes : Nat) (st : SelSt) :
    SelRes (Option (Amode VReg)) :=
  if !singleUse c y then .ok none st
  else match defStmt? c st y with
  | some (j, .load w _ m) =>
      if w.bytes ≥ bytes && pureBetween c j i then
        match buildAmode c m st with
        | .ok a st1 => .ok (some a) (consume j st1)
        | .err e => .err e
      else
        .ok none st
  | _ => .ok none st

/-! ## Flag Producers (`Producer`) -/

private structure Producer where
  pre  : List (Inst VReg)
  op   : Op
  args : List (XArg VReg)
  cond : Condition

private def producerArgs (mn : Mnemonic) (w : Width) (a : XArg VReg) (b : IxCC.Lir.Arg)
    (imm8 : Bool) (st : SelSt) : Op × List (XArg VReg) × List (Inst VReg) × SelSt :=
  match b with
  | .v bv => (row mn w .MR, [a, .r bv], [], st)
  | .imm k =>
      match if imm8 then imm8? w k else none with
      | some ci => (row mn w .MI8, [a, .i ci], [], st)
      | none =>
          match immFull? w k with
          | some ci => (row mn w .MI, [a, .i ci], [], st)
          | none =>
              let (t, pre, st1) := materialize k st
              (row mn w .MR, [a, .r t], pre, st1)

private def testWidth (w : Width) (k : Word) : Width :=
  let k := w.truncate k
  if k.toNat < 256 then .w8
  else if k.toNat < 2 ^ 32 && isW64 w then .w32
  else w

private def cmpProducer (c : SelCtx) (cx : Condition) (w : Width)
    (a b : IxCC.Lir.Arg) (site : Nat) (st : SelSt) : SelRes Producer :=
  let tryLeft : SelRes (Option Producer) :=
    match a with
    | .v a' =>
        match sinkLoad? c a' site w.bytes st with
        | .err e => .err e
        | .ok (some m) st1 =>
            let (p, args, pre, st2) := producerArgs .cmp w (.m m) b true st1
            .ok (some ⟨pre, p, args, cx⟩) st2
        | .ok none st1 => .ok none st1
    | .imm _ => .ok none st
  match tryLeft with
  | .err e => .err e
  | .ok (some pr) st1 => .ok pr st1
  | .ok none st1 =>
      let tryRight : SelRes (Option Producer) :=
        match b with
        | .v b' =>
            match sinkLoad? c b' site w.bytes st1 with
            | .err e => .err e
            | .ok (some m) st2 =>
                let (p, args, pre, st3) := producerArgs .cmp w (.m m) a true st2
                .ok (some ⟨pre, p, args, swapCond cx⟩) st3
            | .ok none st2 => .ok none st2
        | .imm _ => .ok none st1
      match tryRight with
      | .err e => .err e
      | .ok (some pr) st2 => .ok pr st2
      | .ok none st2 =>
          match a, b with
          | .v av, .imm k =>
              if w.truncate k == 0 then
                .ok ⟨[], row .test w .MR, [.r av, .r av], cx⟩ st2
              else
                let (p, args, pre, st3) := producerArgs .cmp w (.r av) (.imm k) true st2
                .ok ⟨pre, p, args, cx⟩ st3
          | .v av, .v bv =>
              let (p, args, pre, st3) := producerArgs .cmp w (.r av) (.v bv) true st2
              .ok ⟨pre, p, args, cx⟩ st3
          | .imm k, .v bv =>
              if w.truncate k == 0 then
                .ok ⟨[], row .test w .MR, [.r bv, .r bv], swapCond cx⟩ st2
              else
                let (p, args, pre, st3) := producerArgs .cmp w (.r bv) (.imm k) true st2
                .ok ⟨pre, p, args, swapCond cx⟩ st3
          | .imm ka, .imm kb =>
              let (x, pre1, st3) := materialize ka st2
              let (p, args, pre2, st4) := producerArgs .cmp w (.r x) (.imm kb) true st3
              .ok ⟨pre1 ++ pre2, p, args, cx⟩ st4

private def testImm (c : SelCtx) (cc : Condition) (w : Width) (a : VReg) (k : Word)
    (site : Nat) (st : SelSt) : SelRes Producer :=
  let k := w.truncate k
  let w' := testWidth w k
  match sinkLoad? c a site w'.bytes st with
  | .err e => .err e
  | .ok m? st1 =>
      let target : XArg VReg := match m? with | some m => .m m | none => .r a
      match immFull? w' k with
      | some ci => .ok ⟨[], row .test w' .MI, [target, .i ci], cc⟩ st1
      | none =>
          let (t, pre, st2) := materialize k st1
          .ok ⟨pre, row .test w .MR, [target, .r t], cc⟩ st2

private def testProducer (c : SelCtx) (zero : Bool) (w : Width)
    (a b : IxCC.Lir.Arg) (site : Nat) (st : SelSt) : SelRes Producer :=
  let cc : Condition := if zero then .eq else .ne
  match a, b with
  | .v av, .v bv =>
      match sinkLoad? c av site w.bytes st with
      | .err e => .err e
      | .ok (some m) st1 => .ok ⟨[], row .test w .MR, [.m m, .r bv], cc⟩ st1
      | .ok none st1 =>
          match sinkLoad? c bv site w.bytes st1 with
          | .err e => .err e
          | .ok (some m) st2 => .ok ⟨[], row .test w .MR, [.m m, .r av], cc⟩ st2
          | .ok none st2 => .ok ⟨[], row .test w .MR, [.r av, .r bv], cc⟩ st2
  | .v av, .imm k | .imm k, .v av => testImm c cc w av k site st
  | .imm ka, .imm kb =>
      let (x, pre1, st1) := materialize ka st
      match testImm c cc w x kb site st1 with
      | .err e => .err e
      | .ok p st2 => .ok { p with pre := pre1 ++ p.pre } st2

private def compareProducer (c : SelCtx) (cond : IxCC.Lir.Cond) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes Producer :=
  let site := sitePos c
  match condX86 cond with
  | some cx => cmpProducer c cx w a b site st
  | none => testProducer c (isTzCond cond) w a b site st

/-! ## Statement Rules (`Rules`) -/

private def aluMnemonic : IxCC.Lir.BinOp → Mnemonic
  | .add => .add
  | .sub => .sub
  | .and => .and
  | .or => .or
  | _ => .xor

private def shiftMnemonic : IxCC.Lir.BinOp → Mnemonic
  | .shl => .shl
  | .shr => .shr
  | _ => .sar

private def rotateMnemonic : IxCC.Lir.BinOp → Mnemonic
  | .rol => .rol
  | _ => .ror

private def opWidth (w : Width) : Width := if isNarrow w then .w32 else w

private def extWidth (fits : Bool) (w : Width) : Width :=
  if isNarrow w && fits then .w32 else w

private def narrowed (w : Width) (x dst : VReg) (body : List (Inst VReg)) : List (Inst VReg) :=
  if isNarrow w then body ++ [.op (row .movzx .w32 .RM w) [x] [.r dst]]
  else body

private def aluImm (mn : Mnemonic) (isAnd : Bool) (wo : Width) (dst a : VReg) (k : Word) (st : SelSt) :
    List (Inst VReg) × SelSt :=
  if wo.truncate k == 0 then
    if isAnd then ([.zero dst], st)
    else (truncTo wo dst a, st)
  else match imm8? wo k with
  | some ci => ([.op (row mn wo .MI8) [dst] [.r a, .i ci]], st)
  | none =>
      match immFull? wo k with
      | some ci => ([.op (row mn wo .MI) [dst] [.r a, .i ci]], st)
      | none =>
          let (t, pre, st1) := materialize k st
          (pre ++ [.op (row mn wo .MR) [dst] [.r a, .r t]], st1)

private def tieOrder (c : SelCtx) (a b : VReg) : VReg × VReg :=
  if useCount c a > 1 && useCount c b == 1 then (b, a) else (a, b)

private def leaAdd? (c : SelCtx) (x : VReg) (o : IxCC.Lir.BinOp)
    (a b : IxCC.Lir.Arg) (st : SelSt) : Option (List (Inst VReg) × SelSt) :=
  let (lin, regs) : Lin × List VReg :=
    match o, a, b with
    | .add, .v av, .v bv => ((Lin.ofArg (.v av)).add (Lin.ofArg (.v bv)), [av, bv])
    | .add, .v av, .imm k | .add, .imm k, .v av =>
        ((Lin.ofArg (.v av)).add (Lin.ofArg (.imm k)), [av])
    | .sub, .v av, .imm k => ((Lin.ofArg (.v av)).add { disp := 0 - k }, [av])
    | _, _, _ => ({}, [])
  if regs.isEmpty then none
  else
    let (folded, used) := foldLin c st lin
    let liveOn := regs.all fun r => useCount c r > 1
    if used.isEmpty && !liveOn then none
    else match folded.encode with
    | some am => some ([.op leaRow [x] [.m am]], commitFold used st)
    | none => none

private def selectAlu (c : SelCtx) (i : Nat) (x : VReg) (o : IxCC.Lir.BinOp) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  if isW64 w && isAddOrSubOp o then
    match leaAdd? c x o a b st with
    | some (out, st1) => .ok out st1
    | none => selectAluBody c i x o w a b st
  else
    selectAluBody c i x o w a b st
where
  selectAluBody (c : SelCtx) (i : Nat) (x : VReg) (o : IxCC.Lir.BinOp) (w : Width)
      (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
    let narrow := isNarrow w
    let wo := opWidth w
    let ext := extWidth (aluFits c o w a b) w
    let (dst, st0) := if isNarrow ext then fresh st else (x, st)
    let mn := aluMnemonic o
    let trunc (k : Word) : Word := if narrow then w.truncate k else k
    match a, b with
    | .v av, .v bv =>
        match sinkLoad? c bv i wo.bytes st0 with
        | .err e => .err e
        | .ok (some m) st1 =>
            .ok (narrowed ext x dst [.op (row mn wo .RM) [dst] [.r av, .m m]]) st1
        | .ok none st1 =>
            if !isSubOp o then
              match sinkLoad? c av i wo.bytes st1 with
              | .err e => .err e
              | .ok (some m) st2 =>
                  .ok (narrowed ext x dst [.op (row mn wo .RM) [dst] [.r bv, .m m]]) st2
              | .ok none st2 =>
                  let (a1, b1) := tieOrder c av bv
                  .ok (narrowed ext x dst [.op (row mn wo .MR) [dst] [.r a1, .r b1]]) st2
            else
              .ok (narrowed ext x dst [.op (row mn wo .MR) [dst] [.r av, .r bv]]) st1
    | .v av, .imm k =>
        let (body, st1) := aluImm mn (isAndOp o) wo dst av (trunc k) st0
        .ok (narrowed ext x dst body) st1
    | .imm k, .v bv =>
        if isSubOp o then
          let (t, pre, st1) := materialize k st0
          .ok (narrowed ext x dst (pre ++ [.op (row mn wo .MR) [dst] [.r t, .r bv]])) st1
        else
          let (body, st1) := aluImm mn (isAndOp o) wo dst bv (trunc k) st0
          .ok (narrowed ext x dst body) st1
    | .imm ka, .imm kb =>
        let (t, pre, st1) := materialize ka st0
        let (body, st2) := aluImm mn (isAndOp o) wo dst t (trunc kb) st1
        .ok (narrowed ext x dst (pre ++ body)) st2

private def mulImm (wo : Width) (dst a : VReg) (k : Word) (st : SelSt) :
    List (Inst VReg) × SelSt :=
  match imm8? wo k with
  | some ci => ([.op (row .imul wo .RMI8) [dst] [.r a, .i ci]], st)
  | none =>
      match immFull? wo k with
      | some ci => ([.op (row .imul wo .RMI) [dst] [.r a, .i ci]], st)
      | none =>
          let (t, pre, st1) := materialize k st
          (pre ++ [.op (row .imul wo .RM) [dst] [.r a, .r t]], st1)

private def selectMul (c : SelCtx) (i : Nat) (x : VReg) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  let narrow := isNarrow w
  let wo := opWidth w
  let (dst, st0) := if narrow then fresh st else (x, st)
  let trunc (k : Word) : Word := if narrow then w.truncate k else k
  let rm := row .imul wo .RM
  match a, b with
  | .v av, .v bv =>
      match sinkLoad? c bv i wo.bytes st0 with
      | .err e => .err e
      | .ok (some m) st1 => .ok (narrowed w x dst [.op rm [dst] [.r av, .m m]]) st1
      | .ok none st1 =>
          match sinkLoad? c av i wo.bytes st1 with
          | .err e => .err e
          | .ok (some m) st2 => .ok (narrowed w x dst [.op rm [dst] [.r bv, .m m]]) st2
          | .ok none st2 =>
              let (a1, b1) := tieOrder c av bv
              .ok (narrowed w x dst [.op rm [dst] [.r a1, .r b1]]) st2
  | .v av, .imm k | .imm k, .v av =>
      let (body, st1) := mulImm wo dst av (trunc k) st0
      .ok (narrowed w x dst body) st1
  | .imm ka, .imm kb =>
      let (t, pre, st1) := materialize ka st0
      let (body, st2) := mulImm wo dst t (trunc kb) st1
      .ok (narrowed w x dst (pre ++ body)) st2

private def selectShift (c : SelCtx) (x : VReg) (o : IxCC.Lir.BinOp) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : List (Inst VReg) × SelSt :=
  let liveOn := match a with
    | .v y => useCount c y > 1
    | .imm _ => false
  let ext := extWidth (argFits c w.bits narrowFuel a) w
  let (av, pre, st1) := argReg a st
  let mn := shiftMnemonic o
  match b with
  | .imm k =>
      let s := (k &&& shiftMask w).toNat
      if s == 0 then
        (pre ++ truncTo w x av, st1)
      else if isShlOp o && isW64 w && s ≤ 3 && liveOn then
        match encodeTerms [(.r av, 2 ^ s)] 0 with
        | some am => (pre ++ [.op leaRow [x] [.m am]], st1)
        | none =>
            let (dst, st2) := if isNarrow ext then fresh st1 else (x, st1)
            (pre ++ narrowed ext x dst [.op (row mn w .MI) [dst] [.r av, .i (UInt64.ofNat s)]], st2)
      else
        let (dst, st2) := if isNarrow ext then fresh st1 else (x, st1)
        (pre ++ narrowed ext x dst [.op (row mn w .MI) [dst] [.r av, .i (UInt64.ofNat s)]], st2)
  | .v cv =>
      let (dst, st2) := if isNarrow ext then fresh st1 else (x, st1)
      (pre ++ narrowed ext x dst [.op (row mn w .MC) [dst] [.r av, .r cv]], st2)

private def selectRotate (x : VReg) (o : IxCC.Lir.BinOp) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : List (Inst VReg) × SelSt :=
  let (av, pre, st1) := argReg a st
  let mn := rotateMnemonic o
  match b with
  | .imm k =>
      let r := (k &&& shiftMask w).toNat % w.bits
      if r == 0 then
        (pre ++ truncTo w x av, st1)
      else
        let (dst, st2) := if isNarrow w then fresh st1 else (x, st1)
        (pre ++ narrowed w x dst [.op (row mn w .MI) [dst] [.r av, .i (UInt64.ofNat r)]], st2)
  | .v cv =>
      let (dst, st2) := if isNarrow w then fresh st1 else (x, st1)
      (pre ++ narrowed w x dst [.op (row mn w .MC) [dst] [.r av, .r cv]], st2)

private def selectDiv (c : SelCtx) (i : Nat) (x : VReg) (rem : Bool) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  let narrow := isNarrow w
  let wo := opWidth w
  let (lo, preA, st1) := if narrow then argTrunc w a st else argReg a st
  let divArg : SelRes (XArg VReg × List (Inst VReg)) :=
    match b with
    | .v y =>
        if narrow then
          let (t, pre, st2) := argTrunc w (.v y) st1
          .ok (.r t, pre) st2
        else
          match sinkLoad? c y i wo.bytes st1 with
          | .err e => .err e
          | .ok (some m) st2 => .ok (.m m, []) st2
          | .ok none st2 => .ok (.r y, []) st2
    | .imm k =>
        let (t, pre, st2) := materialize (w.truncate k) st1
        .ok (.r t, pre) st2
  match divArg with
  | .err e => .err e
  | .ok (divisor, preB) st2 =>
      let (hi, st3) := fresh st2
      let (q, st4) := if rem then fresh st3 else (x, st3)
      let (r, st5) := if rem then (x, st4) else fresh st4
      .ok (preA ++ preB ++ [.zero hi, .op (Op.divM wo) [q, r] [divisor, .r lo, .r hi]]) st5

private def selectBin (c : SelCtx) (i : Nat) (x : VReg) (o : IxCC.Lir.BinOp) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match o with
  | .add | .sub | .and | .or | .xor => selectAlu c i x o w a b st
  | .mul => selectMul c i x w a b st
  | .shl | .shr | .sar =>
      let (is, st1) := selectShift c x o w a b st
      .ok is st1
  | .rol | .ror =>
      let (is, st1) := selectRotate x o w a b st
      .ok is st1
  | .udiv => selectDiv c i x false w a b st
  | .urem => selectDiv c i x true w a b st

private def selectSelect (c : SelCtx) (i : Nat) (x : VReg) (cond : IxCC.Lir.Cond) (w : Width)
    (a b t f : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match compareProducer c cond w a b st with
  | .err e => .err e
  | .ok pr st1 =>
      let (fv, preF, st2) := argReg f st1
      match t with
      | .v y =>
          match sinkLoad? c y i 8 st2 with
          | .err e => .err e
          | .ok (some m) st3 =>
              .ok (pr.pre ++ preF ++
                [.fused pr.op pr.args (Op.cmovRM pr.cond .w64) [x] [.r fv, .m m]]) st3
          | .ok none st3 =>
              .ok (pr.pre ++ preF ++
                [.fused pr.op pr.args (Op.cmovRM pr.cond .w64) [x] [.r fv, .r y]]) st3
      | .imm k =>
          let (y, preT, st3) := materialize k st2
          .ok (pr.pre ++ preF ++ preT ++
            [.fused pr.op pr.args (Op.cmovRM pr.cond .w64) [x] [.r fv, .r y]]) st3

private def selectTest (c : SelCtx) (x : VReg) (cond : IxCC.Lir.Cond) (w : Width)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match compareProducer c cond w a b st with
  | .err e => .err e
  | .ok pr st1 => .ok (pr.pre ++ [.fused pr.op pr.args (Op.setccM pr.cond) [x] []]) st1

private def selectLoad (c : SelCtx) (x : VReg) (w : Width) (e : IxCC.Lir.Ext)
    (m : IxCC.Lir.Addr) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match buildAmode c m st with
  | .err err => .err err
  | .ok am st1 =>
      let zeroRow := match w with
        | .w64 => row .mov .w64 .RM
        | .w32 => row .mov .w32 .RM
        | w => row .movzx .w32 .RM w
      match w, e with
      | .w64, _ | _, .zero => .ok [.op zeroRow [x] [.m am]] st1
      | _, .sign =>
          let (t, st2) := fresh st1
          let (t', st3) := fresh st2
          let bit : Word := UInt64.ofNat (2 ^ (w.bits - 1))
          let (addIs, st4) := aluImm .add false .w64 x t' (0 - bit) st3
          .ok ([.op zeroRow [t] [.m am],
                .op (row .xor .w32 .MI) [t'] [.r t, .i (ImmKind.imm32.norm bit)]] ++ addIs) st4

private def selectStore (c : SelCtx) (w : Width) (m : IxCC.Lir.Addr)
    (a : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  let (l, used) := foldLin c st (Lin.ofAddr m)
  let amRes : SelRes (Amode VReg) :=
    match l.encode with
    | some am =>
        if am.hitsProtectedCtx w.bytes then
          match (Lin.ofAddr m).encode with
          | some am0 => .ok am0 st
          | none => .err s!"select f{c.fn} b{c.label}: store address displacement {m.disp} does not fit int32"
        else
          .ok am (commitFold used st)
    | none =>
        match (Lin.ofAddr m).encode with
        | some am0 => .ok am0 st
        | none => .err s!"select f{c.fn} b{c.label}: store address displacement {m.disp} does not fit int32"
  match amRes with
  | .err e => .err e
  | .ok am st1 =>
      match a with
      | .v y => .ok [.op (row .mov w .MR) [] [.m am, .r y]] st1
      | .imm k =>
          match immFull? w k with
          | some ci => .ok [.op (row .mov w .MI) [] [.m am, .i ci]] st1
          | none =>
              let (t, pre, st2) := materialize k st1
              .ok (pre ++ [.op (row .mov w .MR) [] [.m am, .r t]]) st2

private def selectBsr64 (x : VReg) (a : IxCC.Lir.Arg) (st : SelSt) : List (Inst VReg) × SelSt :=
  let (a', pre, st1) := argReg a st
  (pre ++ [.op (row .bsr .w64 .RM) [x] [.r a', .r a']], st1)

/-- Widening 64×64→128 unsigned multiply (`mulx r64, r64, r/m64` when `c.useMulx`,
portable x86-64-base `mul r/m64` otherwise). -/
private def selectMulWide (c : SelCtx) (i : Nat) (lo hi : VReg)
    (a b : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  let mulOp : Op := if c.useMulx then Op.mulxVRM .w64 else Op.mulM .w64
  match a, b with
  | .v a', .v b' =>
      match sinkLoad? c b' i 8 st with
      | .err e => .err e
      | .ok (some m) st1 => .ok [.op mulOp [lo, hi] [.m m, .r a']] st1
      | .ok none st1 =>
          match sinkLoad? c a' i 8 st1 with
          | .err e => .err e
          | .ok (some m) st2 => .ok [.op mulOp [lo, hi] [.m m, .r b']] st2
          | .ok none st2 => .ok [.op mulOp [lo, hi] [.r b', .r a']] st2
  | _, _ =>
      let (a', preA, st1) := argReg a st
      let (b', preB, st2) := argReg b st1
      .ok (preA ++ preB ++ [.op mulOp [lo, hi] [.r b', .r a']]) st2

private def addCarryImm? : IxCC.Lir.Arg → Option (OpEn × Word)
  | .imm kb =>
      match imm8? .w64 kb with
      | some ci => some (.MI8, ci)
      | none =>
          match immFull? .w64 kb with
          | some ci => some (.MI, ci)
          | none => none
  | .v _ => none

private def selectDivWide (c : SelCtx) (i : Nat) (r1 r2 : VReg)
    (hi lo d : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  let (hi', preHi, st1) := argReg hi st
  let (lo', preLo, st2) := argReg lo st1
  match d with
  | .v y =>
      match sinkLoad? c y i 8 st2 with
      | .err e => .err e
      | .ok (some m) st3 =>
          .ok (preHi ++ preLo ++ [.op (Op.divM .w64) [r1, r2] [.m m, .r lo', .r hi']]) st3
      | .ok none st3 =>
          .ok (preHi ++ preLo ++ [.op (Op.divM .w64) [r1, r2] [.r y, .r lo', .r hi']]) st3
  | .imm k =>
      let (t, preD, st3) := materialize k st2
      .ok (preHi ++ preLo ++ preD ++ [.op (Op.divM .w64) [r1, r2] [.r t, .r lo', .r hi']]) st3

private def selectAddCarry (r1 r2 : VReg) (a b cin : IxCC.Lir.Arg) (st : SelSt) :
    SelRes (List (Inst VReg)) :=
  match cin with
  | .imm k =>
      let (a', preA, st1) := argReg a st
      if k == 0 then
        match addCarryImm? b with
        | some (form, imm) =>
            .ok (preA ++ [
              .chain [(row .add .w64 form, [r1], [.r a', .i imm]),
                      (Op.setccM .unsignedLt, [r2], [])]]) st1
        | none =>
            let (b', preB, st2) := argReg b st1
            .ok (preA ++ preB ++ [
              .chain [(row .add .w64 .MR, [r1], [.r a', .r b']),
                      (Op.setccM .unsignedLt, [r2], [])]]) st2
      else
        let (b', preB, st2) := argReg b st1
        if a' != r1 then
          .ok (preA ++ preB ++ [
            .op leaRow [r1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
            .fused (row .cmp .w64 .MR) [.r r1, .r a'] (Op.setccM .unsignedLe) [r2] []]) st2
        else
          let (s1, st3) := fresh st2
          let (c1, st4) := fresh st3
          .ok (preA ++ preB ++ [
            .op leaRow [s1] [.m { base := some (.r a'), index := some (b', .one), disp := 1 }],
            .fused (row .cmp .w64 .MR) [.r s1, .r a'] (Op.setccM .unsignedLe) [c1] [],
            .move r1 s1,
            .move r2 c1]) st4
  | .v c' =>
      if isImmZero b then
        let (a', preA, st1) := argReg a st
        let (z0, st2) := fresh st1
        .ok (preA ++ [
          .zero z0,
          .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                  (row .adc .w64 .MI8, [r1], [.r a', .i 0]),
                  (Op.setccM .unsignedLt, [r2], [])]]) st2
      else
        let (a', preA, st1) := argReg a st
        let (b', preB, st2) := argReg b st1
        let (z0, st3) := fresh st2
        .ok (preA ++ preB ++ [
          .zero z0,
          .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                  (row .adc .w64 .MR, [r1], [.r a', .r b']),
                  (Op.setccM .unsignedLt, [r2], [])]]) st3

private def selectSubBorrow (r1 r2 : VReg) (a b cin : IxCC.Lir.Arg) (st : SelSt) :
    SelRes (List (Inst VReg)) :=
  match cin with
  | .imm k =>
      let (a', preA, st1) := argReg a st
      let (b', preB, st2) := argReg b st1
      if k == 0 then
        .ok (preA ++ preB ++ [
          .chain [(row .sub .w64 .MR, [r1], [.r a', .r b']),
                  (Op.setccM .unsignedLt, [r2], [])]]) st2
      else
        let (s1, st3) := fresh st2
        if a' != r2 && b' != r2 && r1 != r2 then
          .ok (preA ++ preB ++ [
            .fused (row .cmp .w64 .MR) [.r a', .r b'] (Op.setccM .unsignedLe) [r2] [],
            .op (row .sub .w64 .MR) [s1] [.r a', .r b'],
            .op (row .sub .w64 .MI8) [r1] [.r s1, .i 1]]) st3
        else
          let (d1, st4) := fresh st3
          let (b1, st5) := fresh st4
          .ok (preA ++ preB ++ [
            .op (row .sub .w64 .MR) [s1] [.r a', .r b'],
            .op (row .sub .w64 .MI8) [d1] [.r s1, .i 1],
            .fused (row .cmp .w64 .MR) [.r a', .r b'] (Op.setccM .unsignedLe) [b1] [],
            .move r1 d1,
            .move r2 b1]) st5
  | .v c' =>
      if isImmZero b then
        let (a', preA, st1) := argReg a st
        let (z0, st2) := fresh st1
        .ok (preA ++ [
          .zero z0,
          .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                  (row .sbb .w64 .MI8, [r1], [.r a', .i 0]),
                  (Op.setccM .unsignedLt, [r2], [])]]) st2
      else
        let (a', preA, st1) := argReg a st
        let (b', preB, st2) := argReg b st1
        let (z0, st3) := fresh st2
        .ok (preA ++ preB ++ [
          .zero z0,
          .chain [(row .cmp .w64 .MR, [], [.r z0, .r c']),
                  (row .sbb .w64 .MR, [r1], [.r a', .r b']),
                  (Op.setccM .unsignedLt, [r2], [])]]) st3

private def selectMulAddCarry (c : SelCtx) (i : Nat) (r1 r2 : VReg)
    (a b acc carry : IxCC.Lir.Arg) (st : SelSt) : SelRes (List (Inst VReg)) :=
  if isImmZero acc && isImmZero carry then
    selectMulWide c i r1 r2 a b st
  else if isImmZero acc || isImmZero carry then
    let addend := if isImmZero carry then acc else carry
    let (x', preX, st1) := argReg addend st
    let (pLo, st2) := fresh st1
    let (pHi, st3) := fresh st2
    match selectMulWide c i pLo pHi a b st3 with
    | .err e => .err e
    | .ok mulIs st4 =>
        .ok (preX ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [r1], [.r pLo, .r x']),
                  (row .adc .w64 .MI8, [r2], [.r pHi, .i 0])]]) st4
  else
    let (acc', preAcc, st1) := argReg acc st
    let (c', preC, st2) := argReg carry st1
    let (pLo, st3) := fresh st2
    let (pHi, st4) := fresh st3
    let (s1, st5) := fresh st4
    let (h1, st6) := fresh st5
    match selectMulWide c i pLo pHi a b st6 with
    | .err e => .err e
    | .ok mulIs st7 =>
        .ok (preAcc ++ preC ++ mulIs ++ [
          .chain [(row .add .w64 .MR, [s1], [.r pLo, .r acc']),
                  (row .adc .w64 .MI8, [h1], [.r pHi, .i 0])],
          .chain [(row .add .w64 .MR, [r1], [.r s1, .r c']),
                  (row .adc .w64 .MI8, [r2], [.r h1, .i 0])]]) st7

private def selectLimb (c : SelCtx) (i : Nat) (r1 r2 : VReg)
    (op : IxCC.Lir.LimbOp) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match op with
  | .mulWide64 a b => selectMulWide c i r1 r2 a b st
  | .divWide64 hi lo d => selectDivWide c i r1 r2 hi lo d st
  | .addCarry64 a b cin => selectAddCarry r1 r2 a b cin st
  | .subBorrow64 a b cin => selectSubBorrow r1 r2 a b cin st
  | .mulAddCarry64 a b acc carry => selectMulAddCarry c i r1 r2 a b acc carry st

private def selectAssign (c : SelCtx) (i : Nat) (x : VReg)
    (r : IxCC.Lir.Rhs) (st : SelSt) : SelRes (List (Inst VReg)) :=
  match r with
  | .arg (.v av) => .ok [.move x av] st
  | .arg (.imm k) => .ok (movImm x k) st
  | .bin o w a b => selectBin c i x o w a b st
  | .load w e m => selectLoad c x w e m st
  | .addr m =>
      match buildAmode c m st with
      | .err e => .err e
      | .ok am st1 => .ok [.op leaRow [x] [.m am]] st1
  | .select cond w a b t f => selectSelect c i x cond w a b t f st
  | .test cond w a b => selectTest c x cond w a b st
  | .bsr64 a =>
      let (is, st1) := selectBsr64 x a st
      .ok is st1

private def selectStmt (c : SelCtx) (i : Nat) (s : IxCC.Lir.Stmt) (st : SelSt) :
    SelRes (List (Inst VReg)) :=
  match s with
  | .assign x r => selectAssign c i x r st
  | .limb r1 r2 op => selectLimb c i r1 r2 op st
  | .store w m a => selectStore c w m a st
  | .call rs f as =>
      let (vs, pre, st1) := argRegs as st
      .ok (pre ++ [.call f vs rs]) st1

/-! ## Terminators (`Branch`) -/

private def edgeArgs (e : IxCC.Lir.Edge) (st : SelSt) : Edge VReg × List (Inst VReg) × SelSt :=
  let (vs, pre, st1) := argRegs e.args st
  ({ target := e.target, args := vs }, pre, st1)

private def selectBrOvf (c : SelCtx) (o : IxCC.Lir.Ovf) (x : VReg)
    (a b : IxCC.Lir.Arg) (ok ovf : Edge VReg) (st : SelSt) :
    SelRes (List (Inst VReg) × Term VReg) :=
  let site := sitePos c
  match o with
  | .mulOvf =>
      let (hi, st0) := fresh st
      let mkJcc (args : List (XArg VReg)) : Term VReg :=
        .jcc (Op.mulM .w64) args [x, hi] .unsignedLt ovf ok
      match a, b with
      | .v a', .v b' =>
          match sinkLoad? c b' site 8 st0 with
          | .err e => .err e
          | .ok (some m) st1 => .ok ([], mkJcc [.m m, .r a']) st1
          | .ok none st1 =>
              match sinkLoad? c a' site 8 st1 with
              | .err e => .err e
              | .ok (some m) st2 => .ok ([], mkJcc [.m m, .r b']) st2
              | .ok none st2 => .ok ([], mkJcc [.r b', .r a']) st2
      | _, _ =>
          let (a', preA, st1) := argReg a st0
          let (b', preB, st2) := argReg b st1
          .ok (preA ++ preB, mkJcc [.r b', .r a']) st2
  | .addC | .subB =>
      let mn : Mnemonic := if isAddC o then .add else .sub
      let mkJcc (p : Op) (args : List (XArg VReg)) : Term VReg :=
        .jcc p args [x] .unsignedLt ovf ok
      let tryMem : SelRes (Option (List (Inst VReg) × Term VReg)) :=
        match a, b with
        | .v a', .v b' =>
            match sinkLoad? c b' site 8 st with
            | .err e => .err e
            | .ok (some m) st1 => .ok (some ([], mkJcc (row mn .w64 .RM) [.r a', .m m])) st1
            | .ok none st1 =>
                if isAddC o then
                  match sinkLoad? c a' site 8 st1 with
                  | .err e => .err e
                  | .ok (some m) st2 =>
                      .ok (some ([], mkJcc (row mn .w64 .RM) [.r b', .m m])) st2
                  | .ok none st2 => .ok none st2
                else
                  .ok none st1
        | _, _ => .ok none st
      match tryMem with
      | .err e => .err e
      | .ok (some res) st1 => .ok res st1
      | .ok none st1 =>
          let (a', b', pre1, st2) :=
            match o, a, b with
            | _, .v av, b0 => (av, b0, [], st1)
            | .addC, .imm k, .v bv => (bv, IxCC.Lir.Arg.imm k, [], st1)
            | _, .imm k, b0 =>
                let (t, pre, st') := materialize k st1
                (t, b0, pre, st')
          let (p, args, pre2, st3) := producerArgs mn .w64 (.r a') b' true st2
          .ok (pre1 ++ pre2, mkJcc p args) st3

private def selectTerm (c : SelCtx) (t : IxCC.Lir.Term) (st : SelSt) :
    SelRes (List (Inst VReg) × Term VReg) :=
  match t with
  | .jump e =>
      let (e', pre, st1) := edgeArgs e st
      .ok (pre, .jmp e') st1
  | .br cond w a b te fe =>
      let (te', pt, st1) := edgeArgs te st
      let (fe', pf, st2) := edgeArgs fe st1
      match compareProducer c cond w a b st2 with
      | .err e => .err e
      | .ok pr st3 => .ok (pt ++ pf ++ pr.pre, .jcc pr.op pr.args [] pr.cond te' fe') st3
  | .brOvf o x a b ok ovf =>
      let (ok', p1, st1) := edgeArgs ok st
      let (ovf', p2, st2) := edgeArgs ovf st1
      match selectBrOvf c o x a b ok' ovf' st2 with
      | .err e => .err e
      | .ok (pre, term) st3 => .ok (p1 ++ p2 ++ pre, term) st3
  | .ret as =>
      let (vs, pre, st1) := argRegs as st
      .ok (pre, .ret vs) st1
  | .tail g as =>
      let (vs, pre, st1) := argRegs as st
      .ok (pre, .tail g vs) st1
  | .fail r => .ok ([], .fail r) st
  | .trap => .ok ([], .trap) st

/-! ## Driver (`Driver`) -/

private def countUses (counts : NatMap Nat) (xs : List VReg) : NatMap Nat :=
  xs.foldl (fun m x => m.insert x (m.getD x 0 + 1)) counts

private def useCounts (f : IxCC.Lir.Func) : NatMap Nat :=
  f.blocks.toList.foldl (init := .leaf) fun m b =>
    countUses m (b.body.toList.flatMap IxCC.Lir.Stmt.uses ++ b.term.uses ++ b.term.edgeUses)

private def defSites (body : List IxCC.Lir.Stmt) : NatMap (Nat × IxCC.Lir.Rhs) :=
  body.zipIdx.foldl (init := .leaf) fun m (s, i) =>
    match s with
    | .assign x r => m.insert x (i, r)
    | _ => m

private def effectSites (body : List IxCC.Lir.Stmt) : List Nat :=
  body.zipIdx.filterMap fun (s, i) =>
    match s with
    | .store .. | .call .. => some i
    | _ => none

private def maxVReg (f : IxCC.Lir.Func) : VReg :=
  let blockMax (b : IxCC.Lir.Block) : VReg :=
    (b.params ++ b.body.toList.flatMap (fun s => s.uses ++ s.defs) ++
      b.term.uses ++ b.term.defs ++ b.term.edgeUses).foldl max 0
  f.blocks.toList.foldl (fun m b => max m (blockMax b)) (f.params.foldl max 0)

private def selectStmts (ctx : SelCtx) :
    List (IxCC.Lir.Stmt × Nat) → List (Inst VReg) → SelSt → SelRes (List (Inst VReg))
  | [], out, st => .ok out st
  | (s, i) :: rest, out, st =>
      if st.consumed.contains i then
        selectStmts ctx rest out st
      else
        match selectStmt { ctx with site := some i } i s st with
        | .err e => .err e
        | .ok insts st1 => selectStmts ctx rest (insts ++ out) st1

private def consumedDefs (body : List IxCC.Lir.Stmt) (consumed : List Nat) : List VReg :=
  consumed.flatMap fun j =>
    match body[j]? with
    | some s => s.defs
    | none => []

private def blockAvoids (dead : List VReg) (b : Block VReg) : Bool :=
  b.body.toList.all (fun i => i.uses.all fun x => !dead.contains x) &&
    (b.term.uses ++ b.term.edgeUses).all fun x => !dead.contains x

private def selectBlock (useMulx : Bool) (fn : FunId) (uses : NatMap Nat) (label : Label)
    (b : IxCC.Lir.Block) (st : SelSt) : SelRes (Block VReg × List VReg) :=
  let st0 : SelSt := { st with consumed := [] }
  let body := b.body.toList
  let ctx : SelCtx :=
    { fn, label, size := body.length, uses, defs := defSites body,
      effects := effectSites body, body, useMulx }
  match selectTerm ctx b.term st0 with
  | .err e => .err e
  | .ok (pre, term) st1 =>
      match selectStmts ctx body.zipIdx.reverse pre st1 with
      | .err e => .err e
      | .ok out st2 =>
          .ok ({ params := b.params, body := out.toArray, term, cold := b.cold },
               consumedDefs body st2.consumed) st2

private def selectBlocks (useMulx : Bool) (fn : FunId) (uses : NatMap Nat) :
    List (IxCC.Lir.Block × Label) → SelSt → SelRes (List (Block VReg × List VReg))
  | [], st => .ok [] st
  | (b, l) :: rest, st =>
      match selectBlock useMulx fn uses l b st with
      | .err e => .err e
      | .ok pair st1 =>
          match selectBlocks useMulx fn uses rest st1 with
          | .err e => .err e
          | .ok pairs st2 => .ok (pair :: pairs) st2

private def selectFunc (useMulx : Bool) (fn : FunId) (f : IxCC.Lir.Func) :
    Except String (Func VReg) :=
  match selectBlocks useMulx fn (useCounts f) f.blocks.toList.zipIdx { next := maxVReg f + 1 } with
  | .err e => .error e
  | .ok sel _ =>
      let dead := sel.flatMap (·.2)
      let blocks := sel.map (·.1)
      match blocks.zipIdx.find? (fun (b, _) => !blockAvoids dead b) with
      | some (_, l) =>
          .error s!"select f{fn} b{l}: an instruction reads a folded register"
      | none =>
          .ok { name := f.name, params := f.params, results := f.results,
                blocks := blocks.toArray, conv := f.conv }

private def selectFuncs (useMulx : Bool) :
    List (IxCC.Lir.Func × FunId) → List (Func VReg) → Except String (List (Func VReg))
  | [], acc => .ok acc.reverse
  | (f, fn) :: rest, acc =>
      match selectFunc useMulx fn f with
      | .error e => .error e
      | .ok f' => selectFuncs useMulx rest (f' :: acc)

private def selectWithMulx (useMulx : Bool) (p : IxCC.Lir.Program) : Except String VProgram :=
  match selectFuncs useMulx p.funcs.toList.zipIdx [] with
  | .error e => .error e
  | .ok funcs => .ok { funcs := funcs.toArray, main := p.main }

/-- Clean portable `x86_64-base` scalar instruction selection (`Lir.Program → Xv.VProgram`). -/
def selectBase (p : IxCC.Lir.Program) : Except String VProgram :=
  selectWithMulx false p

/-- Clean first-order pre-retarget scalar selection (`mulx` widening multiply), matching
`IxCC.Xv.Select.selectFuncs` prior to `Vec16.optProgramPreSchedWith`, `retarget`, and `Schedule`. -/
def selectRaw (p : IxCC.Lir.Program) : Except String VProgram :=
  selectWithMulx true p

end IxCC.Bootstrap.SelfHost.SelectClean
