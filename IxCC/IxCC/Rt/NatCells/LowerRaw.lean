import IxCC.Rt.Lower

/-! # Raw-aware lowering with naturals' leaf cells (`IxCC.Rt.NatCells.LowerRaw`)

Staging twin of `Rt.LowerRaw` for the big-`Nat` switch `natCells` (design `plans/onerc/design.md`
§10.2.4). With cells on the heap a tagged `Nat` register holds either an immediate `2n + 1` or
the even address of a natural's leaf cell (a `.packed .w64` array cell whose limbs start at
`Rt.Rc.Array.arrayPayloadOffset`). So every tagged `Nat` primitive whose operands are not known to
be immediates tests the tag first (`and a b; test 1; jz slow`), and the slow edge either calls the
primitive's library entry (`NatSlow`) or, while no entry is linked, fails with `natOverflow`.

The definitions mirror `Rt.LowerRaw` from `toRaw` to `functions`; the only differences are the
tag tests, the `natSucc` peel and coercions of a possibly-cell operand, the slow edges, and leaf
cells (`CellTables.leafAlloc`) for a raw 64-bit word from `2^63` on delivered tagged
(`checked64Cells`) and for literals from `2^63` on (`natLitCells`, static cells). Nothing
certified calls this module: `Cfg.Rc.NatCells.lowerPublic` is reachable only from the uncertified
`--nat-cells` route. -/

set_option autoImplicit false

namespace IxCC.Rt.NatCells

open IxCC.Fir (FunId)
open IxCC.Lir (VReg Word)
open IxCC.Rt.Lower
open IxCC.Rt.LowerRaw (RawTables lirWidth aluWidth isRawVar hasRawVar divModRawW
  wordRawW edgeNeedsCoerce isNatRaw64 natRaw64)

/-! ## Tables -/

/-- The library entry the slow edge of each `Nat` primitive calls (tagged words in and out), or
`none`: the slow edge fails with `natOverflow`. -/
structure NatSlow where
  entry : Lam.Prim → Option FunId := fun _ => none

/-- The deopt context of a fast copy (design §10.2.4, "raw representation with deopt edges"): a
failing edge at program point `sel` (`Live.selOf`) becomes a cold stub that passes the registers
live there (`live`), retagged where the generic copy `gen` keeps them tagged (`genWidth`), with the
selector to `gen`. -/
structure Deopt where
  gen : FunId
  live : Src.NatMap (List VReg)
  /-- The selector of each block's first point. -/
  base : Src.NatMap Nat
  genWidth : VReg → Option Src.Width
  sel : Nat := 0

/-- `LowerRaw`'s tables with the slow-path entries and the tagged registers statically known to
hold an immediate (`immVarsOf`). -/
structure CellTables extends RawTables where
  slow : NatSlow := {}
  immVar : FunId → VReg → Bool := fun _ _ => false
  /-- The `.packed .w64` array allocator (capacity in; one reference, size `0`) leaf cells for
  naturals from `2^63` on come from, or `none`: such a natural fails with `natOverflow`. -/
  leafAlloc : Option FunId := none
  /-- The generic copy of a two-copy callee and the arguments it takes after its selector: a
  generic copy calls generic copies (selector `0`, arguments padded). -/
  genCall : FunId → Option (FunId × Nat) := fun _ => none
  /-- Present while lowering a fast copy: its failing edges deopt. -/
  deopt : Option Deopt := none

/-- The tables at the first point of block `b`. -/
def CellTables.atBlock (R : CellTables) (b : Nat) : CellTables :=
  { R with deopt := R.deopt.map fun D => { D with sel := D.base.getD b 0 } }

/-- The tables `n` points further. -/
def CellTables.skip (R : CellTables) (n : Nat) : CellTables :=
  { R with deopt := R.deopt.map fun D => { D with sel := D.sel + n } }

/-- The tables at the next point. -/
def CellTables.next (R : CellTables) : CellTables :=
  { R with deopt := R.deopt.map fun D => { D with sel := D.sel + 1 } }

/-- The callee and arguments of a call from these tables' copy: a two-copy callee's generic copy
with selector `0` and padding when `genCall` names one. -/
def CellTables.callTo (R : CellTables) (g : FunId) (as : List Lir.Arg) : FunId × List Lir.Arg :=
  match R.genCall g with
  | some (g', w) => (g', .imm 0 :: as ++ List.replicate (w - as.length) (.imm 1))
  | none => (g, as)

/-! ## Operands statically known to be immediates -/

/-- Whether an operand of function `f` is statically an immediate: a literal below `2^63`; a raw
register narrower than 64 bits (its value is below `2^32`, retagged on use); or a tagged register
in `imm`. A raw 64-bit register is not: `checked64` places its value in a cell from `2^63` on. -/
def argKnown (raw : VReg → Option Src.Width) (imm : VReg → Bool) : Fir.Arg → Bool
  | .lit (.nat n) => n < 2 ^ 63
  | .var y =>
    match raw y with
    | some w => w != .w64
    | none => imm y
  | _ => false

/-- Whether the result of `op` is an immediate whenever the operands flagged `true` are: a
`Bool`; a natural at most a known first operand (`sub`, `div`, `mod`, `shr`, `pred`, `land`) or a
known second operand (`land`); a word narrower than 64 bits. -/
def immResult : Lam.Prim → List Bool → Bool
  | .natBeq, _ | .natBle, _ | .natBlt, _ => true
  | .natLand, [ka, kb] => ka || kb
  | .natSub, ka :: _ | .natDiv, ka :: _ | .natMod, ka :: _ | .natShr, ka :: _
  | .natPred, ka :: _ => ka
  | .word w op, _ => op.resultWidth w != .w64
  | _, _ => false

/-- The tagged registers of `fd` statically known to hold an immediate, in one pass over the
blocks in order (every register has one definition; a block parameter is not known). -/
def immVarsOf (raw : VReg → Option Src.Width) (fd : Cfg.Fun) : Src.NatSet :=
  fd.blocks.foldl (init := .leaf) fun s b => b.body.foldl (init := s) fun s i =>
    match i with
    | .bind x (.fir (.prim op as)) =>
      if immResult op (as.map (argKnown raw s.contains)) then Src.NatSet.insert s x else s
    | .bind x (.fir (.arg a)) => if argKnown raw s.contains a then Src.NatSet.insert s x else s
    | _ => s

def CellTables.known (R : CellTables) (f : FunId) (a : Fir.Arg) : Bool :=
  argKnown (R.varWidth f) (R.immVar f) a

/-- Whether a `Nat` primitive reads its operands as naturals (so a cell operand needs its slow
path). Words and array operations do not. -/
def isNatPrim : Lam.Prim → Bool
  | .word .. | .arr _ => false
  | _ => true

/-- The operands whose tag `op` must test: those not known to be immediates. `natBeq` needs none
once one operand is an immediate (a cell is never equal to an immediate, and two immediates are
equal exactly when their words are). -/
def untested (op : Lam.Prim) (as : List Lir.Arg) (known : List Bool) : List Lir.Arg :=
  let open_ := (as.zip (known ++ List.replicate as.length false)).filterMap fun (a, k) =>
    match a with
    | .imm _ => none
    | _ => if k then none else some a
  if op == .natBeq && open_.length < as.length then [] else open_

/-! ## Slow edges -/

/-- Store the count word of a static cell (`Rt.immortalRc`, the high half of the header) over a
cell a library entry returned. The ownership candidate of this route treats every `Nat` result
as an immediate (it takes no token for it), so a counted cell could be released while still
referenced; a static cell is never released. -/
def markStatic (r : VReg) : Lir.Stmt :=
  .store .w32 { base := some (.v r), disp := 4 } (.imm 0x80000000)

/-! ## Cells for naturals from `2^63` on -/

/-- The canonical limbs of `n` (least significant first; none for `0`) as immediates; `fuel ≥ n`
suffices since each step divides by `2^64`. -/
def limbImms : Nat → Nat → List Lir.Arg
  | 0, _ => []
  | fuel + 1, n =>
    if n = 0 then [] else .imm (UInt64.ofNat (n % 2 ^ 64)) :: limbImms fuel (n / 2 ^ 64)

/-- The statements placing the limbs `ls` (least significant first, canonical) in a static leaf
cell `c`: a fresh `.packed .w64` array cell from `alloc` (one reference, size `0`), its limbs and
size stored, made static (`markStatic`). -/
def leafStmts (alloc : FunId) (c : VReg) (ls : List Lir.Arg) : List Lir.Stmt :=
  [.call [c] alloc [.imm (UInt64.ofNat ls.length)]] ++
    ls.zipIdx.map (fun (l, i) =>
      .store .w64 { base := some (.v c), disp := Rc.Array.arrayPayloadOffset + 8 * i } l) ++
    [.store .w64 { base := some (.v c), disp := Rc.Array.arraySizeOffset }
       (.imm (UInt64.ofNat ls.length)),
     markStatic c]

/-- A literal `n` as a tagged operand: `2n + 1` below `2^63`; from `2^63` on, a static leaf cell
built where it is used (each execution allocates one, never released), or `none` with no
allocator. -/
def natLitCells (alloc? : Option FunId) (n : Nat) : M (Option Lir.Arg) :=
  match natWord n, alloc? with
  | some w, _ => pure (some (.imm w))
  | none, some alloc => do
    let c ← freshReg
    (leafStmts alloc c (limbImms n n)).forM emit
    pure (some (.v c))
  | none, none => pure none

/-- `checked64` with cells: the raw 64-bit `r` as a tagged natural, `2r + 1` below `2^63` and a
one-limb leaf cell (cold) from `2^63` on; with no allocator, `checked64`'s `natOverflow`. -/
def checked64Cells (alloc? : Option FunId) (x : VReg) (r : Lir.Arg) : M Unit :=
  match alloc? with
  | none => checked64 x r
  | some alloc => do
    let c ← freshReg
    let small ← newLabel
    let big ← newLabel
    let join ← newLabel
    close (.br .ugt r (.imm 0x7fffffffffffffff) (loc big) (loc small))
    put big { body := leafStmts alloc c [r], term := .jump ⟨.loc join, [.v c]⟩, cold := true }
    openAt small
    let t ← temp (retag r)
    close (.jump ⟨.loc join, [t]⟩)
    openAt join [x]

/-! ## Deopt stubs -/

/-- `close`, marking the block cold. -/
def closeCold (t : PTerm) : M Unit := modify fun st =>
  { st with done := st.done.insert st.cur { params := st.params, body := st.acc.reverse, term := t
                                            cold := true }
            params := [], acc := [] }

/-- The raw `r` of width `w` as a tagged natural, in cold blocks (`checked64Cells` from width 64). -/
def retagCold (f : FunId) (alloc? : Option FunId) (w : Src.Width) (r : VReg) : M Lir.Arg :=
  if w != .w64 then temp (retag (.v r))
  else match alloc? with
    | none => throw (.internal f "a deopt stub retags a 64-bit register with no leaf allocator")
    | some alloc => do
      let c ← freshReg
      let t ← freshReg
      let x ← freshReg
      let small ← newLabel
      let big ← newLabel
      let join ← newLabel
      closeCold (.br .ugt (.v r) (.imm 0x7fffffffffffffff) (loc big) (loc small))
      put big { body := leafStmts alloc c [.v r], term := .jump ⟨.loc join, [.v c]⟩, cold := true }
      put small { body := [.assign t (retag (.v r))], term := .jump ⟨.loc join, [.v t]⟩
                  cold := true }
      openAt join [x]
      pure (.v x)

/-- Register `v` of the fast copy in the generic copy's representation. -/
def toGeneric (f : FunId) (R : CellTables) (D : Deopt) (v : VReg) : M Lir.Arg :=
  match R.varWidth f v, D.genWidth v with
  | some w, none => retagCold f R.leafAlloc w v
  | a, b =>
    if a == b then pure (.v v)
    else throw (.internal f s!"register {v} has different raw widths in the two copies")

/-- A cold stub entering the generic copy at point `sel` with its live registers (`ovr`: a
register bound to a tagged value instead), leaving the open block as it was. -/
def stub (f : FunId) (R : CellTables) (D : Deopt) (sel : Nat) (ovr : Option (VReg × VReg)) :
    M Nat := do
  let saved ← get
  let l ← newLabel
  openAt l
  let args ← (D.live.getD sel []).mapM fun v =>
    match ovr with
    | some (x, t) => if v == x then pure (Lir.Arg.v t) else toGeneric f R D v
    | none => toGeneric f R D v
  closeCold (.tail D.gen (.imm (UInt64.ofNat sel) :: args))
  modify fun st => { st with cur := saved.cur, params := saved.params, acc := saved.acc }
  pure l

/-- The target of a failing edge before the current instruction's effect: `fail natOverflow`,
or in a fast copy a stub re-entering the generic copy at the same point. -/
def failHere (f : FunId) (R : CellTables) : M Nat :=
  match R.deopt with
  | none => coldBlock (.fail .natOverflow)
  | some D => stub f R D D.sel none

/-- The target of a failing edge after the current instruction bound `x` to the tagged `t`
(an untag into a raw `x`): in a fast copy whose generic copy keeps `x` tagged, a stub entering
at the next point with `x` bound to `t`; else `fail natOverflow`. -/
def failAfter (f : FunId) (R : CellTables) (x t : VReg) : M Nat :=
  match R.deopt with
  | some D => if (D.genWidth x).isNone then stub f R D (D.sel + 1) (some (x, t))
              else coldBlock (.fail .natOverflow)
  | none => coldBlock (.fail .natOverflow)

/-- Whether `failAfter f R x t` is a deopt stub. -/
def stubAfter (R : CellTables) (x : VReg) : Bool :=
  match R.deopt with
  | some D => (D.genWidth x).isNone
  | none => false

/-- `LowerRaw.deliverRaw` with `checked64Cells`. -/
def deliverCells (alloc? : Option FunId) (x : VReg) (want : Option Src.Width) (srcW : Src.Width)
    (r : Lir.Arg) : M Unit :=
  match want with
  | some _ => assign x (.arg r)
  | none => if srcW == .w64 then checked64Cells alloc? x r else assign x (retag r)

/-- The cold slow block of `op` on `as`: the call of its entry, whose result goes to `join`
(a returned cell made static first); with no entry, `fail natOverflow`. -/
def slowBlock (S : NatSlow) (op : Lam.Prim) (as : List Lir.Arg) (join : Nat) : M Nat :=
  match S.entry op with
  | none => coldBlock (.fail .natOverflow)
  | some g => do
    let r ← freshReg
    let l ← newLabel
    let mark ← newLabel
    let done ← newLabel
    put l { body := [.call [r] g as], term := .br .tz (.v r) (.imm 1) (loc mark) (loc done)
            cold := true }
    put mark { body := [markStatic r], term := .jump ⟨.loc join, [.v r]⟩, cold := true }
    put done { term := .jump ⟨.loc join, [.v r]⟩, cold := true }
    pure l

/-- Close the open block with the tag test of `ts` (an even word among them goes to `slow`) and
continue in a new block; nothing for `[]`. Two operands share one test of `a &&& b`. -/
def tagTest (ts : List Lir.Arg) (slow : Nat) : M Unit := do
  match ts with
  | [] => pure ()
  | a :: rest =>
    let t ← rest.foldlM (fun acc b => bin .and acc b) a
    let fast ← newLabel
    close (.br .tz t (.imm 1) (loc slow) (loc fast))
    openAt fast

/-- `fast slow? r` computes `op`'s result into `r` on immediates (`slow?`: where its overflow
edge may go); the operands `ts` are tag-tested first. With no entry the result lands in `x`
directly and both edges fail; with one, both edges call it and the results join in `x`. -/
def guarded (S : NatSlow) (bad : M Nat) (op : Lam.Prim) (as ts : List Lir.Arg) (x : VReg)
    (fast : Option Nat → VReg → M Unit) : M Unit :=
  match S.entry op with
  | none => do
    if !ts.isEmpty then
      let bad ← bad
      tagTest ts bad
    fast none x
  | some _ => do
    let join ← newLabel
    let slow ← slowBlock S op as join
    tagTest ts slow
    let r ← freshReg
    fast (some slow) r
    close (.jump ⟨.loc join, [.v r]⟩)
    openAt join [x]

/-- A tagged primitive with cells (`known`: the operands known to be immediates). `natAdd`'s
carry goes to the slow edge when there is an entry; every other fast path is `Lower.primitive`'s. -/
def primCells (f : FunId) (T : Tables) (S : NatSlow) (bad : M Nat) (x : VReg) (op : Lam.Prim)
    (as : List Lir.Arg) (known : List Bool) : M Unit :=
  if !isNatPrim op then Lower.primitive f T x op as
  else guarded S bad op as (untested op as known) x fun slow? r =>
    match op, as, slow? with
    | .natAdd, [a, b], some slow => do
      let (a', b') ← match a, b with
        | a, .imm w => pure (a, Lir.Arg.imm (w - 1))
        | .imm w, b => pure (b, Lir.Arg.imm (w - 1))
        | a, b => do pure (a, ← bin .sub b (.imm 1))
      let ok ← newLabel
      close (.brOvf .addC r a' b' (loc ok) (loc slow))
      openAt ok
    | _, _, _ => Lower.primitive f T r op as

/-- `Lower.proj` with the `natSucc` peel of a possibly-cell tagged `y` guarded as `natPred`. -/
def projCells (f : FunId) (R : CellTables) (x y : VReg) (c : Key.CtorKey) (i : Nat) : M Unit :=
  if R.base.known.natSucc == some c && !R.immVar f y then
    guarded R.slow (failHere f R) .natPred [.v y] [.v y] x fun _ r => proj f R.base r y c i
  else proj f R.base x y c i

/-! ## The raw-aware lowering -/


/-- The raw word of the tagged natural in `t` for a raw position of width `w` (whose layout bounds
it below `2^w`). Below width 64 it is an immediate: untag it. At width 64 it may be a cell: an
immediate is untagged; a cell of one limb gives the limb; a longer cell (a natural from `2^64`
on, which the layout excludes) fails with `natOverflow`. With `cellExits` (the failing edge is a
deopt stub, which re-enters the generic copy with the tagged value) every cell takes that edge, so
the raw path is one tag test with a single cold exit. -/
def untagW (w : Src.Width) (t : VReg) (fail : M Nat) (cellExits : Bool := false) : M Lir.Arg :=
  if w != .w64 then bin .shr (.v t) (.imm 1)
  else do
    let r ← freshReg
    let u ← freshReg
    let n ← freshReg
    let l ← freshReg
    let imm ← newLabel
    let cell ← newLabel
    let one ← newLabel
    let join ← newLabel
    let bad ← fail
    close (.br .tz (.v t) (.imm 1) (loc (if cellExits then bad else cell)) (loc imm))
    put imm { body := [.assign u (.bin .shr .w64 (.v t) (.imm 1))]
              term := .jump ⟨.loc join, [.v u]⟩ }
    put cell { body := [.assign n (.load .w64 .zero
                 { base := some (.v t), disp := Rc.Array.arraySizeOffset })]
               term := .br .ne (.v n) (.imm 1) (loc bad) (loc one), cold := true }
    put one { body := [.assign l (.load .w64 .zero
                { base := some (.v t), disp := Rc.Array.arrayPayloadOffset })]
              term := .jump ⟨.loc join, [.v l]⟩, cold := true }
    openAt join [r]
    pure (.v r)

/-- Coerce an operand into a raw untagged 64-bit word (`[0, 2^64)`); a tagged register not known
to be an immediate goes through `untagW .w64`. -/
def toRaw (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    if (R.varWidth f y).isSome then pure (some (.v y))
    else if R.immVar f y then do pure (some (← bin .shr (.v y) (.imm 1)))
    else do pure (some (← untagW .w64 y (failHere f R) R.deopt.isSome))
  | .lit (.nat n) => pure (if n < 2 ^ 64 then some (.imm (UInt64.ofNat n)) else none)
  | .lit (.str _) => throw (.string f)
  | .erased => pure none

/-- Coerce an operand into a tagged word (`2n + 1` or pointer). -/
def toTagged (f : FunId) (R : CellTables) : Fir.Arg → M (Option Lir.Arg)
  | .var y =>
    match R.varWidth f y with
    | none => pure (some (.v y))
    | some .w64 => do
      let t ← freshReg
      checked64Cells R.leafAlloc t (.v y)
      pure (some (.v t))
    | some _ => do pure (some (← temp (retag (.v y))))
  | .lit (.nat n) => natLitCells R.leafAlloc n
  | a => Lower.operand f a

/-- Coerce an operand to match `want` (`some _` = raw, `none` = tagged). -/
def coerceAt (f : FunId) (R : CellTables) (want : Option Src.Width) (a : Fir.Arg) :
    M (Option Lir.Arg) :=
  match want with
  | some _ => toRaw f R a
  | none => toTagged f R a

def coerceArgs (f : FunId) (R : CellTables) :
    List (Option Src.Width) → List Fir.Arg → M (Option (List Lir.Arg))
  | _, [] => pure (some [])
  | ws, a :: as => do
    match ← coerceAt f R (ws.headD none) a with
    | none => pure none
    | some la =>
      match ← coerceArgs f R ws.tail as with
      | none => pure none
      | some las => pure (some (la :: las))

def withCoercedArgs (f : FunId) (R : CellTables) (ws : List (Option Src.Width))
    (as : List Fir.Arg) (k : List Lir.Arg → M Unit) : M Bool := do
  match ← coerceArgs f R ws as with
  | some las => k las; pure true
  | none =>
    match R.deopt with
    | none => close (.fail .natOverflow); pure false
    | some _ => close (.jump (loc (← failHere f R))); pure false

/-- Direct edge lowering when no argument needs runtime coercion (zero extra blocks). -/
def edgeDirect (f : FunId) (R : CellTables) (src : Nat) (e : Cfg.Edge) : M PEdge := do
  unless e.back == decide (e.target ≤ src) do throw (.edgeOrder f src)
  let ws := R.paramWidths f e.target
  let rawFlags := ws.map Option.isSome
  match ← operandsAt f rawFlags e.args with
  | some as => pure ⟨.blk e.target, as⟩
  | none => pure (loc (← failHere f R))

/-- Whether a tagged edge position receives a literal with no immediate word (`2^63` on), which
the trampoline places in a leaf cell. -/
def bigLitTagged : List (Option Src.Width) → List Fir.Arg → Bool
  | _, [] => false
  | ws, a :: as =>
    (match ws.headD none, a with
     | none, .lit (.nat n) => (natWord n).isNone
     | _, _ => false) || bigLitTagged ws.tail as

/-- Edge lowering supporting inline boundary coercions; emits a small trampoline block only when
an edge argument actually crosses raw ↔ tagged or is a literal placed in a leaf cell. -/
def edgeRaw (f : FunId) (R : CellTables) (src : Nat) (e : Cfg.Edge) : M PEdge := do
  unless e.back == decide (e.target ≤ src) do throw (.edgeOrder f src)
  let ws := R.paramWidths f e.target
  if !edgeNeedsCoerce R.toRawTables f ws e.args &&
      !(R.leafAlloc.isSome && bigLitTagged ws e.args) then edgeDirect f R src e
  else do
    let savedCur ← get
    let tramp ← newLabel
    openAt tramp
    let ok ← withCoercedArgs f R ws e.args fun las => close (.jump ⟨.blk e.target, las⟩)
    let _ := ok
    -- restore caller's open block
    modify fun st => { st with cur := savedCur.cur, params := savedCur.params, acc := savedCur.acc }
    pure (loc tramp)

/-- `natRaw64` whose overflow-checked `natAdd`/`natMul` carry goes to `failHere` (a deopt stub in
a fast copy). -/
def natRaw64Cells (f : FunId) (R : CellTables) (x : VReg) (op : Lam.Prim) (as : List Lir.Arg) :
    M Unit :=
  match R.checkedVar f x, op, as with
  | true, .natAdd, [a, b] => do
    let bad ← failHere f R
    let cont ← newLabel
    close (.brOvf .addC x a b (loc cont) (loc bad))
    openAt cont
  | true, .natMul, [a, b] => do
    let bad ← failHere f R
    let cont ← newLabel
    close (.brOvf .mulOvf x a b (loc cont) (loc bad))
    openAt cont
  | c, op, as => natRaw64 f x c op as

/-- One instruction under `LowerRaw`. -/
def instrRaw (f : FunId) (R : CellTables) : Cfg.Instr → M Bool
  | .bind x (.fir (.arg a)) =>
    withCoercedArgs f R [R.varWidth f x] [a] fun
      | [la] => assign x (.arg la)
      | _ => pure ()
  | .bind x (.fir (.prim (.word w op) as)) =>
    withCoercedArgs f R (List.replicate as.length (some w)) as fun las => do
      if (R.varWidth f x).isSome then wordRawW f x w op las
      else do
        let r ← freshReg
        wordRawW f r w op las
        deliverCells R.leafAlloc x none (op.resultWidth w) (.v r)
  | .bind x (.fir (.prim op as)) =>
    match compareOf op, as with
    | some c, [a, b] =>
      if hasRawVar R.toRawTables f [a, b] then
        withCoercedArgs f R [some .w64, some .w64] [a, b] fun
          | [la, lb] => do
            let some (t, e) := R.base.bools | throw (.noBool f)
            assign x (.select c .w64 la lb (.imm t) (.imm e))
          | _ => pure ()
      else
        withCoercedArgs f R [none, none] [a, b] fun las =>
          primCells f R.base R.slow (failHere f R) x op las [R.known f a, R.known f b]
    | _, _ =>
      if (R.varWidth f x).isSome && isNatRaw64 op as then
        withCoercedArgs f R (List.replicate as.length (some .w64)) as
          (natRaw64Cells f R x op)
      else
        withCoercedArgs f R (List.replicate as.length none) as fun las => do
          match R.varWidth f x with
          | some w => do
            let t ← freshReg
            primCells f R.base R.slow (failHere f R) t op las (as.map (R.known f))
            assign x (.arg (← untagW w t (failAfter f R x t) (stubAfter R x)))
          | none => primCells f R.base R.slow (failHere f R) x op las (as.map (R.known f))
  | .bind x (.fir (.call g as)) =>
    withCoercedArgs f R (R.paramWidths g 0) as fun las => do
      let (g', las') := R.callTo g las
      match R.varWidth f x, R.retWidth g with
      | some _, some _ | none, none => emit (.call [x] g' las')
      | some w, none => do
        let t ← freshReg
        emit (.call [t] g' las')
        assign x (.arg (← untagW w t (failAfter f R x t) (stubAfter R x)))
      | none, some w => do
        let t ← freshReg
        emit (.call [t] g' las')
        deliverCells R.leafAlloc x none w (.v t)
  | .bind _ (.fir (.ctor ..)) => throw (.form f "a Fir constructor in Cfg")
  | .bind _ (.fir (.proj ..)) => throw (.form f "a Fir projection in Cfg")
  | .bind x (.alloc c as _) =>
    withCoercedArgs f R (List.replicate as.length none) as (alloc f R.base x c)
  | .bind x (.proj y c i) => do
    if R.base.known.natSucc == some c && (R.varWidth f y).isSome then
      if i == 0 then
        match R.varWidth f x with
        | some _ => assign x (.bin .sub .w64 (.v y) (.imm 1))
        | none =>
          let t ← freshReg
          assign t (.bin .sub .w64 (.v y) (.imm 1))
          deliverCells R.leafAlloc x none ((R.varWidth f y).getD .w64) (.v t)
      else throw (.form f "a projection past the Nat successor's field")
    else match R.varWidth f x with
    | some w => do
      let t ← freshReg
      projCells f R t y c i
      assign x (.arg (← untagW w t (failAfter f R x t) (stubAfter R x)))
    | none => projCells f R x y c i
    pure true

def instrsRaw (f : FunId) (R : CellTables) : List Cfg.Instr → M Bool
  | [] => pure true
  | i :: is => do if ← instrRaw f R i then instrsRaw f R.next is else pure false

def chainRaw (f : FunId) (R : CellTables) (src : Nat) (x : Lir.Arg) :
    List (Lir.Arg × Cfg.Edge) → Cfg.Edge → M Unit
  | [], els => do close (.jump (← edgeRaw f R src els))
  | [(w, e)], els => do
    let pe ← edgeRaw f R src e
    let pels ← edgeRaw f R src els
    close (.br .eq x w pe pels)
  | (w, e) :: rest, els => do
    let pe ← edgeRaw f R src e
    let l ← newLabel
    close (.br .eq x w pe (loc l))
    openAt l
    chainRaw f R src x rest els

def chainOrRaw (f : FunId) (R : CellTables) (src : Nat) (x : Lir.Arg)
    (tests : List (Lir.Arg × Cfg.Edge)) : Option Cfg.Edge → M Unit
  | some d => chainRaw f R src x tests d
  | none =>
    match unsnoc tests with
    | some (init, (_, last)) => chainRaw f R src x init last
    | none => close .trap

def switchKindRaw (f : FunId) (R : CellTables) (src : Nat) (ke : Key.CtorKey × Cfg.Edge) :
    M (KeyKind × Cfg.Edge) := do
  let some kind := keyKind R.base ke.1 | throw (.switch f src "a key outside the constructor table")
  pure (kind, ke.2)

def switchRaw (f : FunId) (R : CellTables) (src : Nat) (x : VReg)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) : M Unit := do
  let es ← alts.mapM (switchKindRaw f R src)
  let nats := es.filter (·.1.isNat)
  if !nats.isEmpty then
    unless nats.length == es.length do throw (.switch f src "Nat keys mixed with other keys")
    let es' ← es.mapM fun (k, e) => do pure (k, ← edgeRaw f R src e)
    let dd ← d.mapM (edgeRaw f R src)
    if (R.varWidth f x).isSome then natSwitchRaw x es' dd else natSwitch x es' dd
  else
    let cells := es.filterMap fun (k, e) => match k with | .cell t => some (Lir.Arg.imm (UInt64.ofNat t), e) | _ => none
    let imms := es.filterMap fun (k, e) => match k with | .imm w => some (Lir.Arg.imm w, e) | _ => none
    match cells, imms, d with
    | [], imms, dd => chainOrRaw f R src (.v x) imms dd
    | cells, [], none => do chainOrRaw f R src (← loadTag x) cells none
    | cells, imms, dd => do
      let p ← newLabel
      let i ← newLabel
      close (.br .tz (.v x) (.imm 1) (loc p) (loc i))
      openAt p
      chainOrRaw f R src (← loadTag x) cells dd
      openAt i
      chainOrRaw f R src (.v x) imms dd

def fusedSwitchRaw (f : FunId) (R : CellTables) (src : Nat) (c : Lir.Cond) (a b : Lir.Arg)
    (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) : M Unit := do
  let te ← (boolEdge alts d R.base.known.boolTrue).mapM (edgeRaw f R src)
  let fe ← (boolEdge alts d R.base.known.boolFalse).mapM (edgeRaw f R src)
  fusedClose c a b te fe

def termRaw (f : FunId) (R : CellTables) (src : Nat) : Cfg.Term → M Unit
  | .jump e => do
    unless e.back == decide (e.target ≤ src) do throw (.edgeOrder f src)
    let _ ← withCoercedArgs f R (R.paramWidths f e.target) e.args fun las =>
      close (.jump ⟨.blk e.target, las⟩)
  | .switch x alts d => switchRaw f R src x alts d
  | .ret a => do
    let _ ← withCoercedArgs f R [R.retWidth f] [a] fun
      | [la] => close (.ret la)
      | _ => pure ()
  | .tcall g as => do
    let _ ← withCoercedArgs f R (R.paramWidths g 0) as fun las => do
      let (g', las') := R.callTo g las
      match R.retWidth f, R.retWidth g with
      | some _, some _ | none, none => close (.tail g' las')
      | some w, none => do
        let t ← freshReg
        emit (.call [t] g' las')
        let u ← untagW w t (coldBlock (.fail .natOverflow))
        close (.ret u)
      | none, some w => do
        let t ← freshReg
        emit (.call [t] g' las')
        let r ← freshReg
        deliverCells R.leafAlloc r none w (.v t)
        close (.ret (.v r))
  | .trap => close .trap

/-- The comparison primitive a fused `Bool` switch on condition `c` stands for. -/
def compareOp : Lir.Cond → Lam.Prim
  | .eq => .natBeq
  | .ule => .natBle
  | _ => .natBlt

/-- Whether a fused comparison of tagged `a`, `a'` needs a tag test (`untested`). -/
def fusedTested (f : FunId) (R : CellTables) (c : Lir.Cond) (a a' : Fir.Arg) : Bool :=
  !hasRawVar R.toRawTables f [a, a'] &&
    !(untested (compareOp c) [.v 0, .v 0] [R.known f a, R.known f a']).isEmpty

/-- `LowerRaw.fusedEndRaw`; a tagged comparison whose operands may be cells is tag-tested first,
its slow edge failing with `natOverflow` (`blockCodeRaw` does not fuse it when the comparison
has a library entry). -/
def fusedEndRaw (f : FunId) (R : CellTables) (src : Nat) (b : Cfg.Block) (c : Lir.Cond)
    (a a' : Fir.Arg) : M Unit := do
  let raw := hasRawVar R.toRawTables f [a, a']
  let ws : List (Option Src.Width) := if raw then [some .w64, some .w64] else [none, none]
  let _ ← withCoercedArgs f R ws [a, a'] fun
    | [la, la'] => do
      if !raw then
        let ts := untested (compareOp c) [la, la'] [R.known f a, R.known f a']
        if !ts.isEmpty then
          let bad ← failHere f R
          tagTest ts bad
      match b.term with
      | .switch _ alts d => fusedSwitchRaw f R src c la la' alts d
      | t => termRaw f R src t
    | _ => pure ()

def blockCodeRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (src : Nat)
    (b : Cfg.Block) : M Unit :=
  let R := R.atBlock src
  match fusable R.base uses b with
  | some (init, c, a, a') =>
    if fusedTested f R c a a' && (R.slow.entry (compareOp c)).isSome then do
      if ← instrsRaw f R b.body then termRaw f (R.skip b.body.length) src b.term
    else do if ← instrsRaw f R init then fusedEndRaw f (R.skip init.length) src b c a a'
  | none => do if ← instrsRaw f R b.body then termRaw f (R.skip b.body.length) src b.term

def blockRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (src : Nat) (entry : Bool)
    (b : Cfg.Block) : M Unit := do
  openAt 0 (if entry then [] else b.params.map (·.1))
  blockCodeRaw f R uses src b

def chunksRaw (f : FunId) (R : CellTables) (uses : Src.NatMap Nat) (merged : Bool) :
    List (Cfg.Block × Nat) → VReg → Except Error (List (List PBlock) × VReg)
  | [], fresh => pure ([], fresh)
  | (b, i) :: bs, fresh => do
    let ((), st) ← (blockRaw f R uses i (merged && i == 0) b).run { fresh }
    let blocks ← chunkBlocks f st
    let (rest, fresh) ← chunksRaw f R uses merged bs st.fresh
    pure (blocks :: rest, fresh)

def functionRaw' (R : CellTables) (f : FunId) (fd : Cfg.Fun) :
    Except Error (List VReg × List Lir.Block) := do
  let some b0 := fd.blocks.head? | throw (.missingBlock f 0)
  if let some b := misordered fd then throw (.edgeOrder f b)
  let merged := !(fd.blocks.any fun b => b.term.edges.any (·.target == 0))
  let supply := max fd.vars (maxVar fd + 1)
  let arity := b0.params.length
  let (params, supply) :=
    if merged then (b0.params.map (·.1), supply)
    else ((List.range arity).map (supply + ·), supply + arity)
  let uses := useCounts fd
  let (cs, _) ← chunksRaw f R uses merged fd.blocks.zipIdx supply
  let (starts, _) := chunkStarts (if merged then 0 else 1) cs
  let body ← resolveChunks f starts cs.zipIdx
  let entry : List Lir.Block :=
    if merged then [] else [{ term := .jump { target := starts.getD 0 1, args := params.map .v } }]
  pure (params, entry ++ body)

def function (R : CellTables) (f : FunId) (fd : Cfg.Fun) (conv : Lir.Conv) :
    Except Error Lir.Func := do
  let (params, raw) ← functionRaw' R f fd
  let seen := reachable raw
  unless reachClosed raw seen do throw (.internal f "a reached block has an unreached successor")
  pure (Lir.Func.splitCriticalEdges
    { name := s!"f{f}", params, results := 1, blocks := (pruneWith seen raw).toArray, conv })

def functions (R : CellTables) (P : Cfg.Program) (roots : List (FunId × String)) :
    List Nat → Except Error (List Lir.Func)
  | [] => pure []
  | f :: fs => do
    let some fd := P.fun? f | throw (.missingFun f)
    let conv := match roots.lookup f with
      | some s => .sysvExport s
      | none => .internal
    pure ((← function R f fd conv) :: (← functions R P roots fs))


end IxCC.Rt.NatCells
