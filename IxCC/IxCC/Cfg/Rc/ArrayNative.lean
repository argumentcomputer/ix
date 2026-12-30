import IxCC.Cfg.Rc.Check
import IxCC.Cfg.Rc.Scoped
import IxCC.Cfg.Rc.Layout
import IxCC.Cfg.Rc.Raw
import IxCC.Cfg.Rc.ArrayUniq
import IxCC.Cfg.Rc.DropUniq
import IxCC.Rt.Rc.FreeLeaf
import IxCC.Rt.Rc.Array.PushUniq
import IxCC.Rt.Lower
import IxCC.Rt.Switches
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Lir.WellFormed

/-! # Certified RC Array Lowering (`IxCC.Cfg.Rc.ArrayNative`)

Lowers checked `Cfg.Rc.Program`s containing array primitives (`Lam.Prim.arr op`) to `Lir.Program`
over the unified counted heap (`Gen.decArr` + `Rt.Rc.Array.Ops` + static-kind `Rt.Rc.Array.Wrappers`),
using verified `Fir.Shape` + `Cfg.Rc.Raw.ArrLayout` for:
* Static `ElemKind` specialization across `.boxed`, `.packed .w8`, `.packed .w16`, `.packed .w32`,
  and `.packed .w64` (zero runtime tag dispatch, zero promotion fallback);
* Unboxed fixed-width scalar registers (`UInt8`/`UInt16`/`UInt32`/`UInt64`) and internal returns via
  `Rt.LowerRaw` with inline boundary coercions;
* Immediate `inc`/`dec` elision on proven raw scalar registers.

Explicit, fail-closed admission gates:
* `checkScopedProgram F bodies P borrows uniqs = true`
* `Rt.checkSwitches P.base = .ok ()`
* `!P.base.ctors.any (·.key == .arr)`
* `ll.ok = true`
* Non-array constructor `reset`/`reuse` markers lower through `arrReuseProcs` (`isUnique`,
  `reset`/`resetU`/`reuse`/`reuseU` wrappers over `Gen.decArr`), rejecting `.arr` keys and
  raw-width slot/cell/destination registers
* All 12 `Src.ArrOp`s with exact arity checking. -/

set_option autoImplicit false

namespace IxCC.Fir

mutual
/-- Whether a `Fir.Code` term contains any array primitive (`Lam.Prim.arr`). -/
def Code.hasArrPrim : Code → Bool
  | .bind _ rhs k => rhs.isArrPrim || k.hasArrPrim
  | .jp _ _ _ b k => b.hasArrPrim || k.hasArrPrim
  | .case _ alts d => altsHaveArrPrim alts || optHasArrPrim d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveArrPrim : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasArrPrim || altsHaveArrPrim rest

def optHasArrPrim : Option Code → Bool
  | none => false
  | some c => c.hasArrPrim
end

/-- Whether any function in `F` contains an array primitive (`Lam.Prim.arr`). -/
def Program.hasArrPrim (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasArrPrim
    | none => false

/-- Whether a `Fir.Rhs` is a `toList` array primitive. -/
def Rhs.isToListPrim : Rhs → Bool
  | .prim (.arr .toList) _ => true
  | _ => false

mutual
/-- Whether a `Fir.Code` term contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Code.hasToList : Code → Bool
  | .bind _ rhs k => rhs.isToListPrim || k.hasToList
  | .jp _ _ _ b k => b.hasToList || k.hasToList
  | .case _ alts d => altsHaveToList alts || optHasToList d
  | .jmp .. | .ret _ | .tcall .. | .trap => false

def altsHaveToList : List Alt → Bool
  | [] => false
  | .mk _ b :: rest => b.hasToList || altsHaveToList rest

def optHasToList : Option Code → Bool
  | none => false
  | some c => c.hasToList
end

/-- Whether any function in `F` contains a `toList` array primitive (`Lam.Prim.arr .toList`). -/
def Program.hasToList (F : Program) : Bool :=
  (List.range F.size).any fun f =>
    match F.fun? f with
    | some fd => fd.body.hasToList
    | none => false

end IxCC.Fir

namespace IxCC.Cfg.Rc.ArrayNative

open IxCC.Cfg.Rc.Native
open IxCC.Rt.Rc.Array

/-- Base `FunId` where the 15 boxed `Ops` procedures and 12 boxed wrappers start in the lowered
`Lir.Program` (immediately after `[cxInit, natPow, natGcd]`). -/
def arrBase (l : Layout) : Nat := l.init + 3

/-- The `.boxed` `Ops.Fns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def opsFns (l : Layout) : Ops.Fns where
  inc := l.incProc
  dec := l.decProc
  classFor := arrBase l + 0
  classWords := arrBase l + 1
  alloc := arrBase l + 2
  copy := arrBase l + 3
  incs := arrBase l + 4

/-- The `.boxed` `ArrWrapperFns` table pointing into the lowered `Lir.Program` for layout `l`. -/
def wrapperFns (l : Layout) : ArrWrapperFns where
  ops := opsFns l
  size := arrBase l + 5
  get := arrBase l + 6
  set := arrBase l + 7
  push := arrBase l + 8
  pop := arrBase l + 9
  extract := arrBase l + 10
  copySlice := arrBase l + 11
  ofList := arrBase l + 12
  consCell := arrBase l + 13
  toList := arrBase l + 14

/-- `FunId` of the `.boxed` (or shared `empty`/`size`) wrapper for array operation `op`
(indexed by `arrOpIndex`). -/
def arrOpWrapperId (l : Layout) (idx : Nat) : Nat := arrBase l + 15 + idx

/-- Packed width slot index in the static packed runtime layout (`.w8` = 0, `.w32` = 1,
`.w64` = 2, `.w16` = 3) so `.w8` stays at `arrBase + 27..36` and `.w32` stays at `+37..46`. -/
def packedKindIndex : X86.Width → Nat
  | .w8 => 0
  | .w32 => 1
  | .w64 => 2
  | .w16 => 3

/-- Base `FunId` of the 10 `Ops` procedures for packed width `pw`. -/
def arrPackedOpsBase (l : Layout) (pw : X86.Width) : Nat :=
  arrBase l + 27 + 10 * packedKindIndex pw

/-- Base `FunId` of the 10 static raw-ABI wrappers for packed width `pw`. -/
def arrPackedWrapperBase (l : Layout) (pw : X86.Width) : Nat :=
  arrBase l + 67 + 10 * packedKindIndex pw

/-- `FunId` of the static packed raw-ABI wrapper for width `pw` and `packedOpIndex` `idx`. -/
def arrPackedWrapperId (l : Layout) (pw : X86.Width) (idx : Nat) : Nat :=
  arrPackedWrapperBase l pw + idx

/-- `FunId` of `wrapToLimbs` over the `.packed .w64` table (`arrBase l + 126`). -/
def toLimbsId (l : Layout) : Lir.FunId := arrBase l + 126

/-- `FunId` of `wrapOfLimbs` over the `.packed .w64` table (`arrBase l + 127`). -/
def ofLimbsId (l : Layout) : Lir.FunId := arrBase l + 127

/-- Construct the `Ops.Fns` table for packed width `pw`. -/
def packedOpsFns (l : Layout) (pw : X86.Width) : Ops.Fns where
  inc := l.incProc
  dec := l.decProc
  classFor := arrBase l + 0
  classWords := arrBase l + 1
  alloc := arrPackedOpsBase l pw + 0
  copy := arrPackedOpsBase l pw + 1
  incs := arrBase l + 4

/-- Construct the `PackedKindFns` table for packed width `pw`. -/
def packedKindFns (l : Layout) (pw : X86.Width) : PackedKindFns where
  ops := packedOpsFns l pw
  get := arrPackedOpsBase l pw + 2
  set := arrPackedOpsBase l pw + 3
  push := arrPackedOpsBase l pw + 4
  pop := arrPackedOpsBase l pw + 5
  extract := arrPackedOpsBase l pw + 6
  copySlice := arrPackedOpsBase l pw + 7
  ofList := arrPackedOpsBase l pw + 8
  toList := arrPackedOpsBase l pw + 9

def u8OpsFns (l : Layout) : Ops.Fns := packedOpsFns l .w8
def u8KindFns (l : Layout) : PackedKindFns := packedKindFns l .w8
def u32OpsFns (l : Layout) : Ops.Fns := packedOpsFns l .w32
def u32KindFns (l : Layout) : PackedKindFns := packedKindFns l .w32
def u64OpsFns (l : Layout) : Ops.Fns := packedOpsFns l .w64
def u64KindFns (l : Layout) : PackedKindFns := packedKindFns l .w64
def u16OpsFns (l : Layout) : Ops.Fns := packedOpsFns l .w16
def u16KindFns (l : Layout) : PackedKindFns := packedKindFns l .w16

/-- Complete static-kind `ArrStaticFns` table pointing into the lowered `Lir.Program`. -/
def staticFns (l : Layout) : ArrStaticFns where
  boxed := wrapperFns l
  u8 := u8KindFns l
  u32 := u32KindFns l
  u64 := u64KindFns l
  u16 := u16KindFns l

/-- Resolve the `FunId` of the static-kind wrapper for `(k, op)`. `empty` and `size` always
use the shared wrappers (`arrOpWrapperId l 0` and `arrOpWrapperId l 2`).

`natCells` is the big-`Nat` staging switch: only with it on does `ofLimbs` resolve (to
`ofLimbsId l`, over a `.packed .w64` argument). `wrapOfLimbs` returns a leaf cell for a natural
`≥ 2^63`, which the route's theorems (stated at the default `natCells := false`) do not admit. -/
def arrStaticOpId (l : Layout) (k : ElemKind) (op : Src.ArrOp) (natCells : Bool := false) :
    Option Nat :=
  match k with
  | .boxed => (arrOpIndex op).map (arrOpWrapperId l)
  | .packed pw =>
    match op with
    | .empty => some (arrOpWrapperId l 0)
    | .size => some (arrOpWrapperId l 2)
    | .toLimbs => match pw with
      | .w64 => some (toLimbsId l)
      | _ => none
    | .ofLimbs => match pw, natCells with
      | .w64, true => some (ofLimbsId l)
      | _, _ => none
    | _ => (packedOpIndex op).map (arrPackedWrapperId l pw)

/-- Determine the static `ElemKind` for an array primitive binding `x := op args` in function `f`
from verified `ArrLayout` `L`. With the staging switch `natCells` (`arrStaticOpId`), `ofLimbs`
takes its argument's kind: its result is a natural, not an array. -/
def arrOpKind (L : Raw.ArrLayout) (f x : Nat) (op : Src.ArrOp) (args : List Fir.Arg)
    (natCells : Bool := false) : ElemKind :=
  match op, args with
  | .empty, _ | .size, _ => .boxed
  | .get, a :: _ | .toList, a :: _ => L.argArrKind f a
  | .ofLimbs, a :: _ => if natCells then L.argArrKind f a else L.arrKind f x
  | _, _ => L.arrKind f x

/-- Convert `X86.Width` to `Src.Width`. -/
def x86ToSrcWidth : X86.Width → Src.Width
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

/-- Parameter raw-ness ABI of any runtime procedure `g ≥ l.sourceCount`. -/
def runtimeParamWidths (l : Layout) (g : Lir.FunId) : List (Option Src.Width) :=
  let base := arrBase l + 67
  if base ≤ g && g < base + 40 then
    let rel := g - base
    let pw : Src.Width := match rel / 10 with
      | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16
    match rel % 10 with
    | 0 => [some .w64, some pw]                                 -- replicate(n, v)
    | 1 => [none, some .w64]                                    -- get(a, i)
    | 2 => [none, some .w64, some pw]                           -- set(a, i, v)
    | 3 => [none, some pw]                                      -- push(a, v)
    | 4 => [none]                                               -- pop(a)
    | 5 => [none, none]                                         -- append(a, b)
    | 6 => [none, some .w64, some .w64]                         -- extract(a, s, e)
    | 7 => [none, some .w64, none, some .w64, some .w64]        -- copySlice(s, so, d, do, n)
    | 8 => [none]                                               -- ofList(xs)
    | _ => [none]                                               -- toList(a)
  else if arrBase l + 122 ≤ g && g < arrBase l + 126 then
    -- the count-free push wrappers (lane D, D3): push(a, v)
    [none, some (match g - (arrBase l + 122) with
      | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16)]
  else ArrayUniq.uniqRuntimeParamWidths l g

/-- The saturating parameters (`Rt.NatCells.CellTables.satParams`) of any runtime procedure
`g ≥ l.sourceCount`: the raw 64-bit index, size and bound positions of the packed array wrappers
(`runtimeParamWidths`) and of the packed uniquely held `set` wrappers; never a stored element. -/
def runtimeSatParams (l : Layout) (g : Lir.FunId) : List Bool :=
  let base := arrBase l + 67
  if base ≤ g && g < base + 40 then
    match (g - base) % 10 with
    | 0 => [true, false]                        -- replicate(n, v)
    | 1 => [false, true]                        -- get(a, i)
    | 2 => [false, true, false]                 -- set(a, i, v)
    | 6 => [false, true, true]                  -- extract(a, s, e)
    | 7 => [false, true, false, true, true]     -- copySlice(s, so, d, do, n)
    | _ => []
  else if ArrayUniq.setUniqBase l + 1 ≤ g && g < ArrayUniq.setUniqBase l + 5 then
    [false, true, false]                        -- set(a, i, v)
  else []

/-- Return raw-ness ABI of any runtime procedure `g ≥ l.sourceCount`. -/
def runtimeRetWidth (l : Layout) (g : Lir.FunId) : Option Src.Width :=
  let base := arrBase l + 67
  if base ≤ g && g < base + 40 then
    let rel := g - base
    if rel % 10 == 1 then
      some (match rel / 10 with | 0 => .w8 | 1 => .w32 | 2 => .w64 | _ => .w16)
    else none
  else none

/-- Build `Rt.LowerRaw.RawTables` from verified `ArrLayout` `L` and the consumed `Cfg.Program`. -/
def rawTables (l : Layout) (L : Raw.ArrLayout) (consumed : Cfg.Program) :
    Rt.LowerRaw.RawTables where
  base := { Rt.Lower.tables consumed with natPow := l.init + 1, natGcd := l.init + 2 }
  varWidth := fun f x => L.varWidth f x
  checkedVar := fun f x => L.checkedVar f x
  mulCap := fun f x => Rt.LowerRaw.mulCaps consumed f x
  paramWidths := fun g b =>
    if g < l.sourceCount then
      match consumed.fun? g with
      | none => []
      | some fd =>
        match fd.blocks[b]? with
        | none => []
        | some blk => blk.params.map fun p => L.varWidth g p.1
    else runtimeParamWidths l g
  retWidth := fun g =>
    if g < l.sourceCount then L.retWidth g else runtimeRetWidth l g

/-- `FunId` of the static drop `Rt.Rc.Gen.freeLeaf` (`arrBase l + 117`, after the uniqueness
wrappers; lane D). -/
def freeLeafId (l : Layout) : Lir.FunId := arrBase l + 117

/-- **Whether the release `dec x` of function `f` is a static drop** (lane D): the classification
(`uniqSets.decs`, `Cfg.Rc.DropUniq.collectAll`) proves that every release of `x` in `f` releases a
statically unique value, and `x` has the verified shape of a packed array, whose cell holds raw
words and no reference. Such a release is lowered to `Rt.Rc.Gen.freeLeaf`, which reads no count. -/
def staticDrop (L : Raw.ArrLayout) (uniqSets : ArrayUniq.ProgramUniqSets) (f x : Nat) : Bool :=
  uniqSets.isUniqDec f x && ArrayUniq.isArrVar L f x && !(L.arrKind f x).isBoxed

/-- `FunId` of `Ops.pushUniq` for packed width `pw` (`arrBase l + 118..121`; lane D, D3). -/
def opsPushUniqId (l : Layout) (pw : X86.Width) : Lir.FunId := arrBase l + 118 + packedKindIndex pw

/-- `FunId` of the count-free push wrapper `wrapPushUniqRawK` for packed width `pw`
(`arrBase l + 122..125`; lane D, D3). -/
def pushUniqWrapId (l : Layout) (pw : X86.Width) : Lir.FunId := arrBase l + 122 + packedKindIndex pw

/-- The count-free push wrapper for element kind `k`: packed kinds only. -/
def pushUniqId (l : Layout) : ElemKind → Option Lir.FunId
  | .boxed => none
  | .packed pw => some (pushUniqWrapId l pw)

/-- **Whether `x := push arr v` in function `f` is a count-free push** (lane D, D3): the
classification (`uniqSets.decs`, `Cfg.Rc.DropUniq.collectAll`) proves that every `push` onto the
variable `arr` (and every release of it) happens while `arr` is statically unique, and the result
has a packed element kind. Such a push is lowered to `wrapPushUniqRawK`, which reads no count. -/
def staticPush (L : Raw.ArrLayout) (uniqSets : ArrayUniq.ProgramUniqSets) (f x : Nat)
    (args : List Fir.Arg) : Bool :=
  match args with
  | .var arr :: _ => uniqSets.isUniqDec f arr && !(L.arrKind f x).isBoxed
  | _ => false

/-- A count-free push pushes onto a classified variable, at a packed kind. -/
theorem staticPush_packed {L : Raw.ArrLayout} {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat}
    {args : List Fir.Arg} (h : staticPush L uniqSets f x args = true) :
    ∃ arr rest pw, args = .var arr :: rest ∧ uniqSets.isUniqDec f arr = true ∧
      arrOpKind L f x .push args = .packed pw := by
  cases args with
  | nil => simp [staticPush] at h
  | cons a rest =>
    cases a with
    | var arr =>
      have h1 : uniqSets.isUniqDec f arr = true := by
        simp only [staticPush, Bool.and_eq_true] at h; exact h.1
      have h2 : (L.arrKind f x).isBoxed = false := by
        simp only [staticPush, Bool.and_eq_true] at h; simpa using h.2
      cases hk : L.arrKind f x with
      | boxed => rw [hk] at h2; simp [ElemKind.isBoxed] at h2
      | packed pw => exact ⟨arr, rest, pw, rfl, h1, by simp [arrOpKind, hk]⟩
    | _ => simp [staticPush] at h

/-- A static drop releases a variable whose verified shape is an array. -/
theorem staticDrop_isArrVar {L : Raw.ArrLayout} {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat}
    (h : staticDrop L uniqSets f x = true) : ArrayUniq.isArrVar L f x = true := by
  simp only [staticDrop, Bool.and_eq_true] at h
  exact h.1.2

/-- No literal, and so no natural, has an array shape. -/
theorem not_valOk_arr_lit {cert : Fir.Shape.ShapeCert} {e : Shape.Shape} {n : Option Nat}
    {lit : Lam.Lit} : ¬ Fir.Shape.ValOk cert Fir.Shape.arrEnc (.arr e n) (.lit lit) := by
  intro h
  cases h with
  | arr hx _ _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at hx

/-- A static drop never releases a literal: the value of its variable, at the variable's verified
shape, is not a natural. -/
theorem staticDrop_not_lit {L : Raw.ArrLayout} {uniqSets : ArrayUniq.ProgramUniqSets} {f x : Nat}
    (h : staticDrop L uniqSets f x = true) {v : Fir.Val}
    (hv : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc ((L.cert.fn f).var x) v) (lit : Lam.Lit) :
    v ≠ .lit lit := by
  have hs := staticDrop_isArrVar h
  simp only [ArrayUniq.isArrVar] at hs
  revert hs hv
  cases ((L.cert.fn f).var x) with
  | arr e n => intro hv _ hl; subst hl; exact not_valOk_arr_lit hv
  | _ => simp [ArrayUniq.isArrShape]

/-- Base `FunId` where the constructor reuse runtime procedures (`isUnique`, `reset`/`resetU`,
`reuse`/`reuseU` wrappers over `Gen.decArr`) start in `ArrayNative.rawProgram`, immediately after
the 128 procedures of `arrayProcs l ll`. -/
def arrReuseBase (l : Layout) : Nat := arrBase l + 128

def arrIsUniqueProc (l : Layout) : Lir.FunId := arrReuseBase l
def arrResetWrapper (l : Layout) (i : Nat) : Lir.FunId := arrReuseBase l + 1 + i
def arrResetUWrapper (l : Layout) (i : Nat) : Lir.FunId := arrReuseBase l + 1 + l.ctors.length + i
def arrReuseWrapper (l : Layout) (i : Nat) : Lir.FunId := arrReuseBase l + 1 + 2 * l.ctors.length + i
def arrReuseUWrapper (l : Layout) (i : Nat) : Lir.FunId := arrReuseBase l + 1 + 3 * l.ctors.length + i

/-- Whether constructor key `k` is a non-reserved, non-`Nat`, fieldless nullary constructor
registered in `P.base.ctors` with physical tag `≤ Rt.maxTag`. -/
def isNullaryCtorKey (P : Program) (k : Key.CtorKey) : Bool :=
  k != .arr && P.base.known.natZero != some k && P.base.known.natSucc != some k &&
  match Fir.CtorInfo.ofKey P.base.ctors k with
  | some ci => ci.arity == 0 && ci.fieldless && decide (ci.tag ≤ Rt.maxTag)
  | none => false

/-- Whether shape `σ` is guaranteed to hold an immediate (non-`.loc`) value at runtime:
`.irr` (erased), `.enum ind` with all valid nullary constructors, or `.data d` where every
constructor is valid nullary. -/
def isImmShape (P : Program) (cert : Fir.Shape.ShapeCert) : Shape.Shape → Bool
  | .irr => true
  | .enum ind =>
    match cert.enum? ind with
    | some ks => ks.all (isNullaryCtorKey P)
    | none => false
  | .data d =>
    match cert.data? d with
    | some D => D.ctors.all fun (k, fl) => fl.isEmpty && isNullaryCtorKey P k
    | none => false
  | _ => false

/-- Consume one `Cfg.Rc` instruction on the certified RC array route:
* `inc1`/`dec` on proven raw scalar registers (`L.varWidth f x |>.isSome`) or guaranteed-immediate
  shapes (`isImmShape P L.cert ((L.cert.fn f).var x)`) are elided directly to
  `.bind dummy (.fir (.arg (.lit (.nat 0))))` (zero calls, zero branches);
* a `dec` that is a static drop (`staticDrop`) becomes a call of `freeLeafId l` (lane D);
* a `push` that is count-free (`staticPush`) becomes a call of `pushUniqId l k` (lane D, D3);
* remaining `inc1`/`dec` markers remain as reserved calls for `Rt.LowerRaw`;
* when `allowReuse = true`, well-formed non-array constructor `reset`/`reuse` markers rewrite to
  `arrResetWrapper`/`arrResetUWrapper`/`arrReuseWrapper`/`arrReuseUWrapper` (rejecting `.arr`
  keys and raw-width slot/cell/destination registers); when `allowReuse = false`, they are rejected;
* non-fieldless constructor allocations rewrite to `l.allocWrapper index`;
* supported array primitives rewrite to their static-kind wrapper `arrStaticOpId l k op`. -/
def consume (P : Program) (l : Layout) (L : Raw.ArrLayout) (f : Nat) (i : Instr)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (natCells : Bool := false) : Except String Instr := do
  if reserved P.base.size i then
    match decode P.base.size i with
    | some (dummy, .inc x 1) =>
      if (L.varWidth f x).isSome || isImmShape P L.cert ((L.cert.fn f).var x) then
        return .bind dummy (.fir (.arg (.lit (.nat 0))))
      else
        return i
    | some (dummy, .dec x) =>
      if (L.varWidth f x).isSome || isImmShape P L.cert ((L.cert.fn f).var x) then
        return .bind dummy (.fir (.arg (.lit (.nat 0))))
      else if staticDrop L uniqSets f x then
        return .bind dummy (.fir (.call (freeLeafId l) [.var x]))
      else
        return i
    | _ => throw "certified RC array lowering accepts only well-formed inc1/dec markers"
  if isReuseOp P.base.size i then
    unless allowReuse do
      throw "certified RC array lowering does not admit reset/reuse markers"
    match decodeReset P.base.size i, decodeReuse P.base.size i with
    | some (slotReg, x, ci, mask, uniq), none =>
      let some c := l.ctors[ci]? | throw "reset references unknown constructor index"
      if c.key == .arr then throw "reserved array constructor key cannot be reset"
      if c.tag > Rt.maxTag then throw "reset constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reset constructor exceeds scanned fields"
      if (L.varWidth f slotReg).isSome || (L.varWidth f x).isSome then
        throw "reset requires tagged slot and cell registers"
      if natCells then
        if ((L.cert.fn f).var slotReg).le (.natLt (2 ^ 63)) then
          throw "reset requires non-immediate slot register"
      let callee := if uniq then arrResetUWrapper l ci else arrResetWrapper l ci
      return .bind slotReg (.fir (.call callee [.var x, .lit (.nat mask)]))
    | none, some (dst, slotReg, ci, uniq, args) =>
      let some c := l.ctors[ci]? | throw "reuse references unknown constructor index"
      if c.key == .arr then throw "reserved array constructor key cannot be reused"
      if args.length != c.arity then throw "reuse argument count mismatch"
      if c.tag > Rt.maxTag then throw "reuse constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reuse constructor exceeds scanned fields"
      if args.contains (.var dst) || dst == slotReg then
        throw "reuse overwrites an input register"
      if (L.varWidth f dst).isSome || (L.varWidth f slotReg).isSome then
        throw "reuse requires tagged destination and slot registers"
      let callee := if uniq then arrReuseUWrapper l ci else arrReuseWrapper l ci
      return .bind dst (.fir (.call callee (.var slotReg :: args)))
    | _, _ => throw "certified RC array lowering accepts only well-formed reset/reuse markers"
  if isEnsureUniqOp P.base.size i then
    match decodeEnsureUniq P.base.size i with
    | some (dst, src) =>
      unless ArrayUniq.isArrVar L f src && L.arrKind f dst == L.arrKind f src do
        throw "certified RC array lowering requires static array shape on ensureUnique"
      let k := L.arrKind f src
      return .bind dst (.fir (.call (ArrayUniq.ensureUniqId l k) [.var src]))
    | none => throw "certified RC array lowering accepts only well-formed ensureUnique markers"
  match i with
  | .bind x (.alloc c args kind) =>
    unless kind == .shared && c.fieldKinds.length == c.nobj &&
        c.fieldKinds.all (· == .shared) && args.length == c.arity &&
        Fir.CtorInfo.ofKey P.base.ctors c.key == some c do
      throw "allocation is not a table-bound shared constructor"
    if c.key == .arr then throw "reserved array constructor key cannot be allocated directly"
    if c.tag > Rt.maxTag then throw "constructor tag exceeds physical header"
    if P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key then
      throw "Nat constructor allocation is not admitted"
    if c.fieldless then return i
    if args.contains (.var x) then throw "allocation overwrites an input field"
    if c.arity > Rt.maxFields then throw "constructor exceeds the counted heap's scanned fields"
    let some index := ctorIndex l c.key | throw "missing allocation wrapper"
    return .bind x (.fir (.call (l.allocWrapper index) args))
  | .bind x (.fir (.prim (.arr op) args)) =>
    let k := arrOpKind L f x op args natCells
    let some callee :=
      if op == .set && uniqSets.isUniqSet f x then some (ArrayUniq.setUniqId l k)
      else if op == .push && staticPush L uniqSets f x args then pushUniqId l k
      else arrStaticOpId l k op natCells |
      throw s!"array primitive '{op.name}' is not supported on the certified RC array route"
    unless args.length == op.arity do
      throw s!"array primitive '{op.name}' arity mismatch"
    return .bind x (.fir (.call callee args))
  | _ => return i

/-- `consume` turns a release marker into the counted release (the marker itself), the elided
release of a raw register, or a static drop, which reads no count; the static drop only for a
variable whose verified shape is an array. -/
theorem consume_dec_countFree {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat} {i : Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool} {dummy x : Nat}
    {out : Instr} (hr : reserved P.base.size i = true)
    (hd : decode P.base.size i = some (dummy, .dec x))
    (hc : consume P l L f i uniqSets allowReuse natCells = .ok out) :
    out = i ∨ out = .bind dummy (.fir (.arg (.lit (.nat 0)))) ∨
      (out = .bind dummy (.fir (.call (freeLeafId l) [.var x])) ∧
        ArrayUniq.isArrVar L f x = true) := by
  unfold consume at hc
  simp only [hr, hd, ↓reduceIte] at hc
  split at hc
  · simp only [pure, Except.pure, Except.ok.injEq] at hc
    exact Or.inr (Or.inl hc.symm)
  · split at hc
    · simp only [pure, Except.pure, Except.ok.injEq] at hc
      exact Or.inr (Or.inr ⟨hc.symm, staticDrop_isArrVar ‹_›⟩)
    · simp only [pure, Except.pure, Except.ok.injEq] at hc
      exact Or.inl hc.symm

def consumeFunction (P : Program) (l : Layout) (L : Raw.ArrLayout) (f : Nat) (fd : Cfg.Fun)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (natCells : Bool := false) : Except String Cfg.Fun := do
  let blocks ← fd.blocks.mapM fun b => do
    let body ← b.body.mapM fun i => consume P l L f i uniqSets allowReuse natCells
    pure { b with body }
  return { fd with blocks }

def consumeAll (P : Program) (L : Raw.ArrLayout)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (natCells : Bool := false) : Except String (List (Nat × Cfg.Fun)) :=
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  (List.range P.base.size).mapM fun f => do
    let some fd := P.base.fun? f | throw "missing admitted source function"
    let lowered ← consumeFunction P l L f fd uniqSets allowReuse natCells
    pure (f, lowered)

/-- Runtime wrapper list (`incWrapper`, `decWrapper`, `allocWrapper 0..k-1`). -/
def wrappers (l : Layout) : List Lir.Func :=
  [incrementWrapper l.incProc, decrementWrapper l.decProc] ++
    l.ctors.zipIdx.map (fun (c, i) => allocationWrapper (l.allocProc i) c.arity)

/-- Core RC runtime procedures using unified `Gen.decArr` at `l.decProc`. -/
def procedures (l : Layout) : List Lir.Func :=
  [Rt.Rc.Procs.inc, Rt.Rc.Gen.decArr] ++
    l.ctors.map (fun c => Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag))

/-- The count-free push (lane D, D3): `Ops.pushUniq` for the four packed widths
(`arrBase l + 118..121`, `opsPushUniqId`), then their wrappers (`+122..125`, `pushUniqWrapId`), in
`packedKindIndex` order. -/
def arrPushUniqProcs (l : Layout) : List Lir.Func :=
  [ Ops.pushUniq (packedOpsFns l .w8) (.packed .w8),
    Ops.pushUniq (packedOpsFns l .w32) (.packed .w32),
    Ops.pushUniq (packedOpsFns l .w64) (.packed .w64),
    Ops.pushUniq (packedOpsFns l .w16) (.packed .w16),
    wrapPushUniqRawK ((staticFns l).forKind (.packed .w8)) (.packed .w8) (opsPushUniqId l .w8),
    wrapPushUniqRawK ((staticFns l).forKind (.packed .w32)) (.packed .w32) (opsPushUniqId l .w32),
    wrapPushUniqRawK ((staticFns l).forKind (.packed .w64)) (.packed .w64) (opsPushUniqId l .w64),
    wrapPushUniqRawK ((staticFns l).forKind (.packed .w16)) (.packed .w16) (opsPushUniqId l .w16) ]

/-- Static-kind array runtime procedures:
15 boxed `Ops` (`+0..14`) + 12 boxed wrappers (`+15..26`) + 40 packed `Ops` (`+27..66`) +
40 static packed raw-ABI wrappers (`+67..106`) + 10 Pillar 3 static uniqueness wrappers (`+107..116`)
+ the static drop `Rt.Rc.Gen.freeLeaf` (`+117`, `freeLeafId`)
+ the count-free push: 4 `Ops.pushUniq` (`+118..121`) and 4 `wrapPushUniqRawK` (`+122..125`)
+ the `Nat` representation wrappers over the `.packed .w64` table: `wrapToLimbs` (`+126`,
`toLimbsId`) and `wrapOfLimbs` (`+127`, `ofLimbsId`). -/
def arrayProcs (l : Layout) (ll : ListLayout := {}) : List Lir.Func :=
  arrBaseProcs (opsFns l) (arrBase l + 13) ll ++
  arrWrapperFuncs (wrapperFns l) ll ++
  arrPackedProcs (staticFns l) ll ++
  (ArrayUniq.arrUniqProcs l.decProc (staticFns l) ++ [Rt.Rc.Gen.freeLeaf] ++ arrPushUniqProcs l ++
    [wrapToLimbs ((staticFns l).forKind (.packed .w64)),
      wrapOfLimbs ((staticFns l).forKind (.packed .w64))])

/-- Constructor `reset`/`reuse` runtime procedures appended after `arrayProcs l ll` inside
`ArrayNative.rawProgram` (`[isUnique] ++ resetWrappers ++ resetUWrappers ++ reuseWrappers ++
reuseUWrappers`), calling unified `l.decProc` (`Gen.decArr`), `l.incProc`, and `l.allocProc`. -/
def arrReuseProcs (l : Layout) : List Lir.Func :=
  let resetWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay (lay.cls?.getD 0)
  let resetUWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkResetUWrapper l.decProc lay (lay.cls?.getD 0)
  let reuseWrappers := l.ctors.zipIdx.map fun (c, i) =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkReuseWrapper (l.allocProc i) lay (lay.cls?.getD 0)
  let reuseUWrappers := l.ctors.map fun c =>
    let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
    mkReuseUWrapper lay (lay.cls?.getD 0)
  [Rt.Rc.Gen.isUnique] ++ resetWrappers ++ resetUWrappers ++ reuseWrappers ++ reuseUWrappers

theorem arrReuseProcs_length (l : Layout) :
    (arrReuseProcs l).length = 1 + 4 * l.ctors.length := by
  simp only [arrReuseProcs, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_zipIdx]
  omega

/-- Unsplit lowered `Lir.Program` for the certified RC array route. -/
def rawProgram (l : Layout) (funcs : List Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    Lir.Program :=
  { funcs := (funcs ++ wrappers l ++ procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
      arrayProcs l ll ++ arrReuseProcs l).toArray
    main }

/-- Check that the pinned `List` constructors (`known.listNil` / `known.listCons`) resolve to
a 0-arity `nil` constructor and a 2-object-field shared `cons` constructor whose tags match `ll`
and which do not collide with `.arr` or `Nat` keys. -/
def listLayoutMatches (ctors : List Lam.CtorInfo) (known : Lam.Known) (ll : ListLayout) : Bool :=
  match Fir.listCtors ctors known with
  | some (nilC, consC) =>
    nilC.key != .arr && consC.key != .arr &&
    nilC.nobj == 0 && nilC.nscalar == 0 && nilC.tag == ll.nilTag &&
    consC.nobj == 2 && consC.nscalar == 0 && consC.tag == ll.consTag &&
    consC.fieldKinds == [.shared, .shared] &&
    known.natZero != some nilC.key && known.natSucc != some nilC.key &&
    known.natZero != some consC.key && known.natSucc != some consC.key
  | none => false

/-- Verified `ArrLayout` chosen for `F` (deterministic: `Raw.inferArr F`, falling back to
`Raw.trivialArrLayout F` if `Raw.arrLayoutOk` declines). -/
def verifiedArrLayout (F : Fir.Program) : Raw.ArrLayout :=
  let L := Raw.inferArr F
  if Raw.arrLayoutOk F L then L else Raw.trivialArrLayout F

/-- `Raw.inferArr` for the big-`Nat` cells layout: the certificate of `Fir.ShapeInfer.runCells`,
whose arrays built from lists of naturals that may be cells, and whose arrays listed by `toList`
with 64-bit elements that may be `2^63` or more, are boxed; `Raw.inferArr F` when that layout
fails `Raw.arrLayoutOk`. -/
def inferArrCells (F : Fir.Program) : Raw.ArrLayout :=
  let (sc, ok) := Fir.ShapeInfer.runCells F
  let cand := Raw.demote F (Raw.layoutOfCert F sc)
  if ok && Raw.arrLayoutOk F cand then cand else Raw.inferArr F

/-- `verifiedArrLayout` for the big-`Nat` cells layout, from `inferArrCells`. -/
def verifiedArrLayoutCells (F : Fir.Program) : Raw.ArrLayout :=
  let L := inferArrCells F
  if Raw.arrLayoutOk F L then L else Raw.trivialArrLayout F

/-- `inferArrCells` parameterized by per-export parameter shapes `expParams` and shape-inference
seeds `(rootParams, seedDynDatas)` (for packed `StreamShell` `ByteArray` and multi-root packed
export boundaries). -/
def inferArrCellsWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (F : Fir.Program) : Raw.ArrLayout :=
  let (sc, ok) := Fir.ShapeInfer.runCellsWith F rootParams seedDynDatas
  let cand := Raw.demote F (Raw.layoutOfCert F sc)
  if ok && Raw.arrLayoutOkWith expParams F cand then cand else Raw.trivialArrLayout F

/-- Build a verified `ArrLayout` directly from a pre-computed `(sc, ok)` pair (avoiding
re-running `Fir.ShapeInfer.runCellsWith` when the caller already computed it). -/
def verifiedArrLayoutCellsFromCert (expParams : Raw.ExportParamShapes)
    (F : Fir.Program) (sc : Fir.Shape.ShapeCert) (ok : Bool) : Raw.ArrLayout :=
  let cand := Raw.demote F (Raw.layoutOfCert F sc)
  if ok && Raw.arrLayoutOkWith expParams F cand then cand else Raw.trivialArrLayout F

/-- `verifiedArrLayoutCells` parameterized by `expParams` and `(rootParams, seedDynDatas)`. -/
def verifiedArrLayoutCellsWith (expParams : Raw.ExportParamShapes)
    (rootParams : Src.NatMap (List Shape.Shape))
    (seedDynDatas : List Fir.ShapeInfer.DynData := [])
    (F : Fir.Program) : Raw.ArrLayout :=
  let L := inferArrCellsWith expParams rootParams seedDynDatas F
  if Raw.arrLayoutOkWith expParams F L then L else Raw.trivialArrLayout F

/-! ## `toList` of packed 64-bit arrays under cells

The packed `toList` procedure tags each element `w` as the immediate `2w + 1` and stops on an
element from `2^63` on. Under the cells layout a `toList` may therefore read a `.packed .w64`
array only when its certified element shape is below `2^63`; any other array it reads is boxed,
whose elements are the naturals themselves, or of a narrower packed width, whose elements always
fit an immediate. -/

/-- Whether `toList` of the operand `a` of `f` under `L` reads no packed 64-bit element from
`2^63` on: the operand's kind is not `.packed .w64`, or its certified element shape is below
`2^63`. -/
def toListOk (L : Raw.ArrLayout) (f : Fir.FunId) (a : Fir.Arg) : Bool :=
  L.argArrKind f a != .packed .w64 ||
    match Fir.Shape.argShape (L.cert.fn f) a with
    | .arr e _ => e.le (.natLt (2 ^ 63))
    | _ => false

/-- Whether a right-hand side passes the packed-`toList` check: a `toList` passes `toListOk` on
its operand; every other right-hand side passes. -/
def toListRhsOk (L : Raw.ArrLayout) (f : Fir.FunId) : Fir.Rhs → Bool
  | .prim (.arr .toList) (a :: _) => toListOk L f a
  | _ => true

mutual
/-- The first `toList` binding of a body of `f` whose operand fails `toListOk`. -/
def packedToListRefusedCode (L : Raw.ArrLayout) (f : Fir.FunId) : Fir.Code → Option Fir.Var
  | .bind x rhs k => if toListRhsOk L f rhs then packedToListRefusedCode L f k else some x
  | .jp _ _ _ b k => (packedToListRefusedCode L f b).orElse fun _ => packedToListRefusedCode L f k
  | .case _ alts d =>
    (packedToListRefusedAlts L f alts).orElse fun _ => packedToListRefusedOpt L f d
  | .jmp .. | .ret _ | .tcall .. | .trap => none
def packedToListRefusedAlts (L : Raw.ArrLayout) (f : Fir.FunId) : List Fir.Alt → Option Fir.Var
  | [] => none
  | .mk _ b :: rest =>
    (packedToListRefusedCode L f b).orElse fun _ => packedToListRefusedAlts L f rest
def packedToListRefusedOpt (L : Raw.ArrLayout) (f : Fir.FunId) : Option Fir.Code → Option Fir.Var
  | none => none
  | some c => packedToListRefusedCode L f c
end

/-- **The packed-`toList` check**: the first function of `F` and `toList` binding in it whose
operand fails `toListOk` under `L`. -/
def packedToListRefusal (F : Fir.Program) (L : Raw.ArrLayout) : Option (Fir.FunId × Fir.Var) :=
  F.funs.toList.findSome? fun (f, fd) => (packedToListRefusedCode L f fd.body).map (f, ·)

/-! ## Compiled fast paths for `consumeAll` and `verifiedArrLayoutCells` -/

/-- `consume` with `O(1)` array lookup into `ctorsArr = l.ctors.toArray`. -/
private def consumeWithArr (P : Program) (l : Layout) (ctorsArr : Array Lam.CtorInfo)
    (L : Raw.ArrLayout) (f : Nat) (i : Instr)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (natCells : Bool := false) : Except String Instr := do
  if reserved P.base.size i then
    match decode P.base.size i with
    | some (dummy, .inc x 1) =>
      if (L.varWidth f x).isSome || isImmShape P L.cert ((L.cert.fn f).var x) then
        return .bind dummy (.fir (.arg (.lit (.nat 0))))
      else
        return i
    | some (dummy, .dec x) =>
      if (L.varWidth f x).isSome || isImmShape P L.cert ((L.cert.fn f).var x) then
        return .bind dummy (.fir (.arg (.lit (.nat 0))))
      else if staticDrop L uniqSets f x then
        return .bind dummy (.fir (.call (freeLeafId l) [.var x]))
      else
        return i
    | _ => throw "certified RC array lowering accepts only well-formed inc1/dec markers"
  if isReuseOp P.base.size i then
    unless allowReuse do
      throw "certified RC array lowering does not admit reset/reuse markers"
    match decodeReset P.base.size i, decodeReuse P.base.size i with
    | some (slotReg, x, ci, mask, uniq), none =>
      let some c := ctorsArr[ci]? | throw "reset references unknown constructor index"
      if c.key == .arr then throw "reserved array constructor key cannot be reset"
      if c.tag > Rt.maxTag then throw "reset constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reset constructor exceeds scanned fields"
      if (L.varWidth f slotReg).isSome || (L.varWidth f x).isSome then
        throw "reset requires tagged slot and cell registers"
      if natCells then
        if ((L.cert.fn f).var slotReg).le (.natLt (2 ^ 63)) then
          throw "reset requires non-immediate slot register"
      let callee := if uniq then arrResetUWrapper l ci else arrResetWrapper l ci
      return .bind slotReg (.fir (.call callee [.var x, .lit (.nat mask)]))
    | none, some (dst, slotReg, ci, uniq, args) =>
      let some c := ctorsArr[ci]? | throw "reuse references unknown constructor index"
      if c.key == .arr then throw "reserved array constructor key cannot be reused"
      if args.length != c.arity then throw "reuse argument count mismatch"
      if c.tag > Rt.maxTag then throw "reuse constructor tag exceeds physical header"
      if c.arity > Rt.maxFields then throw "reuse constructor exceeds scanned fields"
      if args.contains (.var dst) || dst == slotReg then
        throw "reuse overwrites an input register"
      if (L.varWidth f dst).isSome || (L.varWidth f slotReg).isSome then
        throw "reuse requires tagged destination and slot registers"
      let callee := if uniq then arrReuseUWrapper l ci else arrReuseWrapper l ci
      return .bind dst (.fir (.call callee (.var slotReg :: args)))
    | _, _ => throw "certified RC array lowering accepts only well-formed reset/reuse markers"
  if isEnsureUniqOp P.base.size i then
    match decodeEnsureUniq P.base.size i with
    | some (dst, src) =>
      unless ArrayUniq.isArrVar L f src && L.arrKind f dst == L.arrKind f src do
        throw "certified RC array lowering requires static array shape on ensureUnique"
      let k := L.arrKind f src
      return .bind dst (.fir (.call (ArrayUniq.ensureUniqId l k) [.var src]))
    | none => throw "certified RC array lowering accepts only well-formed ensureUnique markers"
  match i with
  | .bind x (.alloc c args kind) =>
    unless kind == .shared && c.fieldKinds.length == c.nobj &&
        c.fieldKinds.all (· == .shared) && args.length == c.arity &&
        Fir.CtorInfo.ofKey P.base.ctors c.key == some c do
      throw "allocation is not a table-bound shared constructor"
    if c.key == .arr then throw "reserved array constructor key cannot be allocated directly"
    if c.tag > Rt.maxTag then throw "constructor tag exceeds physical header"
    if P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key then
      throw "Nat constructor allocation is not admitted"
    if c.fieldless then return i
    if args.contains (.var x) then throw "allocation overwrites an input field"
    if c.arity > Rt.maxFields then throw "constructor exceeds the counted heap's scanned fields"
    let some index := ctorIndex l c.key | throw "missing allocation wrapper"
    return .bind x (.fir (.call (l.allocWrapper index) args))
  | .bind x (.fir (.prim (.arr op) args)) =>
    let k := arrOpKind L f x op args natCells
    let some callee :=
      if op == .set && uniqSets.isUniqSet f x then some (ArrayUniq.setUniqId l k)
      else if op == .push && staticPush L uniqSets f x args then pushUniqId l k
      else arrStaticOpId l k op natCells |
      throw s!"array primitive '{op.name}' is not supported on the certified RC array route"
    unless args.length == op.arity do
      throw s!"array primitive '{op.name}' arity mismatch"
    return .bind x (.fir (.call callee args))
  | _ => return i

private theorem consumeWithArr_eq (P : Program) (l : Layout) (L : Raw.ArrLayout) (f : Nat)
    (i : Instr) (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    consumeWithArr P l l.ctors.toArray L f i uniqSets allowReuse natCells =
      consume P l L f i uniqSets allowReuse natCells := by
  unfold consumeWithArr consume
  simp only [List.getElem?_toArray]

private def consumeFunctionWithArr (P : Program) (l : Layout) (ctorsArr : Array Lam.CtorInfo)
    (L : Raw.ArrLayout) (f : Nat) (fd : Cfg.Fun)
    (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) : Except String Cfg.Fun := do
  let blocks ← fd.blocks.mapM fun b => do
    let body ← b.body.mapM fun i =>
      consumeWithArr P l ctorsArr L f i uniqSets allowReuse natCells
    pure { b with body }
  return { fd with blocks }

private theorem consumeFunctionWithArr_eq (P : Program) (l : Layout) (L : Raw.ArrLayout) (f : Nat)
    (fd : Cfg.Fun) (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    consumeFunctionWithArr P l l.ctors.toArray L f fd uniqSets allowReuse natCells =
      consumeFunction P l L f fd uniqSets allowReuse natCells := by
  unfold consumeFunctionWithArr consumeFunction
  simp only [consumeWithArr_eq]

private def consumeSliceGo (P : Program) (l : Layout) (ctorsArr : Array Lam.CtorInfo)
    (L : Raw.ArrLayout) (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    Nat → Nat → Except String (List (Nat × Cfg.Fun))
  | 0, _ => pure []
  | rem + 1, f => do
    let some fd := P.base.fun? f | throw "missing admitted source function"
    let lowered ← consumeFunctionWithArr P l ctorsArr L f fd uniqSets allowReuse natCells
    let rest ← consumeSliceGo P l ctorsArr L uniqSets allowReuse natCells rem (f + 1)
    pure ((f, lowered) :: rest)

private theorem consumeSliceGo_eq_mapM (P : Program) (l : Layout) (L : Raw.ArrLayout)
    (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    ∀ (rem lo : Nat),
      consumeSliceGo P l l.ctors.toArray L uniqSets allowReuse natCells rem lo =
        (List.range' lo rem 1).mapM fun f => do
          let some fd := P.base.fun? f | throw "missing admitted source function"
          let lowered ← consumeFunction P l L f fd uniqSets allowReuse natCells
          pure (f, lowered)
  | 0, _ => rfl
  | rem + 1, lo => by
    simp only [consumeSliceGo, List.range', List.mapM_cons, consumeFunctionWithArr_eq,
      consumeSliceGo_eq_mapM P l L uniqSets allowReuse natCells rem (lo + 1)]
    cases P.base.fun? lo with
    | none => rfl
    | some fd =>
      simp only [bind, Except.bind]
      cases consumeFunction P l L lo fd uniqSets allowReuse natCells with
      | error _ => rfl
      | ok lowered => rfl

private theorem list_mapM_except_append {α β ε : Type} (g : α → Except ε β) :
    ∀ (xs ys : List α),
      (xs ++ ys).mapM g = (do let a ← xs.mapM g; let b ← ys.mapM g; pure (a ++ b))
  | [], ys => by
    simp only [List.nil_append, List.mapM_nil, bind, Except.bind, pure, Except.pure]
    cases ys.mapM g <;> rfl
  | x :: xs, ys => by
    simp only [List.cons_append, List.mapM_cons, list_mapM_except_append g xs ys]
    cases g x with
    | error _ => rfl
    | ok y =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases xs.mapM g with
      | error _ => rfl
      | ok a =>
        cases ys.mapM g with
        | error _ => rfl
        | ok b => rfl

private def isConsumeSpan : List (Nat × Nat) → Nat → Nat → Prop
  | [], lo, hi => lo = hi
  | (a, b) :: rest, lo, hi => lo = a ∧ a ≤ b ∧ isConsumeSpan rest b hi

private theorem isConsumeSpan_le : ∀ {spans : List (Nat × Nat)} {lo hi : Nat},
    isConsumeSpan spans lo hi → lo ≤ hi
  | [], _, _, h => by cases h; exact Nat.le_refl _
  | (_, _) :: _, _, _, ⟨rfl, hab, hrest⟩ => Nat.le_trans hab (isConsumeSpan_le hrest)

private theorem isConsumeSpan_append {xs ys : List (Nat × Nat)} {a b c : Nat}
    (hx : isConsumeSpan xs a b) (hy : isConsumeSpan ys b c) :
    isConsumeSpan (xs ++ ys) a c := by
  induction xs generalizing a with
  | nil => cases hx; exact hy
  | cons p rest ih =>
    rcases p with ⟨l, r⟩
    rcases hx with ⟨rfl, hlr, hrest⟩
    exact ⟨rfl, hlr, ih hrest⟩

private def consumeChunksFuel (step : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, rem, lo, acc => (if rem > 0 then (lo, lo + rem) :: acc else acc).reverse
  | _ + 1, 0, _, acc => acc.reverse
  | fuel + 1, rem + 1, lo, acc =>
    let take := min (rem + 1) (max step 1)
    consumeChunksFuel step fuel (rem + 1 - take) (lo + take) ((lo, lo + take) :: acc)

private theorem consumeChunksFuel_partition (step : Nat) :
    ∀ (fuel rem lo : Nat) (acc : List (Nat × Nat)),
      isConsumeSpan acc.reverse 0 lo →
      isConsumeSpan (consumeChunksFuel step fuel rem lo acc) 0 (lo + rem) := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem lo acc hacc
    simp only [consumeChunksFuel]
    split
    · rename_i hpos
      rw [List.reverse_cons]
      exact isConsumeSpan_append hacc ⟨rfl, by omega, rfl⟩
    · rename_i h0
      have hr : rem = 0 := by omega
      subst hr
      simpa using hacc
  | succ fuel ih =>
    intro rem lo acc hacc
    cases rem with
    | zero => simpa [consumeChunksFuel] using hacc
    | succ rem =>
      simp only [consumeChunksFuel]
      let take := min (rem + 1) (max step 1)
      have hle : take ≤ rem + 1 := Nat.min_le_left _ _
      have hacc' : isConsumeSpan (((lo, lo + take) :: acc).reverse) 0 (lo + take) := by
        rw [List.reverse_cons]
        exact isConsumeSpan_append hacc ⟨rfl, by omega, rfl⟩
      have h := ih (rem + 1 - take) (lo + take) ((lo, lo + take) :: acc) hacc'
      rw [show lo + take + (rem + 1 - take) = lo + (rem + 1) by omega] at h
      exact h

private def joinConsumeTasks :
    List (Task (Except String (List (Nat × Cfg.Fun)))) → Except String (List (Nat × Cfg.Fun))
  | [] => pure []
  | t :: rest => do
    let xs ← t.get
    let ys ← joinConsumeTasks rest
    pure (xs ++ ys)

private theorem joinConsumeTasks_eq (P : Program) (l : Layout) (L : Raw.ArrLayout)
    (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    ∀ (spans : List (Nat × Nat)) (lo hi : Nat),
      isConsumeSpan spans lo hi →
      joinConsumeTasks (spans.map fun (a, b) =>
        Task.spawn fun _ =>
          consumeSliceGo P l l.ctors.toArray L uniqSets allowReuse natCells (b - a) a) =
        ((List.range' lo (hi - lo) 1).mapM fun f => do
          let some fd := P.base.fun? f | throw "missing admitted source function"
          let lowered ← consumeFunction P l L f fd uniqSets allowReuse natCells
          pure (f, lowered)) := by
  intro spans
  induction spans with
  | nil =>
    intro lo hi hpart
    cases hpart
    simp [joinConsumeTasks]
  | cons s rest ih =>
    intro lo hi hpart
    rcases s with ⟨a, b⟩
    rcases hpart with ⟨rfl, hab, hrest⟩
    have hble : b ≤ hi := isConsumeSpan_le hrest
    simp only [List.map_cons, joinConsumeTasks]
    have hget : (Task.spawn fun _ =>
        consumeSliceGo P l l.ctors.toArray L uniqSets allowReuse natCells (b - lo) lo).get =
      consumeSliceGo P l l.ctors.toArray L uniqSets allowReuse natCells (b - lo) lo := rfl
    rw [hget, consumeSliceGo_eq_mapM, ih b hi hrest, ← list_mapM_except_append]
    have hcat : List.range' lo (b - lo) 1 ++ List.range' b (hi - b) 1 = List.range' lo (hi - lo) 1 := by
      have h := List.range'_append (s := lo) (m := b - lo) (n := hi - b) (step := 1)
      simpa [show lo + (b - lo) = b by omega, show (b - lo) + (hi - b) = hi - lo by omega] using h
    rw [hcat]

/-- Parallel compiled fast path for `consumeAll`: uses `O(1)` constructor array lookup and
distributes source functions across CPU cores via `Task.spawn`. -/
def consumeAllFast (P : Program) (L : Raw.ArrLayout)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (natCells : Bool := false) : Except String (List (Nat × Cfg.Fun)) :=
  let l : Layout := ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
  let ctorsArr := l.ctors.toArray
  if P.base.size < 4 then
    consumeSliceGo P l ctorsArr L uniqSets allowReuse natCells P.base.size 0
  else
    let step := max 1 ((P.base.size + 31) / 32)
    let spans := consumeChunksFuel step 64 P.base.size 0 []
    let tasks := spans.map fun (a, b) =>
      Task.spawn fun _ =>
        consumeSliceGo P l ctorsArr L uniqSets allowReuse natCells (b - a) a
    joinConsumeTasks tasks

theorem consumeAll_eq_fast_apply (P : Program) (L : Raw.ArrLayout)
    (uniqSets : ArrayUniq.ProgramUniqSets) (allowReuse natCells : Bool) :
    consumeAll P L uniqSets allowReuse natCells = consumeAllFast P L uniqSets allowReuse natCells := by
  unfold consumeAll consumeAllFast
  dsimp only
  have hrange : List.range P.base.size = List.range' 0 P.base.size 1 := by
    rw [List.range_eq_range']
  split
  · rw [consumeSliceGo_eq_mapM, hrange]
  · have hpart := consumeChunksFuel_partition (max 1 ((P.base.size + 31) / 32)) 64 P.base.size 0 [] rfl
    simp only [Nat.zero_add] at hpart
    have hjoin := joinConsumeTasks_eq P
      ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩ L uniqSets allowReuse natCells
      (consumeChunksFuel (max 1 ((P.base.size + 31) / 32)) 64 P.base.size 0 []) 0 P.base.size hpart
    simp only [Nat.sub_zero] at hjoin
    rw [hjoin, hrange]

@[csimp] theorem consumeAll_eq_fast : @consumeAll = @consumeAllFast := by
  funext P L uniqSets allowReuse natCells
  exact consumeAll_eq_fast_apply P L uniqSets allowReuse natCells

/-- Returns `(verifiedArrLayout F, Raw.arrLayoutOk F (verifiedArrLayout F))` while evaluating
`Raw.arrLayoutOk` at most once on the happy path. -/
def verifiedArrLayoutChecked (F : Fir.Program) : Raw.ArrLayout × Bool :=
  let L := Raw.inferArr F
  if Raw.arrLayoutOk F L then (L, true)
  else
    let T := Raw.trivialArrLayout F
    (T, Raw.arrLayoutOk F T)

theorem verifiedArrLayoutChecked_fst (F : Fir.Program) :
    (verifiedArrLayoutChecked F).1 = verifiedArrLayout F := by
  unfold verifiedArrLayoutChecked verifiedArrLayout
  dsimp only
  generalize Raw.inferArr F = L
  generalize Raw.trivialArrLayout F = T
  cases Raw.arrLayoutOk F L <;> rfl

theorem verifiedArrLayoutChecked_snd (F : Fir.Program) :
    (verifiedArrLayoutChecked F).2 = Raw.arrLayoutOk F (verifiedArrLayout F) := by
  unfold verifiedArrLayoutChecked verifiedArrLayout
  dsimp only
  generalize Raw.inferArr F = L
  generalize Raw.trivialArrLayout F = T
  cases h : Raw.arrLayoutOk F L <;> simp [h]

/-- Returns `(verifiedArrLayoutCells F, Raw.arrLayoutOk F (verifiedArrLayoutCells F))` while
evaluating `Raw.arrLayoutOk` at most once on the happy path (saving 2 redundant full-program
checks in `ArrayInline.lowerNative`). -/
def verifiedArrLayoutCellsChecked (F : Fir.Program) : Raw.ArrLayout × Bool :=
  let (sc, ok) := Fir.ShapeInfer.runCells F
  let cand := Raw.demote F (Raw.layoutOfCert F sc)
  if ok && Raw.arrLayoutOk F cand then (cand, true)
  else
    let L := Raw.inferArr F
    if Raw.arrLayoutOk F L then (L, true)
    else
      let T := Raw.trivialArrLayout F
      (T, Raw.arrLayoutOk F T)

theorem verifiedArrLayoutCellsChecked_fst (F : Fir.Program) :
    (verifiedArrLayoutCellsChecked F).1 = verifiedArrLayoutCells F := by
  unfold verifiedArrLayoutCellsChecked verifiedArrLayoutCells inferArrCells
  dsimp only
  generalize Fir.ShapeInfer.runCells F = r
  rcases r with ⟨sc, ok⟩
  dsimp only
  generalize Raw.demote F (Raw.layoutOfCert F sc) = cand
  generalize Raw.inferArr F = L
  generalize Raw.trivialArrLayout F = T
  cases hok : Raw.arrLayoutOk F cand <;> cases ok
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases Raw.arrLayoutOk F L <;> rfl
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases Raw.arrLayoutOk F L <;> rfl
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases Raw.arrLayoutOk F L <;> rfl
  · simp only [Bool.and_self, ↓reduceIte, hok]

theorem verifiedArrLayoutCellsChecked_snd (F : Fir.Program) :
    (verifiedArrLayoutCellsChecked F).2 = Raw.arrLayoutOk F (verifiedArrLayoutCells F) := by
  unfold verifiedArrLayoutCellsChecked verifiedArrLayoutCells inferArrCells
  dsimp only
  generalize Fir.ShapeInfer.runCells F = r
  rcases r with ⟨sc, ok⟩
  dsimp only
  generalize Raw.demote F (Raw.layoutOfCert F sc) = cand
  generalize Raw.inferArr F = L
  generalize Raw.trivialArrLayout F = T
  cases hok : Raw.arrLayoutOk F cand <;> cases ok
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases h2 : Raw.arrLayoutOk F L <;> simp [h2]
  · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases h2 : Raw.arrLayoutOk F L <;> simp [h2]
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases h2 : Raw.arrLayoutOk F L <;> simp [h2]
  · simp only [Bool.and_self, ↓reduceIte, hok]

/-- Fast compiled twin of `verifiedArrLayoutCells`: skips the redundant second `Raw.arrLayoutOk`
check when `inferArrCells` already validated its candidate. -/
def verifiedArrLayoutCellsFast (F : Fir.Program) : Raw.ArrLayout :=
  (verifiedArrLayoutCellsChecked F).1

@[csimp] theorem verifiedArrLayoutCells_eq_fast :
    @verifiedArrLayoutCells = @verifiedArrLayoutCellsFast := by
  funext F
  exact (verifiedArrLayoutCellsChecked_fst F).symm

end IxCC.Cfg.Rc.ArrayNative
