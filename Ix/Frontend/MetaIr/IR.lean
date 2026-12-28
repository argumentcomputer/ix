/-
  Ix.Frontend.MetaIr.IR: Pure, Total, RC-Free Lean 4.37 `.ir` AST & Flat Opcode Lowering.

  Defines:
  - Total structural `IrName`, Lean 4.37 `IrType`, `IrArg`, `IrCtorInfo`, `IrLitVal`,
    `IrParam`, `IrExpr`, `IrBody` / `IrAlt` / `IrAlts`, and `IrDecl` (incl. `sorryDep?`).
  - Pure RC-stripping pass (`stripRcDecl` / `stripRcBody`) that eliminates `inc`/`dec`/`del`
    and normalizes `reset`/`reuse` to pure constructor allocation.
  - First-order flat defunctionalized opcode encoding (`IrOp`, `IrCaseTable`, `IrFnProg`,
    `IrProg`) with resolved join-point PCs, direct constructor-tag dispatch tables, and
    pre-resolved function indices.

  Zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`, 100% first-order.
-/
module

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.MetaIr

/-! ## Section 1: Pure Total `IrName` & Byte-Level Canonical Ordering -/

/-- Canonical UTF-8 byte comparison of two `String`s using structural `Nat` recursion
    (zero `WellFounded.fix`). -/
def utf8BytesCmpAux (xa xb : ByteArray) : Nat → Nat → Ordering
  | 0, _ => compare xa.size xb.size
  | rem + 1, i =>
    if h1 : i < xa.size then
      if h2 : i < xb.size then
        let ba := xa.data[i]'h1
        let bb := xb.data[i]'h2
        if ba < bb then .lt
        else if bb < ba then .gt
        else utf8BytesCmpAux xa xb rem (i + 1)
      else .gt
    else if i < xb.size then .lt
    else .eq

def utf8BytesCmp (a b : String) : Ordering :=
  let xa := a.toUTF8
  let xb := b.toUTF8
  utf8BytesCmpAux xa xb (min xa.size xb.size) 0

/-- Total hierarchical Lean name (no `partial`, no cached hash impurity). -/
inductive IrName where
  | anonymous
  | str (parent : IrName) (s : String)
  | num (parent : IrName) (n : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IrName

def mkStr (parent : IrName) (s : String) : IrName := .str parent s
def mkNum (parent : IrName) (n : Nat) : IrName := .num parent n

/-- Build an `IrName` from a dotted string (e.g. `"Nat.add"` → `.str (.str .anonymous "Nat") "add"`). -/
def ofList (parts : List String) (acc : IrName := .anonymous) : IrName :=
  match parts with
  | [] => acc
  | p :: rest => ofList rest (.str acc p)

def ofString (s : String) : IrName :=
  if s.isEmpty then .anonymous
  else ofList (s.splitOn ".") .anonymous

/-- Structurally recursive dot-separated rendering (zero `partial`). -/
def toString : IrName → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s => toString p ++ "." ++ s
  | .num .anonymous n => Nat.repr n
  | .num p n => toString p ++ "." ++ Nat.repr n

instance : ToString IrName where
  toString := IrName.toString

/-- Canonical deterministic total order on `IrName`. -/
def cmp : IrName → IrName → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .str p1 s1, .str p2 s2 =>
    match cmp p1 p2 with
    | .eq => utf8BytesCmp s1 s2
    | o => o
  | .str _ _, .num _ _ => .lt
  | .num _ _, .str _ _ => .gt
  | .num p1 n1, .num p2 n2 =>
    match cmp p1 p2 with
    | .eq => compare n1 n2
    | o => o

def lt (a b : IrName) : Bool :=
  match cmp a b with
  | .lt => true
  | _ => false

theorem utf8BytesCmpAux_refl (x : ByteArray) :
    ∀ (rem i : Nat), rem + i = x.size → utf8BytesCmpAux x x rem i = .eq := by
  intro rem
  induction rem with
  | zero =>
    intro i _
    simp [utf8BytesCmpAux]
  | succ r ih =>
    intro i hi
    have hlt : i < x.size := by omega
    have hnot : ¬ (x.data[i]'hlt < x.data[i]'hlt) := Nat.lt_irrefl _
    simp only [utf8BytesCmpAux, hlt, dite_true, hnot, ite_false]
    exact ih (i + 1) (by omega)

theorem utf8BytesCmp_refl (s : String) : utf8BytesCmp s s = .eq := by
  unfold utf8BytesCmp
  simpa using utf8BytesCmpAux_refl s.toUTF8 s.toUTF8.size 0 (by omega)

theorem cmp_refl (n : IrName) : cmp n n = .eq := by
  induction n with
  | anonymous => rfl
  | str p s ih => simp [cmp, ih, utf8BytesCmp_refl]
  | num p k ih => simp [cmp, ih]

end IrName

/-! ## Section 2: Lean 4.37 IR AST (`IrType`, `IrArg`, `IrCtorInfo`, `IrExpr`, `IrBody`, `IrDecl`) -/

/-- Exact 14 runtime storage classes of Lean 4.37 `Lean.IR.IRType`. -/
inductive IrType where
  | float
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | erased
  | object
  | tobject
  | float32
  | struct
  | union
  | tagged
  | void
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IrType

def toU8 : IrType → UInt8
  | .float   => 0
  | .uint8   => 1
  | .uint16  => 2
  | .uint32  => 3
  | .uint64  => 4
  | .usize   => 5
  | .erased  => 6
  | .object  => 7
  | .tobject => 8
  | .float32 => 9
  | .struct  => 10
  | .union   => 11
  | .tagged  => 12
  | .void    => 13

def ofU8? : UInt8 → Option IrType
  | 0  => some .float
  | 1  => some .uint8
  | 2  => some .uint16
  | 3  => some .uint32
  | 4  => some .uint64
  | 5  => some .usize
  | 6  => some .erased
  | 7  => some .object
  | 8  => some .tobject
  | 9  => some .float32
  | 10 => some .struct
  | 11 => some .union
  | 12 => some .tagged
  | 13 => some .void
  | _  => none

def isObj : IrType → Bool
  | .object | .tobject | .tagged | .struct | .union => true
  | _ => false

/-- Width in bytes for unboxed scalar reads/writes (`sproj`/`sset`). -/
def scalarByteWidth : IrType → Nat
  | .uint8   => 1
  | .uint16  => 2
  | .uint32  => 4
  | .float32 => 4
  | .uint64  => 8
  | .usize   => 8
  | .float   => 8
  | _        => 8

theorem ofU8?_toU8 (t : IrType) : ofU8? (toU8 t) = some t := by
  cases t <;> rfl

end IrType

/-- Argument to an IR expression, call, or jump. -/
inductive IrArg where
  | var (id : Nat)
  | erased
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Constructor memory-layout descriptor matching Lean 4.37 `Lean.IR.CtorInfo`. -/
structure IrCtorInfo where
  name  : IrName := .anonymous
  cidx  : Nat    := 0
  size  : Nat    := 0  -- object fields
  usize : Nat    := 0  -- unboxed USize fields
  ssize : Nat    := 0  -- scalar byte count
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IrCtorInfo

/-- Total scalar buffer size in bytes (`8 * usize + ssize`) on 64-bit Lean target. -/
@[inline] def totalScalarBytes (info : IrCtorInfo) : Nat :=
  8 * info.usize + info.ssize

/-- True if this constructor has zero object fields and zero scalar bytes (enum / scalar tag). -/
@[inline] def isScalarCtor (info : IrCtorInfo) : Bool :=
  info.size == 0 && info.usize == 0 && info.ssize == 0

end IrCtorInfo

/-- IR literal value (`Nat` or `String`). -/
inductive IrLitVal where
  | num (v : Nat)
  | str (v : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Function or join-point parameter. -/
structure IrParam where
  x      : Nat
  borrow : Bool   := false
  ty     : IrType := .object
  deriving BEq, DecidableEq, Repr, Inhabited

/-- All 13 expression forms of Lean 4.37 `Lean.IR.Expr`. -/
inductive IrExpr where
  | ctor (info : IrCtorInfo) (args : Array IrArg)
  | reset (n : Nat) (x : Nat)
  | reuse (x : Nat) (info : IrCtorInfo) (updtHeader : Bool) (args : Array IrArg)
  | proj (i : Nat) (x : Nat)
  | uproj (i : Nat) (x : Nat)
  | sproj (n : Nat) (offset : Nat) (x : Nat)
  | fap (fn : IrName) (args : Array IrArg)
  | pap (fn : IrName) (args : Array IrArg)
  | ap (x : Nat) (args : Array IrArg)
  | box (ty : IrType) (x : Nat)
  | unbox (x : Nat)
  | lit (v : IrLitVal)
  | isShared (x : Nat)
  deriving BEq, Repr, Inhabited

/- Mutual inductive representation of Lean 4.37 `Lean.IR.FnBody` & `Lean.IR.Alt`.
   Uses explicit `IrAlts` cons-list so EVERY traversal (`stripRc`, `flatten`, `encode`,
   `beq`, `hasNoRcOps`) is 100% structurally recursive with zero `WellFounded.fix`. -/
mutual
  inductive IrBody where
    | vdecl (x : Nat) (ty : IrType) (e : IrExpr) (b : IrBody)
    | jdecl (j : Nat) (xs : Array IrParam) (v : IrBody) (b : IrBody)
    | set (x : Nat) (i : Nat) (y : IrArg) (b : IrBody)
    | setTag (x : Nat) (cidx : Nat) (b : IrBody)
    | uset (x : Nat) (i : Nat) (y : Nat) (b : IrBody)
    | sset (x : Nat) (n : Nat) (offset : Nat) (y : Nat) (ty : IrType) (b : IrBody)
    | inc (x : Nat) (n : Nat) (checkRef : Bool) (persistent : Bool) (b : IrBody)
    | dec (x : Nat) (n : Nat) (checkRef : Bool) (persistent : Bool) (b : IrBody)
    | del (x : Nat) (b : IrBody)
    | case (tid : IrName) (x : Nat) (xType : IrType) (alts : IrAlts)
    | ret (x : IrArg)
    | jmp (j : Nat) (ys : Array IrArg)
    | unreachable

  inductive IrAlt where
    | ctor (info : IrCtorInfo) (b : IrBody)
    | default (b : IrBody)

  inductive IrAlts where
    | nil
    | cons (head : IrAlt) (tail : IrAlts)
end

instance : Inhabited IrBody := ⟨.unreachable⟩
instance : Inhabited IrAlt := ⟨.default .unreachable⟩
instance : Inhabited IrAlts := ⟨.nil⟩

mutual
  def irBodyBeq : IrBody → IrBody → Bool
    | .vdecl x1 t1 e1 b1, .vdecl x2 t2 e2 b2 =>
      x1 == x2 && t1 == t2 && e1 == e2 && irBodyBeq b1 b2
    | .jdecl j1 xs1 v1 b1, .jdecl j2 xs2 v2 b2 =>
      j1 == j2 && xs1 == xs2 && irBodyBeq v1 v2 && irBodyBeq b1 b2
    | .set x1 i1 y1 b1, .set x2 i2 y2 b2 =>
      x1 == x2 && i1 == i2 && y1 == y2 && irBodyBeq b1 b2
    | .setTag x1 c1 b1, .setTag x2 c2 b2 =>
      x1 == x2 && c1 == c2 && irBodyBeq b1 b2
    | .uset x1 i1 y1 b1, .uset x2 i2 y2 b2 =>
      x1 == x2 && i1 == i2 && y1 == y2 && irBodyBeq b1 b2
    | .sset x1 n1 o1 y1 t1 b1, .sset x2 n2 o2 y2 t2 b2 =>
      x1 == x2 && n1 == n2 && o1 == o2 && y1 == y2 && t1 == t2 && irBodyBeq b1 b2
    | .inc x1 n1 c1 p1 b1, .inc x2 n2 c2 p2 b2 =>
      x1 == x2 && n1 == n2 && c1 == c2 && p1 == p2 && irBodyBeq b1 b2
    | .dec x1 n1 c1 p1 b1, .dec x2 n2 c2 p2 b2 =>
      x1 == x2 && n1 == n2 && c1 == c2 && p1 == p2 && irBodyBeq b1 b2
    | .del x1 b1, .del x2 b2 =>
      x1 == x2 && irBodyBeq b1 b2
    | .case tid1 x1 t1 as1, .case tid2 x2 t2 as2 =>
      tid1 == tid2 && x1 == x2 && t1 == t2 && irAltsBeq as1 as2
    | .ret a1, .ret a2 => a1 == a2
    | .jmp j1 ys1, .jmp j2 ys2 => j1 == j2 && ys1 == ys2
    | .unreachable, .unreachable => true
    | _, _ => false

  def irAltBeq : IrAlt → IrAlt → Bool
    | .ctor i1 b1, .ctor i2 b2 => i1 == i2 && irBodyBeq b1 b2
    | .default b1, .default b2 => irBodyBeq b1 b2
    | _, _ => false

  def irAltsBeq : IrAlts → IrAlts → Bool
    | .nil, .nil => true
    | .cons h1 t1, .cons h2 t2 => irAltBeq h1 h2 && irAltsBeq t1 t2
    | _, _ => false
end

instance : BEq IrBody where beq := irBodyBeq
instance : BEq IrAlt where beq := irAltBeq
instance : BEq IrAlts where beq := irAltsBeq

namespace IrAlts

def ofList : List IrAlt → IrAlts
  | [] => .nil
  | a :: rest => .cons a (ofList rest)

def toList : IrAlts → List IrAlt
  | .nil => []
  | .cons a rest => a :: toList rest

def ofArray (arr : Array IrAlt) : IrAlts :=
  ofList arr.toList

def toArray (alts : IrAlts) : Array IrAlt :=
  Array.mk (toList alts)

def length : IrAlts → Nat
  | .nil => 0
  | .cons _ rest => length rest + 1

end IrAlts

/-- Lean 4.37 `Lean.IR.Decl`: either a defined function body or an `@[extern]` declaration.
    Carries `sorryDep?` metadata from Lean 4.37 `DeclInfo` so Defense 5 can reject tainted IR. -/
inductive IrDecl where
  | fdecl
      (name : IrName)
      (params : Array IrParam)
      (retType : IrType)
      (body : IrBody)
      (sorryDep? : Option IrName := none)
  | extern
      (name : IrName)
      (params : Array IrParam)
      (retType : IrType)
      (externSyms : Array String := #[])
  deriving BEq, Inhabited

namespace IrDecl

def name : IrDecl → IrName
  | .fdecl n _ _ _ _ => n
  | .extern n _ _ _ => n

def params : IrDecl → Array IrParam
  | .fdecl _ ps _ _ _ => ps
  | .extern _ ps _ _ => ps

def retType : IrDecl → IrType
  | .fdecl _ _ rt _ _ => rt
  | .extern _ _ rt _ => rt

def arity (d : IrDecl) : Nat := d.params.size

def sorryDep? : IrDecl → Option IrName
  | .fdecl _ _ _ _ s => s
  | .extern _ _ _ _ => none

def isExtern : IrDecl → Bool
  | .fdecl .. => false
  | .extern .. => true

end IrDecl

/-! ## Section 3: Pure RC Stripping & `reset`/`reuse` Normalization -/

/-- Normalize an `IrExpr` for pure RC-free execution:
    - `reset _ _` becomes a pure scalar zero literal (`lit (.num 0)`).
    - `reuse _ info _ args` becomes pure fresh constructor allocation (`ctor info args`). -/
def stripRcExpr : IrExpr → IrExpr
  | .reset _ _ => .lit (.num 0)
  | .reuse _ info _ args => .ctor info args
  | e => e

/- Structurally strip every RC instruction (`inc`/`dec`/`del`) and lower `reset`/`reuse`
   to pure constructor allocation across an `IrBody`. -/
mutual
  def stripRcBody : IrBody → IrBody
    | .vdecl x ty e b => .vdecl x ty (stripRcExpr e) (stripRcBody b)
    | .jdecl j xs v b => .jdecl j xs (stripRcBody v) (stripRcBody b)
    | .set x i y b => .set x i y (stripRcBody b)
    | .setTag x cidx b => .setTag x cidx (stripRcBody b)
    | .uset x i y b => .uset x i y (stripRcBody b)
    | .sset x n off y ty b => .sset x n off y ty (stripRcBody b)
    | .inc _ _ _ _ b => stripRcBody b
    | .dec _ _ _ _ b => stripRcBody b
    | .del _ b => stripRcBody b
    | .case tid x xTy alts => .case tid x xTy (stripRcAlts alts)
    | .ret a => .ret a
    | .jmp j ys => .jmp j ys
    | .unreachable => .unreachable

  def stripRcAlt : IrAlt → IrAlt
    | .ctor info b => .ctor info (stripRcBody b)
    | .default b => .default (stripRcBody b)

  def stripRcAlts : IrAlts → IrAlts
    | .nil => .nil
    | .cons a rest => .cons (stripRcAlt a) (stripRcAlts rest)
end

/-- Strip all RC ops and `reset`/`reuse` mutation from an `IrDecl`. -/
def stripRcDecl : IrDecl → IrDecl
  | .fdecl n ps rt body s => .fdecl n ps rt (stripRcBody body) s
  | .extern n ps rt syms => .extern n ps rt syms

/-- Predicate asserting an `IrExpr` contains neither `reset` nor `reuse`. -/
def exprIsPureRcFree : IrExpr → Bool
  | .reset .. => false
  | .reuse .. => false
  | _ => true

/- Predicate asserting an `IrBody` contains zero `inc`/`dec`/`del`/`reset`/`reuse`. -/
mutual
  def bodyIsPureRcFree : IrBody → Bool
    | .vdecl _ _ e b => exprIsPureRcFree e && bodyIsPureRcFree b
    | .jdecl _ _ v b => bodyIsPureRcFree v && bodyIsPureRcFree b
    | .set _ _ _ b => bodyIsPureRcFree b
    | .setTag _ _ b => bodyIsPureRcFree b
    | .uset _ _ _ b => bodyIsPureRcFree b
    | .sset _ _ _ _ _ b => bodyIsPureRcFree b
    | .inc .. => false
    | .dec .. => false
    | .del .. => false
    | .case _ _ _ alts => altsArePureRcFree alts
    | .ret _ => true
    | .jmp _ _ => true
    | .unreachable => true

  def altIsPureRcFree : IrAlt → Bool
    | .ctor _ b => bodyIsPureRcFree b
    | .default b => bodyIsPureRcFree b

  def altsArePureRcFree : IrAlts → Bool
    | .nil => true
    | .cons a rest => altIsPureRcFree a && altsArePureRcFree rest
end

def declIsPureRcFree : IrDecl → Bool
  | .fdecl _ _ _ body _ => bodyIsPureRcFree body
  | .extern .. => true

theorem stripRcExpr_pure (e : IrExpr) : exprIsPureRcFree (stripRcExpr e) = true := by
  cases e <;> rfl

mutual
  theorem stripRcBody_pure : ∀ (b : IrBody), bodyIsPureRcFree (stripRcBody b) = true
    | .vdecl _ _ e b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcExpr_pure, stripRcBody_pure b]
    | .jdecl _ _ v b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcBody_pure v, stripRcBody_pure b]
    | .set _ _ _ b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcBody_pure b]
    | .setTag _ _ b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcBody_pure b]
    | .uset _ _ _ b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcBody_pure b]
    | .sset _ _ _ _ _ b => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcBody_pure b]
    | .inc _ _ _ _ b => by
      simp [stripRcBody, stripRcBody_pure b]
    | .dec _ _ _ _ b => by
      simp [stripRcBody, stripRcBody_pure b]
    | .del _ b => by
      simp [stripRcBody, stripRcBody_pure b]
    | .case _ _ _ alts => by
      simp [stripRcBody, bodyIsPureRcFree, stripRcAlts_pure alts]
    | .ret _ => rfl
    | .jmp _ _ => rfl
    | .unreachable => rfl

  theorem stripRcAlt_pure : ∀ (a : IrAlt), altIsPureRcFree (stripRcAlt a) = true
    | .ctor _ b => stripRcBody_pure b
    | .default b => stripRcBody_pure b

  theorem stripRcAlts_pure : ∀ (as : IrAlts), altsArePureRcFree (stripRcAlts as) = true
    | .nil => rfl
    | .cons hd tl => by
      simp [stripRcAlts, altsArePureRcFree, stripRcAlt_pure hd, stripRcAlts_pure tl]
end

theorem stripRcDecl_pure (d : IrDecl) : declIsPureRcFree (stripRcDecl d) = true := by
  cases d with
  | fdecl n ps rt body s => exact stripRcBody_pure body
  | extern n ps rt syms => rfl

/-! ## Section 4: Flat Defunctionalized Opcode Encoding (`IrOp`, `IrCaseTable`, `IrFnProg`, `IrProg`) -/

/-- Constructor-tag jump table for a flat `switch` instruction. -/
structure IrCaseTable where
  scrutReg   : Nat
  scrutTy    : IrType
  /-- Direct index `tagTargets[cidx] = some targetPc`. -/
  tagTargets : Array (Option Nat)
  /-- Fallback target for `IrAlt.default`. -/
  defaultPc? : Option Nat
  deriving BEq, Repr, Inhabited

/-- Flat, defunctionalized, 100% RC-free opcode for `MetaIr.Engine`.
    Every `inc`/`dec`/`del` is stripped; `reset` lowers to `litScalar dst 0` and
    `reuse` lowers to `ctor dst info args`. -/
inductive IrOp where
  | ctor (dst : Nat) (info : IrCtorInfo) (args : Array IrArg)
  | proj (dst : Nat) (idx : Nat) (src : Nat)
  | uproj (dst : Nat) (idx : Nat) (src : Nat)
  | sproj (dst : Nat) (n : Nat) (offset : Nat) (ty : IrType) (src : Nat)
  | fap (dst : Nat) (fn : IrName) (fnIdx? : Option Nat) (args : Array IrArg)
  | pap (dst : Nat) (fn : IrName) (fnIdx? : Option Nat) (arity : Nat) (args : Array IrArg)
  | ap (dst : Nat) (fnReg : Nat) (args : Array IrArg)
  | box (dst : Nat) (ty : IrType) (src : Nat)
  | unbox (dst : Nat) (ty : IrType) (src : Nat)
  | litNum (dst : Nat) (val : Nat)
  | litStr (dst : Nat) (val : String)
  | litScalar (dst : Nat) (val : UInt64)
  | isShared (dst : Nat) (src : Nat)
  | set (objReg : Nat) (idx : Nat) (val : IrArg)
  | setTag (objReg : Nat) (cidx : Nat)
  | uset (objReg : Nat) (idx : Nat) (valReg : Nat)
  | sset (objReg : Nat) (n : Nat) (offset : Nat) (valReg : Nat) (ty : IrType)
  | jmp (targetPc : Nat) (paramRegs : Array Nat) (args : Array IrArg)
  | switch (tableIdx : Nat)
  | ret (arg : IrArg)
  | unreachable
  deriving BEq, Repr, Inhabited

/-- Compiled flat representation of a single `IrDecl.fdecl`. -/
structure IrFnProg where
  name       : IrName
  paramRegs  : Array Nat
  paramTys   : Array IrType
  retType    : IrType
  numRegs    : Nat
  ops        : Array IrOp
  caseTables : Array IrCaseTable
  sorryDep?  : Option IrName := none
  deriving BEq, Repr, Inhabited

/-- Entry in a compiled `IrProg` table (sorted by `IrName.cmp`). -/
inductive IrDeclEntry where
  | fn (prog : IrFnProg)
  | extern (name : IrName) (arity : Nat) (params : Array IrParam) (retType : IrType) (externSyms : Array String)
  deriving BEq, Repr, Inhabited

namespace IrDeclEntry

def name : IrDeclEntry → IrName
  | .fn p => p.name
  | .extern n _ _ _ _ => n

def arity : IrDeclEntry → Nat
  | .fn p => p.paramRegs.size
  | .extern _ a _ _ _ => a

end IrDeclEntry

/-- Compiled program table of sorted declarations with O(1) direct index calls. -/
structure IrProg where
  decls : Array IrDeclEntry
  deriving BEq, Repr, Inhabited

namespace IrProg

/-- Pure structural binary search on sorted `IrProg.decls` (zero `WellFounded.fix`). -/
def findIdxAux (decls : Array IrDeclEntry) (target : IrName) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      if h : mid < decls.size then
        match IrName.cmp (decls[mid]'h).name target with
        | .eq => some mid
        | .lt => findIdxAux decls target fuel (mid + 1) hi
        | .gt => findIdxAux decls target fuel lo mid
      else none

def findIdx? (prog : IrProg) (name : IrName) : Option Nat :=
  findIdxAux prog.decls name (prog.decls.size + 1) 0 prog.decls.size

def findEntry? (prog : IrProg) (name : IrName) : Option IrDeclEntry :=
  match prog.findIdx? name with
  | none => none
  | some idx =>
    if h : idx < prog.decls.size then some (prog.decls[idx]'h)
    else none

/-- Linear fallback lookup (works even if a small test program wasn't pre-sorted). -/
def findIdxLinearAux (decls : Array IrDeclEntry) (target : IrName) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, i =>
    if h : i < decls.size then
      if (decls[i]'h).name == target then some i
      else findIdxLinearAux decls target rem (i + 1)
    else none

def findIdxAny? (prog : IrProg) (name : IrName) : Option Nat :=
  match prog.findIdx? name with
  | some idx => some idx
  | none => findIdxLinearAux prog.decls name prog.decls.size 0

end IrProg

/-! ## Section 5: Structural Flattening (`IrBody` → `IrFnProg`) -/

/-- Lookup table of `(declName, arity)` passed during flattening to pre-resolve `fap`/`pap`. -/
structure DeclIndexRow where
  name  : IrName
  idx   : Nat
  arity : Nat
  deriving BEq, Repr, Inhabited

def lookupDeclRowAux (rows : Array DeclIndexRow) (target : IrName) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | rem + 1, i =>
    if h : i < rows.size then
      let row := rows[i]'h
      if row.name == target then some (row.idx, row.arity)
      else lookupDeclRowAux rows target rem (i + 1)
    else none

def lookupDeclRowSortedAux (rows : Array DeclIndexRow) (target : IrName) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      if h : mid < rows.size then
        let row := rows[mid]'h
        match IrName.cmp row.name target with
        | .eq => some (row.idx, row.arity)
        | .lt => lookupDeclRowSortedAux rows target fuel (mid + 1) hi
        | .gt => lookupDeclRowSortedAux rows target fuel lo mid
      else none

def lookupDeclRow (rows : Array DeclIndexRow) (target : IrName) : Option (Nat × Nat) :=
  match lookupDeclRowSortedAux rows target (rows.size + 1) 0 rows.size with
  | some hit => some hit
  | none => lookupDeclRowAux rows target rows.size 0

/-- Intermediate jump representation prior to final join-point PC patching. -/
structure FlatState where
  ops        : Array IrOp
  caseTables : Array IrCaseTable
  numRegs    : Nat
  /-- Join-point entries `(entryPc, paramRegs)` indexed by allocated `jpSlot`. -/
  jpEntries  : Array (Nat × Array Nat)
  deriving Inhabited

def bumpReg (n : Nat) (x : Nat) : Nat :=
  if x + 1 > n then x + 1 else n

def bumpArgsAux (args : Array IrArg) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < args.size then
      let acc' := match args[i]'h with
        | .var v => bumpReg acc v
        | .erased => acc
      bumpArgsAux args rem (i + 1) acc'
    else acc

def bumpParamsAux (ps : Array IrParam) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < ps.size then
      bumpParamsAux ps rem (i + 1) (bumpReg acc (ps[i]'h).x)
    else acc

def extractParamRegsAux (ps : Array IrParam) : Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < ps.size then
      extractParamRegsAux ps rem (i + 1) (acc.push (ps[i]'h).x)
    else acc

def extractParamTysAux (ps : Array IrParam) : Nat → Nat → Array IrType → Array IrType
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < ps.size then
      extractParamTysAux ps rem (i + 1) (acc.push (ps[i]'h).ty)
    else acc

def lookupJpScope (j : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (j', slot) :: rest => if j == j' then some slot else lookupJpScope j rest

/-- Build a dense `tagTargets : Array (Option Nat)` from `(cidx, pc)` pairs. -/
def maxCtorTag : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c, _) :: rest, acc => maxCtorTag rest (if c > acc then c else acc)

def setTagTarget (arr : Array (Option Nat)) (cidx pc : Nat) : Array (Option Nat) :=
  if h : cidx < arr.size then arr.set cidx (some pc) h else arr

def fillTagTargets : List (Nat × Nat) → Array (Option Nat) → Array (Option Nat)
  | [], arr => arr
  | (c, pc) :: rest, arr => fillTagTargets rest (setTagTarget arr c pc)

def buildCaseTable (scrutReg : Nat) (scrutTy : IrType)
    (branches : List (Nat × Nat)) (defaultPc? : Option Nat) : IrCaseTable :=
  match branches with
  | [] => { scrutReg, scrutTy, tagTargets := #[], defaultPc? }
  | _ =>
    let maxTag := maxCtorTag branches 0
    let init := Array.replicate (maxTag + 1) none
    { scrutReg, scrutTy, tagTargets := fillTagTargets branches init, defaultPc? }

def lowerExpr (rows : Array DeclIndexRow) (dst : Nat) (ty : IrType) (e : IrExpr)
    (numRegs : Nat) : IrOp × Nat :=
  let nr := bumpReg numRegs dst
  match e with
  | .ctor info args =>
    (.ctor dst info args, bumpArgsAux args args.size 0 nr)
  | .reset _ x =>
    -- Pure RC-free semantics: reset never mutates; always returns scalar 0 token.
    (.litScalar dst 0, bumpReg nr x)
  | .reuse x info _ args =>
    -- Pure RC-free semantics: reuse always allocates a fresh immutable constructor.
    (.ctor dst info args, bumpArgsAux args args.size 0 (bumpReg nr x))
  | .proj i x => (.proj dst i x, bumpReg nr x)
  | .uproj i x => (.uproj dst i x, bumpReg nr x)
  | .sproj n off x => (.sproj dst n off ty x, bumpReg nr x)
  | .fap fn args =>
    let fnIdx? := match lookupDeclRow rows fn with
      | some (idx, _) => some idx
      | none => none
    (.fap dst fn fnIdx? args, bumpArgsAux args args.size 0 nr)
  | .pap fn args =>
    let (fnIdx?, arity) := match lookupDeclRow rows fn with
      | some (idx, ar) => (some idx, ar)
      | none => (none, args.size)
    (.pap dst fn fnIdx? arity args, bumpArgsAux args args.size 0 nr)
  | .ap x args =>
    (.ap dst x args, bumpArgsAux args args.size 0 (bumpReg nr x))
  | .box bty x => (.box dst bty x, bumpReg nr x)
  | .unbox x => (.unbox dst ty x, bumpReg nr x)
  | .lit (.num v) =>
    if !ty.isObj && ty != .erased && ty != .void then (.litScalar dst v.toUInt64, nr)
    else (.litNum dst v, nr)
  | .lit (.str s) => (.litStr dst s, nr)
  | .isShared x =>
    -- Pure immutable semantics: values are never mutated in place.
    (.isShared dst x, bumpReg nr x)

/-- Structurally flatten an `IrBody` into `FlatState` starting at `st.ops.size`.
    Returns `(entryPc, st')`. Join points are emitted right before `b` after emitting a
    single unconditional jump over their code, OR wait: emitting `b` after `v` with a
    skip-jump at the `jdecl` site keeps everything strictly single-pass structural!
    Wait — even cleaner: emit a placeholder `jmp 0 #[] #[]` before `v`, emit `v` at `jpPc`,
    then patch that placeholder to `jmp bEntryPc #[] #[]`, then emit `b` at `bEntryPc`!
    Zero deferred queues, 100% single-pass structural recursion! -/
def patchOp (ops : Array IrOp) (idx : Nat) (op : IrOp) : Array IrOp :=
  if h : idx < ops.size then ops.set idx op h else ops

mutual
  def flattenBody (rows : Array DeclIndexRow) (scope : List (Nat × Nat))
      (st : FlatState) : IrBody → FlatState
    | .vdecl x ty e b =>
      let (op, nr') := lowerExpr rows x ty e st.numRegs
      let st1 := { st with ops := st.ops.push op, numRegs := nr' }
      flattenBody rows scope st1 b
    | .jdecl j xs v b =>
      -- Layout:
      --   [skipIdx] : jmp bEntryPc #[] #[]   (jumps directly to `b`, skipping join-point body `v`)
      --   [jpPc]    : ... body of `v` ...
      --   [bEntryPc]: ... body of `b` ...
      let paramRegs := extractParamRegsAux xs xs.size 0 #[]
      let nr1 := bumpParamsAux xs xs.size 0 st.numRegs
      let skipIdx := st.ops.size
      let st1 := { st with ops := st.ops.push .unreachable, numRegs := nr1 }
      let jpPc := st1.ops.size
      -- `v` sees join points declared BEFORE `j` (exact Lean 4 IR lexical scope).
      let st2 := flattenBody rows scope st1 v
      let bEntryPc := st2.ops.size
      let slot := st2.jpEntries.size
      let st3 := { st2 with
        ops := patchOp st2.ops skipIdx (.jmp bEntryPc #[] #[])
        jpEntries := st2.jpEntries.push (jpPc, paramRegs)
      }
      flattenBody rows ((j, slot) :: scope) st3 b
    | .set x i y b =>
      let nr1 := bumpReg st.numRegs x
      let nr2 := match y with | .var v => bumpReg nr1 v | .erased => nr1
      let st1 := { st with ops := st.ops.push (.set x i y), numRegs := nr2 }
      flattenBody rows scope st1 b
    | .setTag x cidx b =>
      let st1 := { st with ops := st.ops.push (.setTag x cidx), numRegs := bumpReg st.numRegs x }
      flattenBody rows scope st1 b
    | .uset x i y b =>
      let nr1 := bumpReg (bumpReg st.numRegs x) y
      let st1 := { st with ops := st.ops.push (.uset x i y), numRegs := nr1 }
      flattenBody rows scope st1 b
    | .sset x n off y ty b =>
      let nr1 := bumpReg (bumpReg st.numRegs x) y
      let st1 := { st with ops := st.ops.push (.sset x n off y ty), numRegs := nr1 }
      flattenBody rows scope st1 b
    | .inc _ _ _ _ b =>
      -- RC stripped!
      flattenBody rows scope st b
    | .dec _ _ _ _ b =>
      -- RC stripped!
      flattenBody rows scope st b
    | .del _ b =>
      -- RC stripped!
      flattenBody rows scope st b
    | .case _ x xTy alts =>
      let nr1 := bumpReg st.numRegs x
      let tblIdx := st.caseTables.size
      let placeholderTbl : IrCaseTable := {
        scrutReg := x, scrutTy := xTy, tagTargets := #[], defaultPc? := none
      }
      let st1 := { st with
        ops := st.ops.push (.switch tblIdx)
        caseTables := st.caseTables.push placeholderTbl
        numRegs := nr1
      }
      let (branches, defaultPc?, st2) := flattenAlts rows scope st1 alts
      let finalTbl := buildCaseTable x xTy branches defaultPc?
      let tables' :=
        if h : tblIdx < st2.caseTables.size then st2.caseTables.set tblIdx finalTbl h
        else st2.caseTables
      { st2 with caseTables := tables' }
    | .ret arg =>
      let nr1 := match arg with | .var v => bumpReg st.numRegs v | .erased => st.numRegs
      { st with ops := st.ops.push (.ret arg), numRegs := nr1 }
    | .jmp j ys =>
      let nr1 := bumpArgsAux ys ys.size 0 st.numRegs
      match lookupJpScope j scope with
      | some slot =>
        if h : slot < st.jpEntries.size then
          let (targetPc, paramRegs) := st.jpEntries[slot]'h
          { st with ops := st.ops.push (.jmp targetPc paramRegs ys), numRegs := nr1 }
        else
          { st with ops := st.ops.push .unreachable, numRegs := nr1 }
      | none =>
        { st with ops := st.ops.push .unreachable, numRegs := nr1 }
    | .unreachable =>
      { st with ops := st.ops.push .unreachable }

  def flattenAlts (rows : Array DeclIndexRow) (scope : List (Nat × Nat))
      (st : FlatState) : IrAlts → List (Nat × Nat) × Option Nat × FlatState
    | .nil => ([], none, st)
    | .cons alt rest =>
      let armPc := st.ops.size
      match alt with
      | .ctor info body =>
        let st1 := flattenBody rows scope st body
        let (bs, defPc?, st2) := flattenAlts rows scope st1 rest
        ((info.cidx, armPc) :: bs, defPc?, st2)
      | .default body =>
        let st1 := flattenBody rows scope st body
        let (bs, defPc?, st2) := flattenAlts rows scope st1 rest
        let defFinal := match defPc? with | some p => some p | none => some armPc
        (bs, defFinal, st2)
end

/-- Flatten a single `IrDecl` into an `IrDeclEntry`. -/
def flattenDecl (rows : Array DeclIndexRow) (d : IrDecl) : IrDeclEntry :=
  match d with
  | .extern n ps rt syms => .extern n ps.size ps rt syms
  | .fdecl n ps rt body sorryDep? =>
    let paramRegs := extractParamRegsAux ps ps.size 0 #[]
    let paramTys := extractParamTysAux ps ps.size 0 #[]
    let initNr := bumpParamsAux ps ps.size 0 0
    let initSt : FlatState := {
      ops := #[]
      caseTables := #[]
      numRegs := initNr
      jpEntries := #[]
    }
    let finSt := flattenBody rows [] initSt body
    .fn {
      name := n
      paramRegs
      paramTys
      retType := rt
      numRegs := finSt.numRegs
      ops := finSt.ops
      caseTables := finSt.caseTables
      sorryDep?
    }

def buildIndexRowsAux (decls : Array IrDecl) : Nat → Nat → Array DeclIndexRow → Array DeclIndexRow
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < decls.size then
      let d := decls[i]'h
      buildIndexRowsAux decls rem (i + 1) (acc.push { name := d.name, idx := i, arity := d.arity })
    else acc

def flattenDeclsAux (rows : Array DeclIndexRow) (decls : Array IrDecl) :
    Nat → Nat → Array IrDeclEntry → Array IrDeclEntry
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    if h : i < decls.size then
      flattenDeclsAux rows decls rem (i + 1) (acc.push (flattenDecl rows (decls[i]'h)))
    else acc

/-- Compile an array of `IrDecl`s into a flat `IrProg` (strips all RC ops, lowers `reset`/`reuse`
    to pure `ctor`, resolves all `jdecl`/`jmp` targets, and pre-resolves `fap`/`pap` indices). -/
def compileDecls (decls : Array IrDecl) : IrProg :=
  let rows := buildIndexRowsAux decls decls.size 0 #[]
  { decls := flattenDeclsAux rows decls decls.size 0 #[] }

end Ix.Frontend.MetaIr
