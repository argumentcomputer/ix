import IxCC.Key
import IxCC.Src.Prim
import IxCC.Src.ArrayOp
import IxCC.Src.NatMap
import IxCC.Ixon.V3.Contracts

/-! # Lam syntax

The second IR of the rebuilt pipeline: an untyped, call-by-value λ
calculus with box-passing erasure's `box` (□), checked constructor keys on
`con`, `case` alternatives and `proj` (D19), explicit `tick`s where erasure
elides a SrcEval charge, and `trap`. Erasure (`Lam.erase`) produces it from a
checked Src program.

* Variables are de Bruijn indices; a `name` slot is forced (and charged) at
  each read, as in SrcEval.
* A λ's `Mode` is static and inert in `eval`: it records which slots reach
  the binder (`name` only for by-name variants of `lazy` constants, the minor
  binders of erased recursors and the by-name IH binders of their minors),
  checked by `Lam.ModesOk`.
* Recursion is only through `glob`: the globals are one top-level letrec.
  Every global carries a structural key (`Key.GKey`), and a program's keys
  are pairwise distinct (`Lam.WellFormed`).
* The constructor table gives each key its source tag (the constructor
  index, for readback) and its kept-field arity. -/

namespace IxCC.Lam

open IxCC.Ixon

/-- Dense global index; never content-addressed. -/
abbrev GlobalId := Nat

inductive Lit where
  | nat (n : Nat)
  | str (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A word primitive's meaning on literals (stage W1): `eval`'s number on words below the
width's size (`ofNat`'s argument any `Nat`); `none` on a decision, an arity mismatch or a word
out of range, where F6w is stuck. -/
def wordSem (w : Src.Width) (op : Src.WordOp) : List Nat → Option Src.PrimResult
  | [a] =>
    if op.arity != 1 || op.isDecision then none
    else if op == .ofNat || decide (a < w.size) then some (.nat (op.eval w a 0).val) else none
  | [a, b] =>
    if op.arity != 2 || op.isDecision then none
    else if decide (a < w.size) && decide (b < w.size) then some (.nat (op.eval w a b).val)
    else none
  | [a, b, c] =>
    if op.arity != 3 || op.isDecision then none
    else if decide (a < w.size) && decide (b < w.size) && decide (c < w.size) then
      (op.eval3 w a b c).map fun r => .nat r.val
    else none
  | _ => none

/-- Src's `PrimOp`, one to one, plus operations only proved rewrites
introduce (`natBlt`, from `Nat.decLt`'s `natBle (x + 1) y` by the shrink walk's
`succBle`), plus the fixed-width word operations (`word`, stage W1), plus the array operations
(`arr`, `Src.ArrOp`: arrays, byte arrays and strings are one value, a list). An array operation
reads values, not only literals, so it has no meaning in `sem`; each evaluator gives it
`Src.ArrOp.eval` at its own value model. -/
inductive Prim where
  | natAdd | natSub | natMul | natDiv | natMod | natPow | natGcd | natBeq | natBle
  | natLand | natLor | natXor | natShl | natShr | natPred
  | natBlt
  | word (w : Src.Width) (op : Src.WordOp)
  | arr (op : Src.ArrOp)
  deriving DecidableEq, Repr, Inhabited

namespace Prim

def ofSrc : Src.PrimOp → Prim
  | .add => .natAdd | .sub => .natSub | .mul => .natMul | .div => .natDiv | .mod => .natMod
  | .pow => .natPow | .gcd => .natGcd | .beq => .natBeq | .ble => .natBle | .land => .natLand
  | .lor => .natLor | .xor => .natXor | .shiftLeft => .natShl | .shiftRight => .natShr
  | .pred => .natPred

def arity : Prim → Nat
  | .natPred => 1
  | .word _ op => op.arity
  | .arr op => op.arity
  | _ => 2

def name : Prim → String
  | .natAdd => "natAdd" | .natSub => "natSub" | .natMul => "natMul" | .natDiv => "natDiv"
  | .natMod => "natMod" | .natPow => "natPow" | .natGcd => "natGcd" | .natBeq => "natBeq"
  | .natBle => "natBle" | .natLand => "natLand" | .natLor => "natLor" | .natXor => "natXor"
  | .natShl => "natShl" | .natShr => "natShr" | .natPred => "natPred" | .natBlt => "natBlt"
  | .word w op => op.leanName w
  | .arr op => op.name

/-- The exact meaning on literals (Src's `PrimOp.eval2` for the shared
operations, so both levels agree by definition; `wordSem` for a word);
`none` on an arity mismatch, and for an array operation, whose meaning is not a function of
literals (`Src.ArrOp.eval`). -/
def sem (p : Prim) (ns : List Nat) : Option Src.PrimResult :=
  match p, ns with
  | .word w op, ns => wordSem w op ns
  | .arr _, _ => none
  | .natBlt, [a, b] => some (.bool (decide (a < b)))
  | .natBlt, _ => none
  | .natPred, [a] => some (Src.PrimOp.pred.eval2 a 0)
  | .natPred, _ => none
  | p, [a, b] => some ((srcOp p).eval2 a b)
  | _, _ => none
where
  srcOp : Prim → Src.PrimOp
    | .natAdd => .add | .natSub => .sub | .natMul => .mul | .natDiv => .div | .natMod => .mod
    | .natPow => .pow | .natGcd => .gcd | .natBeq => .beq | .natBle => .ble | .natLand => .land
    | .natLor => .lor | .natXor => .xor | .natShl => .shiftLeft | .natShr => .shiftRight
    | .natPred | .natBlt | .word .. | .arr .. => .add

/-- Whether the primitive is a fixed-width word operation. -/
def isWord : Prim → Bool
  | .word .. => true
  | _ => false

/-- Whether the primitive is an array operation. -/
def isArr : Prim → Bool
  | .arr .. => true
  | _ => false

/-- Whether the primitive can trap (an out-of-range array access, decision D2). A primitive that
cannot is pure: it returns a value or is stuck, so a pass may delete it when its result is
unused. One that can trap must be kept. -/
def mayTrap : Prim → Bool
  | .arr op => op.mayTrap
  | _ => false

@[simp] theorem sem_arr (op : Src.ArrOp) (ns : List Nat) : sem (.arr op) ns = none := rfl

theorem isArr_eq_true {p : Prim} (h : p.isArr = true) : ∃ op, p = .arr op := by
  cases p
  case arr op => exact ⟨op, rfl⟩
  all_goals cases h

/-- A primitive that is not an array operation cannot trap. -/
theorem mayTrap_of_not_arr {p : Prim} (h : p.isArr = false) : p.mayTrap = false := by
  cases p <;> first | rfl | cases h

end Prim

/-- Evaluation mode of an application and the static mode of a λ binder. -/
inductive Mode where
  | strict
  | name
  deriving DecidableEq, Repr, Inhabited

mutual

inductive Term where
  /-- de Bruijn index; forces a `name` slot (charged). -/
  | var (i : Nat)
  /-- A global, evaluated by name at each use (charged). -/
  | glob (g : GlobalId)
  /-- `m` is static and inert; the written binder mode is carried. -/
  | lam (m : Mode) (c : V3.BinderMode) (b : Term)
  /-- `name` passes a thunk slot. -/
  | app (f a : Term) (m : Mode)
  /-- Strict. -/
  | letE (c : V3.LetMode) (v b : Term)
  /-- Saturated; kept fields only; a checked key (D19). -/
  | con (c : Key.CtorKey) (fields : List Term)
  | case (s : Term) (alts : List Alt) (dflt : Option Term)
  /-- Kept-field index `i` of constructor `c`. -/
  | proj (c : Key.CtorKey) (i : Nat) (s : Term)
  | lit (l : Lit)
  /-- Saturated. -/
  | prim (p : Prim) (args : List Term)
  /-- One clock unit, else transparent. -/
  | tick (t : Term)
  | box
  | trap

/-- A `case` alternative: the constructor key, its kept-field arity, and the
body under the fields (field `i` of `n` is de Bruijn index `n - 1 - i`). -/
inductive Alt where
  | mk (key : Key.CtorKey) (arity : Nat) (body : Term)

end

deriving instance Repr for Term, Alt

instance : Inhabited Term := ⟨.box⟩

namespace Alt

def key : Alt → Key.CtorKey | .mk k _ _ => k
def arity : Alt → Nat | .mk _ n _ => n
def body : Alt → Term | .mk _ _ b => b

end Alt

/-- A global: its key, closed body and result mode (the source Π's
result). -/
structure Global where
  key : Key.GKey
  body : Term
  result : V3.ResultMode := .shared
  deriving Inhabited

/-- A constructor-table row: the key's source tag (constructor index) and
kept-field arity. -/
structure CtorInfo where
  key : Key.CtorKey
  tag : Nat
  arity : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Keys the semantics needs: `Nat` literals peel into the pinned `Nat`
constructors, Boolean primitives return the pinned `Bool` ones, and list-array
conversions (`ofList`/`toList`) read and build the pinned `List` ones. -/
structure Known where
  natZero : Option Key.CtorKey := none
  natSucc : Option Key.CtorKey := none
  boolFalse : Option Key.CtorKey := none
  boolTrue : Option Key.CtorKey := none
  listNil : Option Key.CtorKey := none
  listCons : Option Key.CtorKey := none
  deriving Inhabited

structure Program where
  globals : Src.NatMap Global
  /-- Globals are numbered `0 … size - 1`. -/
  size : Nat
  /-- One global per Src root, in the Src program's root order. -/
  roots : List GlobalId
  ctors : List CtorInfo
  known : Known
  deriving Inhabited

namespace Program

def global? (P : Program) (g : GlobalId) : Option Global := P.globals.get? g

/-- The constructor-table row of a key. -/
def ctor? (P : Program) (c : Key.CtorKey) : Option CtorInfo := P.ctors.find? (·.key == c)

/-- Globals in id order (structural on the count). -/
def globalList (P : Program) : List (GlobalId × Global) :=
  (List.range P.size).filterMap fun g => (P.global? g).map (g, ·)

end Program

/-! ## Utilities -/

namespace Term

/-- `app* f args` with the given modes. -/
def apps (f : Term) (args : List (Term × Mode)) : Term :=
  args.foldl (fun t (a, m) => .app t a m) f

/-- `λ^n` with the given binder modes (outermost first), default resource modes. -/
def lams (ms : List Mode) (b : Term) : Term :=
  ms.foldr (fun m acc => .lam m .many acc) b

/-- Set the modes of the leading λs (outermost first); `none` if there are
fewer λs than modes. -/
def setModes : List Mode → Term → Option Term
  | [], t => some t
  | m :: ms, .lam _ c b => (setModes ms b).map (.lam m c)
  | _ :: _, _ => none

/-- The modes of the leading λ-telescope. -/
def teleModes : Term → List Mode
  | .lam m _ b => m :: teleModes b
  | _ => []

mutual

/-- Number of nodes. -/
def nodes : Term → Nat
  | .var _ | .glob _ | .lit _ | .box | .trap => 1
  | .lam _ _ b | .tick b => b.nodes + 1
  | .app f a _ | .letE _ f a => f.nodes + a.nodes + 1
  | .con _ fs | .prim _ fs => nodesList fs + 1
  | .case s alts d => s.nodes + nodesAlts alts + nodesOpt d + 1
  | .proj _ _ s => s.nodes + 1

def nodesList : List Term → Nat
  | [] => 0
  | t :: ts => t.nodes + nodesList ts

def nodesAlts : List Alt → Nat
  | [] => 0
  | .mk _ _ b :: as => b.nodes + nodesAlts as

def nodesOpt : Option Term → Nat
  | none => 0
  | some t => t.nodes

end

end Term

end IxCC.Lam
