import IxCC.Cfg.Rc.Bounds
import IxCC.Cfg.Rc.Syntax

set_option autoImplicit false
namespace IxCC.Cfg.Rc


def mapEq {α : Type} (eq : α → α → Bool) : Src.NatMap α → Src.NatMap α → Bool
  | .leaf, .leaf => true
  | .node v l r, .node w l' r' =>
    (match v, w with
      | none, none => true
      | some a, some b => eq a b
      | _, _ => false) && mapEq eq l l' && mapEq eq r r'
  | _, _ => false

def funEq (a b : Cfg.Fun) : Bool :=
  decide (a.key = b.key ∧ a.sig = b.sig ∧ a.blocks = b.blocks ∧
    a.regionFrame = b.regionFrame ∧ a.vars = b.vars)

def rawEq (a b : RawLayout) : Bool :=
  mapEq (fun x y => decide (x = y)) a.vars b.vars && decide (a.rets = b.rets)

def programEq (a b : Program) : Bool :=
  mapEq funEq a.base.funs b.base.funs && decide (a.base.size = b.base.size) &&
  decide (a.base.exports = b.base.exports) && decide (a.base.ctors = b.base.ctors) &&
  decide (a.base.known.natZero = b.base.known.natZero ∧
    a.base.known.natSucc = b.base.known.natSucc ∧
    a.base.known.boolFalse = b.base.known.boolFalse ∧
    a.base.known.boolTrue = b.base.known.boolTrue ∧
    a.base.known.listNil = b.base.known.listNil ∧
    a.base.known.listCons = b.base.known.listCons) && mapEq tableEq a.actions b.actions &&
  rawEq a.raw b.raw

/-- Reject a missing numbered source/candidate function, unsafe variable
namespace or malformed complete table before constructing any admitted map. -/
def entries (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) :
    List Nat → Option (List (Nat × Cfg.Fun × ActionTable))
  | [] => some []
  | f :: rest => do
    let fd ← F.fun? f
    let body ← bodies.get? f
    let first := fd.vars + Own.Plain.slotBound body
    let lowered := lowerFunction F.size f fd body F.ctors
    if !functionBounds F.size first lowered then none else do
      let table ← collect F.size first (instructions lowered)
      let tail ← entries F bodies rest
      some ((f, lowered, table) :: tail)

def generate (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (raw : RawLayout := {}) :
    Option Program := do
  let es ← entries F bodies (List.range F.size)
  some {
    base := {
      funs := Src.NatMap.ofList (es.map fun e => (e.1, e.2.1))
      size := F.size
      exports := F.exports
      ctors := F.ctors
      known := F.known }
    actions := Src.NatMap.ofList (es.map fun e => (e.1, e.2.2))
    raw }

/-- The program gate: the ownership checker at the signature triple `Own.Plain.ownSigs` (recomputed
from the same inputs by every route that lowers, so codegen reads the triple validated here), and
the candidate is the program `generate` builds. -/
def checkProgram (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (candidate : Program)
    (borrows : Own.Plain.BorrowSigs := .leaf) (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  Own.Plain.checkOwnedJ F bodies borrows uniqs false (Own.Plain.ownSigs F bodies borrows uniqs false) &&
    match generate F bodies candidate.raw with
    | none => false
    | some expected => programEq expected candidate

/-- A key the big-`Nat` mode represents as a natural rather than as a constructor cell. -/
def natKey (known : Lam.Known) (k : Key.CtorKey) : Bool :=
  known.natZero == some k || known.natSucc == some k

mutual
/-- No binding, reset or reuse in the body writes a constructor cell with a `Nat` key (a reset
writes its constructor's empty shell into the cell it frees). -/
def codeNoNatCtor (known : Lam.Known) : Own.Plain.Code → Bool
  | .bind _ (.ctor c _) k => !natKey known c.key && codeNoNatCtor known k
  | .reuse _ _ c _ _ k => !natKey known c.key && codeNoNatCtor known k
  | .reset _ _ c _ _ k => !natKey known c.key && codeNoNatCtor known k
  | .act _ k | .bind _ _ k | .dropSlot _ k | .ensureUnique _ _ k =>
    codeNoNatCtor known k
  | .jp _ _ _ _ b k => codeNoNatCtor known b && codeNoNatCtor known k
  | .case _ alts d => altsNoNatCtor known alts && optNoNatCtor known d
  | .jmp .. | .ret .. | .tcall .. | .trap => true
def altsNoNatCtor (known : Lam.Known) : List Own.Plain.Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeNoNatCtor known b && altsNoNatCtor known rest
def optNoNatCtor (known : Lam.Known) : Option Own.Plain.Code → Bool
  | none => true
  | some c => codeNoNatCtor known c
end

mutual
/-- Every non-tail call in the body targets a function below `n`. `Cfg.Rc.step` reads a
`.bind _ (.call f args)` with `f` at `n + 2` or `n + 3` and marker-shaped arguments as a reset or
reuse marker (`decodeReset`, `decodeReuse`), whose constructor index may name any table row; a body
call there would be executed as one. -/
def codeCallsBelow (n : Nat) : Own.Plain.Code → Bool
  | .bind _ (.call f _) k => decide (f < n) && codeCallsBelow n k
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k
  | .ensureUnique _ _ k => codeCallsBelow n k
  | .jp _ _ _ _ b k => codeCallsBelow n b && codeCallsBelow n k
  | .case _ alts d => altsCallsBelow n alts && optCallsBelow n d
  | .jmp .. | .ret .. | .tcall .. | .trap => true
def altsCallsBelow (n : Nat) : List Own.Plain.Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeCallsBelow n b && altsCallsBelow n rest
def optCallsBelow (n : Nat) : Option Own.Plain.Code → Bool
  | none => true
  | some c => codeCallsBelow n c
end

/-- Three conditions that together keep every `Nat.succ` constructor cell out of the big-`Nat`
mode's heaps:
* no cell the model builds by itself (an array or a natural cell, key `.arr`; a list cell, key
  `known.listCons`) has `Nat.succ`'s key;
* no body writes a constructor cell with a `Nat` key (`codeNoNatCtor`);
* every non-tail call in a body targets a function of the program (`codeCallsBelow`), so that the
  lowered program runs no body call as a reset or reuse marker.
A natural is then a literal or a natural cell, never a `Nat.succ` cell, in the model
(`Own.Plain.eval_natCtorFree`) and on the Cfg route (`Cfg.Rc.step_free`), which is what lets that
mode read `Nat.succ`'s field as the predecessor. -/
def noNatCtor (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) : Bool :=
  (match F.known.natSucc with
    | some k => k != .arr && F.known.listCons != some k
    | none => true) &&
  bodies.toList.all fun p => codeNoNatCtor F.known p.2 && codeCallsBelow F.size p.2

/-- `checkProgram` with the ownership checker in mode `natCells` (`Own.Plain.checkOwnedJ … natCells`
at `ownSigs … natCells`), and in the big-`Nat` mode also `noNatCtor`; at `false` it is
`checkProgram` (`checkProgramN_false`). -/
def checkProgramN (natCells : Bool) (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (candidate : Program) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) : Bool :=
  Own.Plain.checkOwnedJ F bodies borrows uniqs natCells
      (Own.Plain.ownSigs F bodies borrows uniqs natCells) &&
    ((!natCells || noNatCtor F bodies) &&
      match generate F bodies candidate.raw with
      | none => false
      | some expected => programEq expected candidate)

end IxCC.Cfg.Rc
