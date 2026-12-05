import IxCC.Fir.Syntax

/-! # Dead-arm constructor allocation sinking (`Own.Plain.Sink`)

A pure, deterministic `Fir.Program → Fir.Program` pass run at the RC front-end
boundary before ownership placement (`Own.Plain.Live` / `Own.Plain.checkOwned`):

When a constructor allocation `x := C [args]` directly precedes a multi-arm
`case s alts dflt` (`s ≠ x`) and `x` is free in **exactly one** arm of the
`case`, `sinkBind` sinks `x := C [args]` into that single arm (recursing into
nested `case`s inside that arm). Bottom-up traversal (`sinkCode`) sinks chains
of constructor bindings in order without duplicating code size.

Because constructor allocation is pure in `Fir.Semantics` and `case` binds no
variables, sinking eliminates dead-arm allocations and their corresponding RC
`inc`/`dec` pairs (for example, `reverse`'s specialized `append v0 [v1]`) while
preserving exact `Fir.eval` semantics (`Own.Plain.Proof.Sink`). -/

set_option autoImplicit false

namespace IxCC.Own.Plain.Sink

open IxCC.Fir (Var Arg Rhs Code Alt Fun Program CtorInfo)

def argHas (x : Var) : Arg → Bool
  | .var y => y == x
  | _ => false

def argsHas (x : Var) : List Arg → Bool
  | [] => false
  | a :: as => argHas x a || argsHas x as

def rhsHas (x : Var) : Rhs → Bool
  | .arg a => argHas x a
  | .ctor _ as | .prim _ as | .call _ as => argsHas x as
  | .proj y _ _ => y == x

mutual
/-- Whether variable `x` occurs free in `c`. -/
def freeInCode (x : Var) : Code → Bool
  | .bind y r k => rhsHas x r || (y != x && freeInCode x k)
  | .jp _ ps _ body k => (!ps.contains x && freeInCode x body) || freeInCode x k
  | .jmp _ as => argsHas x as
  | .case s alts d => (s == x) || freeInAlts x alts || freeInOpt x d
  | .ret a => argHas x a
  | .tcall _ as => argsHas x as
  | .trap => false

def freeInAlts (x : Var) : List Alt → Bool
  | [] => false
  | .mk _ body :: rest => freeInCode x body || freeInAlts x rest

def freeInOpt (x : Var) : Option Code → Bool
  | none => false
  | some c => freeInCode x c
end

def countAltsUses (x : Var) : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => (if freeInCode x b then 1 else 0) + countAltsUses x rest

def countArmUses (x : Var) (alts : List Alt) (dflt : Option Code) : Nat :=
  countAltsUses x alts + match dflt with
    | some d => if freeInCode x d then 1 else 0
    | none => 0

def numArms (alts : List Alt) (dflt : Option Code) : Nat :=
  alts.length + if dflt.isSome then 1 else 0

/-- Whether `r` is a pure non-call, non-array RHS that a sunk binding can move past. -/
def isPureSinkable : Rhs → Bool
  | .arg _ => true
  | .proj _ _ _ => true
  | .ctor c _ => c.arity == 0
  | .prim op _ => !op.isArr
  | .call _ _ => false

/-- Whether `r` is a pure non-trapping binding eligible for dead-arm sinking (`.ctor` or `.proj`). -/
def isSinkableRhs : Rhs → Bool
  | .ctor _ _ => true
  | .proj _ _ _ => true
  | _ => false

/-- Whether sinking `x := r0` through zero or more pure bindings reaches a multi-arm
`case` where `x` is free in exactly one arm. -/
def canSinkToCase (x : Var) (r0 : Rhs) : Code → Bool
  | .case s alts dflt =>
    s != x && numArms alts dflt ≥ 2 && countArmUses x alts dflt == 1
  | .bind y r k =>
    isPureSinkable r && y != x && !rhsHas x r && !rhsHas y r0 && canSinkToCase x r0 k
  | _ => false

mutual
/-- Sink `.bind x r0` through pure non-dependent bindings and into the unique arm
of a multi-arm `case` where `x` occurs free, recursing into nested `case`s inside that arm. -/
def sinkBind (x : Var) (r0 : Rhs) : Code → Code
  | .case s alts dflt =>
    if s != x && numArms alts dflt ≥ 2 && countArmUses x alts dflt == 1 then
      .case s (sinkBindAlts x r0 alts) (sinkBindOpt x r0 dflt)
    else
      .bind x r0 (.case s alts dflt)
  | .bind y r k =>
    if isPureSinkable r && y != x && !rhsHas x r && !rhsHas y r0 && canSinkToCase x r0 k then
      .bind y r (sinkBind x r0 k)
    else
      .bind x r0 (.bind y r k)
  | k => .bind x r0 k

def sinkBindAlts (x : Var) (r0 : Rhs) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    .mk k (if freeInCode x b then sinkBind x r0 b else b) :: sinkBindAlts x r0 rest

def sinkBindOpt (x : Var) (r0 : Rhs) : Option Code → Option Code
  | none => none
  | some d => some (if freeInCode x d then sinkBind x r0 d else d)
end

mutual
/-- Bottom-up dead-arm constructor and projection sinking over `Fir.Code`. -/
def sinkCode : Code → Code
  | .bind x (.ctor c args) k => sinkBind x (.ctor c args) (sinkCode k)
  | .bind x (.proj y ck i) k => sinkBind x (.proj y ck i) (sinkCode k)
  | .bind x r k => .bind x r (sinkCode k)
  | .jp j ps rec body k => .jp j ps rec (sinkCode body) (sinkCode k)
  | .case s alts dflt => .case s (sinkAlts alts) (sinkOpt dflt)
  | .jmp j args => .jmp j args
  | .ret a => .ret a
  | .tcall f args => .tcall f args
  | .trap => .trap

def sinkAlts : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (sinkCode b) :: sinkAlts rest

def sinkOpt : Option Code → Option Code
  | none => none
  | some c => some (sinkCode c)
end

def sinkFun (fd : Fun) : Fun :=
  { fd with body := sinkCode fd.body }

/-- Sink dead-arm constructor allocations across every function of `F`. -/
def run (F : Program) : Program :=
  { F with funs := F.funs.map sinkFun }

end IxCC.Own.Plain.Sink
