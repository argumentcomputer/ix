import IxCC.Fir.Syntax

/-! # Certified Monotone Alpha-Renaming (`IxCC.Own.Plain.AlphaRename`)

Normalizes every closed `Fir.Fun` in a `Fir.Program` so that parameters are numbered
`0, 1, ..., params.length - 1` and every binder along every path receives a strictly
increasing fresh variable ID (`Cfg.Rc.names`), updating `fd.vars` to bound all variable IDs
(`Cfg.Rc.varsBelow`).

This guarantees that any combination of `Fir → Fir` optimizations (`Sink`, `CafHoist`,
`UnboxProd`, `NatDemand`, etc.) satisfies `Cfg.Rc.checkScopedProgram` without having to
manually preserve monotone variable numbering inside every individual pass.

Total (zero `partial`, zero `sorry`) and formally proved exact-clock sound (`Sim Eq id`) in
`IxCC.Own.Plain.Proof.AlphaRename`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.AlphaRename

open IxCC.Fir

/-- Whether all variables in `a` are in `bound`. -/
def closedArg (bound : Src.NatSet) : Arg → Bool
  | .var x => bound.contains x
  | .lit _ | .erased => true

/-- Whether all variables in `as` are in `bound`. -/
def closedArgs (bound : Src.NatSet) : List Arg → Bool
  | [] => true
  | a :: rest => closedArg bound a && closedArgs bound rest

/-- Whether all variables in `r` are in `bound`. -/
def closedRhs (bound : Src.NatSet) : Rhs → Bool
  | .arg a => closedArg bound a
  | .ctor _ as | .call _ as | .prim _ as => closedArgs bound as
  | .proj x _ _ => bound.contains x

/-- Insert a list of variables into `bound`. -/
def insertVars (bound : Src.NatSet) : List Var → Src.NatSet
  | [] => bound
  | x :: xs => insertVars (bound.insert x) xs

mutual
/-- Whether every variable use in `Code` is bound by an enclosing parameter, `bind`, or `jp`. -/
def closedCode (bound : Src.NatSet) : Code → Bool
  | .bind x r body => closedRhs bound r && closedCode (bound.insert x) body
  | .jp _ ps _ b body => closedCode (insertVars bound ps) b && closedCode bound body
  | .jmp _ as | .tcall _ as => closedArgs bound as
  | .case s alts d => bound.contains s && closedAlts bound alts && closedOpt bound d
  | .ret a => closedArg bound a
  | .trap => true

def closedAlts (bound : Src.NatSet) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => closedCode bound b && closedAlts bound rest

def closedOpt (bound : Src.NatSet) : Option Code → Bool
  | none => true
  | some c => closedCode bound c
end

/-- Rename a single `Arg` using `ren`. -/
def renArg (ren : Src.NatMap Nat) : Arg → Arg
  | .var x => .var (ren.getD x 0)
  | .lit l => .lit l
  | .erased => .erased

/-- Rename a list of `Arg`s using `ren`. -/
def renArgs (ren : Src.NatMap Nat) (as : List Arg) : List Arg :=
  as.map (renArg ren)

/-- Rename an `Rhs` using `ren`. -/
def renRhs (ren : Src.NatMap Nat) : Rhs → Rhs
  | .arg a => .arg (renArg ren a)
  | .ctor c as => .ctor c (renArgs ren as)
  | .proj x ck i => .proj (ren.getD x 0) ck i
  | .call f as => .call f (renArgs ren as)
  | .prim op as => .prim op (renArgs ren as)

/-- Assign consecutive fresh IDs `next, next + 1, ...` to `ps`, returning `(newPs, ren', next')`. -/
def allocVars : List Var → Src.NatMap Nat → Nat → List Var × Src.NatMap Nat × Nat
  | [], ren, next => ([], ren, next)
  | p :: ps, ren, next =>
    let (ps', ren', next') := allocVars ps (ren.insert p next) (next + 1)
    (next :: ps', ren', next')

/-- Maximum number of arguments for a cross-function tail call (`Lir.Conv.argRegs.length = 7`). -/
def maxCrossTailArgs : Nat := 7

mutual
/-- Alpha-rename `Code` assigning strictly monotone fresh binder IDs `≥ next`, returning
`(code', maxNext)` where every variable appearing in `code'` is `< maxNext`. Also converts
any cross-function `tcall` with `> maxCrossTailArgs` arguments into `bind tmp (call f as) (ret tmp)`
so the x86 allocator's register-only tail-call convention is always respected. -/
def renCode (self : FunId) (ren : Src.NatMap Nat) (next : Nat) : Code → Code × Nat
  | .bind x r body =>
    let r' := renRhs ren r
    let (body', hi) := renCode self (ren.insert x next) (next + 1) body
    (.bind next r' body', hi)
  | .jp j ps rec b body =>
    let (ps', renB, nextB) := allocVars ps ren next
    let (b', next1) := renCode self renB nextB b
    let (body', next2) := renCode self ren next1 body
    (.jp j ps' rec b' body', next2)
  | .jmp j as => (.jmp j (renArgs ren as), next)
  | .case s alts d =>
    let s' := ren.getD s 0
    let (alts', next1) := renAlts self ren next alts
    let (d', next2) := renOpt self ren next1 d
    (.case s' alts' d', next2)
  | .ret a => (.ret (renArg ren a), next)
  | .tcall f as =>
    let as' := renArgs ren as
    if f == self || as'.length ≤ maxCrossTailArgs then (.tcall f as', next)
    else (.bind next (.call f as') (.ret (.var next)), next + 1)
  | .trap => (.trap, next)

def renAlts (self : FunId) (ren : Src.NatMap Nat) (next : Nat) : List Alt → List Alt × Nat
  | [] => ([], next)
  | .mk k b :: rest =>
    let (b', next1) := renCode self ren next b
    let (rest', next2) := renAlts self ren next1 rest
    (.mk k b' :: rest', next2)

def renOpt (self : FunId) (ren : Src.NatMap Nat) (next : Nat) : Option Code → Option Code × Nat
  | none => (none, next)
  | some c =>
    let (c', hi) := renCode self ren next c
    (some c', hi)
end

/-- Assign consecutive fresh IDs `0, 1, ...` to `fd.params`, preserving their `Rep`s. -/
def allocParams : List (Var × Rep) → Src.NatMap Nat → Nat →
    List (Var × Rep) × Src.NatMap Nat × Nat
  | [], ren, next => ([], ren, next)
  | (p, rep) :: ps, ren, next =>
    let (ps', ren', next') := allocParams ps (ren.insert p next) (next + 1)
    ((next, rep) :: ps', ren', next')

/-- Alpha-rename one function if it is closed (every variable use is bound). -/
def renameFun (self : FunId) (fd : Fun) : Fun :=
  if closedCode (insertVars .leaf (fd.params.map (·.1))) fd.body then
    let (ps', ren0, next0) := allocParams fd.params .leaf 0
    let (body', hi) := renCode self ren0 next0 fd.body
    { fd with params := ps', body := body', vars := hi }
  else fd

/-- Map a `Src.NatMap` preserving its exact trie shape while passing each entry's key. -/
def mapWithKeyAux {α β : Type} (f : Nat → α → β) : Nat → Nat → Src.NatMap α → Src.NatMap β
  | _, _, .leaf => .leaf
  | k, w, .node v z o =>
    .node (v.map (f k)) (mapWithKeyAux f k (2 * w) z) (mapWithKeyAux f (k + w) (2 * w) o)

/-- Alpha-rename every closed function in `P`, preserving `size`, `exports`, `ctors`, `known`,
and every function's parameter count. -/
def run (P : Program) : Program :=
  { P with funs := mapWithKeyAux renameFun 0 1 P.funs }

end IxCC.Own.Plain.AlphaRename
