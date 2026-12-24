import IxCC.Own.Plain.Sink

/-! # Certified `UInt*.toNat` comparison & narrowing fusion (`IxCC.Own.Plain.WordToNatFuse`)

A pure, total, directly-proved `Fir.Program → Fir.Program` pass run in `Own.Plain.FirOpt`
that eliminates redundant `t := .prim (.word w .toNat) [.var u]` conversions whose result
`t` is used exclusively in operations that natively read raw fixed-width words without boxing:

* `Nat` comparisons (`natBeq`, `natBle`, `natBlt`, binary), which `Rt.NatCells.LowerRaw`
  lowers directly to a single raw 64-bit comparison (`compareReadsRaw`) with zero
  `checked64Cells` leaf allocations and zero `decRef` calls;
* Fixed-width narrowing/conversion (`word w' .ofNat`, unary), which `Rt.NatCells.LowerRaw`
  lowers directly via `toRawLow`;
* Dead `word w .toNat` bindings whose result is unused in the continuation.

When `t := .prim (.word w .toNat) [.var u]` precedes `k`, `canFuseCode t u k = true` verifies
that `t` occurs free in `k` only inside fusible primitive argument lists and never crosses a
rebinding of `u`. In that case the binding is dropped and every free occurrence of `.var t`
inside those primitive argument lists is replaced by `.var u`.

Soundness (`IxCC.Own.Plain.Proof.WordToNatFuse`) proves exact-clock refinement
(`Sim Eq id`, since `wordSem w .toNat [n]` either returns `.ok (.lit (.nat n))` identically
or `.stuck`, which refines any target outcome) and preserves `size`, `exports`, `ctors`,
`known`, and `params`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.WordToNatFuse

open IxCC.Fir (Var Arg Rhs Code Alt Fun Program)
open IxCC.Own.Plain.Sink (argHas argsHas rhsHas freeInCode)

/-- Whether primitive `op` on arguments `as` can safely read a raw word operand directly in
both plain-RC and `--nat-cells` lowering without triggering `wordBoxingRefusal` or
`bigLitTagged`: binary `Nat` comparisons (`natBeq`, `natBle`, `natBlt`) and unary word
`ofNat`. -/
def isFusePrim : Lam.Prim → List Arg → Bool
  | .natBeq, [_, _] | .natBle, [_, _] | .natBlt, [_, _] => true
  | .word _ .ofNat, [_] => true
  | _, _ => false

/-- Replace `.var t` with `.var u` in a single argument. -/
def substArg (t u : Var) : Arg → Arg
  | .var y => if y == t then .var u else .var y
  | a => a

/-- Replace `.var t` with `.var u` across an argument list. -/
def substArgs (t u : Var) : List Arg → List Arg
  | [] => []
  | a :: as => substArg t u a :: substArgs t u as

/-- Whether `r` may appear in the scope of a fused `t := word .toNat u`: either `r` is a
fusible primitive (whose occurrences of `t` will be rewritten to `u`), or `r` does not
mention `t`. -/
def canFuseRhs (t : Var) : Rhs → Bool
  | .prim op as => if isFusePrim op as then true else !argsHas t as
  | r => !rhsHas t r

mutual
/-- Whether every free occurrence of `t` in `c` appears only as an argument of a fusible
primitive (`isFusePrim`) and never after a rebinding of `u`. -/
def canFuseCode (t u : Var) : Code → Bool
  | .bind x r k =>
    canFuseRhs t r &&
      (if x == t then true
       else if x == u then !freeInCode t k
       else canFuseCode t u k)
  | .jp _ ps _ b k =>
    (if ps.contains t then true
     else if ps.contains u then !freeInCode t b
     else canFuseCode t u b) &&
    canFuseCode t u k
  | .jmp _ as => !argsHas t as
  | .case x alts d => (x != t) && canFuseAlts t u alts && canFuseOpt t u d
  | .ret a => !argHas t a
  | .tcall _ as => !argsHas t as
  | .trap => true

def canFuseAlts (t u : Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => canFuseCode t u b && canFuseAlts t u rest

def canFuseOpt (t u : Var) : Option Code → Bool
  | none => true
  | some c => canFuseCode t u c
end

/-- Substitute `.var t` → `.var u` in a fusible primitive RHS, leaving other RHS forms
unchanged. -/
def substRhs (t u : Var) : Rhs → Rhs
  | .prim op as => if isFusePrim op as then .prim op (substArgs t u as) else .prim op as
  | r => r

mutual
/-- Substitute `.var t` → `.var u` inside fusible primitives in `c`, stopping at any binding
that shadows `t` or `u`. -/
def substCode (t u : Var) : Code → Code
  | .bind x r k =>
    let r' := substRhs t u r
    let k' := if x == t || x == u then k else substCode t u k
    .bind x r' k'
  | .jp j ps rec b k =>
    let b' := if ps.contains t || ps.contains u then b else substCode t u b
    .jp j ps rec b' (substCode t u k)
  | .case x alts d => .case x (substAlts t u alts) (substOpt t u d)
  | c => c

def substAlts (t u : Var) : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (substCode t u b) :: substAlts t u rest

def substOpt (t u : Var) : Option Code → Option Code
  | none => none
  | some c => some (substCode t u c)
end

mutual
/-- Bottom-up elimination of fusible `t := .prim (.word w .toNat) [.var u]` bindings. -/
def fuseCode : Code → Code
  | .bind x (.prim (.word w .toNat) [.var u]) k =>
    let k' := fuseCode k
    if canFuseCode x u k' then substCode x u k'
    else .bind x (.prim (.word w .toNat) [.var u]) k'
  | .bind x r k => .bind x r (fuseCode k)
  | .jp j ps rec b k => .jp j ps rec (fuseCode b) (fuseCode k)
  | .case x alts d => .case x (fuseAlts alts) (fuseOpt d)
  | c => c

def fuseAlts : List Alt → List Alt
  | [] => []
  | .mk key b :: rest => .mk key (fuseCode b) :: fuseAlts rest

def fuseOpt : Option Code → Option Code
  | none => none
  | some c => some (fuseCode c)
end

/-- Transform one FIR function, preserving parameters, contracts, and variable bound. -/
def fuseFun (fd : Fun) : Fun :=
  { fd with body := fuseCode fd.body }

/-- Run `WordToNatFuse` across every function in a FIR program. -/
def run (P : Program) : Program :=
  { P with funs := P.funs.map fuseFun }

end IxCC.Own.Plain.WordToNatFuse
