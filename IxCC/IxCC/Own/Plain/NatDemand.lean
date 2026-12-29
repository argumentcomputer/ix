import IxCC.Fir.Syntax
import IxCC.Own.Plain.Par

/-! # Static Nat-demand immediate narrowing (`Fir → Fir`)

When an array load (`arrGet`) or constructor projection (`proj`) flows into a non-recursive
join point (e.g. Lean's lowered bounds-checked `arr[i]!`: `if i < arrSize then jmp j (arrGet arr i)
else jmp j 0`) whose body unconditionally demands that value as a `Nat` literal (via a scalar
primitive before any potentially trapping/diverging step), inserting a fresh dead scalar identity
`v_fresh := natLor x 0` right after `arrGet`/`proj` (and at entry of the join when not already
the first instruction) is 100% semantically equivalent (`Sim Eq id`):
- if `x` is a `.lit (.nat n)`, `n ||| 0 = n` succeeds with zero overflow and zero change to `x`;
- if `x` is not a `.lit (.nat _)`, the original continuation is guaranteed `.stuck` (`demandsNat_stuck`).

In `Own.Plain.Live` / `Own.Plain.Owned`, this lets `arrGet`/`proj` stay epoch-borrowed (`canBorrowProj`)
and marks `x` as an immediate (`immArgs`) before `jmp`, eliminating the wasted 7-block inline `inc`
(and unnecessary join captures) on every `arr[i]!` across all K4 benchmarks, while `Lir.Opt` DCE
eliminates the unused `v_fresh` binding.

A 64-bit word primitive (`Lam.Prim.word .w64`), a word `ofNat` and a comparison (`natBeq`, `natBle`,
`natBlt`, to which `UInt64`'s `==`, `≤`, `<` erase) do not count as a demand (`demandsTagged`). Their
operand can be a raw 64-bit word (a limb loaded from a packed `UInt64` array), which they read as it
is, while the guard, a `Nat` primitive, is lowered with a check that the word is below `2^63` and
stops on a full limb. A narrower word primitive (8, 16 or 32 bits) other than `ofNat` still counts:
its operands are below `2^32` whenever it proceeds (`Lam.wordSem`), so the guard never stops there and
keeps its immediate marking (BLAKE3's `UInt32` loads). An arithmetic `Nat` primitive needs its
operand as a tagged `Nat` anyway, so the guard there only moves that check earlier. Counting fewer
demands only removes guards, so `demandsNat_stuck` keeps its statement.

Every function here is total (zero `partial`, zero `sorry`) and formally proved sound in
`IxCC.Own.Plain.Proof.NatDemand`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.NatDemand

open IxCC.Fir

/-- Whether variable `x` occurs in `a`. -/
def argHas (x : Nat) : Arg → Bool
  | .var y => y == x
  | _ => false

/-- Whether variable `x` occurs in `as`. -/
def argsHas (x : Nat) : List Arg → Bool
  | [] => false
  | a :: rest => argHas x a || argsHas x rest

/-- Whether all elements of `xs` are pairwise distinct. -/
def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- Maximum variable ID in an `Arg`. -/
def maxArgVar : Arg → Nat
  | .var x => x
  | _ => 0

/-- Maximum variable ID in a list of `Arg`s. -/
def maxArgsVar : List Arg → Nat
  | [] => 0
  | a :: rest => Nat.max (maxArgVar a) (maxArgsVar rest)

/-- Maximum variable ID in an `Rhs`. -/
def maxRhsVar : Rhs → Nat
  | .arg a => maxArgVar a
  | .ctor _ as | .call _ as | .prim _ as => maxArgsVar as
  | .proj x _ _ => x

mutual
/-- Maximum variable ID occurring anywhere (bound or free) in `Code`. -/
def maxCodeVar : Code → Nat
  | .bind x r body => Nat.max x (Nat.max (maxRhsVar r) (maxCodeVar body))
  | .jp _ ps _ b body =>
    Nat.max (ps.foldl Nat.max 0) (Nat.max (maxCodeVar b) (maxCodeVar body))
  | .jmp _ as | .tcall _ as => maxArgsVar as
  | .case x alts d => Nat.max x (Nat.max (maxAltsVar alts) (maxOptVar d))
  | .ret a => maxArgVar a
  | .trap => 0

def maxAltsVar : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => Nat.max (maxCodeVar b) (maxAltsVar rest)

def maxOptVar : Option Code → Nat
  | none => 0
  | some c => maxCodeVar c
end

/-- Fresh variable base strictly above all parameters and body variables of `fd`. -/
def freshBase (fd : Fun) : Nat :=
  Nat.max (fd.params.foldl (fun acc p => Nat.max acc p.1) 0) (maxCodeVar fd.body) + 1

/-- Whether `r` is a non-call, non-trapping RHS (its evaluation can only return `.ok _` or `.stuck`). -/
def rhsPureNoTrap : Rhs → Bool
  | .arg _ | .ctor _ _ | .proj _ _ _ => true
  | .prim op _ => !op.isArr || op == .arr .size
  | .call _ _ => false

/-- Whether `r` followed by `body` is eligible for immediate `Nat`-demand narrowing:
`arrGet` anywhere, or a constructor projection `.proj` immediately feeding `.jmp` (which
never splits a contiguous `.proj` chain used by FBIP `reset`/`reuse`). -/
def rhsIsBorrowFor (r : Rhs) (body : Code) : Bool :=
  match r with
  | .prim (.arr .get) _ => true
  | .proj _ _ _ => match body with | .jmp _ _ => true | _ => false
  | _ => false

/-- Whether a primitive reading a value demands it as a tagged `Nat`: a `Nat` arithmetic or bitwise
operation, or a word operation narrower than 64 bits other than `ofNat` (its operands are then below
`2^32`). A 64-bit word operation, `ofNat` (whose operand is any `Nat`) and a comparison read a raw
64-bit word as it is; an array operation is not a scalar demand. -/
def demandsTagged : Lam.Prim → Bool
  | .word .w64 _ | .word _ .ofNat | .arr .. | .natBeq | .natBle | .natBlt => false
  | _ => true

/-- Whether position `i` with `mask[i] = true` receives `.var x` in `as`. -/
def maskArgHas (x : Nat) : List Bool → List Arg → Bool
  | true :: ms, .var y :: as => (y == x) || maskArgHas x ms as
  | _ :: ms, _ :: as => maskArgHas x ms as
  | _, _ => false

mutual
/-- Conservative static analysis: returns `true` only if evaluating `code` under any environment
where `x` is not `.lit (.nat _)` (and every non-recursive join `j` in `J` demands its masked
parameters as `Nat`s) is guaranteed to evaluate to `.stuck`. The demand is a `Nat` primitive
reading `x` that `demandsTagged`; a word primitive or a comparison reading `x` is passed over like
any pure binding. -/
def demandsNat (J : Src.NatMap (List Bool)) (x : Nat) : Code → Bool
  | .bind y r body =>
    match r with
    | .prim op as =>
      if demandsTagged op && argsHas x as then true
      else if y != x && rhsPureNoTrap r then demandsNat J x body
      else false
    | _ =>
      if y != x && rhsPureNoTrap r then demandsNat J x body
      else false
  | .jp j ps rec b body =>
    if !rec && allDistinct ps then
      let mask := ps.map (fun p => demandsNat J p b)
      demandsNat (J.insert j mask) x body
    else
      demandsNat (J.erase j) x body
  | .jmp j as =>
    match J.get? j with
    | none => false
    | some mask => maskArgHas x mask as
  | .case _ alts d =>
    demandsNatAlts J x alts && demandsNatOpt J x d
  | .ret _ | .tcall _ _ | .trap => false

def demandsNatAlts (J : Src.NatMap (List Bool)) (x : Nat) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => demandsNat J x b && demandsNatAlts J x rest

def demandsNatOpt (J : Src.NatMap (List Bool)) (x : Nat) : Option Code → Bool
  | none => true
  | some c => demandsNat J x c
end

/-- Whether `code` already begins with a scalar primitive reading `x` (so `canBorrowProj` already
succeeds and no identity guard is needed). -/
def alreadyScalarUse (x : Nat) : Code → Bool
  | .bind _ (.prim op as) _ => !op.isArr && argsHas x as
  | _ => false

/-- Prepend dead `v_fresh := natLor p 0` guards for join parameters demanded as `Nat`s when not
already immediately read by a scalar primitive in `origBody`. -/
def wrapNatGuards : List Var → List Bool → Code → Code → Nat → Code × Nat
  | [], _, _, body', nv => (body', nv)
  | _, [], _, body', nv => (body', nv)
  | p :: ps, m :: ms, origBody, body', nv =>
    let (inner, nv1) := wrapNatGuards ps ms origBody body' nv
    if m && !alreadyScalarUse p origBody then
      (.bind nv1 (.prim .natLor [.var p, .lit (.nat 0)]) inner, nv1 + 1)
    else
      (inner, nv1)

mutual
/-- Insert `v_fresh := natLor x 0` guards after borrowed loads (`arrGet`/`proj`) whose result is
unconditionally demanded as a `Nat`, and at non-recursive join entries whose parameters are
demanded as `Nat`s. Every inserted binder receives a distinct fresh variable `≥ nextV`. -/
def insertGuards (J : Src.NatMap (List Bool)) (nextV : Nat) : Code → Code × Nat
  | .bind x r body =>
    let (body', nv1) := insertGuards J nextV body
    if rhsIsBorrowFor r body && !alreadyScalarUse x body && demandsNat J x body then
      (.bind x r (.bind nv1 (.prim .natLor [.var x, .lit (.nat 0)]) body'), nv1 + 1)
    else
      (.bind x r body', nv1)
  | .jp j ps rec b body =>
    let Jb := if rec then J.erase j else J
    let (b', nv1) := insertGuards Jb nextV b
    if !rec && allDistinct ps then
      let mask := ps.map (fun p => demandsNat J p b)
      let (b'', nv2) := wrapNatGuards ps mask b b' nv1
      let (body', nv3) := insertGuards (J.insert j mask) nv2 body
      (.jp j ps rec b'' body', nv3)
    else
      let (body', nv2) := insertGuards (J.erase j) nv1 body
      (.jp j ps rec b' body', nv2)
  | .case s alts d =>
    let (alts', nv1) := insertGuardsAlts J nextV alts
    let (d', nv2) := insertGuardsOpt J nv1 d
    (.case s alts' d', nv2)
  | .jmp j as => (.jmp j as, nextV)
  | .ret a => (.ret a, nextV)
  | .tcall f as => (.tcall f as, nextV)
  | .trap => (.trap, nextV)

def insertGuardsAlts (J : Src.NatMap (List Bool)) (nextV : Nat) : List Alt → List Alt × Nat
  | [] => ([], nextV)
  | .mk k b :: rest =>
    let (b', nv1) := insertGuards J nextV b
    let (rest', nv2) := insertGuardsAlts J nv1 rest
    (.mk k b' :: rest', nv2)

def insertGuardsOpt (J : Src.NatMap (List Bool)) (nextV : Nat) : Option Code → Option Code × Nat
  | none => (none, nextV)
  | some c =>
    let (c', nv1) := insertGuards J nextV c
    (some c', nv1)
end

/-- Transform one function body, updating `fd.vars` to bound all inserted guard binders. -/
def transformFun (fd : Fun) : Fun :=
  let (body', nv) := insertGuards .leaf (freshBase fd) fd.body
  { fd with body := body', vars := Nat.max fd.vars nv }

/-- Transform every function in `P` while preserving `size`, `exports`, `ctors`, `known`, and
all function signatures. -/
def run (P : Program) : Program :=
  { P with funs := P.funs.map transformFun }

/-- Deterministic `workers`-way parallel `NatDemand.run`. -/
def runPar (workers : Nat) (P : Program) : Program :=
  { P with funs := Par.parMapNatMap workers (fun fd => fd.vars + 1) transformFun P.funs }

theorem run_par_eq (workers : Nat) (P : Program) : runPar workers P = run P := by
  unfold runPar run
  rw [Par.parMapNatMap_eq]

end IxCC.Own.Plain.NatDemand
