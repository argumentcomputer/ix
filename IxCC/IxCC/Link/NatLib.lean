import IxCC.Link.Image
import IxCC.Fir.Semantics
import IxCC.Sem.Simulation

/-! # The `Nat` library unit and its two hypotheses (`IxCC.Link.NatLib`)

Design note: `plans/ONE-PIPELINE.md`, sections 4.3, 4.4 and 4.6; decision D6 (a), as amended by the
lead's ruling on design issue D-N3-1 (`notes/nat-link.md`).

The unit is a `Fir` program with an entry table (`NatLib`, the `UnitImage` of `IxCC.Link.Image`).
Linking it needs two **named hypotheses** about the one pinned image. Neither is an axiom: theorems
take them as premises, and the owner decides at merge time whether they enter the trust ledger.

* **`NatLib.Spec`** (partial correctness and safety, the design's statement): at `Fir`'s evaluator,
  whatever an entry returns on literals is `Lam.Prim.sem`'s result, and an entry never goes wrong.
  An equation between `Nat` functions: no limb, cell or tag occurs in it.
* **`NatLib.TotalBig`** (termination of the slow paths as they run natively): every entry answers
  under the *instrumented* semantics `Instr.run (slowHook L)`, in which a `Nat` primitive whose
  operands or result reach `2^63` is a charged call of the unit's own entry for it, exactly as the
  native code takes its cold slow path. It mentions the threshold `2^63`; no limb, cell or tag.

`Spec` alone does not suffice (D-N3-1): `Sem.Behaviour.Refines` lets the target fail for a resource
but not diverge where the source answers, and a `Nat` primitive is exact and free at `Fir` while its
native slow path runs the unit. Nor does termination at plain `Fir`: inside the unit, its own `Nat`
primitives also take slow paths into the unit, which plain `Fir` computes exactly; an entry
`add a b := a + b` answers at `Fir` and recurses forever natively. `TotalBig` is about the native
call structure, and only that. It holds of the real library when `toLimbs`/`ofLimbs` are
primitives (lane N0); with their reference bodies it is false (they divide and multiply the big
operand, which calls `div`/`mul`, which call `toLimbs`, …).

**How the differential tests them.** The 105,000-case native differential runs each entry of the
linked, natively compiled unit on its corpus of literal pairs and compares the printed result with
Lean's `Nat` operation (GMP-backed). A case passes when the native run returns, within its time
bound, the value Lean computes. A passing case is an instance of `Spec` (the value) and of
`TotalBig` (the native run returned, so the instrumented run, whose calls are the native calls,
answers), provided the native fast path is taken exactly when `slowNeeded` is false (lane N2's
obligation, so that the native call tree is the instrumented one). A case that fails by timeout
refutes `TotalBig`; by a wrong value, `Spec`.
-/

set_option autoImplicit false

namespace IxCC.Link

open IxCC.Fir
open IxCC.Sem (Result)

/-- **The `Nat` library unit**: its `Fir` image with the entry table. -/
abbrev NatLib := UnitImage

/-- A primitive's result as a `Fir` value of program `P`. -/
def primVal (P : Program) : Src.PrimResult → Option Val
  | .nat n => some (.lit (.nat n))
  | .bool b => boolVal P b

/-- Literal arguments. -/
def natArgsOf (ns : List Nat) : List Val := ns.map fun n => .lit (.nat n)

/-- **The library's contract** (rule R4), at `Fir`'s evaluator, for every primitive the unit has an
entry for and all naturals: whatever the entry returns is the primitive's exact result, and the
entry never goes wrong (stuck or a trap). -/
def NatLib.Spec (L : NatLib) : Prop :=
  ∀ (op : Lam.Prim) (g : FunId) (ns : List Nat) (r : Src.PrimResult),
    L.entry op = some g → op.sem ns = some r →
    (∀ k v, run L.prog k g (natArgsOf ns) = .ok v → primVal L.prog r = some v) ∧
      ∀ k, ¬ (run L.prog k g (natArgsOf ns)).GoesWrong

/-! ## The instrumented semantics

`Instr.eval hook` is `Fir.eval` except at a primitive: when `hook op vs = some g`, the primitive is
evaluated as a call of function `g` (charged, as every call is); otherwise as `Fir.eval` evaluates
it. With `hook = fun _ _ => none` it is `Fir.eval`. -/

namespace Instr

/-- Where a primitive runs as a call. -/
abbrev Hook := Lam.Prim → List Val → Option FunId

mutual

def eval (hook : Hook) (P : Program) (k : Nat) (ρ : Env) (J : List JEntry) (c : Code) :
    Result Val :=
  match c with
  | .bind x (.call f as) c' =>
    match evalArgs ρ as with
    | some vs =>
      match evalCall hook P k f vs with
      | .ok v => eval hook P k (ρ.insert x v) J c'
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .bind x (.prim op as) c' =>
    match evalArgs ρ as with
    | some vs =>
      match hook op vs with
      | some g =>
        match evalCall hook P k g vs with
        | .ok v => eval hook P k (ρ.insert x v) J c'
        | .timeout => .timeout
        | .resource r => .resource r
        | .trap => .trap
        | .stuck => .stuck
      | none =>
        match primResult P op vs with
        | .ok v => eval hook P k (ρ.insert x v) J c'
        | .timeout => .timeout
        | .resource r => .resource r
        | .trap => .trap
        | .stuck => .stuck
    | none => .stuck
  | .bind x r c' =>
    match evalRhs P ρ r with
    | .ok v => eval hook P k (ρ.insert x v) J c'
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .jp j ps r b c' =>
    eval hook P k ρ
      ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := r } :: J) c'
  | .jmp j as =>
    match _h : lookupJ j J, evalArgs ρ as with
    | some (e, rest), some vs =>
      if vs.length = e.params.length then
        if _hc : e.charged then
          match k with
          | 0 => .timeout
          | k + 1 => eval hook P k (bindAll e.env e.params vs) (e.after rest) e.body
        else eval hook P k (bindAll e.env e.params vs) (e.after rest) e.body
      else .stuck
    | _, _ => .stuck
  | .case x alts d =>
    match ρ.get? x with
    | some v =>
      match v.asCtor P.known with
      | some (key, _) => evalAlts hook P k ρ J key alts d
      | none => .stuck
    | none => .stuck
  | .ret a => Result.ofOption (a.eval ρ)
  | .tcall f as =>
    match evalArgs ρ as with
    | some vs => evalCall hook P k f vs
    | none => .stuck
  | .trap => .trap
termination_by (k, c.size + jweight J)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       have hw := lookupJ_weight j _h
       rw [JEntry.jweight_after]
       simp only [JEntry.weight, _hc, Bool.false_eq_true, ↓reduceIte] at hw
       simp only [Code.size]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]
       omega)
    | (apply Prod.Lex.right
       simp only [Code.size]
       omega)

def evalAlts (hook : Hook) (P : Program) (k : Nat) (ρ : Env) (J : List JEntry)
    (key : Key.CtorKey) (alts : List Alt) (d : Option Code) : Result Val :=
  match alts with
  | [] =>
    match d with
    | some c => eval hook P k ρ J c
    | none => .stuck
  | .mk key' body :: rest =>
    if key' = key then eval hook P k ρ J body else evalAlts hook P k ρ J key rest d
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

def evalCall (hook : Hook) (P : Program) (k : Nat) (f : FunId) (vs : List Val) : Result Val :=
  match P.fun? f with
  | some fd =>
    if vs.length = fd.params.length then
      match k with
      | 0 => .timeout
      | k + 1 => eval hook P k (bindAll .leaf (fd.params.map (·.1)) vs) [] fd.body
    else .stuck
  | none => .stuck
termination_by (k, 0)

end

/-- Run function `f` under the instrumented semantics. -/
def run (hook : Hook) (P : Program) (k : Nat) (f : FunId) (args : List Val) : Result Val :=
  evalCall hook P k f args

end Instr

/-- The native representation's threshold: a `Nat` below it is a tagged immediate. -/
def natImmLimit : Nat := 2 ^ 63

/-- **Whether a `Nat` primitive takes its slow path**: an operand or the result reaches `2^63`.
The native fast path must be taken exactly when this is false (lane N2). -/
def slowNeeded (op : Lam.Prim) (ns : List Nat) : Bool :=
  !(ns.all fun n => decide (n < natImmLimit)) ||
    match op.sem ns with
    | some (.nat n) => decide (natImmLimit ≤ n)
    | _ => false

/-- The instrumented semantics' hook for a unit: a primitive with an entry, on literal arguments
where it is defined and that need the slow path, is a call of that entry. -/
def slowHook (L : NatLib) : Instr.Hook := fun op vs =>
  match natArgs vs with
  | some ns => if slowNeeded op ns && (op.sem ns).isSome then L.entry op else none
  | none => none

/-- **The slow paths answer**: every entry, on literals where its primitive is defined, returns
under the instrumented semantics, where the unit's own big primitives call its entries as the
native code does. -/
def NatLib.TotalBig (L : NatLib) : Prop :=
  ∀ (op : Lam.Prim) (g : FunId) (ns : List Nat) (r : Src.PrimResult),
    L.entry op = some g → op.sem ns = some r →
    ∃ k v, Instr.run (slowHook L) L.prog k g (natArgsOf ns) = .ok v

/-! ## The entry table the slow path names -/

/-- The `Nat` primitives that have a slow path, with the library constant implementing each
(`IxCC.BigNat.NatEntry`). -/
def natEntryConsts : List (Lam.Prim × String) :=
  [ (.natAdd, "IxCC.BigNat.NatEntry.add"), (.natSub, "IxCC.BigNat.NatEntry.sub")
  , (.natPred, "IxCC.BigNat.NatEntry.pred"), (.natMul, "IxCC.BigNat.NatEntry.mul")
  , (.natDiv, "IxCC.BigNat.NatEntry.div"), (.natMod, "IxCC.BigNat.NatEntry.mod")
  , (.natPow, "IxCC.BigNat.NatEntry.pow"), (.natGcd, "IxCC.BigNat.NatEntry.gcd")
  , (.natBeq, "IxCC.BigNat.NatEntry.beq"), (.natBle, "IxCC.BigNat.NatEntry.ble")
  , (.natBlt, "IxCC.BigNat.NatEntry.blt"), (.natLand, "IxCC.BigNat.NatEntry.land")
  , (.natLor, "IxCC.BigNat.NatEntry.lor"), (.natXor, "IxCC.BigNat.NatEntry.xor")
  , (.natShl, "IxCC.BigNat.NatEntry.shiftLeft"), (.natShr, "IxCC.BigNat.NatEntry.shiftRight") ]

/-- The function of the linked program implementing primitive `op`'s slow path: the unit's entry,
moved to `base` (the program's own function count). -/
def slowFn (base : Nat) (L : NatLib) (op : Lam.Prim) : Option FunId :=
  (L.entry op).map (base + ·)

end IxCC.Link
