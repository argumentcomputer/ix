import IxCC.Own.Syntax
import IxCC.Own.Heap

/-! # Own semantics

The clocked big-step semantics of Own over the abstract heap, with the allocation policy as an
argument (`AllocPol`). It charges exactly where Fir does: function entry, tail calls and
recursive jumps, with the same depth clock and the same join-point stack
discipline (`Fir.Semantics`), so an Own program and its erasure run in lock
step, `timeout` included.

* `alloc c args κ`: a field-less `c` gives `ctor0 c` and no cell;
  otherwise a fresh cell `live 1 dyn` under `.rc` and `live 1 static` under
  `.immortal`. The kind is recorded and unused.
* `proj` and `case` read a live cell, a field-less constructor or a `Nat`
  literal as a constructor; a dead cell, □ or a closure-free mismatch is
  stuck.
* `prim` is exact on `Nat`; Boolean results are the pinned field-less
  constructors. A binding of an array primitive is evaluated by `eval` (`arrStep`):
  `Src.ArrOp.eval` over the heap, the result placed in a cell; `evalRhs` has no
  array case. Own never returns `resource` (its heap is unbounded).

Never evaluated on the recheck path (D17). -/

namespace IxCC.Own

open IxCC.Sem (Result)
open IxCC.Fir (Var FunId JoinId Arg)

variable {nc : Bool}

abbrev Env := Src.NatMap RVal

def evalArg (ρ : Env) : Arg → Option RVal
  | .var x => ρ.get? x
  | .lit l => some (.lit l)
  | .erased => some .erased

def evalArgs (ρ : Env) : List Arg → Option (List RVal)
  | [] => some []
  | a :: as =>
    match evalArg ρ a, evalArgs ρ as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def bindAll (ρ : Env) : List Var → List RVal → Env
  | x :: xs, v :: vs => bindAll (ρ.insert x v) xs vs
  | _, _ => ρ

def natArgs : List RVal → Option (List Nat)
  | [] => some []
  | .lit (.nat n) :: vs => (natArgs vs).map (n :: ·)
  | _ => none

def Program.tables (P : Program) : Tables := { ctors := P.ctors, known := P.known }

/-- A field-less constructor as an immediate. -/
def ctor0Of (T : Tables) (c : Key.CtorKey) : Option RVal :=
  match Fir.CtorInfo.ofKey T.ctors c with
  | some info => if info.fieldless then some (.ctor0 info) else none
  | none => none

def primResult (T : Tables) (p : Lam.Prim) (vs : List RVal) : Result RVal :=
  match natArgs vs with
  | some ns =>
    match p.sem ns with
    | some (.nat n) => .ok (.lit (.nat n))
    | some (.bool b) =>
      match (if b then T.known.boolTrue else T.known.boolFalse) with
      | some c => Result.ofOption (ctor0Of T c)
      | none => .stuck
    | none => .stuck
  | none => .stuck

/-- A right-hand side other than a call. -/
def evalRhs (pol : AllocPol) (T : Tables) (ρ : Env) (H : Heap nc) : Rhs → Result (RVal × Heap nc)
  | .fir (.arg a) =>
    match evalArg ρ a with
    | some v => .ok (v, H)
    | none => .stuck
  | .fir (.prim op as) =>
    match evalArgs ρ as with
    | some vs => (primResult T op vs).map (·, H)
    | none => .stuck
  | .fir _ => .stuck
  | .alloc c as _ =>
    match evalArgs ρ as with
    | some vs =>
      if vs.length = c.arity then
        if c.fieldless then .ok (.ctor0 c, H) else .ok (H.alloc pol { ctor := c, fields := vs })
      else .stuck
    | none => .stuck
  | .proj x c i =>
    match ρ.get? x with
    | some v =>
      match v.asCtor T.known H with
      | some (c', fs) => if c' = c then (Result.ofOption fs[i]?).map (·, H) else .stuck
      | none => .stuck
    | none => .stuck

/-! ## Array primitives (the code evaluator `eval`)

An array is a cell under `Fir.arrInfo n` holding its elements, or the field-less immediate
`ctor0 (Fir.arrInfo 0)` when empty. An array primitive is `Src.ArrOp.eval` over *pending* values
(`PVal`: an Own value, or an array not yet placed in the heap, `pmodel`), then the result is placed
in the heap (`PVal.place`). This lives in `eval`, not in `evalRhs`: `evalRhs`, which Cfg's
instructions and the reference-counted route run, has no array case (an array primitive is stuck
there, as `primResult`). -/

/-- An array's elements in the heap: a live cell under the reserved key, or a field-less array. In
the big-`Nat` mode a natural's leaf cell (`natCell?`, whose constructor info `natInfo` has the
same key) is not an array: it reads back as a literal (`toFir`), so it is not one at `Fir` either. -/
def RVal.asArr : {nc : Bool} → Heap nc → RVal → Option (List RVal)
  | false, H, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) => if b.ctor.key = .arr then some b.fields else none
    | _ => none
  | true, H, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ m b) => if b.ctor.key = .arr ∧ natCell? m b = none then some b.fields else none
    | _ => none
  | _, _, .ctor0 c => if c.key = .arr then some [] else none
  | _, _, _ => none

/-- `asArr` at a location, in either mode: a live array cell's elements (in the big-`Nat` mode, not
a natural's leaf cell). -/
theorem RVal.asArr_loc (H : Heap nc) (ℓ : Nat) :
    RVal.asArr H (.loc ℓ) =
      match H.cell? ℓ with
      | some (.live _ m b) =>
        if b.ctor.key = .arr ∧ natCellAt nc m b = none then some b.fields else none
      | _ => none := by
  cases nc with
  | false =>
    cases hc : H.cell? ℓ with
    | none => simp [RVal.asArr, hc]
    | some c => cases c <;> simp [RVal.asArr, natCellAt, hc]
  | true =>
    cases hc : H.cell? ℓ with
    | none => simp [RVal.asArr, hc]
    | some c =>
      cases c with
      | dead => simp [RVal.asArr, hc]
      | live r m b => simp only [RVal.asArr, hc] <;> rfl

/-- Read a finite boxed `List` constructor spine in heap `H` under pinned `nilCtor`/`consCtor`
with depth fuel `fuel`. -/
def RVal.asListAux (nilCtor consCtor : Fir.CtorInfo) (H : Heap nc) : Nat → RVal → Option (List RVal)
  | _, .ctor0 c => if c = nilCtor then some [] else none
  | fuel + 1, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) =>
      if b.ctor = nilCtor && b.fields.isEmpty then some []
      else if b.ctor = consCtor then
        match b.fields with
        | [hd, tl] => (RVal.asListAux nilCtor consCtor H fuel tl).map (hd :: ·)
        | _ => none
      else none
    | _ => none
  | _, _ => none

/-- Read a finite boxed `List` constructor spine in heap `H` under pinned `nilCtor`/`consCtor`. -/
def RVal.asList (nilCtor consCtor : Fir.CtorInfo) (H : Heap nc) (v : RVal) : Option (List RVal) :=
  RVal.asListAux nilCtor consCtor H (H.size + 1) v

/-- A value an array primitive computes before it is placed: an Own value, a pending array, or a
pending boxed `List` of pending values. -/
inductive PVal where
  | val (v : RVal)
  | arr (xs : List PVal)
  | list (xs : List PVal)
  deriving Inhabited

/-- A pending value as a natural: a literal, or in the big-`Nat` mode a natural's leaf cell
(`RVal.natIn`). -/
def PVal.asNat : {nc : Bool} → Heap nc → PVal → Option Nat
  | _, _, .val (.lit (.nat n)) => some n
  | true, H, .val (.loc ℓ) =>
    match H.cell? ℓ with
    | some (.live _ m b) => natCell? m b
    | _ => none
  | _, _, _ => none

/-- A pending Own value as a natural is the value's (`RVal.natIn`), in either mode. -/
theorem PVal.asNat_val (H : Heap nc) (v : RVal) : PVal.asNat H (.val v) = v.natIn H := by
  cases v with
  | loc ℓ =>
    rw [RVal.natIn_loc]
    cases nc with
    | false =>
      cases hc : H.cell? ℓ with
      | none => simp [PVal.asNat]
      | some c => cases c <;> simp [PVal.asNat]
    | true =>
      cases hc : H.cell? ℓ with
      | none => simp [PVal.asNat, hc]
      | some c => cases c <;> simp [PVal.asNat, hc]
  | lit l => cases l <;> simp [PVal.asNat, RVal.natIn]
  | ctor0 _ => simp [PVal.asNat, RVal.natIn]
  | erased => simp [PVal.asNat, RVal.natIn]

def PVal.asArr (H : Heap nc) : PVal → Option (List PVal)
  | .val v => (v.asArr H).map (·.map .val)
  | .arr xs => some xs
  | .list _ => none

def PVal.asList (nilCtor consCtor : Fir.CtorInfo) (H : Heap nc) : PVal → Option (List PVal)
  | .val v => (v.asList nilCtor consCtor H).map (·.map .val)
  | .list xs => some xs
  | .arr _ => none

/-- The array primitives' value model over pending values in heap `H`, parameterized by optional
pinned `List` constructors `lc`. -/
def pmodel (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) : Sem.ValModel PVal where
  nat n := .val (.lit (.nat n))
  asNat := PVal.asNat H
  arr := .arr
  asArr := PVal.asArr H
  list := match lc with
    | some _ => .list
    | none => fun _ => .val .erased
  asList := match lc with
    | some (nilC, consC) => PVal.asList nilC consC H
    | none => fun _ => none

/-- Allocate a boxed `List` spine for placed element values `xs` under policy `pol`. -/
def placeListSpine (pol : AllocPol) (nilC consC : Fir.CtorInfo) (H : Heap nc) : List RVal → RVal × Heap nc
  | [] => (.ctor0 nilC, H)
  | x :: xs =>
    let r := placeListSpine pol nilC consC H xs
    r.2.alloc pol { ctor := consC, fields := [x, r.1] }

mutual

/-- Place a pending value in the heap: an array becomes a cell under `Fir.arrInfo n` (the empty
one the immediate `ctor0 (Fir.arrInfo 0)`), and a pending `List` allocates its boxed `cons` spine,
with elements placed first. -/
def PVal.place (pol : AllocPol) (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) :
    PVal → RVal × Heap nc
  | .val v => (v, H)
  | .arr xs =>
    let r := PVal.placeList pol H lc xs
    if r.1.isEmpty then (.ctor0 (Fir.arrInfo 0), r.2)
    else r.2.alloc pol { ctor := Fir.arrInfo r.1.length, fields := r.1 }
  | .list xs =>
    match lc with
    | some (nilC, consC) =>
      let r := PVal.placeList pol H lc xs
      placeListSpine pol nilC consC r.2 r.1
    | none => (.erased, H)

def PVal.placeList (pol : AllocPol) (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) :
    List PVal → List RVal × Heap nc
  | [] => ([], H)
  | x :: xs =>
    let a := PVal.place pol H lc x
    let b := PVal.placeList pol a.2 lc xs
    (a.1 :: b.1, b.2)

end

/-- An array primitive on Own values: `Src.ArrOp.eval` over the heap's arrays/lists, then the
result placed. -/
def arrStep (pol : AllocPol) (H : Heap nc) (op : Src.ArrOp) (vs : List RVal)
    (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) : Result (RVal × Heap nc) :=
  (op.eval (pmodel H lc) (vs.map .val)).map (PVal.place pol H lc)

/-! ## Join points (as in Fir) -/

structure JEntry where
  id : JoinId
  charged : Bool
  env : Env
  params : List Var
  body : Code
  isRec : Bool

def JEntry.weight (e : JEntry) : Nat := if e.charged then 0 else e.body.size

def jweight : List JEntry → Nat
  | [] => 0
  | e :: J => e.weight + jweight J

def lookupJ (j : JoinId) : List JEntry → Option (JEntry × List JEntry)
  | [] => none
  | e :: J => if e.id = j then some (e, J) else lookupJ j J

theorem lookupJ_weight (j : JoinId) :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j J = some (e, rest) → e.weight + jweight rest ≤ jweight J
  | [], _, _, h => by simp [lookupJ] at h
  | e' :: J, e, rest, h => by
    simp only [lookupJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [jweight]
    · have := lookupJ_weight j h
      simp only [jweight]
      omega

def JEntry.after (e : JEntry) (rest : List JEntry) : List JEntry :=
  if e.isRec then { e with charged := true } :: rest else rest

theorem JEntry.jweight_after (e : JEntry) (rest : List JEntry) :
    jweight (e.after rest) = jweight rest := by
  unfold JEntry.after
  split <;> simp [jweight, JEntry.weight]

/-! ## Evaluation -/

mutual

def eval (pol : AllocPol) (P : Program) (k : Nat) (ρ : Env) (J : List JEntry) (H : Heap)
    (c : Code) : Result (RVal × Heap) :=
  match c with
  | .bind x (.fir (.call f as)) c' =>
    match evalArgs ρ as with
    | some vs =>
      match evalCall pol P k f vs H with
      | .ok (v, H') => eval pol P k (ρ.insert x v) J H' c'
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .bind x (.fir (.prim (.arr op) as)) c' =>
    match evalArgs ρ as with
    | some vs =>
      match arrStep pol H op vs (Fir.listCtors P.ctors P.known) with
      | .ok (v, H') => eval pol P k (ρ.insert x v) J H' c'
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .bind x r c' =>
    match evalRhs pol P.tables ρ H r with
    | .ok (v, H') => eval pol P k (ρ.insert x v) J H' c'
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .jp j ps _ r b c' =>
    eval pol P k ρ ({ id := j, charged := false, env := ρ, params := ps.map (·.1), body := b
                      isRec := r } :: J) H c'
  | .jmp j as =>
    match _h : lookupJ j J, evalArgs ρ as with
    | some (e, rest), some vs =>
      if vs.length = e.params.length then
        if _hc : e.charged then
          match k with
          | 0 => .timeout
          | k + 1 => eval pol P k (bindAll e.env e.params vs) (e.after rest) H e.body
        else eval pol P k (bindAll e.env e.params vs) (e.after rest) H e.body
      else .stuck
    | _, _ => .stuck
  | .case x alts d =>
    match ρ.get? x with
    | some v =>
      match v.asCtor P.known H with
      | some (key, _) => evalAlts pol P k ρ J H key alts d
      | none => .stuck
    | none => .stuck
  | .ret a =>
    match evalArg ρ a with
    | some v => .ok (v, H)
    | none => .stuck
  | .tcall f as =>
    match evalArgs ρ as with
    | some vs => evalCall pol P k f vs H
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

def evalAlts (pol : AllocPol) (P : Program) (k : Nat) (ρ : Env) (J : List JEntry) (H : Heap)
    (key : Key.CtorKey) (alts : List Alt) (d : Option Code) : Result (RVal × Heap) :=
  match alts with
  | [] =>
    match d with
    | some c => eval pol P k ρ J H c
    | none => .stuck
  | .mk key' body :: rest =>
    if key' = key then eval pol P k ρ J H body else evalAlts pol P k ρ J H key rest d
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

def evalCall (pol : AllocPol) (P : Program) (k : Nat) (f : FunId) (vs : List RVal) (H : Heap) :
    Result (RVal × Heap) :=
  match P.fun? f with
  | some fd =>
    if vs.length = fd.params.length then
      match k with
      | 0 => .timeout
      | k + 1 => eval pol P k (bindAll .leaf fd.params vs) [] H fd.body
    else .stuck
  | none => .stuck
termination_by (k, 0)

end

/-- Run function `f` on argument values over heap `H` (the entry is
charged). -/
def run (pol : AllocPol) (P : Program) (k : Nat) (f : FunId) (args : List RVal) (H : Heap := {}) :
    Result (RVal × Heap) :=
  evalCall pol P k f args H

end IxCC.Own
