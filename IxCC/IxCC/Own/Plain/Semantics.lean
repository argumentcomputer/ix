import IxCC.Own.Plain.Program
import IxCC.Own.Plain.PrimSig
import IxCC.Own.Rc.Release
import IxCC.Own.Rc.Reuse
import IxCC.Own.Semantics

/-! Executable plain-RC semantics. The source clock/join discipline is the
existing Fir/Own discipline; inc and total dropAll stutter at that clock.
Plain.Proof.Candidate proves refinement for the actual checked body map.
-/

namespace IxCC.Own.Plain
open IxCC.Sem (Result)
open IxCC.Fir (Var FunId JoinId)

variable {nc : Bool}

def Program.tables (P : Program) : Own.Tables :=
  { ctors := P.source.ctors, known := P.source.known }

mutual
def Code.size : Code → Nat
  | .act _ k | .bind _ _ k | .reset _ _ _ _ _ k | .reuse _ _ _ _ _ k | .dropSlot _ k
  | .ensureUnique _ _ k => k.size + 1
  | .jp _ _ _ _ b k => b.size + k.size + 1
  | .case _ alts d => Code.altsSize alts + Code.optSize d + 2
  | _ => 1
def Code.altsSize : List Alt → Nat
  | [] => 0
  | .mk _ b :: rest => b.size + Code.altsSize rest
def Code.optSize : Option Code → Nat
  | none => 0
  | some c => c.size
end

theorem Code.size_pos (c : Code) : 0 < c.size := by
  cases c <;> simp [Code.size]

/-- The placeholder body written into a reset cell: same constructor, all fields `.erased`
(immediates), preserving `BodyCtorOk`, `HeapOk`, and `Readback.Scanned`. -/
def resetShell (ctor : Fir.CtorInfo) : Own.Body :=
  { ctor, fields := List.replicate ctor.arity .erased }

def incList (H : Own.Heap nc) : List Own.RVal → Option (Own.Heap nc)
  | [] => some H
  | v :: vs => do incList (← Rc.inc H v 1) vs

/-- Execute a `reset` of variable `x` with live-field bitmask `mask` (`bit j = 1` means field `j`
is kept live; `0` means field `j` is dead and dropped on the unique path). -/
def evalResetMask (ρ : Own.Env) (H : Own.Heap nc) (x : Var) (ctor : Fir.CtorInfo)
    (mask : Nat) (uniq : Bool) : Result (Own.RVal × Own.Heap nc) :=
  if ctor.fieldless then .stuck else
  match ρ.get? x with
  | none => .stuck
  | some (.loc l) =>
    match H.cell? l with
    | some (.live 1 .dyn b) =>
      let deadFields := (b.fields.zipIdx).filterMap fun (u, j) =>
        if !Nat.testBit mask j then some u else none
      match Rc.reuseCell H l (resetShell ctor) with
      | some (sv, H₁) => Result.ofOption ((Rc.dropAll H₁ deadFields).map (sv, ·))
      | none => .stuck
    | some (.live _ _ b) =>
      if uniq then .stuck
      else
        let liveFields := (b.fields.zipIdx).filterMap fun (u, j) =>
          if Nat.testBit mask j then some u else none
        match incList H liveFields with
        | some H₁ => Result.ofOption ((Rc.dropAll H₁ [.loc l]).map (.erased, ·))
        | none => .stuck
    | _ => .stuck
  | some _ => if uniq || mask != 0 then .stuck else .ok (.erased, H)

/-- Execute a `reuse` of slot value `sv` for constructor `ctor` with arguments `args`. -/
def evalReuseVal (ρ : Own.Env) (H : Own.Heap nc) (sv : Own.RVal) (ctor : Fir.CtorInfo)
    (args : List Fir.Arg) (uniq : Bool) : Result (Own.RVal × Own.Heap nc) :=
  match Own.evalArgs ρ args with
  | none => .stuck
  | some vs =>
    if !ctor.fieldless && vs.length = ctor.arity then
      match sv with
      | .loc l => Result.ofOption (Rc.reuseCell H l { ctor, fields := vs })
      | .erased => if uniq then .stuck else .ok (Own.Heap.alloc .rc H { ctor, fields := vs })
      | _ => .stuck
    else .stuck

/-- Drop an unused reset slot value (`loc` is recycled via `dropAll`, `.erased` is a no-op). -/
def evalDropVal (H : Own.Heap nc) (sv : Own.RVal) : Result (Own.Heap nc) :=
  Result.ofOption (Rc.dropAll H [sv])

/-- The copy that `ensureUnique` makes of a shared (`rc > 1`) or static cell `l` with body `b`:
every field incremented (`incList`), a fresh unique copy allocated, one reference on the old cell
dropped. The mode is the first pattern, so that in the default mode the body and its `match`es
are today's, at `Heap` (a proof that restates them unifies); in either mode it is `evalClone_eq`. -/
def evalClone : {nc : Bool} → Own.Heap nc → Nat → Own.Body → Result (Own.RVal × Own.Heap nc)
  | false, H, l, b =>
    match incList H b.fields with
    | some H₁ =>
      let (r, H₂) := H₁.alloc .rc b
      Result.ofOption ((Rc.dropAll H₂ [.loc l]).map (r, ·))
    | none => .stuck
  | true, H, l, b =>
    match incList H b.fields with
    | some H₁ =>
      let (r, H₂) := H₁.alloc .rc b
      Result.ofOption ((Rc.dropAll H₂ [.loc l]).map (r, ·))
    | none => .stuck

/-- `evalClone` in either mode. -/
theorem evalClone_eq (H : Own.Heap nc) (l : Nat) (b : Own.Body) :
    evalClone H l b =
      match incList H b.fields with
      | some H₁ =>
        let (r, H₂) := H₁.alloc .rc b
        Result.ofOption ((Rc.dropAll H₂ [.loc l]).map (r, ·))
      | none => .stuck := by
  cases nc <;> (simp only [evalClone]; cases incList H b.fields <;> rfl)

/-- Execute `ensureUnique` on variable `src`: pure no-op on already-unique dynamic cells
(`live 1 .dyn`) or immediates (including empty arrays `.ctor0 (Fir.arrInfo 0)`); on shared
(`rc > 1`) or immortal (`.rodata`) cells, increments all fields via `incList`, allocates a fresh
unique copy cell `(.live 1 .dyn b)`, and drops one reference on the old cell via `Rc.dropAll`
(`evalClone`). -/
def evalEnsureUnique (ρ : Own.Env) (H : Own.Heap nc) (src : Var) :
    Result (Own.RVal × Own.Heap nc) :=
  match ρ.get? src with
  | none => .stuck
  | some (.loc l) =>
    match H.cell? l with
    | some (.live 1 .dyn _) => .ok (.loc l, H)
    | some (.live _ _ b) => evalClone H l b
    | _ => .stuck
  | some v => .ok (v, H)



def evalAction (ρ : Own.Env) (H : Own.Heap nc) : Action → Result (Own.Heap nc)
  | .inc x n =>
    match ρ.get? x with
    | some v => Result.ofOption (Rc.inc H v n)
    | none => .stuck
  | .dec x =>
    match ρ.get? x with
    | some v => Result.ofOption (Rc.dropAll H [v])
    | none => .stuck

/-! ## Array primitives under reference counting

An array is a cell under `Fir.arrInfo n` holding its `n` elements, or the field-less immediate
`ctor0 (Fir.arrInfo 0)` when empty (as on the immortal route, `Own.PVal.place`: no cell has zero
fields). An array primitive computes `Src.ArrOp.eval` over the heap's arrays (`Own.pmodel`, as
`Own.arrStep` does), then (`evalArr`):
* a result that is an argument value or an element (`get`'s element, `size`'s `Nat`, `toList`'s
  `□`) is returned as it is: `get`'s element is borrowed from the array (`arrSig`), not
  incremented;
* the empty array is the immediate;
* a nonempty array is a fresh cell with one reference whose elements are retained:
  - **in place** when the primitive is `set`, `push` or `pop` of a cell with one reference
    (`inPlace`): the primitive consumes the caller's token, so nothing else refers to the cell
    (`Own.Rc.reuse_exclusive`); the cell is reused for the new elements (`Own.Rc.reuseCell`: the
    old cell dies, the new body is the newest), the stored value's token moves into it, and the
    element it no longer holds is dropped (`set`'s overwritten one, `pop`'s last);
  - **by copy** otherwise: every element is incremented (the result's references), the cell is
    allocated, and the arguments the primitive consumes (`arrSig`) are released, so a stored
    value's token moves into the cell and a shared array loses one reference.
An index out of range traps (`get`, `set`), as at Fir; no array primitive times out or fails for
a resource. -/

/-- The body of a cell with one reference. -/
def uniqueBody (H : Own.Heap nc) (l : Nat) : Option Own.Body :=
  match H.cell? l with
  | some (.live 1 .dyn b) => some b
  | _ => none

/-- **In place**: `set`, `push` and `pop` of a cell with one reference: the cell and the elements
the new body no longer holds (`set`'s overwritten element, `pop`'s last). -/
def inPlace (H : Own.Heap nc) : Src.ArrOp → List Own.RVal → Option (Nat × List Own.RVal)
  | .set, [.loc l, .lit (.nat i), _] =>
    match uniqueBody H l with
    | some b =>
      match b.fields[i]? with
      | some old => some (l, [old])
      | none => none
    | none => none
  | .push, [.loc l, _] =>
    match uniqueBody H l with
    | some _ => some (l, [])
    | none => none
  | .pop, [.loc l] =>
    match uniqueBody H l with
    | some b =>
      match b.fields.getLast? with
      | some last => some (l, [last])
      | none => none
    | none => none
  | _, _ => none

/-- The values of a computed array's or list's elements: every array/list an operation builds holds
argument values and elements of argument arrays/lists (`Own.PVal.val`), never a pending container. -/
def pvals : List Own.PVal → Option (List Own.RVal)
  | [] => some []
  | .val v :: ps => (pvals ps).map (v :: ·)
  | .arr _ :: _ => none
  | .list _ :: _ => none

/-- Walk `xs` (passed in reverse by `allocList`), incrementing each element by 1 and allocating
a fresh `consCtor` cell `[x, acc]`. Matches `Rt.Rc.Array.Ops.toList .boxed`. -/
def allocListStep (consCtor : Fir.CtorInfo) (H : Own.Heap nc) (acc : Own.RVal) :
    List Own.RVal → Option (Own.RVal × Own.Heap nc)
  | [] => some (acc, H)
  | x :: xs => do
    let H₁ ← Rc.inc H x 1
    let (loc, H₂) := H₁.alloc .rc { ctor := consCtor, fields := [x, acc] }
    allocListStep consCtor H₂ loc xs

/-- Allocate a fresh boxed linked list representing `xs` in `H` (`nil` when `xs = []`, else
`allocListStep` over `xs.reverse`). -/
def allocList (nilCtor consCtor : Fir.CtorInfo) (H : Own.Heap nc) (xs : List Own.RVal) :
    Option (Own.RVal × Own.Heap nc) :=
  allocListStep consCtor H (.ctor0 nilCtor) xs.reverse

/-- The argument values a signature consumes, left to right. -/
def consumedVals : List ArgUse → List Own.RVal → List Own.RVal
  | .consume :: us, v :: vs => v :: consumedVals us vs
  | _ :: us, _ :: vs => consumedVals us vs
  | _, _ => []

/-- The cell of an array of elements `us`. -/
def arrBody (us : List Own.RVal) : Own.Body := { ctor := Fir.arrInfo us.length, fields := us }

/-- The unique array's cell `l` reused for the elements `us`; `removed` dropped. -/
def placeInPlace (H : Own.Heap nc) (us : List Own.RVal) (l : Nat) (removed : List Own.RVal) :
    Result (Own.RVal × Own.Heap nc) :=
  match Rc.reuseCell H l (arrBody us) with
  | some (r, H₁) => Result.ofOption ((Rc.dropAll H₁ removed).map (r, ·))
  | none => .stuck

/-- A copy: every element retained, the cell allocated, the consumed arguments released. -/
def placeCopy (H : Own.Heap nc) (op : Src.ArrOp) (vs us : List Own.RVal) :
    Result (Own.RVal × Own.Heap nc) :=
  match incList H us with
  | some H₁ =>
    Result.ofOption ((Rc.dropAll (H₁.alloc .rc (arrBody us)).2
      (consumedVals (arrSig op).args vs)).map ((H₁.alloc .rc (arrBody us)).1, ·))
  | none => .stuck

/-- Place a computed array of elements `us` (`evalArr`): the empty array is the immediate (the
consumed arguments released), a nonempty one is updated in place or copied. -/
def placeArr (H : Own.Heap nc) (op : Src.ArrOp) (vs us : List Own.RVal) :
    Result (Own.RVal × Own.Heap nc) :=
  match us with
  | [] =>
    Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map
      (.ctor0 (Fir.arrInfo 0), ·))
  | _ :: _ =>
    match inPlace H op vs with
    | some (l, removed) => placeInPlace H us l removed
    | none => placeCopy H op vs us

/-- **A natural as a value under reference counting**: the literal below `Own.natCellMin`,
otherwise a fresh leaf cell with one reference. -/
def placeNat (H : Own.Heap nc) (n : Nat) : Own.RVal × Own.Heap nc :=
  if n < Own.natCellMin then (.lit (.nat n), H) else H.alloc .rc (Own.natBody n)

/-- An array primitive's scalar result `u`, placed once the consumed arguments are released. In the
big-`Nat` mode (`Heap true`) `ofLimbs`'s natural is placed by `placeNat`, so a result at or above
`Own.natCellMin` is a fresh leaf cell (a literal that large names no runtime word); every other
result is `u` itself. The match is on the operation first, so it reduces for a known operation in
either mode. -/
def placeVal (op : Src.ArrOp) (u : Own.RVal) (H : Own.Heap nc) : Own.RVal × Own.Heap nc :=
  match op, u with
  | .ofLimbs, .lit (.nat n) => if nc then placeNat H n else (u, H)
  | _, _ => (u, H)

/-- Outside the big-`Nat` mode's `ofLimbs`, the result is `u` itself. -/
theorem placeVal_base {op : Src.ArrOp} (hbase : nc = false ∨ op ≠ .ofLimbs) (u : Own.RVal) :
    placeVal (nc := nc) op u = Prod.mk u := by
  funext H
  unfold placeVal
  split
  · rcases hbase with h | h
    · subst h; rfl
    · exact absurd rfl h
  · rfl

@[simp] theorem placeVal_false (op : Src.ArrOp) (u : Own.RVal) :
    placeVal (nc := false) op u = Prod.mk u :=
  placeVal_base (Or.inl rfl) u

@[simp] theorem placeVal_of_ne {op : Src.ArrOp} (h : op ≠ .ofLimbs) (u : Own.RVal) :
    placeVal (nc := nc) op u = Prod.mk u :=
  placeVal_base (Or.inr h) u

/-- **An array primitive under reference counting**, on the argument values `vs`, with optional
pinned `List` constructors `lc` for `ofList`/`toList`. A scalar result is placed by `placeVal`. -/
def evalArr (H : Own.Heap nc) (op : Src.ArrOp) (vs : List Own.RVal)
    (lc : Option (Fir.CtorInfo × Fir.CtorInfo) := none) : Result (Own.RVal × Own.Heap nc) :=
  match op.eval (Own.pmodel H lc) (vs.map .val) with
  | .ok (.val u) =>
    Result.ofOption ((Rc.dropAll H (consumedVals (arrSig op).args vs)).map (placeVal op u))
  | .ok (.arr ps) =>
    match pvals ps with
    | some us => placeArr H op vs us
    | none => .stuck
  | .ok (.list ps) =>
    match lc, pvals ps with
    | some (nilC, consC), some us =>
      match allocList nilC consC H us with
      | some (r, H₁) =>
        Result.ofOption ((Rc.dropAll H₁ (consumedVals (arrSig op).args vs)).map (r, ·))
      | none => .stuck
    | _, _ => .stuck
  | .trap => .trap
  | .stuck => .stuck
  | .timeout => .timeout
  | .resource r => .resource r

/-! ## Scalar primitives under reference counting

A `Nat` at or above `Own.natCellMin` that a `Nat` primitive computes is a fresh leaf cell
(`Own.natBody`, design section 4.1); below it, a literal. A scalar primitive (every primitive but an
array one) reads each operand as a natural, a literal or a natural's cell (`RVal.natIn`), computes
`Lam.Prim.sem`, and places the result (`evalPrim`) by its type (`scalarImmResult`, the classification
`lamSig … true` reads): a natural by `placeNat` (a word's `toNat` included), a word as its literal (a
word is below `2^64` and never a cell), a Boolean as the pinned field-less constructor. Operands
are only read: no count changes. -/

/-- Every operand as a natural (`RVal.natIn`). -/
def natArgsIn (H : Own.Heap nc) : List Own.RVal → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match v.natIn H, natArgsIn H vs with
    | some n, some ns => some (n :: ns)
    | _, _ => none

/-- **A scalar primitive under reference counting**, on the argument values `vs`. -/
def evalPrim (T : Own.Tables) (H : Own.Heap nc) (p : Lam.Prim) (vs : List Own.RVal) :
    Result (Own.RVal × Own.Heap nc) :=
  match natArgsIn H vs with
  | some ns =>
    match p.sem ns with
    | some (.nat n) => if scalarImmResult p then .ok (.lit (.nat n), H) else .ok (placeNat H n)
    | some (.bool b) =>
      match (if b then T.known.boolTrue else T.known.boolFalse) with
      | some c => (Result.ofOption (Own.ctor0Of T c)).map (·, H)
      | none => .stuck
    | none => .stuck
  | none => .stuck

/-- The field of a cell under the `Nat.succ` key that is not a natural's cell (a constructor cell
built under the key), retained: the projection, and one more reference to the field, so that the
result is owned as the checker binds it. A checked program builds no such cell (`noNatCtor`). -/
def succField (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap nc) (y : Fir.Var) (c : Key.CtorKey) :
    Result (Own.RVal × Own.Heap nc) :=
  match Own.evalRhs .rc T ρ H (.proj y c 0) with
  | .ok (f, H₁) =>
    match Own.Rc.inc H₁ f 1 with
    | some H₂ => .ok (f, H₂)
    | none => .stuck
  | .timeout => .timeout
  | .trap => .trap
  | .resource r => .resource r
  | .stuck => .stuck

/-- A right-hand side other than a call: an array primitive by `evalArr`; in the big-`Nat` mode
(`Heap true`) every other primitive by `evalPrim`, and the field of a `Nat.succ` as the natural's
predecessor placed by `placeNat` (`natPred` on a natural that is not zero: an owned canonical value,
whether the scrutinee is a cell or a literal; stuck on zero; on a constructor cell under the key,
`succField`, the field retained);
every other one by `Own.evalRhs` under the reference-counted policy (in the default mode a scalar
primitive is `Own.primResult`'s, on literals, and a projection peels a literal). -/
def evalRhs (T : Own.Tables) (ρ : Own.Env) :
    {nc : Bool} → Own.Heap nc → Fir.Rhs → Result (Own.RVal × Own.Heap nc)
  | _, H, .prim (.arr op) args =>
    match Own.evalArgs ρ args with
    | some vs => evalArr H op vs (Fir.listCtors T.ctors T.known)
    | none => .stuck
  | true, H, .prim op args =>
    match Own.evalArgs ρ args with
    | some vs => evalPrim T H op vs
    | none => .stuck
  | true, H, .proj y c i =>
    if T.known.natSucc == some c && i == 0 then
      match ρ.get? y with
      | some v =>
        match v.natIn H with
        | some (_ + 1) => evalPrim T H .natPred [v]
        | some 0 => .stuck
        | none => succField T ρ H y c
      | none => .stuck
    else Own.evalRhs .rc T ρ H (.proj y c i)
  | _, H, r => Own.evalRhs .rc T ρ H (match r with
    | .ctor c args => .alloc c args .shared
    | .proj x c i => .proj x c i
    | _ => .fir r)

/-- Every right-hand side but an array primitive is `Own.evalRhs`'s, under the reference-counted
policy. -/
theorem evalRhs_of_not_arr (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap) {r : Fir.Rhs}
    (hr : r.isArrPrim = false) :
    evalRhs T ρ H r = Own.evalRhs .rc T ρ H (match r with
      | .ctor c args => .alloc c args .shared
      | .proj x c i => .proj x c i
      | _ => .fir r) := by
  cases r with
  | prim op args => cases op <;> first | rfl | cases hr
  | _ => rfl

/-- An array primitive is `evalArr`'s, in either mode. -/
theorem evalRhs_arr (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap nc) (op : Src.ArrOp)
    (args : List Fir.Arg) :
    evalRhs T ρ H (.prim (.arr op) args) =
      (Result.ofOption (Own.evalArgs ρ args)).bind
        (fun vs => evalArr H op vs (Fir.listCtors T.ctors T.known)) := by
  simp only [evalRhs]
  cases Own.evalArgs ρ args <;> rfl

/-- In either mode, every right-hand side that is neither a primitive nor a projection is
`Own.evalRhs`'s, under the reference-counted policy (a projection: `evalRhs_proj_of_not_succ`,
`evalRhs_proj_succ`). -/
theorem evalRhs_of_not_prim (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap nc) {r : Fir.Rhs}
    (hr : ∀ op args, r ≠ .prim op args) (hp : ∀ y c i, r ≠ .proj y c i) :
    evalRhs T ρ H r = Own.evalRhs .rc T ρ H (match r with
      | .ctor c args => .alloc c args .shared
      | _ => .fir r) := by
  cases r with
  | prim op args => exact absurd rfl (hr op args)
  | proj y c i => exact absurd rfl (hp y c i)
  | _ => cases nc <;> rfl

/-- A projection other than the field of a `Nat.succ` in the big-`Nat` mode is `Own.evalRhs`'s. -/
theorem evalRhs_proj_of_not_succ (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap nc) {y : Fir.Var}
    {c : Key.CtorKey} {i : Nat} (hs : nc = false ∨ (T.known.natSucc == some c && i == 0) = false) :
    evalRhs T ρ H (.proj y c i) = Own.evalRhs .rc T ρ H (.proj y c i) := by
  cases nc with
  | false => rfl
  | true =>
    rcases hs with h | h
    · cases h
    · simp only [evalRhs, h, Bool.false_eq_true, ↓reduceIte]

/-- **The field of a `Nat.succ` in the big-`Nat` mode** is the natural's predecessor placed by
`placeNat` (`natPred` of a natural that is not zero), whether the scrutinee is a cell or a literal;
stuck on zero; the retained field of a constructor cell under the key (`succField`). -/
theorem evalRhs_proj_succ (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap true) {y : Fir.Var}
    {c : Key.CtorKey} (hs : T.known.natSucc = some c) :
    evalRhs T ρ H (.proj y c 0) =
      match ρ.get? y with
      | some v =>
        match v.natIn H with
        | some (_ + 1) => evalPrim T H .natPred [v]
        | some 0 => .stuck
        | none => succField T ρ H y c
      | none => .stuck := by
  simp only [evalRhs, hs, beq_self_eq_true, Bool.and_self, ↓reduceIte]


/-- In the default mode a scalar primitive is `Own.evalRhs`'s (`Own.primResult`, on literals). -/
theorem evalRhs_prim_false (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap false) {op : Lam.Prim}
    (hop : op.isArr = false) (args : List Fir.Arg) :
    evalRhs T ρ H (.prim op args) = Own.evalRhs .rc T ρ H (.fir (.prim op args)) := by
  cases op with
  | arr _ => cases hop
  | _ => rfl

/-- In the big-`Nat` mode a scalar primitive is `evalPrim`'s. -/
theorem evalRhs_prim_true (T : Own.Tables) (ρ : Own.Env) (H : Own.Heap true) {op : Lam.Prim}
    (hop : op.isArr = false) (args : List Fir.Arg) :
    evalRhs T ρ H (.prim op args) =
      (Result.ofOption (Own.evalArgs ρ args)).bind (evalPrim T H op) := by
  cases op with
  | arr _ => cases hop
  | _ => simp only [evalRhs]; cases Own.evalArgs ρ args <;> rfl

structure JEntry where
  id : JoinId
  charged : Bool
  env : Own.Env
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

mutual
def eval (P : Program) (k : Nat) (ρ : Own.Env) (J : List JEntry) (H : Own.Heap nc)
    (c : Code) (slots : Src.NatMap Own.RVal := .leaf) : Result (Own.RVal × Own.Heap nc) :=
  match c with
  | .act a c' =>
    match evalAction ρ H a with
    | .ok H' => eval P k ρ J H' c' slots
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .bind x (.call f args) c' =>
    match Own.evalArgs ρ args with
    | some vs =>
      match evalCall P k f vs H with
      | .ok (v, H') => eval P k (ρ.insert x v) J H' c' slots
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .bind x r c' =>
    match evalRhs P.tables ρ H r with
    | .ok (v, H') => eval P k (ρ.insert x v) J H' c' slots
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .reset s x ctor fields uniq c' =>
    match evalResetMask ρ H x ctor (fieldsMask fields) uniq with
    | .ok (sv, H') => eval P k ρ J H' c' (slots.insert s sv)
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .reuse x s ctor args uniq c' =>
    match slots.get? s with
    | some sv =>
      match evalReuseVal ρ H sv ctor args uniq with
      | .ok (v, H') => eval P k (ρ.insert x v) J H' c' (slots.erase s)
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .dropSlot s c' =>
    match slots.get? s with
    | some sv =>
      match evalDropVal H sv with
      | .ok H' => eval P k ρ J H' c' (slots.erase s)
      | .timeout => .timeout
      | .resource r => .resource r
      | .trap => .trap
      | .stuck => .stuck
    | none => .stuck
  | .ensureUnique dst src c' =>
    match evalEnsureUnique ρ H src with
    | .ok (v, H') => eval P k (ρ.insert dst v) J H' c' slots
    | .timeout => .timeout
    | .resource r => .resource r
    | .trap => .trap
    | .stuck => .stuck
  | .jp j ps _ rec body c' =>
    eval P k ρ ({
      id := j, charged := false, env := ρ, params := ps,
      body, isRec := rec } :: J) H c' slots
  | .jmp j args =>
    match _h : lookupJ j J, Own.evalArgs ρ args with
    | some (e, rest), some vs =>
      if vs.length = e.params.length then
        if _hc : e.charged then
          match k with
          | 0 => .timeout
          | k + 1 => eval P k (Own.bindAll e.env e.params vs) (e.after rest) H e.body .leaf
        else eval P k (Own.bindAll e.env e.params vs) (e.after rest) H e.body .leaf
      else .stuck
    | _, _ => .stuck
  | .case x alts d =>
    match ρ.get? x with
    | some v =>
      match v.asCtor P.source.known H with
      | some (key, _) => evalAlts P k ρ J H key alts d slots
      | none => .stuck
    | none => .stuck
  | .ret a =>
    match Own.evalArg ρ a with
    | some v => .ok (v, H)
    | none => .stuck
  | .tcall f args =>
    match Own.evalArgs ρ args with
    | some vs => evalCall P k f vs H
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

def evalAlts (P : Program) (k : Nat) (ρ : Own.Env) (J : List JEntry) (H : Own.Heap nc)
    (key : Key.CtorKey) (alts : List Alt) (d : Option Code)
    (slots : Src.NatMap Own.RVal := .leaf) : Result (Own.RVal × Own.Heap nc) :=
  match alts with
  | [] => match d with
    | some c => eval P k ρ J H c slots
    | none => .stuck
  | .mk key' body :: rest =>
    if key' = key then eval P k ρ J H body slots else evalAlts P k ρ J H key rest d slots
termination_by (k, Code.altsSize alts + Code.optSize d + jweight J + 1)
decreasing_by
  all_goals simp_wf
  all_goals apply Prod.Lex.right
  all_goals simp only [Code.altsSize, Code.optSize]
  all_goals first
    | omega
    | (have := Code.size_pos body; omega)

def evalCall (P : Program) (k : Nat) (f : FunId) (vs : List Own.RVal) (H : Own.Heap nc) :
    Result (Own.RVal × Own.Heap nc) :=
  match P.source.fun? f, P.bodies.get? f with
  | some fd, some body =>
    if vs.length = fd.params.length then
      match k with
      | 0 => .timeout
      | k + 1 => eval P k (Own.bindAll .leaf (fd.params.map (·.1)) vs) [] H body .leaf
    else .stuck
  | _, _ => .stuck
termination_by (k, 0)
end

def run (P : Program) (k : Nat) (f : FunId) (args : List Own.RVal) (H : Own.Heap := {}) :
    Result (Own.RVal × Own.Heap) := evalCall P k f args H

end IxCC.Own.Plain
