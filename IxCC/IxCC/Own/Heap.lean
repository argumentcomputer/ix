import IxCC.Fir.Semantics

/-! # The abstract heap

Own's values and heap, shared with Cfg and
the runtime refinement:

* an **immediate** is any value other than `loc`: a literal, a field-less
  constructor (`ctor0`) or □ (`erased`); it has no cell and no RC;
* a cell is `live rc mode body` or `dead`; `alloc` appends, and a dead cell
  is never reused. The mode is `dyn` under the RC policy and `static`
  under the immortal one (`AllocPol`), where nothing is freed.

A `ctor0` carries its constructor info (key and tag), so `case` still
selects by key, as Fir does; the runtime represents it by its tag (`2·tag + 1`).
Reserved cells (credits) and region cells are planned. -/

namespace IxCC.Own

open IxCC.Sem (Obs)

/-- What evaluating a right-hand side reads from a program: Lam's
constructor table (`Fir.CtorInfo.ofKey`) and the pinned keys. -/
structure Tables where
  ctors : List Lam.CtorInfo
  known : Lam.Known
  deriving Inhabited

inductive RVal where
  | loc (ℓ : Nat)
  | lit (l : Lam.Lit)
  | ctor0 (c : Fir.CtorInfo)
  | erased
  deriving DecidableEq, Repr, Inhabited

inductive OMode where
  | dyn
  | static
  deriving DecidableEq, Repr, Inhabited

structure Body where
  ctor : Fir.CtorInfo
  fields : List RVal
  deriving DecidableEq, Repr, Inhabited

inductive Cell where
  | live (rc : Nat) (m : OMode) (b : Body)
  | dead
  deriving DecidableEq, Repr, Inhabited

/-- The allocation policy: `immortal` cells are static and never freed; `rc`
cells are counted. -/
inductive AllocPol where
  | rc
  | immortal
  deriving DecidableEq, Repr, Inhabited

def AllocPol.mode : AllocPol → OMode
  | .rc => .dyn
  | .immortal => .static

/-- **The abstract heap.** Its index `natCells` is the big-`Nat` mode. Under `false` (the default,
and the mode of every route today) a natural is always a literal and no cell is read as one;
under `true` a canonical natural's leaf cell (`natCell?`) denotes its literal (`toFir`),
peels as it (`RVal.asCtor`) and is read as a natural (`RVal.natIn`). The index is a phantom: the
cells are the same. It fixes, for a theorem over heaps, which reading the denotations use, and so
ties that reading to the ownership checker's mode (`Own.Plain.checkOwned`'s `natCells`). Written
bare, `Heap` is `Heap false`. -/
structure Heap (natCells : Bool := false) where
  cells : Array Cell := #[]
  deriving DecidableEq, Repr, Inhabited

namespace Heap

variable {nc : Bool}

def cell? (H : Heap nc) (ℓ : Nat) : Option Cell := H.cells[ℓ]?

/-- A fresh live cell with one reference, in the policy's mode. -/
def alloc (pol : AllocPol) (H : Heap nc) (b : Body) : RVal × Heap nc :=
  (.loc H.cells.size, { cells := H.cells.push (.live 1 pol.mode b) })

def size (H : Heap nc) : Nat := H.cells.size

end Heap

/-! ## Naturals' leaf cells

In the big-`Nat` mode (`Heap true`), on the reference-counted route, a natural at or above
`natCellMin` that a `Nat` primitive computes is a counted leaf cell, so that it is counted (design
`plans/ONE-PIPELINE.md`, section 4.1). The cell is `live rc .dyn (natBody n)`: one field, the
number as a literal, under the reserved constructor info `natInfo`. Nothing else makes such a
cell: a constructor allocation of a checked program has no scalar field (`Own.Plain.rhsIn`), a
reuse takes a table constructor, an array cell is under `Fir.arrInfo k`, and the immortal route
makes `static` cells only. A natural below `natCellMin`, and every literal of the code, is the
immediate `.lit (.nat n)`; a cell under `natInfo` holding a natural below `natCellMin` is not a
natural's cell (it is canonical or it is not one), so a natural below `natCellMin` is always a
literal. In the default mode (`Heap false`) no cell is a natural's. -/

/-- The least natural a `Nat` primitive places in a leaf cell (`Rt.natLimit`): below it a natural
is the tagged immediate `2n + 1`. -/
def natCellMin : Nat := 2 ^ 63

/-- **The constructor info of a natural's leaf cell**: the reserved key `.arr` at tag 1 (an array is
tag 0, `Fir.arrInfo`), no object field and one scalar payload, which the release never scans. No
constructor table row and no array has it. -/
def natInfo : Fir.CtorInfo := { key := .arr, tag := 1, nobj := 0, nscalar := 1, fieldKinds := [] }

/-- The body of the leaf cell of the natural `n`. -/
def natBody (n : Nat) : Body := { ctor := natInfo, fields := [.lit (.nat n)] }

/-- **The natural a live cell holds**, if it is a natural's leaf cell: a body `natBody n` with `n`
canonical (`natCellMin ≤ n`). The mode is not read (`natCellAt_mode`): a `Nat` primitive places a
natural's cell counted (`dyn`), and a copy of it (`ensureUnique`) reads as the same natural. -/
def natCell? (_ : OMode) : Body → Option Nat
  | ⟨c, [.lit (.nat n)]⟩ => if c = natInfo ∧ natCellMin ≤ n then some n else none
  | _ => none

/-! ### Facts about `natCell?` -/

theorem natCell?_natBody {n : Nat} (h : natCellMin ≤ n) : natCell? .dyn (natBody n) = some n := by
  simp [natCell?, natBody, h]

/-- A cell under another constructor info is not a natural's. -/
theorem natCell?_of_ne {m : OMode} {c : Fir.CtorInfo} (fs : List RVal) (h : c ≠ natInfo) :
    natCell? m { ctor := c, fields := fs } = none := by
  unfold natCell?
  split <;> simp_all

/-- A cell whose constructor is not `natInfo` is not a natural's. -/
theorem natCell?_of_ctor_ne {m : OMode} {b : Body} (h : b.ctor ≠ natInfo) : natCell? m b = none := by
  cases b with
  | mk c fs => exact natCell?_of_ne fs h

/-- A table constructor (`Fir.CtorInfo.ofKey`) has no scalar field. -/
theorem ofKey_nscalar {ctors : List Lam.CtorInfo} {k : Key.CtorKey} {c : Fir.CtorInfo}
    (h : Fir.CtorInfo.ofKey ctors k = some c) : c.nscalar = 0 := by
  unfold Fir.CtorInfo.ofKey at h
  cases hf : ctors.find? (·.key == k) with
  | none => simp [hf] at h
  | some r => simp only [hf, Option.map_some, Option.some.injEq] at h; subst h; rfl

/-- A constructor with no scalar field (every table constructor, every array) is not `natInfo`. -/
theorem ne_natInfo_of_nscalar {c : Fir.CtorInfo} (h : c.nscalar = 0) : c ≠ natInfo := by
  intro he; subst he; simp [natInfo] at h

/-- A cell under a constructor with no scalar field is not a natural's. -/
theorem natCell?_of_nscalar {m : OMode} {c : Fir.CtorInfo} (fs : List RVal) (h : c.nscalar = 0) :
    natCell? m { ctor := c, fields := fs } = none :=
  natCell?_of_ne fs (ne_natInfo_of_nscalar h)

/-- A cell under a table constructor is not a natural's. -/
theorem natCell?_of_table {ctors : List Lam.CtorInfo} {m : OMode} {b : Body}
    (h : Fir.CtorInfo.ofKey ctors b.ctor.key = some b.ctor) : natCell? m b = none :=
  natCell?_of_ctor_ne (ne_natInfo_of_nscalar (ofKey_nscalar h))

/-- A natural's leaf cell's body is `natBody n`, and `n` is canonical. -/
theorem natCell?_eq_some {m : OMode} {b : Body} {n : Nat} (h : natCell? m b = some n) :
    b = natBody n ∧ natCellMin ≤ n := by
  unfold natCell? at h
  split at h
  · split at h
    · next hc => cases h; obtain ⟨rfl, hn⟩ := hc; exact ⟨rfl, hn⟩
    · cases h
  · cases h

/-- The constructor view of the natural `n`, as `case` and `proj` read it: `0` is the pinned
`Nat.zero` with no field, `n + 1` the pinned `Nat.succ` with field `n`. -/
def natPeel (K : Lam.Known) : Nat → Option (Key.CtorKey × List RVal)
  | 0 => K.natZero.map (·, [])
  | n + 1 => K.natSucc.map (·, [.lit (.nat n)])

namespace RVal

/-- An immediate: no cell. -/
def isImm : RVal → Bool
  | .loc _ => false
  | _ => true

/-- A value as a constructor: a live cell's body, a field-less constructor,
or a `Nat` literal peeling with the pinned keys; a dead cell is stuck. In the big-`Nat` mode a
natural's leaf cell peels as its literal does (`natPeel`). The mode is the first pattern (not an
inner `match`), so that at `false` the equations are today's. -/
def asCtor (K : Lam.Known) : {nc : Bool} → Heap nc → RVal → Option (Key.CtorKey × List RVal)
  | false, H, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) => some (b.ctor.key, b.fields)
    | _ => none
  | true, H, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ m b) =>
      match natCell? m b with
      | some n => natPeel K n
      | none => some (b.ctor.key, b.fields)
    | _ => none
  | _, _, .ctor0 c => some (c.key, [])
  | _, _, .lit (.nat 0) => K.natZero.map (·, [])
  | _, _, .lit (.nat (n + 1)) => K.natSucc.map (·, [.lit (.nat n)])
  | _, _, _ => none

/-- **A value as a natural**: a literal, or in the big-`Nat` mode a live natural's leaf cell
(`natCell?`). -/
def natIn : {nc : Bool} → Heap nc → RVal → Option Nat
  | _, _, .lit (.nat n) => some n
  | true, H, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ m b) => natCell? m b
    | _ => none
  | _, _, _ => none

def shape : RVal → String
  | .loc ℓ => s!"loc {ℓ}"
  | .lit (.nat n) => s!"lit {n}"
  | .lit (.str _) => "str"
  | .ctor0 c => s!"ctor0#{c.tag}"
  | .erased => "erased"

end RVal

/-! ## Readback -/

mutual

/-- The Fir value a heap value denotes (`fuel` bounds the depth; cells only
point to older cells, so the heap size suffices). In the big-`Nat` mode a natural's leaf cell
denotes its literal. The mode is the first pattern, so that at `false` the equations are
today's. -/
def toFir : {nc : Bool} → Heap nc → Nat → RVal → Option Fir.Val
  | _, _, _, .lit l => some (.lit l)
  | _, _, _, .ctor0 c => some (.ctor c [])
  | _, _, _, .erased => some .erased
  | _, _, 0, .loc _ => none
  | false, H, fuel + 1, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ _ b) => (toFirList H fuel b.fields).map (.ctor b.ctor)
    | _ => none
  | true, H, fuel + 1, .loc ℓ =>
    match H.cell? ℓ with
    | some (.live _ m b) =>
      match natCell? m b with
      | some n => some (.lit (.nat n))
      | none => (toFirList H fuel b.fields).map (.ctor b.ctor)
    | _ => none

def toFirList : {nc : Bool} → Heap nc → Nat → List RVal → Option (List Fir.Val)
  | _, _, _, [] => some []
  | _, H, fuel, v :: vs =>
    match toFir H fuel v, toFirList H fuel vs with
    | some w, some ws => some (w :: ws)
    | _, _ => none

end

/-- The Fir value of a heap value. -/
def Heap.value? {nc : Bool} (H : Heap nc) (v : RVal) : Option Fir.Val := toFir H (H.size + 1) v

/-- First-order readback, through the Fir value. -/
def Heap.readback {nc : Bool} (H : Heap nc) (v : RVal) : Option Obs := (H.value? v).bind Fir.readback


/-! ## The readers at a location, in either mode

`natCellAt nc m b` is the natural a live cell holds as the mode `nc` reads it: never one in the
default mode, `natCell?` in the big-`Nat` mode. Each reader's equation at a location is stated
with it, once for both modes, so that a proof over `Heap nc` treats a cell uniformly. -/

/-- The natural a live cell holds, as the mode reads it. -/
def natCellAt : Bool → OMode → Body → Option Nat
  | false, _, _ => none
  | true, m, b => natCell? m b

@[simp] theorem natCellAt_false (m : OMode) (b : Body) : natCellAt false m b = none := rfl

@[simp] theorem natCellAt_true (m : OMode) (b : Body) : natCellAt true m b = natCell? m b := rfl

/-- A natural's leaf cell, as either mode reads it, is canonical and `natBody n`. -/
theorem natCellAt_eq_some {nc : Bool} {m : OMode} {b : Body} {n : Nat}
    (h : natCellAt nc m b = some n) : nc = true ∧ b = natBody n ∧ natCellMin ≤ n := by
  cases nc with
  | false => cases h
  | true => exact ⟨rfl, natCell?_eq_some (m := m) h⟩

theorem natCellAt_of_ctor_ne {nc : Bool} {m : OMode} {b : Body} (h : b.ctor ≠ natInfo) :
    natCellAt nc m b = none := by
  cases nc <;> simp [natCell?_of_ctor_ne h]

theorem natCellAt_of_table {nc : Bool} {ctors : List Lam.CtorInfo} {m : OMode} {b : Body}
    (h : Fir.CtorInfo.ofKey ctors b.ctor.key = some b.ctor) : natCellAt nc m b = none := by
  cases nc <;> simp [natCell?_of_table h]

/-- A cell's mode is not read as a natural's. -/
theorem natCellAt_mode (nc : Bool) (m m' : OMode) (b : Body) : natCellAt nc m b = natCellAt nc m' b := by
  cases nc <;> rfl

/-- A cell under a constructor whose key is not the reserved `.arr` is not a natural's. -/
theorem natCellAt_of_key_ne {nc : Bool} {m : OMode} {b : Body} (h : b.ctor.key ≠ .arr) :
    natCellAt nc m b = none :=
  natCellAt_of_ctor_ne (fun he => h (by rw [he]; rfl))

/-- An array cell (`Fir.arrInfo`, tag 0) is not a natural's (`natInfo`, tag 1). -/
theorem natCellAt_arr {nc : Bool} {m : OMode} (n : Nat) (fs : List RVal) :
    natCellAt nc m { ctor := Fir.arrInfo n, fields := fs } = none :=
  natCellAt_of_ctor_ne (by simp [Fir.arrInfo, natInfo])

/-- `asCtor` at a location, in either mode. -/
theorem RVal.asCtor_loc (K : Lam.Known) {nc : Bool} (H : Heap nc) (ℓ : Nat) :
    RVal.asCtor K H (.loc ℓ) =
      match H.cell? ℓ with
      | some (.live _ m b) =>
        match natCellAt nc m b with
        | some n => natPeel K n
        | none => some (b.ctor.key, b.fields)
      | _ => none := by
  cases nc <;> (cases hc : H.cell? ℓ with
    | none => simp [RVal.asCtor, hc]
    | some c => cases c <;> simp [RVal.asCtor, natCellAt, hc])

/-- `natIn` at a location, in either mode. -/
theorem RVal.natIn_loc {nc : Bool} (H : Heap nc) (ℓ : Nat) :
    RVal.natIn H (.loc ℓ) =
      match H.cell? ℓ with
      | some (.live _ m b) => natCellAt nc m b
      | _ => none := by
  cases nc <;> (cases hc : H.cell? ℓ with
    | none => simp [RVal.natIn, hc]
    | some c => cases c <;> simp [RVal.natIn, natCellAt, hc])

/-- `toFir` at a location, in either mode. -/
theorem toFir_succ_loc {nc : Bool} (H : Heap nc) (fuel ℓ : Nat) :
    toFir H (fuel + 1) (.loc ℓ) =
      match H.cell? ℓ with
      | some (.live _ m b) =>
        match natCellAt nc m b with
        | some n => some (.lit (.nat n))
        | none => (toFirList H fuel b.fields).map (.ctor b.ctor)
      | _ => none := by
  cases nc <;> (cases hc : H.cell? ℓ with
    | none => simp [toFir, hc]
    | some c => cases c <;> simp [toFir, natCellAt, hc])

/-! ## The immortal invariant (`ImmortalHolds`) -/

/-- Every cell is live and static, has as many fields as its constructor,
and its fields are immediates or older cells. -/
def Heap.immortalOk (H : Heap) : Bool :=
  (H.cells.toList.zipIdx).all fun (c, ℓ) =>
    match c with
    | .live _ .static b =>
      b.fields.length == b.ctor.arity && b.ctor.arity > 0 &&
      b.fields.all fun
        | .loc ℓ' => decide (ℓ' < ℓ)
        | _ => true
    | _ => false

end IxCC.Own
