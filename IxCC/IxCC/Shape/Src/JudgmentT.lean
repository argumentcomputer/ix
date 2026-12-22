import IxCC.Shape.Src.Judgment

/-!
# Progress by shapes with arrays: never stuck (`IxCC.Shape.Src.JudgmentT`)

`IxCC.Shape.Src.Judgment` proves that a shaped program is **never stuck and never traps**
(`allOk`, `run_ok`: a timeout or a value of the shape). A program that indexes an array is outside
that statement for a reason no shape check removes: an access out of range is a trap at every level
(decision D2, `IxCC.Src.ArrOp`), and the bound that excludes it (`a[i]'h`) is an erased proof. So the
array cases cannot be added to that judgment: they would falsify its theorems.

This module is a **parallel judgment** that proves only **never stuck** (`ResOkT`: a timeout, a trap,
or a value of the shape), which is what `NeverStuck` and the trap-reporting outcomes of
`IxCC.Exe.Plain.Trap` need. Its fragment is the old one, plus:

* **arrays** (`ValOkT.arr`: an `Array.mk` value over a `List` spine read by `Program.asArray?`, every
  element of the element shape) and the array primitives F6a fires (`HeadOkT.arr*`: at levels `[0]`,
  where F6a computes; `emptyWithCapacity`, `size`, `push`, `pop`, `getInternal` (which traps out of
  range), `getD`, `set`, `setIfInBounds`, and `mk` on a `List` entry). Not `extract`, `copySlice`,
  `swap`: F6a has no case for them and is stuck;
* **the limb components** among the word operations (`wordArgsT`): `clz64`, `mulWideLo`, `mulWideHi`
  and the four carry and borrow components (ternary). Not `divWideQ`/`divWideR`, which F6w leaves
  stuck when the high word is not below the divisor;
* **empty recursors** (`HeadOkT.recrEmpty`, `casesEmpty`: `False.rec`, the absurd eliminator of
  `nomatch` and of a proof-guarded `List.getLast`), which F4 makes a trap on any arguments.

What is shared with the old judgment, unchanged: the signature (`Sig`), the **term judgment**
`HasShape` (it never mentions values, heads or traps; arrays enter only through the instances of
constants), `ScrutOk`, `Unfolds`, and the old special heads and resolutions, embedded (`HeadOkT.old`,
`HeadOfT.old`, `ValOk.toT`, `ConstOk.toT`). What is new: the value judgment `ValOkT` (the old one with
`pap` over `HeadOkT`, and `arr`), `ConstOkT`, `SigOkT`, and the progress proof `allOkT`, redone at
`ResOkT`.

`run_okT`: a shaped root on `Nat` arguments times out, traps, or returns a value of its result
shape; `neverStuck_of_shape_viewT`: `NeverStuck` of the viewed source, for any view that reads every
value of the result shape. Nothing in `IxCC.Shape.Src.Judgment` changes.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang later later_zero later_succ)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Progress
open IxCC.Shape (Shape arrows)

/-! ## The word operations of the judgment -/

/-- **The operand and result shapes of a word operation**, `wordArgs` and the limb components:
`clz64`, `mulWideLo`, `mulWideHi` (binary) and the carry and borrow components (ternary). F6w never
sticks on them (`wordValueT_ok`). Not the decisions (not primitives in W1) and not `divWideQ`,
`divWideR` (stuck when the high word is not below the divisor). -/
def wordArgsT (w : Width) : WordOp → Option (List Shape × Shape)
  | .ofNat => some ([.nat], .word w)
  | .toNat => some ([.word w], .nat)
  | .convert w' => some ([.word w], .word w')
  | .complement | .neg | .clz64 => some ([.word w], .word w)
  | .add | .sub | .mul | .div | .mod | .land | .lor | .xor | .shiftLeft | .shiftRight
  | .mulWideLo | .mulWideHi => some ([.word w, .word w], .word w)
  | .addCarryLo | .addCarryOut | .subBorrowLo | .subBorrowOut =>
    some ([.word w, .word w, .word w], .word w)
  | .decEq | .decLt | .decLe | .divWideQ | .divWideR => none

/-- `wordArgsT` extends `wordArgs`. -/
theorem wordArgsT_of_wordArgs {w : Width} {op : WordOp} {x : List Shape × Shape}
    (h : wordArgs w op = some x) : wordArgsT w op = some x := by
  cases op <;> first | exact h | simp [wordArgs] at h

/-! ## Arrays -/

/-- The pinned constructors F6a builds an array from (`Array.mk`, `List.nil`, `List.cons`) are
present. -/
def ArrKnown (p : Program) : Prop :=
  ∃ m nil cons : CId, p.known.arrayMk = some m ∧ p.known.listNil = some nil ∧
    p.known.listCons = some cons

/-- **Entry `d` of the signature is a `List` of elements of shape `e`**: one parameter, universe
`[0]`, and the constructors the pinned `List.nil` (no field) and `List.cons` (a field of shape `e`
and a field of entry `d`). Its values are the spines `Program.asList?` reads. -/
def ListEntry (p : Program) (sig : Sig) (d : Nat) (e : Shape) : Prop :=
  ∃ (D : DataDecl) (nil cons : CId), sig.datas d = some D ∧ D.params.length = 1 ∧ D.ls = [0] ∧
    p.known.listNil = some nil ∧ p.known.listCons = some cons ∧
    D.ctors = [(nil, []), (cons, [e, .data d])]

/-! ## Special heads -/

/-- **A special head fired on slots of shapes `σs` returns a `τ`, or traps.** The old heads
(`HeadOk`), the word operations of `wordArgsT`, and the array primitives F6a computes at levels
`[0]`. A position F6a does not force (the element type `α`, a proof) may have any shape. -/
inductive HeadOkT (p : Program) (sig : Sig) : Head → Levels → List Shape → Shape → Prop
  /-- every head of the old judgment -/
  | old {h : Head} {ls : Levels} {σs : List Shape} {τ : Shape} :
      HeadOk p sig h ls σs τ → HeadOkT p sig h ls σs τ
  /-- F6w at a word operation of `wordArgsT`; a word result's width has an entry -/
  | word (w : Width) (op : WordOp) (ls : Levels) (σs : List Shape) (τ : Shape) :
      wordArgsT w op = some (σs, τ) → wordResOk sig τ = true → HeadOkT p sig (.word w op) ls σs τ
  /-- `Array.emptyWithCapacity α n`: `#[]` -/
  | arrEmpty (sα e : Shape) : ArrKnown p →
      HeadOkT p sig (.array .emptyWithCapacity) [0] [sα, .nat] (.arr e none)
  /-- `Array.size α a` -/
  | arrSize (sα e : Shape) : HeadOkT p sig (.array .size) [0] [sα, .arr e none] .nat
  /-- `Array.push α a x` -/
  | arrPush (sα e : Shape) : ArrKnown p →
      HeadOkT p sig (.array .push) [0] [sα, .arr e none, e] (.arr e none)
  /-- `Array.pop α a` -/
  | arrPop (sα e : Shape) : ArrKnown p →
      HeadOkT p sig (.array .pop) [0] [sα, .arr e none] (.arr e none)
  /-- `Array.getInternal α a i h`: the element, or a trap out of range -/
  | arrGet (sα e sh : Shape) :
      HeadOkT p sig (.array .getInternal) [0] [sα, .arr e none, .nat, sh] e
  /-- `Array.getD α a i d` -/
  | arrGetD (sα e : Shape) : HeadOkT p sig (.array .getD) [0] [sα, .arr e none, .nat, e] e
  /-- `Array.set α a i x h` -/
  | arrSet (sα e sh : Shape) : ArrKnown p →
      HeadOkT p sig (.array .set) [0] [sα, .arr e none, .nat, e, sh] (.arr e none)
  /-- `Array.setIfInBounds α a i x` -/
  | arrSetIf (sα e : Shape) : ArrKnown p →
      HeadOkT p sig (.array .setIfInBounds) [0] [sα, .arr e none, .nat, e] (.arr e none)
  /-- `Array.mk α l` on a `List` entry -/
  | arrMk (sα e : Shape) (d : Nat) : ArrKnown p → ListEntry p sig d e →
      HeadOkT p sig (.array .mk) [0] [sα, .data d] (.arr e none)
  /-- `IxCC.NatRep.toLimbs n` (no level, no type parameter): the array of `n`'s canonical 64-bit
  limbs as `UInt64` words, where the pinned array constructors and `UInt64` are present and the
  64-bit width has an entry -/
  | natToLimbs (d : Nat) : ArrKnown p → p.known.uint64.isSome = true → sig.words .w64 = some d →
      HeadOkT p sig (.array .toLimbs) [] [.nat] (.arr (.word .w64) none)
  /-- `IxCC.NatRep.ofLimbs a` (no level, no type parameter): the natural `a`'s words denote -/
  | natOfLimbs : HeadOkT p sig (.array .ofLimbs) [] [.arr (.word .w64) none] .nat
  /-- F4: an empty recursor at these levels (`False.rec`, the absurd eliminator) traps, whatever
  its arguments -/
  | recrEmpty (r : CId) (ls : Levels) (σs : List Shape) (τ : Shape) (s kk : Bool)
      (lv np nmot nmin ni : Nat) (ind : CId) (rules : List Rule) (ty : Term) :
      p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some .empty →
      σs.length = np + nmot + nmin + ni + 1 → HeadOkT p sig (.recr r) ls σs τ
  /-- F4 at a `case` entry over an empty recursor: a trap -/
  | casesEmpty (c r : CId) (ls : Levels) (σs : List Shape) (τ : Shape) (s kk : Bool)
      (lv np nmot nmin ni : Nat) (ind : CId) (rules : List Rule) (ty : Term) :
      p.table.resolveOf c = some (.case r) →
      p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some .empty →
      σs.length = np + 1 + ni + 1 + nmin → HeadOkT p sig (.cases c) ls σs τ

/-! ## The value judgment -/

mutual

/-- **A value has a shape** (`ValOk`, with `pap` over `HeadOkT` and arrays). -/
inductive ValOkT (p : Program) (sig : Sig) : Value → Shape → Prop
  | lit {n : Nat} : ValOkT p sig (.lit n) .nat
  | enum {c : CId} {ls : Levels} {I : CId} {cs : List CId} :
      sig.enums I = some cs → c ∈ cs → ValOkT p sig (.con c ls [] []) (.enum I)
  | data {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value} {d : Nat} {D : DataDecl}
      {j : Nat} {fl : List Shape} :
      sig.datas d = some D → D.ctors[j]? = some (c, fl) → ps.length = D.params.length →
      ValsOkT p sig fs fl → ls = D.ls → ValOkT p sig (.con c ls ps fs) (.data d)
  /-- a string literal, by its constructor form (E9, `Program.strExpand?`) -/
  | str {t : String} {e : Value} {d : Nat} :
      p.strExpand? t = some e → ValOkT p sig e (.data d) → ValOkT p sig (.str t) (.data d)
  | irr {t : Option Term} {ρ : List Slot} {ls : Levels} : ValOkT p sig (.irr t ρ ls) .irr
  | natLt {n b : Nat} : n < b → ValOkT p sig (.lit n) (.natLt b)
  | word {v : Value} {w : Width} {n d : Nat} :
      p.asWord? w v = some n → sig.words w = some d → ValOkT p sig v (.data d) →
      ValOkT p sig v (.word w)
  | inter {v : Value} {a b : Shape} :
      ValOkT p sig v a → ValOkT p sig v b → ValOkT p sig v (.inter a b)
  | any {v : Value} : ValOkT p sig v .any
  | clo {b : Binder} {d body : Term} {ρ : List Slot} {ls : Levels} {Γ : List Shape}
      {σ τ : Shape} :
      b.propWhen.allowsBeta ls = true → EnvOkT p sig ρ Γ → HasShape sig ls (σ :: Γ) body τ →
      ValOkT p sig (.clo b d body ρ ls) (.fn σ τ)
  | pap (h : Head) (ls : Levels) (args : List Slot) (σs done rest : List Shape)
      (τ σ : Shape) :
      HeadOkT p sig h ls σs τ → σs = done ++ rest → EnvOkT p sig args done → rest ≠ [] →
      σ = arrows rest τ → ValOkT p sig (.pap h ls args) σ
  /-- an array: the value F6a reads, every element of the element shape -/
  | arr {v : Value} {xs : List Value} {e : Shape} :
      p.asArray? v = some xs → (∀ x, x ∈ xs → ValOkT p sig x e) → ValOkT p sig v (.arr e none)

/-- **A slot has a shape**: a value's, or a thunk's by its code. -/
inductive SlotOkT (p : Program) (sig : Sig) : Slot → Shape → Prop
  | val {v : Value} {σ : Shape} : ValOkT p sig v σ → SlotOkT p sig (.val v) σ
  | name {t : Term} {ρ : List Slot} {ls : Levels} {Γ : List Shape} {σ : Shape} :
      EnvOkT p sig ρ Γ → HasShape sig ls Γ t σ → SlotOkT p sig (.name t ρ ls) σ

/-- **Slots have shapes**, one by one. -/
inductive EnvOkT (p : Program) (sig : Sig) : List Slot → List Shape → Prop
  | nil : EnvOkT p sig [] []
  | cons {s : Slot} {ρ : List Slot} {σ : Shape} {Γ : List Shape} :
      SlotOkT p sig s σ → EnvOkT p sig ρ Γ → EnvOkT p sig (s :: ρ) (σ :: Γ)

/-- **Values have shapes**, one by one. -/
inductive ValsOkT (p : Program) (sig : Sig) : List Value → List Shape → Prop
  | nil : ValsOkT p sig [] []
  | cons {v : Value} {vs : List Value} {σ : Shape} {Γ : List Shape} :
      ValOkT p sig v σ → ValsOkT p sig vs Γ → ValsOkT p sig (v :: vs) (σ :: Γ)

end

/-- **An outcome is a timeout, a trap, or a value of the shape**: never stuck, never a resource
failure. -/
def ResOkT (p : Program) (sig : Sig) (σ : Shape) (r : Result Value) : Prop :=
  r = .timeout ∨ r = .trap ∨ ∃ v, r = .ok v ∧ ValOkT p sig v σ

/-- δ of `c` is the special head `h`: the old resolutions, and an array primitive. -/
inductive HeadOfT (p : Program) : CId → Head → Prop
  | old {c : CId} {h : Head} : HeadOf p c h → HeadOfT p c h
  | array {c thm : CId} {op : ArrayOp} : p.table.resolveOf c = some (.array op thm) →
      HeadOfT p c (.array op)

/-- **A constant resolves in the program as an instance says** (`ConstOk` over `HeadOfT`,
`HeadOkT`). -/
inductive ConstOkT (p : Program) (sig : Sig) : CId → Levels → Shape → Prop
  | body {c : CId} {ls : Levels} {σ : Shape} {t : Term} :
      Unfolds p c t → HasShape sig ls [] t σ → ConstOkT p sig c ls σ
  | head {c : CId} {ls : Levels} {h : Head} {σs : List Shape} {τ : Shape} :
      HeadOfT p c h → HeadOkT p sig h ls σs τ → ConstOkT p sig c ls (arrows σs τ)
  | zero {c : CId} {ls : Levels} {s : Bool} {lv : Nat} {ind : CId} {cidx : Nat} {ty : Term} :
      p.table.resolveOf c = none → p.decl? c = some (.ctor s lv ind cidx 0 0 ty) →
      (some c == p.known.natZero) = true → ConstOkT p sig c ls .nat
  | enumCtor {c : CId} {ls : Levels} {I : CId} {cs : List CId} :
      p.table.resolveOf c = none → sig.enums I = some cs → c ∈ cs →
      ConstOkT p sig c ls (.enum I)

/-- **The program agrees with the signature** (`SigOk` at `ConstOkT` and `ValOkT`). -/
structure SigOkT (p : Program) (sig : Sig) : Prop where
  inst : ∀ c ls σ, sig.inst c ls σ → ConstOkT p sig c ls σ
  enums : ∀ I cs, sig.enums I = some cs → ∀ i c, cs[i]? = some c →
    ∃ s lv ty, p.decl? c = some (.ctor s lv I i 0 0 ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  datas : ∀ d D, sig.datas d = some D → ∀ j c fl, D.ctors[j]? = some (c, fl) →
    ∃ s lv ty, p.decl? c = some (.ctor s lv D.ind j D.params.length fl.length ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  structs : ∀ d D, sig.datas d = some D → D.struct = true → ∀ c fl, D.ctors = [(c, fl)] →
    ∃ s lv np ni ty, p.decl? D.ind = some (.induct s lv np ni ty [c])
  words : ∀ w d, sig.words w = some d → ∀ n, n < w.size →
    ∃ v, p.mkWord? w n = some v ∧ p.asWord? w v = some n ∧ ValOkT p sig v (.data d)
  wordsRange : ∀ w d v, sig.words w = some d → ValOkT p sig v (.data d) →
    ∃ n, p.asWord? w v = some n
  strs : ∀ d, sig.str = some d → ∀ s, ∃ e, p.strExpand? s = some e ∧ ValOkT p sig e (.data d)
  /-- field 0 of a structure the signature reads from an array (`HasShape.projArr`) is the array's
  list, a value of the entry the signature names -/
  arrLists : ∀ s e d, sig.arrList s e = some d → ∀ v xs, p.asArray? v = some xs →
    (∀ x, x ∈ xs → ValOkT p sig x e) →
    ∃ l, p.projectField s 0 v = .ok l ∧ ValOkT p sig l (.data d)

variable {p : Program} {sig : Sig}

/-! ## The old judgment embeds -/

mutual

theorem ValOk.toT {v : Value} {σ : Shape} : ValOk p sig v σ → ValOkT p sig v σ
  | .lit => .lit
  | .enum h1 h2 => .enum h1 h2
  | .data hD hc hps hfs hls => .data hD hc hps (ValsOk.toT hfs) hls
  | .str hE he => .str hE (ValOk.toT he)
  | .irr => .irr
  | .natLt h => .natLt h
  | .word ha hw hd => .word ha hw (ValOk.toT hd)
  | .inter ha hb => .inter (ValOk.toT ha) (ValOk.toT hb)
  | .any => .any
  | .clo hb hρ hbody => .clo hb (EnvOk.toT hρ) hbody
  | .pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    .pap h ls args σs done rest τ σ (.old hh) hσs (EnvOk.toT hargs) hrest hσ

theorem SlotOk.toT {s : Slot} {σ : Shape} : SlotOk p sig s σ → SlotOkT p sig s σ
  | .val hv => .val (ValOk.toT hv)
  | .name hρ ht => .name (EnvOk.toT hρ) ht

theorem EnvOk.toT {ρ : List Slot} {Γ : List Shape} : EnvOk p sig ρ Γ → EnvOkT p sig ρ Γ
  | .nil => .nil
  | .cons hs hρ => .cons (SlotOk.toT hs) (EnvOk.toT hρ)

theorem ValsOk.toT {vs : List Value} {Γ : List Shape} : ValsOk p sig vs Γ → ValsOkT p sig vs Γ
  | .nil => .nil
  | .cons hv hvs => .cons (ValOk.toT hv) (ValsOk.toT hvs)

end

/-- Every constant the old judgment resolves, this one resolves. -/
theorem ConstOk.toT {c : CId} {ls : Levels} {σ : Shape} (h : ConstOk p sig c ls σ) :
    ConstOkT p sig c ls σ := by
  cases h with
  | body hu ht => exact .body hu ht
  | head hof hh => exact .head (.old hof) (.old hh)
  | zero hres hdecl hz => exact .zero hres hdecl hz
  | enumCtor hres hI hc => exact .enumCtor hres hI hc

/-! ## Outcomes -/

theorem ResOkT.timeout {σ : Shape} : ResOkT p sig σ .timeout := .inl rfl

theorem ResOkT.trap {σ : Shape} : ResOkT p sig σ .trap := .inr (.inl rfl)

/-- An outcome followed by a step that keeps `ResOkT` on every value of the shape. -/
theorem ResOkT.bind {σ τ : Shape} {r : Result Value} {f : Value → Result Value}
    (h : ResOkT p sig σ r) (hf : ∀ v, ValOkT p sig v σ → ResOkT p sig τ (f v)) :
    ResOkT p sig τ (r.bind f) := by
  rcases h with rfl | rfl | ⟨v, rfl, hv⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact hf v hv

/-! ## Slots against shapes -/

theorem EnvOkT.get : ∀ (ρ : List Slot) (Γ : List Shape), EnvOkT p sig ρ Γ →
    ∀ (i : Nat) (σ : Shape), Γ[i]? = some σ → ∃ s, ρ[i]? = some s ∧ SlotOkT p sig s σ
  | [], _, h, i, σ, hi => by
    cases h
    simp at hi
  | s :: ρ, _, h, i, σ, hi => by
    cases h with
    | cons hs hρ =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨s, List.getElem?_cons_zero, hs⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact EnvOkT.get ρ _ hρ i σ hi

theorem EnvOkT.getD {ρ : List Slot} {Γ : List Shape} (h : EnvOkT p sig ρ Γ) {i : Nat}
    {σ : Shape} (hi : Γ[i]? = some σ) : SlotOkT p sig (ρ.getD i default) σ := by
  obtain ⟨s, hs, hok⟩ := EnvOkT.get ρ Γ h i σ hi
  rw [List.getD_eq_getElem?_getD, hs]
  exact hok

theorem EnvOkT.length : ∀ (ρ : List Slot) (Γ : List Shape), EnvOkT p sig ρ Γ →
    ρ.length = Γ.length
  | [], _, h => by
    cases h
    rfl
  | s :: ρ, _, h => by
    cases h with
    | cons hs hρ => simp [EnvOkT.length ρ _ hρ]

theorem EnvOkT.append : ∀ (ρ₁ : List Slot) (Γ₁ : List Shape) {ρ₂ : List Slot}
    {Γ₂ : List Shape},
    EnvOkT p sig ρ₁ Γ₁ → EnvOkT p sig ρ₂ Γ₂ → EnvOkT p sig (ρ₁ ++ ρ₂) (Γ₁ ++ Γ₂)
  | [], _, _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | s :: ρ₁, _, _, _, h₁, h₂ => by
    cases h₁ with
    | cons hs hρ => exact .cons hs (EnvOkT.append ρ₁ _ hρ h₂)

theorem EnvOkT.reverse : ∀ (ρ : List Slot) (Γ : List Shape), EnvOkT p sig ρ Γ →
    EnvOkT p sig ρ.reverse Γ.reverse
  | [], _, h => by
    cases h
    exact .nil
  | s :: ρ, _, h => by
    cases h with
    | cons hs hρ =>
      rw [List.reverse_cons, List.reverse_cons]
      exact EnvOkT.append _ _ (EnvOkT.reverse ρ _ hρ) (.cons hs .nil)

theorem EnvOkT.cons_inv {ρ : List Slot} {σ : Shape} {Γ : List Shape}
    (h : EnvOkT p sig ρ (σ :: Γ)) :
    ∃ s ρ', ρ = s :: ρ' ∧ SlotOkT p sig s σ ∧ EnvOkT p sig ρ' Γ := by
  cases h with
  | cons hs hρ => exact ⟨_, _, rfl, hs, hρ⟩

theorem EnvOkT.nil_inv {ρ : List Slot} (h : EnvOkT p sig ρ []) : ρ = [] := by
  cases h
  rfl

theorem slotOkT_irrNone (ls : Levels) : SlotOkT p sig (Slot.irrNone ls) .irr := .val .irr

/-- The fields F3 hands a rule have the shapes `srcShape` says. -/
theorem envOkT_fields {ls : Levels} {indices : List Slot} {idx : List Shape}
    (h : EnvOkT p sig indices idx) : ∀ srcs : List FieldSrc,
    EnvOkT p sig (srcs.map (fieldSlot ls indices)) (srcs.map (srcShape idx))
  | [] => .nil
  | .proof :: rest => .cons (slotOkT_irrNone ls) (envOkT_fields h rest)
  | .index i :: rest => by
    refine .cons ?_ (envOkT_fields h rest)
    show SlotOkT p sig (indices.getD i (Slot.irrNone ls)) (idx.getD i .irr)
    cases hi : idx[i]? with
    | some σ =>
      obtain ⟨s, hs, hok⟩ := EnvOkT.get indices idx h i σ hi
      have e1 : indices.getD i (Slot.irrNone ls) = s := by
        rw [List.getD_eq_getElem?_getD, hs]
        rfl
      have e2 : idx.getD i Shape.irr = σ := by
        rw [List.getD_eq_getElem?_getD, hi]
        rfl
      rw [e1, e2]
      exact hok
    | none =>
      have hlen := EnvOkT.length _ _ h
      have hi' : idx.length ≤ i := List.getElem?_eq_none_iff.1 hi
      have hn : indices[i]? = none := List.getElem?_eq_none_iff.2 (by omega)
      have e1 : indices.getD i (Slot.irrNone ls) = Slot.irrNone ls := by
        rw [List.getD_eq_getElem?_getD, hn]
        rfl
      have e2 : idx.getD i Shape.irr = Shape.irr := by
        rw [List.getD_eq_getElem?_getD, hi]
        rfl
      rw [e1, e2]
      exact slotOkT_irrNone ls

/-- The fields F3 hands a minor at a `case` entry. -/
theorem envOkT_fields_lt {ls : Levels} {indices : List Slot} {idx rest : List Shape}
    (h : EnvOkT p sig indices (idx ++ rest)) : ∀ srcs : List FieldSrc,
    (∀ (i : Nat), FieldSrc.index i ∈ srcs → i < idx.length) →
    EnvOkT p sig (srcs.map (fieldSlot ls indices)) (srcs.map (srcShape idx))
  | [], _ => .nil
  | .proof :: rest', hlt =>
    .cons (slotOkT_irrNone ls)
      (envOkT_fields_lt h rest' fun i hi => hlt i (List.mem_cons_of_mem _ hi))
  | .index i :: rest', hlt => by
    refine .cons ?_ (envOkT_fields_lt h rest' fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    show SlotOkT p sig (indices.getD i (Slot.irrNone ls)) (idx.getD i .irr)
    have hi : i < idx.length := hlt i List.mem_cons_self
    have hσ : (idx ++ rest)[i]? = some idx[i] := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    obtain ⟨s, hs, hok⟩ := EnvOkT.get indices _ h i _ hσ
    have e1 : indices.getD i (Slot.irrNone ls) = s := by
      rw [List.getD_eq_getElem?_getD, hs]
      rfl
    have e2 : idx.getD i Shape.irr = idx[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    rw [e1, e2]
    exact hok

theorem EnvOkT.take : ∀ (Γ₁ : List Shape) (ρ : List Slot) {Γ₂ : List Shape},
    EnvOkT p sig ρ (Γ₁ ++ Γ₂) → EnvOkT p sig (ρ.take Γ₁.length) Γ₁
  | [], _, _, _ => .nil
  | σ :: Γ₁, ρ, Γ₂, h => by
    have h' : EnvOkT p sig ρ (σ :: (Γ₁ ++ Γ₂)) := h
    cases h' with
    | cons hs hρ => exact .cons hs (EnvOkT.take Γ₁ _ hρ)

theorem EnvOkT.drop : ∀ (Γ₁ : List Shape) (ρ : List Slot) {Γ₂ : List Shape},
    EnvOkT p sig ρ (Γ₁ ++ Γ₂) → EnvOkT p sig (ρ.drop Γ₁.length) Γ₂
  | [], _, _, h => h
  | σ :: Γ₁, ρ, Γ₂, h => by
    have h' : EnvOkT p sig ρ (σ :: (Γ₁ ++ Γ₂)) := h
    cases h' with
    | cons hs hρ => exact EnvOkT.drop Γ₁ _ hρ

theorem ValsOkT.toEnv : ∀ (vs : List Value) (Γ : List Shape), ValsOkT p sig vs Γ →
    EnvOkT p sig (vs.map Slot.val) Γ
  | [], _, h => by
    cases h
    exact .nil
  | v :: vs, _, h => by
    cases h with
    | cons hv hvs => exact .cons (.val hv) (ValsOkT.toEnv vs _ hvs)

theorem ValsOkT.get : ∀ (vs : List Value) (Γ : List Shape), ValsOkT p sig vs Γ →
    ∀ (i : Nat) (σ : Shape), Γ[i]? = some σ → ∃ v, vs[i]? = some v ∧ ValOkT p sig v σ
  | [], _, h, i, σ, hi => by
    cases h
    simp at hi
  | v :: vs, _, h, i, σ, hi => by
    cases h with
    | cons hv hvs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨v, List.getElem?_cons_zero, hv⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact ValsOkT.get vs _ hvs i σ hi

theorem EnvOkT.all_replicate {σ : Shape} : ∀ (n : Nat) (ρ : List Slot),
    EnvOkT p sig ρ (List.replicate n σ) → ∀ s, s ∈ ρ → SlotOkT p sig s σ
  | 0, ρ, h, s, hs => by
    have h' : EnvOkT p sig ρ [] := h
    cases h'
    cases hs
  | n + 1, ρ, h, s, hs => by
    have h' : EnvOkT p sig ρ (σ :: List.replicate n σ) := h
    cases h' with
    | cons h1 hρ =>
      rcases List.mem_cons.1 hs with rfl | hs'
      · exact h1
      · exact EnvOkT.all_replicate n _ hρ s hs'

theorem envOkT_lits : ∀ ns : List Nat,
    EnvOkT p sig ((ns.map Value.lit).map Slot.val) (List.replicate ns.length .nat)
  | [] => .nil
  | n :: ns => by
    show EnvOkT p sig (Slot.val (Value.lit n) :: (ns.map Value.lit).map Slot.val)
      (Shape.nat :: List.replicate ns.length .nat)
    exact .cons (.val .lit) (envOkT_lits ns)

theorem ValsOkT.nil_inv {vs : List Value} (h : ValsOkT p sig vs []) : vs = [] := by
  cases h
  rfl

theorem ValsOkT.one_inv {vs : List Value} {σ : Shape} (h : ValsOkT p sig vs [σ]) :
    ∃ a, vs = [a] ∧ ValOkT p sig a σ := by
  cases h with
  | cons ha hvs =>
    cases hvs
    exact ⟨_, rfl, ha⟩

theorem ValsOkT.two_inv {vs : List Value} {σ₁ σ₂ : Shape} (h : ValsOkT p sig vs [σ₁, σ₂]) :
    ∃ a b, vs = [a, b] ∧ ValOkT p sig a σ₁ ∧ ValOkT p sig b σ₂ := by
  cases h with
  | cons ha hvs =>
    cases hvs with
    | cons hb hnil =>
      cases hnil
      exact ⟨_, _, rfl, ha, hb⟩

theorem ValsOkT.three_inv {vs : List Value} {σ₁ σ₂ σ₃ : Shape}
    (h : ValsOkT p sig vs [σ₁, σ₂, σ₃]) :
    ∃ a b c, vs = [a, b, c] ∧ ValOkT p sig a σ₁ ∧ ValOkT p sig b σ₂ ∧ ValOkT p sig c σ₃ := by
  cases h with
  | cons ha hvs =>
    cases hvs with
    | cons hb hvs' =>
      cases hvs' with
      | cons hc hnil =>
        cases hnil
        exact ⟨_, _, _, rfl, ha, hb, hc⟩

/-! ## Canonical forms, by inversion of the value judgment -/

theorem ValOkT.nat_inv {v : Value} (h : ValOkT p sig v .nat) : ∃ n, v = .lit n := by
  cases h with
  | lit => exact ⟨_, rfl⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

theorem ValOkT.enum_inv {v : Value} {I : CId} (h : ValOkT p sig v (.enum I)) :
    ∃ c ls cs, v = .con c ls [] [] ∧ sig.enums I = some cs ∧ c ∈ cs := by
  cases h with
  | enum hI hc => exact ⟨_, _, _, rfl, hI, hc⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- Canonical forms at a data entry, with everything the rule states, read as a constructor
(`Program.ctorForm`, which reads a string literal as its constructor form). -/
theorem ValOkT.data_inv_all {v : Value} {d : Nat} (h : ValOkT p sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (D : DataDecl) (j : Nat)
      (fl : List Shape), p.ctorForm v = .con c ls ps fs ∧ sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ps.length = D.params.length ∧ ls = D.ls ∧
      ValsOkT p sig fs fl := by
  cases h with
  | data hD hc hps hfs hls => exact ⟨_, _, _, _, _, _, _, rfl, hD, hc, hps, hls, hfs⟩
  | str hE he =>
    obtain ⟨c, fs, rfl⟩ := Program.strExpand?_con hE
    cases he with
    | data hD hc hps hfs hls =>
      refine ⟨_, _, _, _, _, _, _, ?_, hD, hc, hps, hls, hfs⟩
      simp only [Program.ctorForm, hE, Option.getD_some]
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

theorem ValOkT.data_inv {v : Value} {d : Nat} (h : ValOkT p sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (D : DataDecl) (j : Nat)
      (fl : List Shape), p.ctorForm v = .con c ls ps fs ∧ sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ps.length = D.params.length ∧ ValsOkT p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hps, -, hfs⟩ := h.data_inv_all
  exact ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hps, hfs⟩

theorem ValOkT.inter_inv {v : Value} {a b : Shape} (h : ValOkT p sig v (.inter a b)) :
    ValOkT p sig v a ∧ ValOkT p sig v b := by
  cases h with
  | inter ha hb => exact ⟨ha, hb⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

theorem ValOkT.natLt_inv {v : Value} {b : Nat} (h : ValOkT p sig v (.natLt b)) :
    ∃ n, v = .lit n ∧ n < b := by
  cases h with
  | natLt hn => exact ⟨_, rfl, hn⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

theorem ValOkT.word_inv {v : Value} {w : Width} (h : ValOkT p sig v (.word w)) :
    ∃ n d, p.asWord? w v = some n ∧ sig.words w = some d ∧ ValOkT p sig v (.data d) := by
  cases h with
  | word ha hw hd => exact ⟨_, _, ha, hw, hd⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- **Canonical forms at an array**: the value F6a reads, every element of the element shape. -/
theorem ValOkT.arr_inv {v : Value} {e : Shape} {n : Option Nat} (h : ValOkT p sig v (.arr e n)) :
    n = none ∧ ∃ xs, p.asArray? v = some xs ∧ ∀ x, x ∈ xs → ValOkT p sig x e := by
  cases h with
  | arr hv hxs => exact ⟨rfl, _, hv, hxs⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-! ## F2, F5 -/

theorem selectRuleT_data (hsig : SigOkT p sig) {d : Nat} {D : DataDecl} {v : Value}
    (hD : sig.datas d = some D) (hv : ValOkT p sig v (.data d)) :
    ∃ j fs fl, p.selectRule D.ind D.params.length v = some (j, fs) ∧
      (D.ctors.map fun e => e.2)[j]? = some fl ∧ EnvOkT p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D', j, fl, hcf, hD', hc, hps, hfs⟩ := hv.data_inv
  rw [hD] at hD'
  cases hD'
  obtain ⟨s, lv, ty, hdecl, -, -⟩ := hsig.datas _ _ hD j c fl hc
  refine ⟨j, fs.map Slot.val, fl, ?_, ?_, ValsOkT.toEnv _ _ hfs⟩
  · rw [← Program.selectRule_ctorForm, hcf]
    simp [Program.selectRule, hdecl, hps]
  · simp [hc]

/-- **F2 and F5 select a rule** on a value of the scrutinised shape. -/
theorem selectRuleT_ok (hsig : SigOkT p sig) {σ : Shape} {ind : CId} {np : Nat}
    {flds : List (List Shape)} {v : Value} (hs : ScrutOk p sig σ ind np flds)
    (hv : ValOkT p sig v σ) :
    ∃ j fs fl, p.selectRule ind np v = some (j, fs) ∧ flds[j]? = some fl ∧
      EnvOkT p sig fs fl := by
  cases hs with
  | @data d D hD => exact selectRuleT_data hsig hD hv
  | @word w d D hw hD =>
    obtain ⟨n, d', -, hw', hvd⟩ := hv.word_inv
    rw [hw] at hw'
    cases hw'
    exact selectRuleT_data hsig hD hvd
  | enum hI =>
    obtain ⟨c, ls, cs', rfl, hI', hc⟩ := hv.enum_inv
    rw [hI] at hI'
    cases hI'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc
    obtain ⟨s, lv, ty, hdecl, -, -⟩ := hsig.enums _ _ hI i c hi
    refine ⟨i, [], [], ?_, ?_, .nil⟩
    · simp [Program.selectRule, hdecl]
    · simp [hi]
  | nat hN =>
    obtain ⟨n, rfl⟩ := hv.nat_inv
    cases n with
    | zero => exact ⟨0, [], [], by simp [Program.selectRule, hN], rfl, .nil⟩
    | succ n =>
      exact ⟨1, [.val (.lit n)], [.nat], by simp [Program.selectRule, hN], rfl,
        .cons (.val .lit) .nil⟩

/-- A special head's arity is the number of shapes it is fired on. -/
theorem HeadOkT.arity (hsig : SigOkT p sig) {h : Head} {ls : Levels} {σs : List Shape}
    {τ : Shape} (hh : HeadOkT p sig h ls σs τ) : p.headArity h = σs.length := by
  cases hh with
  | old hh =>
    cases hh with
    | prim op ls hp => simp [Program.headArity]
    | pred op ls B t f cs hp ht hf hB htm hfm => simp [Program.headArity]
    | succ c ls s lv ind cidx ty hdecl hz hs => simp [Program.headArity, hdecl]
    | ctor c ls d D j ps fl hD hc hps =>
      obtain ⟨s, lv, ty, hdecl, -, -⟩ := hsig.datas _ _ hD j c fl hc
      simp [Program.headArity, hdecl, hps]
    | ctorAny c ls s lv ind cidx np nf ty σs hdecl hz hs hlen =>
      simp [Program.headArity, hdecl, hlen]
    | ctorWord c ls d D j ps fl w hD hc hps hls hw =>
      obtain ⟨s, lv, ty, hdecl, -, -⟩ := hsig.datas _ _ hD j c fl hc
      simp [Program.headArity, hdecl, hps]
    | cases c r ls ps σ ind flds τ s kk lv nmot rules ty hres hdecl hkind hscrut =>
      simp [Program.headArity, hres, hdecl] <;> omega
    | casesSub c r ls ps idx maj τ s kk lv nmot ind rules ty w srcs hres hdecl hkind hlt =>
      simp [Program.headArity, hres, hdecl] <;> omega
    | recr r ls ps σ ind flds ms τ s kk lv rules ty hdecl hkind hscrut hrules =>
      simp [Program.headArity, hdecl, Decl.recArity] <;> omega
    | recrSub r ls pre idx maj τ s kk lv np nmot nmin ind rules ty w srcs rule body hdecl hkind
        hpre hrule hpeel hbody =>
      simp [Program.headArity, hdecl, Decl.recArity, hpre] <;> omega
    | word w op ls σs τ h hτ =>
      cases op <;> simp only [wordArgs, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
        (obtain ⟨rfl, -⟩ := h; simp [Program.headArity, WordOp.srcArity, WordOp.isDivWide, WordOp.arity])
  | word w op ls σs τ h hτ =>
    cases op <;> simp only [wordArgsT, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
      (obtain ⟨rfl, -⟩ := h; simp [Program.headArity, WordOp.srcArity, WordOp.isDivWide, WordOp.arity])
  | arrEmpty sα e hk => rfl
  | arrSize sα e => rfl
  | arrPush sα e hk => rfl
  | arrPop sα e hk => rfl
  | arrGet sα e sh => rfl
  | arrGetD sα e => rfl
  | arrSet sα e sh hk => rfl
  | arrSetIf sα e hk => rfl
  | arrMk sα e d hk hL => rfl
  | natToLimbs d hk hu hw => rfl
  | natOfLimbs => rfl
  | recrEmpty r ls σs τ s kk lv np nmot nmin ni ind rules ty hdecl _ hlen =>
    simp [Program.headArity, hdecl, Decl.recArity, hlen]
  | casesEmpty c r ls σs τ s kk lv np nmot nmin ni ind rules ty hres hdecl _ hlen =>
    simp [Program.headArity, hres, hdecl, hlen]

/-! ## F4 at an empty recursor -/

theorem fire_recr_empty (p : Program) (k : Nat) (ls : Levels) (r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .empty) :
    fire p k (.recr r) ls args = later k fun _ => .trap := by
  rw [fire_recr]
  simp only [hdecl, hkind] <;> rfl

theorem fire_cases_empty (p : Program) (k : Nat) (ls : Levels) (c r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hres : p.table.resolveOf c = some (.case r))
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .empty) :
    fire p k (.cases c) ls args = later k fun _ => .trap := by
  rw [fire_cases]
  simp only [hres, hdecl, hkind] <;> rfl

/-! ## F6w on words -/

/-- **F6w's result on words of `wordArgsT`**: on forced operands of the operation's shapes it
returns a value of the result shape. -/
theorem wordValueT_ok (hsig : SigOkT p sig) {w : Width} {op : WordOp} {σs : List Shape}
    {τ : Shape} (h : wordArgsT w op = some (σs, τ)) (hτ : wordResOk sig τ = true)
    {vs : List Value} (hvs : ValsOkT p sig vs σs) :
    ∃ v, p.wordValue w op vs = .ok v ∧ ValOkT p sig v τ := by
  have hS : 0 < w.size := w.size_pos
  have h256 : 256 ≤ w.size := by cases w <;> decide
  have hres : ∀ (w' : Width) (n : Nat), n < w'.size → wordResOk sig (.word w') = true →
      ∃ v, p.wordResult (.word w' n) = .ok v ∧ ValOkT p sig v (.word w') := by
    intro w' n hn hs
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v, hmk, has, hvd⟩ := hsig.words w' d hd n hn
    exact ⟨v, by simp [Program.wordResult, hmk, IxCC.Sem.Result.ofOption], .word has hd hvd⟩
  -- two word operands, a word result `f x y`
  have hbin : ∀ (f : Nat → Nat → Nat), (∀ x y, x < w.size → y < w.size → f x y < w.size) →
      σs = [.word w, .word w] → τ = .word w → op.arity = 2 →
      (∀ x y, op.eval w x y = .word w (f x y)) →
      ∃ v, p.wordValue w op vs = .ok v ∧ ValOkT p sig v τ := by
    intro f hf hσ hτ' har he
    subst hσ
    subst hτ'
    obtain ⟨a, b, rfl, ha, hb⟩ := hvs.two_inv
    obtain ⟨x, -, hax, -, -⟩ := ha.word_inv
    obtain ⟨y, -, hby, -, -⟩ := hb.word_inv
    have hw : p.wordValue w op [a, b] = p.wordResult (op.eval w x y) := by
      simp [Program.wordValue, har, hax, hby]
    rw [hw, he]
    exact hres w _ (hf x y (asWord_lt hax) (asWord_lt hby)) hτ
  -- one word operand, a word result `f x`
  have hun : ∀ (w' : Width) (f : Nat → Nat), (∀ x, x < w.size → f x < w'.size) →
      σs = [.word w] → τ = .word w' → op.arity = 1 → op ≠ .ofNat →
      (∀ x y, op.eval w x y = .word w' (f x)) →
      ∃ v, p.wordValue w op vs = .ok v ∧ ValOkT p sig v τ := by
    intro w' f hf hσ hτ' har hno he
    subst hσ
    subst hτ'
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨x, -, hax, -, -⟩ := ha.word_inv
    have hw : p.wordValue w op [a] = p.wordResult (op.eval w x 0) := by
      cases op <;> first | exact absurd rfl hno | simp [Program.wordValue, har, hax]
    rw [hw, he]
    exact hres w' _ (hf x (asWord_lt hax)) hτ
  -- three word operands, a word result `f x y z`
  have hter : ∀ (f : Nat → Nat → Nat → Nat),
      (∀ x y z, x < w.size → y < w.size → z < w.size → f x y z < w.size) →
      σs = [.word w, .word w, .word w] → τ = .word w → op.arity = 3 →
      (∀ x y z, op.eval3 w x y z = some (.word w (f x y z))) →
      ∃ v, p.wordValue w op vs = .ok v ∧ ValOkT p sig v τ := by
    intro f hf hσ hτ' har he
    subst hσ
    subst hτ'
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := hvs.three_inv
    obtain ⟨x, -, hax, -, -⟩ := ha.word_inv
    obtain ⟨y, -, hby, -, -⟩ := hb.word_inv
    obtain ⟨z, -, hcz, -, -⟩ := hc.word_inv
    have hw : p.wordValue w op [a, b, c] = p.wordResult (.word w (f x y z)) := by
      simp [Program.wordValue, har, hax, hby, hcz, he]
    rw [hw]
    exact hres w _ (hf x y z (asWord_lt hax) (asWord_lt hby) (asWord_lt hcz)) hτ
  cases op <;> simp only [wordArgsT, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨hσ, hτ'⟩ := h
  · exact hbin (fun x y => (x + y) % w.size) (fun x y _ _ => Nat.mod_lt _ hS) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => (w.size - y + x) % w.size) (fun x y _ _ => Nat.mod_lt _ hS) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => (x * y) % w.size) (fun x y _ _ => Nat.mod_lt _ hS) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x / y) (fun x y hx _ => Nat.lt_of_le_of_lt (Nat.div_le_self x y) hx)
      hσ.symm hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x % y) (fun x y hx _ => Nat.lt_of_le_of_lt (Nat.mod_le x y) hx)
      hσ.symm hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x &&& y) (fun x y hx _ => Nat.lt_of_le_of_lt Nat.and_le_left hx)
      hσ.symm hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x ||| y) (fun x y hx hy => Nat.or_lt_two_pow hx hy) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x ^^^ y) (fun x y hx hy => Nat.xor_lt_two_pow hx hy) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => (x <<< (y % w.bits)) % w.size) (fun x y _ _ => Nat.mod_lt _ hS)
      hσ.symm hτ'.symm rfl (fun _ _ => rfl)
  · exact hbin (fun x y => x >>> (y % w.bits))
      (fun x y hx _ => Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx) hσ.symm hτ'.symm rfl
      (fun _ _ => rfl)
  · exact hun w (fun x => (w.size - 1) ^^^ x)
      (fun x hx => Nat.xor_lt_two_pow (Nat.sub_lt hS Nat.one_pos) hx) hσ.symm hτ'.symm rfl
      (by simp) (fun _ _ => rfl)
  · exact hun w (fun x => (w.size - x) % w.size) (fun x _ => Nat.mod_lt _ hS) hσ.symm
      hτ'.symm rfl (by simp) (fun _ _ => rfl)
  · -- `ofNat`: a `Nat` operand
    subst hσ
    subst hτ'
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨x, rfl⟩ := ha.nat_inv
    have hw : p.wordValue w .ofNat [.lit x] = p.wordResult (.word w (x % w.size)) := by
      simp [Program.wordValue, WordOp.arity, WordOp.eval]
    rw [hw]
    exact hres w _ (Nat.mod_lt _ hS) hτ
  · -- `toNat`: a `Nat` result
    subst hσ
    subst hτ'
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨x, -, hax, -, -⟩ := ha.word_inv
    refine ⟨.lit x, ?_, .lit⟩
    simp [Program.wordValue, WordOp.arity, WordOp.eval, hax, Program.wordResult]
  · -- `convert`: to a wider width the number is kept, to a narrower one reduced
    rename_i w'
    refine hun w' (fun x => if w.bits ≤ w'.bits then x else x % w'.size) (fun x hx => ?_)
      hσ.symm hτ'.symm rfl (by simp) (fun x y => ?_)
    · by_cases hb : w.bits ≤ w'.bits <;> simp [hb] <;>
        first
        | exact Nat.lt_of_lt_of_le hx (Width.size_le_of_bits_le hb)
        | exact Nat.mod_lt _ w'.size_pos
    · by_cases hb : w.bits ≤ w'.bits <;> simp [WordOp.eval, hb]
  · -- `clz64`: at most 64, below every width's size
    refine hun w (fun x => if x == 0 then 64 else 63 - Nat.log2 x) (fun x _ => ?_) hσ.symm
      hτ'.symm rfl (by simp) (fun _ _ => rfl)
    split <;> omega
  · -- `mulWideLo`
    exact hbin (fun x y => (x * y) % w.size) (fun x y _ _ => Nat.mod_lt _ hS) hσ.symm
      hτ'.symm rfl (fun _ _ => rfl)
  · -- `mulWideHi`: the high word of a product of two words is a word
    refine hbin (fun x y => (x * y) / w.size) (fun x y hx hy => ?_) hσ.symm hτ'.symm rfl
      (fun _ _ => rfl)
    have hxy : x * y < w.size * w.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left x (Nat.le_of_lt hy))
        (Nat.mul_lt_mul_of_pos_right hx hS)
    exact Nat.div_lt_of_lt_mul hxy
  · -- `addCarryLo`
    exact hter (fun a b c => (a + b + (if c == 0 then 0 else 1)) % w.size)
      (fun _ _ _ _ _ _ => Nat.mod_lt _ hS) hσ.symm hτ'.symm rfl (fun _ _ _ => rfl)
  · -- `addCarryOut`
    refine hter (fun a b c => if w.size ≤ a + b + (if c == 0 then 0 else 1) then 1 else 0)
      (fun x y z _ _ _ => ?_) hσ.symm hτ'.symm rfl (fun _ _ _ => rfl)
    generalize (if z == 0 then 0 else 1) = t
    split <;> omega
  · -- `subBorrowLo`
    refine hter (fun a b c =>
        if a < b + (if c == 0 then 0 else 1) then w.size + a - (b + (if c == 0 then 0 else 1))
        else a - (b + (if c == 0 then 0 else 1)))
      (fun x y z hx _ _ => ?_) hσ.symm hτ'.symm rfl (fun _ _ _ => rfl)
    generalize (if z == 0 then 0 else 1) = t
    split <;> omega
  · -- `subBorrowOut`
    refine hter (fun a b c => if a < b + (if c == 0 then 0 else 1) then 1 else 0)
      (fun x y z _ _ _ => ?_) hσ.symm hτ'.symm rfl (fun _ _ _ => rfl)
    generalize (if z == 0 then 0 else 1) = t
    split <;> omega

/-! ## F6a on arrays -/

theorem mkList_ok {nil cons : CId} (hn : p.known.listNil = some nil)
    (hc : p.known.listCons = some cons) (sα : Slot) :
    ∀ xs : List Value, ∃ l, p.mkList? sα xs = some l ∧ p.asList? l = some xs
  | [] => ⟨.con nil [0] [sα] [], by simp [Program.mkList?, hn], by simp [Program.asList?, hn]⟩
  | x :: xs => by
    obtain ⟨l, hl, hl'⟩ := mkList_ok hn hc sα xs
    exact ⟨.con cons [0] [sα] [x, l], by simp [Program.mkList?, hc, hl],
      by simp [Program.asList?, hc, hl']⟩

/-- **F6a builds an array it reads back**, where the pinned constructors are present. -/
theorem mkArray_ok (hk : ArrKnown p) (sα : Slot) (xs : List Value) :
    ∃ a, p.mkArray? sα xs = some a ∧ p.asArray? a = some xs := by
  obtain ⟨m, nil, cons, hm, hn, hc⟩ := hk
  obtain ⟨l, hl, hl'⟩ := mkList_ok hn hc sα xs
  exact ⟨.con m [0] [sα] [l], by simp [Program.mkArray?, hm, hl],
    by simp [Program.asArray?, hm, hl']⟩

/-- A value of a `List` entry is a spine `Program.asList?` reads, below a size bound. -/
theorem asList_of_listEntry {d : Nat} {e : Shape} (hL : ListEntry p sig d e) :
    ∀ (n : Nat) (v : Value), sizeOf v < n → ValOkT p sig v (.data d) →
      ∃ xs, p.asList? v = some xs ∧ ∀ x, x ∈ xs → ValOkT p sig x e
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, hn, hv => by
    have hL' := hL
    obtain ⟨D, nil, cons, hD, hpl, hls, hnil, hcons, hct⟩ := hL'
    obtain ⟨c, ls, ps, fs, D', j, fl, hcf, hD', hc, hps, hls', hfs⟩ := hv.data_inv_all
    rw [hD] at hD'
    cases hD'
    rw [hct] at hc
    rw [hpl] at hps
    rw [hls] at hls'
    subst hls'
    obtain ⟨s, rfl⟩ : ∃ s, ps = [s] := by
      cases ps with
      | nil => simp at hps
      | cons s t =>
        cases t with
        | nil => exact ⟨s, rfl⟩
        | cons _ _ => simp at hps
    obtain rfl := con_of_ctorForm hcf (by simp)
    match j, hc with
    | 0, hc =>
      simp at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain rfl := hfs.nil_inv
      exact ⟨[], by simp [Program.asList?, hnil], by simp⟩
    | 1, hc =>
      simp at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨x, tl, rfl, hx, htl⟩ := hfs.two_inv
      have htn : sizeOf tl < n := by
        simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn
        omega
      obtain ⟨xs, hxs, hall⟩ := asList_of_listEntry hL n tl htn htl
      refine ⟨x :: xs, by simp [Program.asList?, hcons, hxs], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hall y hy
    | j + 2, hc => simp at hc

/-- A spine `Program.asList?` reads, every element of shape `e`, is a value of a `List` entry of
elements of shape `e` (the converse of `asList_of_listEntry`). -/
theorem valOkT_of_asList {d : Nat} {e : Shape} (hL : ListEntry p sig d e) :
    ∀ (xs : List Value) (l : Value), p.asList? l = some xs → (∀ x, x ∈ xs → ValOkT p sig x e) →
      ValOkT p sig l (.data d) := by
  obtain ⟨D, nil, cons, hD, hpl, hls, hnil, hcons, hct⟩ := hL
  intro xs
  induction xs with
  | nil =>
    intro l hl _
    unfold Program.asList? at hl
    split at hl
    · split at hl
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hc, rfl⟩ := hc
        rw [hnil] at hc
        cases hc
        exact .data (j := 0) hD (by simp [hct]) (by simp [hpl]) .nil hls.symm
      · cases hl
    · split at hl
      · rename_i tl _
        cases hp : p.asList? tl <;> simp [hp] at hl
      · cases hl
    · cases hl
  | cons x xs ih =>
    intro l hl hall
    unfold Program.asList? at hl
    split at hl
    · split at hl <;> simp at hl
    · rename_i y tl
      split at hl
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hc, rfl⟩ := hc
        rw [hcons] at hc
        cases hc
        cases htl : p.asList? tl with
        | none => simp [htl] at hl
        | some ys =>
          simp only [htl, Option.map_some, Option.some.injEq, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact .data (j := 1) hD (by simp [hct]) (by simp [hpl])
            (.cons (hall _ (List.mem_cons_self ..))
              (.cons (ih tl htl fun z hz => hall z (List.mem_cons_of_mem _ hz)) .nil)) hls.symm
      · cases hl
    · cases hl

/-- The shapes of the slots F6a forces (`Program.arrayForceSlots`): all but the element type, and
not the proof of `set` and `getInternal`. -/
def arrForced (op : ArrayOp) : List Shape → List Shape
  | [] => []
  | _ :: rest =>
    match op, rest with
    | .set, [a, i, v, _] => [a, i, v]
    | .getInternal, [a, i, _] => [a, i]
    | _, _ => rest

/-- **F6a on forced arguments of the shapes of an array head returns a value of the result shape,
or traps** (`getInternal` out of range). -/
theorem arrayValueT_ok {op : ArrayOp} {σs : List Shape} {τ : Shape} {sα : Slot}
    (hh : HeadOkT p sig (.array op) [0] σs τ) {vs : List Value}
    (hvs : ValsOkT p sig vs (arrForced op σs)) :
    p.arrayValue op [0] sα vs = .trap ∨
      ∃ v, p.arrayValue op [0] sα vs = .ok v ∧ ValOkT p sig v τ := by
  cases hh with
  | old hh => cases hh
  | arrEmpty _ e hk =>
    change ValsOkT p sig vs [_] at hvs
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨i, rfl⟩ := ha.nat_inv
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα []
    exact .inr ⟨arr, by simp [Program.arrayValue, hmk, Result.ofOption],
      .arr harr (fun x hx => by cases hx)⟩
  | arrSize _ e =>
    change ValsOkT p sig vs [_] at hvs
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨-, xs, hxs, -⟩ := ha.arr_inv
    exact .inr ⟨.lit xs.length, by simp [Program.arrayValue, hxs], .lit⟩
  | arrPush _ e hk =>
    change ValsOkT p sig vs [_, _] at hvs
    obtain ⟨a, x, rfl, ha, hx⟩ := hvs.two_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα (xs ++ [x])
    refine .inr ⟨arr, by simp [Program.arrayValue, hxs, hmk, Result.ofOption], .arr harr ?_⟩
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hall y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact hx
  | arrPop _ e hk =>
    change ValsOkT p sig vs [_] at hvs
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα xs.dropLast
    exact .inr ⟨arr, by simp [Program.arrayValue, hxs, hmk, Result.ofOption],
      .arr harr fun y hy => hall y (List.dropLast_subset _ hy)⟩
  | arrGet _ _ _ =>
    change ValsOkT p sig vs [_, _] at hvs
    obtain ⟨a, iv, rfl, ha, hi⟩ := hvs.two_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨i, rfl⟩ := hi.nat_inv
    cases hx : xs[i]? with
    | none => exact .inl (by simp [Program.arrayValue, hxs, hx])
    | some x =>
      exact .inr ⟨x, by simp [Program.arrayValue, hxs, hx], hall x (List.mem_of_getElem? hx)⟩
  | arrGetD _ _ =>
    change ValsOkT p sig vs [_, _, _] at hvs
    obtain ⟨a, iv, dv, rfl, ha, hi, hd⟩ := hvs.three_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨i, rfl⟩ := hi.nat_inv
    refine .inr ⟨xs.getD i dv, by simp [Program.arrayValue, hxs], ?_⟩
    rw [List.getD_eq_getElem?_getD]
    cases hx : xs[i]? with
    | none => exact hd
    | some x => exact hall x (List.mem_of_getElem? hx)
  | arrSet _ e _ hk =>
    change ValsOkT p sig vs [_, _, _] at hvs
    obtain ⟨a, iv, x, rfl, ha, hi, hx⟩ := hvs.three_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨i, rfl⟩ := hi.nat_inv
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα (xs.set i x)
    refine .inr ⟨arr, by simp [Program.arrayValue, hxs, hmk, Result.ofOption], .arr harr ?_⟩
    intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hall y hy
    · exact hx
  | arrSetIf _ e hk =>
    change ValsOkT p sig vs [_, _, _] at hvs
    obtain ⟨a, iv, x, rfl, ha, hi, hx⟩ := hvs.three_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨i, rfl⟩ := hi.nat_inv
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα (xs.set i x)
    refine .inr ⟨arr, by simp [Program.arrayValue, hxs, hmk, Result.ofOption], .arr harr ?_⟩
    intro y hy
    rcases List.mem_or_eq_of_mem_set hy with hy | rfl
    · exact hall y hy
    · exact hx
  | arrMk _ e d hk hL =>
    change ValsOkT p sig vs [_] at hvs
    obtain ⟨l, rfl, hl⟩ := hvs.one_inv
    obtain ⟨xs, hxs, hall⟩ := asList_of_listEntry hL (sizeOf l + 1) l (Nat.lt_succ_self _) hl
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk sα xs
    exact .inr ⟨arr, by simp [Program.arrayValue, hxs, hmk, Result.ofOption], .arr harr hall⟩

/-! ## Forcing -/

/-- Forcing slots of shape `nat` times out, traps, or returns literals. -/
theorem forceAllT_nat {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s)) :
    ∀ ss : List Slot, (∀ s, s ∈ ss → SlotOkT p sig s .nat) →
      forceAll p k ss = .timeout ∨ forceAll p k ss = .trap ∨
        ∃ ns : List Nat, forceAll p k ss = .ok (ns.map Value.lit) ∧ ns.length = ss.length
  | [], _ => .inr (.inr ⟨[], forceAll_nil p k, rfl⟩)
  | s :: ss, h => by
    rw [forceAll_cons]
    rcases hslot s .nat (h s (List.mem_cons.2 (.inl rfl))) with hs | hs | ⟨v, hs, hv⟩
    · rw [hs]
      exact .inl rfl
    · rw [hs]
      exact .inr (.inl rfl)
    · obtain ⟨n, rfl⟩ := hv.nat_inv
      rw [hs]
      rcases forceAllT_nat hslot ss (fun s' hs' => h s' (List.mem_cons.2 (.inr hs'))) with
        ht | ht | ⟨ns, hns, hnl⟩
      · rw [ht]
        exact .inl rfl
      · rw [ht]
        exact .inr (.inl rfl)
      · rw [hns]
        exact .inr (.inr ⟨n :: ns, rfl, by simp [hnl]⟩)

/-- Forcing slots times out, traps, or returns values of their shapes. -/
theorem forceAllT_ok {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s)) :
    ∀ (ss : List Slot) (Γ : List Shape), EnvOkT p sig ss Γ →
      forceAll p k ss = .timeout ∨ forceAll p k ss = .trap ∨
        ∃ vs, forceAll p k ss = .ok vs ∧ ValsOkT p sig vs Γ
  | [], _, h => by
    cases h
    exact .inr (.inr ⟨[], forceAll_nil p k, .nil⟩)
  | s :: ss, _, h => by
    cases h with
    | cons hs hss =>
      rw [forceAll_cons]
      rcases hslot s _ hs with h1 | h1 | ⟨v, h1, hv⟩
      · rw [h1]
        exact .inl rfl
      · rw [h1]
        exact .inr (.inl rfl)
      · rw [h1]
        rcases forceAllT_ok hslot ss _ hss with ht | ht | ⟨vs, hvs, hok⟩
        · rw [ht]
          exact .inl rfl
        · rw [ht]
          exact .inr (.inl rfl)
        · rw [hvs]
          exact .inr (.inr ⟨v :: vs, rfl, .cons hv hok⟩)

/-- Forced slots of their shapes, then a step that keeps `ResOkT` on values of the shapes. -/
theorem ResOkT.forceAll_bind {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s))
    {ss : List Slot} {Γ : List Shape} {τ : Shape} {g : List Value → Result Value}
    (h : EnvOkT p sig ss Γ) (hg : ∀ vs, ValsOkT p sig vs Γ → ResOkT p sig τ (g vs)) :
    ResOkT p sig τ ((forceAll p k ss).bind g) := by
  rcases forceAllT_ok hslot ss Γ h with ht | ht | ⟨vs, hvs, hok⟩
  · rw [ht]
    exact .inl rfl
  · rw [ht]
    exact .inr (.inl rfl)
  · rw [hvs]
    exact hg vs hok

/-- A value of shape `σ₁ → … → σₙ → τ` applied to slots of those shapes. -/
theorem applyAllT_ok {k : Nat}
    (happ : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOkT p sig f (.fn σ τ) →
      SlotOkT p sig s σ → ResOkT p sig τ (apply p k f s)) {τ : Shape} :
    ∀ (ss : List Slot) (Γ : List Shape) (f : Value), EnvOkT p sig ss Γ →
      ValOkT p sig f (arrows Γ τ) → ResOkT p sig τ (applyAll p k f ss)
  | [], _, f, h, hf => by
    cases h
    rw [applyAll_nil]
    exact .inr (.inr ⟨f, rfl, hf⟩)
  | s :: ss, _, f, h, hf => by
    cases h with
    | cons hs hss =>
      rw [applyAll_cons]
      rcases happ f s _ _ hf hs with ha | ha | ⟨v, ha, hv⟩
      · rw [ha]
        exact .inl rfl
      · rw [ha]
        exact .inr (.inl rfl)
      · rw [ha]
        exact applyAllT_ok happ ss _ v hss hv

/-- The canonical limbs of a natural are F6w's words of the 64-bit width's entry. -/
theorem mkLimbWords_ok (hsig : SigOkT p sig) {d : Nat} (hw : sig.words .w64 = some d) :
    ∀ ls : List Nat, (∀ l ∈ ls, l < Width.w64.size) →
      ∃ ws, ls.mapM (p.mkWord? .w64) = some ws ∧ ∀ x ∈ ws, ValOkT p sig x (.word .w64)
  | [], _ => ⟨[], rfl, by simp⟩
  | l :: ls, h => by
    obtain ⟨v, hv, ha, hd⟩ := hsig.words .w64 d hw l (h l (List.mem_cons_self ..))
    obtain ⟨ws, hws, hall⟩ :=
      mkLimbWords_ok hsig hw ls (fun l' h' => h l' (List.mem_cons_of_mem _ h'))
    refine ⟨v :: ws, by simp [List.mapM_cons, hv, hws], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .word ha hw hd
    · exact hall x hx

/-- Values of a word shape are read as words. -/
theorem asLimbWords_ok {w : Width} :
    ∀ xs : List Value, (∀ x ∈ xs, ValOkT p sig x (.word w)) →
      ∃ ns, xs.mapM (p.asWord? w) = some ns
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨n, _, hn, -⟩ := (h x (List.mem_cons_self ..)).word_inv
    obtain ⟨ns, hns⟩ := asLimbWords_ok xs (fun x' h' => h x' (List.mem_cons_of_mem _ h'))
    exact ⟨n :: ns, by simp [List.mapM_cons, hn, hns]⟩

/-- **The representation primitives on forced arguments of their shapes return a value of the
result shape** (`toLimbs`: an array of words; `ofLimbs`: a natural). -/
theorem natRepValueT_ok (hsig : SigOkT p sig) {op : ArrayOp} {ls : Levels} {σs : List Shape}
    {τ : Shape} (hh : HeadOkT p sig (.array op) ls σs τ) (hnr : op.isNatRep = true)
    {vs : List Value} (hvs : ValsOkT p sig vs σs) :
    ∃ v, p.natRepValue op ls vs = .ok v ∧ ValOkT p sig v τ := by
  cases hh with
  | natToLimbs d hk hu hw =>
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨n, rfl⟩ := ha.nat_inv
    obtain ⟨cU, hcU⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨ws, hws, hall⟩ :=
      mkLimbWords_ok hsig hw (NatRep.limbsOf n) (NatRep.canonical_limbsOf n).1
    obtain ⟨arr, hmk, harr⟩ := mkArray_ok hk (.val (.irr (some (.const cU [])) [] [])) ws
    exact ⟨arr, by simp [Program.natRepValue, hcU, hws, hmk, Result.ofOption], .arr harr hall⟩
  | natOfLimbs =>
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨-, xs, hxs, hall⟩ := ha.arr_inv
    obtain ⟨ns, hns⟩ := asLimbWords_ok xs hall
    exact ⟨.lit (NatRep.natOfLimbs ns), by simp [Program.natRepValue, hxs, hns], .lit⟩
  | old hh => cases hh
  | _ => simp at hnr

theorem arrayForceSlots_natRep {op : ArrayOp} (h : op.isNatRep = true) (s : Slot) :
    Program.arrayForceSlots op [s] = some (.val (.irr none [] []), [s]) := by
  cases op <;> simp_all [Program.arrayForceSlots]

/-- **F6a fired on slots of the shapes of an array head** times out, traps, or returns a value of
the result shape. -/
theorem fire_arrayT_ok (hsig : SigOkT p sig) {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s))
    {op : ArrayOp} {ls : Levels} {σs : List Shape} {τ : Shape} {slots : List Slot}
    (hh : HeadOkT p sig (.array op) ls σs τ) (hslots : EnvOkT p sig slots σs) :
    ResOkT p sig τ (fire p k (.array op) ls slots) := by
  have hfinNR : ∀ s0 : Slot, op.isNatRep = true → slots = [s0] →
      ResOkT p sig τ (fire p k (.array op) ls slots) := by
    intro s0 hnr hsl
    subst hsl
    rw [fire_array, arrayForceSlots_natRep hnr]
    refine ResOkT.forceAll_bind hslot hslots fun vs hvs => ?_
    obtain ⟨v, h, hv⟩ := natRepValueT_ok hsig hh hnr hvs
    simp only [Program.arrayValue, hnr, ↓reduceIte, h]
    exact .inr (.inr ⟨v, rfl, hv⟩)
  have hfin : ∀ (sα : Slot) (toForce : List Slot), ls = [0] →
      Program.arrayForceSlots op slots = some (sα, toForce) →
      EnvOkT p sig toForce (arrForced op σs) →
      ResOkT p sig τ (fire p k (.array op) ls slots) := by
    intro sα toForce hls hfs henv
    subst hls
    rw [fire_array, hfs]
    refine ResOkT.forceAll_bind hslot henv fun vs hvs => ?_
    rcases arrayValueT_ok (sα := sα) hh hvs with h | ⟨v, h, hv⟩
    · rw [h]
      exact .inr (.inl rfl)
    · rw [h]
      exact .inr (.inr ⟨v, rfl, hv⟩)
  cases hh with
  | old hh => cases hh
  | arrEmpty _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain rfl := h1'.nil_inv
    exact hfin s0 [s1] rfl rfl (.cons h1 .nil)
  | arrSize _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain rfl := h1'.nil_inv
    exact hfin s0 [s1] rfl rfl (.cons h1 .nil)
  | arrPush _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain ⟨s2, r2, rfl, h2, h2'⟩ := h1'.cons_inv
    obtain rfl := h2'.nil_inv
    exact hfin s0 [s1, s2] rfl rfl (.cons h1 (.cons h2 .nil))
  | arrPop _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain rfl := h1'.nil_inv
    exact hfin s0 [s1] rfl rfl (.cons h1 .nil)
  | arrGet _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain ⟨s2, r2, rfl, h2, h2'⟩ := h1'.cons_inv
    obtain ⟨s3, r3, rfl, -, h3'⟩ := h2'.cons_inv
    obtain rfl := h3'.nil_inv
    exact hfin s0 [s1, s2] rfl rfl (.cons h1 (.cons h2 .nil))
  | arrGetD _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain ⟨s2, r2, rfl, h2, h2'⟩ := h1'.cons_inv
    obtain ⟨s3, r3, rfl, h3, h3'⟩ := h2'.cons_inv
    obtain rfl := h3'.nil_inv
    exact hfin s0 [s1, s2, s3] rfl rfl (.cons h1 (.cons h2 (.cons h3 .nil)))
  | arrSet _ _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain ⟨s2, r2, rfl, h2, h2'⟩ := h1'.cons_inv
    obtain ⟨s3, r3, rfl, h3, h3'⟩ := h2'.cons_inv
    obtain ⟨s4, r4, rfl, -, h4'⟩ := h3'.cons_inv
    obtain rfl := h4'.nil_inv
    exact hfin s0 [s1, s2, s3] rfl rfl (.cons h1 (.cons h2 (.cons h3 .nil)))
  | arrSetIf _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain ⟨s2, r2, rfl, h2, h2'⟩ := h1'.cons_inv
    obtain ⟨s3, r3, rfl, h3, h3'⟩ := h2'.cons_inv
    obtain rfl := h3'.nil_inv
    exact hfin s0 [s1, s2, s3] rfl rfl (.cons h1 (.cons h2 (.cons h3 .nil)))
  | arrMk _ _ _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain ⟨s1, r1, rfl, h1, h1'⟩ := h0.cons_inv
    obtain rfl := h1'.nil_inv
    exact hfin s0 [s1] rfl rfl (.cons h1 .nil)
  | natToLimbs _ _ _ _ =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain rfl := h0.nil_inv
    exact hfinNR s0 rfl rfl
  | natOfLimbs =>
    obtain ⟨s0, r0, rfl, -, h0⟩ := hslots.cons_inv
    obtain rfl := h0.nil_inv
    exact hfinNR s0 rfl rfl

/-! ## Soundness: never stuck -/

/-- **Shape soundness at clock `k`, traps allowed.** -/
structure AllOkT (p : Program) (sig : Sig) (k : Nat) : Prop where
  term : ∀ (ls : Levels) (ρ : Env) (Γ : List Shape) (t : Term) (σ : Shape),
    HasShape sig ls Γ t σ → EnvOkT p sig ρ Γ → ResOkT p sig σ (eval p k ls ρ t)
  const : ∀ (ls : Levels) (c : CId) (σ : Shape), sig.inst c ls σ →
    ResOkT p sig σ (evalConst p k ls c)
  app : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOkT p sig f (.fn σ τ) → SlotOkT p sig s σ →
    ResOkT p sig τ (apply p k f s)
  slot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s)

theorem evalConst_headT {k : Nat} {ls : Levels} {c : CId} {h : Head} (hof : HeadOfT p c h) :
    evalConst p k ls c = headValue p k ls h := by
  cases hof with
  | old hof => exact evalConst_head hof
  | array hres => rw [evalConst_eq, hres] <;> rfl

/-- **Never stuck, by shapes**: on a program that agrees with the signature (`SigOkT`), at every
clock, a shaped term in a shaped environment, δ of an instance, application of a function-shaped
value to a slot of its domain, and a force of a shaped slot each time out, trap, or return a value
of the shape. As `allOk`, by strong induction on the clock. -/
theorem allOkT (hsig : SigOkT p sig) : ∀ k, AllOkT p sig k := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  -- E1's force and a forced thunk
  have hslot : ∀ (s : Slot) (σ : Shape), SlotOkT p sig s σ → ResOkT p sig σ (force p k s) := by
    intro s σ hs
    cases hs with
    | val hv =>
      rw [force_val]
      exact .inr (.inr ⟨_, rfl, hv⟩)
    | name hρ ht =>
      rw [force_name]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact (ih k (Nat.lt_succ_self k)).term _ _ _ _ _ ht hρ
  -- F6w
  have hword : ∀ (w : Width) (op : WordOp) (ls : Levels) (σs : List Shape) (τ : Shape)
      (slots : List Slot), wordArgsT w op = some (σs, τ) → wordResOk sig τ = true →
      EnvOkT p sig slots σs → ResOkT p sig τ (fire p k (.word w op) ls slots) := by
    intro w op ls σs τ slots hw hτ hslots
    have hndw : (w == .w64 && op.isDivWide) = false := by
      cases w <;> cases op <;> simp [wordArgsT, WordOp.isDivWide] at hw ⊢
    rw [fire_word, show Program.wordForceSlots w op slots = some slots by
      simp [Program.wordForceSlots, hndw]]
    refine ResOkT.forceAll_bind hslot hslots fun vs hok => ?_
    obtain ⟨v, hv, hvo⟩ := wordValueT_ok hsig hw hτ hok
    rw [hv]
    exact .inr (.inr ⟨v, rfl, hvo⟩)
  -- F1, F2, F5, F6, F6w: a saturated special head of the old judgment
  have hfireOld : ∀ (h : Head) (ls : Levels) (σs : List Shape) (τ : Shape) (slots : List Slot),
      HeadOk p sig h ls σs τ → EnvOkT p sig slots σs → ResOkT p sig τ (fire p k h ls slots) := by
    intro h ls σs τ slots hh hslots
    cases hh with
    | prim op ls hp =>
      rw [fire_prim]
      have hall := EnvOkT.all_replicate _ _ hslots
      have hlen : slots.length = op.arity := by
        rw [EnvOkT.length _ _ hslots, List.length_replicate]
      rcases forceAllT_nat hslot slots hall with hto | hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
      · rw [hto]
        exact .inr (.inl rfl)
      · rw [hns]
        obtain ⟨a, b, he⟩ := evalLits_of_length (op := op) (ns := ns) (by rw [hnl, hlen])
        obtain ⟨n, hn⟩ := eval2_nat hp a b
        refine .inr (.inr ⟨.lit n, ?_, .lit⟩)
        show primValue p op (ns.map Value.lit) = .ok (.lit n)
        simp only [primValue, litArgs_map_lit, he, hn]
    | pred op ls B t f cs hp ht hf hB htm hfm =>
      rw [fire_prim]
      have hall := EnvOkT.all_replicate _ _ hslots
      have hlen : slots.length = op.arity := by
        rw [EnvOkT.length _ _ hslots, List.length_replicate]
      rcases forceAllT_nat hslot slots hall with hto | hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
      · rw [hto]
        exact .inr (.inl rfl)
      · rw [hns]
        obtain ⟨a, b, he⟩ := evalLits_of_length (op := op) (ns := ns) (by rw [hnl, hlen])
        obtain ⟨r, hr⟩ := eval2_bool hp a b
        have hpv : primValue p op (ns.map Value.lit) = p.boolValue r := by
          simp only [primValue, litArgs_map_lit, he, hr]
        show ResOkT p sig (.enum B) (primValue p op (ns.map Value.lit))
        rw [hpv]
        cases r with
        | true =>
          refine .inr (.inr ⟨.con t [] [] [], ?_, .enum hB htm⟩)
          simp [Program.boolValue, ht]
        | false =>
          refine .inr (.inr ⟨.con f [] [] [], ?_, .enum hB hfm⟩)
          simp [Program.boolValue, hf]
    | succ c ls s lv ind cidx ty hdecl hz hs =>
      rw [fire_ctor, hdecl]
      show ResOkT p sig .nat ((forceAll p k slots).bind (ctorResult p c ls []))
      have hslots' : EnvOkT p sig slots (List.replicate 1 .nat) := hslots
      have hall := EnvOkT.all_replicate _ _ hslots'
      have hlen : slots.length = 1 := EnvOkT.length _ _ hslots
      rcases forceAllT_nat hslot slots hall with hto | hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
      · rw [hto]
        exact .inr (.inl rfl)
      · have h1 : ns.length = 1 := hnl.trans hlen
        cases ns with
        | nil => simp at h1
        | cons n rest =>
          cases rest with
          | cons _ _ =>
            simp only [List.length_cons] at h1
            omega
          | nil =>
            rw [hns]
            refine .inr (.inr ⟨.lit (n + 1), ?_, .lit⟩)
            show ctorResult p c ls [] [Value.lit n] = .ok (.lit (n + 1))
            simp [ctorResult, hz, hs]
    | ctor c ls d D j ps fl hD hc hps hls =>
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.datas _ _ hD j c fl hc
      rw [fire_ctor, hdecl, ← hps]
      show ResOkT p sig (.data d) ((forceAll p k (slots.drop ps.length)).bind
        (ctorResult p c ls (slots.take ps.length)))
      have hfl := EnvOkT.drop _ _ hslots
      have hpl : (slots.take ps.length).length = D.params.length :=
        (EnvOkT.length _ _ (EnvOkT.take _ _ hslots)).trans hps
      refine ResOkT.forceAll_bind hslot hfl fun vs hok => ?_
      refine .inr (.inr ⟨.con c ls (slots.take ps.length) vs, ?_, .data hD hc hpl hok hls⟩)
      show ctorResult p c ls (slots.take ps.length) vs = _
      simp [ctorResult, hz, hs]
    | ctorWord c ls d D j ps fl w hD hc hps hls hw =>
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.datas _ _ hD j c fl hc
      rw [fire_ctor, hdecl, ← hps]
      show ResOkT p sig (.word w) ((forceAll p k (slots.drop ps.length)).bind
        (ctorResult p c ls (slots.take ps.length)))
      have hfl := EnvOkT.drop _ _ hslots
      have hpl : (slots.take ps.length).length = D.params.length :=
        (EnvOkT.length _ _ (EnvOkT.take _ _ hslots)).trans hps
      refine ResOkT.forceAll_bind hslot hfl fun vs hok => ?_
      have hvd : ValOkT p sig (.con c ls (slots.take ps.length) vs) (.data d) :=
        .data hD hc hpl hok hls
      obtain ⟨n, hn⟩ := hsig.wordsRange w d _ hw hvd
      refine .inr (.inr ⟨.con c ls (slots.take ps.length) vs, ?_, .word hn hw hvd⟩)
      show ctorResult p c ls (slots.take ps.length) vs = _
      simp [ctorResult, hz, hs]
    | ctorAny c ls s lv ind cidx np nf ty σs hdecl hz hs hlen =>
      rw [fire_ctor, hdecl]
      show ResOkT p sig .any ((forceAll p k (slots.drop np)).bind
        (ctorResult p c ls (slots.take np)))
      have h2 : EnvOkT p sig slots (σs.take np ++ σs.drop np) := by
        rw [List.take_append_drop]
        exact hslots
      have hd := EnvOkT.drop (σs.take np) slots h2
      have htl : (σs.take np).length = np := by
        rw [List.length_take, hlen]
        omega
      rw [htl] at hd
      refine ResOkT.forceAll_bind hslot hd fun vs _ => ?_
      refine .inr (.inr ⟨.con c ls (slots.take np) vs, ?_, .any⟩)
      show ctorResult p c ls (slots.take np) vs = _
      simp [ctorResult, hz, hs]
    | cases c r ls ps σ ind flds τ s kk lv nmot rules ty hres hdecl hkind hscrut =>
      rw [fire_cases_ord p k ls c r slots hres hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have hmajor : SlotOkT p sig (slots.getD (ps.length + 1) default) σ := by
          refine EnvOkT.getD hslots ?_
          rw [getElem?_append_add]
          rfl
        rcases A.slot _ _ hmajor with hm | hm | ⟨v, hm, hv⟩
        · rw [hm]
          exact .inl rfl
        · rw [hm]
          exact .inr (.inl rfl)
        · rw [hm]
          obtain ⟨j, fs, fl, hsel, hfl, hfs⟩ := selectRuleT_ok hsig hscrut hv
          show ResOkT p sig τ ((Result.ofOption (p.selectRule ind ps.length v)).bind _)
          rw [hsel]
          show ResOkT p sig τ ((force p k (slots.getD (ps.length + 1 + 1 + j) default)).bind
            fun minor => applyAll p k minor fs)
          have hminor : SlotOkT p sig (slots.getD (ps.length + 1 + 1 + j) default)
              (arrows fl τ) := by
            refine EnvOkT.getD hslots ?_
            have e : ps.length + 1 + 1 + j = ps.length + (2 + j) := by omega
            rw [e, getElem?_append_add, getElem?_two_add, List.getElem?_map, hfl]
            rfl
          refine ResOkT.bind (A.slot _ _ hminor) fun mv hmv => ?_
          exact applyAllT_ok A.app fs fl mv hfs hmv
    | casesSub c r ls ps idx maj τ s kk lv nmot ind rules ty w srcs hres hdecl hkind hlt =>
      rw [fire_cases_sub p k ls c r slots hres hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have hD : EnvOkT p sig (slots.drop (ps.length + 1))
            (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ]) := by
          have h1 : EnvOkT p sig slots
              ((ps ++ [Shape.irr]) ++ (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ])) := by
            rw [List.append_assoc]
            exact hslots
          have e : ps.length + 1 = (ps ++ [Shape.irr]).length := by
            rw [List.length_append]
            rfl
          rw [e]
          exact EnvOkT.drop _ _ h1
        have hminor : SlotOkT p sig (slots.getD (ps.length + 1 + idx.length + 1 + 0) default)
            (arrows (srcs.map (srcShape idx)) τ) := by
          refine EnvOkT.getD hslots ?_
          have e : ps.length + 1 + idx.length + 1 + 0 = ps.length + (1 + (idx.length + 1)) := by
            omega
          rw [e, getElem?_append_add, Nat.add_comm 1, List.getElem?_cons_succ,
            getElem?_append_add]
          rfl
        refine ResOkT.bind (A.slot _ _ hminor) fun mv hmv => ?_
        exact applyAllT_ok A.app _ _ mv (envOkT_fields_lt (ls := ls) hD srcs hlt) hmv
    | recr r ls ps σ ind flds ms τ s kk lv rules ty hdecl hkind hscrut hrules =>
      rw [fire_recr_ord p k ls r slots hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have e1 : ps.length + 1 + ms.length = (ps ++ Shape.irr :: ms).length := by
          rw [List.length_append, List.length_cons]
          omega
        have hmajor : SlotOkT p sig (slots.getD (ps.length + 1 + ms.length) default) σ := by
          refine EnvOkT.getD hslots ?_
          rw [e1]
          simp
        rcases A.slot _ _ hmajor with hm | hm | ⟨v, hm, hv⟩
        · rw [hm]
          exact .inl rfl
        · rw [hm]
          exact .inr (.inl rfl)
        · rw [hm]
          obtain ⟨j, fs, fl, hsel, hfl, hfs⟩ := selectRuleT_ok hsig hscrut hv
          obtain ⟨rule, body, hrule, hpeel, hbody⟩ := hrules j fl hfl
          have hpre : EnvOkT p sig (slots.take (ps.length + 1 + ms.length))
              (ps ++ Shape.irr :: ms) := by
            rw [e1]
            exact EnvOkT.take _ _ hslots
          have hall := EnvOkT.append _ _ hpre hfs
          have hlen : (slots.take (ps.length + 1 + ms.length) ++ fs).length =
              (ps ++ Shape.irr :: ms).length + fl.length := by
            rw [EnvOkT.length _ _ hall, List.length_append]
          have henv := EnvOkT.reverse _ _ hall
          have e2 : ((ps ++ Shape.irr :: ms) ++ fl).reverse =
              fl.reverse ++ (ps ++ Shape.irr :: ms).reverse := List.reverse_append
          rw [e2] at henv
          show ResOkT p sig τ ((Result.ofOption (p.selectRule ind ps.length v)).bind _)
          rw [hsel]
          show ResOkT p sig τ
            (match rules[j]? with
            | some rule =>
              match peelLams (slots.take (ps.length + 1 + ms.length) ++ fs).length rule.rhs with
              | some body =>
                eval p k ls (slots.take (ps.length + 1 + ms.length) ++ fs).reverse body
              | none => .stuck
            | none => .stuck)
          rw [hrule]
          show ResOkT p sig τ
            (match peelLams (slots.take (ps.length + 1 + ms.length) ++ fs).length rule.rhs with
            | some body =>
              eval p k ls (slots.take (ps.length + 1 + ms.length) ++ fs).reverse body
            | none => .stuck)
          rw [hlen, hpeel]
          exact A.term ls _ _ body τ hbody henv
    | recrSub r ls pre idx maj τ s kk lv np nmot nmin ind rules ty w srcs rule body hdecl hkind
        hpre hrule hpeel hbody =>
      rw [fire_recr_sub p k ls r slots hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have hP : EnvOkT p sig (slots.take (np + nmot + nmin)) pre := by
          rw [← hpre]
          exact EnvOkT.take _ _ hslots
        have hD : EnvOkT p sig (slots.drop (np + nmot + nmin)) (idx ++ [maj]) := by
          rw [← hpre]
          exact EnvOkT.drop _ _ hslots
        have hI : EnvOkT p sig ((slots.drop (np + nmot + nmin)).take idx.length) idx :=
          EnvOkT.take _ _ hD
        have hall := EnvOkT.append _ _ hP (envOkT_fields (ls := ls) hI srcs)
        have hlen : (slots.take (np + nmot + nmin) ++
            srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).length =
            pre.length + srcs.length := by
          rw [EnvOkT.length _ _ hall, List.length_append, List.length_map]
        have henv := EnvOkT.reverse _ _ hall
        have e2 : (pre ++ srcs.map (srcShape idx)).reverse =
            (srcs.map (srcShape idx)).reverse ++ pre.reverse := List.reverse_append
        rw [e2] at henv
        rw [hrule]
        show ResOkT p sig τ
          (match peelLams (slots.take (np + nmot + nmin) ++
              srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).length
              rule.rhs with
          | some body => eval p k ls (slots.take (np + nmot + nmin) ++
              srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).reverse
              body
          | none => .stuck)
        rw [hlen, hpeel]
        exact A.term ls _ _ body τ hbody henv
    | word w op ls σs τ hw hτ =>
      exact hword w op ls σs τ slots (wordArgsT_of_wordArgs hw) hτ hslots
  -- every special head, F6a included
  have hfire : ∀ (h : Head) (ls : Levels) (σs : List Shape) (τ : Shape) (slots : List Slot),
      HeadOkT p sig h ls σs τ → EnvOkT p sig slots σs → ResOkT p sig τ (fire p k h ls slots) := by
    intro h ls σs τ slots hh hslots
    have hh' := hh
    cases hh with
    | old hh => exact hfireOld _ _ _ _ _ hh hslots
    | word w op ls σs τ hw hτ => exact hword w op ls σs τ slots hw hτ hslots
    | recrEmpty r ls σs τ s kk lv np nmot nmin ni ind rules ty hdecl hkind _ =>
      rw [fire_recr_empty p k ls r slots hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact .inr (.inl rfl)
    | casesEmpty c r ls σs τ s kk lv np nmot nmin ni ind rules ty hres hdecl hkind _ =>
      rw [fire_cases_empty p k ls c r slots hres hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact .inr (.inl rfl)
    | _ => exact fire_arrayT_ok hsig hslot hh' hslots
  -- E8 (δ)
  have hconst : ∀ (ls : Levels) (c : CId) (σ : Shape), sig.inst c ls σ →
      ResOkT p sig σ (evalConst p k ls c) := by
    intro ls c σ hc
    cases hsig.inst c ls σ hc with
    | body hu ht =>
      rw [evalConst_unfolds hu]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact (ih k (Nat.lt_succ_self k)).term _ _ _ _ _ ht .nil
    | @head h σs τ hof hh =>
      rw [evalConst_headT hof, headValue_eq, hh.arity hsig]
      cases σs with
      | nil => exact hfire h ls [] τ [] hh .nil
      | cons a rest =>
        exact .inr (.inr ⟨_, rfl, .pap h ls [] (a :: rest) [] (a :: rest) τ _ hh rfl .nil
          (by simp) rfl⟩)
    | zero hres hdecl hz =>
      rw [evalConst_eq, hres, hdecl]
      show ResOkT p sig .nat (headValue p k ls (.ctor c))
      rw [headValue_eq, headArity_ctor p hdecl]
      show ResOkT p sig .nat (fire p k (.ctor c) ls [])
      rw [fire_ctor, hdecl]
      show ResOkT p sig .nat ((forceAll p k []).bind (ctorResult p c ls []))
      rw [forceAll_nil]
      refine .inr (.inr ⟨.lit 0, ?_, .lit⟩)
      show ctorResult p c ls [] [] = .ok (.lit 0)
      simp [ctorResult, hz]
    | @enumCtor I cs hres hI hc' =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.enums _ _ hI i c hi
      rw [evalConst_eq, hres, hdecl]
      show ResOkT p sig (.enum I) (headValue p k ls (.ctor c))
      rw [headValue_eq, headArity_ctor p hdecl]
      show ResOkT p sig (.enum I) (fire p k (.ctor c) ls [])
      rw [fire_ctor, hdecl]
      show ResOkT p sig (.enum I) ((forceAll p k []).bind (ctorResult p c ls []))
      rw [forceAll_nil]
      refine .inr (.inr ⟨.con c ls [] [], ?_, .enum hI hc'⟩)
      show ctorResult p c ls [] [] = .ok (.con c ls [] [])
      simp [ctorResult, hz, hs]
  -- A1, A2
  have happ : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOkT p sig f (.fn σ τ) →
      SlotOkT p sig s σ → ResOkT p sig τ (apply p k f s) := by
    intro f s σ τ hf hs
    cases hf with
    | clo hb hρ hbody =>
      rw [apply_clo]
      simp only [hb, ↓reduceIte]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact (ih k (Nat.lt_succ_self k)).term _ _ _ _ _ hbody (.cons hs hρ)
    | pap h ls' args σs done rest τ' σ' hh hσs hargs hrest hσ =>
      cases rest with
      | nil => exact absurd rfl hrest
      | cons σ₁ rest' =>
        simp only [arrows, Shape.fn.injEq] at hσ
        obtain ⟨h1, h2⟩ := hσ
        subst h1
        subst h2
        subst hσs
        have harity := hh.arity hsig
        have hargs' : EnvOkT p sig (args ++ [s]) (done ++ [σ]) :=
          EnvOkT.append _ _ hargs (.cons hs .nil)
        have hL := EnvOkT.length _ _ hargs'
        rw [apply_pap, harity]
        cases rest' with
        | nil =>
          have e1 : ((args ++ [s]).length == (done ++ [σ]).length) = true := beq_iff_eq.2 hL
          simp only [e1, ↓reduceIte]
          exact hfire h ls' (done ++ [σ]) τ' (args ++ [s]) hh hargs'
        | cons σ₂ rest'' =>
          have e1 : ¬ ((args ++ [s]).length == (done ++ σ :: σ₂ :: rest'').length) = true := by
            rw [beq_iff_eq, hL]
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          have e2 : (args ++ [s]).length < (done ++ σ :: σ₂ :: rest'').length := by
            rw [hL]
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          simp only [e1, e2, ↓reduceIte]
          refine .inr (.inr ⟨_, rfl, .pap h ls' (args ++ [s]) _ (done ++ [σ]) (σ₂ :: rest'') τ' _
            hh ?_ hargs' (by simp) rfl⟩)
          simp
  -- E1 to E7, on the term judgment
  have hterm : ∀ (ls : Levels) (ρ : Env) (Γ : List Shape) (t : Term) (σ : Shape),
      HasShape sig ls Γ t σ → EnvOkT p sig ρ Γ → ResOkT p sig σ (eval p k ls ρ t) := by
    intro ls ρ Γ t σ ht
    induction ht generalizing ρ with
    | var hi =>
      intro hρ
      obtain ⟨s, hs, hok⟩ := EnvOkT.get ρ _ hρ _ _ hi
      rw [eval_var_of p k ls ρ hs]
      exact hslot s _ hok
    | natLit =>
      intro _
      rw [eval_natLit]
      exact .inr (.inr ⟨_, rfl, .lit⟩)
    | strLit _ =>
      intro _
      rw [eval_strLit]
      exact .inr (.inr ⟨_, rfl, .any⟩)
    | strData hd =>
      intro _
      rw [eval_strLit]
      obtain ⟨e, hE, he⟩ := hsig.strs _ hd _
      exact .inr (.inr ⟨_, rfl, .str hE he⟩)
    | natLitLt hlt =>
      intro _
      rw [eval_natLit]
      exact .inr (.inr ⟨_, rfl, .natLt hlt⟩)
    | natLtNat _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · obtain ⟨n, rfl, -⟩ := hv.natLt_inv
        exact .inr (.inr ⟨_, h1, .lit⟩)
    | natLtLe _ hle ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · obtain ⟨n, rfl, hn⟩ := hv.natLt_inv
        exact .inr (.inr ⟨_, h1, .natLt (Nat.lt_of_lt_of_le hn hle)⟩)
    | sort =>
      intro _
      rw [eval_sort]
      exact .inr (.inr ⟨_, rfl, .irr⟩)
    | pi =>
      intro _
      rw [eval_pi]
      exact .inr (.inr ⟨_, rfl, .irr⟩)
    | const hc =>
      intro _
      rw [eval_const]
      exact hconst _ _ _ hc
    | lam hb hbody _ =>
      intro hρ
      rw [eval_lam]
      exact .inr (.inr ⟨_, rfl, .clo hb hρ hbody⟩)
    | @app Γ f a m r σ τ hr hf ha ihf iha =>
      intro hρ
      rw [eval_app, hr]
      rcases ihf ρ hρ with hfv | hfv | ⟨fv, hfv, hfok⟩
      · rw [hfv]
        exact .inl rfl
      · rw [hfv]
        exact .inr (.inl rfl)
      · rw [hfv]
        cases m with
        | strict =>
          show ResOkT p sig τ ((eval p k ls ρ a).bind fun x => apply p k fv (.val x))
          exact ResOkT.bind (iha ρ hρ) fun av haok => happ fv (.val av) _ _ hfok (.val haok)
        | byName =>
          show ResOkT p sig τ (apply p k fv (.name a ρ ls))
          exact happ fv (.name a ρ ls) _ _ hfok (.name hρ ha)
    | @appIrr Γ f a m r τ hr hf ihf =>
      intro hρ
      rw [eval_app, hr]
      rcases ihf ρ hρ with hfv | hfv | ⟨fv, hfv, hfok⟩
      · rw [hfv]
        exact .inl rfl
      · rw [hfv]
        exact .inr (.inl rfl)
      · rw [hfv]
        show ResOkT p sig τ (apply p k fv (.val (.irr (some a) ρ ls)))
        exact happ fv _ _ _ hfok (.val .irr)
    | @letE Γ nonDep lm r ty v body σ τ hr hv hbody ihv ihb =>
      intro hρ
      rw [eval_letE, hr]
      show ResOkT p sig τ ((eval p k ls ρ v).bind fun x => eval p k ls (.val x :: ρ) body)
      exact ResOkT.bind (ihv ρ hρ) fun x hx => ihb _ (.cons (.val hx) hρ)
    | @letIrr Γ nonDep lm r ty v body τ hr hbody ihb =>
      intro hρ
      rw [eval_letE, hr]
      show ResOkT p sig τ (eval p k ls (.val (.irr (some v) ρ ls) :: ρ) body)
      exact ihb _ (.cons (.val .irr) hρ)
    | @proj Γ s i e d D c fl σ he hD hst hind hctors hi ihe =>
      intro hρ
      rw [eval_proj]
      refine ResOkT.bind (ihe ρ hρ) fun v hv => ?_
      show ResOkT p sig σ (p.projectField s i v)
      rw [← Program.projectField_ctorForm]
      obtain ⟨c', ls', ps, fs, D', j, fl', hcf, hD', hc', hps, hfs⟩ := hv.data_inv
      rw [hcf]
      rw [hD] at hD'
      cases hD'
      obtain ⟨s', lv, np', ni', ty', hdecl⟩ := hsig.structs _ _ hD hst c fl hctors
      rw [hctors] at hc'
      cases j with
      | succ j => simp at hc'
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc'
        obtain ⟨hcc, hff⟩ := hc'
        subst hcc
        subst hff
        subst hind
        obtain ⟨v', hv', hvok⟩ := ValsOkT.get _ _ hfs i σ hi
        refine .inr (.inr ⟨v', ?_, hvok⟩)
        simp [Program.projectField, hdecl, hv', Result.ofOption]
    | inter _ _ iha ihb =>
      intro hρ
      rcases iha ρ hρ with h1 | h1 | ⟨v, h1, hv1⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · rcases ihb ρ hρ with h2 | h2 | ⟨v', h2, hv2⟩
        · exact .inl h2
        · exact .inr (.inl h2)
        · rw [h1] at h2
          cases h2
          exact .inr (.inr ⟨v, h1, .inter hv1 hv2⟩)
    | interL _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨v, h1, hv.inter_inv.1⟩)
    | interR _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨v, h1, hv.inter_inv.2⟩)
    | lamAny =>
      intro _
      rw [eval_lam]
      exact .inr (.inr ⟨_, rfl, .any⟩)
    | toAny _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, _⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨v, h1, .any⟩)
    | wordData _ hw ih =>
      intro hρ
      rcases ih ρ hρ with h1 | h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · obtain ⟨n, d', -, hw', hvd⟩ := hv.word_inv
        rw [hw] at hw'
        cases hw'
        exact .inr (.inr ⟨v, h1, hvd⟩)
    | @projArr Γ s e σ d he hd ihe =>
      intro hρ
      rw [eval_proj]
      refine ResOkT.bind (ihe ρ hρ) fun v hv => ?_
      obtain ⟨-, xs, hxs, hall⟩ := hv.arr_inv
      obtain ⟨l, hl, hlv⟩ := hsig.arrLists s σ d hd v xs hxs hall
      show ResOkT p sig (.data d) (p.projectField s 0 v)
      rw [hl]
      exact .inr (.inr ⟨l, rfl, hlv⟩)
  exact ⟨hterm, hconst, happ, hslot⟩

/-- **A shaped root on shaped argument values times out, traps, or returns a value of its result
shape**: SrcEval's `run` is never stuck on it. -/
theorem run_okT_vals (hsig : SigOkT p sig) {root : CId} (xs : List Value) (Γ : List Shape)
    {ρ : Shape} (hxs : ValsOkT p sig xs Γ) (hroot : sig.inst root [] (arrows Γ ρ)) (k : Nat) :
    ResOkT p sig ρ (run p k root xs) := by
  have hall := allOkT hsig k
  rw [run_eq]
  exact ResOkT.bind (hall.const [] root _ hroot) fun f hf =>
    applyAllT_ok hall.app _ _ f (ValsOkT.toEnv _ _ hxs) hf

/-- **A shaped root on `Nat` arguments times out, traps, or returns a value of its result
shape.** -/
theorem run_okT (hsig : SigOkT p sig) {root : CId} (ns : List Nat) {ρ : Shape}
    (hroot : sig.inst root [] (arrows (List.replicate ns.length .nat) ρ)) (k : Nat) :
    ResOkT p sig ρ (run p k root (ns.map Value.lit)) := by
  have hall := allOkT hsig k
  rw [run_eq]
  exact ResOkT.bind (hall.const [] root _ hroot) fun f hf =>
    applyAllT_ok hall.app _ _ f (envOkT_lits ns) hf

/-! ## The discharge: `NeverStuck` -/

/-- **`NeverStuck` of a viewed checked source from a shape signature, whatever the view**: a
shaped root on `Nat` arguments is never stuck (it may trap), and its result is accepted by any view
that accepts every value of the result shape. -/
theorem neverStuck_of_shape_viewT {src : Src.Program} {ch : Src.Relevance.Checked} {sig : Sig}
    {view : Nat → Option IxCC.Sem.Obs → Option (Option IxCC.Sem.Obs)} (hsig : SigOkT src sig)
    {r : Nat} {addr : Ixon.Address} {c : CId} (hroot : src.roots[r]? = some (addr, c))
    (ns : List Nat) {ρ : Shape} (hc : sig.inst c [] (arrows (List.replicate ns.length .nat) ρ))
    (hview : ∀ v, ValOkT src sig v ρ → view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgram)) ≠ none) :
    NeverStuck (⟨⟨src, ch⟩, view⟩ : Source) (r, ns) := by
  rw [neverStuck_iff]
  intro k
  have e : Lang.run (⟨⟨src, ch⟩, view⟩ : Source).prog (r, ns) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨src, ch⟩ (r, ns) k := rfl
  unfold IxCC.Lam.Erase.Proof.srcRun at e
  simp only [hroot] at e
  rcases run_okT hsig ns hc k with hr | hr | ⟨v, hr, hv⟩
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      cases hw
    · intro v hv
      rw [e] at hv
      cases hv
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      cases hw
    · intro v hv
      rw [e] at hv
      cases hv
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      cases hw
    · intro v' hv'
      rw [e] at hv'
      cases hv'
      exact hview v hv

/-- **Never stuck, unviewed.** The checked source itself, at a root of any result shape the
signature gives it: it may trap, it is never stuck. -/
theorem neverStuck_checkedT {src : Src.Program} {ch : Src.Relevance.Checked} {sig : Sig}
    (hsig : SigOkT src sig) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat) {ρ : Shape}
    (hc : sig.inst c [] (arrows (List.replicate ns.length .nat) ρ)) (k : Nat) :
    Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k ≠ .stuck := by
  have e : Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨src, ch⟩ (r, ns) k := rfl
  unfold IxCC.Lam.Erase.Proof.srcRun at e
  simp only [hroot] at e
  rcases run_okT hsig ns hc k with hr | hr | ⟨v, hr, _⟩
  · rw [hr] at e
    rw [e]
    intro hw
    cases hw
  · rw [hr] at e
    rw [e]
    intro hw
    cases hw
  · rw [hr] at e
    rw [e]
    intro hw
    cases hw

/-- The view at a root read back as `Nat` (or not read back) accepts every value of shape
`nat`. -/
theorem view_nat_okT {f : Recheck.Front} {r : Nat}
    (hty : f.tys r = none ∨ f.tys r = some ({}, .nat)) (v : Value)
    (hv : ValOkT f.src sig v .nat) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠
        none := by
  obtain ⟨n, rfl⟩ := hv.nat_inv
  exact view_lit_ne_none hty _ n

/-- Any view accepts every value of an enumeration's shape if it accepts each listed
constructor, none of which has a universe parameter. -/
theorem view_enum_okT {src : Src.Program} {ch : Src.Relevance.Checked}
    {view : Nat → Option IxCC.Sem.Obs → Option (Option IxCC.Sem.Obs)} {r : Nat} {B : CId}
    {cs : List CId} (hB : sig.enums B = some cs)
    (hcs : ∀ c, c ∈ cs → (IxCC.Lam.Erase.Input.ofProgram src ch).lvls c = 0 ∧
      view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c [] [] []) :
          Lang.Val CheckedProgram)) ≠ none)
    (v : Value) (hv : ValOkT src sig v (.enum B)) :
    view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨c, ls, cs', rfl, hB', hc⟩ := hv.enum_inv
  rw [hB] at hB'
  cases hB'
  obtain ⟨hl, hne⟩ := hcs c hc
  have e : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c ls [] []) :
        Lang.Val CheckedProgram) =
      Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c [] [] []) :
          Lang.Val CheckedProgram) := by
    show (IxCC.Lam.Erase.eraseVal _ (Value.con c ls [] [])).bind IxCC.Lam.Erase.Proof.obsV =
      (IxCC.Lam.Erase.eraseVal _ (Value.con c [] [] [])).bind IxCC.Lam.Erase.Proof.obsV
    rw [eraseVal_enum_levels _ hl]
  rw [e]
  exact hne

end IxCC.SrcShape
