import IxCC.Src.Proof.Unfold
import IxCC.Shape.Basic
import IxCC.Shape.Progress

/-!
# Progress by shapes: the judgment and its soundness (`IxCC.Shape.Src.Judgment`)

In production (it needs no model): moved from `IxCCCorrect.Shape2` (milestones M2, M3 and
words), which re-exports every name here under `IxCC.Correct.Shape2`. Shapes are the
production vocabulary's (`IxCC.Shape.Shape`, `IxCC.Shape.DataDecl`); the vocabulary's
`natLt` and `arr` have no rule here, so no value has them at SrcEval.

`IxCCCorrect.Shape1` (first-order `Nat` and enumeration programs) extended with
**data**:

* a shape `data d`, where `d` indexes a table of the signature (`Sig.datas`,
  `DataDecl`): one entry per instance of a data type, with its inductive, the shapes
  of its parameter slots, and each constructor with the shapes of all its fields
  (`irr` for a proof or a type). A recursive type's fields mention its own index. A
  class instance (`HAdd Nat Nat Nat`) is an entry with one constructor whose field is
  a function shape;
* **constructors** with parameters and fields as special heads (`HeadOk.ctor`, F1);
* **`case`** (F5) at data, with the inductive's parameters before the motive
  (`HeadOk.cases`, `ScrutOk.data`);
* **projections** (E6) out of a one-constructor entry (`HasShape.proj`);
* a polymorphic definition is, as a matcher was in M1, one instance per use.

The judgment never mentions a Lean type: soundness needs only that the table is used
consistently (a constructor application builds a `data d` from fields of the listed
shapes, an eliminator at `data d` hands on fields of the listed shapes).

`run_ok_vals`: a shaped root on shaped argument **values** times out or returns a
value of its result shape: SrcEval's `run` is never stuck and never traps there. It
mentions no view and no `Nat` input. `run_ok`, `neverWrong_of_shape`,
`recheck_sound_of_shape` are its specialisations to the compiler's roots.

Not here: recursors with parameters (F2 is as in M1), indices, subsingleton and
empty recursors.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang later later_zero later_succ)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Progress
open IxCC.Shape (Shape arrows)

/-! ## Small facts about primitives (as in `IxCCCorrect.Shape`, milestone M0) -/

theorem arity_cases (op : PrimOp) : op.arity = 1 ∨ op.arity = 2 := by
  cases op <;> decide

theorem headArity_prim (p : Program) (op : PrimOp) : p.headArity (.prim op) = op.arity := rfl

/-- A `Nat`-valued primitive's value on two numbers is a number. -/
theorem eval2_nat {op : PrimOp} (hp : op.isPredicate = false) (a b : Nat) :
    ∃ n, op.eval2 a b = .nat n := by
  cases op <;> first | exact ⟨_, rfl⟩ | cases hp

/-- A primitive applied to as many literals as its arity computes. -/
theorem evalLits_of_length {op : PrimOp} {ns : List Nat} (hl : ns.length = op.arity) :
    ∃ a b, op.evalLits ns = some (op.eval2 a b) := by
  rcases arity_cases op with h | h
  · rw [h] at hl
    match ns, hl with
    | [], hl => exact absurd hl (by decide)
    | [a], _ => exact ⟨a, 0, by simp [PrimOp.evalLits, h]⟩
    | _ :: _ :: rest, hl =>
      simp only [List.length_cons] at hl
      omega
  · rw [h] at hl
    match ns, hl with
    | [], hl => exact absurd hl (by decide)
    | [_], hl => exact absurd hl (by simp)
    | [a, b], _ => exact ⟨a, b, by simp [PrimOp.evalLits, h]⟩
    | _ :: _ :: _ :: rest, hl =>
      simp only [List.length_cons] at hl
      omega

theorem litArgs_map_lit : ∀ ns : List Nat, litArgs (ns.map Value.lit) = some ns
  | [] => rfl
  | n :: ns => by
    show (litArgs (ns.map Value.lit)).map (n :: ·) = some (n :: ns)
    rw [litArgs_map_lit ns]
    rfl

/-- The view of a `Nat` literal at a root read back as `Nat`, or not read back, is not
a rejection. -/
theorem view_lit_ne_none {f : Recheck.Front} {r : Nat}
    (hty : f.tys r = none ∨ f.tys r = some ({}, .nat)) (I : IxCC.Lam.Erase.Input) (m : Nat) :
    f.view r (Lang.obs (S := CheckedProgram) ((I, Value.lit m) : Lang.Val CheckedProgram)) ≠
      none := by
  have ho : Lang.obs (S := CheckedProgram) ((I, Value.lit m) : Lang.Val CheckedProgram) =
      some (.nat m) := by
    show (IxCC.Lam.Erase.eraseVal I (Value.lit m)).bind IxCC.Lam.Erase.Proof.obsV = some (.nat m)
    simp [IxCC.Lam.Erase.eraseVal_eq_lit, IxCC.Lam.Erase.Proof.obsV]
  rw [ho]
  rcases hty with h | h
  · simp [Recheck.Front.view, Rt.viewOf, h]
  · rw [Recheck.view_nat h]
    simp

/-! ## Shapes, signatures and the term judgment -/

/-- **One instance of a data type** (the vocabulary's `DataDecl` at source constants): its
inductive, the shapes of its parameter slots, each constructor with the shapes of all its
fields, in index order, whether E6 may project it, and the levels its values carry. -/
abbrev DataDecl := IxCC.Shape.DataDecl CId


/-- A signature: the shapes each constant has at each instantiation of its levels
(several, where it is used at several), and the constructors of each enumeration in
index order. -/
structure Sig where
  inst : CId → Levels → Shape → Prop
  enums : CId → Option (List CId)
  datas : Nat → Option DataDecl
  /-- the data entry of each width's tower, where words of the width are used -/
  words : Width → Option Nat := fun _ => none
  /-- the entry of `String`, of which a string literal's constructor form (E9) is a value -/
  str : Option Nat := none
  /-- `arrList s e = some d`: field 0 of the structure `s` read from an array of elements of shape
  `e` is a value of entry `d` (`HasShape.projArr`) -/
  arrList : CId → Shape → Option Nat := fun _ _ => none

/-- **The term judgment at levels `ls`.** An argument, a `let` and a λ are read at
`ls` as SrcEval reads them: an irrelevant argument is not looked at and its slot has
shape `irr`; a λ must be one SrcEval applies there. -/
inductive HasShape (sig : Sig) (ls : Levels) : List Shape → Term → Shape → Prop
  | var {Γ : List Shape} {i : Nat} {σ : Shape} :
      Γ[i]? = some σ → HasShape sig ls Γ (.var i) σ
  | natLit {Γ : List Shape} {n : Nat} : HasShape sig ls Γ (.natLit n) .nat
  /-- a string literal where the signature has no `String` entry (`sig.str = none`): nothing may
  read its `str` value -/
  | strLit {Γ : List Shape} {s : String} : sig.str = none → HasShape sig ls Γ (.strLit s) .any
  /-- a string literal where the signature has a `String` entry: a projection or a major reads its
  `str` value as its constructor form (E9, `Program.ctorForm`), a value of that entry
  (`SigOk.strs`); elsewhere `toAny` reads it at `any` -/
  | strData {Γ : List Shape} {s : String} {d : Nat} :
      sig.str = some d → HasShape sig ls Γ (.strLit s) (.data d)
  /-- a literal below a bound -/
  | natLitLt {Γ : List Shape} {n b : Nat} : n < b → HasShape sig ls Γ (.natLit n) (.natLt b)
  /-- a natural below a bound is a natural -/
  | natLtNat {Γ : List Shape} {e : Term} {b : Nat} :
      HasShape sig ls Γ e (.natLt b) → HasShape sig ls Γ e .nat
  /-- a bound may be raised -/
  | natLtLe {Γ : List Shape} {e : Term} {b b' : Nat} :
      HasShape sig ls Γ e (.natLt b) → b ≤ b' → HasShape sig ls Γ e (.natLt b')
  | sort {Γ : List Shape} {u : Ixon.Univ} : HasShape sig ls Γ (.sort u) .irr
  | pi {Γ : List Shape} {b : Binder} {d c : Term} : HasShape sig ls Γ (.pi b d c) .irr
  | const {Γ : List Shape} {c : CId} {us : List Ixon.Univ} {σ : Shape} :
      sig.inst c (us.map (evalUniv ls)) σ → HasShape sig ls Γ (.const c us) σ
  | lam {Γ : List Shape} {b : Binder} {d body : Term} {σ τ : Shape} :
      b.propWhen.allowsBeta ls = true → HasShape sig ls (σ :: Γ) body τ →
      HasShape sig ls Γ (.lam b d body) (.fn σ τ)
  | app {Γ : List Shape} {f a : Term} {m : Mode} {r : Rel} {σ τ : Shape} :
      r.irrAt ls = false → HasShape sig ls Γ f (.fn σ τ) → HasShape sig ls Γ a σ →
      HasShape sig ls Γ (.app f a m r) τ
  | appIrr {Γ : List Shape} {f a : Term} {m : Mode} {r : Rel} {τ : Shape} :
      r.irrAt ls = true → HasShape sig ls Γ f (.fn .irr τ) →
      HasShape sig ls Γ (.app f a m r) τ
  | letE {Γ : List Shape} {nonDep : Bool} {lm : Ixon.V3.LetMode} {r : Rel} {ty v body : Term}
      {σ τ : Shape} :
      r.irrAt ls = false → HasShape sig ls Γ v σ → HasShape sig ls (σ :: Γ) body τ →
      HasShape sig ls Γ (.letE nonDep lm r ty v body) τ
  | letIrr {Γ : List Shape} {nonDep : Bool} {lm : Ixon.V3.LetMode} {r : Rel} {ty v body : Term}
      {τ : Shape} :
      r.irrAt ls = true → HasShape sig ls (.irr :: Γ) body τ →
      HasShape sig ls Γ (.letE nonDep lm r ty v body) τ
  /-- E6: a field of a structure's entry -/
  | proj {Γ : List Shape} {s : CId} {i : Nat} {e : Term} {d : Nat} {D : DataDecl} {c : CId}
      {fl : List Shape} {σ : Shape} :
      HasShape sig ls Γ e (.data d) → sig.datas d = some D → D.struct = true → D.ind = s →
      D.ctors = [(c, fl)] → fl[i]? = some σ → HasShape sig ls Γ (.proj s i e) σ
  /-- E6 on an array: field 0 of the structure the signature names (`Array`) read from an array of
  elements of shape `σ` is a value of the entry it names (the array's `List`) -/
  | projArr {Γ : List Shape} {s : CId} {e : Term} {σ : Shape} {d : Nat} :
      HasShape sig ls Γ e (.arr σ none) → sig.arrList s σ = some d →
      HasShape sig ls Γ (.proj s 0 e) (.data d)
  /-- a term at two shapes -/
  | inter {Γ : List Shape} {e : Term} {a b : Shape} :
      HasShape sig ls Γ e a → HasShape sig ls Γ e b → HasShape sig ls Γ e (.inter a b)
  | interL {Γ : List Shape} {e : Term} {a b : Shape} :
      HasShape sig ls Γ e (.inter a b) → HasShape sig ls Γ e a
  | interR {Γ : List Shape} {e : Term} {a b : Shape} :
      HasShape sig ls Γ e (.inter a b) → HasShape sig ls Γ e b
  /-- a λ nobody applies: E4 makes a closure of it and its body never runs -/
  | lamAny {Γ : List Shape} {b : Binder} {d body : Term} : HasShape sig ls Γ (.lam b d body) .any
  /-- a value nobody looks at -/
  | toAny {Γ : List Shape} {e : Term} {σ : Shape} :
      HasShape sig ls Γ e σ → HasShape sig ls Γ e .any
  /-- a word read as its width's tower entry: projections (`toBitVec`, `toFin`, `val`) and
  the reference bodies of the decisions destructure it -/
  | wordData {Γ : List Shape} {e : Term} {w : Width} {d : Nat} :
      HasShape sig ls Γ e (.word w) → sig.words w = some d → HasShape sig ls Γ e (.data d)

/-! ## Special heads -/

/-- **The operand shapes and the result shape of a word operation**, for the operations of
W1 that F6w computes: one or two word operands (`ofNat`'s a `Nat`), a word or a `Nat`
result. The decisions are not primitives in W1 (`WordResult.dec` is stuck) and the limb
operations are not user code; neither is in the fragment. -/
def wordArgs (w : Width) : WordOp → Option (List Shape × Shape)
  | .ofNat => some ([.nat], .word w)
  | .toNat => some ([.word w], .nat)
  | .convert w' => some ([.word w], .word w')
  | .complement => some ([.word w], .word w)
  | .neg => some ([.word w], .word w)
  | .add => some ([.word w, .word w], .word w)
  | .sub => some ([.word w, .word w], .word w)
  | .mul => some ([.word w, .word w], .word w)
  | .div => some ([.word w, .word w], .word w)
  | .mod => some ([.word w, .word w], .word w)
  | .land => some ([.word w, .word w], .word w)
  | .lor => some ([.word w, .word w], .word w)
  | .xor => some ([.word w, .word w], .word w)
  | .shiftLeft => some ([.word w, .word w], .word w)
  | .shiftRight => some ([.word w, .word w], .word w)
  | _ => none

/-- A word result names its width's entry. -/
def wordResOk (sig : Sig) : Shape → Bool
  | .word w => (sig.words w).isSome
  | _ => true

/-- The shape of a field F3 hands a rule: an index slot's, or irrelevant. -/
def srcShape (idx : List Shape) : FieldSrc → Shape
  | .index i => idx.getD i .irr
  | .proof => .irr

/-- The slot F3 hands a rule for a field. -/
def fieldSlot (ls : Levels) (indices : List Slot) : FieldSrc → Slot
  | .index i => indices.getD i (Slot.irrNone ls)
  | .proof => Slot.irrNone ls

/-- **What F2 and F5 scrutinise**: a shape, the inductive whose recursor reads it, and
the shapes of each constructor's fields, in constructor order. An enumeration's
constructors have none; `Nat`'s are `zero` and `succ n`. (M2 adds data here.) -/
inductive ScrutOk (p : Program) (sig : Sig) : Shape → CId → Nat → List (List Shape) → Prop
  | enum {I : CId} {cs : List CId} :
      sig.enums I = some cs → ScrutOk p sig (.enum I) I 0 (cs.map fun _ => [])
  | nat {N : CId} : (some N == p.known.nat) = true → ScrutOk p sig .nat N 0 [[], [.nat]]
  | data {d : Nat} {D : DataDecl} : sig.datas d = some D →
      ScrutOk p sig (.data d) D.ind D.params.length (D.ctors.map fun e => e.2)
  /-- a word, scrutinised as its width's tower entry -/
  | word {w : Width} {d : Nat} {D : DataDecl} : sig.words w = some d → sig.datas d = some D →
      ScrutOk p sig (.word w) D.ind D.params.length (D.ctors.map fun e => e.2)

/-- **A special head fired on slots of shapes `σs` returns a `τ`.** One clause per
kind of head in the fragment; the program facts in each are what the firing rule
reads. -/
inductive HeadOk (p : Program) (sig : Sig) : Head → Levels → List Shape → Shape → Prop
  /-- F6 at a `Nat`-valued primitive -/
  | prim (op : PrimOp) (ls : Levels) : op.isPredicate = false →
      HeadOk p sig (.prim op) ls (List.replicate op.arity .nat) .nat
  /-- F6 at a `Bool`-valued primitive: the pinned `Bool` constructors, of an
  enumeration of the signature -/
  | pred (op : PrimOp) (ls : Levels) (B t f : CId) (cs : List CId) : op.isPredicate = true →
      p.known.boolTrue = some t → p.known.boolFalse = some f → sig.enums B = some cs →
      t ∈ cs → f ∈ cs →
      HeadOk p sig (.prim op) ls (List.replicate op.arity .nat) (.enum B)
  /-- F1 at the pinned `Nat.succ` -/
  | succ (c : CId) (ls : Levels) (s : Bool) (lv : Nat) (ind : CId) (cidx : Nat) (ty : Term) :
      p.decl? c = some (.ctor s lv ind cidx 0 1 ty) → (some c == p.known.natZero) = false →
      (some c == p.known.natSucc) = true → HeadOk p sig (.ctor c) ls [.nat] .nat
  /-- F5: a `case` entry over an ordinary recursor without parameters or indices;
  the motive is irrelevant, each minor takes its constructor's fields -/
  | cases (c r : CId) (ls : Levels) (ps : List Shape) (σ : Shape) (ind : CId)
      (flds : List (List Shape)) (τ : Shape) (s kk : Bool) (lv nmot : Nat) (rules : List Rule)
      (ty : Term) :
      p.table.resolveOf c = some (.case r) →
      p.decl? r = some (.recr s kk lv ps.length nmot flds.length 0 ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary → ScrutOk p sig σ ind ps.length flds →
      HeadOk p sig (.cases c) ls (ps ++ (.irr :: σ :: flds.map fun fl => arrows fl τ)) τ
  /-- F3 at a `case` entry over a subsingleton recursor at these levels: the major is
  not looked at; the one minor is applied to fields taken from the index slots, or
  irrelevant -/
  | casesSub (c r : CId) (ls : Levels) (ps idx : List Shape) (maj τ : Shape) (s kk : Bool)
      (lv nmot : Nat) (ind : CId) (rules : List Rule) (ty : Term) (w : PropWhen)
      (srcs : List FieldSrc) :
      p.table.resolveOf c = some (.case r) →
      p.decl? r = some (.recr s kk lv ps.length nmot 1 idx.length ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs) →
      (∀ (i : Nat), FieldSrc.index i ∈ srcs → i < idx.length) →
      HeadOk p sig (.cases c) ls
        (ps ++ (.irr :: (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ]))) τ
  /-- F1 at a constructor of a data entry: its parameter slots, then its fields -/
  | ctor (c : CId) (ls : Levels) (d : Nat) (D : DataDecl) (j : Nat) (ps fl : List Shape) :
      sig.datas d = some D → D.ctors[j]? = some (c, fl) → ps.length = D.params.length →
      ls = D.ls → HeadOk p sig (.ctor c) ls (ps ++ fl) (.data d)
  /-- F1 at the tower constructor of a width, at the width's entry: the value is a word, since
  the entry's fields carry the range (`SigOk.wordsRange`) -/
  | ctorWord (c : CId) (ls : Levels) (d : Nat) (D : DataDecl) (j : Nat) (ps fl : List Shape)
      (w : Width) :
      sig.datas d = some D → D.ctors[j]? = some (c, fl) → ps.length = D.params.length →
      ls = D.ls → sig.words w = some d → HeadOk p sig (.ctor c) ls (ps ++ fl) (.word w)
  /-- F1 at a constructor whose value nobody inspects (a `String` built where strings have
  shape `any`): its fields are forced, of any shapes, and the result is a value -/
  | ctorAny (c : CId) (ls : Levels) (s : Bool) (lv : Nat) (ind : CId) (cidx np nf : Nat) (ty : Term)
      (σs : List Shape) :
      p.decl? c = some (.ctor s lv ind cidx np nf ty) → (some c == p.known.natZero) = false →
      (some c == p.known.natSucc) = false → σs.length = np + nf →
      HeadOk p sig (.ctor c) ls σs .any
  /-- F2: an ordinary recursor with parameters and no index, at minors of any shapes
  `ms` under which each rule's body, in the environment F2 builds (the parameters, the
  motive, the minors, the fields), has the result shape -/
  | recr (r : CId) (ls : Levels) (ps : List Shape) (σ : Shape) (ind : CId)
      (flds : List (List Shape)) (ms : List Shape) (τ : Shape) (s kk : Bool) (lv : Nat)
      (rules : List Rule) (ty : Term) :
      p.decl? r = some (.recr s kk lv ps.length 1 ms.length 0 ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary → ScrutOk p sig σ ind ps.length flds →
      (∀ (j : Nat) (fl : List Shape), flds[j]? = some fl → ∃ (rule : Rule) (body : Term),
        rules[j]? = some rule ∧
        peelLams ((ps ++ .irr :: ms).length + fl.length) rule.rhs = some body ∧
        HasShape sig ls (fl.reverse ++ (ps ++ .irr :: ms).reverse) body τ) →
      HeadOk p sig (.recr r) ls ((ps ++ .irr :: ms) ++ [σ]) τ
  /-- F3: a subsingleton recursor at these levels. The major is not looked at; rule 0
  runs on the parameters, motives and minors (`pre`) and on fields taken from the index
  slots, or irrelevant -/
  | recrSub (r : CId) (ls : Levels) (pre idx : List Shape) (maj τ : Shape) (s kk : Bool)
      (lv np nmot nmin : Nat) (ind : CId) (rules : List Rule) (ty : Term) (w : PropWhen)
      (srcs : List FieldSrc) (rule : Rule) (body : Term) :
      p.decl? r = some (.recr s kk lv np nmot nmin idx.length ind rules ty) →
      (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs) →
      pre.length = np + nmot + nmin → rules[0]? = some rule →
      peelLams (pre.length + srcs.length) rule.rhs = some body →
      HasShape sig ls ((srcs.map (srcShape idx)).reverse ++ pre.reverse) body τ →
      HeadOk p sig (.recr r) ls (pre ++ (idx ++ [maj])) τ
  /-- F6w at a word operation of the fragment (`wordArgs`); a word result's width has an
  entry -/
  | word (w : Width) (op : WordOp) (ls : Levels) (σs : List Shape) (τ : Shape) :
      wordArgs w op = some (σs, τ) → wordResOk sig τ = true → HeadOk p sig (.word w op) ls σs τ

/-! ## The value judgment -/

mutual

/-- **A value has a shape.** -/
inductive ValOk (p : Program) (sig : Sig) : Value → Shape → Prop
  | lit {n : Nat} : ValOk p sig (.lit n) .nat
  | enum {c : CId} {ls : Levels} {I : CId} {cs : List CId} :
      sig.enums I = some cs → c ∈ cs → ValOk p sig (.con c ls [] []) (.enum I)
  /-- a constructor value of a data entry: as many parameter slots as the entry
  says (they are not read), fields of the constructor's shapes -/
  | data {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value} {d : Nat} {D : DataDecl}
      {j : Nat} {fl : List Shape} :
      sig.datas d = some D → D.ctors[j]? = some (c, fl) → ps.length = D.params.length →
      ValsOk p sig fs fl → ls = D.ls → ValOk p sig (.con c ls ps fs) (.data d)
  /-- a string literal, by its constructor form (E9, `Program.strExpand?`): what a projection
  or a major reads of it (`Program.ctorForm`) -/
  | str {t : String} {e : Value} {d : Nat} :
      p.strExpand? t = some e → ValOk p sig e (.data d) → ValOk p sig (.str t) (.data d)
  | irr {t : Option Term} {ρ : List Slot} {ls : Levels} : ValOk p sig (.irr t ρ ls) .irr
  /-- a literal below a bound -/
  | natLt {n b : Nat} : n < b → ValOk p sig (.lit n) (.natLt b)
  /-- a word: a tower F6w reads (its number below the width's size) that is a value of the
  width's tower entry -/
  | word {v : Value} {w : Width} {n d : Nat} :
      p.asWord? w v = some n → sig.words w = some d → ValOk p sig v (.data d) →
      ValOk p sig v (.word w)
  /-- a value of two shapes -/
  | inter {v : Value} {a b : Shape} : ValOk p sig v a → ValOk p sig v b → ValOk p sig v (.inter a b)
  /-- every value has the shape nobody looks at -/
  | any {v : Value} : ValOk p sig v .any
  /-- a closure, by its code, at its own levels -/
  | clo {b : Binder} {d body : Term} {ρ : List Slot} {ls : Levels} {Γ : List Shape}
      {σ τ : Shape} :
      b.propWhen.allowsBeta ls = true → EnvOk p sig ρ Γ → HasShape sig ls (σ :: Γ) body τ →
      ValOk p sig (.clo b d body ρ ls) (.fn σ τ)
  /-- a partial application of a special head: the arguments it has are of the first
  shapes, and it lacks at least one -/
  | pap (h : Head) (ls : Levels) (args : List Slot) (σs done rest : List Shape)
      (τ σ : Shape) :
      HeadOk p sig h ls σs τ → σs = done ++ rest → EnvOk p sig args done → rest ≠ [] →
      σ = arrows rest τ → ValOk p sig (.pap h ls args) σ

/-- **A slot has a shape**: a value's, or a thunk's by its code. -/
inductive SlotOk (p : Program) (sig : Sig) : Slot → Shape → Prop
  | val {v : Value} {σ : Shape} : ValOk p sig v σ → SlotOk p sig (.val v) σ
  | name {t : Term} {ρ : List Slot} {ls : Levels} {Γ : List Shape} {σ : Shape} :
      EnvOk p sig ρ Γ → HasShape sig ls Γ t σ → SlotOk p sig (.name t ρ ls) σ

/-- **Slots have shapes**, one by one. -/
inductive EnvOk (p : Program) (sig : Sig) : List Slot → List Shape → Prop
  | nil : EnvOk p sig [] []
  | cons {s : Slot} {ρ : List Slot} {σ : Shape} {Γ : List Shape} :
      SlotOk p sig s σ → EnvOk p sig ρ Γ → EnvOk p sig (s :: ρ) (σ :: Γ)

/-- **Values have shapes**, one by one (a constructor's fields). -/
inductive ValsOk (p : Program) (sig : Sig) : List Value → List Shape → Prop
  | nil : ValsOk p sig [] []
  | cons {v : Value} {vs : List Value} {σ : Shape} {Γ : List Shape} :
      ValOk p sig v σ → ValsOk p sig vs Γ → ValsOk p sig (v :: vs) (σ :: Γ)

end

/-- An outcome is a timeout or a value of the shape. -/
def ResOk (p : Program) (sig : Sig) (σ : Shape) (r : Result Value) : Prop :=
  r = .timeout ∨ ∃ v, r = .ok v ∧ ValOk p sig v σ

/-! ## The program against the signature -/

/-- δ of `c` evaluates the term `t`: an equation hint's body, a `csimp` target, a
safe definition's value. -/
inductive Unfolds (p : Program) : CId → Term → Prop
  | eqn {c thm : CId} {body : Term} :
      p.table.resolveOf c = some (.eqn thm body) → Unfolds p c body
  | csimp {c g thm : CId} {us : List Ixon.Univ} :
      p.table.resolveOf c = some (.csimp g us thm) → Unfolds p c (.const g us)
  | defn {c : CId} {lvls : Nat} {ty v : Term} :
      p.table.resolveOf c = none → p.decl? c = some (.defn .defn .safe lvls ty v) →
      Unfolds p c v
  /-- an opaque constant of the opaque-by-value allowlist (`String.Internal.append`, which every
  `panic!` reaches): SrcEval unfolds its value -/
  | opaq {c : CId} {lvls : Nat} {ty v : Term} :
      p.table.resolveOf c = none → p.decl? c = some (.defn .opaq .safe lvls ty v) →
      p.table.isOpaqueByValue c = true → Unfolds p c v

/-- δ of `c` is the special head `h`. -/
inductive HeadOf (p : Program) : CId → Head → Prop
  | prim {c : CId} {op : PrimOp} : p.table.resolveOf c = some (.prim op) → HeadOf p c (.prim op)
  | word {c thm : CId} {w : Width} {op : WordOp} :
      p.table.resolveOf c = some (.word w op thm) → HeadOf p c (.word w op)
  | cases {c r : CId} : p.table.resolveOf c = some (.case r) → HeadOf p c (.cases c)
  | ctor {c : CId} {s : Bool} {lv : Nat} {ind : CId} {cidx np nf : Nat} {ty : Term} :
      p.table.resolveOf c = none → p.decl? c = some (.ctor s lv ind cidx np nf ty) →
      HeadOf p c (.ctor c)
  | recr {c : CId} {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule}
      {ty : Term} :
      p.table.resolveOf c = none →
      p.decl? c = some (.recr s kk lv np nmot nmin ni ind rules ty) → HeadOf p c (.recr c)

/-- **A constant resolves in the program as an instance says.** -/
inductive ConstOk (p : Program) (sig : Sig) : CId → Levels → Shape → Prop
  | body {c : CId} {ls : Levels} {σ : Shape} {t : Term} :
      Unfolds p c t → HasShape sig ls [] t σ → ConstOk p sig c ls σ
  | head {c : CId} {ls : Levels} {h : Head} {σs : List Shape} {τ : Shape} :
      HeadOf p c h → HeadOk p sig h ls σs τ → ConstOk p sig c ls (arrows σs τ)
  | zero {c : CId} {ls : Levels} {s : Bool} {lv : Nat} {ind : CId} {cidx : Nat} {ty : Term} :
      p.table.resolveOf c = none → p.decl? c = some (.ctor s lv ind cidx 0 0 ty) →
      (some c == p.known.natZero) = true → ConstOk p sig c ls .nat
  | enumCtor {c : CId} {ls : Levels} {I : CId} {cs : List CId} :
      p.table.resolveOf c = none → sig.enums I = some cs → c ∈ cs →
      ConstOk p sig c ls (.enum I)

/-- **The program agrees with the signature**: every instance resolves as it says, and
every enumeration's listed constructors are its constructors, in index order, without
parameters or fields, and none is a pinned `Nat` constructor. -/
structure SigOk (p : Program) (sig : Sig) : Prop where
  inst : ∀ c ls σ, sig.inst c ls σ → ConstOk p sig c ls σ
  enums : ∀ I cs, sig.enums I = some cs → ∀ i c, cs[i]? = some c →
    ∃ s lv ty, p.decl? c = some (.ctor s lv I i 0 0 ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  /-- every data entry's constructors are constructors of its inductive, at their
  indices, with the entry's parameter count and their own field count -/
  datas : ∀ d D, sig.datas d = some D → ∀ j c fl, D.ctors[j]? = some (c, fl) →
    ∃ s lv ty, p.decl? c = some (.ctor s lv D.ind j D.params.length fl.length ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  /-- an entry E6 may project is of an inductive with exactly that constructor -/
  structs : ∀ d D, sig.datas d = some D → D.struct = true → ∀ c fl, D.ctors = [(c, fl)] →
    ∃ s lv np ni ty, p.decl? D.ind = some (.induct s lv np ni ty [c])
  /-- the tower F6w builds at a width with an entry is a word of the width and a value of
  the entry -/
  words : ∀ w d, sig.words w = some d → ∀ n, n < w.size →
    ∃ v, p.mkWord? w n = some v ∧ p.asWord? w v = some n ∧ ValOk p sig v (.data d)
  /-- every value of a width's entry is a word of the width: the entry's `Fin` field is a natural
  below the size, so a tower F1 builds there is in range -/
  wordsRange : ∀ w d v, sig.words w = some d → ValOk p sig v (.data d) → ∃ n, p.asWord? w v = some n
  /-- every string literal has a constructor form (E9), a value of the `String` entry -/
  strs : ∀ d, sig.str = some d → ∀ s, ∃ e, p.strExpand? s = some e ∧ ValOk p sig e (.data d)

/-! ## Small facts -/

theorem eval2_bool {op : PrimOp} (hp : op.isPredicate = true) (a b : Nat) :
    ∃ r, op.eval2 a b = .bool r := by
  cases op <;> first | exact ⟨_, rfl⟩ | cases hp

theorem getElem?_two_add {α : Type} (a b : α) (l : List α) (j : Nat) :
    (a :: b :: l)[2 + j]? = l[j]? := by
  rw [Nat.add_comm]
  rfl

theorem evalConst_unfolds {p : Program} {k : Nat} {ls : Levels} {c : CId} {t : Term}
    (h : Unfolds p c t) : evalConst p k ls c = later k fun k => eval p k ls [] t := by
  cases h with
  | eqn hres => rw [evalConst_eq, hres] <;> rfl
  | csimp hres => rw [evalConst_eq, hres] <;> rfl
  | defn hres hdecl => rw [evalConst_eq, hres, hdecl] <;> rfl
  | opaq hres hdecl hob =>
    rw [evalConst_eq, hres, hdecl]
    simp only [hob, ↓reduceIte] <;> rfl

theorem evalConst_head {p : Program} {k : Nat} {ls : Levels} {c : CId} {h : Head}
    (hof : HeadOf p c h) : evalConst p k ls c = headValue p k ls h := by
  cases hof with
  | prim hres => rw [evalConst_eq, hres] <;> rfl
  | word hres => rw [evalConst_eq, hres] <;> rfl
  | cases hres => rw [evalConst_eq, hres] <;> rfl
  | ctor hres hdecl => rw [evalConst_eq, hres, hdecl] <;> rfl
  | recr hres hdecl => rw [evalConst_eq, hres, hdecl] <;> rfl

theorem headArity_ctor (p : Program) {c : CId} {s : Bool} {lv : Nat} {ind : CId}
    {cidx np nf : Nat} {ty : Term} (hdecl : p.decl? c = some (.ctor s lv ind cidx np nf ty)) :
    p.headArity (.ctor c) = np + nf := by
  simp only [Program.headArity, hdecl]

theorem getElem?_append_add {α : Type} : ∀ (l₁ l₂ : List α) (i : Nat),
    (l₁ ++ l₂)[l₁.length + i]? = l₂[i]?
  | [], l₂, i => by
    show l₂[0 + i]? = l₂[i]?
    rw [Nat.zero_add]
  | a :: l₁, l₂, i => by
    have e : (a :: l₁).length + i = (l₁.length + i) + 1 := by
      rw [List.length_cons]
      omega
    rw [e]
    show (l₁ ++ l₂)[l₁.length + i]? = l₂[i]?
    exact getElem?_append_add l₁ l₂ i

/-- F5 at an ordinary recursor with `np` parameters and no index. -/
theorem fire_cases_ord (p : Program) (k : Nat) (ls : Levels) (c r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmot nmin : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hres : p.table.resolveOf c = some (.case r))
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin 0 ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary) :
    fire p k (.cases c) ls args = later k fun k =>
      ((force p k (args.getD (np + 1) default)).bind fun major =>
          Result.ofOption (p.selectRule ind np major)).bind fun (j, fields) =>
        (force p k (args.getD (np + 1 + 1 + j) default)).bind fun minor =>
          applyAll p k minor fields := by
  rw [fire_cases]
  simp only [hres, hdecl, hkind] <;> rfl

/-- F3 at a `case` entry: the minor, on fields from the slots after the motive. -/
theorem fire_cases_sub (p : Program) (k : Nat) (ls : Levels) (c r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {w : PropWhen} {srcs : List FieldSrc}
    (hres : p.table.resolveOf c = some (.case r))
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs)) :
    fire p k (.cases c) ls args = later k fun k =>
      (force p k (args.getD (np + 1 + ni + 1 + 0) default)).bind fun minor =>
        applyAll p k minor (srcs.map (fieldSlot ls (args.drop (np + 1)))) := by
  have e : (fun (x : FieldSrc) => match x with
      | .index i => (args.drop (np + 1)).getD i (Slot.irrNone ls)
      | .proof => Slot.irrNone ls) = fieldSlot ls (args.drop (np + 1)) := by
    funext x
    cases x <;> rfl
  rw [fire_cases]
  simp only [hres, hdecl, hkind, recChosen] <;> rfl

/-- F2 at an ordinary recursor with one motive, `np` parameters and no index. -/
theorem fire_recr_ord (p : Program) (k : Nat) (ls : Levels) (r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmin : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hdecl : p.decl? r = some (.recr s kk lv np 1 nmin 0 ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary) :
    fire p k (.recr r) ls args = later k fun k =>
      ((force p k (args.getD (np + 1 + nmin) default)).bind fun major =>
          Result.ofOption (p.selectRule ind np major)).bind fun (j, fields) =>
        match rules[j]? with
        | some rule =>
          match peelLams (args.take (np + 1 + nmin) ++ fields).length rule.rhs with
          | some body => eval p k ls (args.take (np + 1 + nmin) ++ fields).reverse body
          | none => .stuck
        | none => .stuck := by
  rw [fire_recr]
  simp only [hdecl, hkind] <;> rfl

/-- F3 at a subsingleton recursor: rule 0, on fields from the index slots. -/
theorem fire_recr_sub (p : Program) (k : Nat) (ls : Levels) (r : CId) (args : List Slot)
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {w : PropWhen} {srcs : List FieldSrc}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs)) :
    fire p k (.recr r) ls args = later k fun k =>
      match rules[0]? with
      | some rule =>
        match peelLams (args.take (np + nmot + nmin) ++
            srcs.map (fieldSlot ls ((args.drop (np + nmot + nmin)).take ni))).length rule.rhs with
        | some body => eval p k ls (args.take (np + nmot + nmin) ++
            srcs.map (fieldSlot ls ((args.drop (np + nmot + nmin)).take ni))).reverse body
        | none => .stuck
      | none => .stuck := by
  have e : (fun (x : FieldSrc) => match x with
      | .index i => ((args.drop (np + nmot + nmin)).take ni).getD i (Slot.irrNone ls)
      | .proof => Slot.irrNone ls) = fieldSlot ls ((args.drop (np + nmot + nmin)).take ni) := by
    funext x
    cases x <;> rfl
  rw [fire_recr]
  simp only [hdecl, hkind, recChosen] <;> rfl

variable {p : Program} {sig : Sig}

/-! ## Slots against shapes -/

theorem EnvOk.get : ∀ (ρ : List Slot) (Γ : List Shape), EnvOk p sig ρ Γ →
    ∀ (i : Nat) (σ : Shape), Γ[i]? = some σ → ∃ s, ρ[i]? = some s ∧ SlotOk p sig s σ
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
        exact EnvOk.get ρ _ hρ i σ hi

theorem EnvOk.getD {ρ : List Slot} {Γ : List Shape} (h : EnvOk p sig ρ Γ) {i : Nat} {σ : Shape}
    (hi : Γ[i]? = some σ) : SlotOk p sig (ρ.getD i default) σ := by
  obtain ⟨s, hs, hok⟩ := EnvOk.get ρ Γ h i σ hi
  rw [List.getD_eq_getElem?_getD, hs]
  exact hok

theorem EnvOk.length : ∀ (ρ : List Slot) (Γ : List Shape), EnvOk p sig ρ Γ →
    ρ.length = Γ.length
  | [], _, h => by
    cases h
    rfl
  | s :: ρ, _, h => by
    cases h with
    | cons hs hρ => simp [EnvOk.length ρ _ hρ]

theorem EnvOk.append : ∀ (ρ₁ : List Slot) (Γ₁ : List Shape) {ρ₂ : List Slot} {Γ₂ : List Shape},
    EnvOk p sig ρ₁ Γ₁ → EnvOk p sig ρ₂ Γ₂ → EnvOk p sig (ρ₁ ++ ρ₂) (Γ₁ ++ Γ₂)
  | [], _, _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | s :: ρ₁, _, _, _, h₁, h₂ => by
    cases h₁ with
    | cons hs hρ => exact .cons hs (EnvOk.append ρ₁ _ hρ h₂)

theorem EnvOk.reverse : ∀ (ρ : List Slot) (Γ : List Shape), EnvOk p sig ρ Γ →
    EnvOk p sig ρ.reverse Γ.reverse
  | [], _, h => by
    cases h
    exact .nil
  | s :: ρ, _, h => by
    cases h with
    | cons hs hρ =>
      rw [List.reverse_cons, List.reverse_cons]
      exact EnvOk.append _ _ (EnvOk.reverse ρ _ hρ) (.cons hs .nil)

theorem slotOk_irrNone (ls : Levels) : SlotOk p sig (Slot.irrNone ls) .irr := .val .irr

/-- The fields F3 hands a rule have the shapes `srcShape` says. -/
theorem envOk_fields {ls : Levels} {indices : List Slot} {idx : List Shape}
    (h : EnvOk p sig indices idx) : ∀ srcs : List FieldSrc,
    EnvOk p sig (srcs.map (fieldSlot ls indices)) (srcs.map (srcShape idx))
  | [] => .nil
  | .proof :: rest => .cons (slotOk_irrNone ls) (envOk_fields h rest)
  | .index i :: rest => by
    refine .cons ?_ (envOk_fields h rest)
    show SlotOk p sig (indices.getD i (Slot.irrNone ls)) (idx.getD i .irr)
    cases hi : idx[i]? with
    | some σ =>
      obtain ⟨s, hs, hok⟩ := EnvOk.get indices idx h i σ hi
      have e1 : indices.getD i (Slot.irrNone ls) = s := by
        rw [List.getD_eq_getElem?_getD, hs]
        rfl
      have e2 : idx.getD i Shape.irr = σ := by
        rw [List.getD_eq_getElem?_getD, hi]
        rfl
      rw [e1, e2]
      exact hok
    | none =>
      have hlen := EnvOk.length _ _ h
      have hi' : idx.length ≤ i := List.getElem?_eq_none_iff.1 hi
      have hn : indices[i]? = none := List.getElem?_eq_none_iff.2 (by omega)
      have e1 : indices.getD i (Slot.irrNone ls) = Slot.irrNone ls := by
        rw [List.getD_eq_getElem?_getD, hn]
        rfl
      have e2 : idx.getD i Shape.irr = Shape.irr := by
        rw [List.getD_eq_getElem?_getD, hi]
        rfl
      rw [e1, e2]
      exact slotOk_irrNone ls

/-- The fields F3 hands a minor at a `case` entry: taken from slots that go on past the
indices, so each index named must be one. -/
theorem envOk_fields_lt {ls : Levels} {indices : List Slot} {idx rest : List Shape}
    (h : EnvOk p sig indices (idx ++ rest)) : ∀ srcs : List FieldSrc,
    (∀ (i : Nat), FieldSrc.index i ∈ srcs → i < idx.length) →
    EnvOk p sig (srcs.map (fieldSlot ls indices)) (srcs.map (srcShape idx))
  | [], _ => .nil
  | .proof :: rest', hlt =>
    .cons (slotOk_irrNone ls)
      (envOk_fields_lt h rest' fun i hi => hlt i (List.mem_cons_of_mem _ hi))
  | .index i :: rest', hlt => by
    refine .cons ?_ (envOk_fields_lt h rest' fun i hi => hlt i (List.mem_cons_of_mem _ hi))
    show SlotOk p sig (indices.getD i (Slot.irrNone ls)) (idx.getD i .irr)
    have hi : i < idx.length := hlt i List.mem_cons_self
    have hσ : (idx ++ rest)[i]? = some idx[i] := by
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    obtain ⟨s, hs, hok⟩ := EnvOk.get indices _ h i _ hσ
    have e1 : indices.getD i (Slot.irrNone ls) = s := by
      rw [List.getD_eq_getElem?_getD, hs]
      rfl
    have e2 : idx.getD i Shape.irr = idx[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    rw [e1, e2]
    exact hok

theorem EnvOk.take : ∀ (Γ₁ : List Shape) (ρ : List Slot) {Γ₂ : List Shape},
    EnvOk p sig ρ (Γ₁ ++ Γ₂) → EnvOk p sig (ρ.take Γ₁.length) Γ₁
  | [], _, _, _ => .nil
  | σ :: Γ₁, ρ, Γ₂, h => by
    have h' : EnvOk p sig ρ (σ :: (Γ₁ ++ Γ₂)) := h
    cases h' with
    | cons hs hρ => exact .cons hs (EnvOk.take Γ₁ _ hρ)

theorem EnvOk.drop : ∀ (Γ₁ : List Shape) (ρ : List Slot) {Γ₂ : List Shape},
    EnvOk p sig ρ (Γ₁ ++ Γ₂) → EnvOk p sig (ρ.drop Γ₁.length) Γ₂
  | [], _, _, h => h
  | σ :: Γ₁, ρ, Γ₂, h => by
    have h' : EnvOk p sig ρ (σ :: (Γ₁ ++ Γ₂)) := h
    cases h' with
    | cons hs hρ => exact EnvOk.drop Γ₁ _ hρ

theorem ValsOk.toEnv : ∀ (vs : List Value) (Γ : List Shape), ValsOk p sig vs Γ →
    EnvOk p sig (vs.map Slot.val) Γ
  | [], _, h => by
    cases h
    exact .nil
  | v :: vs, _, h => by
    cases h with
    | cons hv hvs => exact .cons (.val hv) (ValsOk.toEnv vs _ hvs)

theorem ValsOk.get : ∀ (vs : List Value) (Γ : List Shape), ValsOk p sig vs Γ →
    ∀ (i : Nat) (σ : Shape), Γ[i]? = some σ → ∃ v, vs[i]? = some v ∧ ValOk p sig v σ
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
        exact ValsOk.get vs _ hvs i σ hi

theorem EnvOk.all_replicate {σ : Shape} : ∀ (n : Nat) (ρ : List Slot),
    EnvOk p sig ρ (List.replicate n σ) → ∀ s, s ∈ ρ → SlotOk p sig s σ
  | 0, ρ, h, s, hs => by
    have h' : EnvOk p sig ρ [] := h
    cases h'
    cases hs
  | n + 1, ρ, h, s, hs => by
    have h' : EnvOk p sig ρ (σ :: List.replicate n σ) := h
    cases h' with
    | cons h1 hρ =>
      rcases List.mem_cons.1 hs with rfl | hs'
      · exact h1
      · exact EnvOk.all_replicate n _ hρ s hs'

theorem envOk_lits : ∀ ns : List Nat,
    EnvOk p sig ((ns.map Value.lit).map Slot.val) (List.replicate ns.length .nat)
  | [] => .nil
  | n :: ns => by
    show EnvOk p sig (Slot.val (Value.lit n) :: (ns.map Value.lit).map Slot.val)
      (Shape.nat :: List.replicate ns.length .nat)
    exact .cons (.val .lit) (envOk_lits ns)

/-! ## Canonical forms, by inversion of the value judgment -/

/-- **Canonical forms at `nat`.** -/
theorem ValOk.nat_inv {v : Value} (h : ValOk p sig v .nat) : ∃ n, v = .lit n := by
  cases h with
  | lit => exact ⟨_, rfl⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- **Canonical forms at an enumeration**: a listed constructor, with no parameter
and no field. -/
theorem ValOk.enum_inv {v : Value} {I : CId} (h : ValOk p sig v (.enum I)) :
    ∃ c ls cs, v = .con c ls [] [] ∧ sig.enums I = some cs ∧ c ∈ cs := by
  cases h with
  | enum hI hc => exact ⟨_, _, _, rfl, hI, hc⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- A string literal's constructor form (E9) is the pinned `String.ofByteArray` at no level, with
no parameter and two fields. -/
theorem strExpand?_form {s : String} {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value}
    (h : p.strExpand? s = some (.con c ls ps fs)) :
    p.known.stringOfByteArray = some c ∧ ls = [] ∧ ps = [] ∧ fs.length = 2 := by
  unfold Program.strExpand? at h
  split at h
  · rename_i cs b hcs _
    simp only [Option.some.injEq, Value.con.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hcs, rfl, rfl, rfl⟩
  · cases h

/-- **A value read as a constructor** (`Program.ctorForm`) is that constructor, or a string
literal whose constructor form (E9) it is. -/
theorem ctorForm_eq_con {v : Value} {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value}
    (h : p.ctorForm v = .con c ls ps fs) :
    v = .con c ls ps fs ∨ ∃ t, v = .str t ∧ p.strExpand? t = some (.con c ls ps fs) := by
  cases v with
  | str t =>
    refine .inr ⟨t, rfl, ?_⟩
    simp only [Program.ctorForm] at h
    cases he : p.strExpand? t with
    | none => rw [he] at h; cases h
    | some e => rw [he] at h; exact congrArg some h
  | _ => exact .inl h

/-- A value read as a constructor with a parameter, or with other than two fields, is that
constructor: no string literal's constructor form (E9) has either. -/
theorem con_of_ctorForm {v : Value} {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value}
    (h : p.ctorForm v = .con c ls ps fs) (hn : ¬ (ps = [] ∧ fs.length = 2)) :
    v = .con c ls ps fs := by
  rcases ctorForm_eq_con h with h | ⟨t, -, ht⟩
  · exact h
  · obtain ⟨-, -, hps, hfs⟩ := strExpand?_form ht
    exact absurd ⟨hps, hfs⟩ hn

/-- **Canonical forms at a data entry**: read as a constructor (`Program.ctorForm`, which reads a
string literal as its constructor form), one of its constructors, with the entry's parameter
count, its levels, and fields of that constructor's shapes. -/
theorem ValOk.data_inv_all {v : Value} {d : Nat} (h : ValOk p sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (D : DataDecl) (j : Nat)
      (fl : List Shape), p.ctorForm v = .con c ls ps fs ∧ sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ps.length = D.params.length ∧ ls = D.ls ∧
      ValsOk p sig fs fl := by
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

/-- Canonical forms at a data entry (`data_inv_all`, without the levels). -/
theorem ValOk.data_inv {v : Value} {d : Nat} (h : ValOk p sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (D : DataDecl) (j : Nat)
      (fl : List Shape), p.ctorForm v = .con c ls ps fs ∧ sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ps.length = D.params.length ∧ ValsOk p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hps, -, hfs⟩ := h.data_inv_all
  exact ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hps, hfs⟩

/-- Canonical forms at a data entry, with the levels the value carries. -/
theorem ValOk.data_inv_ls {v : Value} {d : Nat} (h : ValOk p sig v (.data d)) :
    ∃ (c : CId) (ls : Levels) (ps : List Slot) (fs : List Value) (D : DataDecl) (j : Nat)
      (fl : List Shape), p.ctorForm v = .con c ls ps fs ∧ sig.datas d = some D ∧
      D.ctors[j]? = some (c, fl) ∧ ls = D.ls ∧ ValsOk p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, -, hls, hfs⟩ := h.data_inv_all
  exact ⟨c, ls, ps, fs, D, j, fl, hv, hD, hc, hls, hfs⟩

/-- A value of an intersection has both shapes. -/
theorem ValOk.inter_inv {v : Value} {a b : Shape} (h : ValOk p sig v (.inter a b)) :
    ValOk p sig v a ∧ ValOk p sig v b := by
  cases h with
  | inter ha hb => exact ⟨ha, hb⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- Canonical forms below a bound: a literal below it. -/
theorem ValOk.natLt_inv {v : Value} {b : Nat} (h : ValOk p sig v (.natLt b)) :
    ∃ n, v = .lit n ∧ n < b := by
  cases h with
  | natLt hn => exact ⟨_, rfl, hn⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- No value has an array shape: this judgment has no rule for arrays. -/
theorem ValOk.not_arr {v : Value} {e : Shape} {n : Option Nat} : ¬ ValOk p sig v (.arr e n) := by
  intro h
  cases h with
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- Canonical forms at a word: the tower F6w reads, and a value of the width's entry. -/
theorem ValOk.word_inv {v : Value} {w : Width} (h : ValOk p sig v (.word w)) :
    ∃ n d, p.asWord? w v = some n ∧ sig.words w = some d ∧ ValOk p sig v (.data d) := by
  cases h with
  | word ha hw hd => exact ⟨_, _, ha, hw, hd⟩
  | pap h ls args σs done rest τ σ hh hσs hargs hrest hσ =>
    cases rest with
    | nil => exact absurd rfl hrest
    | cons a r => simp [arrows] at hσ

/-- F2 and F5 at a data entry. -/
theorem selectRule_data (hsig : SigOk p sig) {d : Nat} {D : DataDecl} {v : Value}
    (hD : sig.datas d = some D) (hv : ValOk p sig v (.data d)) :
    ∃ j fs fl, p.selectRule D.ind D.params.length v = some (j, fs) ∧
      (D.ctors.map fun e => e.2)[j]? = some fl ∧ EnvOk p sig fs fl := by
  obtain ⟨c, ls, ps, fs, D', j, fl, hcf, hD', hc, hps, hfs⟩ := hv.data_inv
  rw [hD] at hD'
  cases hD'
  obtain ⟨s, lv, ty, hdecl, -, -⟩ := hsig.datas _ _ hD j c fl hc
  refine ⟨j, fs.map Slot.val, fl, ?_, ?_, ValsOk.toEnv _ _ hfs⟩
  · rw [← Program.selectRule_ctorForm, hcf]
    simp [Program.selectRule, hdecl, hps]
  · simp [hc]

/-- **F2 and F5 select a rule** on a value of the scrutinised shape, and the fields
they hand on have the constructor's field shapes. -/
theorem selectRule_ok (hsig : SigOk p sig) {σ : Shape} {ind : CId} {np : Nat}
    {flds : List (List Shape)} {v : Value} (hs : ScrutOk p sig σ ind np flds)
    (hv : ValOk p sig v σ) :
    ∃ j fs fl, p.selectRule ind np v = some (j, fs) ∧ flds[j]? = some fl ∧
      EnvOk p sig fs fl := by
  cases hs with
  | @data d D hD => exact selectRule_data hsig hD hv
  | @word w d D hw hD =>
    obtain ⟨n, d', -, hw', hvd⟩ := hv.word_inv
    rw [hw] at hw'
    cases hw'
    exact selectRule_data hsig hD hvd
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
theorem HeadOk.arity (hsig : SigOk p sig) {h : Head} {ls : Levels} {σs : List Shape}
    {τ : Shape} (hh : HeadOk p sig h ls σs τ) : p.headArity h = σs.length := by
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

/-! ## F6w on words -/

theorem asWord_lt {w : Width} {v : Value} {n : Nat} (h : p.asWord? w v = some n) :
    n < w.size := by
  unfold Program.asWord? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at h
      subst h
      exact hc.2
    · cases h
  · cases h

theorem ValsOk.one_inv {vs : List Value} {σ : Shape} (h : ValsOk p sig vs [σ]) :
    ∃ a, vs = [a] ∧ ValOk p sig a σ := by
  cases h with
  | cons ha hvs =>
    cases hvs
    exact ⟨_, rfl, ha⟩

theorem ValsOk.two_inv {vs : List Value} {σ₁ σ₂ : Shape} (h : ValsOk p sig vs [σ₁, σ₂]) :
    ∃ a b, vs = [a, b] ∧ ValOk p sig a σ₁ ∧ ValOk p sig b σ₂ := by
  cases h with
  | cons ha hvs =>
    cases hvs with
    | cons hb hnil =>
      cases hnil
      exact ⟨_, _, rfl, ha, hb⟩

/-- **F6w's result on words of the fragment**: on forced operands of the operation's
shapes it returns a value of the result shape. The operations reduce modulo the size or
are bounded by their operands, so a result tower is in range (`SigOk.words`). -/
theorem wordValue_ok (hsig : SigOk p sig) {w : Width} {op : WordOp} {σs : List Shape}
    {τ : Shape} (h : wordArgs w op = some (σs, τ)) (hτ : wordResOk sig τ = true)
    {vs : List Value} (hvs : ValsOk p sig vs σs) :
    ∃ v, p.wordValue w op vs = .ok v ∧ ValOk p sig v τ := by
  have hS : 0 < w.size := w.size_pos
  have hres : ∀ (w' : Width) (n : Nat), n < w'.size → wordResOk sig (.word w') = true →
      ∃ v, p.wordResult (.word w' n) = .ok v ∧ ValOk p sig v (.word w') := by
    intro w' n hn hs
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨v, hmk, has, hvd⟩ := hsig.words w' d hd n hn
    exact ⟨v, by simp [Program.wordResult, hmk, IxCC.Sem.Result.ofOption], .word has hd hvd⟩
  -- two word operands, a word result `f x y`
  have hbin : ∀ (f : Nat → Nat → Nat), (∀ x y, x < w.size → y < w.size → f x y < w.size) →
      σs = [.word w, .word w] → τ = .word w → op.arity = 2 →
      (∀ x y, op.eval w x y = .word w (f x y)) →
      ∃ v, p.wordValue w op vs = .ok v ∧ ValOk p sig v τ := by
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
      ∃ v, p.wordValue w op vs = .ok v ∧ ValOk p sig v τ := by
    intro w' f hf hσ hτ' har hno he
    subst hσ
    subst hτ'
    obtain ⟨a, rfl, ha⟩ := hvs.one_inv
    obtain ⟨x, -, hax, -, -⟩ := ha.word_inv
    have hw : p.wordValue w op [a] = p.wordResult (op.eval w x 0) := by
      cases op <;> first | exact absurd rfl hno | simp [Program.wordValue, har, hax]
    rw [hw, he]
    exact hres w' _ (hf x (asWord_lt hax)) hτ
  cases op <;> simp only [wordArgs, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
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

/-- Forcing slots of shape `nat` times out or returns literals. -/
theorem forceAll_nat {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOk p sig s σ → ResOk p sig σ (force p k s)) :
    ∀ ss : List Slot, (∀ s, s ∈ ss → SlotOk p sig s .nat) →
      forceAll p k ss = .timeout ∨
        ∃ ns : List Nat, forceAll p k ss = .ok (ns.map Value.lit) ∧ ns.length = ss.length
  | [], _ => .inr ⟨[], forceAll_nil p k, rfl⟩
  | s :: ss, h => by
    rw [forceAll_cons]
    rcases hslot s .nat (h s (List.mem_cons.2 (.inl rfl))) with hs | ⟨v, hs, hv⟩
    · rw [hs]
      exact .inl rfl
    · obtain ⟨n, rfl⟩ := hv.nat_inv
      rw [hs]
      rcases forceAll_nat hslot ss (fun s' hs' => h s' (List.mem_cons.2 (.inr hs'))) with
        ht | ⟨ns, hns, hnl⟩
      · rw [ht]
        exact .inl rfl
      · rw [hns]
        exact .inr ⟨n :: ns, rfl, by simp [hnl]⟩

/-- Forcing slots times out or returns values of their shapes. -/
theorem forceAll_ok {k : Nat}
    (hslot : ∀ (s : Slot) (σ : Shape), SlotOk p sig s σ → ResOk p sig σ (force p k s)) :
    ∀ (ss : List Slot) (Γ : List Shape), EnvOk p sig ss Γ →
      forceAll p k ss = .timeout ∨ ∃ vs, forceAll p k ss = .ok vs ∧ ValsOk p sig vs Γ
  | [], _, h => by
    cases h
    exact .inr ⟨[], forceAll_nil p k, .nil⟩
  | s :: ss, _, h => by
    cases h with
    | cons hs hss =>
      rw [forceAll_cons]
      rcases hslot s _ hs with h1 | ⟨v, h1, hv⟩
      · rw [h1]
        exact .inl rfl
      · rw [h1]
        rcases forceAll_ok hslot ss _ hss with ht | ⟨vs, hvs, hok⟩
        · rw [ht]
          exact .inl rfl
        · rw [hvs]
          exact .inr ⟨v :: vs, rfl, .cons hv hok⟩

/-- A value of shape `σ₁ → … → σₙ → τ` applied to slots of those shapes. -/
theorem applyAll_ok {k : Nat}
    (happ : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOk p sig f (.fn σ τ) → SlotOk p sig s σ →
      ResOk p sig τ (apply p k f s)) {τ : Shape} :
    ∀ (ss : List Slot) (Γ : List Shape) (f : Value), EnvOk p sig ss Γ →
      ValOk p sig f (arrows Γ τ) → ResOk p sig τ (applyAll p k f ss)
  | [], _, f, h, hf => by
    cases h
    rw [applyAll_nil]
    exact .inr ⟨f, rfl, hf⟩
  | s :: ss, _, f, h, hf => by
    cases h with
    | cons hs hss =>
      rw [applyAll_cons]
      rcases happ f s _ _ hf hs with ha | ⟨v, ha, hv⟩
      · rw [ha]
        exact .inl rfl
      · rw [ha]
        exact applyAll_ok happ ss _ v hss hv

/-! ## Soundness -/

/-- **Shape soundness at clock `k`.** -/
structure AllOk (p : Program) (sig : Sig) (k : Nat) : Prop where
  term : ∀ (ls : Levels) (ρ : Env) (Γ : List Shape) (t : Term) (σ : Shape),
    HasShape sig ls Γ t σ → EnvOk p sig ρ Γ → ResOk p sig σ (eval p k ls ρ t)
  const : ∀ (ls : Levels) (c : CId) (σ : Shape), sig.inst c ls σ →
    ResOk p sig σ (evalConst p k ls c)
  app : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOk p sig f (.fn σ τ) → SlotOk p sig s σ →
    ResOk p sig τ (apply p k f s)
  slot : ∀ (s : Slot) (σ : Shape), SlotOk p sig s σ → ResOk p sig σ (force p k s)

/-- **Shape soundness (M1)**: on a program that agrees with the signature, at every
clock, a shaped term in a shaped environment, δ of an instance, application of a
function-shaped value to a slot of its domain, and a force of a shaped slot each time
out or return a value of the shape. By strong induction on the clock; firing a
saturated special head is by cases on `HeadOk`, the charged ones (F2, F5) one clock
down. -/
theorem allOk (hsig : SigOk p sig) : ∀ k, AllOk p sig k := by
  intro k
  refine Nat.strongRecOn k fun k ih => ?_
  -- E1's force and a forced thunk
  have hslot : ∀ (s : Slot) (σ : Shape), SlotOk p sig s σ → ResOk p sig σ (force p k s) := by
    intro s σ hs
    cases hs with
    | val hv =>
      rw [force_val]
      exact .inr ⟨_, rfl, hv⟩
    | name hρ ht =>
      rw [force_name]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact (ih k (Nat.lt_succ_self k)).term _ _ _ _ _ ht hρ
  -- F1, F2, F5, F6: a saturated special head
  have hfire : ∀ (h : Head) (ls : Levels) (σs : List Shape) (τ : Shape) (slots : List Slot),
      HeadOk p sig h ls σs τ → EnvOk p sig slots σs → ResOk p sig τ (fire p k h ls slots) := by
    intro h ls σs τ slots hh hslots
    cases hh with
    | prim op ls hp =>
      rw [fire_prim]
      have hall := EnvOk.all_replicate _ _ hslots
      have hlen : slots.length = op.arity := by
        rw [EnvOk.length _ _ hslots, List.length_replicate]
      rcases forceAll_nat hslot slots hall with hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
      · rw [hns]
        obtain ⟨a, b, he⟩ := evalLits_of_length (op := op) (ns := ns) (by rw [hnl, hlen])
        obtain ⟨n, hn⟩ := eval2_nat hp a b
        refine .inr ⟨.lit n, ?_, .lit⟩
        show primValue p op (ns.map Value.lit) = .ok (.lit n)
        simp only [primValue, litArgs_map_lit, he, hn]
    | pred op ls B t f cs hp ht hf hB htm hfm =>
      rw [fire_prim]
      have hall := EnvOk.all_replicate _ _ hslots
      have hlen : slots.length = op.arity := by
        rw [EnvOk.length _ _ hslots, List.length_replicate]
      rcases forceAll_nat hslot slots hall with hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
      · rw [hns]
        obtain ⟨a, b, he⟩ := evalLits_of_length (op := op) (ns := ns) (by rw [hnl, hlen])
        obtain ⟨r, hr⟩ := eval2_bool hp a b
        have hpv : primValue p op (ns.map Value.lit) = p.boolValue r := by
          simp only [primValue, litArgs_map_lit, he, hr]
        show ResOk p sig (.enum B) (primValue p op (ns.map Value.lit))
        rw [hpv]
        cases r with
        | true =>
          refine .inr ⟨.con t [] [] [], ?_, .enum hB htm⟩
          simp [Program.boolValue, ht]
        | false =>
          refine .inr ⟨.con f [] [] [], ?_, .enum hB hfm⟩
          simp [Program.boolValue, hf]
    | succ c ls s lv ind cidx ty hdecl hz hs =>
      rw [fire_ctor, hdecl]
      show ResOk p sig .nat ((forceAll p k slots).bind (ctorResult p c ls []))
      have hslots' : EnvOk p sig slots (List.replicate 1 .nat) := hslots
      have hall := EnvOk.all_replicate _ _ hslots'
      have hlen : slots.length = 1 := EnvOk.length _ _ hslots
      rcases forceAll_nat hslot slots hall with hto | ⟨ns, hns, hnl⟩
      · rw [hto]
        exact .inl rfl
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
            refine .inr ⟨.lit (n + 1), ?_, .lit⟩
            show ctorResult p c ls [] [Value.lit n] = .ok (.lit (n + 1))
            simp [ctorResult, hz, hs]
    | ctor c ls d D j ps fl hD hc hps hls =>
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.datas _ _ hD j c fl hc
      rw [fire_ctor, hdecl, ← hps]
      show ResOk p sig (.data d) ((forceAll p k (slots.drop ps.length)).bind
        (ctorResult p c ls (slots.take ps.length)))
      have hfl := EnvOk.drop _ _ hslots
      have hpl : (slots.take ps.length).length = D.params.length :=
        (EnvOk.length _ _ (EnvOk.take _ _ hslots)).trans hps
      rcases forceAll_ok hslot _ _ hfl with hto | ⟨vs, hvs, hok⟩
      · rw [hto]
        exact .inl rfl
      · rw [hvs]
        refine .inr ⟨.con c ls (slots.take ps.length) vs, ?_, .data hD hc hpl hok hls⟩
        show ctorResult p c ls (slots.take ps.length) vs = _
        simp [ctorResult, hz, hs]
    | ctorWord c ls d D j ps fl w hD hc hps hls hw =>
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.datas _ _ hD j c fl hc
      rw [fire_ctor, hdecl, ← hps]
      show ResOk p sig (.word w) ((forceAll p k (slots.drop ps.length)).bind
        (ctorResult p c ls (slots.take ps.length)))
      have hfl := EnvOk.drop _ _ hslots
      have hpl : (slots.take ps.length).length = D.params.length :=
        (EnvOk.length _ _ (EnvOk.take _ _ hslots)).trans hps
      rcases forceAll_ok hslot _ _ hfl with hto | ⟨vs, hvs, hok⟩
      · rw [hto]
        exact .inl rfl
      · rw [hvs]
        have hvd : ValOk p sig (.con c ls (slots.take ps.length) vs) (.data d) :=
          .data hD hc hpl hok hls
        obtain ⟨n, hn⟩ := hsig.wordsRange w d _ hw hvd
        refine .inr ⟨.con c ls (slots.take ps.length) vs, ?_, .word hn hw hvd⟩
        show ctorResult p c ls (slots.take ps.length) vs = _
        simp [ctorResult, hz, hs]
    | ctorAny c ls s lv ind cidx np nf ty σs hdecl hz hs hlen =>
      rw [fire_ctor, hdecl]
      show ResOk p sig .any ((forceAll p k (slots.drop np)).bind (ctorResult p c ls (slots.take np)))
      have h2 : EnvOk p sig slots (σs.take np ++ σs.drop np) := by
        rw [List.take_append_drop]
        exact hslots
      have hd := EnvOk.drop (σs.take np) slots h2
      have htl : (σs.take np).length = np := by
        rw [List.length_take, hlen]
        omega
      rw [htl] at hd
      rcases forceAll_ok hslot _ _ hd with hto | ⟨vs, hvs, -⟩
      · rw [hto]
        exact .inl rfl
      · rw [hvs]
        refine .inr ⟨.con c ls (slots.take np) vs, ?_, .any⟩
        show ctorResult p c ls (slots.take np) vs = _
        simp [ctorResult, hz, hs]
    | cases c r ls ps σ ind flds τ s kk lv nmot rules ty hres hdecl hkind hscrut =>
      rw [fire_cases_ord p k ls c r slots hres hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have hmajor : SlotOk p sig (slots.getD (ps.length + 1) default) σ := by
          refine EnvOk.getD hslots ?_
          rw [getElem?_append_add]
          rfl
        rcases A.slot _ _ hmajor with hm | ⟨v, hm, hv⟩
        · rw [hm]
          exact .inl rfl
        · rw [hm]
          obtain ⟨j, fs, fl, hsel, hfl, hfs⟩ := selectRule_ok hsig hscrut hv
          show ResOk p sig τ ((Result.ofOption (p.selectRule ind ps.length v)).bind _)
          rw [hsel]
          show ResOk p sig τ ((force p k (slots.getD (ps.length + 1 + 1 + j) default)).bind
            fun minor => applyAll p k minor fs)
          have hminor : SlotOk p sig (slots.getD (ps.length + 1 + 1 + j) default)
              (arrows fl τ) := by
            refine EnvOk.getD hslots ?_
            have e : ps.length + 1 + 1 + j = ps.length + (2 + j) := by omega
            rw [e, getElem?_append_add, getElem?_two_add, List.getElem?_map, hfl]
            rfl
          rcases A.slot _ _ hminor with hmn | ⟨mv, hmn, hmv⟩
          · rw [hmn]
            exact .inl rfl
          · rw [hmn]
            exact applyAll_ok A.app fs fl mv hfs hmv
    | casesSub c r ls ps idx maj τ s kk lv nmot ind rules ty w srcs hres hdecl hkind hlt =>
      rw [fire_cases_sub p k ls c r slots hres hdecl hkind]
      cases k with
      | zero => exact .inl rfl
      | succ k =>
        have A := ih k (Nat.lt_succ_self k)
        simp only [later_succ]
        have hD : EnvOk p sig (slots.drop (ps.length + 1))
            (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ]) := by
          have h1 : EnvOk p sig slots
              ((ps ++ [Shape.irr]) ++ (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ])) := by
            rw [List.append_assoc]
            exact hslots
          have e : ps.length + 1 = (ps ++ [Shape.irr]).length := by
            rw [List.length_append]
            rfl
          rw [e]
          exact EnvOk.drop _ _ h1
        have hminor : SlotOk p sig (slots.getD (ps.length + 1 + idx.length + 1 + 0) default)
            (arrows (srcs.map (srcShape idx)) τ) := by
          refine EnvOk.getD hslots ?_
          have e : ps.length + 1 + idx.length + 1 + 0 = ps.length + (1 + (idx.length + 1)) := by
            omega
          rw [e, getElem?_append_add, Nat.add_comm 1, List.getElem?_cons_succ,
            getElem?_append_add]
          rfl
        rcases A.slot _ _ hminor with hmn | ⟨mv, hmn, hmv⟩
        · rw [hmn]
          exact .inl rfl
        · rw [hmn]
          exact applyAll_ok A.app _ _ mv (envOk_fields_lt (ls := ls) hD srcs hlt) hmv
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
        have hmajor : SlotOk p sig (slots.getD (ps.length + 1 + ms.length) default) σ := by
          refine EnvOk.getD hslots ?_
          rw [e1]
          simp
        rcases A.slot _ _ hmajor with hm | ⟨v, hm, hv⟩
        · rw [hm]
          exact .inl rfl
        · rw [hm]
          obtain ⟨j, fs, fl, hsel, hfl, hfs⟩ := selectRule_ok hsig hscrut hv
          obtain ⟨rule, body, hrule, hpeel, hbody⟩ := hrules j fl hfl
          have hpre : EnvOk p sig (slots.take (ps.length + 1 + ms.length)) (ps ++ Shape.irr :: ms) := by
            rw [e1]
            exact EnvOk.take _ _ hslots
          have hall := EnvOk.append _ _ hpre hfs
          have hlen : (slots.take (ps.length + 1 + ms.length) ++ fs).length =
              (ps ++ Shape.irr :: ms).length + fl.length := by
            rw [EnvOk.length _ _ hall, List.length_append]
          have henv := EnvOk.reverse _ _ hall
          have e2 : ((ps ++ Shape.irr :: ms) ++ fl).reverse =
              fl.reverse ++ (ps ++ Shape.irr :: ms).reverse := List.reverse_append
          rw [e2] at henv
          show ResOk p sig τ ((Result.ofOption (p.selectRule ind ps.length v)).bind _)
          rw [hsel]
          show ResOk p sig τ
            (match rules[j]? with
            | some rule =>
              match peelLams (slots.take (ps.length + 1 + ms.length) ++ fs).length rule.rhs with
              | some body => eval p k ls (slots.take (ps.length + 1 + ms.length) ++ fs).reverse body
              | none => .stuck
            | none => .stuck)
          rw [hrule]
          show ResOk p sig τ
            (match peelLams (slots.take (ps.length + 1 + ms.length) ++ fs).length rule.rhs with
            | some body => eval p k ls (slots.take (ps.length + 1 + ms.length) ++ fs).reverse body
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
        have hP : EnvOk p sig (slots.take (np + nmot + nmin)) pre := by
          rw [← hpre]
          exact EnvOk.take _ _ hslots
        have hD : EnvOk p sig (slots.drop (np + nmot + nmin)) (idx ++ [maj]) := by
          rw [← hpre]
          exact EnvOk.drop _ _ hslots
        have hI : EnvOk p sig ((slots.drop (np + nmot + nmin)).take idx.length) idx :=
          EnvOk.take _ _ hD
        have hall := EnvOk.append _ _ hP (envOk_fields (ls := ls) hI srcs)
        have hlen : (slots.take (np + nmot + nmin) ++
            srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).length =
            pre.length + srcs.length := by
          rw [EnvOk.length _ _ hall, List.length_append, List.length_map]
        have henv := EnvOk.reverse _ _ hall
        have e2 : (pre ++ srcs.map (srcShape idx)).reverse =
            (srcs.map (srcShape idx)).reverse ++ pre.reverse := List.reverse_append
        rw [e2] at henv
        rw [hrule]
        show ResOk p sig τ
          (match peelLams (slots.take (np + nmot + nmin) ++
              srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).length
              rule.rhs with
          | some body => eval p k ls (slots.take (np + nmot + nmin) ++
              srcs.map (fieldSlot ls ((slots.drop (np + nmot + nmin)).take idx.length))).reverse body
          | none => .stuck)
        rw [hlen, hpeel]
        exact A.term ls _ _ body τ hbody henv
    | word w op ls σs τ hw hτ =>
      have hndw : (w == .w64 && op.isDivWide) = false := by
        cases w <;> cases op <;> simp [wordArgs, WordOp.isDivWide] at hw ⊢
      rw [fire_word, show Program.wordForceSlots w op slots = some slots by
        simp [Program.wordForceSlots, hndw]]
      dsimp only
      rcases forceAll_ok hslot slots σs hslots with hto | ⟨vs, hvs, hok⟩
      · rw [hto]
        exact .inl rfl
      · rw [hvs]
        show ResOk p sig τ (p.wordValue w op vs)
        obtain ⟨v, hv, hvo⟩ := wordValue_ok hsig hw hτ hok
        exact .inr ⟨v, hv, hvo⟩
  -- E8 (δ)
  have hconst : ∀ (ls : Levels) (c : CId) (σ : Shape), sig.inst c ls σ →
      ResOk p sig σ (evalConst p k ls c) := by
    intro ls c σ hc
    cases hsig.inst c ls σ hc with
    | body hu ht =>
      rw [evalConst_unfolds hu]
      cases k with
      | zero => exact .inl rfl
      | succ k => exact (ih k (Nat.lt_succ_self k)).term _ _ _ _ _ ht .nil
    | @head h σs τ hof hh =>
      rw [evalConst_head hof, headValue_eq, hh.arity hsig]
      cases σs with
      | nil => exact hfire h ls [] τ [] hh .nil
      | cons a rest =>
        exact .inr ⟨_, rfl, .pap h ls [] (a :: rest) [] (a :: rest) τ _ hh rfl .nil
          (by simp) rfl⟩
    | zero hres hdecl hz =>
      rw [evalConst_eq, hres, hdecl]
      show ResOk p sig .nat (headValue p k ls (.ctor c))
      rw [headValue_eq, headArity_ctor p hdecl]
      show ResOk p sig .nat (fire p k (.ctor c) ls [])
      rw [fire_ctor, hdecl]
      show ResOk p sig .nat ((forceAll p k []).bind (ctorResult p c ls []))
      rw [forceAll_nil]
      refine .inr ⟨.lit 0, ?_, .lit⟩
      show ctorResult p c ls [] [] = .ok (.lit 0)
      simp [ctorResult, hz]
    | @enumCtor I cs hres hI hc' =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
      obtain ⟨s, lv, ty, hdecl, hz, hs⟩ := hsig.enums _ _ hI i c hi
      rw [evalConst_eq, hres, hdecl]
      show ResOk p sig (.enum I) (headValue p k ls (.ctor c))
      rw [headValue_eq, headArity_ctor p hdecl]
      show ResOk p sig (.enum I) (fire p k (.ctor c) ls [])
      rw [fire_ctor, hdecl]
      show ResOk p sig (.enum I) ((forceAll p k []).bind (ctorResult p c ls []))
      rw [forceAll_nil]
      refine .inr ⟨.con c ls [] [], ?_, .enum hI hc'⟩
      show ctorResult p c ls [] [] = .ok (.con c ls [] [])
      simp [ctorResult, hz, hs]
  -- A1, A2
  have happ : ∀ (f : Value) (s : Slot) (σ τ : Shape), ValOk p sig f (.fn σ τ) → SlotOk p sig s σ →
      ResOk p sig τ (apply p k f s) := by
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
        have hargs' : EnvOk p sig (args ++ [s]) (done ++ [σ]) :=
          EnvOk.append _ _ hargs (.cons hs .nil)
        have hL := EnvOk.length _ _ hargs'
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
          refine .inr ⟨_, rfl, .pap h ls' (args ++ [s]) _ (done ++ [σ]) (σ₂ :: rest'') τ' _ hh ?_
            hargs' (by simp) rfl⟩
          simp
  -- E1 to E7, on the term judgment
  have hterm : ∀ (ls : Levels) (ρ : Env) (Γ : List Shape) (t : Term) (σ : Shape),
      HasShape sig ls Γ t σ → EnvOk p sig ρ Γ → ResOk p sig σ (eval p k ls ρ t) := by
    intro ls ρ Γ t σ ht
    induction ht generalizing ρ with
    | var hi =>
      intro hρ
      obtain ⟨s, hs, hok⟩ := EnvOk.get ρ _ hρ _ _ hi
      rw [eval_var_of p k ls ρ hs]
      exact hslot s _ hok
    | natLit =>
      intro _
      rw [eval_natLit]
      exact .inr ⟨_, rfl, .lit⟩
    | strLit _ =>
      intro _
      rw [eval_strLit]
      exact .inr ⟨_, rfl, .any⟩
    | strData hd =>
      intro _
      rw [eval_strLit]
      obtain ⟨e, hE, he⟩ := hsig.strs _ hd _
      exact .inr ⟨_, rfl, .str hE he⟩
    | natLitLt hlt =>
      intro _
      rw [eval_natLit]
      exact .inr ⟨_, rfl, .natLt hlt⟩
    | natLtNat _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · obtain ⟨n, rfl, -⟩ := hv.natLt_inv
        exact .inr ⟨_, h1, .lit⟩
    | natLtLe _ hle ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · obtain ⟨n, rfl, hn⟩ := hv.natLt_inv
        exact .inr ⟨_, h1, .natLt (Nat.lt_of_lt_of_le hn hle)⟩
    | sort =>
      intro _
      rw [eval_sort]
      exact .inr ⟨_, rfl, .irr⟩
    | pi =>
      intro _
      rw [eval_pi]
      exact .inr ⟨_, rfl, .irr⟩
    | const hc =>
      intro _
      rw [eval_const]
      exact hconst _ _ _ hc
    | lam hb hbody _ =>
      intro hρ
      rw [eval_lam]
      exact .inr ⟨_, rfl, .clo hb hρ hbody⟩
    | @app Γ f a m r σ τ hr hf ha ihf iha =>
      intro hρ
      rw [eval_app, hr]
      rcases ihf ρ hρ with hfv | ⟨fv, hfv, hfok⟩
      · rw [hfv]
        exact .inl rfl
      · rw [hfv]
        cases m with
        | strict =>
          show ResOk p sig τ ((eval p k ls ρ a).bind fun x => apply p k fv (.val x))
          rcases iha ρ hρ with hav | ⟨av, hav, haok⟩
          · rw [hav]
            exact .inl rfl
          · rw [hav]
            exact happ fv (.val av) _ _ hfok (.val haok)
        | byName =>
          show ResOk p sig τ (apply p k fv (.name a ρ ls))
          exact happ fv (.name a ρ ls) _ _ hfok (.name hρ ha)
    | @appIrr Γ f a m r τ hr hf ihf =>
      intro hρ
      rw [eval_app, hr]
      rcases ihf ρ hρ with hfv | ⟨fv, hfv, hfok⟩
      · rw [hfv]
        exact .inl rfl
      · rw [hfv]
        show ResOk p sig τ (apply p k fv (.val (.irr (some a) ρ ls)))
        exact happ fv _ _ _ hfok (.val .irr)
    | @letE Γ nonDep lm r ty v body σ τ hr hv hbody ihv ihb =>
      intro hρ
      rw [eval_letE, hr]
      show ResOk p sig τ ((eval p k ls ρ v).bind fun x => eval p k ls (.val x :: ρ) body)
      rcases ihv ρ hρ with h1 | ⟨x, h1, hx⟩
      · rw [h1]
        exact .inl rfl
      · rw [h1]
        exact ihb _ (.cons (.val hx) hρ)
    | @letIrr Γ nonDep lm r ty v body τ hr hbody ihb =>
      intro hρ
      rw [eval_letE, hr]
      show ResOk p sig τ (eval p k ls (.val (.irr (some v) ρ ls) :: ρ) body)
      exact ihb _ (.cons (.val .irr) hρ)
    | @proj Γ s i e d D c fl σ he hD hst hind hctors hi ihe =>
      intro hρ
      rw [eval_proj]
      rcases ihe ρ hρ with h1 | ⟨v, h1, hv⟩
      · rw [h1]
        exact .inl rfl
      · rw [h1]
        show ResOk p sig σ (p.projectField s i v)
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
          obtain ⟨v', hv', hvok⟩ := ValsOk.get _ _ hfs i σ hi
          refine .inr ⟨v', ?_, hvok⟩
          simp [Program.projectField, hdecl, hv', Result.ofOption]
    | inter _ _ iha ihb =>
      intro hρ
      rcases iha ρ hρ with h1 | ⟨v, h1, hv1⟩
      · exact .inl h1
      · rcases ihb ρ hρ with h2 | ⟨v', h2, hv2⟩
        · exact .inl h2
        · rw [h1] at h2
          cases h2
          exact .inr ⟨v, h1, .inter hv1 hv2⟩
    | interL _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr ⟨v, h1, hv.inter_inv.1⟩
    | interR _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · exact .inr ⟨v, h1, hv.inter_inv.2⟩
    | lamAny =>
      intro _
      rw [eval_lam]
      exact .inr ⟨_, rfl, .any⟩
    | toAny _ ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, _⟩
      · exact .inl h1
      · exact .inr ⟨v, h1, .any⟩
    | wordData _ hw ih =>
      intro hρ
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · exact .inl h1
      · obtain ⟨n, d', -, hw', hvd⟩ := hv.word_inv
        rw [hw] at hw'
        cases hw'
        exact .inr ⟨v, h1, hvd⟩
    | projArr _ _ ih =>
      intro hρ
      rw [eval_proj]
      rcases ih ρ hρ with h1 | ⟨v, h1, hv⟩
      · rw [h1]
        exact .inl rfl
      · exact absurd hv ValOk.not_arr
  exact ⟨hterm, hconst, happ, hslot⟩

/-- **A shaped root on shaped argument values times out or returns a value of its
result shape**: SrcEval's `run` is never stuck and never traps on it. No view, and
no restriction of the arguments to `Nat`. -/
theorem run_ok_vals (hsig : SigOk p sig) {root : CId} (xs : List Value) (Γ : List Shape)
    {ρ : Shape} (hxs : ValsOk p sig xs Γ) (hroot : sig.inst root [] (arrows Γ ρ)) (k : Nat) :
    ResOk p sig ρ (run p k root xs) := by
  have hall := allOk hsig k
  rw [run_eq]
  rcases hall.const [] root _ hroot with hc | ⟨f, hc, hf⟩
  · rw [hc]
    exact .inl rfl
  · rw [hc]
    exact applyAll_ok hall.app _ _ f (ValsOk.toEnv _ _ hxs) hf

/-- **A shaped root on `Nat` arguments times out or returns a value of its result
shape.** -/
theorem run_ok (hsig : SigOk p sig) {root : CId} (ns : List Nat) {ρ : Shape}
    (hroot : sig.inst root [] (arrows (List.replicate ns.length .nat) ρ)) (k : Nat) :
    ResOk p sig ρ (run p k root (ns.map Value.lit)) := by
  have hall := allOk hsig k
  rw [run_eq]
  rcases hall.const [] root _ hroot with hc | ⟨f, hc, hf⟩
  · rw [hc]
    exact .inl rfl
  · rw [hc]
    exact applyAll_ok hall.app _ _ f (envOk_lits ns) hf

/-! ## The discharge -/

/-- The erasure of an enumeration value whose constructor has no universe parameter
does not depend on the levels the value carries. -/
theorem eraseVal_enum_levels (I : IxCC.Lam.Erase.Input) {c : CId} (h : I.lvls c = 0)
    (ls : Levels) :
    IxCC.Lam.Erase.eraseVal I (.con c ls [] []) = IxCC.Lam.Erase.eraseVal I (.con c [] [] []) := by
  have hq : ∀ prof : Profile, Profile.normalize prof 0 = [] := fun _ => rfl
  simp only [IxCC.Lam.Erase.eraseVal_eq_con, h, hq]

/-- The view at a root read back as `Nat` (or not read back) accepts every value of
shape `nat`. -/
theorem view_nat_ok {f : Recheck.Front} {r : Nat}
    (hty : f.tys r = none ∨ f.tys r = some ({}, .nat)) (v : Value)
    (hv : ValOk f.src sig v .nat) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨n, rfl⟩ := hv.nat_inv
  exact view_lit_ne_none hty _ n

/-- The view accepts every value of an enumeration's shape if it accepts each listed
constructor, and none has a universe parameter. Both are decisions on the checker's
data: the view is a function, and there are finitely many constructors. -/
theorem view_enum_ok {f : Recheck.Front} {r : Nat} {B : CId} {cs : List CId}
    (hB : sig.enums B = some cs)
    (hcs : ∀ c, c ∈ cs → (IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c = 0 ∧
      f.view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c [] [] []) :
          Lang.Val CheckedProgram)) ≠ none)
    (v : Value) (hv : ValOk f.src sig v (.enum B)) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨c, ls, cs', rfl, hB', hc⟩ := hv.enum_inv
  rw [hB] at hB'
  cases hB'
  obtain ⟨hl, hne⟩ := hcs c hc
  have e : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c ls [] []) :
        Lang.Val CheckedProgram) =
      Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c [] [] []) :
          Lang.Val CheckedProgram) := by
    show (IxCC.Lam.Erase.eraseVal _ (Value.con c ls [] [])).bind IxCC.Lam.Erase.Proof.obsV =
      (IxCC.Lam.Erase.eraseVal _ (Value.con c [] [] [])).bind IxCC.Lam.Erase.Proof.obsV
    rw [eraseVal_enum_levels _ hl]
  rw [e]
  exact hne

/-- **M1: `NeverWrong` for a shaped first-order root.** If the checked source agrees
with the signature, root `r` has an instance `Nat → … → Nat → ρ` at no levels with as
many arguments as the input, and the root's view reads back every value of shape `ρ`,
then the viewed source goes wrong at no clock: `Front.GoesWrong` is false of the
input. -/
theorem neverWrong_of_shape {f : Recheck.Front} (hsig : SigOk f.src sig) {r : Nat}
    {addr : Ixon.Address} {c : CId} (hroot : f.src.roots[r]? = some (addr, c)) (ns : List Nat)
    {ρ : Shape} (hc : sig.inst c [] (arrows (List.replicate ns.length .nat) ρ))
    (hview : ∀ v, ValOk f.src sig v ρ → f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none) :
    NeverWrong f.source (r, ns) := by
  rw [neverWrong_iff]
  intro k
  have e : Lang.run f.source.prog (r, ns) k =
      IxCC.Lam.Erase.Proof.srcRun ⟨f.src, f.checked⟩ (r, ns) k := rfl
  unfold IxCC.Lam.Erase.Proof.srcRun at e
  simp only [hroot] at e
  rcases run_ok hsig ns hc k with hr | ⟨v, hr, hv⟩
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      exact hw
    · intro v hv
      rw [e] at hv
      cases hv
  · rw [hr] at e
    constructor
    · rw [e]
      intro hw
      exact hw
    · intro v' hv'
      rw [e] at hv'
      cases hv'
      exact hview v hv

/-- **M1 at the object**: `Recheck.sound` for a shaped first-order root, with no
"source goes wrong" case. -/
theorem recheck_sound_of_shape {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a) (hsig : SigOk a.src sig) {r : Nat}
    {addr : Ixon.Address} {root : CId} (hroot : a.src.roots[r]? = some (addr, root))
    (ns : List Nat) {ρ : Shape}
    (hc : sig.inst root [] (arrows (List.replicate ns.length .nat) ρ))
    (hview : ∀ v, ValOk a.src sig v ρ → a.front.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram a.src a.checked, v) : Lang.Val CheckedProgram)) ≠ none)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) :=
  recheck_sound_of_neverWrong h D hD (r, ns) hi
    (neverWrong_of_shape (f := a.front) hsig hroot ns hc hview)

end IxCC.SrcShape
