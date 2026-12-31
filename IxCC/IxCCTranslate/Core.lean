import IxCC.Src.Proof.Mono
import IxCC.Src.Proof.TermBEq

/-! # The translator's core

What the proof-producing translator (`docs/certification-design.md`, CD3) applies: SrcEval one
rule at a time, with existential clocks.

Everything is stated with *value predicates* `q : Value → Prop`. The relation between a Lean
value `x : α` and a SrcEval value is a function `R : α → Value → Prop` that the metaprogram
builds from the Lean type; a lemma here sees only `R x`. So no lemma here mentions a Lean type,
and none is universe polymorphic.

* `Ev P ls ρ t q`: the term evaluates, at some clock, to a value satisfying `q`.
* `EvC P ls c q`: the constant does, at the level instance `ls`.
* `SlotQ P q s`: the slot forces to such a value (a `val` slot holds it, a `name` slot evaluates
  to it).
* `AppQ P fv s q`: applying the value `fv` to the slot gives such a value.
* `FunQ P qs q`: a function value that, applied to slots satisfying `qs` in turn, gives a value
  satisfying `q`. `BodyOK P ls q inner qs ρ` is the same obligation on a body under its binders.
* `ConR c np qs`: a constructor value with `np` parameter slots and fields satisfying `qs`.
* `PapR h Ss`: a special head applied to slots satisfying `Ss`, not yet saturated.

A program enters only through the facts `HasDef`, `HasEqn`, `HasCtor`, `HasCases`, `HasPrim`,
`HasBool`: the theorems hold of every program with those rows, and a build checks them on the
program it made. -/

namespace IxCC.Translate

open IxCC.Src IxCC.Sem

/-! ## Clocks -/

theorem ok_mono {α : Type} {c : Nat → Result α} (hc : ClockMono c) {k k' : Nat} {v : α}
    (hk : k ≤ k') (hv : c k = .ok v) : c k' = .ok v := by
  have hne : c k ≠ .timeout := by rw [hv]; intro h; cases h
  rw [hc hk hne, hv]

theorem bind_ok_of {α β : Type} {r : Result α} {f : α → Result β} {v : α} {w : β}
    (h1 : r = .ok v) (h2 : f v = .ok w) : r.bind f = .ok w := by
  subst h1; exact h2

section
variable {P : Program} {k k' : Nat}

theorem eval_ok_mono {ls : Levels} {ρ : Env} {t : Term} {v : Value} (hk : k ≤ k')
    (h : eval P k ls ρ t = .ok v) : eval P k' ls ρ t = .ok v :=
  ok_mono (c := fun k => eval P k ls ρ t) (eval_mono P ls ρ t) hk h

theorem apply_ok_mono {f : Value} {s : Slot} {v : Value} (hk : k ≤ k')
    (h : apply P k f s = .ok v) : apply P k' f s = .ok v :=
  ok_mono (c := fun k => apply P k f s) (apply_mono P f s) hk h

theorem applyAll_ok_mono {f : Value} {ss : List Slot} {v : Value} (hk : k ≤ k')
    (h : applyAll P k f ss = .ok v) : applyAll P k' f ss = .ok v :=
  ok_mono (c := fun k => applyAll P k f ss) (applyAll_mono P f ss) hk h

theorem force_ok_mono {s : Slot} {v : Value} (hk : k ≤ k')
    (h : force P k s = .ok v) : force P k' s = .ok v :=
  ok_mono (c := fun k => force P k s) (force_mono P s) hk h

theorem forceAll_ok_mono {ss : List Slot} {vs : List Value} (hk : k ≤ k')
    (h : forceAll P k ss = .ok vs) : forceAll P k' ss = .ok vs :=
  ok_mono (c := fun k => forceAll P k ss) (forceAll_mono P ss) hk h

end

/-! ## Judgements -/

/-- The term evaluates to a value satisfying `q`. -/
@[reducible] def Ev (P : Program) (ls : Levels) (ρ : Env) (t : Term) (q : Value → Prop) : Prop :=
  ∃ k v, eval P k ls ρ t = .ok v ∧ q v

/-- The constant evaluates, at the level instance `ls`, to a value satisfying `q`. -/
@[reducible] def EvC (P : Program) (ls : Levels) (c : CId) (q : Value → Prop) : Prop :=
  ∃ k v, evalConst P k ls c = .ok v ∧ q v

/-- The slot forces to a value satisfying `q`. -/
@[reducible] def SlotQ (P : Program) (q : Value → Prop) (s : Slot) : Prop :=
  ∃ k v, force P k s = .ok v ∧ q v

/-- Applying `fv` to the slot gives a value satisfying `q`. -/
@[reducible] def AppQ (P : Program) (fv : Value) (s : Slot) (q : Value → Prop) : Prop :=
  ∃ k w, apply P k fv s = .ok w ∧ q w

/-- `Nat`: every number is its literal. -/
@[reducible] def RNat (n : Nat) (v : Value) : Prop := v = .lit n

/-- An erased position (a type, a proof): any value. -/
@[reducible] def RAny (_ : Value) : Prop := True

theorem SlotQ.of_val {P : Program} {q : Value → Prop} {v : Value} (h : q v) :
    SlotQ P q (.val v) :=
  ⟨0, v, force_val P 0 v, h⟩

theorem SlotQ.of_ev {P : Program} {ls : Levels} {ρ : Env} {a : Term} {q : Value → Prop}
    (h : Ev P ls ρ a q) : SlotQ P q (.name a ρ ls) := by
  obtain ⟨k, v, he, hq⟩ := h
  refine ⟨k + 1, v, ?_, hq⟩
  rw [force_name]
  exact he

theorem SlotQ.any {P : Program} (v : Value) : SlotQ P RAny (.val v) := SlotQ.of_val True.intro

/-! ## Terms -/

section
variable {P : Program} {ls : Levels} {ρ : Env}

theorem Ev.var {i : Nat} {s : Slot} {q : Value → Prop} (hget : ρ[i]? = some s)
    (hs : SlotQ P q s) : Ev P ls ρ (.var i) q := by
  obtain ⟨k, v, hf, hq⟩ := hs
  refine ⟨k, v, ?_, hq⟩
  rw [eval_var_of P k ls ρ hget]
  exact hf

theorem Ev.natLit {n : Nat} {q : Value → Prop} (h : q (.lit n)) : Ev P ls ρ (.natLit n) q :=
  ⟨0, .lit n, eval_natLit P 0 ls ρ n, h⟩

theorem Ev.lam {b : Binder} {d body : Term} {q : Value → Prop} (h : q (.clo b d body ρ ls)) :
    Ev P ls ρ (.lam b d body) q :=
  ⟨0, .clo b d body ρ ls, eval_lam P 0 ls ρ b d body, h⟩

theorem Ev.const {c : CId} {us : List Ixon.Univ} {q : Value → Prop}
    (h : EvC P (us.map (evalUniv ls)) c q) : Ev P ls ρ (.const c us) q := by
  obtain ⟨k, v, he, hq⟩ := h
  refine ⟨k, v, ?_, hq⟩
  rw [eval_const]
  exact he

theorem eval_app_strict (k : Nat) (f a : Term) (r : Rel) (hr : r.irrAt ls = false) :
    eval P k ls ρ (.app f a .strict r) =
      (eval P k ls ρ f).bind fun fv => (eval P k ls ρ a).bind fun x => apply P k fv (.val x) := by
  rw [eval_app]
  cases eval P k ls ρ f with
  | ok fv => simp [hr]
  | _ => rfl

theorem eval_app_byName (k : Nat) (f a : Term) (r : Rel) (hr : r.irrAt ls = false) :
    eval P k ls ρ (.app f a .byName r) =
      (eval P k ls ρ f).bind fun fv => apply P k fv (.name a ρ ls) := by
  rw [eval_app]
  cases eval P k ls ρ f with
  | ok fv => simp [hr]
  | _ => rfl

theorem eval_app_irr (k : Nat) (f a : Term) (m : Mode) (r : Rel) (hr : r.irrAt ls = true) :
    eval P k ls ρ (.app f a m r) =
      (eval P k ls ρ f).bind fun fv => apply P k fv (.val (.irr (some a) ρ ls)) := by
  rw [eval_app]
  cases eval P k ls ρ f with
  | ok fv => simp [hr]
  | _ => rfl

/-- A strict relevant argument. -/
theorem Ev.app_strict {f a : Term} {r : Rel} {qf qa q : Value → Prop} (hr : r.irrAt ls = false)
    (hf : Ev P ls ρ f qf) (ha : Ev P ls ρ a qa)
    (h : ∀ fv, qf fv → ∀ av, qa av → AppQ P fv (.val av) q) :
    Ev P ls ρ (.app f a .strict r) q := by
  obtain ⟨k1, fv, hef, hqf⟩ := hf
  obtain ⟨k2, av, hea, hqa⟩ := ha
  obtain ⟨k3, w, hap, hq⟩ := h fv hqf av hqa
  refine ⟨k1 + k2 + k3, w, ?_, hq⟩
  rw [eval_app_strict (k1 + k2 + k3) f a r hr]
  exact bind_ok_of (eval_ok_mono (by omega) hef)
    (bind_ok_of (eval_ok_mono (by omega) hea) (apply_ok_mono (by omega) hap))

/-- A by-name relevant argument: the thunk is passed unevaluated. -/
theorem Ev.app_byName {f a : Term} {r : Rel} {qf q : Value → Prop} (hr : r.irrAt ls = false)
    (hf : Ev P ls ρ f qf) (h : ∀ fv, qf fv → AppQ P fv (.name a ρ ls) q) :
    Ev P ls ρ (.app f a .byName r) q := by
  obtain ⟨k1, fv, hef, hqf⟩ := hf
  obtain ⟨k3, w, hap, hq⟩ := h fv hqf
  refine ⟨k1 + k3, w, ?_, hq⟩
  rw [eval_app_byName (k1 + k3) f a r hr]
  exact bind_ok_of (eval_ok_mono (by omega) hef) (apply_ok_mono (by omega) hap)

/-- An irrelevant argument: an `irr` slot is passed. -/
theorem Ev.app_irr {f a : Term} {m : Mode} {r : Rel} {qf q : Value → Prop}
    (hr : r.irrAt ls = true) (hf : Ev P ls ρ f qf)
    (h : ∀ fv, qf fv → AppQ P fv (.val (.irr (some a) ρ ls)) q) :
    Ev P ls ρ (.app f a m r) q := by
  obtain ⟨k1, fv, hef, hqf⟩ := hf
  obtain ⟨k3, w, hap, hq⟩ := h fv hqf
  refine ⟨k1 + k3, w, ?_, hq⟩
  rw [eval_app_irr (k1 + k3) f a m r hr]
  exact bind_ok_of (eval_ok_mono (by omega) hef) (apply_ok_mono (by omega) hap)

/-- A relevant `let`. -/
theorem Ev.letE {nd : Bool} {lm : Ixon.V3.LetMode} {r : Rel} {ty v body : Term}
    {qa q : Value → Prop} (hr : r.irrAt ls = false) (hv : Ev P ls ρ v qa)
    (hb : ∀ s, SlotQ P qa s → Ev P ls (s :: ρ) body q) :
    Ev P ls ρ (.letE nd lm r ty v body) q := by
  obtain ⟨k1, xv, he, hx⟩ := hv
  obtain ⟨k2, w, heb, hw⟩ := hb (.val xv) (SlotQ.of_val hx)
  refine ⟨k1 + k2, w, ?_, hw⟩
  rw [eval_letE, hr, ite_eq_right Bool.false_ne_true]
  exact bind_ok_of (eval_ok_mono (by omega) he) (eval_ok_mono (by omega) heb)

/-- An irrelevant `let`: binds `irr` without evaluating `v`. -/
theorem Ev.letE_irr {nd : Bool} {lm : Ixon.V3.LetMode} {r : Rel} {ty v body : Term}
    {q : Value → Prop} (hr : r.irrAt ls = true)
    (hb : ∀ s, SlotQ P RAny s → Ev P ls (s :: ρ) body q) :
    Ev P ls ρ (.letE nd lm r ty v body) q := by
  obtain ⟨k, w, heb, hw⟩ := hb (.val (.irr (some v) ρ ls)) (SlotQ.any _)
  refine ⟨k, w, ?_, hw⟩
  rw [eval_letE, hr, ite_eq_left rfl]
  exact heb

/-- β on a closure. -/
theorem AppQ.clo {b : Binder} {d body : Term} {ρ' : Env} {ls' : Levels} {s : Slot}
    {q : Value → Prop} (hb : b.propWhen.allowsBeta ls' = true)
    (h : Ev P ls' (s :: ρ') body q) : AppQ P (.clo b d body ρ' ls') s q := by
  obtain ⟨k, w, he, hq⟩ := h
  refine ⟨k + 1, w, ?_, hq⟩
  rw [apply_clo, ite_eq_left hb]
  exact he

end

/-! ## Program facts -/

/-- A safe definition evaluated through its stored value. -/
def HasDef (P : Program) (c : CId) (v : Term) : Prop :=
  P.table.resolveOf c = none ∧ ∃ lv ty, P.decl? c = some (.defn .defn .safe lv ty v)

/-- A constant evaluated through a checked equation's body. -/
def HasEqn (P : Program) (c : CId) (body : Term) : Prop :=
  ∃ thm, P.table.resolveOf c = some (.eqn thm body)

/-- A primitive operation. -/
def HasPrim (P : Program) (c : CId) (op : PrimOp) : Prop :=
  P.table.resolveOf c = some (.prim op)

/-- A constructor (not one of `Nat`'s, which are literals). -/
def HasCtor (P : Program) (c ind cidx np nf : Nat) : Prop :=
  P.table.resolveOf c = none ∧ (∃ sf lv ty, P.decl? c = some (.ctor sf lv ind cidx np nf ty)) ∧
    (some c == P.known.natZero) = false ∧ (some c == P.known.natSucc) = false

/-- A `casesOn` with a `case` row over an ordinary recursor. -/
def HasCases (P : Program) (c r ind np nmin ni : Nat) : Prop :=
  P.table.resolveOf c = some (.case r) ∧
    (∃ sf kk lv nmot rules ty, P.decl? r = some (.recr sf kk lv np nmot nmin ni ind rules ty)) ∧
    P.table.recKindOf r = some .ordinary

/-- The pinned `Bool` constructors. -/
def HasBool (P : Program) (ct cf : Nat) : Prop :=
  P.known.boolTrue = some ct ∧ P.known.boolFalse = some cf

/-- The pinned `Nat`. -/
def HasNat (P : Program) (cn : Nat) : Prop := P.known.nat = some cn

section
variable {P : Program} {ls : Levels}

theorem EvC.of_def {c : CId} {v : Term} {q : Value → Prop} (hd : HasDef P c v)
    (h : Ev P ls [] v q) : EvC P ls c q := by
  obtain ⟨hres, lv, ty, hdecl⟩ := hd
  obtain ⟨k, w, he, hq⟩ := h
  refine ⟨k + 1, w, ?_, hq⟩
  rw [evalConst_eq]
  simp only [hres, hdecl]
  exact he

theorem EvC.of_eqn {c : CId} {body : Term} {q : Value → Prop} (hd : HasEqn P c body)
    (h : Ev P ls [] body q) : EvC P ls c q := by
  obtain ⟨thm, hres⟩ := hd
  obtain ⟨k, w, he, hq⟩ := h
  refine ⟨k + 1, w, ?_, hq⟩
  rw [evalConst_eq]
  simp only [hres]
  exact he

end

/-! ## Functions of several arguments -/

/-- Peel `n` λs, each of which β-reduces at `ls`. -/
def peelBeta (ls : Levels) : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, .lam b _ t => if b.propWhen.allowsBeta ls then peelBeta ls n t else none
  | _ + 1, _ => none

/-- A function value that, applied to slots satisfying `qs` in turn, gives a value satisfying
`q`. -/
def FunQ (P : Program) : List (Value → Prop) → (Value → Prop) → Value → Prop
  | [], q, fv => q fv
  | qa :: qs, q, fv => ∀ s, SlotQ P qa s → ∃ k w, apply P k fv s = .ok w ∧ FunQ P qs q w

/-- The obligation of a body under binders whose slots satisfy `qs` (outermost first). -/
def BodyOK (P : Program) (ls : Levels) (q : Value → Prop) (inner : Term) :
    List (Value → Prop) → Env → Prop
  | [], ρ => ∃ k w, eval P k ls ρ inner = .ok w ∧ q w
  | qa :: qs, ρ => ∀ s, SlotQ P qa s → BodyOK P ls q inner qs (s :: ρ)

/-- Field values satisfying their predicates. -/
def AllR : List (Value → Prop) → List Value → Prop
  | [], [] => True
  | q :: qs, v :: vs => q v ∧ AllR qs vs
  | _, _ => False

theorem FunQ.of_body {P : Program} {ls : Levels} {q : Value → Prop} {inner : Term} :
    ∀ (qs : List (Value → Prop)) (t : Term) (ρ : Env), peelBeta ls qs.length t = some inner →
      BodyOK P ls q inner qs ρ → ∃ k fv, eval P k ls ρ t = .ok fv ∧ FunQ P qs q fv
  | [], t, ρ, hp, hb => by
    have ht : t = inner := by simpa [peelBeta] using hp
    subst ht
    simpa [BodyOK, FunQ] using hb
  | qa :: qs, t, ρ, hp, hb => by
    cases t with
    | lam b d t' =>
      simp only [List.length_cons, peelBeta] at hp
      split at hp
      · next hbeta =>
        refine ⟨0, .clo b d t' ρ ls, eval_lam P 0 ls ρ b d t', ?_⟩
        simp only [FunQ]
        intro s hs
        simp only [BodyOK] at hb
        obtain ⟨k, fv, he, hf⟩ := FunQ.of_body qs t' (s :: ρ) hp (hb s hs)
        refine ⟨k + 1, fv, ?_, hf⟩
        rw [apply_clo, ite_eq_left hbeta]
        exact he
      · cases hp
    | _ => simp [peelBeta] at hp

theorem FunQ.applyAll {P : Program} {q : Value → Prop} :
    ∀ (qs : List (Value → Prop)) (fv : Value) (vs : List Value), FunQ P qs q fv → AllR qs vs →
      ∃ k w, applyAll P k fv (vs.map .val) = .ok w ∧ q w
  | [], fv, [], h, _ => ⟨0, fv, applyAll_nil P 0 fv, by simpa [FunQ] using h⟩
  | [], _, _ :: _, _, h => by simp [AllR] at h
  | _ :: _, _, [], _, h => by simp [AllR] at h
  | qa :: qs, fv, v :: vs, h, hall => by
    simp only [AllR] at hall
    simp only [FunQ] at h
    obtain ⟨k1, w1, hap, hw1⟩ := h (.val v) (SlotQ.of_val hall.1)
    obtain ⟨k2, w, hall2, hq⟩ := FunQ.applyAll qs w1 vs hw1 hall.2
    refine ⟨k1 + k2, w, ?_, hq⟩
    rw [List.map_cons, applyAll_cons]
    exact bind_ok_of (apply_ok_mono (by omega) hap) (applyAll_ok_mono (by omega) hall2)

/-- A constant with an equation body of `qs.length` λs, from its body's obligation. -/
theorem EvC.of_eqn_sat {P : Program} {ls : Levels} {c : CId} {body inner : Term}
    {qs : List (Value → Prop)} {q : Value → Prop} (hd : HasEqn P c body)
    (hp : peelBeta ls qs.length body = some inner) (hb : BodyOK P ls q inner qs []) :
    EvC P ls c (FunQ P qs q) :=
  EvC.of_eqn hd (FunQ.of_body qs body [] hp hb)

theorem EvC.of_def_sat {P : Program} {ls : Levels} {c : CId} {body inner : Term}
    {qs : List (Value → Prop)} {q : Value → Prop} (hd : HasDef P c body)
    (hp : peelBeta ls qs.length body = some inner) (hb : BodyOK P ls q inner qs []) :
    EvC P ls c (FunQ P qs q) :=
  EvC.of_def hd (FunQ.of_body qs body [] hp hb)

/-- A by-name slot holding λs, from the body's obligation (a minor of `casesOn`). -/
theorem SlotQ.of_body {P : Program} {ls : Levels} {ρ : Env} {t inner : Term}
    {qs : List (Value → Prop)} {q : Value → Prop} {s : Slot} (hs : s = .name t ρ ls)
    (hp : peelBeta ls qs.length t = some inner) (hb : BodyOK P ls q inner qs ρ) :
    SlotQ P (FunQ P qs q) s := by
  subst hs
  exact SlotQ.of_ev (FunQ.of_body qs t ρ hp hb)

/-- One argument of a `FunQ` value. -/
theorem FunQ.app {P : Program} {qa : Value → Prop} {qs : List (Value → Prop)} {q : Value → Prop}
    {fv : Value} {s : Slot} (h : FunQ P (qa :: qs) q fv) (hs : SlotQ P qa s) :
    AppQ P fv s (FunQ P qs q) := by
  simp only [FunQ] at h
  exact h s hs

/-! ## Special heads -/

/-- Slots satisfying their predicates. -/
def SlotsR : List (Slot → Prop) → List Slot → Prop
  | [], [] => True
  | S :: Ss, s :: ss => S s ∧ SlotsR Ss ss
  | _, _ => False

theorem SlotsR.length_eq : ∀ (Ss : List (Slot → Prop)) (ss : List Slot), SlotsR Ss ss →
    ss.length = Ss.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [SlotsR] at h
  | _ :: _, [], h => by simp [SlotsR] at h
  | _ :: Ss, _ :: ss, h => by
    simp only [SlotsR] at h
    simp only [List.length_cons, SlotsR.length_eq Ss ss h.2]

theorem SlotsR.snoc {S : Slot → Prop} {s : Slot} (hs : S s) :
    ∀ (Ss : List (Slot → Prop)) (ss : List Slot), SlotsR Ss ss → SlotsR (Ss ++ [S]) (ss ++ [s])
  | [], [], _ => by simp [SlotsR, hs]
  | [], _ :: _, h => by simp [SlotsR] at h
  | _ :: _, [], h => by simp [SlotsR] at h
  | _ :: Ss, _ :: ss, h => by
    simp only [SlotsR, List.cons_append] at h ⊢
    exact ⟨h.1, SlotsR.snoc hs Ss ss h.2⟩

theorem SlotsR.get {S : Slot → Prop} :
    ∀ (Ss : List (Slot → Prop)) (ss : List Slot) (i : Nat), SlotsR Ss ss → Ss[i]? = some S →
      S (ss.getD i default)
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp [SlotsR] at h
  | _ :: _, _ :: _, 0, h, hi => by
    simp only [SlotsR] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    simpa using h.1
  | _ :: Ss, _ :: ss, i + 1, h, hi => by
    simp only [SlotsR] at h
    simp only [List.getElem?_cons_succ] at hi
    simpa using SlotsR.get Ss ss i h.2 hi

theorem SlotsR.drop_append :
    ∀ (As Bs : List (Slot → Prop)) (args : List Slot), SlotsR (As ++ Bs) args →
      SlotsR Bs (args.drop As.length)
  | [], _, _, h => by simpa using h
  | _ :: _, _, [], h => by simp [SlotsR] at h
  | _ :: As, Bs, _ :: args, h => by
    simp only [List.cons_append, SlotsR] at h
    simpa using SlotsR.drop_append As Bs args h.2

theorem SlotsR.le_length {Ss : List (Slot → Prop)} {ss : List Slot} (h : SlotsR Ss ss) {n : Nat}
    (hn : n ≤ Ss.length) : n ≤ ss.length := by
  rw [SlotsR.length_eq Ss ss h]; exact hn

/-- An obligation about every slot list satisfying `Ss`, curried over the slots. -/
def FireOK : List (Slot → Prop) → (List Slot → Prop) → Prop
  | [], K => K []
  | S :: Ss, K => ∀ s, S s → FireOK Ss (fun rest => K (s :: rest))

theorem FireOK.apply :
    ∀ (Ss : List (Slot → Prop)) (K : List Slot → Prop) (args : List Slot), FireOK Ss K →
      SlotsR Ss args → K args
  | [], _, [], h, _ => by simpa [FireOK] using h
  | [], _, _ :: _, _, h => by simp [SlotsR] at h
  | _ :: _, _, [], _, h => by simp [SlotsR] at h
  | _ :: Ss, K, s :: args, h, hs => by
    simp only [SlotsR] at hs
    simp only [FireOK] at h
    exact FireOK.apply Ss (fun rest => K (s :: rest)) args (h s hs.1) hs.2

/-- A special head at the levels `ls`, applied to slots satisfying `Ss`, not yet saturated. -/
def PapR (h : Head) (ls : Levels) (Ss : List (Slot → Prop)) (fv : Value) : Prop :=
  ∃ acc, fv = .pap h ls acc ∧ SlotsR Ss acc

section
variable {P : Program}

theorem headValue_pos {k : Nat} {ls : Levels} {h : Head} (hpos : 0 < P.headArity h) :
    headValue P k ls h = .ok (.pap h ls []) := by
  have hne : ¬ ((P.headArity h == 0) = true) := by rw [beq_iff_eq]; omega
  rw [headValue_eq, ite_eq_right hne]

theorem headValue_zero {k : Nat} {ls : Levels} {h : Head} (hz : P.headArity h = 0) :
    headValue P k ls h = fire P k h ls [] := by
  have he : (P.headArity h == 0) = true := by rw [beq_iff_eq]; exact hz
  rw [headValue_eq, ite_eq_left he]

theorem apply_pap_more {k : Nat} {h : Head} {ls : Levels} {args : List Slot} {s : Slot}
    (hlt : (args ++ [s]).length < P.headArity h) :
    apply P k (.pap h ls args) s = .ok (.pap h ls (args ++ [s])) := by
  have hne : ¬ (((args ++ [s]).length == P.headArity h) = true) := by rw [beq_iff_eq]; omega
  rw [apply_pap, ite_eq_right hne, ite_eq_left hlt]

theorem apply_pap_fire {k : Nat} {h : Head} {ls : Levels} {args : List Slot} {s : Slot}
    (heq : (args ++ [s]).length = P.headArity h) :
    apply P k (.pap h ls args) s = fire P k h ls (args ++ [s]) := by
  have he : ((args ++ [s]).length == P.headArity h) = true := by rw [beq_iff_eq]; exact heq
  rw [apply_pap, ite_eq_left he]

/-- A head of positive arity as a constant. -/
theorem EvC.pap {ls : Levels} {c : CId} {h : Head}
    (hev : ∀ k, evalConst P k ls c = headValue P k ls h) (hpos : 0 < P.headArity h) :
    EvC P ls c (PapR h ls []) :=
  ⟨0, .pap h ls [], by rw [hev, headValue_pos hpos], [], rfl, by simp [SlotsR]⟩

/-- One more argument of an unsaturated head. -/
theorem PapR.step {h : Head} {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value}
    {S : Slot → Prop} {s : Slot} (hfv : PapR h ls Ss fv) (hs : S s)
    (hlt : Ss.length + 1 < P.headArity h) : AppQ P fv s (PapR h ls (Ss ++ [S])) := by
  obtain ⟨acc, rfl, hacc⟩ := hfv
  have hlen := SlotsR.length_eq Ss acc hacc
  refine ⟨0, .pap h ls (acc ++ [s]), ?_, acc ++ [s], rfl, SlotsR.snoc hs Ss acc hacc⟩
  exact apply_pap_more (by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega)

/-- The last argument of a head: it fires. -/
theorem PapR.fire {h : Head} {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value}
    {S : Slot → Prop} {s : Slot} {q : Value → Prop} (hfv : PapR h ls Ss fv) (hs : S s)
    (heq : Ss.length + 1 = P.headArity h)
    (hfire : ∀ args, SlotsR (Ss ++ [S]) args → ∃ k w, fire P k h ls args = .ok w ∧ q w) :
    AppQ P fv s q := by
  obtain ⟨acc, rfl, hacc⟩ := hfv
  have hlen := SlotsR.length_eq Ss acc hacc
  obtain ⟨k, w, hf, hq⟩ := hfire (acc ++ [s]) (SlotsR.snoc hs Ss acc hacc)
  have hlen' : (acc ++ [s]).length = P.headArity h := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega
  refine ⟨k, w, ?_, hq⟩
  rw [apply_pap_fire hlen']
  exact hf

/-! ### Constructors -/

/-- A constructor value of `c` with `np` parameter slots and fields satisfying `qs`. -/
def ConR (c : CId) (np : Nat) (qs : List (Value → Prop)) (v : Value) : Prop :=
  ∃ ls ps fs, v = .con c ls ps fs ∧ ps.length = np ∧ AllR qs fs

theorem evalConst_ctor {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf) (k : Nat)
    (ls : Levels) : evalConst P k ls c = headValue P k ls (.ctor c) := by
  obtain ⟨hres, ⟨sf, lv, ty, hdecl⟩, -, -⟩ := hc
  rw [evalConst_eq]
  simp only [hres, hdecl]

theorem headArity_ctor {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf) :
    P.headArity (.ctor c) = np + nf := by
  obtain ⟨-, ⟨sf, lv, ty, hdecl⟩, -, -⟩ := hc
  simp only [Program.headArity, hdecl]

theorem forceAll_of_slots :
    ∀ (qs : List (Value → Prop)) (ss : List Slot), SlotsR (qs.map (SlotQ P)) ss →
      ∃ k vs, forceAll P k ss = .ok vs ∧ AllR qs vs
  | [], [], _ => ⟨0, [], forceAll_nil P 0, by simp [AllR]⟩
  | [], _ :: _, h => by simp [SlotsR] at h
  | _ :: _, [], h => by simp [SlotsR] at h
  | q :: qs, s :: ss, h => by
    simp only [List.map_cons, SlotsR] at h
    obtain ⟨⟨k1, v, hf, hq⟩, hrest⟩ := h
    obtain ⟨k2, vs, hfa, hall⟩ := forceAll_of_slots qs ss hrest
    refine ⟨k1 + k2, v :: vs, ?_, by simp only [AllR]; exact ⟨hq, hall⟩⟩
    rw [forceAll_cons]
    exact bind_ok_of (force_ok_mono (by omega) hf)
      (bind_ok_of (forceAll_ok_mono (by omega) hfa) rfl)

/-- F1: a saturated constructor. -/
theorem ctor_fire {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf)
    (qs : List (Value → Prop)) (ls : Levels) (args : List Slot)
    (hargs : SlotsR (List.replicate np (fun _ => True) ++ qs.map (SlotQ P)) args) :
    ∃ k w, fire P k (.ctor c) ls args = .ok w ∧ ConR c np qs w := by
  obtain ⟨hres, ⟨sf, lv, ty, hdecl⟩, hz, hs⟩ := hc
  have hdrop := SlotsR.drop_append _ _ args hargs
  rw [List.length_replicate] at hdrop
  obtain ⟨k, vs, hfa, hall⟩ := forceAll_of_slots qs _ hdrop
  have hlen : args.length = np + qs.length := by
    rw [SlotsR.length_eq _ _ hargs]; simp
  refine ⟨k, .con c ls (args.take np) vs, ?_, ls, args.take np, vs, rfl, ?_, hall⟩
  · rw [fire_ctor]
    simp only [hdecl]
    exact bind_ok_of hfa (by simp [ctorResult, hz, hs])
  · rw [List.length_take, hlen]; omega

/-- A nullary constructor of an inductive without parameters. -/
theorem EvC.ctor0 {ls : Levels} {c ind cidx : Nat} (hc : HasCtor P c ind cidx 0 0) :
    EvC P ls c (ConR c 0 []) := by
  obtain ⟨k, w, hf, hq⟩ := ctor_fire hc [] ls [] (by simp [SlotsR])
  have hz : P.headArity (.ctor c) = 0 := headArity_ctor hc
  refine ⟨k, w, ?_, hq⟩
  rw [evalConst_ctor hc, headValue_zero hz]
  exact hf

theorem EvC.ctor_pap {ls : Levels} {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf)
    (hpos : 0 < np + nf) : EvC P ls c (PapR (.ctor c) ls []) :=
  EvC.pap (fun k => evalConst_ctor hc k ls) (by rw [headArity_ctor hc]; exact hpos)

theorem PapR.step_ctor {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    (hfv : PapR (.ctor c) ls Ss fv) (hs : S s) (hlt : Ss.length + 1 < np + nf) :
    AppQ P fv s (PapR (.ctor c) ls (Ss ++ [S])) :=
  PapR.step hfv hs (by rw [headArity_ctor hc]; exact hlt)

theorem PapR.fire_ctor {c ind cidx np nf : Nat} (hc : HasCtor P c ind cidx np nf)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    (qs : List (Value → Prop)) (hfv : PapR (.ctor c) ls Ss fv) (hs : S s)
    (heq : Ss.length + 1 = np + nf)
    (hSs : Ss ++ [S] = List.replicate np (fun _ => True) ++ qs.map (SlotQ P)) :
    AppQ P fv s (ConR c np qs) :=
  PapR.fire hfv hs (by rw [headArity_ctor hc]; exact heq) fun args hargs =>
    ctor_fire hc qs ls args (hSs ▸ hargs)

/-! ### `casesOn` -/

theorem evalConst_cases {c r ind np nmin ni : Nat} (hc : HasCases P c r ind np nmin ni) (k : Nat)
    (ls : Levels) : evalConst P k ls c = headValue P k ls (.cases c) := by
  obtain ⟨hres, -, -⟩ := hc
  rw [evalConst_eq]
  simp only [hres]

theorem headArity_cases {c r ind np nmin ni : Nat} (hc : HasCases P c r ind np nmin ni) :
    P.headArity (.cases c) = np + 1 + ni + 1 + nmin := by
  obtain ⟨hres, ⟨sf, kk, lv, nmot, rules, ty, hdecl⟩, -⟩ := hc
  simp only [Program.headArity, hres, hdecl]

/-- The major of an eliminator: its slot forces to a value that selects rule `j`, with fields
satisfying `qs`. -/
def MajorSel (P : Program) (ind np : Nat) (s : Slot) (j : Nat) (qs : List (Value → Prop)) : Prop :=
  ∃ k v fs, force P k s = .ok v ∧ P.selectRule ind np v = some (j, fs.map .val) ∧ AllR qs fs

/-- A constructor value selects its constructor's rule. -/
theorem MajorSel.of_ctor {ind np cj j nf : Nat} {qs : List (Value → Prop)} {s : Slot}
    (hctor : HasCtor P cj ind j np nf) (h : SlotQ P (ConR cj np qs) s) :
    MajorSel P ind np s j qs := by
  obtain ⟨-, ⟨sf, lv, ty, hdecl⟩, -, -⟩ := hctor
  obtain ⟨k, v, hf, ls', ps, fs, rfl, hps, hall⟩ := h
  exact ⟨k, _, fs, hf, by simp [Program.selectRule, hdecl, hps], hall⟩

/-- The literal `0` selects `Nat`'s first rule. -/
theorem MajorSel.nat_zero {ind np : Nat} {s : Slot} (hn : HasNat P ind)
    (h : SlotQ P (RNat 0) s) : MajorSel P ind np s 0 [] := by
  obtain ⟨k, v, hf, rfl⟩ := h
  exact ⟨k, _, [], hf, by simp [Program.selectRule, show P.known.nat = some ind from hn],
    by simp [AllR]⟩

/-- A successor literal selects `Nat`'s second rule, with its predecessor as the field. -/
theorem MajorSel.nat_succ {ind np : Nat} {s : Slot} {m : Nat} (hn : HasNat P ind)
    (h : SlotQ P (RNat (m + 1)) s) : MajorSel P ind np s 1 [RNat m] := by
  obtain ⟨k, v, hf, rfl⟩ := h
  exact ⟨k, _, [.lit m], hf, by simp [Program.selectRule, show P.known.nat = some ind from hn],
    by simp [AllR]⟩

/-- F5: a saturated `casesOn` whose major selects rule `j` and whose `j`th minor is a function of
the fields. -/
theorem cases_fire {c r ind np nmin ni : Nat} (hc : HasCases P c r ind np nmin ni)
    {j : Nat} {qs : List (Value → Prop)} {q : Value → Prop} (ls : Levels) (args : List Slot)
    (hmaj : MajorSel P ind np (args.getD (np + 1 + ni) default) j qs)
    (hmin : SlotQ P (FunQ P qs q) (args.getD (np + 1 + ni + 1 + j) default)) :
    ∃ k w, fire P k (.cases c) ls args = .ok w ∧ q w := by
  obtain ⟨hres, ⟨sf, kk, lv, nmot, rules, ty, hdecl⟩, hkind⟩ := hc
  obtain ⟨k1, mj, fs, hfm, hsel, hall⟩ := hmaj
  obtain ⟨k2, mv, hfmin, hfun⟩ := hmin
  obtain ⟨k3, w, happ, hq⟩ := FunQ.applyAll qs mv fs hfun hall
  have hk : (P.table.recKindOf r).map (·.atLevels ls) = some .ordinary := by
    rw [hkind]; rfl
  have h1 : (force P (k1 + k2 + k3) (args.getD (np + 1 + ni) default)).bind
      (fun major => Result.ofOption (P.selectRule ind np major)) = .ok (j, fs.map .val) :=
    bind_ok_of (force_ok_mono (by omega) hfm) (by
      show Result.ofOption (P.selectRule ind np mj) = _
      rw [hsel]; rfl)
  have h2 : (force P (k1 + k2 + k3) (args.getD (np + 1 + ni + 1 + j) default)).bind
      (fun minor => applyAll P (k1 + k2 + k3) minor (fs.map .val)) = .ok w :=
    bind_ok_of (force_ok_mono (by omega) hfmin) (applyAll_ok_mono (by omega) happ)
  refine ⟨k1 + k2 + k3 + 1, w, ?_, hq⟩
  rw [fire_cases, later_succ]
  simp only [hres, hdecl, hk, recChosen]
  exact bind_ok_of h1 h2

theorem EvC.cases_pap {ls : Levels} {c r ind np nmin ni : Nat}
    (hc : HasCases P c r ind np nmin ni) : EvC P ls c (PapR (.cases c) ls []) :=
  EvC.pap (fun k => evalConst_cases hc k ls) (by rw [headArity_cases hc]; omega)

theorem PapR.step_cases {c r ind np nmin ni : Nat} (hc : HasCases P c r ind np nmin ni)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    (hfv : PapR (.cases c) ls Ss fv) (hs : S s)
    (hlt : Ss.length + 1 < np + 1 + ni + 1 + nmin) :
    AppQ P fv s (PapR (.cases c) ls (Ss ++ [S])) :=
  PapR.step hfv hs (by rw [headArity_cases hc]; exact hlt)

/-- The last minor of a `casesOn`. The premise is given every slot list satisfying the
accumulated predicates and has to choose the rule and its minor. -/
theorem PapR.fire_cases {c r ind np nmin ni : Nat} (hc : HasCases P c r ind np nmin ni)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    {q : Value → Prop} (hfv : PapR (.cases c) ls Ss fv) (hs : S s)
    (heq : Ss.length + 1 = np + 1 + ni + 1 + nmin)
    (hsel : ∀ args, SlotsR (Ss ++ [S]) args → ∃ j qs,
      MajorSel P ind np (args.getD (np + 1 + ni) default) j qs ∧
      SlotQ P (FunQ P qs q) (args.getD (np + 1 + ni + 1 + j) default)) :
    AppQ P fv s q :=
  PapR.fire hfv hs (by rw [headArity_cases hc]; exact heq) fun args hargs => by
    obtain ⟨j, qs, hmaj, hmin⟩ := hsel args hargs
    exact cases_fire hc ls args hmaj hmin

/-- The choice a `casesOn` makes, packaged for the generator. -/
theorem cases_choice {ind np ni : Nat} {q : Value → Prop} {args : List Slot} {j : Nat}
    {qs : List (Value → Prop)}
    (hmaj : MajorSel P ind np (args.getD (np + 1 + ni) default) j qs)
    (hmin : SlotQ P (FunQ P qs q) (args.getD (np + 1 + ni + 1 + j) default)) :
    ∃ j qs, MajorSel P ind np (args.getD (np + 1 + ni) default) j qs ∧
      SlotQ P (FunQ P qs q) (args.getD (np + 1 + ni + 1 + j) default) :=
  ⟨j, qs, hmaj, hmin⟩

/-! ### Recursors applied directly -/

/-- A recursor evaluated by its rules (F2), of an ordinary kind. -/
def HasRec (P : Program) (r ind np nmot nmin ni : Nat) (rules : List Rule) : Prop :=
  P.table.resolveOf r = none ∧
    (∃ sf kk lv ty, P.decl? r = some (.recr sf kk lv np nmot nmin ni ind rules ty)) ∧
    P.table.recKindOf r = some .ordinary

theorem AllR.length_eq : ∀ (qs : List (Value → Prop)) (vs : List Value), AllR qs vs →
    vs.length = qs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [AllR] at h
  | _ :: _, [], h => by simp [AllR] at h
  | _ :: qs, _ :: vs, h => by
    simp only [AllR] at h
    simp only [List.length_cons, AllR.length_eq qs vs h.2]

theorem BodyOK.apply {ls : Levels} {q : Value → Prop} {body : Term} :
    ∀ (qs : List (Value → Prop)) (fs : List Value) (ρ : Env), BodyOK P ls q body qs ρ →
      AllR qs fs → ∃ k w, eval P k ls ((fs.map .val).reverse ++ ρ) body = .ok w ∧ q w
  | [], [], _, hb, _ => by simpa [BodyOK] using hb
  | [], _ :: _, _, _, h => by simp [AllR] at h
  | _ :: _, [], _, _, h => by simp [AllR] at h
  | _ :: qs, v :: fs, ρ, hb, hall => by
    simp only [AllR] at hall
    simp only [BodyOK] at hb
    have := BodyOK.apply qs fs (.val v :: ρ) (hb (.val v) (SlotQ.of_val hall.1)) hall.2
    simpa using this

theorem evalConst_recr {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) (k : Nat) (ls : Levels) :
    evalConst P k ls r = headValue P k ls (.recr r) := by
  obtain ⟨hres, ⟨sf, kk, lv, ty, hdecl⟩, -⟩ := hc
  rw [evalConst_eq]
  simp only [hres, hdecl]

theorem headArity_recr {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) :
    P.headArity (.recr r) = np + nmot + nmin + ni + 1 := by
  obtain ⟨-, ⟨sf, kk, lv, ty, hdecl⟩, -⟩ := hc
  simp [Program.headArity, hdecl, Decl.recArity]

/-- F2: a saturated recursor whose major is a constructor value; the rule's body runs under the
parameters, motives, minors and the fields. -/
theorem rec_fire {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) {j : Nat} {qs : List (Value → Prop)}
    {q : Value → Prop} (ls : Levels) (args : List Slot)
    (hlen : np + nmot + nmin ≤ args.length)
    (hmaj : MajorSel P ind np (args.getD (np + nmot + nmin + ni) default) j qs)
    {rule : Rule} (hrule : rules[j]? = some rule) {body : Term}
    (hpeel : peelLams (np + nmot + nmin + qs.length) rule.rhs = some body)
    (hbody : BodyOK P ls q body qs (args.take (np + nmot + nmin)).reverse) :
    ∃ k w, fire P k (.recr r) ls args = .ok w ∧ q w := by
  obtain ⟨hres, ⟨sf, kk, lv, ty, hdecl⟩, hkind⟩ := hc
  obtain ⟨k1, mj, fs, hfm, hsel, hall⟩ := hmaj
  obtain ⟨k2, w, hev, hq⟩ := BodyOK.apply qs fs _ hbody hall
  have hk : (P.table.recKindOf r).map (·.atLevels ls) = some .ordinary := by
    rw [hkind]; rfl
  have hfl : fs.length = qs.length := AllR.length_eq qs fs hall
  have hlen' : (args.take (np + nmot + nmin) ++ fs.map Slot.val).length =
      np + nmot + nmin + qs.length := by
    simp only [List.length_append, List.length_take, List.length_map, hfl]; omega
  have h1 : (force P (k1 + k2) (args.getD (np + nmot + nmin + ni) default)).bind
      (fun major => Result.ofOption (P.selectRule ind np major)) = .ok (j, fs.map .val) :=
    bind_ok_of (force_ok_mono (by omega) hfm) (by
      show Result.ofOption (P.selectRule ind np mj) = _
      rw [hsel]; rfl)
  refine ⟨k1 + k2 + 1, w, ?_, hq⟩
  rw [fire_recr, later_succ]
  simp only [hdecl, hk, recChosen]
  refine bind_ok_of h1 ?_
  simp only [hrule, hlen', hpeel, List.reverse_append]
  exact eval_ok_mono (by omega) hev

theorem EvC.rec_pap {ls : Levels} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) : EvC P ls r (PapR (.recr r) ls []) :=
  EvC.pap (fun k => evalConst_recr hc k ls) (by rw [headArity_recr hc]; omega)

theorem PapR.step_rec {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) {ls : Levels} {Ss : List (Slot → Prop)}
    {fv : Value} {S : Slot → Prop} {s : Slot} (hfv : PapR (.recr r) ls Ss fv) (hs : S s)
    (hlt : Ss.length + 1 < np + nmot + nmin + ni + 1) :
    AppQ P fv s (PapR (.recr r) ls (Ss ++ [S])) :=
  PapR.step hfv hs (by rw [headArity_recr hc]; exact hlt)

/-- The major of a recursor: the premise is curried over every slot. -/
theorem PapR.fire_rec {r ind np nmot nmin ni : Nat} {rules : List Rule}
    (hc : HasRec P r ind np nmot nmin ni rules) {ls : Levels} {Ss : List (Slot → Prop)}
    {fv : Value} {S : Slot → Prop} {s : Slot} {q : Value → Prop}
    (hfv : PapR (.recr r) ls Ss fv) (hs : S s)
    (heq : Ss.length + 1 = np + nmot + nmin + ni + 1)
    (hfire : FireOK (Ss ++ [S])
      (fun args => ∃ k w, IxCC.Src.fire P k (.recr r) ls args = Result.ok w ∧ q w)) :
    AppQ P fv s q :=
  PapR.fire hfv hs (by rw [headArity_recr hc]; exact heq) fun args hargs =>
    FireOK.apply _ _ args hfire hargs

/-! ### `Nat` primitives -/

theorem evalConst_prim {c : CId} {op : PrimOp} (hp : HasPrim P c op) (k : Nat) (ls : Levels) :
    evalConst P k ls c = headValue P k ls (.prim op) := by
  rw [evalConst_eq]
  simp only [show P.table.resolveOf c = some (.prim op) from hp]

/-- A binary primitive on literals, as a curried function of two `Nat`s. -/
theorem EvC.prim2 {ls : Levels} {c : CId} {op : PrimOp} (hp : HasPrim P c op)
    (har : op.arity = 2) {q : Nat → Nat → Value → Prop}
    (hres : ∀ a b, ∃ w, primValue P op [.lit a, .lit b] = .ok w ∧ q a b w) :
    EvC P ls c (fun fv => ∀ (a : Nat) (s : Slot), SlotQ P (RNat a) s →
      AppQ P fv s (fun fv' => ∀ (b : Nat) (s' : Slot), SlotQ P (RNat b) s' →
        AppQ P fv' s' (q a b))) := by
  have har' : P.headArity (.prim op) = 2 := har
  have hpos : 0 < P.headArity (.prim op) := by rw [har']; decide
  refine ⟨0, .pap (.prim op) ls [], ?_, ?_⟩
  · rw [evalConst_prim hp, headValue_pos hpos]
  · intro a s hs
    obtain ⟨k1, v1, hf1, hv1⟩ := hs
    refine ⟨0, .pap (.prim op) ls [s], apply_pap_more (by simp [har']), ?_⟩
    intro b s' hs'
    obtain ⟨k2, v2, hf2, hv2⟩ := hs'
    obtain ⟨w, hw, hqw⟩ := hres a b
    have e1 : v1 = .lit a := hv1
    have e2 : v2 = .lit b := hv2
    subst e1 e2
    have hfa : forceAll P (k1 + k2) [s, s'] = .ok [.lit a, .lit b] := by
      rw [forceAll_cons, forceAll_cons, forceAll_nil]
      exact bind_ok_of (force_ok_mono (by omega) hf1)
        (bind_ok_of (bind_ok_of (force_ok_mono (by omega) hf2) rfl) rfl)
    have hlen' : ([s] ++ [s']).length = P.headArity (.prim op) := by simp [har']
    refine ⟨k1 + k2, w, ?_, hqw⟩
    rw [apply_pap_fire hlen', fire_prim]
    exact bind_ok_of hfa hw

theorem primValue_beq {ct cf : Nat} (hb : HasBool P ct cf) (a b : Nat) :
    primValue P .beq [.lit a, .lit b] = .ok (.con (if a == b then ct else cf) [] [] []) := by
  obtain ⟨ht, hf⟩ := hb
  cases h : (a == b) <;>
    simp [primValue, litArgs, PrimOp.evalLits, PrimOp.eval2, PrimOp.arity, Program.boolValue,
      h, ht, hf]

end

end IxCC.Translate

/-! ## Roots

What the chain consumes: a run of a constant on argument values, from its body obligation; and
that a run which returns fixes the outcome at every clock that does not time out, so the source
is not stuck, does not trap, and returns nothing else. -/

namespace IxCC.Translate

open IxCC.Src IxCC.Sem

theorem run_ok_of_evC {P : Program} {c : CId} {qs : List (Value → Prop)} {q : Value → Prop}
    {vs : List Value} (h : EvC P [] c (FunQ P qs q)) (hvs : AllR qs vs) :
    ∃ k w, run P k c vs = .ok w ∧ q w := by
  obtain ⟨k1, fv, he, hf⟩ := h
  obtain ⟨k2, w, ha, hq⟩ := FunQ.applyAll qs fv vs hf hvs
  refine ⟨k1 + k2, w, ?_, hq⟩
  rw [run_eq]
  exact bind_ok_of
    (ok_mono (c := fun k => evalConst P k [] c) (evalConst_mono P [] c) (by omega) he)
    (applyAll_ok_mono (by omega) ha)

theorem run_unique {P : Program} {c : CId} {vs : List Value} {k k' : Nat} {w : Value}
    {r : Result Value} (h : run P k c vs = .ok w) (h' : run P k' c vs = r)
    (hr : r ≠ .timeout) : r = .ok w := by
  have hk : run P k c vs ≠ .timeout := by rw [h]; intro e; cases e
  have hk' : run P k' c vs ≠ .timeout := by rw [h']; exact hr
  have := (run_mono P c vs).eq_of_ne_timeout (k := k) (k' := k') hk hk'
  rw [h, h'] at this
  exact this.symm

end IxCC.Translate

/-! ## `Nat` constructors and projections -/

namespace IxCC.Translate

open IxCC.Src IxCC.Sem

/-- The pinned `Nat.zero`: a nullary constructor that evaluates to the literal `0`. -/
def HasNatZero (P : Program) (c : Nat) : Prop :=
  P.table.resolveOf c = none ∧ (∃ sf lv ind cidx ty, P.decl? c = some (.ctor sf lv ind cidx 0 0 ty)) ∧
    P.known.natZero = some c

/-- The pinned `Nat.succ`: a unary constructor that adds one to a literal. -/
def HasNatSucc (P : Program) (c : Nat) : Prop :=
  P.table.resolveOf c = none ∧ (∃ sf lv ind cidx ty, P.decl? c = some (.ctor sf lv ind cidx 0 1 ty)) ∧
    (some c == P.known.natZero) = false ∧ P.known.natSucc = some c

/-! ### Quotients, β-redexes, weakening, primitives on literals -/

/-- The constructor of quotients. -/
def HasQuotMk (P : Program) (c : CId) : Prop :=
  P.table.resolveOf c = none ∧ ∃ lv ty, P.decl? c = some (.quot .ctor lv ty)

theorem evalConst_quotMk {P : Program} {c : CId} (hc : HasQuotMk P c) (k : Nat) (ls : Levels) :
    evalConst P k ls c = headValue P k ls (.quotMk c) := by
  obtain ⟨hres, lv, ty, hdecl⟩ := hc
  rw [evalConst_eq]
  simp only [hres, hdecl]

theorem EvC.quot_pap {P : Program} {ls : Levels} {c : CId} (hc : HasQuotMk P c) :
    EvC P ls c (PapR (.quotMk c) ls []) :=
  EvC.pap (fun k => evalConst_quotMk hc k ls) (by simp [Program.headArity])

theorem PapR.step_quot {P : Program} {c : CId} {ls : Levels} {Ss : List (Slot → Prop)}
    {fv : Value} {S : Slot → Prop} {s : Slot} (hfv : PapR (.quotMk c) ls Ss fv) (hs : S s)
    (hlt : Ss.length + 1 < 3) : AppQ P fv s (PapR (.quotMk c) ls (Ss ++ [S])) :=
  PapR.step hfv hs (Nat.lt_of_lt_of_eq hlt (by simp [Program.headArity]))

theorem PapR.fire_quot {P : Program} {c : CId} {ls : Levels} {fv : Value}
    {S1 S2 : Slot → Prop} {s : Slot} {q : Value → Prop}
    (hfv : PapR (.quotMk c) ls [S1, S2] fv) (hs : SlotQ P q s) :
    AppQ P fv s (ConR c 2 [q]) :=
  PapR.fire (S := SlotQ P q) hfv hs (by simp [Program.headArity]) fun args hargs => by
    rcases args with _ | ⟨α, _ | ⟨r, _ | ⟨a, _ | ⟨b, rest⟩⟩⟩⟩
    · simp [SlotsR] at hargs
    · simp [SlotsR] at hargs
    · simp [SlotsR] at hargs
    · simp only [List.cons_append, List.nil_append, SlotsR] at hargs
      obtain ⟨-, -, ⟨k, v, hf, hq⟩, -⟩ := hargs
      refine ⟨k, .con c ls [α, r] [v], ?_, ls, [α, r], [v], rfl, rfl, ?_⟩
      · rw [fire_quotMk]
        exact bind_ok_of hf rfl
      · simp only [AllR]
        exact ⟨hq, trivial⟩
    · simp [SlotsR] at hargs

/-- The relation of a quotient: the constructor value of a representative. -/
def QuotR.{u} {α : Sort u} (r : α → α → Prop) (R : α → Value → Prop) (x : Quot r) (v : Value) :
    Prop :=
  ∃ a, Quot.mk r a = x ∧ ∃ c, ConR c 2 [R a] v

theorem PapR.fire_quotR.{u} {P : Program} {α : Sort u} {rel : α → α → Prop}
    {R : α → Value → Prop} {a : α} {c : CId} {ls : Levels} {fv : Value} {S1 S2 : Slot → Prop}
    {s : Slot} (hfv : PapR (.quotMk c) ls [S1, S2] fv) (hs : SlotQ P (R a) s) :
    AppQ P fv s (QuotR rel R (Quot.mk rel a)) := by
  obtain ⟨k, w, hap, hw⟩ := PapR.fire_quot hfv hs
  exact ⟨k, w, hap, a, rfl, c, hw⟩

theorem Ev.mono {P : Program} {ls : Levels} {ρ : Env} {t : Term} {q q' : Value → Prop}
    (h : Ev P ls ρ t q) (hq : ∀ v, q v → q' v) : Ev P ls ρ t q' := by
  obtain ⟨k, v, he, hv⟩ := h
  exact ⟨k, v, he, hq v hv⟩

theorem EvC.mono {P : Program} {ls : Levels} {c : CId} {q q' : Value → Prop}
    (h : EvC P ls c q) (hq : ∀ v, q v → q' v) : EvC P ls c q' := by
  obtain ⟨k, v, he, hv⟩ := h
  exact ⟨k, v, he, hq v hv⟩

theorem AppQ.mono {P : Program} {fv : Value} {s : Slot} {q q' : Value → Prop}
    (h : AppQ P fv s q) (hq : ∀ v, q v → q' v) : AppQ P fv s q' := by
  obtain ⟨k, v, he, hv⟩ := h
  exact ⟨k, v, he, hq v hv⟩

theorem SlotQ.mono {P : Program} {s : Slot} {q q' : Value → Prop}
    (h : SlotQ P q s) (hq : ∀ v, q v → q' v) : SlotQ P q' s := by
  obtain ⟨k, v, he, hv⟩ := h
  exact ⟨k, v, he, hq v hv⟩

theorem SlotQ.of_ev_at {P : Program} {ls : Levels} {ρ : Env} {a : Term} {q : Value → Prop}
    {s : Slot} (hs : s = .name a ρ ls) (h : Ev P ls ρ a q) : SlotQ P q s := by
  subst hs
  exact SlotQ.of_ev h

theorem SlotQ.of_name_var {P : Program} {ls : Levels} {ρ : Env} {i : Nat} {s : Slot}
    {q : Value → Prop} (hget : ρ[i]? = some s) (hs : SlotQ P q s) :
    SlotQ P q (.name (.var i) ρ ls) :=
  SlotQ.of_ev (Ev.var hget hs)

/-- F2 inductive rule for `Nat.rec`: given `zero` satisfying `Q 0` and `succ` taking any `k` and
IH slot satisfying `Q k` to `Q (k + 1)`, firing `Nat.rec` on `.lit n` produces a value satisfying
`Q n`. -/
theorem fire_nat_rec {P : Program} {r ind : Nat} {rules : List Rule}
    (hc : HasRec P r ind 0 1 2 0 rules) (hn : HasNat P ind)
    (lsC : Levels) (Q : Nat → Value → Prop)
    {rule0 rule1 : Rule}
    (hrule0 : rules[0]? = some rule0)
    (hp0 : peelLams 3 rule0.rhs = some (.var 1))
    {us_r : List Ixon.Univ} {m0 : Mode} {r_k r_ih r0 r1 r2 r3 : Rel}
    (hrule1 : rules[1]? = some rule1)
    (hp1 : peelLams 4 rule1.rhs = some
      (.app (.app (.var 1) (.var 0) .strict r_k)
        (.app (.app (.app (.app (.const r us_r) (.var 3) m0 r0)
          (.var 2) .byName r1) (.var 1) .byName r2) (.var 0) .strict r3)
        .byName r_ih))
    (hus : us_r.map (evalUniv lsC) = lsC)
    (hrk : r_k.irrAt lsC = false) (hrih : r_ih.irrAt lsC = false)
    (hr0 : r0.irrAt lsC = true) (hr1 : r1.irrAt lsC = false)
    (hr2 : r2.irrAt lsC = false) (hr3 : r3.irrAt lsC = false) :
    ∀ (n : Nat) (sMot sZero sSucc : Slot),
      SlotQ P (Q 0) sZero →
      SlotQ P (fun fv => ∀ (k : Nat) (sk : Slot), SlotQ P (RNat k) sk →
        AppQ P fv sk (fun fv' => ∀ (sih : Slot), SlotQ P (Q k) sih →
          AppQ P fv' sih (Q (k + 1)))) sSucc →
      ∀ (sMaj : Slot), SlotQ P (RNat n) sMaj →
      ∃ k w, fire P k (.recr r) lsC [sMot, sZero, sSucc, sMaj] = .ok w ∧ Q n w := by
  intro n
  induction n with
  | zero =>
    intro sMot sZero sSucc hZero _ sMaj hMaj
    refine rec_fire hc (j := 0) (qs := []) (q := Q 0) lsC [sMot, sZero, sSucc, sMaj]
      (by simp only [List.length_cons, List.length_nil]; decide)
      (MajorSel.nat_zero hn hMaj) hrule0 hp0 ?_
    exact Ev.var (i := 1) (s := sZero) rfl hZero
  | succ k ih =>
    intro sMot sZero sSucc hZero hSucc sMaj hMaj
    refine rec_fire hc (j := 1) (qs := [RNat k]) (q := Q (k + 1)) lsC [sMot, sZero, sSucc, sMaj]
      (by simp only [List.length_cons, List.length_nil]; decide)
      (MajorSel.nat_succ hn hMaj) hrule1 hp1 ?_
    intro sk hsk
    have hRec : Ev P lsC [sk, sSucc, sZero, sMot]
        (.app (.app (.app (.app (.const r us_r) (.var 3) m0 r0)
          (.var 2) .byName r1) (.var 1) .byName r2) (.var 0) .strict r3) (Q k) := by
      have h0 : Ev P lsC [sk, sSucc, sZero, sMot] (.const r us_r) (PapR (.recr r) lsC []) := by
        have hc0 : EvC P (us_r.map (evalUniv lsC)) r (PapR (.recr r) lsC []) := by
          rw [hus]; exact EvC.rec_pap (ls := lsC) hc
        exact Ev.const hc0
      have h1 : Ev P lsC [sk, sSucc, sZero, sMot]
          (.app (.const r us_r) (.var 3) m0 r0) (PapR (.recr r) lsC [fun _ => True]) :=
        Ev.app_irr hr0 h0 fun _ hfv =>
          PapR.step_rec hc hfv (S := fun _ => True) True.intro (by decide)
      have h2 : Ev P lsC [sk, sSucc, sZero, sMot]
          (.app (.app (.const r us_r) (.var 3) m0 r0) (.var 2) .byName r1)
          (PapR (.recr r) lsC [fun _ => True, SlotQ P (Q 0)]) :=
        Ev.app_byName hr1 h1 fun _ hfv =>
          PapR.step_rec hc hfv (S := SlotQ P (Q 0))
            (SlotQ.of_name_var (i := 2) (s := sZero) rfl hZero) (by decide)
      have h3 : Ev P lsC [sk, sSucc, sZero, sMot]
          (.app (.app (.app (.const r us_r) (.var 3) m0 r0) (.var 2) .byName r1)
            (.var 1) .byName r2)
          (PapR (.recr r) lsC [fun _ => True, SlotQ P (Q 0),
            SlotQ P (fun fv => ∀ (m : Nat) (sm : Slot), SlotQ P (RNat m) sm →
              AppQ P fv sm (fun fv' => ∀ (sih : Slot), SlotQ P (Q m) sih →
                AppQ P fv' sih (Q (m + 1))))]) :=
        Ev.app_byName hr2 h2 fun _ hfv =>
          PapR.step_rec hc hfv
            (S := SlotQ P (fun fv => ∀ (m : Nat) (sm : Slot), SlotQ P (RNat m) sm →
              AppQ P fv sm (fun fv' => ∀ (sih : Slot), SlotQ P (Q m) sih →
                AppQ P fv' sih (Q (m + 1)))))
            (SlotQ.of_name_var (i := 1) (s := sSucc) rfl hSucc)
            (by simp only [List.length_cons, List.length_nil]; decide)
      have hargK : Ev P lsC [sk, sSucc, sZero, sMot] (.var 0) (RNat k) :=
        Ev.var (i := 0) (s := sk) rfl hsk
      exact Ev.app_strict hr3 h3 hargK fun _ hfv _ hav =>
        PapR.fire_rec hc hfv (S := SlotQ P (RNat k)) (SlotQ.of_val hav)
          (by simp only [List.length_cons, List.length_nil])
          fun s0 _ s1 hs1 s2 hs2 s3 hs3 => ih s0 s1 s2 hs1 hs2 s3 hs3
    have hFn : Ev P lsC [sk, sSucc, sZero, sMot] (.var 1)
        (fun fv => ∀ (m : Nat) (sm : Slot), SlotQ P (RNat m) sm →
          AppQ P fv sm (fun fv' => ∀ (sih : Slot), SlotQ P (Q m) sih →
            AppQ P fv' sih (Q (m + 1)))) :=
      Ev.var (i := 1) (s := sSucc) rfl hSucc
    have hAppK : Ev P lsC [sk, sSucc, sZero, sMot] (.app (.var 1) (.var 0) .strict r_k)
        (fun fv' => ∀ (sih : Slot), SlotQ P (Q k) sih → AppQ P fv' sih (Q (k + 1))) :=
      Ev.app_strict hrk hFn (Ev.var (i := 0) (s := sk) rfl hsk) fun _ hfv av hav =>
        hfv k (.val av) (SlotQ.of_val hav)
    exact Ev.app_byName hrih hAppK fun _ hfv' =>
      hfv' _ (SlotQ.of_ev hRec)

/-- Curried `EvC` rule for `Nat.rec`: supports under-saturated (`3` args), saturated (`4` args),
and over-saturated (`≥ 5` args, e.g. function-valued motives such as `Nat.log2`) calls uniformly. -/
theorem EvC.nat_rec {P : Program} {r ind : Nat} {rules : List Rule}
    (hc : HasRec P r ind 0 1 2 0 rules) (hn : HasNat P ind)
    (lsC : Levels) (Q : Nat → Value → Prop)
    {rule0 rule1 : Rule}
    (hrule0 : rules[0]? = some rule0)
    (hp0 : peelLams 3 rule0.rhs = some (.var 1))
    {us_r : List Ixon.Univ} {m0 : Mode} {r_k r_ih r0 r1 r2 r3 : Rel}
    (hrule1 : rules[1]? = some rule1)
    (hp1 : peelLams 4 rule1.rhs = some
      (.app (.app (.var 1) (.var 0) .strict r_k)
        (.app (.app (.app (.app (.const r us_r) (.var 3) m0 r0)
          (.var 2) .byName r1) (.var 1) .byName r2) (.var 0) .strict r3)
        .byName r_ih))
    (hus : us_r.map (evalUniv lsC) = lsC)
    (hrk : r_k.irrAt lsC = false) (hrih : r_ih.irrAt lsC = false)
    (hr0 : r0.irrAt lsC = true) (hr1 : r1.irrAt lsC = false)
    (hr2 : r2.irrAt lsC = false) (hr3 : r3.irrAt lsC = false) :
    EvC P lsC r (fun fv0 =>
      ∀ (sMot : Slot), SlotQ P RAny sMot →
        AppQ P fv0 sMot (fun fv1 =>
          ∀ (sZero : Slot), SlotQ P (Q 0) sZero →
            AppQ P fv1 sZero (fun fv2 =>
              ∀ (sSucc : Slot), SlotQ P (fun fv =>
                  ∀ (k : Nat) (sk : Slot), SlotQ P (RNat k) sk →
                    AppQ P fv sk (fun fv' => ∀ (sih : Slot), SlotQ P (Q k) sih →
                      AppQ P fv' sih (Q (k + 1)))) sSucc →
                AppQ P fv2 sSucc (fun fv3 =>
                  ∀ (n : Nat) (sMaj : Slot), SlotQ P (RNat n) sMaj →
                    AppQ P fv3 sMaj (Q n))))) := by
  refine EvC.mono (EvC.rec_pap (ls := lsC) hc) fun _ h0 => ?_
  intro _ _
  refine AppQ.mono (PapR.step_rec hc h0 (S := fun _ => True) True.intro (by decide)) fun _ h1 => ?_
  intro _ hZero
  refine AppQ.mono (PapR.step_rec hc h1 (S := SlotQ P (Q 0)) hZero (by decide)) fun _ h2 => ?_
  intro _ hSucc
  refine AppQ.mono (PapR.step_rec hc h2
    (S := SlotQ P (fun fv => ∀ (k : Nat) (sk : Slot), SlotQ P (RNat k) sk →
      AppQ P fv sk (fun fv' => ∀ (sih : Slot), SlotQ P (Q k) sih →
        AppQ P fv' sih (Q (k + 1))))) hSucc
    (by simp only [List.length_append, List.length_cons, List.length_nil]; decide)) fun _ h3 => ?_
  intro n _ hMaj
  exact PapR.fire_rec hc h3 (S := SlotQ P (RNat n)) hMaj
    (by simp only [List.length_append, List.length_cons, List.length_nil]; try decide)
    fun sm _ sz hz ss hs smaj hmaj =>
      fire_nat_rec hc hn lsC Q hrule0 hp0 hrule1 hp1 hus hrk hrih hr0 hr1 hr2 hr3
        n sm sz ss hz hs smaj hmaj

/-- A β-redex with a strict relevant argument. -/
theorem Ev.beta_strict {P : Program} {ls : Levels} {ρ : Env} {b : Binder} {d body a : Term}
    {r : Rel} {qa q : Value → Prop} (hr : r.irrAt ls = false)
    (hb : b.propWhen.allowsBeta ls = true) (ha : Ev P ls ρ a qa)
    (hbody : ∀ s, SlotQ P qa s → Ev P ls (s :: ρ) body q) :
    Ev P ls ρ (.app (.lam b d body) a .strict r) q :=
  Ev.app_strict (qf := fun fv => fv = .clo b d body ρ ls) hr (Ev.lam rfl) ha
    fun fv hfv av hav => by
      have hfv' : fv = .clo b d body ρ ls := hfv
      subst hfv'
      exact AppQ.clo hb (hbody (.val av) (SlotQ.of_val hav))

/-- A β-redex with a by-name relevant argument. -/
theorem Ev.beta_byName {P : Program} {ls : Levels} {ρ : Env} {b : Binder} {d body a : Term}
    {r : Rel} {qa q : Value → Prop} (hr : r.irrAt ls = false)
    (hb : b.propWhen.allowsBeta ls = true) (ha : Ev P ls ρ a qa)
    (hbody : ∀ s, SlotQ P qa s → Ev P ls (s :: ρ) body q) :
    Ev P ls ρ (.app (.lam b d body) a .byName r) q :=
  Ev.app_byName (qf := fun fv => fv = .clo b d body ρ ls) hr (Ev.lam rfl)
    fun fv hfv => by
      have hfv' : fv = .clo b d body ρ ls := hfv
      subst hfv'
      exact AppQ.clo hb (hbody (.name a ρ ls) (SlotQ.of_ev ha))

/-- A β-redex with an erased (irrelevant) argument. -/
theorem Ev.beta_irr {P : Program} {ls : Levels} {ρ : Env} {b : Binder} {d body a : Term}
    {m : Mode} {r : Rel} {q : Value → Prop} (hr : r.irrAt ls = true)
    (hb : b.propWhen.allowsBeta ls = true)
    (hbody : ∀ s, SlotQ P RAny s → Ev P ls (s :: ρ) body q) :
    Ev P ls ρ (.app (.lam b d body) a m r) q :=
  Ev.app_irr (qf := fun fv => fv = .clo b d body ρ ls) hr (Ev.lam rfl)
    fun fv hfv => by
      have hfv' : fv = .clo b d body ρ ls := hfv
      subst hfv'
      exact AppQ.clo hb (hbody (.val (.irr (some a) ρ ls)) (SlotQ.any _))

/-! ### Slot predicates

`FunQ` and `BodyOK` constrain each argument slot by a value predicate: the slot must evaluate.
Two uses need less or more than that. An argument the body never forces (an induction
hypothesis under a recursor whose minor ignores it) needs no constraint at all; a by-name
argument that is sound only in the case that forces it (a minor passed to a function that
matches) is known by what it is, a thunk of a given term, and is evaluated where it is forced.
`FunS` and `BodyS` take a predicate on the slot itself. -/

/-- A function value that, applied to slots satisfying `Ss` in turn, gives a value satisfying
`q`. -/
def FunS (P : Program) : List (Slot → Prop) → (Value → Prop) → Value → Prop
  | [], q, fv => q fv
  | S :: Ss, q, fv => ∀ s, S s → ∃ k w, apply P k fv s = .ok w ∧ FunS P Ss q w

/-- The obligation of a body under binders whose slots satisfy `Ss` (outermost first). -/
def BodyS (P : Program) (ls : Levels) (q : Value → Prop) (inner : Term) :
    List (Slot → Prop) → Env → Prop
  | [], ρ => ∃ k w, eval P k ls ρ inner = .ok w ∧ q w
  | S :: Ss, ρ => ∀ s, S s → BodyS P ls q inner Ss (s :: ρ)

theorem FunS.of_body {P : Program} {ls : Levels} {q : Value → Prop} {inner : Term} :
    ∀ (Ss : List (Slot → Prop)) (t : Term) (ρ : Env), peelBeta ls Ss.length t = some inner →
      BodyS P ls q inner Ss ρ → ∃ k fv, eval P k ls ρ t = .ok fv ∧ FunS P Ss q fv
  | [], t, ρ, hp, hb => by
    have ht : t = inner := by simpa [peelBeta] using hp
    subst ht
    simpa [BodyS, FunS] using hb
  | S :: Ss, t, ρ, hp, hb => by
    cases t with
    | lam b d t' =>
      simp only [List.length_cons, peelBeta] at hp
      split at hp
      · next hbeta =>
        refine ⟨0, .clo b d t' ρ ls, eval_lam P 0 ls ρ b d t', ?_⟩
        simp only [FunS]
        intro s hs
        simp only [BodyS] at hb
        obtain ⟨k, fv, he, hf⟩ := FunS.of_body Ss t' (s :: ρ) hp (hb s hs)
        refine ⟨k + 1, fv, ?_, hf⟩
        rw [apply_clo, ite_eq_left hbeta]
        exact he
      · cases hp
    | _ => simp [peelBeta] at hp

theorem EvC.of_eqn_satS {P : Program} {ls : Levels} {c : CId} {body inner : Term}
    {Ss : List (Slot → Prop)} {q : Value → Prop} (hd : HasEqn P c body)
    (hp : peelBeta ls Ss.length body = some inner) (hb : BodyS P ls q inner Ss []) :
    EvC P ls c (FunS P Ss q) :=
  EvC.of_eqn hd (FunS.of_body Ss body [] hp hb)

theorem EvC.of_def_satS {P : Program} {ls : Levels} {c : CId} {body inner : Term}
    {Ss : List (Slot → Prop)} {q : Value → Prop} (hd : HasDef P c body)
    (hp : peelBeta ls Ss.length body = some inner) (hb : BodyS P ls q inner Ss []) :
    EvC P ls c (FunS P Ss q) :=
  EvC.of_def hd (FunS.of_body Ss body [] hp hb)

/-- A by-name slot holding λs, from the body's obligation under slot predicates. -/
theorem SlotQ.of_bodyS {P : Program} {ls : Levels} {ρ : Env} {t inner : Term}
    {Ss : List (Slot → Prop)} {q : Value → Prop} {s : Slot} (hs : s = .name t ρ ls)
    (hp : peelBeta ls Ss.length t = some inner) (hb : BodyS P ls q inner Ss ρ) :
    SlotQ P (FunS P Ss q) s := by
  subst hs
  exact SlotQ.of_ev (FunS.of_body Ss t ρ hp hb)

/-- One argument of a `FunS` value. -/
theorem FunS.app {P : Program} {S : Slot → Prop} {Ss : List (Slot → Prop)} {q : Value → Prop}
    {fv : Value} {s : Slot} (h : FunS P (S :: Ss) q fv) (hs : S s) :
    AppQ P fv s (FunS P Ss q) := by
  simp only [FunS] at h
  exact h s hs

theorem FunS.nil {P : Program} {q : Value → Prop} {fv : Value} (h : FunS P [] q fv) : q fv := by
  simpa [FunS] using h

/-- Strong induction on a natural number, for the joint statement of a recursive cycle. -/
theorem nat_strong {C : Nat → Prop} (h : ∀ n, (∀ m, m < n → C m) → C n) : ∀ n, C n := by
  intro n
  have aux : ∀ k, ∀ m, m < k → C m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      refine h m (fun j hj => ih j ?_)
      exact Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm)
  exact aux (n + 1) n (Nat.lt_succ_self n)

/-! ### A recursor of subsingleton kind (`Eq.rec`)

At levels where its condition holds, the recursor does not look at its major: rule F3 runs the
first rule's body under the parameters, motives and minors (and fields read off the indices; here
the case without fields, which is `Eq.rec`'s). -/

/-- A recursor whose kind is subsingleton elimination. -/
def HasRecSub (P : Program) (r ind np nmot nmin ni : Nat) (rules : List Rule) (w : PropWhen)
    (srcs : List FieldSrc) : Prop :=
  P.table.resolveOf r = none ∧
    (∃ sf kk lv ty, P.decl? r = some (.recr sf kk lv np nmot nmin ni ind rules ty)) ∧
    P.table.recKindOf r = some (.subsingleton w srcs)

theorem evalConst_recrS {P : Program} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    {w : PropWhen} {srcs : List FieldSrc} (hc : HasRecSub P r ind np nmot nmin ni rules w srcs)
    (k : Nat) (ls : Levels) : evalConst P k ls r = headValue P k ls (.recr r) := by
  obtain ⟨hres, ⟨sf, kk, lv, ty, hdecl⟩, -⟩ := hc
  rw [evalConst_eq]
  simp only [hres, hdecl]

theorem headArity_recrS {P : Program} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    {w : PropWhen} {srcs : List FieldSrc} (hc : HasRecSub P r ind np nmot nmin ni rules w srcs) :
    P.headArity (.recr r) = np + nmot + nmin + ni + 1 := by
  obtain ⟨-, ⟨sf, kk, lv, ty, hdecl⟩, -⟩ := hc
  simp [Program.headArity, hdecl, Decl.recArity]

theorem EvC.recS_pap {P : Program} {ls : Levels} {r ind np nmot nmin ni : Nat}
    {rules : List Rule} {w : PropWhen} {srcs : List FieldSrc}
    (hc : HasRecSub P r ind np nmot nmin ni rules w srcs) : EvC P ls r (PapR (.recr r) ls []) :=
  EvC.pap (fun k => evalConst_recrS hc k ls) (by rw [headArity_recrS hc]; omega)

theorem PapR.step_recS {P : Program} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    {w : PropWhen} {srcs : List FieldSrc} (hc : HasRecSub P r ind np nmot nmin ni rules w srcs)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    (hfv : PapR (.recr r) ls Ss fv) (hs : S s)
    (hlt : Ss.length + 1 < np + nmot + nmin + ni + 1) :
    AppQ P fv s (PapR (.recr r) ls (Ss ++ [S])) :=
  PapR.step hfv hs (by rw [headArity_recrS hc]; exact hlt)

theorem PapR.fire_recS {P : Program} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    {w : PropWhen} {srcs : List FieldSrc} (hc : HasRecSub P r ind np nmot nmin ni rules w srcs)
    {ls : Levels} {Ss : List (Slot → Prop)} {fv : Value} {S : Slot → Prop} {s : Slot}
    {q : Value → Prop} (hfv : PapR (.recr r) ls Ss fv) (hs : S s)
    (heq : Ss.length + 1 = np + nmot + nmin + ni + 1)
    (hfire : FireOK (Ss ++ [S])
      (fun args => ∃ k w, IxCC.Src.fire P k (.recr r) ls args = Result.ok w ∧ q w)) :
    AppQ P fv s q :=
  PapR.fire hfv hs (by rw [headArity_recrS hc]; exact heq) fun args hargs =>
    FireOK.apply _ _ args hfire hargs

/-- F3 without fields: the first rule's body under the parameters, motives and minors. -/
theorem rec_fire_sub0 {P : Program} {r ind np nmot nmin ni : Nat} {rules : List Rule}
    {w : PropWhen} (hc : HasRecSub P r ind np nmot nmin ni rules w []) {q : Value → Prop}
    (ls : Levels) (args : List Slot) (hw : w.holds ls = true) {rule : Rule}
    (hrule : rules[0]? = some rule) {body : Term}
    (hpeel : peelLams (np + nmot + nmin) rule.rhs = some body)
    (hlen : np + nmot + nmin ≤ args.length)
    (hbody : ∃ k v, eval P k ls (args.take (np + nmot + nmin)).reverse body = .ok v ∧ q v) :
    ∃ k v, fire P k (.recr r) ls args = .ok v ∧ q v := by
  obtain ⟨hres, ⟨sf, kk, lv, ty, hdecl⟩, hkind⟩ := hc
  obtain ⟨k, v, hev, hq⟩ := hbody
  have hk : (P.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w []) := by
    rw [hkind]; simp [RecKind.atLevels, hw]
  have hlen' : (args.take (np + nmot + nmin)).length = np + nmot + nmin := by
    rw [List.length_take]; omega
  refine ⟨k + 1, v, ?_, hq⟩
  rw [fire_recr, later_succ]
  simp only [hdecl, hk, recChosen, List.map_nil]
  refine bind_ok_of rfl ?_
  simp only [hrule, List.append_nil, hlen', hpeel]
  exact hev

/-! ### Word operations

A word is, to SrcEval, the tower `UIntN.ofBitVec (BitVec.ofFin (Fin.mk n _))` of the pinned
constructors around a literal below the width's size; that is also what the relation generated
for `UIntN` says, with these constructors' numbers. An operation's row carries the numbers. -/

/-- A word operation's table row, with the pinned constructors of its width and of its result's
width. -/
def HasWord (P : Program) (c : CId) (w : Width) (op : WordOp) (cU cBV cFin cU' : Nat) : Prop :=
  (∃ thm, P.table.resolveOf c = some (.word w op thm)) ∧
    P.wordCtor? w = some cU ∧ P.known.bitVecOfFin = some cBV ∧ P.known.finMk = some cFin ∧
    P.wordCtor? (op.resultWidth w) = some cU'

/-- A word value: the tower around the number `n`. -/
def WordR (cU cBV cFin : Nat) (n : Nat) (v : Value) : Prop :=
  ∃ ls1 ls2 p2 ls3 p3 x,
    v = .con cU ls1 [] [.con cBV ls2 [p2] [.con cFin ls3 [p3] [.lit n, x]]]

theorem AllR.one {q : Value → Prop} : ∀ {fs : List Value}, AllR [q] fs → ∃ v, fs = [v] ∧ q v
  | [], h => by simp [AllR] at h
  | [v], h => ⟨v, rfl, by simpa [AllR] using h⟩
  | _ :: _ :: _, h => by simp [AllR] at h

theorem AllR.two {q1 q2 : Value → Prop} :
    ∀ {fs : List Value}, AllR [q1, q2] fs → ∃ v1 v2, fs = [v1, v2] ∧ q1 v1 ∧ q2 v2
  | [], h => by simp [AllR] at h
  | [_], h => by simp [AllR] at h
  | [v1, v2], h => ⟨v1, v2, rfl, by simpa [AllR] using h⟩
  | _ :: _ :: _ :: _, h => by simp [AllR] at h

theorem length_one {α : Type} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => by simp at h
  | _ :: _ :: _, h => by simp at h

/-- The generated relation of a word type, unfolded at a value, is the tower. -/
theorem WordR.of_tower {cU cBV cFin n : Nat} {v : Value}
    (h : ConR cU 0 [ConR cBV 1 [ConR cFin 1 [RNat n, RAny]]] v) : WordR cU cBV cFin n v := by
  obtain ⟨ls1, ps1, fs1, rfl, hp1, ha1⟩ := h
  obtain ⟨v1, rfl, ⟨ls2, ps2, fs2, rfl, hp2, ha2⟩⟩ := AllR.one ha1
  obtain ⟨v2, rfl, ⟨ls3, ps3, fs3, rfl, hp3, ha3⟩⟩ := AllR.one ha2
  obtain ⟨x1, x2, rfl, hx1, -⟩ := AllR.two ha3
  have e1 : ps1 = [] := List.eq_nil_of_length_eq_zero hp1
  obtain ⟨p2, rfl⟩ := length_one hp2
  obtain ⟨p3, rfl⟩ := length_one hp3
  have e2 : x1 = .lit n := hx1
  subst e1 e2
  exact ⟨ls1, ls2, p2, ls3, p3, x2, rfl⟩

theorem WordR.to_tower {cU cBV cFin n : Nat} {v : Value} (h : WordR cU cBV cFin n v) :
    ConR cU 0 [ConR cBV 1 [ConR cFin 1 [RNat n, RAny]]] v := by
  obtain ⟨ls1, ls2, p2, ls3, p3, x, rfl⟩ := h
  refine ⟨ls1, [], _, rfl, rfl, ?_⟩
  simp only [AllR]
  refine ⟨⟨ls2, [p2], _, rfl, rfl, ?_⟩, trivial⟩
  simp only [AllR]
  refine ⟨⟨ls3, [p3], _, rfl, rfl, ?_⟩, trivial⟩
  simp [AllR, RNat, RAny]

theorem asWord_of {P : Program} {w : Width} {cU cBV cFin n : Nat} {v : Value}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (h : WordR cU cBV cFin n v) (hn : n < w.size) :
    P.asWord? w v = some n := by
  obtain ⟨ls1, ls2, p2, ls3, p3, x, rfl⟩ := h
  simp [Program.asWord?, hU, hB, hF, hn]

theorem mkWord_of {P : Program} {w : Width} {cU cBV cFin : Nat}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (n : Nat) :
    ∃ v, P.mkWord? w n = some v ∧ WordR cU cBV cFin n v := by
  refine ⟨.con cU [] [] [.con cBV [] [.val (.lit w.bits)]
    [.con cFin [] [.val (.lit w.size)] [.lit n, .irr none [] []]]], ?_,
    [], [], _, [], _, _, rfl⟩
  simp [Program.mkWord?, hU, hB, hF]

theorem wordValue_toNat {P : Program} {w : Width} {cU cBV cFin n : Nat} {v : Value}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (h : WordR cU cBV cFin n v) (hn : n < w.size) :
    P.wordValue w .toNat [v] = .ok (.lit n) := by
  have ha := asWord_of hU hB hF h hn
  obtain ⟨ls1, ls2, p2, ls3, p3, x, rfl⟩ := h
  simp [Program.wordValue, WordOp.arity, ha, WordOp.eval, Program.wordResult]

theorem wordValue_ofNat {P : Program} {w : Width} {cU cBV cFin : Nat}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (n : Nat) :
    ∃ r, P.wordValue w .ofNat [.lit n] = .ok r ∧ WordR cU cBV cFin (n % w.size) r := by
  obtain ⟨r, hr, hw⟩ := mkWord_of hU hB hF (n % w.size)
  refine ⟨r, ?_, hw⟩
  simp [Program.wordValue, WordOp.arity, WordOp.eval, Program.wordResult, hr, Result.ofOption]

theorem wordValue_convert {P : Program} {w w' : Width} {cU cBV cFin cU' n : Nat} {v : Value}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (hU' : P.wordCtor? w' = some cU')
    (h : WordR cU cBV cFin n v) (hn : n < w.size) (hle : w.bits ≤ w'.bits) :
    ∃ r, P.wordValue w (.convert w') [v] = .ok r ∧ WordR cU' cBV cFin n r := by
  have ha := asWord_of hU hB hF h hn
  obtain ⟨r, hr, hw⟩ := mkWord_of hU' hB hF n
  obtain ⟨ls1, ls2, p2, ls3, p3, x, rfl⟩ := h
  refine ⟨r, ?_, hw⟩
  simp [Program.wordValue, WordOp.arity, ha, WordOp.eval, Program.wordResult, hle, hr,
    Result.ofOption]

theorem wordValue_convert_narrow {P : Program} {w w' : Width} {cU cBV cFin cU' n : Nat} {v : Value}
    (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (hU' : P.wordCtor? w' = some cU')
    (h : WordR cU cBV cFin n v) (hn : n < w.size) (hgt : ¬ w.bits ≤ w'.bits) :
    ∃ r, P.wordValue w (.convert w') [v] = .ok r ∧ WordR cU' cBV cFin (n % w'.size) r := by
  have ha := asWord_of hU hB hF h hn
  obtain ⟨r, hr, hw⟩ := mkWord_of hU' hB hF (n % w'.size)
  obtain ⟨ls1, ls2, p2, ls3, p3, x, rfl⟩ := h
  refine ⟨r, ?_, hw⟩
  simp [Program.wordValue, WordOp.arity, ha, WordOp.eval, Program.wordResult, hgt, hr,
    Result.ofOption]

theorem wordValue_bin {P : Program} {w : Width} {op : WordOp} {cU cBV cFin a b m : Nat}
    {va vb : Value} (hU : P.wordCtor? w = some cU) (hB : P.known.bitVecOfFin = some cBV)
    (hF : P.known.finMk = some cFin) (har : op.arity = 2)
    (ha : WordR cU cBV cFin a va) (hb : WordR cU cBV cFin b vb) (hla : a < w.size)
    (hlb : b < w.size) (hev : op.eval w a b = .word w m) :
    ∃ r, P.wordValue w op [va, vb] = .ok r ∧ WordR cU cBV cFin m r := by
  obtain ⟨r, hr, hw⟩ := mkWord_of hU hB hF m
  refine ⟨r, ?_, hw⟩
  simp [Program.wordValue, har, asWord_of hU hB hF ha hla, asWord_of hU hB hF hb hlb, hev,
    Program.wordResult, hr, Result.ofOption]

theorem evalConst_word {P : Program} {c : CId} {w : Width} {op : WordOp}
    (hp : ∃ thm, P.table.resolveOf c = some (.word w op thm)) (k : Nat) (ls : Levels) :
    evalConst P k ls c = headValue P k ls (.word w op) := by
  obtain ⟨thm, hp⟩ := hp
  rw [evalConst_eq]
  simp only [hp]

/-- A unary word operation, as a function of one argument. -/
theorem EvC.word1 {P : Program} {ls : Levels} {c : CId} {w : Width} {op : WordOp}
    (hp : ∃ thm, P.table.resolveOf c = some (.word w op thm)) (har : op.arity = 1)
    {α : Type} {qa q : α → Value → Prop}
    (hres : ∀ x v, qa x v → ∃ r, P.wordValue w op [v] = .ok r ∧ q x r) :
    EvC P ls c (fun fv => ∀ (x : α) (s : Slot), SlotQ P (qa x) s → AppQ P fv s (q x)) := by
  have hndw : (w == .w64 && op.isDivWide) = false := by
    cases op <;> cases w <;> simp [WordOp.arity, WordOp.isDivWide] at har ⊢
  have har' : P.headArity (.word w op) = 1 := by
    simp [Program.headArity, WordOp.srcArity, hndw, har]
  refine ⟨0, .pap (.word w op) ls [], ?_, ?_⟩
  · rw [evalConst_word hp, headValue_pos (by rw [har']; decide)]
  · intro x s hs
    obtain ⟨k1, v1, hf1, hv1⟩ := hs
    obtain ⟨r, hr, hq⟩ := hres x v1 hv1
    have hfa : forceAll P k1 [s] = .ok [v1] := by
      rw [forceAll_cons, forceAll_nil]
      exact bind_ok_of hf1 rfl
    have hlen' : (([] : List Slot) ++ [s]).length = P.headArity (.word w op) := by simp [har']
    refine ⟨k1, r, ?_, hq⟩
    rw [apply_pap_fire hlen', fire_word]
    simp only [List.nil_append, Program.wordForceSlots, hndw, Bool.false_eq_true, ↓reduceIte]
    exact bind_ok_of hfa hr

/-- A binary word operation, as a curried function. -/
theorem EvC.word2 {P : Program} {ls : Levels} {c : CId} {w : Width} {op : WordOp}
    (hp : ∃ thm, P.table.resolveOf c = some (.word w op thm)) (har : op.arity = 2)
    {α β : Type} {qa : α → Value → Prop} {qb : β → Value → Prop} {q : α → β → Value → Prop}
    (hres : ∀ x y va vb, qa x va → qb y vb → ∃ r, P.wordValue w op [va, vb] = .ok r ∧ q x y r) :
    EvC P ls c (fun fv => ∀ (x : α) (s : Slot), SlotQ P (qa x) s →
      AppQ P fv s (fun fv' => ∀ (y : β) (s' : Slot), SlotQ P (qb y) s' →
        AppQ P fv' s' (q x y))) := by
  have hndw : (w == .w64 && op.isDivWide) = false := by
    cases op <;> cases w <;> simp [WordOp.arity, WordOp.isDivWide] at har ⊢
  have har' : P.headArity (.word w op) = 2 := by
    simp [Program.headArity, WordOp.srcArity, hndw, har]
  refine ⟨0, .pap (.word w op) ls [], ?_, ?_⟩
  · rw [evalConst_word hp, headValue_pos (by rw [har']; decide)]
  · intro x s hs
    obtain ⟨k1, v1, hf1, hv1⟩ := hs
    refine ⟨0, .pap (.word w op) ls [s], apply_pap_more (by simp [har']), ?_⟩
    intro y s' hs'
    obtain ⟨k2, v2, hf2, hv2⟩ := hs'
    obtain ⟨r, hr, hq⟩ := hres x y v1 v2 hv1 hv2
    have hfa : forceAll P (k1 + k2) [s, s'] = .ok [v1, v2] := by
      rw [forceAll_cons, forceAll_cons, forceAll_nil]
      exact bind_ok_of (force_ok_mono (by omega) hf1)
        (bind_ok_of (bind_ok_of (force_ok_mono (by omega) hf2) rfl) rfl)
    have hlen' : ([s] ++ [s']).length = P.headArity (.word w op) := by simp [har']
    refine ⟨k1 + k2, r, ?_, hq⟩
    rw [apply_pap_fire hlen', fire_word]
    simp only [List.singleton_append, Program.wordForceSlots, hndw, Bool.false_eq_true, ↓reduceIte]
    exact bind_ok_of hfa hr

theorem primValue_nat {P : Program} {op : PrimOp} {f : Nat → Nat → Nat} (har : op.arity = 2)
    (hres : ∀ a b, op.eval2 a b = .nat (f a b)) (a b : Nat) :
    primValue P op [.lit a, .lit b] = .ok (.lit (f a b)) := by
  simp [primValue, litArgs, PrimOp.evalLits, har, hres]

theorem primValue_bool {P : Program} {ct cf : Nat} (hb : HasBool P ct cf) {op : PrimOp}
    {f : Nat → Nat → Bool} (har : op.arity = 2) (hres : ∀ a b, op.eval2 a b = .bool (f a b))
    (a b : Nat) :
    primValue P op [.lit a, .lit b] = .ok (.con (if f a b then ct else cf) [] [] []) := by
  obtain ⟨ht, hf⟩ := hb
  cases h : f a b <;>
    simp [primValue, litArgs, PrimOp.evalLits, har, hres, Program.boolValue, h, ht, hf]

theorem natBeq_eq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases h1 : Nat.beq a b <;> cases h2 : (a == b)
  · rfl
  · exact absurd (eq_of_beq h2) (Nat.ne_of_beq_eq_false h1)
  · have := Nat.eq_of_beq_eq_true h1
    subst this
    simp at h2
  · rfl

theorem eval2_add (a b : Nat) : PrimOp.eval2 .add a b = .nat (Nat.add a b) := rfl
theorem eval2_sub (a b : Nat) : PrimOp.eval2 .sub a b = .nat (Nat.sub a b) := rfl
theorem eval2_mul (a b : Nat) : PrimOp.eval2 .mul a b = .nat (Nat.mul a b) := rfl
theorem eval2_pow (a b : Nat) : PrimOp.eval2 .pow a b = .nat (Nat.pow a b) := rfl
theorem eval2_gcd (a b : Nat) : PrimOp.eval2 .gcd a b = .nat (Nat.gcd a b) := rfl
theorem eval2_land (a b : Nat) : PrimOp.eval2 .land a b = .nat (Nat.land a b) := rfl
theorem eval2_lor (a b : Nat) : PrimOp.eval2 .lor a b = .nat (Nat.lor a b) := rfl
theorem eval2_xor (a b : Nat) : PrimOp.eval2 .xor a b = .nat (Nat.xor a b) := rfl

theorem eval2_div (a b : Nat) : PrimOp.eval2 .div a b = .nat (Nat.div a b) := by
  show PrimResult.nat (if b == 0 then 0 else a / b) = .nat (a / b)
  by_cases h : b = 0
  · subst h; simp
  · simp [h]

theorem eval2_mod (a b : Nat) : PrimOp.eval2 .mod a b = .nat (Nat.mod a b) := by
  show PrimResult.nat (if b == 0 then a else a % b) = .nat (a % b)
  by_cases h : b = 0
  · subst h; simp
  · simp [h]

theorem eval2_shiftLeft (a b : Nat) :
    PrimOp.eval2 .shiftLeft a b = .nat (Nat.shiftLeft a b) := by
  show PrimResult.nat (a * 2 ^ b) = .nat (a <<< b)
  rw [Nat.shiftLeft_eq]

theorem eval2_shiftRight (a b : Nat) :
    PrimOp.eval2 .shiftRight a b = .nat (Nat.shiftRight a b) := by
  show PrimResult.nat (if a.log2 < b then 0 else a / 2 ^ b) = .nat (a >>> b)
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : a.log2 < b
  · rw [ite_eq_left h]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [Nat.div_eq_of_lt ((Nat.log2_lt ha).mp h)]
  · rw [ite_eq_right h]

theorem eval2_ble (a b : Nat) : PrimOp.eval2 .ble a b = .bool (Nat.ble a b) := by
  have h : decide (a ≤ b) = Nat.ble a b := by
    cases hb : Nat.ble a b
    · exact decide_eq_false (fun hle => by rw [Nat.ble_eq_true_of_le hle] at hb; cases hb)
    · exact decide_eq_true (Nat.le_of_ble_eq_true hb)
  show PrimResult.bool (decide (a ≤ b)) = .bool (Nat.ble a b)
  rw [h]

theorem eval2_beq (a b : Nat) : PrimOp.eval2 .beq a b = .bool (Nat.beq a b) := by
  show PrimResult.bool (a == b) = .bool (Nat.beq a b)
  rw [natBeq_eq]

theorem EvC.nat_zero {P : Program} {ls : Levels} {c : Nat} (hc : HasNatZero P c) :
    EvC P ls c (RNat 0) := by
  obtain ⟨hres, ⟨sf, lv, ind, cidx, ty, hdecl⟩, hz⟩ := hc
  refine ⟨0, .lit 0, ?_, rfl⟩
  have har : P.headArity (.ctor c) = 0 := by simp only [Program.headArity, hdecl]
  rw [evalConst_eq]
  simp only [hres, hdecl]
  rw [headValue_zero har, fire_ctor]
  simp only [hdecl]
  simp [forceAll_nil, ctorResult, hz]

theorem EvC.nat_succ {P : Program} {ls : Levels} {c : Nat} (hc : HasNatSucc P c) :
    EvC P ls c (fun fv => ∀ (n : Nat) (s : Slot), SlotQ P (RNat n) s →
      AppQ P fv s (RNat (n + 1))) := by
  obtain ⟨hres, ⟨sf, lv, ind, cidx, ty, hdecl⟩, hz, hs⟩ := hc
  have har : P.headArity (.ctor c) = 1 := by simp only [Program.headArity, hdecl]
  have hpos : 0 < P.headArity (.ctor c) := by rw [har]; decide
  refine ⟨0, .pap (.ctor c) ls [], ?_, ?_⟩
  · rw [evalConst_eq]
    simp only [hres, hdecl]
    exact headValue_pos hpos
  · intro n s hs'
    obtain ⟨k, v, hf, hv⟩ := hs'
    have e : v = .lit n := hv
    subst e
    have hlen : ([] ++ [s]).length = P.headArity (.ctor c) := by simp [har]
    refine ⟨k, .lit (n + 1), ?_, rfl⟩
    rw [apply_pap_fire hlen, fire_ctor]
    simp only [hdecl]
    have hfa : forceAll P k (([] ++ [s]).drop 0) = .ok [.lit n] := by
      show forceAll P k [s] = _
      rw [forceAll_cons, forceAll_nil]
      exact bind_ok_of hf rfl
    refine bind_ok_of hfa ?_
    simp [ctorResult, hz, hs]

/-- A structure: an inductive type with the one constructor `c`. -/
def HasStruct (P : Program) (s c : Nat) : Prop :=
  ∃ sf lv np ni ty, P.decl? s = some (.induct sf lv np ni ty [c])

theorem AllR.get {q : Value → Prop} :
    ∀ (qs : List (Value → Prop)) (fs : List Value) (i : Nat), AllR qs fs → qs[i]? = some q →
      ∃ w, fs[i]? = some w ∧ q w
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, h, _ => by simp [AllR] at h
  | _ :: _, v :: _, 0, h, hi => by
    simp only [AllR] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨v, by simp, h.1⟩
  | _ :: qs, _ :: fs, i + 1, h, hi => by
    simp only [AllR] at h
    simp only [List.getElem?_cons_succ] at hi
    obtain ⟨w, hw, hq⟩ := AllR.get qs fs i h.2 hi
    exact ⟨w, by simpa using hw, hq⟩

/-- E6: a projection of a structure value. -/
theorem Ev.proj {P : Program} {ls : Levels} {ρ : Env} {s i : Nat} {e : Term} {c np : Nat}
    {qs : List (Value → Prop)} {q : Value → Prop} (hs : HasStruct P s c)
    (he : Ev P ls ρ e (ConR c np qs)) (hq : qs[i]? = some q) : Ev P ls ρ (.proj s i e) q := by
  obtain ⟨sf, lv, np', ni, ty, hd⟩ := hs
  obtain ⟨k, v, hev, ls', ps, fs, rfl, -, hall⟩ := he
  obtain ⟨w, hw, hqw⟩ := AllR.get qs fs i hall hq
  refine ⟨k, w, ?_, hqw⟩
  rw [eval_proj]
  refine bind_ok_of hev ?_
  simp [Program.projectField, hd, hw, Result.ofOption]

end IxCC.Translate

/-! ## The manifest

The rows of a source program the theorems were proved against, as data; the facts a program
has to have (`Facts`); and the decided check `Manifest.agrees`, sound for `Facts`, that a build
runs on the program it made. -/

namespace IxCC.Translate

open IxCC.Src IxCC.Sem

deriving instance ReflBEq, LawfulBEq for IxCC.Src.Rule

/-- One row: what the evaluator reads of one constant. -/
inductive Row where
  | defn (c : CId) (v : Term)
  | eqn (c : CId) (body : Term)
  | ctor (c ind cidx np nf : Nat)
  | cases (c r ind np nmin ni : Nat)
  | recr (r ind np nmot nmin ni : Nat) (rules : List Rule)
  | prim (c : CId) (op : PrimOp)
  | struct (s c : Nat)
  | natZero (c : Nat)
  | natSucc (c : Nat)
  | quotMk (c : Nat)
  | recrSub (r ind np nmot nmin ni : Nat) (rules : List Rule) (w : PropWhen) (srcs : List FieldSrc)
  | word (c : CId) (w : Width) (op : WordOp) (cU cBV cFin cU' : Nat)

def Row.Holds (P : Program) : Row → Prop
  | .defn c v => HasDef P c v
  | .eqn c body => HasEqn P c body
  | .ctor c ind cidx np nf => HasCtor P c ind cidx np nf
  | .cases c r ind np nmin ni => HasCases P c r ind np nmin ni
  | .recr r ind np nmot nmin ni rules => HasRec P r ind np nmot nmin ni rules
  | .prim c op => HasPrim P c op
  | .struct s c => HasStruct P s c
  | .natZero c => HasNatZero P c
  | .natSucc c => HasNatSucc P c
  | .quotMk c => HasQuotMk P c
  | .recrSub r ind np nmot nmin ni rules w srcs => HasRecSub P r ind np nmot nmin ni rules w srcs
  | .word c w op cU cBV cFin cU' => HasWord P c w op cU cBV cFin cU'

def kindOrdinary (P : Program) (r : Nat) : Bool :=
  match P.table.recKindOf r with
  | some .ordinary => true
  | _ => false

theorem kindOrdinary_sound {P : Program} {r : Nat} (h : kindOrdinary P r = true) :
    P.table.recKindOf r = some .ordinary := by
  unfold kindOrdinary at h
  split at h
  · next hk => exact hk
  · cases h

/-- The decided form of a row. -/
def Row.check (P : Program) : Row → Bool
  | .defn c v =>
    (P.table.resolveOf c).isNone &&
      (match P.decl? c with
        | some (.defn .defn .safe _ _ v') => v' == v
        | _ => false)
  | .eqn c body =>
    (match P.table.resolveOf c with
      | some (.eqn _ body') => body' == body
      | _ => false)
  | .ctor c ind cidx np nf =>
    (P.table.resolveOf c).isNone &&
      (match P.decl? c with
        | some (.ctor _ _ ind' cidx' np' nf' _) =>
          decide (ind' = ind ∧ cidx' = cidx ∧ np' = np ∧ nf' = nf)
        | _ => false) &&
      !(some c == P.known.natZero) && !(some c == P.known.natSucc)
  | .cases c r ind np nmin ni =>
    (match P.table.resolveOf c with
      | some (.case r') => decide (r' = r)
      | _ => false) &&
      (match P.decl? r with
        | some (.recr _ _ _ np' _ nmin' ni' ind' _ _) =>
          decide (np' = np ∧ nmin' = nmin ∧ ni' = ni ∧ ind' = ind)
        | _ => false) &&
      kindOrdinary P r
  | .recr r ind np nmot nmin ni rules =>
    (P.table.resolveOf r).isNone &&
      (match P.decl? r with
        | some (.recr _ _ _ np' nmot' nmin' ni' ind' rules' _) =>
          decide (np' = np ∧ nmot' = nmot ∧ nmin' = nmin ∧ ni' = ni ∧ ind' = ind) && rules' == rules
        | _ => false) &&
      kindOrdinary P r
  | .prim c op =>
    (match P.table.resolveOf c with
      | some (.prim op') => decide (op' = op)
      | _ => false)
  | .struct s c =>
    (match P.decl? s with
      | some (.induct _ _ _ _ _ ctors) => decide (ctors = [c])
      | _ => false)
  | .natZero c =>
    (P.table.resolveOf c).isNone &&
      (match P.decl? c with
        | some (.ctor _ _ _ _ np' nf' _) => decide (np' = 0 ∧ nf' = 0)
        | _ => false) &&
      decide (P.known.natZero = some c)
  | .natSucc c =>
    (P.table.resolveOf c).isNone &&
      (match P.decl? c with
        | some (.ctor _ _ _ _ np' nf' _) => decide (np' = 0 ∧ nf' = 1)
        | _ => false) &&
      !(some c == P.known.natZero) && decide (P.known.natSucc = some c)
  | .quotMk c =>
    (P.table.resolveOf c).isNone &&
      (match P.decl? c with
        | some (.quot .ctor _ _) => true
        | _ => false)
  | .recrSub r ind np nmot nmin ni rules w srcs =>
    (P.table.resolveOf r).isNone &&
      (match P.decl? r with
        | some (.recr _ _ _ np' nmot' nmin' ni' ind' rules' _) =>
          decide (np' = np ∧ nmot' = nmot ∧ nmin' = nmin ∧ ni' = ni ∧ ind' = ind) && rules' == rules
        | _ => false) &&
      (match P.table.recKindOf r with
        | some (.subsingleton w' srcs') => decide (w' = w ∧ srcs' = srcs)
        | _ => false)
  | .word c w op cU cBV cFin cU' =>
    (match P.table.resolveOf c with
      | some (.word w' op' _) => decide (w' = w ∧ op' = op)
      | _ => false) &&
      decide (P.wordCtor? w = some cU) && decide (P.known.bitVecOfFin = some cBV) &&
      decide (P.known.finMk = some cFin) && decide (P.wordCtor? (op.resultWidth w) = some cU')

theorem Row.check_sound {P : Program} : ∀ (r : Row), r.check P = true → r.Holds P
  | .defn c v, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_⟩
    split at h2
    · next lv ty v' hd => exact ⟨lv, ty, by rw [hd, Proof.term_eq_of_beq h2]⟩
    · cases h2
  | .eqn c body, h => by
    simp only [Row.check] at h
    split at h
    · next thm body' hr => exact ⟨thm, by rw [hr, Proof.term_eq_of_beq h]⟩
    · cases h
  | .ctor c ind cidx np nf, h => by
    simp only [Row.check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_, h3, h4⟩
    split at h2
    · next sf lv ind' cidx' np' nf' ty hd =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h2
      exact ⟨sf, lv, ty, hd⟩
    · cases h2
  | .cases c r ind np nmin ni, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, ?_, kindOrdinary_sound h3⟩
    · split at h1
      · next r' hr =>
        have e := of_decide_eq_true h1
        subst e
        exact hr
      · cases h1
    · split at h2
      · next sf kk lv np' nmot nmin' ni' ind' rules ty hd =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h2
        exact ⟨sf, kk, lv, nmot, rules, ty, hd⟩
      · cases h2
  | .recr r ind np nmot nmin ni rules, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_, kindOrdinary_sound h3⟩
    split at h2
    · next sf kk lv np' nmot' nmin' ni' ind' rules' ty hd =>
      simp only [Bool.and_eq_true] at h2
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h2.1
      have e : rules' = rules := eq_of_beq h2.2
      subst e
      exact ⟨sf, kk, lv, ty, hd⟩
    · cases h2
  | .prim c op, h => by
    simp only [Row.check] at h
    split at h
    · next op' hr =>
      have e := of_decide_eq_true h
      subst e
      exact hr
    · cases h
  | .struct s c, h => by
    simp only [Row.check] at h
    split at h
    · next sf lv np ni ty ctors hd =>
      have e := of_decide_eq_true h
      subst e
      exact ⟨sf, lv, np, ni, ty, hd⟩
    · cases h
  | .natZero c, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_, of_decide_eq_true h3⟩
    split at h2
    · next sf lv ind cidx np' nf' ty hd =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h2
      exact ⟨sf, lv, ind, cidx, ty, hd⟩
    · cases h2
  | .natSucc c, h => by
    simp only [Row.check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_, h3, of_decide_eq_true h4⟩
    split at h2
    · next sf lv ind cidx np' nf' ty hd =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h2
      exact ⟨sf, lv, ind, cidx, ty, hd⟩
    · cases h2
  | .quotMk c, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_⟩
    split at h2
    · next lv ty hd => exact ⟨lv, ty, hd⟩
    · cases h2
  | .recrSub r ind np nmot nmin ni rules w srcs, h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨Option.isNone_iff_eq_none.mp h1, ?_, ?_⟩
    · split at h2
      · next sf kk lv np' nmot' nmin' ni' ind' rules' ty hd =>
        simp only [Bool.and_eq_true] at h2
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true h2.1
        have e : rules' = rules := eq_of_beq h2.2
        subst e
        exact ⟨sf, kk, lv, ty, hd⟩
      · cases h2
    · split at h3
      · next w' srcs' hk =>
        obtain ⟨rfl, rfl⟩ := of_decide_eq_true h3
        exact hk
      · cases h3
  | .word c w op cU cBV cFin cU', h => by
    simp only [Row.check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨?_, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4,
      of_decide_eq_true h5⟩
    split at h1
    · next w' op' thm hr =>
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true h1
      exact ⟨thm, hr⟩
    · cases h1

/-- The rows by constant number: a search tree, so that a lookup is a few comparisons for the
kernel. -/
inductive RowTree where
  | leaf
  | node (l : RowTree) (k : Nat) (r : Row) (rt : RowTree)

def RowTree.find? : RowTree → Nat → Option Row
  | .leaf, _ => none
  | .node l k r rt, c => if c == k then some r else if c < k then l.find? c else rt.find? c

def RowTree.check (P : Program) : RowTree → Bool
  | .leaf => true
  | .node l _ r rt => r.check P && l.check P && rt.check P

/-- Every row of the tree holds of the program. -/
def AllRows (P : Program) : RowTree → Prop
  | .leaf => True
  | .node l _ r rt => r.Holds P ∧ AllRows P l ∧ AllRows P rt

theorem RowTree.check_sound {P : Program} : ∀ (t : RowTree), t.check P = true → AllRows P t
  | .leaf, _ => by simp [AllRows]
  | .node l _ r rt, h => by
    simp only [RowTree.check, Bool.and_eq_true] at h
    simp only [AllRows]
    exact ⟨Row.check_sound r h.1.1, RowTree.check_sound l h.1.2, RowTree.check_sound rt h.2⟩

theorem AllRows.find {P : Program} : ∀ (t : RowTree) {c : Nat} {r : Row}, AllRows P t →
    t.find? c = some r → r.Holds P
  | .leaf, _, _, _, h => by simp [RowTree.find?] at h
  | .node l k r' rt, c, r, hall, h => by
    simp only [AllRows] at hall
    simp only [RowTree.find?] at h
    split at h
    · cases h
      exact hall.1
    · split at h
      · exact AllRows.find l hall.2.1 h
      · exact AllRows.find rt hall.2.2 h

/-- The root: the program's first root is the constant `c`. -/
def HasRoot (P : Program) (c : CId) : Prop := ∃ a, P.roots[0]? = some (a, c)

/-- What the theorems were proved against. -/
structure Manifest where
  rows : RowTree
  boolT : Nat
  boolF : Nat
  nat : Nat
  root : CId

/-- The program has the manifest's rows. -/
structure Facts (M : Manifest) (P : Program) : Prop where
  rows : AllRows P M.rows
  bool : HasBool P M.boolT M.boolF
  nat : HasNat P M.nat
  root : HasRoot P M.root

/-- The decided check a build runs on the source program it made. -/
def Manifest.agrees (M : Manifest) (P : Program) : Bool :=
  M.rows.check P && decide (P.known.boolTrue = some M.boolT) &&
    decide (P.known.boolFalse = some M.boolF) && decide (P.known.nat = some M.nat) &&
    (match P.roots[0]? with
      | some (_, c) => decide (c = M.root)
      | none => false)

theorem Manifest.agrees_sound {M : Manifest} {P : Program} (h : M.agrees P = true) :
    Facts M P := by
  simp only [Manifest.agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨RowTree.check_sound _ h1, ⟨h2, h3⟩, h4, ?_⟩
  split at h5
  · next a c hr =>
    have e := of_decide_eq_true h5
    subst e
    exact ⟨a, hr⟩
  · cases h5

end IxCC.Translate
