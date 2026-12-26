import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Proof.PtrEq
import IxCC.Cfg.Rc.Proof.Array.RawLower
import IxCC.Cfg.Rc.Proof.Native.Activation
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.EntryActivation
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease

/-! # Certified RC Array Core Invariants & Program Layout (`IxCC.Cfg.Rc.Proof.Array.ActivationCore`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

abbrev RTables := IxCC.Rt.Lower.Tables

/-! ## Section 1: Array-Aware Constructor Invariants -/

/-- Value compatibility for the certified RC array route: user fieldless constructors
satisfy `CtorOk` and empty arrays are the canonical `.ctor0 (Fir.arrInfo 0)`. -/
def ArrValueCtorOk (tables : RTables) : RVal → Prop
  | .ctor0 c => (CtorOk tables c ∧ c.fieldless = true) ∨ c = Fir.arrInfo 0
  | _ => True

/-- Cell body compatibility for the certified RC array route: a table-bound non-fieldless user
constructor, a non-empty array (`Fir.arrInfo n`, `n > 0`), or a natural's leaf cell
(`Own.natBody n` with `n` canonical, `Own.natCellMin ≤ n`). -/
def ArrBodyCtorOk (tables : RTables) (body : Body) : Prop :=
  ((CtorOk tables body.ctor ∧ body.ctor.fieldless = false) ∨
    (body.ctor = Fir.arrInfo body.fields.length ∧ 0 < body.fields.length) ∨
    (∃ n, body = Own.natBody n ∧ Own.natCellMin ≤ n)) ∧
  ∀ value ∈ body.fields, ArrValueCtorOk tables value

/-- Heap compatibility for the certified RC array route. -/
def ArrHeapCtorOk (tables : RTables) (heap : Heap nc) : Prop :=
  ∀ location refs mode body, heap.cell? location = some (.live refs mode body) →
    ArrBodyCtorOk tables body

/-- Environment compatibility for non-fused variables on the certified RC array route. -/
def ArrFusedCtorOk (tables : RTables) (F : Nat → Prop) (env : Own.Env) : Prop :=
  ∀ x value, env.get? x = some value → ¬ F x → ArrValueCtorOk tables value

theorem ArrValueCtorOk.of_valueCtorOk {tables : RTables} {v : RVal} (h : ValueCtorOk tables v) :
    ArrValueCtorOk tables v := by
  cases v with
  | ctor0 c => exact Or.inl h
  | lit _ | loc _ | erased => trivial

theorem ArrValueCtorOk.emptyArr (tables : RTables) :
    ArrValueCtorOk tables (.ctor0 (Fir.arrInfo 0)) := Or.inr rfl

theorem ArrValueCtorOk.nonArr_valueCtorOk {tables : RTables} {c : Fir.CtorInfo}
    (hv : ArrValueCtorOk tables (.ctor0 c)) (hne : c.key ≠ .arr) :
    ValueCtorOk tables (.ctor0 c) := by
  rcases hv with h | rfl
  · exact h
  · exact absurd rfl hne

theorem ArrBodyCtorOk.nonArr_ctorOk {tables : RTables} {body : Body}
    (hb : ArrBodyCtorOk tables body) (hne : body.ctor.key ≠ .arr) :
    CtorOk tables body.ctor ∧ body.ctor.fieldless = false := by
  rcases hb.1 with h | ⟨hctor, _⟩ | ⟨n, hbody, _⟩
  · exact h
  · exfalso; rw [hctor] at hne; exact hne rfl
  · exfalso; rw [hbody] at hne; exact hne rfl

theorem ArrFusedCtorOk.empty (tables : RTables) (F : Nat → Prop) : ArrFusedCtorOk tables F .leaf :=
  fun _ _ h => by simp [Src.NatMap.get?] at h

theorem ArrFusedCtorOk.bind {tables : RTables} {F : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables F env) (x : Nat) {v : RVal} (hv : ArrValueCtorOk tables v) :
    ArrFusedCtorOk tables F (env.insert x v) := by
  intro y u hy hnf
  rw [Src.NatMap.get?_insert] at hy
  split at hy
  · cases hy; exact hv
  · exact h y u hy hnf

theorem ArrFusedCtorOk.bindAll {tables : RTables} {F : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables F env) :
    ∀ (xs : List Nat) (vs : List RVal),
      (∀ v ∈ vs, ArrValueCtorOk tables v) →
      ArrFusedCtorOk tables F (Own.bindAll env xs vs)
  | [], _, _ => h
  | _ :: _, [], _ => h
  | x :: xs, v :: vs, hvs =>
    (h.bind x (hvs v List.mem_cons_self)).bindAll xs vs
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

theorem ArrFusedCtorOk.args {tables : RTables} {F : Nat → Prop} {env : Own.Env}
    (h : ArrFusedCtorOk tables F env) {args : List Fir.Arg}
    (hlive : ∀ a ∈ args, LiveArg F a) {vs : List RVal}
    (hev : Own.evalArgs env args = some vs) :
    ∀ v ∈ vs, ArrValueCtorOk tables v := by
  induction args generalizing vs with
  | nil => simp [Own.evalArgs] at hev; subst hev; simp
  | cons a rest ih =>
    cases ha : Own.evalArg env a with
    | none => simp [Own.evalArgs, ha] at hev
    | some v0 =>
      cases hr : Own.evalArgs env rest with
      | none => simp [Own.evalArgs, ha, hr] at hev
      | some vr =>
        simp only [Own.evalArgs, ha, hr, Option.some.injEq] at hev
        subst hev
        intro u hu
        rcases List.mem_cons.mp hu with hu0 | hu'
        · rw [hu0]
          cases a with
          | var y => exact h y v0 ha (hlive (.var y) List.mem_cons_self y rfl)
          | lit _ => cases ha; trivial
          | erased => cases ha; trivial
        · exact ih (fun b hb => hlive b (List.mem_cons_of_mem _ hb)) hr u hu'

theorem ArrFusedCtorOk.restrict {tables : RTables} {F : Nat → Prop} {env₁ env₂ : Own.Env}
    (h : ArrFusedCtorOk tables F env₂) (hsub : EnvSub env₁ env₂) :
    ArrFusedCtorOk tables F env₁ :=
  fun x v hx hnf => h x v (hsub x v hx) hnf

theorem arrHeapCtorOk_empty (tables : RTables) : ArrHeapCtorOk tables ({} : Heap nc) := by
  intro l rc m b h; simp [Heap.cell?] at h

theorem ArrHeapCtorOk.sameBodies {tables : RTables} {H H' : Heap nc}
    (before : ArrHeapCtorOk tables H) (same : SameBodies H H') : ArrHeapCtorOk tables H' := by
  intro l rc m b cell
  have equal := same.2 l
  rw [cell] at equal
  cases old : H.cell? l with
  | none => simp [old, body?] at equal
  | some c =>
    cases c with
    | dead => simp [old, body?] at equal
    | live refs mode body =>
      simp only [old, Option.bind_some, body?, Option.some.injEq] at equal
      subst body
      exact before l refs mode b old

theorem ArrHeapCtorOk.changeCount {tables : RTables} {H H' : Heap nc}
    (before : ArrHeapCtorOk tables H) {f : Nat → Option Nat} {value : RVal}
    (effect : changeCount f H value = some H') : ArrHeapCtorOk tables H' :=
  before.sameBodies (changeCount_sameBodies effect)

theorem ArrHeapCtorOk.free {tables : RTables} {H : Heap nc}
    (before : ArrHeapCtorOk tables H) {l : Nat} (bound : l < H.size) :
    ArrHeapCtorOk tables (setCell H l .dead) := by
  intro k refs mode body cell
  rw [setCell_cell H l _ bound k] at cell
  by_cases equal : l = k
  · simp [equal] at cell
  · rw [ite_eq_right equal] at cell
    exact before k refs mode body cell

theorem ArrHeapCtorOk.alloc {tables : RTables} {H : Heap nc} {body : Body}
    (before : ArrHeapCtorOk tables H) (compatible : ArrBodyCtorOk tables body) :
    ArrHeapCtorOk tables (H.alloc .rc body).2 := by
  intro l refs mode b cell
  have bound := Own.Proof.cell?_some cell
  have size := Own.Proof.alloc_size .rc H body
  by_cases old : l < H.size
  · rw [(Own.Proof.Ext.alloc .rc H body).2 l old] at cell
    exact before l refs mode b cell
  · have equal : l = H.size := by omega
    subst l
    rw [Own.Proof.alloc_cell] at cell
    simp only [AllocPol.mode, Option.some.injEq, Cell.live.injEq] at cell
    rcases cell with ⟨rfl, rfl, rfl⟩
    exact compatible

theorem ArrHeapCtorOk.releaseOne {tables : RTables} {H H' : Heap nc}
    {value : RVal} {pending pending' : List RVal} (before : ArrHeapCtorOk tables H)
    (effect : Own.Rc.releaseOne H value pending = some (H', pending')) : ArrHeapCtorOk tables H' := by
  cases value with
  | loc l =>
    cases cell : H.cell? l with
    | none => simp [Own.Rc.releaseOne, cell] at effect
    | some c =>
      cases c with
      | dead => simp [Own.Rc.releaseOne, cell] at effect
      | live refs mode body =>
        cases mode with
        | static =>
          simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
          rcases effect with ⟨rfl, rfl⟩; exact before
        | dyn =>
          cases refs with
          | zero => simp [Own.Rc.releaseOne, cell] at effect
          | succ refs =>
            cases refs with
            | zero =>
              simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
              rcases effect with ⟨rfl, rfl⟩
              exact before.free (Own.Proof.cell?_some cell)
            | succ refs =>
              simp only [Own.Rc.releaseOne, cell, Option.some.injEq, Prod.mk.injEq] at effect
              rcases effect with ⟨rfl, rfl⟩
              exact before.sameBodies (sameBodies_set cell)
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at effect
    rcases effect with ⟨rfl, rfl⟩; exact before

theorem ArrHeapCtorOk.dropAll {tables : RTables} (H : Heap nc) (pending : List RVal) {H' : Heap nc}
    (before : ArrHeapCtorOk tables H) (hd : Own.Rc.dropAll H pending = some H') :
    ArrHeapCtorOk tables H' := by
  match pending with
  | [] => simp [Own.Rc.dropAll] at hd; subst hd; exact before
  | v :: ps =>
    rw [Own.Rc.dropAll] at hd
    cases hr : Own.Rc.releaseOne H v ps with
    | none => rw [hr] at hd; cases hd
    | some p =>
      rw [hr] at hd
      exact ArrHeapCtorOk.dropAll p.1 p.2 (before.releaseOne hr) hd
termination_by (Own.Rc.mass H, pending.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

theorem ArrHeapCtorOk.incList {tables : RTables} {H H' : Heap nc} {vs : List RVal}
    (before : ArrHeapCtorOk tables H) (hi : Own.Plain.incList H vs = some H') :
    ArrHeapCtorOk tables H' := by
  induction vs generalizing H with
  | nil => simp [Own.Plain.incList] at hi; subst hi; exact before
  | cons v vs ih =>
    simp only [Own.Plain.incList, bind, Option.bind] at hi
    cases h1 : Own.Rc.inc H v 1 with
    | none => simp [h1] at hi
    | some H₁ => rw [h1] at hi; exact ih (before.changeCount h1) hi

theorem ArrHeapCtorOk.reuseCell {tables : RTables} {H H' : Heap nc} {l : Nat} {b : Body} {r : RVal}
    (before : ArrHeapCtorOk tables H) (hb : ArrBodyCtorOk tables b)
    (hre : Own.Rc.reuseCell H l b = some (r, H')) : ArrHeapCtorOk tables H' := by
  unfold Own.Rc.reuseCell at hre
  cases hc : H.cell? l with
  | none => simp [hc] at hre
  | some c =>
    cases c with
    | dead => simp [hc] at hre
    | live rc m bd =>
      cases m with
      | static => simp [hc] at hre
      | dyn =>
        by_cases h1 : rc = 1
        · subst h1
          simp only [hc, Option.some.injEq] at hre
          have hH : (Heap.alloc .rc (setCell H l .dead) b).2 = H' := congrArg Prod.snd hre
          rw [← hH]
          exact (before.free (Own.Proof.cell?_some hc)).alloc hb
        · cases rc with
          | zero => simp [hc] at hre
          | succ rc' =>
            cases rc' with
            | zero => exact absurd rfl h1
            | succ _ => simp [hc] at hre

theorem ArrHeapCtorOk.evalAction {tables : RTables} {ρ : Own.Env} {H H' : Heap nc}
    {a : Own.Plain.Action} (before : ArrHeapCtorOk tables H)
    (he : Own.Plain.evalAction ρ H a = .ok H') : ArrHeapCtorOk tables H' := by
  cases a with
  | inc x n =>
    simp only [Own.Plain.evalAction] at he
    cases hget : ρ.get? x with
    | none => simp [hget] at he
    | some v =>
      simp only [hget] at he
      cases hi : Own.Rc.inc H v n with
      | none => simp [hi, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hi, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
        subst he; exact before.changeCount hi
  | dec x =>
    simp only [Own.Plain.evalAction] at he
    cases hget : ρ.get? x with
    | none => simp [hget] at he
    | some v =>
      simp only [hget] at he
      cases hd : Own.Rc.dropAll H [v] with
      | none => simp [hd, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
        subst he; exact before.dropAll H [v] hd

theorem ArrHeapCtorOk.asListAux {tables : RTables} {H : Heap nc} (before : ArrHeapCtorOk tables H)
    {nilC consC : Fir.CtorInfo} :
    ∀ (fuel : Nat) {v : RVal} {fs : List RVal},
      RVal.asListAux nilC consC H fuel v = some fs → ∀ u ∈ fs, ArrValueCtorOk tables u
  | _, .ctor0 _, _, h => by
    simp only [RVal.asListAux] at h
    split at h
    · cases h; intro _ hu; cases hu
    · cases h
  | _, .lit _, _, h => by simp [RVal.asListAux] at h
  | _, .erased, _, h => by simp [RVal.asListAux] at h
  | 0, .loc _, _, h => by simp [RVal.asListAux] at h
  | fuel + 1, .loc l, _, h => by
    simp only [RVal.asListAux] at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live rc m bd =>
        simp only [hc] at h
        split at h
        · cases h; intro _ hu; cases hu
        · split at h
          · cases hbf : bd.fields with
            | nil => simp [hbf] at h
            | cons hd tl0 =>
              cases tl0 with
              | nil => simp [hbf] at h
              | cons tl rest =>
                cases rest with
                | cons _ _ => simp [hbf] at h
                | nil =>
                  simp only [hbf, Option.map_eq_some_iff] at h
                  obtain ⟨fs', hfs', rfl⟩ := h
                  intro u hu
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact (before l rc m bd hc).2 u (by simp [hbf])
                  · exact before.asListAux fuel hfs' u hu'
          · cases h

theorem ArrHeapCtorOk.allocListStep {tables : RTables} {consC : Fir.CtorInfo}
    (hcons : CtorOk tables consC ∧ consC.fieldless = false) :
    ∀ {xs : List RVal} {H H' : Heap nc} {acc r : RVal},
      ArrHeapCtorOk tables H → ArrValueCtorOk tables acc →
      (∀ u ∈ xs, ArrValueCtorOk tables u) →
      Own.Plain.allocListStep consC H acc xs = some (r, H') →
      ArrHeapCtorOk tables H' ∧ ArrValueCtorOk tables r
  | [], H, H', acc, r, before, hacc, _, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨before, hacc⟩
  | x :: xs, H, H', acc, r, before, hacc, hxs, h => by
    simp only [Own.Plain.allocListStep, bind, Option.bind] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      have hbody : ArrBodyCtorOk tables { ctor := consC, fields := [x, acc] } :=
        ⟨Or.inl hcons, fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hxs u List.mem_cons_self
          · exact hacc⟩
      exact ArrHeapCtorOk.allocListStep hcons
        ((before.changeCount hi).alloc hbody)
        (acc := (H₁.alloc .rc { ctor := consC, fields := [x, acc] }).1) trivial
        (fun u hu => hxs u (List.mem_cons_of_mem _ hu)) h

/-- Placing a scalar result keeps `ArrHeapCtorOk`: the big-`Nat` mode's `ofLimbs` may add a
natural's leaf cell, which is an admitted body. -/
theorem ArrHeapCtorOk.placeVal {tables : RTables} {H : Heap nc} (op : Src.ArrOp) {u : RVal}
    (before : ArrHeapCtorOk tables H) (hu : ArrValueCtorOk tables u) :
    ArrHeapCtorOk tables (Own.Plain.placeVal op u H).2 ∧
      ArrValueCtorOk tables (Own.Plain.placeVal op u H).1 := by
  unfold Own.Plain.placeVal
  split
  · rename_i n
    cases nc
    · exact ⟨before, hu⟩
    · simp only [↓reduceIte, Own.Plain.placeNat]
      by_cases hlt : n < Own.natCellMin
      · simp only [hlt, ↓reduceIte]
        exact ⟨before, trivial⟩
      · simp only [hlt, ↓reduceIte]
        refine ⟨before.alloc ⟨Or.inr (Or.inr ⟨n, rfl, Nat.le_of_not_lt hlt⟩), ?_⟩, trivial⟩
        intro v hv
        simp only [Own.natBody, List.mem_singleton] at hv
        subst hv
        trivial
  · exact ⟨before, hu⟩

/-- Every `Own.Plain.evalArr` preserves `ArrHeapCtorOk` and returns an `ArrValueCtorOk` value. -/
theorem ArrHeapCtorOk.evalArr {tables : RTables} {H H' : Heap nc}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk tables nilC ∧ nilC.fieldless = true) ∧
      (CtorOk tables consC ∧ consC.fieldless = false))
    {op : Src.ArrOp} {vs : List RVal} {res : RVal}
    (before : ArrHeapCtorOk tables H) (hvs : ∀ v ∈ vs, ArrValueCtorOk tables v)
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H')) :
    ArrHeapCtorOk tables H' ∧ ArrValueCtorOk tables res := by
  have harrOk : ∀ (a : Own.RVal) (fs : List Own.RVal) (u : Own.RVal), a.asArr H = some fs →
      u ∈ fs → ArrValueCtorOk tables u := by
    intro a fs u has hu
    cases a with
      | loc l =>
        rw [Own.RVal.asArr_loc] at has
        cases hcl : H.cell? l with
        | none => simp [hcl] at has
        | some c =>
          cases c with
          | dead => simp [hcl] at has
          | live rc m bd =>
            simp only [hcl] at has
            split at has
            · simp only [Option.some.injEq] at has; subst has
              exact (before l rc m bd hcl).2 u hu
            · simp at has
      | ctor0 c =>
        simp only [Own.RVal.asArr] at has
        split at has
        · simp only [Option.some.injEq] at has; subst has; cases hu
        · simp at has
      | lit _ | erased => simp [Own.RVal.asArr] at has
  have horigOk : ∀ u, Own.Plain.ElemOrigin H lc op vs u → ArrValueCtorOk tables u := by
    intro u hor
    rcases hor with hcons | ⟨a, _, _, fs, has, hu⟩ | ⟨nilC, consC, _, l, _, _, fs, has, hu⟩ | ⟨_, rfl⟩
    · exact hvs u (Own.Plain.mem_consumedVals hcons)
    · exact harrOk a fs u has hu
    · exact before.asListAux (H.size + 1) has u hu
    · trivial
  unfold Own.Plain.evalArr at he
  cases hop : op.eval (Own.pmodel H lc) (vs.map .val) with
  | trap | stuck | timeout | resource _ => simp [hop] at he
  | ok pv =>
    simp only [hop] at he
    cases pv with
    | val u =>
      dsimp only at he
      have ⟨_, hvalOrig⟩ := Own.Plain.eval_origin hop
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
        have huOk : ArrValueCtorOk tables u := by
          rcases hvalOrig with ⟨_, n, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, _, fs, has, hu⟩ | ⟨_, n, rfl⟩
          · trivial
          · trivial
          · exact harrOk a fs u has hu
          · trivial
        have hpl := (before.dropAll H _ hd).placeVal op huOk
        rw [he] at hpl
        exact hpl
    | list ps =>
      obtain ⟨hopEq, hlcSome, us, rfl, husOrig⟩ := Own.Plain.eval_list_vals hop
      cases hlcEq : lc with
      | none => simp [hlcEq] at hlcSome
      | some nc =>
        obtain ⟨nilC, consC⟩ := nc
        subst hlcEq; subst hopEq
        simp only [Own.Plain.pvals_map] at he
        cases hal : Own.Plain.allocList nilC consC H us with
        | none => simp [hal] at he
        | some pr =>
          obtain ⟨r, H₁⟩ := pr
          simp only [hal] at he
          cases hd : Own.Rc.dropAll H₁ (Own.Plain.consumedVals (Own.Plain.arrSig .toList).args vs) with
          | none => simp [hd, Sem.Result.ofOption] at he
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
              Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨hnilOk, hconsOk⟩ := hlc nilC consC rfl
            obtain ⟨hheap₁, hrOk⟩ := before.allocListStep hconsOk (acc := .ctor0 nilC) (Or.inl hnilOk)
              (fun u hu => horigOk u (husOrig u (List.mem_reverse.mp hu))) hal
            exact ⟨hheap₁.dropAll H₁ _ hd, hrOk⟩
    | arr ps =>
      obtain ⟨us, rfl, husOrig⟩ := Own.Plain.eval_arr_vals hop
      simp only [Own.Plain.pvals_map] at he
      unfold Own.Plain.placeArr at he
      cases us with
      | nil =>
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
        | none => simp [hd, Sem.Result.ofOption] at he
        | some H₁ =>
          simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
            Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨before.dropAll H _ hd, ArrValueCtorOk.emptyArr tables⟩
      | cons u us' =>
        have hbodyOk : ArrBodyCtorOk tables (Own.Plain.arrBody (u :: us')) :=
          ⟨Or.inr (Or.inl ⟨rfl, Nat.zero_lt_succ _⟩), fun z hz => horigOk z (husOrig z hz)⟩
        cases hin : Own.Plain.inPlace H op vs with
        | some p =>
          simp only [hin, Own.Plain.placeInPlace] at he
          cases hre : Own.Rc.reuseCell H p.1 (Own.Plain.arrBody (u :: us')) with
          | none => simp [hre] at he
          | some q =>
            simp only [hre] at he
            cases hd : Own.Rc.dropAll q.2 p.2 with
            | none => simp [hd, Sem.Result.ofOption] at he
            | some H₂ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              refine ⟨(before.reuseCell hbodyOk hre).dropAll q.2 p.2 hd, ?_⟩
              unfold Own.Rc.reuseCell at hre
              cases hc : H.cell? p.1 with
              | none => simp [hc] at hre
              | some c =>
                cases c with
                | dead => simp [hc] at hre
                | live rc m bd =>
                  cases m with
                  | static => simp [hc] at hre
                  | dyn =>
                    cases rc with
                    | zero => simp [hc] at hre
                    | succ rc' =>
                      cases rc' with
                      | zero =>
                        simp only [hc, Option.some.injEq] at hre
                        have hq1 : (Heap.alloc .rc (setCell H p.1 .dead) (Own.Plain.arrBody (u :: us'))).1 = q.1 :=
                          congrArg Prod.fst hre
                        rw [← hq1]; trivial
                      | succ _ => simp [hc] at hre
        | none =>
          simp only [hin, Own.Plain.placeCopy] at he
          cases hi : Own.Plain.incList H (u :: us') with
          | none => simp [hi] at he
          | some H₁ =>
            simp only [hi] at he
            cases hd : Own.Rc.dropAll (H₁.alloc .rc (Own.Plain.arrBody (u :: us'))).2
                (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
            | none => simp [hd, Sem.Result.ofOption] at he
            | some H₂ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
                Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨((before.incList hi).alloc hbodyOk).dropAll _ _ hd, trivial⟩

/-! ## Section 3: Array-Native Program Layout & Index Lookups -/

/-- Verified static array `ElemKind` and width-indexed raw scalar layout for `F`. -/
@[irreducible] def arrLayoutOf (F : Fir.Program) : Raw.ArrLayout :=
  ArrayNative.verifiedArrLayout F

theorem arrLayoutOf_eq (F : Fir.Program) : arrLayoutOf F = ArrayNative.verifiedArrLayout F := by
  unfold arrLayoutOf; rfl

/-- Base lowering tables for the certified RC array route. -/
def arrTablesOf (P : Program) (pairs : List (Nat × Cfg.Fun)) : RTables :=
  { Rt.Lower.tables (consumed P pairs) with
    natPow := (layoutOf P).init + 1, natGcd := (layoutOf P).init + 2 }

/-- Full `Rt.LowerRaw.RawTables` for the certified RC array route. -/
def arrRawTablesOf (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    Rt.LowerRaw.RawTables :=
  ArrayNative.rawTables (layoutOf P) (arrLayoutOf F) (consumed P pairs)

@[simp] theorem arrRawTablesOf_base (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrRawTablesOf F P pairs).base = arrTablesOf P pairs := rfl

theorem arrRawTablesOf_varWidth (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f x : Nat) :
    (arrRawTablesOf F P pairs).varWidth f x = (arrLayoutOf F).varWidth f x := rfl

theorem arrRawTablesOf_retWidth_lt (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) {g : Nat} (hg : g < P.base.size) :
    (arrRawTablesOf F P pairs).retWidth g = (arrLayoutOf F).retWidth g := by
  simp [arrRawTablesOf, ArrayNative.rawTables, layoutOf, hg]

theorem arrRawTablesOf_retWidth_ge (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) {g : Nat} (hg : P.base.size ≤ g) :
    (arrRawTablesOf F P pairs).retWidth g = ArrayNative.runtimeRetWidth (layoutOf P) g := by
  have hnot : ¬ g < (layoutOf P).sourceCount := by simp [layoutOf]; omega
  simp [arrRawTablesOf, ArrayNative.rawTables, hnot]

theorem arrRawTablesOf_paramWidths_lt (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) {g b : Nat} (hg : g < P.base.size)
    {fd : Cfg.Fun} {blk : Cfg.Block}
    (hfd : (consumed P pairs).fun? g = some fd) (hblk : fd.blocks[b]? = some blk) :
    (arrRawTablesOf F P pairs).paramWidths g b =
      blk.params.map (fun p => (arrLayoutOf F).varWidth g p.1) := by
  simp [arrRawTablesOf, ArrayNative.rawTables, layoutOf, hg, hfd, hblk]

theorem arrRawTablesOf_paramWidths_ge (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) {g b : Nat} (hg : P.base.size ≤ g) :
    (arrRawTablesOf F P pairs).paramWidths g b = ArrayNative.runtimeParamWidths (layoutOf P) g := by
  have hnot : ¬ g < (layoutOf P).sourceCount := by simp [layoutOf]; omega
  simp [arrRawTablesOf, ArrayNative.rawTables, hnot]

theorem arrTablesOf_noRaw (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    Rt.Lower.NoRaw (arrTablesOf P pairs) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem arrTablesOf_ctors (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrTablesOf P pairs).ctors = P.base.ctors := rfl

theorem arrTablesOf_known (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    (arrTablesOf P pairs).known = P.base.known := rfl

theorem arrTablesOf_boolsOk (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    Rt.Proof.BoolsOk (arrTablesOf P pairs) :=
  Rt.Proof.tables_boolsOk (consumed P pairs)

theorem arrTablesOf_ownTables (P : Program) (pairs : List (Nat × Cfg.Fun)) :
    Rt.Proof.ownTables (arrTablesOf P pairs) = P.base.tables := rfl

/-- All runtime procedures appended after user functions in `ArrayPublic.lower`. -/
def arrRuntimeFunctions (l : Layout) (ll : ListLayout := {}) : List Lir.Func :=
  ArrayNative.wrappers l ++ ArrayNative.procedures l ++
    [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
    ArrayNative.arrayProcs l ll ++ ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc]

/-- Unsplit public Lir program for the certified RC array route (with `cx_drop` appended). -/
def rawPublicArrProgram (l : Layout) (funcs : List Lir.Func) (main : Nat)
    (ll : ListLayout := {}) : Lir.Program :=
  let base := ArrayNative.rawProgram l funcs main ll
  { base with funcs := base.funcs.push (Public.dropWrapper l.decProc) }

theorem rawPublicArrProgram_funcs (l : Layout) (funcs : List Lir.Func) (main : Nat)
    {ll : ListLayout} :
    (rawPublicArrProgram l funcs main ll).funcs.toList = funcs ++ arrRuntimeFunctions l ll := by
  simp [rawPublicArrProgram, ArrayNative.rawProgram, arrRuntimeFunctions, List.append_assoc]

theorem rawPublicArrProgram_get (l : Layout) (funcs : List Lir.Func) (main f : Nat)
    {ll : ListLayout} :
    (rawPublicArrProgram l funcs main ll).funcs[f]? =
      if f < funcs.length then funcs[f]? else (arrRuntimeFunctions l ll)[f - funcs.length]? := by
  rw [← Array.getElem?_toList, rawPublicArrProgram_funcs]
  split
  · next hf => exact List.getElem?_append_left hf
  · next hf => exact List.getElem?_append_right (Nat.le_of_not_lt hf)

def arrRawSource (config : Rt.Config) (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.LowerRaw.functionRaw' (arrRawTablesOf F P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1, blocks := raw.toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

def arrPrunedSource (config : Rt.Config) (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.LowerRaw.functionRaw' (arrRawTablesOf F P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1
      blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

def arrPtrEqPlan (F : Fir.Program) (borrows : Own.Plain.BorrowSigs) : List PtrEq.PtrEqEntry :=
  PtrEq.buildPlan F (arrLayoutOf F) borrows

def arrPtrEqBase (config : Rt.Config) (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.VReg :=
  Inline.freshBase (arrPrunedSource config F P pairs f).splitCriticalEdges

def arrPtrEqSource (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Func :=
  PtrEq.instrumentAtBase (layoutOf P) (arrPtrEqPlan F borrows)
    (arrPtrEqBase config F P pairs f) f (arrRawSource config F P pairs f)

def arrPtrEqPrunedSource (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Func :=
  PtrEq.instrumentAtBase (layoutOf P) (arrPtrEqPlan F borrows)
    (arrPtrEqBase config F P pairs f) f (arrPrunedSource config F P pairs f)

def arrSourceStage (P : Program) (source : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) : Lir.Program :=
  rawPublicArrProgram (layoutOf P) ((List.range P.base.size).map source) main ll

theorem arrSourceStage_get (P : Program) (source : Nat → Lir.Func) (main f : Nat)
    {ll : ListLayout} :
    (arrSourceStage P source main ll).funcs[f]? =
      if f < P.base.size then some (source f)
      else (arrRuntimeFunctions (layoutOf P) ll)[f - P.base.size]? := by
  rw [arrSourceStage, rawPublicArrProgram_get]
  simp only [List.length_map, List.length_range]
  split
  · next hf => simp [hf]
  · rfl

private theorem suffix_at {α : Type} (before after : List α) (i : Nat) :
    (before ++ after)[before.length + i]? = after[i]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem arrWrappers_length (l : Layout) : (ArrayNative.wrappers l).length = 2 + l.ctors.length := by
  simp [ArrayNative.wrappers]; omega

theorem arrProcedures_length (l : Layout) : (ArrayNative.procedures l).length = 2 + l.ctors.length := by
  simp [ArrayNative.procedures]; omega

theorem arrBaseProcs_length (f : Ops.Fns) (consCell : Lir.FunId) {ll : ListLayout} :
    (arrBaseProcs f consCell ll).length = 15 := rfl

theorem arrWrapperFuncs_length' (t : ArrWrapperFns) {ll : ListLayout} :
    (arrWrapperFuncs t ll).length = 12 := rfl

theorem arrPackedProcs_length' (t : ArrStaticFns) {ll : ListLayout} :
    (arrPackedProcs t ll).length = 80 := rfl

theorem arrProcs_length (l : Layout) {ll : ListLayout} :
    (ArrayNative.arrayProcs l ll).length = 128 := by
  simp only [ArrayNative.arrayProcs, List.length_append, arrBaseProcs_length,
    arrWrapperFuncs_length', arrPackedProcs_length', ArrayUniq.arrUniqProcs_length,
    List.length_cons, List.length_nil]
  rfl

theorem arrRaw_inc_wrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.incWrapper]? =
      some (incrementWrapper l.incProc) := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.incWrapper < l.sourceCount := by simp [Layout.incWrapper]
  rw [ite_eq_right hlt]
  simp only [Layout.incWrapper, Nat.sub_self, arrRuntimeFunctions,
    ArrayNative.wrappers, List.append_assoc, List.cons_append, List.getElem?_cons_zero]

theorem arrRaw_dec_wrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.decWrapper]? =
      some (decrementWrapper l.decProc) := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.decWrapper < l.sourceCount := by simp [Layout.decWrapper]
  rw [ite_eq_right hlt]
  simp only [Layout.decWrapper, Nat.add_sub_cancel_left, arrRuntimeFunctions,
    ArrayNative.wrappers, List.append_assoc, List.cons_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero]

theorem arrRaw_alloc_wrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.allocWrapper i]? =
      some (allocationWrapper (l.allocProc i) c.arity) := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.allocWrapper i < l.sourceCount := by simp [Layout.allocWrapper]; omega
  simp only [hlt, ↓reduceIte]
  have hsub : l.allocWrapper i - l.sourceCount = 2 + i := by simp [Layout.allocWrapper]; omega
  rw [hsub]
  simp only [arrRuntimeFunctions, List.append_assoc]
  have hi : 2 + i < (ArrayNative.wrappers l).length := by
    rw [arrWrappers_length]; have := (List.getElem?_eq_some_iff.mp hc).1; omega
  rw [List.getElem?_append_left hi]
  simp only [ArrayNative.wrappers]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_zipIdx, hc]

theorem arrRaw_inc_proc {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.incProc]? = some Rt.Rc.Procs.inc := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.incProc < l.sourceCount := by simp [Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrRuntimeFunctions, List.append_assoc]
  rw [show l.incProc - l.sourceCount = (ArrayNative.wrappers l).length + 0 by
    rw [arrWrappers_length]; simp [Layout.incProc]; omega, suffix_at]
  simp [ArrayNative.procedures]

theorem arrRaw_dec_proc {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.decProc]? = some Rt.Rc.Gen.decArr := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.decProc < l.sourceCount := by simp [Layout.decProc, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrRuntimeFunctions, List.append_assoc]
  rw [show l.decProc - l.sourceCount = (ArrayNative.wrappers l).length + 1 by
    rw [arrWrappers_length]; simp [Layout.decProc, Layout.incProc]; omega, suffix_at]
  simp [ArrayNative.procedures]

theorem arrRaw_alloc_proc {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.allocProc i]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag)) := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.allocProc i < l.sourceCount := by simp [Layout.allocProc, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrRuntimeFunctions, List.append_assoc]
  rw [show l.allocProc i - l.sourceCount = (ArrayNative.wrappers l).length + (2 + i) by
    rw [arrWrappers_length]; simp [Layout.allocProc, Layout.incProc]; omega, suffix_at]
  have hi : 2 + i < (ArrayNative.procedures l).length := by
    rw [arrProcedures_length]; have := (List.getElem?_eq_some_iff.mp hc).1; omega
  rw [List.getElem?_append_left hi]
  simp only [ArrayNative.procedures]
  rw [List.getElem?_append_right (by simp)]
  simp [hc]

private theorem arrRaw_after_procs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main k : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.init + k]? =
      ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
        ArrayNative.arrayProcs l ll ++ ArrayNative.arrReuseProcs l ++
        [Public.dropWrapper l.decProc])[k]? := by
  rw [rawPublicArrProgram_get, hlen]
  have hlt : ¬ l.init + k < l.sourceCount := by simp [Layout.init, Layout.incProc]; omega
  simp only [hlt, ↓reduceIte, arrRuntimeFunctions, List.append_assoc]
  rw [show l.init + k - l.sourceCount =
      (ArrayNative.wrappers l).length + ((ArrayNative.procedures l).length + k) by
    rw [arrWrappers_length, arrProcedures_length]; simp [Layout.init, Layout.incProc]; omega,
    suffix_at, suffix_at]

theorem arrRaw_init {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.init]? = some Rt.Procs.cxInit := by
  simpa using arrRaw_after_procs hlen main 0 ll

theorem arrRaw_natPow {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.init + 1]? = some Rt.Procs.natPow := by
  simpa using arrRaw_after_procs hlen main 1 ll

theorem arrRaw_natGcd {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[l.init + 2]? = some Rt.Procs.natGcd := by
  simpa using arrRaw_after_procs hlen main 2 ll

theorem arrRaw_arrayProc {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main k : Nat) (hk : k < 128) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrBase l + k]? =
      (ArrayNative.arrayProcs l ll)[k]? := by
  rw [show ArrayNative.arrBase l + k = l.init + (3 + k) by simp [ArrayNative.arrBase]; omega,
    arrRaw_after_procs hlen main (3 + k) ll]
  simp only [List.append_assoc]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ (ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc])))[3 + k]? = _
  rw [show 3 + k = ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length + k from rfl,
    suffix_at, List.getElem?_append_left (by rw [arrProcs_length]; omega)]

/-- The static drop `Rt.Rc.Gen.freeLeaf` sits at `ArrayNative.freeLeafId l` (lane D). -/
theorem arrRaw_freeLeaf {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.freeLeafId l]? =
      some Rt.Rc.Gen.freeLeaf := by
  rw [show ArrayNative.freeLeafId l = l.init + (3 + 117) from Nat.add_assoc _ _ _,
    arrRaw_after_procs hlen main (3 + 117) ll]
  simp only [List.append_assoc]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ (ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc])))[3 + 117]? = _
  rw [show 3 + 117 = ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length + 117
      from rfl,
    suffix_at, List.getElem?_append_left (by rw [arrProcs_length]; omega)]
  rfl

/-- `Ops.pushUniq` sits at `ArrayNative.opsPushUniqId l pw` (lane D, D3). -/
theorem arrRaw_opsPushUniq {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (pw : X86.Width) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.opsPushUniqId l pw]? =
      some (IxCC.Rt.Rc.Array.Ops.pushUniq (ArrayNative.packedOpsFns l pw) (.packed pw)) := by
  have hk : 118 + ArrayNative.packedKindIndex pw < 126 := by
    cases pw <;> simp [ArrayNative.packedKindIndex]
  rw [show ArrayNative.opsPushUniqId l pw = l.init + (3 + (118 + ArrayNative.packedKindIndex pw)) by
      simp only [ArrayNative.opsPushUniqId, ArrayNative.arrBase, Layout.init, Layout.incProc, Lir.FunId]; omega,
    arrRaw_after_procs hlen main (3 + (118 + ArrayNative.packedKindIndex pw)) ll]
  simp only [List.append_assoc]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ (ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc])))[3 + (118 + ArrayNative.packedKindIndex pw)]? = _
  rw [show 3 + (118 + ArrayNative.packedKindIndex pw) =
      ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length +
        (118 + ArrayNative.packedKindIndex pw) from rfl,
    suffix_at, List.getElem?_append_left (by rw [arrProcs_length]; omega)]
  cases pw <;> rfl

/-- The count-free push wrapper sits at `ArrayNative.pushUniqWrapId l pw` (lane D, D3). -/
theorem arrRaw_wrapPushUniq {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (pw : X86.Width) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.pushUniqWrapId l pw]? =
      some (IxCC.Rt.Rc.Array.wrapPushUniqRawK ((ArrayNative.staticFns l).forKind (.packed pw)) (.packed pw)
        (ArrayNative.opsPushUniqId l pw)) := by
  have hk : 122 + ArrayNative.packedKindIndex pw < 126 := by
    cases pw <;> simp [ArrayNative.packedKindIndex]
  rw [show ArrayNative.pushUniqWrapId l pw = l.init + (3 + (122 + ArrayNative.packedKindIndex pw)) by
      simp only [ArrayNative.pushUniqWrapId, ArrayNative.arrBase, Layout.init, Layout.incProc, Lir.FunId]; omega,
    arrRaw_after_procs hlen main (3 + (122 + ArrayNative.packedKindIndex pw)) ll]
  simp only [List.append_assoc]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ (ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc])))[3 + (122 + ArrayNative.packedKindIndex pw)]? = _
  rw [show 3 + (122 + ArrayNative.packedKindIndex pw) =
      ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length +
        (122 + ArrayNative.packedKindIndex pw) from rfl,
    suffix_at, List.getElem?_append_left (by rw [arrProcs_length]; omega)]
  cases pw <;> rfl

private theorem arrRaw_reuseProc {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main k : Nat)
    (hk : k < (ArrayNative.arrReuseProcs l).length) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrReuseBase l + k]? =
      (ArrayNative.arrReuseProcs l)[k]? := by
  rw [show ArrayNative.arrReuseBase l + k = l.init + (3 + (128 + k)) by
      simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega,
    arrRaw_after_procs hlen main (3 + (128 + k)) ll]
  simp only [List.append_assoc]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ (ArrayNative.arrReuseProcs l ++ [Public.dropWrapper l.decProc])))[3 + (128 + k)]? = _
  rw [show 3 + (128 + k) =
      ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length + (128 + k) from rfl,
    suffix_at,
    show 128 + k = (ArrayNative.arrayProcs l ll).length + k by rw [arrProcs_length],
    suffix_at, List.getElem?_append_left hk]

theorem arrRaw_isUniqueProc {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrIsUniqueProc l]? =
      some Rt.Rc.Gen.isUnique := by
  have hk : 0 < (ArrayNative.arrReuseProcs l).length := by
    rw [ArrayNative.arrReuseProcs_length]; omega
  simpa [ArrayNative.arrIsUniqueProc, ArrayNative.arrReuseProcs] using
    arrRaw_reuseProc hlen main 0 hk ll

theorem arrRaw_resetWrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrResetWrapper l i]? =
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      some (mkResetWrapper (ArrayNative.arrIsUniqueProc l) l.incProc l.decProc lay (lay.cls?.getD 0)) := by
  have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hk : 1 + i < (ArrayNative.arrReuseProcs l).length := by
    rw [ArrayNative.arrReuseProcs_length]; omega
  have heq : ArrayNative.arrResetWrapper l i = ArrayNative.arrReuseBase l + (1 + i) := by
    simp only [ArrayNative.arrResetWrapper, Lir.FunId]; omega
  rw [heq, arrRaw_reuseProc hlen main (1 + i) hk ll]
  simp only [ArrayNative.arrReuseProcs, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + i = i + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_left (by simp [hi]), List.getElem?_map, hc]
  rfl

theorem arrRaw_resetUWrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrResetUWrapper l i]? =
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      some (mkResetUWrapper l.decProc lay (lay.cls?.getD 0)) := by
  have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hk : 1 + l.ctors.length + i < (ArrayNative.arrReuseProcs l).length := by
    rw [ArrayNative.arrReuseProcs_length]; omega
  have heq : ArrayNative.arrResetUWrapper l i = ArrayNative.arrReuseBase l + (1 + l.ctors.length + i) := by
    simp only [ArrayNative.arrResetUWrapper, Lir.FunId]; omega
  rw [heq, arrRaw_reuseProc hlen main (1 + l.ctors.length + i) hk ll]
  simp only [ArrayNative.arrReuseProcs, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + l.ctors.length + i = (l.ctors.length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, hc]
  rfl

theorem arrRaw_reuseWrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrReuseWrapper l i]? =
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      some (mkReuseWrapper (l.allocProc i) lay (lay.cls?.getD 0)) := by
  have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hk : 1 + 2 * l.ctors.length + i < (ArrayNative.arrReuseProcs l).length := by
    rw [ArrayNative.arrReuseProcs_length]; omega
  have heq : ArrayNative.arrReuseWrapper l i = ArrayNative.arrReuseBase l + (1 + 2 * l.ctors.length + i) := by
    simp only [ArrayNative.arrReuseWrapper, Lir.FunId]; omega
  rw [heq, arrRaw_reuseProc hlen main (1 + 2 * l.ctors.length + i) hk ll]
  simp only [ArrayNative.arrReuseProcs, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + 2 * l.ctors.length + i = (2 * l.ctors.length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  rw [show 2 * l.ctors.length + i - l.ctors.length = l.ctors.length + i by omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_zipIdx, hc]
  simp

theorem arrRaw_reuseUWrapper {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main i : Nat) {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrReuseUWrapper l i]? =
      let lay := Rt.Rc.CellLayout.ofFields c.arity c.tag
      some (mkReuseUWrapper lay (lay.cls?.getD 0)) := by
  have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hk : 1 + 3 * l.ctors.length + i < (ArrayNative.arrReuseProcs l).length := by
    rw [ArrayNative.arrReuseProcs_length]; omega
  have heq : ArrayNative.arrReuseUWrapper l i = ArrayNative.arrReuseBase l + (1 + 3 * l.ctors.length + i) := by
    simp only [ArrayNative.arrReuseUWrapper, Lir.FunId]; omega
  rw [heq, arrRaw_reuseProc hlen main (1 + 3 * l.ctors.length + i) hk ll]
  simp only [ArrayNative.arrReuseProcs, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 1 + 3 * l.ctors.length + i = (3 * l.ctors.length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  rw [show 3 * l.ctors.length + i - l.ctors.length = 2 * l.ctors.length + i by omega,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  rw [show 2 * l.ctors.length + i - l.ctors.length = l.ctors.length + i by omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left, List.getElem?_map, hc]
  rfl

theorem arrRaw_wrapSetUniq {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (k : ElemKind) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayUniq.setUniqId l k]? =
      some (ArrayUniq.wrapSetUniqFunc l.decProc k) := by
  have hk : 107 + ArrayUniq.elemKindIndex k < 128 := by
    have := ArrayUniq.elemKindIndex_lt k; omega
  have heq : ArrayUniq.setUniqId l k = ArrayNative.arrBase l + (107 + ArrayUniq.elemKindIndex k) := by
    simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayNative.arrBase, Lir.FunId]; omega
  rw [heq, arrRaw_arrayProc hlen main (107 + ArrayUniq.elemKindIndex k) hk ll]
  cases k with
  | boxed => rfl
  | packed pw => cases pw <;> rfl

theorem arrRaw_wrapEnsureUniq {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (k : ElemKind) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayUniq.ensureUniqId l k]? =
      some (ArrayUniq.wrapEnsureUniqFunc (ArrayNative.staticFns l) k) := by
  have hk : 112 + ArrayUniq.elemKindIndex k < 128 := by
    have := ArrayUniq.elemKindIndex_lt k; omega
  have heq : ArrayUniq.ensureUniqId l k = ArrayNative.arrBase l + (112 + ArrayUniq.elemKindIndex k) := by
    simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayNative.arrBase, Lir.FunId]; omega
  rw [heq, arrRaw_arrayProc hlen main (112 + ArrayUniq.elemKindIndex k) hk ll]
  cases k with
  | boxed => rfl
  | packed pw => cases pw <;> rfl

theorem arrRaw_drop {l : Layout} {funcs : List Lir.Func} (_hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[(ArrayNative.rawProgram l funcs main ll).funcs.size]? =
      some (Public.dropWrapper l.decProc) := by
  simp [rawPublicArrProgram]

set_option maxHeartbeats 800000 in
/-- The array-native Lir program satisfies `ArrWrapperOk` for all 107 static-kind array runtime
procs (15 boxed `Ops` + 12 boxed wrappers + 40 packed `Ops` + 40 static packed raw-ABI wrappers)! -/
theorem arrRaw_wrapperOk {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    ArrWrapperOk (rawPublicArrProgram l funcs main ll) (ArrayNative.staticFns l)
      (ArrayNative.arrStaticOpId l) ll where
  fns := {
    inc := arrRaw_inc_proc hlen main ll
    dec := arrRaw_dec_proc hlen main ll
    classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
    classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
    alloc := (arrRaw_arrayProc hlen main 2 (by omega) ll).trans rfl
    copy := (arrRaw_arrayProc hlen main 3 (by omega) ll).trans rfl
    incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl
  }
  dec := arrRaw_dec_proc hlen main ll
  size := (arrRaw_arrayProc hlen main 5 (by omega) ll).trans rfl
  get := (arrRaw_arrayProc hlen main 6 (by omega) ll).trans rfl
  set := (arrRaw_arrayProc hlen main 7 (by omega) ll).trans rfl
  push := (arrRaw_arrayProc hlen main 8 (by omega) ll).trans rfl
  pop := (arrRaw_arrayProc hlen main 9 (by omega) ll).trans rfl
  extract := (arrRaw_arrayProc hlen main 10 (by omega) ll).trans rfl
  copySlice := (arrRaw_arrayProc hlen main 11 (by omega) ll).trans rfl
  ofList := (arrRaw_arrayProc hlen main 12 (by omega) ll).trans rfl
  consCell := (arrRaw_arrayProc hlen main 13 (by omega) ll).trans rfl
  toList := (arrRaw_arrayProc hlen main 14 (by omega) ll).trans rfl
  packedFns := fun pw => by
    cases pw
    · exact {
        inc := arrRaw_inc_proc hlen main ll
        dec := arrRaw_dec_proc hlen main ll
        classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
        classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
        alloc := (arrRaw_arrayProc hlen main 27 (by omega) ll).trans rfl
        copy := (arrRaw_arrayProc hlen main 28 (by omega) ll).trans rfl
        incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl }
    · exact {
        inc := arrRaw_inc_proc hlen main ll
        dec := arrRaw_dec_proc hlen main ll
        classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
        classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
        alloc := (arrRaw_arrayProc hlen main 57 (by omega) ll).trans rfl
        copy := (arrRaw_arrayProc hlen main 58 (by omega) ll).trans rfl
        incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl }
    · exact {
        inc := arrRaw_inc_proc hlen main ll
        dec := arrRaw_dec_proc hlen main ll
        classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
        classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
        alloc := (arrRaw_arrayProc hlen main 37 (by omega) ll).trans rfl
        copy := (arrRaw_arrayProc hlen main 38 (by omega) ll).trans rfl
        incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl }
    · exact {
        inc := arrRaw_inc_proc hlen main ll
        dec := arrRaw_dec_proc hlen main ll
        classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
        classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
        alloc := (arrRaw_arrayProc hlen main 47 (by omega) ll).trans rfl
        copy := (arrRaw_arrayProc hlen main 48 (by omega) ll).trans rfl
        incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl }
  packedDec := fun pw => by cases pw <;> rfl
  packedGet := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 29 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 59 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 39 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 49 (by omega) ll).trans rfl
  packedSet := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 30 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 60 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 40 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 50 (by omega) ll).trans rfl
  packedPush := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 31 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 61 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 41 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 51 (by omega) ll).trans rfl
  packedPop := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 32 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 62 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 42 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 52 (by omega) ll).trans rfl
  packedExtract := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 33 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 63 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 43 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 53 (by omega) ll).trans rfl
  packedCopySlice := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 34 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 64 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 44 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 54 (by omega) ll).trans rfl
  packedOfList := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 35 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 65 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 45 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 55 (by omega) ll).trans rfl
  packedToList := fun pw => by
    cases pw
    · exact (arrRaw_arrayProc hlen main 36 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 66 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 46 (by omega) ll).trans rfl
    · exact (arrRaw_arrayProc hlen main 56 (by omega) ll).trans rfl
  wrapperBoxed := by
    intro op hsup
    cases op with
    | toLimbs | ofLimbs => simp [supportedArrOp] at hsup
    | empty => exact ⟨ArrayNative.arrOpWrapperId l 0, wrapEmpty, rfl, rfl,
        (arrRaw_arrayProc hlen main 15 (by omega) ll).trans rfl⟩
    | replicate => exact ⟨ArrayNative.arrOpWrapperId l 1, wrapReplicate (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 16 (by omega) ll).trans rfl⟩
    | size => exact ⟨ArrayNative.arrOpWrapperId l 2, wrapSize (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 17 (by omega) ll).trans rfl⟩
    | get => exact ⟨ArrayNative.arrOpWrapperId l 3, wrapGet (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 18 (by omega) ll).trans rfl⟩
    | set => exact ⟨ArrayNative.arrOpWrapperId l 4, wrapSet (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 19 (by omega) ll).trans rfl⟩
    | push => exact ⟨ArrayNative.arrOpWrapperId l 5, wrapPush (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 20 (by omega) ll).trans rfl⟩
    | pop => exact ⟨ArrayNative.arrOpWrapperId l 6, wrapPop (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 21 (by omega) ll).trans rfl⟩
    | append => exact ⟨ArrayNative.arrOpWrapperId l 7, wrapAppend (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 22 (by omega) ll).trans rfl⟩
    | extract => exact ⟨ArrayNative.arrOpWrapperId l 8, wrapExtract (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 23 (by omega) ll).trans rfl⟩
    | copySlice => exact ⟨ArrayNative.arrOpWrapperId l 9, wrapCopySlice (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 24 (by omega) ll).trans rfl⟩
    | ofList => exact ⟨ArrayNative.arrOpWrapperId l 10, wrapOfList (ArrayNative.staticFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 25 (by omega) ll).trans rfl⟩
    | toList => exact ⟨ArrayNative.arrOpWrapperId l 11, wrapToList (ArrayNative.staticFns l).boxed ll, rfl, rfl,
        (arrRaw_arrayProc hlen main 26 (by omega) ll).trans rfl⟩
  wrapperPacked := fun pw op => by
    cases op with
    | empty | size => rfl
    | toLimbs => exact fun _ => ⟨ArrayNative.toLimbsId l, rfl,
        (arrRaw_arrayProc hlen main 126 (by omega) ll).trans rfl⟩
    | ofLimbs => trivial
    | replicate =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 0, _, rfl, rfl, (arrRaw_arrayProc hlen main 67 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 0, _, rfl, rfl, (arrRaw_arrayProc hlen main 97 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 0, _, rfl, rfl, (arrRaw_arrayProc hlen main 77 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 0, _, rfl, rfl, (arrRaw_arrayProc hlen main 87 (by omega) ll).trans rfl⟩
    | get =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 1, _, rfl, rfl, (arrRaw_arrayProc hlen main 68 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 1, _, rfl, rfl, (arrRaw_arrayProc hlen main 98 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 1, _, rfl, rfl, (arrRaw_arrayProc hlen main 78 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 1, _, rfl, rfl, (arrRaw_arrayProc hlen main 88 (by omega) ll).trans rfl⟩
    | set =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 2, _, rfl, rfl, (arrRaw_arrayProc hlen main 69 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 2, _, rfl, rfl, (arrRaw_arrayProc hlen main 99 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 2, _, rfl, rfl, (arrRaw_arrayProc hlen main 79 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 2, _, rfl, rfl, (arrRaw_arrayProc hlen main 89 (by omega) ll).trans rfl⟩
    | push =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 3, _, rfl, rfl, (arrRaw_arrayProc hlen main 70 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 3, _, rfl, rfl, (arrRaw_arrayProc hlen main 100 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 3, _, rfl, rfl, (arrRaw_arrayProc hlen main 80 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 3, _, rfl, rfl, (arrRaw_arrayProc hlen main 90 (by omega) ll).trans rfl⟩
    | pop =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 4, _, rfl, rfl, (arrRaw_arrayProc hlen main 71 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 4, _, rfl, rfl, (arrRaw_arrayProc hlen main 101 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 4, _, rfl, rfl, (arrRaw_arrayProc hlen main 81 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 4, _, rfl, rfl, (arrRaw_arrayProc hlen main 91 (by omega) ll).trans rfl⟩
    | append =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 5, _, rfl, rfl, (arrRaw_arrayProc hlen main 72 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 5, _, rfl, rfl, (arrRaw_arrayProc hlen main 102 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 5, _, rfl, rfl, (arrRaw_arrayProc hlen main 82 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 5, _, rfl, rfl, (arrRaw_arrayProc hlen main 92 (by omega) ll).trans rfl⟩
    | extract =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 6, _, rfl, rfl, (arrRaw_arrayProc hlen main 73 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 6, _, rfl, rfl, (arrRaw_arrayProc hlen main 103 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 6, _, rfl, rfl, (arrRaw_arrayProc hlen main 83 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 6, _, rfl, rfl, (arrRaw_arrayProc hlen main 93 (by omega) ll).trans rfl⟩
    | copySlice =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 7, _, rfl, rfl, (arrRaw_arrayProc hlen main 74 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 7, _, rfl, rfl, (arrRaw_arrayProc hlen main 104 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 7, _, rfl, rfl, (arrRaw_arrayProc hlen main 84 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 7, _, rfl, rfl, (arrRaw_arrayProc hlen main 94 (by omega) ll).trans rfl⟩
    | ofList =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 8, _, rfl, rfl, (arrRaw_arrayProc hlen main 75 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 8, _, rfl, rfl, (arrRaw_arrayProc hlen main 105 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 8, _, rfl, rfl, (arrRaw_arrayProc hlen main 85 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 8, _, rfl, rfl, (arrRaw_arrayProc hlen main 95 (by omega) ll).trans rfl⟩
    | toList =>
      cases pw
      · exact ⟨ArrayNative.arrPackedWrapperId l .w8 9, _, rfl, rfl, (arrRaw_arrayProc hlen main 76 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w16 9, _, rfl, rfl, (arrRaw_arrayProc hlen main 106 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w32 9, _, rfl, rfl, (arrRaw_arrayProc hlen main 86 (by omega) ll).trans rfl⟩
      · exact ⟨ArrayNative.arrPackedWrapperId l .w64 9, _, rfl, rfl, (arrRaw_arrayProc hlen main 96 (by omega) ll).trans rfl⟩


/-! ## Section 4: `ArrayNative.consume`, `lower_parts`, and Stage Transfers -/

/-- The array lowering's uniqueness facts (`DropUniq.collectAll`: unique `set` sites and unique
releases), as `ArrayInline.lowerNative` computes them. -/
abbrev arrUniqSetsOf (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (natCells : Bool := false) :
    ArrayUniq.ProgramUniqSets :=
  DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs natCells)

theorem arrConsume_function_parts {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {original actual : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeFunction P l L f original uniqSets allowReuse = .ok actual) :
    actual.key = original.key ∧ actual.sig = original.sig ∧ actual.vars = original.vars ∧
      actual.regionFrame = original.regionFrame ∧ actual.blocks.length = original.blocks.length ∧
      (∀ {i : Nat} {block : Cfg.Block}, original.blocks[i]? = some block →
        ∃ body, block.body.mapM (fun instr => ArrayNative.consume P l L f instr uniqSets allowReuse) = .ok body ∧
          actual.blocks[i]? = some { block with body }) := by
  unfold ArrayNative.consumeFunction at h
  cases hb : original.blocks.mapM (fun b => do
      let body ← b.body.mapM (fun instr => ArrayNative.consume P l L f instr uniqSets allowReuse)
      pure { b with body }) with
  | error e => rw [hb] at h; cases h
  | ok blocks =>
    rw [hb] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst actual
    obtain ⟨hlen, each⟩ := Rt.Proof.except_mapM hb
    refine ⟨rfl, rfl, rfl, rfl, hlen, ?_⟩
    intro i block hblk
    obtain ⟨result, hr, hi⟩ := each hblk
    cases hm : block.body.mapM (fun instr => ArrayNative.consume P l L f instr uniqSets allowReuse) with
    | error e => rw [hm] at hr; cases hr
    | ok body =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
      subst result
      exact ⟨body, rfl, hi⟩

theorem arrConsumeAll_length {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse = .ok pairs) : pairs.length = P.base.size := by
  simpa [ArrayNative.consumeAll] using (Rt.Proof.except_mapM h).1

theorem arrConsumeAll_pair {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse = .ok pairs) {f : Nat} (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) L f original uniqSets allowReuse = .ok actual ∧
      pairs[f]? = some (f, actual) := by
  obtain ⟨pair, hp, hi⟩ := (Rt.Proof.except_mapM h).2 (j := f) (x := f) (by simp [hf])
  cases hfd : P.base.fun? f with
  | none => rw [hfd] at hp; cases hp
  | some orig =>
    simp only [hfd] at hp
    have hl_eq : (ArrayNative.consumeFunction P
        { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) } L f orig uniqSets allowReuse) =
        ArrayNative.consumeFunction P (layoutOf P) L f orig uniqSets allowReuse := rfl
    rw [hl_eq] at hp
    cases hl : ArrayNative.consumeFunction P (layoutOf P) L f orig uniqSets allowReuse with
    | error _ => rw [hl] at hp; cases hp
    | ok act =>
      rw [hl] at hp
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp
      subst pair
      exact ⟨orig, act, rfl, hl, hi⟩

theorem arrConsumeAll_keys {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse = .ok pairs) : pairs.map Prod.fst = List.range P.base.size := by
  have hlen := arrConsumeAll_length h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < P.base.size
  · obtain ⟨_, _, _, _, hget⟩ := arrConsumeAll_pair h hi
    simp [List.getElem?_map, hget, hi]
  · have hp : pairs[i]? = none := List.getElem?_eq_none (by omega)
    simp [List.getElem?_map, hp, hi]

theorem arrConsumeAll_entry {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse = .ok pairs) {f : Nat} (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) L f original uniqSets allowReuse = .ok actual ∧
      (consumed P pairs).fun? f = some actual := by
  obtain ⟨orig, act, hs, hc, hp⟩ := arrConsumeAll_pair h hf
  exact ⟨orig, act, hs, hc,
    Src.NatMap.get?_ofList (by rw [arrConsumeAll_keys h]; exact List.nodup_range)
      (List.mem_of_getElem? hp)⟩

private theorem mem_of_get?_foldl {α : Type} (xs : List (Nat × α)) (m : Src.NatMap α)
    (k : Nat) (v : α)
    (h : (xs.foldl (fun acc (p : Nat × α) => acc.insert p.1 p.2) m).get? k = some v) :
    (k, v) ∈ xs ∨ m.get? k = some v := by
  induction xs generalizing m with
  | nil => exact Or.inr h
  | cons p rest ih =>
    rcases ih (m.insert p.1 p.2) h with hmem | hins
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    · by_cases heq : k = p.1
      · subst heq; rw [Src.NatMap.get?_insert_self] at hins; cases hins
        exact Or.inl List.mem_cons_self
      · rw [Src.NatMap.get?_insert_ne m p.2 heq] at hins
        exact Or.inr hins

theorem arrConsumeAll_lookup_lt {P : Program} {L : Raw.ArrLayout} {pairs : List (Nat × Cfg.Fun)}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (h : ArrayNative.consumeAll P L uniqSets allowReuse = .ok pairs) {f : Nat} {fd : Cfg.Fun}
    (hf : (consumed P pairs).fun? f = some fd) : f < P.base.size := by
  have hmem : (f, fd) ∈ pairs := by
    rcases mem_of_get?_foldl pairs .leaf f fd hf with hm | hl
    · exact hm
    · cases hl
  have hfk : f ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨(f, fd), hmem, rfl⟩
  rw [arrConsumeAll_keys h] at hfk
  exact List.mem_range.mp hfk

/-- Any value whose certified shape satisfies `ArrayNative.isImmShape P cert` is non-`.loc`
in both plain-RC (`nc = false`) and counted-cells (`nc = true`) heaps. -/

theorem listLayoutMatches_spec {P : Program} {pairs : List (Nat × Cfg.Fun)} {ll : ListLayout}
    (hll : ll.ok = true)
    (hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true) :
    ∃ nilC consC,
      Fir.listCtors P.base.ctors P.base.known = some (nilC, consC) ∧
      ListCtorsMatch ll (some (nilC, consC)) ∧
      (CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
  unfold ArrayNative.listLayoutMatches at hm
  cases hlc : Fir.listCtors P.base.ctors P.base.known with
  | none => simp [hlc] at hm
  | some nc =>
    obtain ⟨nilC, consC⟩ := nc
    simp only [hlc, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hconsNeArr⟩, hn0⟩, hns0⟩, hnt⟩, hc2⟩, hcs0⟩, hct⟩, hcfk⟩, hnz⟩, hns⟩, hcz⟩, hcs⟩ := hm
    have hsp := Fir.listCtors_spec hlc
    have htags := ListLayout.ok_bounds hll
    have hnilTab : Fir.CtorInfo.ofKey (arrTablesOf P pairs).ctors nilC.key = some nilC := by
      rw [arrTablesOf_ctors]; exact hsp.2.2.2.2.1
    have hconsTab : Fir.CtorInfo.ofKey (arrTablesOf P pairs).ctors consC.key = some consC := by
      rw [arrTablesOf_ctors]; exact hsp.2.2.2.2.2
    have hnilNotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) nilC.key = false := by
      simp [Rt.Lower.isNatKey, arrTablesOf_known, hnz, hns]
    have hconsNotNat : Rt.Lower.isNatKey (arrTablesOf P pairs) consC.key = false := by
      simp [Rt.Lower.isNatKey, arrTablesOf_known, hcz, hcs]
    refine ⟨nilC, consC, rfl, ?_, ?_, ?_⟩
    · intro n c hEq; cases hEq
      exact ⟨hn0, hns0, hnt, hconsNeArr, hc2, hcs0, hct, hcfk⟩
    · exact ⟨⟨hnilTab, hnilNotNat, hnt ▸ htags.1⟩, by simp [Fir.CtorInfo.fieldless, Fir.CtorInfo.arity, hn0, hns0]⟩
    · exact ⟨⟨hconsTab, hconsNotNat, hct ▸ htags.2⟩, by simp [Fir.CtorInfo.fieldless, Fir.CtorInfo.arity, hc2, hcs0]⟩

theorem arrayInline_lowerNative_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Rt.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayInline.lowerNative config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ main pairs funcs,
      checkScopedProgram F bodies P borrows uniqs = true ∧
      !P.base.ctors.any (·.key == .arr) = true ∧
      P.base.known.natZero ≠ some .arr ∧ P.base.known.natSucc ≠ some .arr ∧
      ll.ok = true ∧
      ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
        ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true ∧
      Rt.checkSwitches P.base = .ok () ∧
      P.base.exports.head? = some main ∧
      (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true ∧
      Raw.arrLayoutOk F (arrLayoutOf F) = true ∧
      ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs ∧
      Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
        (List.range P.base.size) = .ok funcs ∧
      funcs.length = P.base.size ∧
      lowered.program =
        (ArrayInline.finishProgram (layoutOf P)
          (ArrayNative.rawProgram (layoutOf P)
            (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) main ll)).splitCriticalEdges ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.roots = rootsOf config P ∧
      lowered.program.check = .ok () := by
  unfold ArrayInline.lowerNative at accepted
  simp only [show checkScopedProgramN false F bodies P borrows uniqs =
    checkScopedProgram F bodies P borrows uniqs from rfl, Bool.false_eq_true, ↓reduceIte] at accepted
  cases hsc : checkScopedProgram F bodies P borrows uniqs with
  | false => simp [hsc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
    simp only [hsc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at accepted
    cases hna : (!P.base.ctors.any (·.key == .arr)) with
    | false => simp [hna, throw, throwThe, MonadExceptOf.throw] at accepted
    | true =>
      simp only [hna, ↓reduceIte] at accepted
      cases hkn : (P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr) with
      | false => simp [hkn, throw, throwThe, MonadExceptOf.throw] at accepted
      | true =>
        simp only [hkn, ↓reduceIte] at accepted
        simp only [Bool.and_eq_true, bne_iff_ne] at hkn
        cases hll : ll.ok with
        | false => simp [hll, throw, throwThe, MonadExceptOf.throw] at accepted
        | true =>
          simp only [hll, ↓reduceIte] at accepted
          cases hlm : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
              ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) with
          | false => simp [hlm, throw, throwThe, MonadExceptOf.throw] at accepted
          | true =>
            simp only [hlm, ↓reduceIte] at accepted
            cases hsw : Rt.checkSwitches P.base with
            | error _ => simp [hsw, Except.mapError] at accepted
            | ok u =>
              cases u
              simp only [hsw, Except.mapError] at accepted
              cases hm : P.base.exports.head? with
              | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at accepted
              | some main =>
                simp only [hm] at accepted
                split at accepted
                · next hokProp =>
                  have hok : ((layoutOf P).ctors.all fun c => (CellLayout.ofFields c.arity c.tag).ok) = true := hokProp
                  cases hal : Raw.arrLayoutOk F (ArrayNative.verifiedArrLayout F) with
                  | false => simp [hal, throw, throwThe, MonadExceptOf.throw] at accepted
                  | true =>
                    simp only [hal, ↓reduceIte] at accepted
                    cases hca : ArrayNative.consumeAll P (ArrayNative.verifiedArrLayout F)
                        (DropUniq.collectAll F bodies borrows uniqs
                          (Own.Plain.ownSigs F bodies borrows uniqs)) with
                    | error _ => simp [hca] at accepted
                    | ok pairs =>
                      simp only [hca] at accepted
                      split at accepted
                      · cases accepted
                      · next funcs hmapOk =>
                        split at hmapOk
                        · cases hmapOk
                        · next hfn' =>
                          cases hmapOk
                          have hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs)
                              (rootsOf config P) (List.range P.base.size) = .ok funcs := by
                            simpa [arrRawTablesOf, arrLayoutOf_eq, consumed, rootsOf, layoutOf, List.map_map] using hfn'
                          split at accepted
                          · cases accepted
                          · next u' hchk' =>
                            cases u'
                            simp only [Except.ok.injEq] at accepted
                            subst lowered
                            have hlen : funcs.length = P.base.size := by
                              simpa using (functionsRaw_spec hfn).1
                            have hprogEq :
                                (ArrayInline.finishProgram
                                    { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) }
                                    (ArrayNative.rawProgram
                                      { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) }
                                      (PtrEq.instrumentFuncs
                                        { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) }
                                        (PtrEq.buildPlan F (ArrayNative.verifiedArrLayout F) borrows) funcs) main ll)).splitCriticalEdges =
                                (ArrayInline.finishProgram (layoutOf P)
                                    (ArrayNative.rawProgram (layoutOf P)
                                      (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) main ll)).splitCriticalEdges := by
                              rw [arrPtrEqPlan, arrLayoutOf_eq]; rfl
                            exact ⟨main, pairs, funcs, rfl, by simpa using hna, hkn.1, hkn.2, rfl,
                              rfl, rfl, rfl, hok, by rw [arrLayoutOf_eq]; exact hal,
                              by rw [arrLayoutOf_eq]; exact hca, hfn, hlen,
                              hprogEq, rfl, rfl, rfl, rfl, hchk'⟩
                · cases accepted

theorem arrayPublic_lower_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ original, ArrayInline.lowerNative config F bodies P borrows uniqs ll = .ok original ∧
      lowered = Public.Spec.assemble original (layoutOf P) ∧
      lowered.runtime.program.check = .ok () := by
  unfold ArrayPublic.lower ArrayInline.lowerPublic at accepted
  cases hn : ArrayInline.lowerNative config F bodies P borrows uniqs ll with
  | error _ => simp [hn, bind, Except.bind] at accepted
  | ok original =>
    simp only [hn, bind, Except.bind, pure, Except.pure] at accepted
    cases hc : (Public.Spec.assemble original (layoutOf P)).runtime.program.check with
    | error _ =>
      simp [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted; cases accepted
    | ok u =>
      cases u
      simp only [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted
      simp only [Except.ok.injEq] at accepted
      subst lowered
      exact ⟨original, rfl, rfl, hc⟩

theorem arrFunction_receipt {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (hfns : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} (hf : f < P.base.size) :
    ∃ original fd params raw target starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (arrLayoutOf F) f original uniqSets = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      Rt.LowerRaw.functionRaw' (arrRawTablesOf F P pairs) f fd = .ok (params, raw) ∧
      Rt.Lower.reachClosed raw (Rt.Lower.reachable raw) = true ∧
      funcs[f]? = some target ∧
      target = Lir.Func.splitCriticalEdges {
        name := s!"f{f}", params, results := 1
        blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
        conv := Rt.Proof.convOf (rootsOf config P) f } ∧
      LoweredRaw (arrRawTablesOf F P pairs) f fd {
        name := s!"f{f}", params, results := 1, blocks := raw.toArray
        conv := Rt.Proof.convOf (rootsOf config P) f } starts ∧
      LoweredRaw.Unguarded {
        name := s!"f{f}", params, results := 1, blocks := raw.toArray
        conv := Rt.Proof.convOf (rootsOf config P) f } starts := by
  obtain ⟨original, fd, hsource, hconsume, hlookup⟩ := arrConsumeAll_entry hc hf
  obtain ⟨fd', target, hlookup', htarget, hindex⟩ :=
    (functionsRaw_spec hfns).2 (i := f) (f := f) (by simp [hf])
  rw [hlookup] at hlookup'; cases hlookup'
  obtain ⟨params, raw, hraw, hclosed, heq⟩ := functionRaw_spec htarget
  obtain ⟨starts, hlayout, hung⟩ := functionRaw'_lowered_unguarded hraw
    s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  exact ⟨original, fd, params, raw, target, starts, hsource, hconsume, hlookup, hraw, hclosed,
    hindex, heq, hlayout, hung⟩


theorem arrSource_raw_layout {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (arrLayoutOf F) f original uniqSets = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (arrRawSource config F P pairs) main ll).funcs[f]? =
        some (arrRawSource config F P pairs f) ∧
      LoweredRaw (arrRawTablesOf F P pairs) f fd (arrRawSource config F P pairs f) starts ∧
      LoweredRaw.Unguarded (arrRawSource config F P pairs f) starts := by
  obtain ⟨original, fd, params, raw, _, starts, horiginal, hc, hfd, hraw, _, _, _, layout, hung⟩ :=
    arrFunction_receipt consuming lowered range
  refine ⟨original, fd, starts, horiginal, hc, hfd, ?_, ?_, ?_⟩
  · rw [arrSourceStage_get, ite_eq_left range]
  · simpa [arrRawSource, hfd, hraw] using layout
  · simpa [arrRawSource, hfd, hraw] using hung


end IxCC.Cfg.Rc.Proof.Array
