import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Proof.Native.Activation
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Rt.Rc.Array.Proof.UnifiedOps
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease

/-! # Certified RC Array Proof Foundation (`IxCC.Cfg.Rc.Proof.Array.Activation`)

Defines the array-aware constructor invariants (`ArrValueCtorOk`, `ArrBodyCtorOk`,
`ArrHeapCtorOk`), the empty-array masking bridge (`maskEmptyArrVal` / `maskEmptyArrEnv`)
for reusing all scalar/immediate lowering lemmas, the array-native runtime program layout
and lookup lemmas (including `ArrWrapperOk` and `Gen.decArr`), and the activation /
heap / outcome relations (`ArrHeapState`, `ArrFrameState`, `ArrActivation`, `ArrReturned`,
`ArrResultAt`, `ArrCodeAdmission`) for the certified RC array route. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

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

/-- Cell body compatibility for the certified RC array route: either a table-bound
non-fieldless user constructor or a non-empty boxed array (`Fir.arrInfo n`, `n > 0`). -/
def ArrBodyCtorOk (tables : RTables) (body : Body) : Prop :=
  ((CtorOk tables body.ctor ∧ body.ctor.fieldless = false) ∨
    (body.ctor = Fir.arrInfo body.fields.length ∧ 0 < body.fields.length)) ∧
  ∀ value ∈ body.fields, ArrValueCtorOk tables value

/-- Heap compatibility for the certified RC array route. -/
def ArrHeapCtorOk (tables : RTables) (heap : Heap) : Prop :=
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

theorem ArrValueCtorOk.arr_ctor0_eq {tables : RTables}
    (hnoArr : !tables.ctors.any (·.key == .arr) = true)
    {v : RVal} (hv : ArrValueCtorOk tables v) {c : Fir.CtorInfo}
    (heq : v = .ctor0 c) (hk : c.key = .arr) : c = Fir.arrInfo 0 := by
  subst heq
  rcases hv with ⟨hc, _⟩ | rfl
  · exfalso
    have ht := hc.table
    unfold Fir.CtorInfo.ofKey at ht
    cases hf : tables.ctors.find? (·.key == c.key) with
    | none => simp [hf] at ht
    | some r =>
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq := List.find?_some hf
      have hany : tables.ctors.any (·.key == .arr) = true :=
        List.any_eq_true.mpr ⟨r, hmem, by rwa [hk] at hbeq⟩
      simp [hany] at hnoArr
  · rfl

theorem ArrValueCtorOk.nonArr_valueCtorOk {tables : RTables} {c : Fir.CtorInfo}
    (hv : ArrValueCtorOk tables (.ctor0 c)) (hne : c.key ≠ .arr) :
    ValueCtorOk tables (.ctor0 c) := by
  rcases hv with h | rfl
  · exact h
  · exact absurd rfl hne

theorem ArrBodyCtorOk.nonArr_ctorOk {tables : RTables} {body : Body}
    (hb : ArrBodyCtorOk tables body) (hne : body.ctor.key ≠ .arr) :
    CtorOk tables body.ctor ∧ body.ctor.fieldless = false := by
  rcases hb.1 with h | ⟨hctor, _⟩
  · exact h
  · exfalso; rw [hctor] at hne; exact hne rfl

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

theorem arrHeapCtorOk_empty (tables : RTables) : ArrHeapCtorOk tables {} := by
  intro l rc m b h; simp [Heap.cell?] at h

theorem ArrHeapCtorOk.sameBodies {tables : RTables} {H H' : Heap}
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

theorem ArrHeapCtorOk.changeCount {tables : RTables} {H H' : Heap}
    (before : ArrHeapCtorOk tables H) {f : Nat → Option Nat} {value : RVal}
    (effect : changeCount f H value = some H') : ArrHeapCtorOk tables H' :=
  before.sameBodies (changeCount_sameBodies effect)

theorem ArrHeapCtorOk.free {tables : RTables} {H : Heap}
    (before : ArrHeapCtorOk tables H) {l : Nat} (bound : l < H.size) :
    ArrHeapCtorOk tables (setCell H l .dead) := by
  intro k refs mode body cell
  rw [setCell_cell H l _ bound k] at cell
  by_cases equal : l = k
  · simp [equal] at cell
  · rw [ite_eq_right equal] at cell
    exact before k refs mode body cell

theorem ArrHeapCtorOk.alloc {tables : RTables} {H : Heap} {body : Body}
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

theorem ArrHeapCtorOk.releaseOne {tables : RTables} {H H' : Heap}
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

theorem ArrHeapCtorOk.dropAll {tables : RTables} (H : Heap) (pending : List RVal) {H' : Heap}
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

theorem ArrHeapCtorOk.incList {tables : RTables} {H H' : Heap} {vs : List RVal}
    (before : ArrHeapCtorOk tables H) (hi : Own.Plain.incList H vs = some H') :
    ArrHeapCtorOk tables H' := by
  induction vs generalizing H with
  | nil => simp [Own.Plain.incList] at hi; subst hi; exact before
  | cons v vs ih =>
    simp only [Own.Plain.incList, bind, Option.bind] at hi
    cases h1 : Own.Rc.inc H v 1 with
    | none => simp [h1] at hi
    | some H₁ => rw [h1] at hi; exact ih (before.changeCount h1) hi

theorem ArrHeapCtorOk.reuseCell {tables : RTables} {H H' : Heap} {l : Nat} {b : Body} {r : RVal}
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

theorem ArrHeapCtorOk.evalAction {tables : RTables} {ρ : Own.Env} {H H' : Heap}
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

theorem ArrHeapCtorOk.asListAux {tables : RTables} {H : Heap} (before : ArrHeapCtorOk tables H)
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
    ∀ {xs : List RVal} {H H' : Heap} {acc r : RVal},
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

/-- Every `Own.Plain.evalArr` preserves `ArrHeapCtorOk` and returns an `ArrValueCtorOk` value. -/
theorem ArrHeapCtorOk.evalArr {tables : RTables} {H H' : Heap}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hlc : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk tables nilC ∧ nilC.fieldless = true) ∧
      (CtorOk tables consC ∧ consC.fieldless = false))
    {op : Src.ArrOp} {vs : List RVal} {res : RVal}
    (before : ArrHeapCtorOk tables H) (hvs : ∀ v ∈ vs, ArrValueCtorOk tables v)
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H')) :
    ArrHeapCtorOk tables H' ∧ ArrValueCtorOk tables res := by
  have horigOk : ∀ u, Own.Plain.ElemOrigin H lc op vs u → ArrValueCtorOk tables u := by
    intro u hor
    rcases hor with hcons | ⟨a, ha, fs, has, hu⟩ | ⟨nilC, consC, _, l, _, fs, has, hu⟩
    · exact hvs u (Own.Plain.mem_consumedVals hcons)
    · cases a with
      | loc l =>
        cases hcl : H.cell? l with
        | none => simp [Own.RVal.asArr, hcl] at has
        | some c =>
          cases c with
          | dead => simp [Own.RVal.asArr, hcl] at has
          | live rc m bd =>
            simp only [Own.RVal.asArr, hcl] at has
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
    · exact before.asListAux (H.size + 1) has u hu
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
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq,
          Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨before.dropAll H _ hd, ?_⟩
        rcases hvalOrig with ⟨_, n, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, a, ha, fs, has, hu⟩
        · trivial
        · trivial
        · exact horigOk u (Or.inr (Or.inl ⟨a, ha, fs, has, hu⟩))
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
          ⟨Or.inr ⟨rfl, Nat.zero_lt_succ _⟩, fun z hz => horigOk z (husOrig z hz)⟩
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

/-! ## Section 2: Empty-Array Masking Bridge (Reusing Scalar Lowering Proofs) -/

/-- Replace the empty-array immediate `.ctor0 (Fir.arrInfo 0)` by `.erased`.
Both have exact machine word `1 = ctor0Word 0 = erasedWord`, so all word-level
and scalar-primitive invariants are preserved identically. -/
def maskEmptyArrVal : RVal → RVal
  | .ctor0 c => if c = Fir.arrInfo 0 then .erased else .ctor0 c
  | v => v

/-- Pointwise empty-array masking of an `Own.Env`. -/
def maskEmptyArrEnv (ρ : Own.Env) : Own.Env := ρ.map maskEmptyArrVal

private theorem natMap_get?_map {α β : Type} (f : α → β) (m : Src.NatMap α) (k : Nat) :
    (m.map f).get? k = (m.get? k).map f := by
  induction m generalizing k with
  | leaf => rfl
  | node v z o ihz iho =>
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact ihz _
      · exact iho _

private theorem natMap_map_setF {α β : Type} (f : α → β) (fuel : Nat) (m : Src.NatMap α)
    (k : Nat) (x : Option α) :
    (Src.NatMap.setF fuel m k x).map f = Src.NatMap.setF fuel (m.map f) k (x.map f) := by
  induction fuel generalizing m k with
  | zero => cases m <;> rfl
  | succ fuel ih =>
    cases m with
    | leaf =>
      simp only [Src.NatMap.setF, Src.NatMap.parts, Src.NatMap.map]
      split
      · rfl
      · split
        · simp [Src.NatMap.map, ih]
        · simp [Src.NatMap.map, ih]
    | node v z o =>
      simp only [Src.NatMap.setF, Src.NatMap.parts, Src.NatMap.map]
      split
      · rfl
      · split
        · simp [Src.NatMap.map, ih]
        · simp [Src.NatMap.map, ih]

private theorem natMap_map_insert {α β : Type} (f : α → β) (m : Src.NatMap α) (k : Nat) (x : α) :
    (m.insert k x).map f = (m.map f).insert k (f x) :=
  natMap_map_setF f (k + 1) m k (some x)

theorem maskEmptyArrEnv_get? (ρ : Own.Env) (x : Nat) :
    (maskEmptyArrEnv ρ).get? x = (ρ.get? x).map maskEmptyArrVal :=
  natMap_get?_map maskEmptyArrVal ρ x

theorem valueWord_maskEmptyArrVal (addresses : AddressMap) (v : RVal) :
    valueWord addresses (maskEmptyArrVal v) = valueWord addresses v := by
  cases v with
  | lit _ | loc _ | erased => rfl
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    split
    · next h => subst h; rfl
    · rfl

theorem valueCtorOk_maskEmptyArrVal {tables : RTables} {v : RVal} (h : ArrValueCtorOk tables v) :
    ValueCtorOk tables (maskEmptyArrVal v) := by
  cases v with
  | lit _ | loc _ | erased => trivial
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    split
    · trivial
    · next hne =>
      rcases h with hc | rfl
      · exact hc
      · exact absurd rfl hne

theorem bounded_maskEmptyArrVal {n : Nat} {v : RVal} (h : Own.Plain.Bounded n v) :
    Own.Plain.Bounded n (maskEmptyArrVal v) := by
  cases v with
  | lit _ | loc _ | erased => exact h
  | ctor0 c => simp only [maskEmptyArrVal]; split <;> trivial

theorem envBounded_maskEmptyArrEnv {n : Nat} {ρ : Own.Env} (h : Own.Plain.EnvBounded n ρ) :
    Own.Plain.EnvBounded n (maskEmptyArrEnv ρ) := by
  intro x v hx
  rw [maskEmptyArrEnv_get?] at hx
  cases hg : ρ.get? x with
  | none => simp [hg] at hx
  | some u =>
    simp only [hg, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact bounded_maskEmptyArrVal (h x u hg)

theorem fusedWords_to_mask {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env} (h : FusedWords addresses D bound ρ ρl) :
    FusedWords addresses D bound (maskEmptyArrEnv ρ) ρl where
  dom := fun {y v} hy => by
    rw [maskEmptyArrEnv_get?] at hy
    cases hg : ρ.get? y with
    | none => simp [hg] at hy
    | some u => exact h.dom hg
  word := fun {y v} hy hD => by
    rw [maskEmptyArrEnv_get?] at hy
    cases hg : ρ.get? y with
    | none => simp [hg] at hy
    | some u =>
      simp only [hg, Option.map_some, Option.some.injEq] at hy
      subst hy
      obtain ⟨w, hvw, hw⟩ := h.word hg hD
      exact ⟨w, by rw [valueWord_maskEmptyArrVal]; exact hvw, hw⟩

theorem fusedWords_from_mask {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {ρ : Own.Env} {ρl : Lir.Env}
    (h : FusedWords addresses D bound (maskEmptyArrEnv ρ) ρl) :
    FusedWords addresses D bound ρ ρl where
  dom := fun {y v} hy => h.dom (by rw [maskEmptyArrEnv_get?, hy]; rfl)
  word := fun {y v} hy hD => by
    obtain ⟨w, hvw, hw⟩ := h.word (by rw [maskEmptyArrEnv_get?, hy]; rfl) hD
    exact ⟨w, by rwa [valueWord_maskEmptyArrVal] at hvw, hw⟩

theorem fusedCtorOk_to_mask {tables : RTables} {F : Nat → Prop} {ρ : Own.Env}
    (h : ArrFusedCtorOk tables F ρ) : FusedCtorOk tables F (maskEmptyArrEnv ρ) := by
  intro x v hx hnf
  rw [maskEmptyArrEnv_get?] at hx
  cases hg : ρ.get? x with
  | none => simp [hg] at hx
  | some u =>
    simp only [hg, Option.map_some, Option.some.injEq] at hx
    subst hx
    exact valueCtorOk_maskEmptyArrVal (h x u hg hnf)

theorem maskEmptyArrEnv_insert (ρ : Own.Env) (x : Nat) (v : RVal) :
    maskEmptyArrEnv (ρ.insert x v) = (maskEmptyArrEnv ρ).insert x (maskEmptyArrVal v) :=
  natMap_map_insert maskEmptyArrVal ρ x v

theorem evalArg_maskEmptyArrEnv (ρ : Own.Env) (a : Fir.Arg) :
    Own.evalArg (maskEmptyArrEnv ρ) a = (Own.evalArg ρ a).map maskEmptyArrVal := by
  cases a with
  | var x => exact maskEmptyArrEnv_get? ρ x
  | lit l => rfl
  | erased => rfl

theorem evalArgs_maskEmptyArrEnv (ρ : Own.Env) (args : List Fir.Arg) :
    Own.evalArgs (maskEmptyArrEnv ρ) args = (Own.evalArgs ρ args).map (List.map maskEmptyArrVal) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [Own.evalArgs, evalArg_maskEmptyArrEnv, ih]
    cases Own.evalArg ρ a <;> cases Own.evalArgs ρ rest <;> rfl

theorem maskEmptyArrVal_id_of_nonArr_ctor0 {v : RVal} (h : v ≠ .ctor0 (Fir.arrInfo 0)) :
    maskEmptyArrVal v = v := by
  cases v with
  | lit _ | loc _ | erased => rfl
  | ctor0 c =>
    simp only [maskEmptyArrVal]
    split
    · next hc => subst hc; exact absurd rfl h
    · rfl

theorem natArgs_maskEmptyArrVal (vs : List RVal) :
    Own.natArgs (vs.map maskEmptyArrVal) = Own.natArgs vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases v with
    | lit l => cases l <;> simp [maskEmptyArrVal, Own.natArgs, ih]
    | loc _ | erased => simp [maskEmptyArrVal, Own.natArgs]
    | ctor0 c =>
      simp only [List.map_cons, maskEmptyArrVal]
      split <;> simp [Own.natArgs]

theorem primResult_mask {T : Own.Tables} (hnoArr : !T.ctors.any (·.key == .arr) = true)
    (op : Lam.Prim) (vs : List RVal) {v : RVal} (h : Own.primResult T op vs = .ok v) :
    Own.primResult T op (vs.map maskEmptyArrVal) = .ok v ∧ maskEmptyArrVal v = v := by
  have hsame : Own.primResult T op (vs.map maskEmptyArrVal) = Own.primResult T op vs := by
    simp [Own.primResult, natArgs_maskEmptyArrVal]
  refine ⟨hsame.trans h, ?_⟩
  unfold Own.primResult at h
  cases hna : Own.natArgs vs with
  | none => simp [hna] at h
  | some ns =>
    simp only [hna] at h
    cases hs : op.sem ns with
    | none => simp [hs] at h
    | some pv =>
      simp only [hs] at h
      cases pv with
      | nat n => cases h; rfl
      | bool b =>
        cases hk : (if b then T.known.boolTrue else T.known.boolFalse) with
        | none => simp [hk] at h
        | some k =>
          simp only [hk] at h
          unfold Own.ctor0Of Fir.CtorInfo.ofKey at h
          cases hf : T.ctors.find? (·.key == k) with
          | none => simp [hf, Sem.Result.ofOption] at h
          | some info =>
            simp only [hf, Option.map_some] at h
            let c : Fir.CtorInfo :=
              { key := k, tag := info.tag, nobj := info.arity
                fieldKinds := List.replicate info.arity .shared }
            change Sem.Result.ofOption (if c.fieldless = true then some (.ctor0 c) else none) = .ok v at h
            by_cases hfl : c.fieldless = true
            · simp only [hfl, ↓reduceIte, Sem.Result.ofOption, Sem.Result.ok.injEq] at h
              cases h
              have hne : c ≠ Fir.arrInfo 0 := by
                intro heq
                have hkArr : k = .arr := by
                  have := congrArg Fir.CtorInfo.key heq
                  simpa [c, Fir.arrInfo] using this
                have hmem := List.mem_of_find?_eq_some hf
                have hbeq : (info.key == k) = true :=
                  List.find?_some (p := fun (x : Lam.CtorInfo) => x.key == k) hf
                rw [hkArr] at hbeq
                have hany : T.ctors.any (·.key == .arr) = true :=
                  List.any_eq_true.mpr ⟨info, hmem, hbeq⟩
                simp [hany] at hnoArr
              simp [maskEmptyArrVal, hne]
            · simp [hfl, Sem.Result.ofOption] at h

/-! ## Section 3: Array-Native Program Layout & Index Lookups -/

/-- Lowering tables for the certified RC array route (always tagged / `NoRaw`). -/
def arrTablesOf (P : Program) (pairs : List (Nat × Cfg.Fun)) : RTables :=
  { Rt.Lower.tables (consumed P pairs) with
    natPow := (layoutOf P).init + 1, natGcd := (layoutOf P).init + 2 }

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

theorem keyKind_arr_none {T : RTables}
    (hnoArr : !T.ctors.any (·.key == .arr) = true)
    (hnoZ : T.known.natZero ≠ some .arr)
    (hnoS : T.known.natSucc ≠ some .arr) :
    Rt.Lower.keyKind T .arr = none := by
  unfold Rt.Lower.keyKind
  have hz : (T.known.natZero == some .arr) = false := beq_false_of_ne hnoZ
  have hs : (T.known.natSucc == some .arr) = false := beq_false_of_ne hnoS
  have hof : Fir.CtorInfo.ofKey T.ctors .arr = none := by
    unfold Fir.CtorInfo.ofKey
    cases hf : T.ctors.find? (·.key == .arr) with
    | none => rfl
    | some c =>
      exfalso
      have hmem := List.mem_of_find?_eq_some hf
      have hbeq := List.find?_some hf
      have hany : T.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c, hmem, hbeq⟩
      simp [hany] at hnoArr
  simp [hz, hs, hof]

/-- All runtime procedures appended after user functions in `ArrayPublic.lower`. -/
def arrRuntimeFunctions (l : Layout) (ll : ListLayout := {}) : List Lir.Func :=
  ArrayNative.wrappers l ++ ArrayNative.procedures l ++
    [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
    ArrayNative.arrayProcs l ll ++ [Public.dropWrapper l.decProc]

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

def arrRawSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1, blocks := raw.toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

def arrPrunedSource (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Func :=
  match (consumed P pairs).fun? f with
  | none => default
  | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
    | .error _ => default
    | .ok (params, raw) => {
      name := s!"f{f}", params, results := 1
      blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
      conv := Rt.Proof.convOf (rootsOf config P) f }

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
  · next hf => simp [List.getElem?_map, hf]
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

theorem arrWrapperFuncsAdaptive_length (t : ArrAdaptiveFns) {ll : ListLayout} :
    (arrWrapperFuncsAdaptive t ll).length = 12 := rfl

theorem arrExtraProcsAdaptive_length (t : ArrAdaptiveFns) {ll : ListLayout} :
    (arrExtraProcsAdaptive t ll).length = 34 := rfl

theorem arrProcs_length (l : Layout) {ll : ListLayout} :
    (ArrayNative.arrayProcs l ll).length = 61 := rfl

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
        ArrayNative.arrayProcs l ll ++ [Public.dropWrapper l.decProc])[k]? := by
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
    (main k : Nat) (hk : k < 61) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[ArrayNative.arrBase l + k]? =
      (ArrayNative.arrayProcs l ll)[k]? := by
  rw [show ArrayNative.arrBase l + k = l.init + (3 + k) by simp [ArrayNative.arrBase]; omega,
    arrRaw_after_procs hlen main (3 + k) ll]
  change (([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func) ++
    (ArrayNative.arrayProcs l ll ++ [Public.dropWrapper l.decProc]))[3 + k]? = _
  rw [show 3 + k = ([Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] : List Lir.Func).length + k from rfl,
    suffix_at, List.getElem?_append_left (by rw [arrProcs_length]; exact hk)]

theorem arrRaw_drop {l : Layout} {funcs : List Lir.Func} (_hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    (rawPublicArrProgram l funcs main ll).funcs[(ArrayNative.rawProgram l funcs main ll).funcs.size]? =
      some (Public.dropWrapper l.decProc) := by
  simp [rawPublicArrProgram]

/-- The array-native Lir program satisfies `ArrWrapperOk` for all 61 adaptive array runtime procs
(15 boxed `Ops` + 12 adaptive tagged-ABI wrappers + 34 packed/widen/promote/mixed/dispatch procs)! -/
theorem arrRaw_wrapperOk {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout := {}) :
    ArrWrapperOk (rawPublicArrProgram l funcs main ll) (ArrayNative.adaptiveFns l)
      (fun op => (arrOpIndex op).map (ArrayNative.arrOpWrapperId l)) ll where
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
  u8Fns := {
    inc := arrRaw_inc_proc hlen main ll
    dec := arrRaw_dec_proc hlen main ll
    classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
    classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
    alloc := (arrRaw_arrayProc hlen main 27 (by omega) ll).trans rfl
    copy := (arrRaw_arrayProc hlen main 28 (by omega) ll).trans rfl
    incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl
  }
  u8Dec := rfl
  u8Get := (arrRaw_arrayProc hlen main 29 (by omega) ll).trans rfl
  u8Set := (arrRaw_arrayProc hlen main 30 (by omega) ll).trans rfl
  u8Push := (arrRaw_arrayProc hlen main 31 (by omega) ll).trans rfl
  u8Pop := (arrRaw_arrayProc hlen main 32 (by omega) ll).trans rfl
  u8Extract := (arrRaw_arrayProc hlen main 33 (by omega) ll).trans rfl
  u8CopySlice := (arrRaw_arrayProc hlen main 34 (by omega) ll).trans rfl
  u8OfList := (arrRaw_arrayProc hlen main 35 (by omega) ll).trans rfl
  u8ToList := (arrRaw_arrayProc hlen main 36 (by omega) ll).trans rfl
  u32Fns := {
    inc := arrRaw_inc_proc hlen main ll
    dec := arrRaw_dec_proc hlen main ll
    classFor := (arrRaw_arrayProc hlen main 0 (by omega) ll).trans rfl
    classWords := (arrRaw_arrayProc hlen main 1 (by omega) ll).trans rfl
    alloc := (arrRaw_arrayProc hlen main 37 (by omega) ll).trans rfl
    copy := (arrRaw_arrayProc hlen main 38 (by omega) ll).trans rfl
    incs := (arrRaw_arrayProc hlen main 4 (by omega) ll).trans rfl
  }
  u32Dec := rfl
  u32Get := (arrRaw_arrayProc hlen main 39 (by omega) ll).trans rfl
  u32Set := (arrRaw_arrayProc hlen main 40 (by omega) ll).trans rfl
  u32Push := (arrRaw_arrayProc hlen main 41 (by omega) ll).trans rfl
  u32Pop := (arrRaw_arrayProc hlen main 42 (by omega) ll).trans rfl
  u32Extract := (arrRaw_arrayProc hlen main 43 (by omega) ll).trans rfl
  u32CopySlice := (arrRaw_arrayProc hlen main 44 (by omega) ll).trans rfl
  u32OfList := (arrRaw_arrayProc hlen main 45 (by omega) ll).trans rfl
  u32ToList := (arrRaw_arrayProc hlen main 46 (by omega) ll).trans rfl
  widenU8ToU32 := (arrRaw_arrayProc hlen main 47 (by omega) ll).trans rfl
  widenU8ToBoxed := (arrRaw_arrayProc hlen main 48 (by omega) ll).trans rfl
  widenU32ToBoxed := (arrRaw_arrayProc hlen main 49 (by omega) ll).trans rfl
  promoteU8ToU32 := (arrRaw_arrayProc hlen main 50 (by omega) ll).trans rfl
  promoteU8ToBoxed := (arrRaw_arrayProc hlen main 51 (by omega) ll).trans rfl
  promoteU32ToBoxed := (arrRaw_arrayProc hlen main 52 (by omega) ll).trans rfl
  copySliceU8U32 := (arrRaw_arrayProc hlen main 53 (by omega) ll).trans rfl
  copySliceU8Boxed := (arrRaw_arrayProc hlen main 54 (by omega) ll).trans rfl
  copySliceU32U8 := (arrRaw_arrayProc hlen main 55 (by omega) ll).trans rfl
  copySliceU32Boxed := (arrRaw_arrayProc hlen main 56 (by omega) ll).trans rfl
  copySliceBoxedU8 := (arrRaw_arrayProc hlen main 57 (by omega) ll).trans rfl
  copySliceBoxedU32 := (arrRaw_arrayProc hlen main 58 (by omega) ll).trans rfl
  extractAny := (arrRaw_arrayProc hlen main 59 (by omega) ll).trans rfl
  copySliceAny := (arrRaw_arrayProc hlen main 60 (by omega) ll).trans rfl
  wrapper := by
    intro op hsup
    cases op with
    | empty => exact ⟨ArrayNative.arrOpWrapperId l 0, wrapEmpty, rfl, rfl,
        (arrRaw_arrayProc hlen main 15 (by omega) ll).trans rfl⟩
    | replicate => exact ⟨ArrayNative.arrOpWrapperId l 1, wrapReplicateAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 16 (by omega) ll).trans rfl⟩
    | size => exact ⟨ArrayNative.arrOpWrapperId l 2, wrapSize (ArrayNative.adaptiveFns l).boxed, rfl, rfl,
        (arrRaw_arrayProc hlen main 17 (by omega) ll).trans rfl⟩
    | get => exact ⟨ArrayNative.arrOpWrapperId l 3, wrapGetAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 18 (by omega) ll).trans rfl⟩
    | set => exact ⟨ArrayNative.arrOpWrapperId l 4, wrapSetAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 19 (by omega) ll).trans rfl⟩
    | push => exact ⟨ArrayNative.arrOpWrapperId l 5, wrapPushAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 20 (by omega) ll).trans rfl⟩
    | pop => exact ⟨ArrayNative.arrOpWrapperId l 6, wrapPopAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 21 (by omega) ll).trans rfl⟩
    | append => exact ⟨ArrayNative.arrOpWrapperId l 7, wrapAppend (ArrayNative.adaptiveFns l).polyView, rfl, rfl,
        (arrRaw_arrayProc hlen main 22 (by omega) ll).trans rfl⟩
    | extract => exact ⟨ArrayNative.arrOpWrapperId l 8, wrapExtract (ArrayNative.adaptiveFns l).polyView, rfl, rfl,
        (arrRaw_arrayProc hlen main 23 (by omega) ll).trans rfl⟩
    | copySlice => exact ⟨ArrayNative.arrOpWrapperId l 9, wrapCopySlice (ArrayNative.adaptiveFns l).polyView, rfl, rfl,
        (arrRaw_arrayProc hlen main 24 (by omega) ll).trans rfl⟩
    | ofList => exact ⟨ArrayNative.arrOpWrapperId l 10, wrapOfListAdaptive (ArrayNative.adaptiveFns l), rfl, rfl,
        (arrRaw_arrayProc hlen main 25 (by omega) ll).trans rfl⟩
    | toList => exact ⟨ArrayNative.arrOpWrapperId l 11, wrapToListAdaptive (ArrayNative.adaptiveFns l) ll, rfl, rfl,
        (arrRaw_arrayProc hlen main 26 (by omega) ll).trans rfl⟩

/-! ## Section 4: `ArrayNative.consume`, `lower_parts`, and Stage Transfers -/

theorem arrConsume_function_parts {P : Program} {l : Layout} {original actual : Cfg.Fun}
    (h : ArrayNative.consumeFunction P l original = .ok actual) :
    actual.key = original.key ∧ actual.sig = original.sig ∧ actual.vars = original.vars ∧
      actual.regionFrame = original.regionFrame ∧ actual.blocks.length = original.blocks.length ∧
      (∀ {i : Nat} {block : Cfg.Block}, original.blocks[i]? = some block →
        ∃ body, block.body.mapM (ArrayNative.consume P l) = .ok body ∧
          actual.blocks[i]? = some { block with body }) := by
  unfold ArrayNative.consumeFunction at h
  cases hb : original.blocks.mapM (fun b => do
      let body ← b.body.mapM (ArrayNative.consume P l)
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
    cases hm : block.body.mapM (ArrayNative.consume P l) with
    | error e => rw [hm] at hr; cases hr
    | ok body =>
      simp only [hm, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
      subst result
      exact ⟨body, rfl, hi⟩

theorem arrConsumeAll_length {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (h : ArrayNative.consumeAll P = .ok pairs) : pairs.length = P.base.size := by
  simpa [ArrayNative.consumeAll] using (Rt.Proof.except_mapM h).1

theorem arrConsumeAll_pair {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (h : ArrayNative.consumeAll P = .ok pairs) {f : Nat} (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) original = .ok actual ∧
      pairs[f]? = some (f, actual) := by
  obtain ⟨pair, hp, hi⟩ := (Rt.Proof.except_mapM h).2 (j := f) (x := f) (by simp [hf])
  cases hfd : P.base.fun? f with
  | none => rw [hfd] at hp; cases hp
  | some orig =>
    simp only [hfd] at hp
    have hl_eq : (ArrayNative.consumeFunction P
        { sourceCount := P.base.size, ctors := P.base.ctors.filter (fun c => c.arity > 0) } orig) =
        ArrayNative.consumeFunction P (layoutOf P) orig := rfl
    rw [hl_eq] at hp
    cases hl : ArrayNative.consumeFunction P (layoutOf P) orig with
    | error _ => rw [hl] at hp; cases hp
    | ok act =>
      rw [hl] at hp
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hp
      subst pair
      exact ⟨orig, act, rfl, hl, hi⟩

theorem arrConsumeAll_keys {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (h : ArrayNative.consumeAll P = .ok pairs) : pairs.map Prod.fst = List.range P.base.size := by
  have hlen := arrConsumeAll_length h
  apply List.ext_getElem?
  intro i
  by_cases hi : i < P.base.size
  · obtain ⟨_, _, _, _, hget⟩ := arrConsumeAll_pair h hi
    simp [List.getElem?_map, hget, hi]
  · have hp : pairs[i]? = none := List.getElem?_eq_none (by omega)
    simp [List.getElem?_map, hp, hi]

theorem arrConsumeAll_entry {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (h : ArrayNative.consumeAll P = .ok pairs) {f : Nat} (hf : f < P.base.size) :
    ∃ original actual,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) original = .ok actual ∧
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

theorem arrConsumeAll_lookup_lt {P : Program} {pairs : List (Nat × Cfg.Fun)}
    (h : ArrayNative.consumeAll P = .ok pairs) {f : Nat} {fd : Cfg.Fun}
    (hf : (consumed P pairs).fun? f = some fd) : f < P.base.size := by
  have hmem : (f, fd) ∈ pairs := by
    rcases mem_of_get?_foldl pairs .leaf f fd hf with hm | hl
    · exact hm
    · cases hl
  have hfk : f ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨(f, fd), hmem, rfl⟩
  rw [arrConsumeAll_keys h] at hfk
  exact List.mem_range.mp hfk

theorem arrConsume_inc (P : Program) (l : Layout) (dummy x : Nat) :
    ArrayNative.consume P l (marker P.base.size dummy (.inc x 1)) =
      .ok (marker P.base.size dummy (.inc x 1)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, pure, Except.pure]

theorem arrConsume_dec (P : Program) (l : Layout) (dummy x : Nat) :
    ArrayNative.consume P l (marker P.base.size dummy (.dec x)) =
      .ok (marker P.base.size dummy (.dec x)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, pure, Except.pure]

theorem arrConsume_not_reuse {P : Program} {l : Layout} {i j : Cfg.Instr}
    (hc : ArrayNative.consume P l i = .ok j) (hr : isReuseOp P.base.size i = true) : False := by
  have hnotRes : reserved P.base.size i = false := by
    cases i with
    | bind _ rhs =>
      cases rhs with
      | fir fr =>
        cases fr with
        | call f _ =>
          simp only [isReuseOp, Bool.or_eq_true, beq_iff_eq] at hr
          simp only [reserved]
          rcases hr with hf | hf <;> subst hf <;>
            simp [show ∀ n : Nat, ¬ (n + 2 = n) from fun n => by omega,
              show ∀ n : Nat, ¬ (n + 2 = n + 1) from fun n => by omega,
              show ∀ n : Nat, ¬ (n + 3 = n) from fun n => by omega,
              show ∀ n : Nat, ¬ (n + 3 = n + 1) from fun n => by omega]
        | _ => simp [isReuseOp] at hr
      | _ => simp [isReuseOp] at hr
  simp [ArrayNative.consume, hnotRes, hr, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at hc

theorem arrConsume_user_call {P : Program} {l : Layout} {x f : Nat} {args : List Fir.Arg}
    (hf : f < P.base.size) :
    ArrayNative.consume P l (.bind x (.fir (.call f args))) = .ok (.bind x (.fir (.call f args))) := by
  have h1 : f ≠ P.base.size := by omega
  have h2 : f ≠ P.base.size + 1 := by omega
  have h3 : f ≠ P.base.size + 2 := by omega
  have h4 : f ≠ P.base.size + 3 := by omega
  have hres : reserved P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [reserved, h1, h2]
  have hru : isReuseOp P.base.size (.bind x (.fir (.call f args))) = false := by
    simp [isReuseOp, h3, h4]
  simp [ArrayNative.consume, hres, hru, pure, Except.pure]

theorem arrConsume_arg (P : Program) (l : Layout) (x : Nat) (a : Fir.Arg) :
    ArrayNative.consume P l (.bind x (.fir (.arg a))) = .ok (.bind x (.fir (.arg a))) := by
  simp [ArrayNative.consume, reserved, isReuseOp, pure, Except.pure]

theorem arrConsume_proj (P : Program) (l : Layout) (x y i : Nat) (k : Key.CtorKey) :
    ArrayNative.consume P l (.bind x (.proj y k i)) = .ok (.bind x (.proj y k i)) := by
  simp [ArrayNative.consume, reserved, isReuseOp, pure, Except.pure]

theorem arrConsume_prim_nonArr (P : Program) (l : Layout) (x : Nat) {op : Lam.Prim}
    (h : ∀ a, op ≠ .arr a) (args : List Fir.Arg) :
    ArrayNative.consume P l (.bind x (.fir (.prim op args))) =
      .ok (.bind x (.fir (.prim op args))) := by
  cases op with
  | arr a => exact absurd rfl (h a)
  | _ => simp [ArrayNative.consume, reserved, isReuseOp, pure, Except.pure]

theorem arrConsume_prim_arr {P : Program} {l : Layout} {x : Nat} {op : Src.ArrOp}
    {args : List Fir.Arg} {out : Cfg.Instr}
    (hc : ArrayNative.consume P l (.bind x (.fir (.prim (.arr op) args))) = .ok out) :
    ∃ idx, arrOpIndex op = some idx ∧ supportedArrOp op = true ∧ args.length = op.arity ∧
      out = .bind x (.fir (.call (ArrayNative.arrOpWrapperId l idx) args)) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, Bool.false_eq_true, ↓reduceIte] at hc
  cases hidx : arrOpIndex op with
  | none => simp [hidx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
  | some idx =>
    simp only [hidx] at hc
    by_cases har : (args.length == op.arity) = true
    · simp only [har, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hc
      have hsup : supportedArrOp op = true := by
        cases op <;> simp [arrOpIndex] at hidx <;> rfl
      exact ⟨idx, rfl, hsup, beq_iff_eq.mp har, hc.symm⟩
    · simp [har, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrConsume_alloc {P : Program} {l : Layout} {x : Nat} {c : Fir.CtorInfo}
    {args : List Fir.Arg} {kind : Own.Kind} {out : Cfg.Instr}
    (hc : ArrayNative.consume P l (.bind x (.alloc c args kind)) = .ok out) :
    kind = .shared ∧ c.fieldKinds.length = c.nobj ∧ c.fieldKinds.all (· == .shared) = true ∧
      args.length = c.arity ∧ Fir.CtorInfo.ofKey P.base.ctors c.key = some c ∧
      c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧
      P.base.known.natZero ≠ some c.key ∧ P.base.known.natSucc ≠ some c.key ∧
      ((c.fieldless = true ∧ out = .bind x (.alloc c args kind)) ∨
        (c.fieldless = false ∧ ¬ args.contains (.var x) = true ∧ c.arity ≤ Rt.maxFields ∧
          ∃ idx, ctorIndex l c.key = some idx ∧
            out = .bind x (.fir (.call (l.allocWrapper idx) args)))) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases h1 : (kind == .shared && c.fieldKinds.length == c.nobj &&
      c.fieldKinds.all (· == .shared) && args.length == c.arity &&
      Fir.CtorInfo.ofKey P.base.ctors c.key == some c) = true
  · simp only [h1, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨hkind, hflen⟩, hall⟩, har⟩, hof⟩ := h1
    by_cases harr : (c.key == .arr) = true
    · simp [harr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      have hneArr : c.key ≠ .arr := by simpa using harr
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases hnat : (P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key) = true
        · simp [hnat, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [hnat, Bool.false_eq_true, ↓reduceIte] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnat
          refine ⟨hkind, hflen, hall, har, hof, hneArr, by omega, hnat.1, hnat.2, ?_⟩
          by_cases hfl : c.fieldless = true
          · simp only [hfl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
            exact Or.inl ⟨hfl, hc.symm⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hc
            have hflF : c.fieldless = false := by cases hf : c.fieldless <;> simp_all
            by_cases hself : args.contains (.var x) = true
            · have hmem : Fir.Arg.var x ∈ args := by simpa using hself
              simp [hmem, throw, throwThe, MonadExceptOf.throw] at hc
            · have hselfF : args.contains (.var x) = false := Bool.eq_false_iff.mpr hself
              simp only [hselfF, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hmax : c.arity > Rt.maxFields
              · simp [hmax, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
              · simp only [hmax, ↓reduceIte] at hc
                cases hci : ctorIndex l c.key with
                | none => simp [hci, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc
                | some idx =>
                  simp only [hci, pure, Except.pure, Except.ok.injEq] at hc
                  exact Or.inr ⟨hflF, hself, by omega, idx, rfl, hc.symm⟩
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrayNative_lower_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Rt.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayNative.lower config F bodies P borrows uniqs ll = .ok lowered) :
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
      ArrayNative.consumeAll P = .ok pairs ∧
      Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
        (List.range P.base.size) = .ok funcs ∧
      funcs.length = P.base.size ∧
      lowered.program = (ArrayNative.rawProgram (layoutOf P) funcs main ll).splitCriticalEdges ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.roots = rootsOf config P ∧
      lowered.program.check = .ok () := by
  unfold ArrayNative.lower at accepted
  cases hsc : checkScopedProgram F bodies P borrows uniqs with
  | false => simp [hsc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
    simp only [hsc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at accepted
    cases hraw : (P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty) with
    | false => simp [hraw, throw, throwThe, MonadExceptOf.throw] at accepted
    | true =>
      simp only [hraw, ↓reduceIte] at accepted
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
                    cases hca : ArrayNative.consumeAll P with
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
                          have hfn : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs)
                              (rootsOf config P) (List.range P.base.size) = .ok funcs := by
                            simpa [arrTablesOf, consumed, rootsOf, layoutOf, List.map_map] using hfn'
                          split at accepted
                          · cases accepted
                          · next u' hchk' =>
                            cases u'
                            simp only [Except.ok.injEq] at accepted
                            subst lowered
                            have hchk : (ArrayNative.rawProgram (layoutOf P) funcs main ll).splitCriticalEdges.check = .ok () :=
                              hchk'
                            have hlen : funcs.length = P.base.size := by
                              simpa using (Rt.Proof.functions_spec hfn).1
                            exact ⟨main, pairs, funcs, rfl, by simpa using hna, hkn.1, hkn.2, rfl,
                              rfl, rfl, rfl, hok, rfl, hfn, hlen, rfl, rfl, rfl, rfl, rfl, hchk⟩
                  · cases accepted

/-- Extract `ListCtorsMatch` and `CtorOk` for both pinned `List` constructors from
`ArrayNative.listLayoutMatches` and `ll.ok`. -/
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
      ArrayNative.consumeAll P = .ok pairs ∧
      Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
        (List.range P.base.size) = .ok funcs ∧
      funcs.length = P.base.size ∧
      lowered.program =
        (ArrayInline.inlineProgram (layoutOf P)
          (ArrayNative.rawProgram (layoutOf P) funcs main ll)).splitCriticalEdges ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.roots = rootsOf config P ∧
      lowered.program.check = .ok () := by
  unfold ArrayInline.lowerNative at accepted
  cases hsc : checkScopedProgram F bodies P borrows uniqs with
  | false => simp [hsc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
    simp only [hsc, ↓reduceIte, bind, Except.bind, pure, Except.pure] at accepted
    cases hraw : (P.raw.vars.toList.isEmpty && P.raw.rets.isEmpty) with
    | false => simp [hraw, throw, throwThe, MonadExceptOf.throw] at accepted
    | true =>
      simp only [hraw, ↓reduceIte] at accepted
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
                    cases hca : ArrayNative.consumeAll P with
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
                          have hfn : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs)
                              (rootsOf config P) (List.range P.base.size) = .ok funcs := by
                            simpa [arrTablesOf, consumed, rootsOf, layoutOf, List.map_map] using hfn'
                          split at accepted
                          · cases accepted
                          · next u' hchk' =>
                            cases u'
                            simp only [Except.ok.injEq] at accepted
                            subst lowered
                            have hchk : (ArrayInline.inlineProgram (layoutOf P)
                                (ArrayNative.rawProgram (layoutOf P) funcs main ll)).splitCriticalEdges.check = .ok () :=
                              hchk'
                            have hlen : funcs.length = P.base.size := by
                              simpa using (Rt.Proof.functions_spec hfn).1
                            exact ⟨main, pairs, funcs, rfl, by simpa using hna, hkn.1, hkn.2, rfl,
                              rfl, rfl, rfl, hok, rfl, hfn, hlen, rfl, rfl, rfl, rfl, rfl, hchk⟩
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

theorem arrFunction_receipt {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (hc : ArrayNative.consumeAll P = .ok pairs)
    (hfns : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} (hf : f < P.base.size) :
    ∃ original fd params raw target starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) original = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      Rt.Lower.functionRaw (arrTablesOf P pairs) f fd = .ok (params, raw) ∧
      Rt.Lower.reachClosed raw (Rt.Lower.reachable raw) = true ∧
      funcs[f]? = some target ∧
      target = Lir.Func.splitCriticalEdges {
        name := s!"f{f}", params, results := 1
        blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray
        conv := Rt.Proof.convOf (rootsOf config P) f } ∧
      Rt.Proof.Lowered (arrTablesOf P pairs) f fd {
        name := s!"f{f}", params, results := 1, blocks := raw.toArray
        conv := Rt.Proof.convOf (rootsOf config P) f } starts := by
  obtain ⟨original, fd, hsource, hconsume, hlookup⟩ := arrConsumeAll_entry hc hf
  obtain ⟨fd', target, hlookup', htarget, hindex⟩ :=
    (Rt.Proof.functions_spec hfns).2 (i := f) (f := f) (by simp [hf])
  rw [hlookup] at hlookup'; cases hlookup'
  obtain ⟨params, raw, hraw, hclosed, heq⟩ := Rt.Proof.function_spec htarget
  obtain ⟨starts, hlayout⟩ := Rt.Proof.functionRaw_lowered hraw
    s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  exact ⟨original, fd, params, raw, target, starts, hsource, hconsume, hlookup, hraw, hclosed,
    hindex, heq, hlayout⟩

theorem arrSource_raw_layout {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) original = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (arrRawSource config P pairs) main ll).funcs[f]? =
        some (arrRawSource config P pairs f) ∧
      Rt.Proof.Lowered (arrTablesOf P pairs) f fd (arrRawSource config P pairs f) starts := by
  obtain ⟨original, fd, params, raw, _, starts, horiginal, hc, hfd, hraw, _, _, _, layout⟩ :=
    arrFunction_receipt consuming lowered range
  refine ⟨original, fd, starts, horiginal, hc, hfd, ?_, ?_⟩
  · rw [arrSourceStage_get, ite_eq_left range]
  · simpa [arrRawSource, hfd, hraw] using layout

def arrSourcePruneLabels (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    match (consumed P pairs).fun? f with
    | none => Eq
    | some fd => match Rt.Lower.functionRaw (arrTablesOf P pairs) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept raw (Rt.Lower.reachable raw)
  else Eq

def arrSourceSplitLabels (config : Rt.Config) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then Lir.splitRel (arrPrunedSource config P pairs f) else Eq

theorem arrSource_raw_pruned {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrRawSource config P pairs) main ll)
      (arrSourceStage P (arrPrunedSource config P pairs) main ll)
      (arrSourcePruneLabels P pairs) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := Rt.Proof.function_spec hfunction
      refine ⟨arrPrunedSource config P pairs f, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_left hf]
      · have blocks : (arrRawSource config P pairs f).blocks = raw.toArray := by
          simp [arrRawSource, hfd, hraw]
        have equal : arrPrunedSource config P pairs f =
            { arrRawSource config P pairs f with
              blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
          simp [arrRawSource, arrPrunedSource, hfd, hraw]
        rw [equal, show arrSourcePruneLabels P pairs f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (Public.Spec.raw_blocks_nonempty hraw)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_right hf]; exact lookup
      · simpa [arrSourcePruneLabels, hf] using Lir.funcSim_refl source

theorem arrSource_pruned_split {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPrunedSource config P pairs) main ll)
      (rawPublicArrProgram (layoutOf P) funcs main ll)
      (arrSourceSplitLabels config P pairs) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (Rt.Proof.functions_spec lowered).1
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (Rt.Proof.functions_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := Rt.Proof.function_spec hfunction
      refine ⟨target, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_left hf]; exact index
      · have result : target = (arrPrunedSource config P pairs f).splitCriticalEdges := by
          simpa [arrPrunedSource, hfd, hraw] using equal
        rw [result]
        simpa [arrSourceSplitLabels, hf] using Lir.split_sim (arrPrunedSource config P pairs f)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_right hf]; exact lookup
      · simpa [arrSourceSplitLabels, hf] using Lir.funcSim_refl source

/-- Same-clock non-stuck preservation from `arrSourceStage` to `rawPublicArrProgram`
(composing source pruning and source critical-edge split). -/
theorem arr_raw_eval_transfer {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {ll : ListLayout}
    (hfn : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word)
    (clock : Nat)
    (regular : Lir.eval (arrSourceStage P (arrRawSource config P pairs) root ll)
      clock words memory context ≠ .stuck) :
    Lir.eval (rawPublicArrProgram (layoutOf P) funcs root ll) clock words memory context =
      Lir.eval (arrSourceStage P (arrRawSource config P pairs) root ll)
        clock words memory context := by
  have h1 := program_eval_transfer (arrSource_raw_pruned hfn root ll) clock words memory context regular
  have h2 := program_eval_transfer (arrSource_pruned_split hfn root ll) clock words memory context
    (by rw [h1]; exact regular)
  exact h2.trans h1

/-! ## Section 5: Array-Native Cursor, Frame, Heap, Activation, and Result Relations -/

/-- Consumed cursor for `ArrayNative.consume` over `arrTablesOf`. -/
def ArrConsumedCursor (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop :=
  ∃ rest, source.rest.mapM (ArrayNative.consume P (layoutOf P)) = .ok rest ∧
    Cursor (arrTablesOf P pairs) (consumed P pairs) lp { source with rest } target

theorem ArrConsumedCursor.withEnvs {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs lp source target)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    ArrConsumedCursor P pairs lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } := by
  obtain ⟨rest, lowering, position⟩ := cursor
  exact ⟨rest, lowering, position.withEnvs sourceEnv targetEnv destinations⟩

theorem ArrConsumedCursor.next {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail) :
    ∃ actual rest,
      ArrayNative.consume P (layoutOf P) instruction = .ok actual ∧
      tail.mapM (ArrayNative.consume P (layoutOf P)) = .ok rest ∧
      Cursor (arrTablesOf P pairs) (consumed P pairs) lp
        { source with rest := actual :: rest } target := by
  obtain ⟨rest, lowering, position⟩ := cursor
  rw [head, List.mapM_cons] at lowering
  cases hc : ArrayNative.consume P (layoutOf P) instruction with
  | error _ => simp [hc, bind, Except.bind] at lowering
  | ok actual =>
    cases ht : tail.mapM (ArrayNative.consume P (layoutOf P)) with
    | error _ => simp [hc, ht, bind, Except.bind] at lowering
    | ok remaining =>
      simp only [hc, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowering
      subst rest
      exact ⟨actual, remaining, rfl, rfl, position⟩

theorem ArrConsumedCursor.head {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (consuming : ArrayNative.consumeAll P = .ok pairs)
    (lowered : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f i : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[i]? = some block) (sourceEnv : Own.Env) (targetEnv : Lir.Env)
    (ll : ListLayout := {}) :
    ∃ offset, ArrConsumedCursor P pairs
      (arrSourceStage P (arrRawSource config P pairs) main ll)
      { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, layout⟩ :=
    arrSource_raw_layout consuming lowered main range ll
  rw [lookup] at originalLookup; cases originalLookup
  obtain ⟨body, consumedBody, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨offset, _, _, _, start, _⟩ := layout.chunk targetBlock
  exact ⟨offset, body, consumedBody,
    Cursor.head consumedLookup targetLookup layout targetBlock start sourceEnv targetEnv⟩

theorem ArrConsumedCursor.call {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : ArrConsumedCursor P pairs lp source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (consuming : ArrayNative.consume P (layoutOf P) instruction = .ok (.bind x (.fir (.call callee args))))
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ operands function block,
      Rt.Lower.operands source.fn args = .ok (some operands) ∧
      lp.funcs[target.fn]? = some function ∧ function.blocks[target.label]? = some block ∧
      ∃ position : target.pos < block.body.size,
        block.body[target.pos] = .call [x] callee operands ∧
        ArrConsumedCursor P pairs lp { source with rest := tail } { target with pos := target.pos + 1 }) ∨
    Sem.Fails (Lir.semStep lp)
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  obtain ⟨actual, rest, hc, ht, position⟩ := cursor.next head
  rw [consuming] at hc; cases hc
  rcases position.call rfl mem context callers with success | failed
  · obtain ⟨operands, function, block, hop, hf, hb, hp, hs, next⟩ := success
    have hop' : Rt.Lower.operands source.fn args = .ok (some operands) := by
      simpa [Rt.Proof.operandsAt_noRaw (arrTablesOf_noRaw P pairs)] using hop
    exact .inl ⟨operands, function, block, hop', hf, hb, hp, hs, rest, ht, next⟩
  · exact .inr failed

/-- Concrete frame invariant on the certified RC array route (all registers tagged). -/
structure ArrFrameState (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (addresses : AddressMap) (heapSize bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : ArrConsumedCursor P pairs lp source target
  words : FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function)
    bound source.env target.env
  bounded : Own.Plain.EnvBounded heapSize source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
    source.env

theorem ArrFrameState.placeFresh {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {addresses : AddressMap} {oldSize newSize bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (before : ArrFrameState P pairs lp addresses oldSize bound function source target)
    (growth : oldSize ≤ newSize) (address : Lir.Word) :
    ArrFrameState P pairs lp (placeAddr addresses oldSize address) newSize bound function source target :=
  ⟨before.lookup, before.cursor,
    before.words.placeFresh before.bounded address,
    before.bounded.mono growth, before.compatible⟩

/-- Unified heap invariant shared across activations and callers on the certified RC array route. -/
structure ArrHeapState (P : Program) (pairs : List (Nat × Cfg.Fun))
    (H : Own.Heap) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  ready : UnifiedAllocatorReady H addresses mem (Own.Rc.holdRoots external roots)
    context base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  compatible : ArrHeapCtorOk (arrTablesOf P pairs) H
  extent : limit.toNat - base.toNat ≤ regionBytes

/-- Helper lemmas for the `hasToList = false` static invariant across `Fir` and `Own.Plain`. -/
theorem program_hasToList_fun {F : Fir.Program} (hno : F.hasToList = false)
    {f : Nat} {fd : Fir.Fun} (hr : f < F.size) (hf : F.fun? f = some fd) :
    fd.body.hasToList = false := by
  unfold Fir.Program.hasToList at hno
  cases h : fd.body.hasToList with
  | false => rfl
  | true =>
    exfalso
    have hany : (List.range F.size).any (fun f => match F.fun? f with
        | some fd => fd.body.hasToList | none => false) = true :=
      List.any_eq_true.mpr ⟨f, List.mem_range.mpr hr, by simp [hf, h]⟩
    exact Bool.noConfusion (hany.symm.trans hno)

theorem code_hasToList_bind {x : Fir.Var} {rhs : Fir.Rhs} {k : Fir.Code}
    (h : (Fir.Code.bind x rhs k).hasToList = false) :
    rhs.isToListPrim = false ∧ k.hasToList = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem rhs_isToListPrim_ne {op : Src.ArrOp} {args : List Fir.Arg}
    (h : (Fir.Rhs.prim (.arr op) args).isToListPrim = false) : op ≠ .toList := by
  intro heq; subst heq; simp [Fir.Rhs.isToListPrim] at h

theorem code_hasToList_jp {j : Fir.JoinId} {ps : List Fir.Var} {rec : Bool} {b k : Fir.Code}
    (h : (Fir.Code.jp j ps rec b k).hasToList = false) :
    b.hasToList = false ∧ k.hasToList = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem code_hasToList_case {x : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code}
    (h : (Fir.Code.case x alts d).hasToList = false) :
    Fir.altsHaveToList alts = false ∧ Fir.optHasToList d = false := by
  simpa [Fir.Code.hasToList, Bool.or_eq_false_iff] using h

theorem lookupJ_hasToList {j : Fir.JoinId} {js : List Fir.JEntry} {entry : Fir.JEntry}
    {rest : List Fir.JEntry}
    (hjs : ∀ je ∈ js, je.body.hasToList = false)
    (hfind : Fir.lookupJ j js = some (entry, rest)) :
    entry.body.hasToList = false ∧ ∀ je ∈ entry.after rest, je.body.hasToList = false := by
  induction js with
  | nil => simp [Fir.lookupJ] at hfind
  | cons hd tl ih =>
    simp only [Fir.lookupJ] at hfind
    split at hfind
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨h1, h2⟩ := hfind
      subst h1; subst h2
      have hhd : hd.body.hasToList = false := hjs hd List.mem_cons_self
      have htl : ∀ je ∈ tl, je.body.hasToList = false :=
        fun je hje => hjs je (List.mem_cons_of_mem _ hje)
      refine ⟨hhd, fun je hje => ?_⟩
      unfold Fir.JEntry.after at hje
      split at hje
      · rcases List.mem_cons.mp hje with rfl | hmem
        · exact hhd
        · exact htl je hmem
      · exact htl je hje
    · exact ih (fun je hje => hjs je (List.mem_cons_of_mem _ hje)) hfind

/-- Combined source/native activation invariant for the certified RC array route. -/
structure ArrActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (live : List Fir.Var) (Γ : Ctx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := []) : Prop where
  owned : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv roots
    lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
  typed : checkCode Δ Γ code borrows uniqs retUniq F.ctors F.known = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : ArrFrameState P pairs lp addresses H.size bound function source target
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (arrTablesOf P pairs) function block source
  noToList : F.hasToList = false → (Own.Plain.eraseCode code).hasToList = false
  joinsNoToList : F.hasToList = false → ∀ je ∈ sourceJoins, je.body.hasToList = false

theorem ArrActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    (before : ArrActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs retUniq priv
      rslots slotVals) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses (Rt.Proof.Fused (arrTablesOf P pairs) function) bound ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function) ownedEnv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.words.restrict sub,
    fun x v hx => before.frame.bounded x v (sub x v hx),
    before.frame.compatible.restrict sub⟩

theorem ArrActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap} {addresses : AddressMap} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    (before : ArrActivation F P pairs lp H addresses external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs retUniq priv rslots slotVals) :
    ArrActivation F P pairs lp H addresses external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, ?_, before.running, before.fused,
    fun hno => (code_hasToList_jp (before.noToList hno)).2, ?_⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro hno je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact (code_hasToList_jp (before.noToList hno)).1
    · exact before.joinsNoToList hno je hmem

/-- Returned physical state for the certified RC array route. -/
structure ArrReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False) where
  heap : Own.Heap
  addresses : AddressMap
  memory : X86.Memory
  bump : Lir.Word
  slots : List Slot
  lists : Nat → List Lir.Word
  frame : Lir.Frame
  value : Own.RVal
  word : Lir.Word
  den : Own.Proof.Den heap value logical
  balance : Balance heap external [value]
  state : ArrHeapState P pairs heap addresses memory external [value]
    context base bump limit regionBytes slots lists
  terminator : Rt.Proof.RetAt lp frame word
  represented : valueWord addresses value = some word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrTablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  privPreserved : Own.Plain.PrivPreserved origin heap priv
  retNoPriv : ∀ k, priv k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value

def ArrReturned.preheap {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (after : ArrReturned P pairs lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq priv)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible
  preserved := (reachable.trans after.reachable).externalPreserved
  reachable := reachable.trans after.reachable
  history := history.trans after.history
  privPreserved := hpriv.trans after.privPreserved
  retNoPriv := after.retNoPriv
  uniqRet := after.uniqRet }

def ArrReturned.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    (after : ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv)
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors)
    (hpriv : ∀ l, priv' l → priv l) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' priv' := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible, preserved := after.preserved, reachable := after.reachable
  history := after.history
  privPreserved := after.privPreserved.mono hpriv
  retNoPriv := fun k hk => after.retNoPriv k (hpriv k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc⟩ := hret hr; subst hc; exact after.uniqRet hr1 }

/-- Result relation for the physical whole-code induction on the certified RC array route. -/
def ArrResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : ArrReturned P pairs lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq priv,
        ∃ cost, Sem.Star (Lir.semStep lp) initial cost
          { mem := after.memory, ctx := context, stack := after.frame :: callers }) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .trap =>
      (∃ cost final, Sem.Star (Lir.semStep lp) initial cost final ∧ Lir.step lp final = .trap) ∨
      Sem.Fails (Lir.semStep lp) initial
  | .timeout => Sem.Forward.TimeoutOrFail (Lir.semStep lp) initial clock
  | .resource _ => Sem.Fails (Lir.semStep lp) initial
  | .stuck => True

theorem ArrResultAt.of_fails {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (failed : Sem.Fails (Lir.semStep lp) initial) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq priv := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem ArrResultAt.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors)
    (hpriv : ∀ l, priv' l → priv l)
    (execution : ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors retUniq priv) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' priv' := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hret hpriv, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem ArrResultAt.prefix {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock₀ clock₁ cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq priv) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq priv := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hpriv history, cost + more, trace.trans rest⟩
    · exact .inr (fails_prefix trace failed)
  | trap =>
    rcases execution with ⟨more, final, rest, trapped⟩ | failed
    · exact .inl ⟨cost + more, final, trace.trans rest, trapped⟩
    · exact .inr (fails_prefix trace failed)
  | timeout =>
    exact Sem.Forward.TimeoutOrFail.star trace fun enough => execution.down (by omega)
  | resource _ => exact fails_prefix trace execution
  | stuck => trivial

theorem ArrResultAt.charge {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame}
    {body : Nat → Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (next : ∀ smaller, clock = smaller + 1 →
      ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq priv) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (match clock with | 0 => .timeout | smaller + 1 => body smaller) ctors retUniq priv := by
  cases clock with
  | zero => exact Sem.Forward.TimeoutOrFail.star trace fun h => by omega
  | succ smaller =>
    exact ArrResultAt.prefix trace reachable hpriv history (by omega) (next smaller rfl)

/-- Static admission contract for the certified RC array route (all 12/12 `Src.ArrOp`s).
When `F.hasToList = true` or `Fir.listCtors P.base.ctors P.base.known` is pinned, `listMatch`
forces `ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true` so `ofList` and `toList`
use the exact `ListLayout` constructor tags and layouts. -/
structure ArrCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {}) : Prop where
  scopedProgram : checkScopedProgram F bodies P borrows uniqs = true
  noArrCtor : !P.base.ctors.any (·.key == .arr) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  listLayoutOk : ll.ok = true
  listMatch : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
    ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true
  consuming : ArrayNative.consumeAll P = .ok pairs
  lowering : Rt.Lower.functions (arrTablesOf P pairs) (consumed P pairs) (rootsOf config P)
    (List.range P.base.size) = .ok functions
  switches : Rt.checkSwitches P.base = .ok ()

theorem ArrCodeAdmission.of_public {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ main pairs functions,
      ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, hsc, hna, hnz, hns, hll, hlm, hsw, hmain, _, hca, hfn, _⟩ :=
    arrayInline_lowerNative_parts native
  exact ⟨main, pairs, functions, ⟨hsc, hna, hnz, hns, hll, hlm, hca, hfn, hsw⟩, hmain⟩

/-- Inductive simulation hypothesis at a source clock on the certified RC array route. -/
def ArrPhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {}) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrRawSource config P pairs) main ll)
      H addresses external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrRawSource config P pairs) main ll)
      H addresses external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv

/-- Single-code slice of `ArrPhysicalAtClock`. -/
def ArrPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {}) : Prop :=
  ∀ (H : Own.Heap) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrRawSource config P pairs) main ll)
      H addresses external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrRawSource config P pairs) main ll)
      H addresses external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv

end IxCC.Cfg.Rc.Proof.Array
