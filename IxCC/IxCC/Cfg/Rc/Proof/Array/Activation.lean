import IxCC.Cfg.Rc.ArrayPublic
import IxCC.Cfg.Rc.Proof.FastDecArr
import IxCC.Cfg.Rc.Proof.PtrEq
import IxCC.Cfg.Rc.Proof.Array.ReuseInline
import IxCC.Cfg.Rc.Proof.Array.RawLower
import IxCC.Cfg.Rc.Proof.Native.Activation
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.EntryActivation
import IxCC.Cfg.Rc.Proof.Physical.PublicEval
import IxCC.Rt.Rc.Array.Proof.UnifiedOps
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease
import IxCC.Rt.Rc.Array.Proof.FreeLeaf
import IxCC.Rt.Rc.Array.Proof.PushUniq

/-! # Certified RC Array Proof Foundation (`IxCC.Cfg.Rc.Proof.Array.Activation`)

Defines the array-aware constructor invariants (`ArrValueCtorOk`, `ArrBodyCtorOk`,
`ArrHeapCtorOk`), the empty-array masking bridge (`maskEmptyArrVal` / `maskEmptyArrEnv`)
for reusing all scalar/immediate lowering lemmas, the array-native runtime program layout
and lookup lemmas (including `ArrWrapperOk` and `Gen.decArr`), and the activation /
heap / outcome relations (`ArrHeapState`, `ArrFrameState`, `ArrActivation`, `ArrReturned`,
`ArrResultAt`, `ArrCodeAdmission`) for the certified RC array route. -/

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

/-- `rawPublicArrProgram` satisfies `ArrayInline.ArrRuntimeFuncs` for all 5 static `ElemKind`s. -/
theorem rawPublicArrProgram_arrRuntimeFuncs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs l (rawPublicArrProgram l funcs main ll) where
  incWrap := arrRaw_inc_wrapper hlen main ll
  decWrap := arrRaw_dec_wrapper hlen main ll
  incProc := arrRaw_inc_proc hlen main ll
  decProc := arrRaw_dec_proc hlen main ll
  allocWrap := fun i c hc => arrRaw_alloc_wrapper hlen main i hc ll
  allocProc := fun i c hc => arrRaw_alloc_proc hlen main i hc ll
  wrapEmpty := (arrRaw_arrayProc hlen main 15 (by omega) ll).trans rfl
  wrapSize := (arrRaw_arrayProc hlen main 17 (by omega) ll).trans rfl
  opsSize := (arrRaw_arrayProc hlen main 5 (by omega) ll).trans rfl
  wrapGet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 18 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 68 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 98 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 78 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 88 (by omega) ll).trans rfl
  wrapSet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 19 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 69 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 99 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 79 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 89 (by omega) ll).trans rfl
  wrapPush := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 20 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 70 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 100 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 80 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 90 (by omega) ll).trans rfl
  opsGet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 6 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 29 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 59 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 39 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 49 (by omega) ll).trans rfl
  opsSet := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 7 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 30 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 60 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 40 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 50 (by omega) ll).trans rfl
  opsPush := fun k => by
    cases k with
    | boxed => exact (arrRaw_arrayProc hlen main 8 (by omega) ll).trans rfl
    | packed pw =>
      cases pw
      · exact (arrRaw_arrayProc hlen main 31 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 61 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 41 (by omega) ll).trans rfl
      · exact (arrRaw_arrayProc hlen main 51 (by omega) ll).trans rfl
  wrapSetUniq := fun k => arrRaw_wrapSetUniq hlen main k ll
  wrapEnsureUniq := fun k => arrRaw_wrapEnsureUniq hlen main k ll
  wrapPushUniq := fun pw => arrRaw_wrapPushUniq hlen main pw ll
  opsPushUniq := fun pw => arrRaw_opsPushUniq hlen main pw ll
  sourceBound := by
    have h1 := rawPublicArrProgram_funcs l funcs main (ll := ll)
    have h2 : (rawPublicArrProgram l funcs main ll).funcs.size = funcs.length + (arrRuntimeFunctions l ll).length := by
      rw [← Array.length_toList, h1, List.length_append]
    omega

/-- `rawPublicArrProgram` satisfies `ArrayInline.ArrReuseRuntimeFuncs` for the constructor
`reset`/`reuse` fast-path inliner & fuser. -/
theorem rawPublicArrProgram_arrReuseRuntimeFuncs {l : Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrReuseRuntimeFuncs l (rawPublicArrProgram l funcs main ll) where
  incProc := arrRaw_inc_proc hlen main ll
  decProc := arrRaw_dec_proc hlen main ll
  allocProc := fun i c hc => arrRaw_alloc_proc hlen main i hc ll
  isUniqueProc := arrRaw_isUniqueProc hlen main ll
  resetWrap := fun i c cls hc hcls => by
    have h := arrRaw_resetWrapper hlen main i hc ll
    simpa [hcls] using h
  resetUWrap := fun i c cls hc hcls => by
    have h := arrRaw_resetUWrapper hlen main i hc ll
    simpa [hcls] using h
  reuseWrap := fun i c cls hc hcls => by
    have h := arrRaw_reuseWrapper hlen main i hc ll
    simpa [hcls] using h
  reuseUWrap := fun i c cls hc hcls => by
    have h := arrRaw_reuseUWrapper hlen main i hc ll
    simpa [hcls] using h
  sourceBound := by
    have h1 := rawPublicArrProgram_funcs l funcs main (ll := ll)
    have h2 : (rawPublicArrProgram l funcs main ll).funcs.size = funcs.length + (arrRuntimeFunctions l ll).length := by
      rw [← Array.length_toList, h1, List.length_append]
    omega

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
theorem isImmShape_no_loc {nc : Bool} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {cert : Fir.Shape.ShapeCert} {H : Own.Heap nc} {σ : Shape.Shape} {rv : RVal} {lv : Fir.Val}
    (himm : ArrayNative.isImmShape P cert σ = true)
    (hden : Own.Proof.Den H rv lv)
    (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ lv)
    (hcomp : ArrHeapCtorOk (arrTablesOf P pairs) H) :
    ∀ l, rv ≠ .loc l := by
  intro l hrv
  subst hrv
  obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
  have hbody := hcomp l r m b hc
  have hnullBad : ∀ (c : Fir.CtorInfo) (fs : List Fir.Val),
      lv = .ctor c fs → ArrayNative.isNullaryCtorKey P c.key = true → False := by
    intro c fs hlv hk
    simp only [ArrayNative.isNullaryCtorKey, Bool.and_eq_true, bne_iff_ne] at hk
    obtain ⟨⟨⟨hneArr, _⟩, _⟩, hciMatch⟩ := hk
    cases hci : Fir.CtorInfo.ofKey P.base.ctors c.key with
    | none => simp [hci] at hciMatch
    | some ci =>
      simp only [hci, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hciMatch
      rcases hcase with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩
      · rw [hlv] at hEq; cases hEq
      · rw [hlv] at hEq
        cases hEq
        obtain ⟨hcok, hnf⟩ := hbody.nonArr_ctorOk hneArr
        have htab : Fir.CtorInfo.ofKey P.base.ctors b.ctor.key = some b.ctor := hcok.table
        rw [hci, Option.some.injEq] at htab
        subst htab
        exact absurd hciMatch.1.2 (by rw [hnf]; decide)
  cases σ with
  | irr =>
    cases hval
    rcases hcase with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ <;> cases hEq
  | «enum» ind =>
    simp only [ArrayNative.isImmShape] at himm
    cases he : cert.enum? ind with
    | none => simp [he] at himm
    | some ks =>
      simp only [he, List.all_eq_true] at himm
      cases hval with
      | «enum» he' hmem =>
        rw [he, Option.some.injEq] at he'; subst he'
        exact hnullBad _ [] rfl (himm _ hmem)
  | data d =>
    simp only [ArrayNative.isImmShape] at himm
    cases hd : cert.data? d with
    | none => simp [hd] at himm
    | some D =>
      simp only [hd, List.all_eq_true] at himm
      cases hval with
      | data hd' hmem _ =>
        rw [hd, Option.some.injEq] at hd'; subst hd'
        have hrow := himm _ hmem
        simp only [Bool.and_eq_true] at hrow
        exact hnullBad _ _ rfl hrow.2
  | any | nat | natLt _ | word _ | fn _ _ | inter _ _ | arr _ _ =>
    simp [ArrayNative.isImmShape] at himm

theorem arrConsume_inc_tagged (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (marker P.base.size dummy (.inc x 1)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, pure, Except.pure]

theorem arrConsume_inc_elided (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (helide : (L.varWidth f x).isSome = true ∨
      ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  rcases helide with h | h <;>
    simp [ArrayNative.consume, reserved_marker, decode_marker, h, pure, Except.pure]

theorem arrConsume_inc_raw (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hsome : (L.varWidth f x).isSome = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.inc x 1)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
  arrConsume_inc_elided P l L f dummy x uniqSets allowReuse (.inl hsome)

theorem arrConsume_dec_tagged (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false)
    (hkeep : ArrayNative.staticDrop L uniqSets f x = false) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (marker P.base.size dummy (.dec x)) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, hkeep, pure, Except.pure]

/-- A release that is a static drop is lowered to a call of the free (lane D). -/
theorem arrConsume_dec_free (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hnone : L.varWidth f x = none)
    (hnotImm : ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = false)
    (hdrop : ArrayNative.staticDrop L uniqSets f x = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.call (ArrayNative.freeLeafId l) [.var x]))) := by
  simp [ArrayNative.consume, reserved_marker, decode_marker, hnone, hnotImm, hdrop, pure, Except.pure]

theorem arrConsume_dec_elided (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (helide : (L.varWidth f x).isSome = true ∨
      ArrayNative.isImmShape P L.cert ((L.cert.fn f).var x) = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) := by
  rcases helide with h | h <;>
    simp [ArrayNative.consume, reserved_marker, decode_marker, h, pure, Except.pure]

theorem arrConsume_dec_raw (P : Program) (l : Layout) (L : Raw.ArrLayout) (f dummy x : Nat)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hsome : (L.varWidth f x).isSome = true) :
    ArrayNative.consume P l L f (marker P.base.size dummy (.dec x)) uniqSets allowReuse =
      .ok (.bind dummy (.fir (.arg (.lit (.nat 0))))) :=
  arrConsume_dec_elided P l L f dummy x uniqSets allowReuse (.inl hsome)

theorem arrConsume_not_reuse {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat} {i j : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f i uniqSets false = .ok j) (hr : isReuseOp P.base.size i = true) : False := by
  have hnotRes : reserved P.base.size i = false := by
    cases i with
    | bind _ rhs =>
      cases rhs with
      | fir fr =>
        cases fr with
        | call g _ =>
          simp only [isReuseOp, Bool.or_eq_true, beq_iff_eq] at hr
          simp only [reserved]
          rcases hr with hf | hf
          · subst hf
            simp [show ∀ n : Nat, ¬ (n + 2 = n) from fun n => by omega]
          · subst hf
            simp [show ∀ n : Nat, ¬ (n + 3 = n) from fun n => by omega]
        | _ => simp [isReuseOp] at hr
      | _ => simp [isReuseOp] at hr
  simp [ArrayNative.consume, hnotRes, hr, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw] at hc

theorem arrConsume_reset {P : Program} {l : Layout} {L : Raw.ArrLayout} {f slotReg x ci mask : Nat}
    {uniq : Bool} {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (resetMarker P.base.size slotReg x ci mask uniq) uniqSets true = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      L.varWidth f slotReg = none ∧ L.varWidth f x = none ∧
      out = .bind slotReg (.fir (.call (if uniq then ArrayNative.arrResetUWrapper l ci else ArrayNative.arrResetWrapper l ci)
        [.var x, .lit (.nat mask)])) := by
  have hnotRes : reserved P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = false := by
    simp [resetMarker, reserved]
  have hru : isReuseOp P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = true :=
    isReuseOp_resetMarker ..
  have hdecR : decodeReset P.base.size (resetMarker P.base.size slotReg x ci mask uniq) =
      some (slotReg, x, ci, mask, uniq) := by
    cases uniq <;> simp [resetMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = none := by
    simp [resetMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases har : c.arity > Rt.maxFields
        · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [har, ↓reduceIte] at hc
          by_cases hraw : ((L.varWidth f slotReg).isSome || (L.varWidth f x).isSome) = true
          · simp [hraw, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [hraw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
            simp only [Bool.or_eq_true, not_or] at hraw
            have hw1 : L.varWidth f slotReg = none := by
              cases hw : L.varWidth f slotReg with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.1
            have hw2 : L.varWidth f x = none := by
              cases hw : L.varWidth f x with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.2
            exact ⟨c, rfl, by simpa using harr, by omega, by omega, hw1, hw2, hc.symm⟩

theorem arrConsume_reuse {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dst slotReg ci : Nat}
    {uniq : Bool} {args : List Fir.Arg} {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (reuseMarker P.base.size dst slotReg ci uniq args) uniqSets true = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ args.length = c.arity ∧
      c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      ¬ args.contains (.var dst) = true ∧ dst ≠ slotReg ∧
      L.varWidth f dst = none ∧ L.varWidth f slotReg = none ∧
      out = .bind dst (.fir (.call (if uniq then ArrayNative.arrReuseUWrapper l ci else ArrayNative.arrReuseWrapper l ci)
        (.var slotReg :: args))) := by
  have hnotRes : reserved P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = false := by
    simp [reuseMarker, reserved]
  have hru : isReuseOp P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = true :=
    isReuseOp_reuseMarker ..
  have hdecR : decodeReset P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) = none := by
    simp [reuseMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (reuseMarker P.base.size dst slotReg ci uniq args) =
      some (dst, slotReg, ci, uniq, args) := by
    cases uniq <;> simp [reuseMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases hlen : (args.length != c.arity) = true
      · simp [hlen, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hc
        by_cases htag : c.tag > Rt.maxTag
        · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [htag, ↓reduceIte] at hc
          by_cases har : c.arity > Rt.maxFields
          · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [har, ↓reduceIte] at hc
            by_cases hovw : (args.contains (.var dst) || (dst == slotReg)) = true
            · have hovw' : Fir.Arg.var dst ∈ args ∨ dst = slotReg := by
                simpa [List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] using hovw
              simp [hovw', throw, throwThe, MonadExceptOf.throw] at hc
            · have hovw' : ¬ (Fir.Arg.var dst ∈ args ∨ dst = slotReg) := by
                simpa [List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq] using hovw
              simp only [hovw, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hraw : ((L.varWidth f dst).isSome || (L.varWidth f slotReg).isSome) = true
              · have hraw' : (L.varWidth f dst).isSome = true ∨ (L.varWidth f slotReg).isSome = true := by
                  simpa [Bool.or_eq_true] using hraw
                simp [hraw', throw, throwThe, MonadExceptOf.throw] at hc
              · simp only [hraw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
                rw [not_or] at hovw'
                simp only [Bool.or_eq_true, not_or] at hraw
                have hw1 : L.varWidth f dst = none := by
                  cases hw : L.varWidth f dst with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.1
                have hw2 : L.varWidth f slotReg = none := by
                  cases hw : L.varWidth f slotReg with
                  | none => rfl
                  | some _ => exact absurd (by simp [hw]) hraw.2
                exact ⟨c, rfl, by simpa using harr, by simpa [bne_iff_ne] using hlen, by omega, by omega,
                  by simpa [List.contains_iff_mem] using hovw'.1, hovw'.2, hw1, hw2, hc.symm⟩

theorem arrConsume_ensureUnique {P : Program} {l : Layout} {L : Raw.ArrLayout} {f dst src : Nat}
    {out : Cfg.Instr} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (hc : ArrayNative.consume P l L f (ensureUniqMarker P.base.size dst src) uniqSets allowReuse
      natCells = .ok out) :
    ArrayUniq.isArrVar L f src = true ∧
    L.arrKind f dst = L.arrKind f src ∧
    out = .bind dst (.fir (.call (ArrayUniq.ensureUniqId l (L.arrKind f src)) [.var src])) := by
  have hnotRes : reserved P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, reserved]
  have hnotRu : isReuseOp P.base.size (ensureUniqMarker P.base.size dst src) = false := by
    simp [ensureUniqMarker, isReuseOp]
  have hEu : isEnsureUniqOp P.base.size (ensureUniqMarker P.base.size dst src) = true := by
    simp [ensureUniqMarker, isEnsureUniqOp]
  have hDec : decodeEnsureUniq P.base.size (ensureUniqMarker P.base.size dst src) = some (dst, src) := by
    simp [ensureUniqMarker, decodeEnsureUniq]
  simp only [ArrayNative.consume, hnotRes, hnotRu, hEu, hDec, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases hcond : (ArrayUniq.isArrVar L f src && (L.arrKind f dst == L.arrKind f src)) = true
  · simp only [hcond, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    exact ⟨hcond.1, hcond.2, hc.symm⟩
  · simp [hcond, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrConsume_user_call {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x g : Nat}
    {args : List Fir.Arg} (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true)
    (hg : g < P.base.size) :
    ArrayNative.consume P l L f (.bind x (.fir (.call g args))) uniqSets allowReuse =
      .ok (.bind x (.fir (.call g args))) := by
  have h1 : g ≠ P.base.size := by omega
  have h2 : g ≠ P.base.size + 1 := by omega
  have h3 : g ≠ P.base.size + 2 := by omega
  have h4 : g ≠ P.base.size + 3 := by omega
  have h5 : g ≠ P.base.size + 4 := by omega
  have hres : reserved P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [reserved, h1, h2]
  have hru : isReuseOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isReuseOp, h3, h4]
  have heu : isEnsureUniqOp P.base.size (.bind x (.fir (.call g args))) = false := by
    simp [isEnsureUniqOp, h5]
  simp [ArrayNative.consume, hres, hru, heu, pure, Except.pure]

theorem arrConsume_arg (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat) (a : Fir.Arg)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.fir (.arg a))) uniqSets allowReuse = .ok (.bind x (.fir (.arg a))) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_proj (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x y i : Nat) (k : Key.CtorKey)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.proj y k i)) uniqSets allowReuse = .ok (.bind x (.proj y k i)) := by
  simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_prim_nonArr (P : Program) (l : Layout) (L : Raw.ArrLayout) (f x : Nat)
    {op : Lam.Prim} (h : ∀ a, op ≠ .arr a) (args : List Fir.Arg)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) (allowReuse : Bool := true) :
    ArrayNative.consume P l L f (.bind x (.fir (.prim op args))) uniqSets allowReuse =
      .ok (.bind x (.fir (.prim op args))) := by
  cases op with
  | arr a => exact absurd rfl (h a)
  | _ => simp [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, pure, Except.pure]

theorem arrConsume_prim_arr {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x : Nat}
    {op : Src.ArrOp} {args : List Fir.Arg} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (hc : ArrayNative.consume P l L f (.bind x (.fir (.prim (.arr op) args))) uniqSets allowReuse = .ok out) :
    let k := ArrayNative.arrOpKind L f x op args
    ∃ callee,
      (if op == .set && uniqSets.isUniqSet f x then some (ArrayUniq.setUniqId l k)
       else if op == .push && ArrayNative.staticPush L uniqSets f x args then ArrayNative.pushUniqId l k
       else ArrayNative.arrStaticOpId l k op) = some callee ∧
      routeArrOp k op = true ∧ args.length = op.arity ∧
      out = .bind x (.fir (.call callee args)) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true, ↓reduceIte] at hc
  cases hcid : (if op == .set && uniqSets.isUniqSet f x then
      some (ArrayUniq.setUniqId l (ArrayNative.arrOpKind L f x op args))
    else if op == .push && ArrayNative.staticPush L uniqSets f x args then
      ArrayNative.pushUniqId l (ArrayNative.arrOpKind L f x op args)
    else ArrayNative.arrStaticOpId l (ArrayNative.arrOpKind L f x op args) op) with
  | none =>
    simp only [hcid, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hc
    cases hc
  | some callee =>
    simp only [hcid] at hc
    by_cases har : (args.length == op.arity) = true
    · simp only [har, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc
      have hsup : routeArrOp (ArrayNative.arrOpKind L f x op args) op = true := by
        by_cases hop : op = .toLimbs
        · subst hop
          revert hcid
          cases ArrayNative.arrOpKind L f x .toLimbs args with
          | boxed => simp [ArrayNative.arrStaticOpId, arrOpIndex]
          | packed pw => cases pw <;> simp [ArrayNative.arrStaticOpId, routeArrOp]
        · refine routeArrOp_of_supported ?_ _
          cases op <;> (try exact absurd rfl hop) <;>
            simp [ArrayNative.arrStaticOpId, supportedArrOp, arrOpIndex, packedOpIndex] at hcid ⊢
          all_goals (split at hcid <;> simp at hcid)
      exact ⟨callee, hcid, hsup, beq_iff_eq.mp har, hc.symm⟩
    · simp [har, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

theorem arrConsume_alloc {P : Program} {l : Layout} {L : Raw.ArrLayout} {f x : Nat}
    {c : Fir.CtorInfo} {args : List Fir.Arg} {kind : Own.Kind} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse : Bool}
    (hc : ArrayNative.consume P l L f (.bind x (.alloc c args kind)) uniqSets allowReuse = .ok out) :
    kind = .shared ∧ c.fieldKinds.length = c.nobj ∧ c.fieldKinds.all (· == .shared) = true ∧
      args.length = c.arity ∧ Fir.CtorInfo.ofKey P.base.ctors c.key = some c ∧
      c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧
      P.base.known.natZero ≠ some c.key ∧ P.base.known.natSucc ≠ some c.key ∧
      ((c.fieldless = true ∧ out = .bind x (.alloc c args kind)) ∨
        (c.fieldless = false ∧ ¬ args.contains (.var x) = true ∧ c.arity ≤ Rt.maxFields ∧
          ∃ idx, ctorIndex l c.key = some idx ∧
            out = .bind x (.fir (.call (l.allocWrapper idx) args)))) := by
  simp only [ArrayNative.consume, reserved, isReuseOp, isEnsureUniqOp, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases h1 : (kind == .shared && c.fieldKinds.length == c.nobj &&
      c.fieldKinds.all (· == .shared) && args.length == c.arity &&
      Fir.CtorInfo.ofKey P.base.ctors c.key == some c) = true
  · simp only [h1, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨⟨hkind, hflen⟩, hall⟩, har⟩, hof⟩ := h1
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      have hneArr : c.key ≠ .arr := by simpa using harr
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases hnat : (P.base.known.natZero == some c.key || P.base.known.natSucc == some c.key) = true
        · simp [hnat, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [hnat, Bool.false_eq_true, ↓reduceIte] at hc
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnat
          refine ⟨hkind, hflen, hall, har, hof, hneArr, by omega, hnat.1, hnat.2, ?_⟩
          by_cases hfl : c.fieldless = true
          · simp only [hfl, ↓reduceIte, Except.ok.injEq] at hc
            exact Or.inl ⟨hfl, hc.symm⟩
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hc
            have hflF : c.fieldless = false := by cases hf : c.fieldless <;> simp_all
            by_cases hself : args.contains (.var x) = true
            · have hmem : Fir.Arg.var x ∈ args := by simpa using hself
              simp [hmem, throw, throwThe, MonadExceptOf.throw] at hc
            · have hselfF : args.contains (.var x) = false := Bool.eq_false_iff.mpr hself
              simp only [hselfF, Bool.false_eq_true, ↓reduceIte] at hc
              by_cases hmax : c.arity > Rt.maxFields
              · simp [hmax, throw, throwThe, MonadExceptOf.throw] at hc
              · simp only [hmax, ↓reduceIte] at hc
                cases hci : ctorIndex l c.key with
                | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
                | some idx =>
                  simp only [hci, Except.ok.injEq] at hc
                  exact Or.inr ⟨hflF, hself, by omega, idx, rfl, hc.symm⟩
  · simp [h1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hc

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

private theorem impl_codeHasSelfTail_edge0_arr {limit slotBase : Nat} {ctors : List Lam.CtorInfo}
    {fd : Cfg.Fun} {self : Fir.FunId} :
    ∀ {J : Cfg.Lower.JScope} {bid next first : Nat} {ps : List (Fir.Var × Own.PSig)}
      {acc : List Cfg.Instr} {body : Own.Plain.Code},
      Cfg.Proof.Impl fd.block? self J bid ps acc next (skeleton limit first body ctors slotBase) →
      PtrEq.codeHasSelfTail self (Own.Plain.eraseCode body) = true →
      ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
  | _, _, _, _, _, _, .ret _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .jmp _ _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .trap, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | _, _, _, _, _, _, .tcall f as, himpl, h => by
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, beq_iff_eq] at h
    subst h
    simp only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?] at himpl
    exact ⟨_, List.mem_of_getElem? himpl, { target := 0, args := as, back := true },
      by simp [Cfg.Term.edges], rfl⟩
  | _, _, _, _, _, _, .bind _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .act _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .reset _ _ _ _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .reuse _ _ _ _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .dropSlot _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .ensureUnique _ _ k, himpl, h =>
    impl_codeHasSelfTail_edge0_arr (body := k) himpl h
  | _, _, _, _, _, _, .jp _ _ _ _ b k, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with hb | hk
    · exact impl_codeHasSelfTail_edge0_arr (body := b) himpl.2 hb
    · exact impl_codeHasSelfTail_edge0_arr (body := k) himpl.1 hk
  | _, _, _, _, _, _, .case _ alts d, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with halts | hd
    · exact implArms_altsHasSelfTail_edge0_arr himpl.2.1 halts
    · cases d with
      | none => simp [Own.Plain.eraseOpt, PtrEq.optHasSelfTail] at hd
      | some c => exact impl_codeHasSelfTail_edge0_arr (body := c) himpl.2.2 hd
where
  implArms_altsHasSelfTail_edge0_arr {J : Cfg.Lower.JScope} :
      ∀ {alts : List Own.Plain.Alt} {next first : Nat},
        Cfg.Proof.ImplArms fd.block? self J next (skeletonAlts limit first alts ctors slotBase) →
        PtrEq.altsHasSelfTail self (Own.Plain.eraseAlts alts) = true →
        ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
    | [], _, _, _, h => by simp [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail] at h
    | .mk _ b :: rest, _, _, himpl, h => by
      simp only [skeletonAlts, Cfg.Proof.ImplArms] at himpl
      simp only [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail, Bool.or_eq_true] at h
      rcases h with hb | hr
      · exact impl_codeHasSelfTail_edge0_arr (body := b) himpl.1 hb
      · exact implArms_altsHasSelfTail_edge0_arr himpl.2 hr

/-- Any function whose FIR body has `codeHasSelfTail = true` lowers to an unmerged Cfg function
(`mergedOf consumedFd = false`) whose raw LIR function satisfies `PtrEq.isLoopEntry = true`. -/
theorem arr_codeHasSelfTail_isLoopEntry {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} {fdF : Fir.Fun} {consumedFd : Cfg.Fun}
    (hf : f < P.base.size)
    (hfdF : F.fun? f = some fdF)
    (hcons : (consumed P pairs).fun? f = some consumedFd)
    (hself : PtrEq.codeHasSelfTail f fdF.body = true) :
    Rt.Proof.mergedOf consumedFd = false ∧
    PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true := by
  have hgen := (checkProgram_parts (checkScopedProgram_parts checked).1).2
  have hfF : f < F.size := by rw [← generate_size hgen]; exact hf
  obtain ⟨body, _, bodyLookup, erased, _, _⟩ := checked_body_shape checked hfdF
  obtain ⟨origFd, _, origLookup, _, _, _, _, _⟩ :=
    checked_entry_block checked hfF hfdF bodyLookup
  obtain ⟨origFd', actualFd, origLookup', receipt, hcons'⟩ := arrConsumeAll_entry consuming hf
  have hsame : origFd' = origFd := Option.some.inj (origLookup'.symm.trans origLookup)
  subst origFd'
  have hsameA : actualFd = consumedFd := Option.some.inj (hcons'.symm.trans hcons)
  subst actualFd
  obtain ⟨fdEntry, _, lkpEntry, _, srcEntry, bodyEntry, srcLkpE, bodyLkpE, hlowering, _, _⟩ :=
    checked_entry (checkScopedProgram_parts checked).1 hfF
  have hfdEq : fdEntry = origFd := Option.some.inj (lkpEntry.symm.trans origLookup)
  have hsrcEq : srcEntry = fdF := Option.some.inj (srcLkpE.symm.trans hfdF)
  have hbodyEq : bodyEntry = body := Option.some.inj (bodyLkpE.symm.trans bodyLookup)
  rw [hfdEq, hsrcEq, hbodyEq] at hlowering
  have himpl : Cfg.Proof.Impl origFd.block? f [] 0
      ((Own.immFun fdF).params.zip (Own.immFun fdF).sig.params) [] 1
      (skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars) := by
    rw [hlowering]
    exact Cfg.Proof.function_impl f { Own.immFun fdF with
      body := skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars
      vars := fdF.vars + Own.Plain.slotBound body + actionCount body }
  obtain ⟨b, hbMem, e0, he0Mem, he0Tgt⟩ :=
    impl_codeHasSelfTail_edge0_arr himpl (erased.symm ▸ hself)
  obtain ⟨i, hiLt, rfl⟩ := List.mem_iff_getElem.mp hbMem
  obtain ⟨cBody, _, hconsBlk⟩ :=
    (arrConsume_function_parts receipt).2.2.2.2.2 (List.getElem?_eq_getElem hiLt)
  have hmerged : Rt.Proof.mergedOf consumedFd = false := by
    unfold Rt.Proof.mergedOf
    have hany : (consumedFd.blocks.any fun blk => blk.term.edges.any fun x => x.target == 0) = true :=
      List.any_eq_true.mpr ⟨{ origFd.blocks[i] with body := cBody }, List.mem_of_getElem? hconsBlk,
        List.any_eq_true.mpr ⟨e0, he0Mem, by simp [he0Tgt]⟩⟩
    simp [hany]
  refine ⟨hmerged, ?_⟩
  obtain ⟨fd', target, hfd', hfunction, -⟩ :=
    (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
  have hfdSame : fd' = consumedFd := Option.some.inj (hfd'.symm.trans hcons)
  subst fd'
  obtain ⟨params, raw, hraw, -, -⟩ := functionRaw_spec hfunction
  have hb0 : ∃ b0, consumedFd.blocks[0]? = some b0 := by
    unfold Rt.LowerRaw.functionRaw' at hraw
    cases hb : consumedFd.blocks.head? with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
    | some b0 =>
      refine ⟨b0, ?_⟩
      cases hbl : consumedFd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
  obtain ⟨b0, hb0⟩ := hb0
  have hrawSrc : arrRawSource config F P pairs f =
      { name := s!"f{f}", params, results := 1, blocks := raw.toArray,
        conv := Rt.Proof.convOf (rootsOf config P) f } := by
    simp [arrRawSource, hcons, hraw]
  rw [hrawSrc]
  obtain ⟨starts, hL, hung⟩ :=
    functionRaw'_lowered_unguarded hraw s!"f{f}" (Rt.Proof.convOf (rootsOf config P) f)
  obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
  rcases hent with ⟨hmT, _, _⟩ | ⟨_, hblk0, _, _, _, hlenP⟩ | ⟨pa', pb', hbr, h3 | h4⟩ | hlg
  · rw [hmerged] at hmT; cases hmT
  · have ho0Eq : o0 = 1 := by
      unfold Rt.LowerRaw.functionRaw' at hraw
      cases hb' : consumedFd.blocks.head? with
      | none => simp [hb', throw, throwThe, MonadExceptOf.throw] at hraw
      | some b0' =>
        simp only [hb', bind, Except.bind] at hraw
        cases hm' : Rt.Lower.misordered consumedFd with
        | some _ => simp [hm', throw, throwThe, MonadExceptOf.throw] at hraw
        | none =>
          simp only [hm'] at hraw
          have hmg' : (!consumedFd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = false := hmerged
          simp only [hmg', Bool.false_eq_true, ↓reduceIte] at hraw
          cases hc' : Rt.LowerRaw.chunksRaw f (arrRawTablesOf F P pairs)
              (Rt.Lower.useCounts consumedFd) false consumedFd.blocks.zipIdx
              (max consumedFd.vars (Rt.Lower.maxVar consumedFd + 1) + b0'.params.length) with
          | error _ => simp [hc'] at hraw
          | ok p =>
            obtain ⟨cs, _⟩ := p
            simp only [hc'] at hraw
            cases hno0' : (cs.headD []).all (fun b => b.term.noLoc0) with
            | false =>
              rw [hno0'] at hraw
              simp [throw, throwThe, MonadExceptOf.throw] at hraw
            | true =>
              rw [hno0'] at hraw
              simp only [↓reduceIte, pure, Except.pure] at hraw
              cases hr' : Rt.Lower.resolveChunks f (Rt.Lower.chunkStarts 1 cs).1 cs.zipIdx with
              | error _ => simp [hr'] at hraw
              | ok bodyL =>
                simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hraw
                obtain ⟨rfl, rfl⟩ := hraw
                obtain ⟨hlenCs, _⟩ := chunksRaw_spec (k := 0) hc'
                have h0Cs : 0 < cs.length := by rw [hlenCs]; exact (List.getElem?_eq_some_iff.mp hb0).1
                have hgd : (Rt.Lower.chunkStarts 1 cs).1.getD 0 1 = 1 := by
                  simp [Src.NatMap.getD, Rt.Proof.chunkStarts_get, h0Cs, Rt.Proof.chunkOff]
                simp only [List.getElem?_toArray, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.some.injEq, hgd] at hblk0
                have ht := congrArg Lir.Block.term hblk0
                simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
                exact ht.1.symm
    subst ho0Eq
    rcases hL.head hb0 ho0 with ⟨tb, htb1, htbP⟩ | ⟨_, _, hlg, _⟩
    · have htbLen : tb.params.length = params.length := by
        rw [htbP]; simp [Rt.Proof.headParams, hmerged, hlenP]
      exact PtrEq.isLoopEntry_of hblk0 htb1 htbLen
    · exact False.elim (hung.2 consumedFd b0 hb0 hlg)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0, h3.2.1]; decide) hbr)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0]; intro h; cases h; have := h4.2.2.1; omega) hbr)
  · exact False.elim (hung.2 consumedFd b0 hb0 hlg)

theorem arr_ptrEq_isLoopEntry {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    {f : Nat} {e : PtrEq.PtrEqEntry} (hf : f < P.base.size)
    (he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e)
    (hst : e.hasSelfTail = true) :
    PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true := by
  obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
  obtain ⟨hfid', _, _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
    PtrEq.buildEntry?_spec hbuild
  have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
  have hfdF' : F.fun? f = some fdF := hcfEq ▸ hfdFLkp
  obtain ⟨consumedFd, _, hcons, _, _⟩ := (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
  have hcodeSelf : PtrEq.codeHasSelfTail f fdF.body = true := by
    rw [← hcfEq, ← hhasSelf]; exact hst
  exact (arr_codeHasSelfTail_isLoopEntry checked consuming lowered hf hfdF' hcons hcodeSelf).2

theorem loweredRaw_instrumentFuncAtBase {R : Rt.LowerRaw.RawTables} {f : Fir.FunId} {fd : Cfg.Fun}
    {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg : Lir.VReg} {pa pb : Lir.VReg}
    (hL : LoweredRaw R f fd orig starts)
    (hung : LoweredRaw.Unguarded orig starts)
    (hne : orig.blocks.isEmpty = false)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : PtrEq.isLoopGuard e orig = false) :
    LoweredRaw R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig) (starts.map (· + 2)) := by
  obtain ⟨h0, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, _⟩ :=
      hL.chunk hb
    · refine ⟨off + 2, C, fr, stF,
        ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff]; rfl, fun _ _ => by omega, .inl rfl⟩,
        PtrEq.holds_instrumentFuncAtBase hne hdrop hnoLoop hH, hfr, hrun, hext, hno,
        fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1 : starts.get? i with
    | none => simp [h1] at hi
    | some vi =>
      cases h2 : starts.get? j with
      | none => simp [h2] at hj
      | some vj =>
        simp only [h1, Option.map_some, Option.some.injEq] at hi
        simp only [h2, Option.map_some, Option.some.injEq] at hj
        have hle := hL.mono h1 h2 hij
        omega
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · refine .inl ⟨PtrEq.shiftBlock tb, ?_, htp⟩
        rw [hk vi, htb]; rfl
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    refine ⟨o0 + 2, by rw [PtrEq.natMap_get?_map, ho0]; rfl, .inr (.inr (.inl ⟨pa, pb, h0, ?_⟩))⟩
    rcases hent with ⟨hm, rfl, hp⟩ | ⟨hm, hjb, hpos, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · exact .inl ⟨hm, rfl, by simpa [PtrEq.instrumentFuncAtBase_params] using hp⟩
    · refine .inr ⟨hm, ?_, by omega, by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen⟩
      rw [hk 0, hjb]
      simp [PtrEq.shiftBlock, Inline.relabelTerm, Inline.relabelEdge, PtrEq.instrumentFuncAtBase_params]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)

theorem loweredRaw_instrumentFuncAtBase_loop {R : Rt.LowerRaw.RawTables} {f : Fir.FunId}
    {fd : Cfg.Fun} {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg pa pb : Lir.VReg}
    (hL : LoweredRaw R f fd orig starts)
    (hung : LoweredRaw.Unguarded orig starts)
    (hmerged : Rt.Proof.mergedOf fd = false)
    (hloop : PtrEq.isLoopGuard e orig = true)
    (hlenP : orig.params.length = e.prefixLen + 2)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hbase : ∀ p ∈ orig.params, p < baseReg) :
    LoweredRaw R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig)
      (starts.map PtrEq.shiftLoopTarget) := by
  obtain ⟨h0, h1, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  obtain ⟨horig0, _, _, _⟩ := PtrEq.isLoopEntry_spec (Bool.and_eq_true _ _ |>.mp hloop).2
  have hlgAt : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      starts.get? 0 = some 1 ∧
      LoopGuardAtRaw fd (PtrEq.instrumentFuncAtBase l e baseReg orig) b0
        (starts.map PtrEq.shiftLoopTarget) := by
    intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    rcases hent with ⟨hmT, _, _⟩ | ⟨_, hjb, _, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · rw [hmerged] at hmT; cases hmT
    · rw [horig0, Option.some.injEq] at hjb
      have ht := congrArg Lir.Block.term hjb
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      have ho0Eq : o0 = 1 := ht.1.symm
      subst ho0Eq
      have hstarts0 : (starts.map PtrEq.shiftLoopTarget).get? 0 = some 1 := by
        rw [PtrEq.natMap_get?_map, ho0]; rfl
      have hsupBase : Rt.Proof.supOf fd ≤ baseReg := by
        have hpos : 0 < orig.params.length := by omega
        have hp0Mem : orig.params[0] ∈ orig.params := List.getElem_mem hpos
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hsup _ hp0Mem) (hbase _ hp0Mem))
      let gparams := (List.range orig.params.length).map (baseReg + ·)
      refine ⟨ho0, hmerged, hstarts0, by simpa [PtrEq.instrumentFuncAtBase_params] using h0,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen,
        e.prefixLen, gparams, baseReg + e.prefixLen, baseReg + e.prefixLen + 1,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩
      · exact List.Pairwise.map _ (fun a b h heq => h (by simp at heq; omega)) List.nodup_range
      · intro p hp
        simp only [gparams, List.mem_map, List.mem_range] at hp
        obtain ⟨k, _, rfl⟩ := hp; omega
      · intro q hq p hp
        simp only [PtrEq.instrumentFuncAtBase_params] at hp
        simp only [gparams, List.mem_map, List.mem_range] at hq
        obtain ⟨k, _, rfl⟩ := hq
        exact Nat.lt_of_lt_of_le (hbase p hp) (Nat.le_add_right _ _)
      · simp [gparams, hlen]
      · simp [gparams, hlenP]
      · simp [gparams, show e.prefixLen < orig.params.length by omega]
      · simp [gparams, show e.prefixLen + 1 < orig.params.length by omega, Nat.add_assoc]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)
  have hshiftMono : ∀ {a b : Nat}, a ≤ b → PtrEq.shiftLoopTarget a ≤ PtrEq.shiftLoopTarget b := by
    intro a b hab
    unfold PtrEq.shiftLoopTarget
    by_cases ha : a ≤ 1
    · simp only [ha, ↓reduceIte]
      by_cases hb : b ≤ 1
      · simp only [hb, ↓reduceIte]; exact hab
      · simp only [hb, ↓reduceIte]; exact Nat.le_trans hab (Nat.le_add_right b 2)
    · have hb : ¬ b ≤ 1 := fun h => ha (Nat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact Nat.add_le_add_right hab 2
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, hno0⟩ :=
      hL.chunk hb
    · cases i with
      | zero =>
        obtain ⟨hs0, hlg⟩ := hlgAt hb
        rw [hs0] at hoff; cases hoff
        refine ⟨3, C, fr, stF,
          ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, fun _ h => absurd h (Nat.lt_irrefl 0),
            .inr ⟨rfl, rfl, rfl, hlg⟩⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (Nat.le_refl 1) (fun _ => hno0 hmerged rfl),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
      | succ i' =>
        have hge2' : 2 ≤ off := hge2 hmerged (Nat.zero_lt_succ i')
        have hsh : PtrEq.shiftLoopTarget off = off + 2 := by
          simp only [PtrEq.shiftLoopTarget, show ¬ (off ≤ 1) by omega, ↓reduceIte]
        refine ⟨off + 2, C, fr, stF,
          ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff, Option.map_some, hsh],
            fun _ _ => by omega, .inl rfl⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (by omega) (fun h1 => by omega),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1' : starts.get? i with
    | none => simp [h1'] at hi
    | some vi =>
      cases h2' : starts.get? j with
      | none => simp [h2'] at hj
      | some vj =>
        simp only [h1', Option.map_some, Option.some.injEq] at hi
        simp only [h2', Option.map_some, Option.some.injEq] at hj
        subst hi hj
        exact hshiftMono (hL.mono h1' h2' hij)
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · cases i with
        | zero =>
          obtain ⟨hs0, hlg⟩ := hlgAt hb
          rw [hs0] at hs; cases hs
          refine .inr ⟨rfl, rfl, hlg, PtrEq.shiftLoopBlock tb, ?_, htp⟩
          rw [hk 1 (Nat.le_refl 1), htb]; rfl
        | succ i' =>
          obtain ⟨off, _, _, _, ⟨eoff, hoff, hge2, rfl | ⟨hc0, _, _, _⟩⟩, _⟩ := hL.chunk hb
          · rw [hs] at hoff; cases hoff
            have hge2' : 2 ≤ vi := hge2 hmerged (Nat.zero_lt_succ i')
            have hsh : PtrEq.shiftLoopTarget vi = vi + 2 := by
              simp only [PtrEq.shiftLoopTarget, show ¬ (vi ≤ 1) by omega, ↓reduceIte]
            refine .inl ⟨PtrEq.shiftLoopBlock tb, ?_, htp⟩
            rw [hsh, hk vi (by omega), htb]; rfl
          · cases hc0
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨hs0, hlg⟩ := hlgAt hb0
    exact ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, .inr (.inr (.inr hlg))⟩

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

private theorem toArray_isEmpty_false {α : Type} {xs : List α} (h : xs ≠ []) :
    xs.toArray.isEmpty = false := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem arrSource_ptrEq_layout {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (checked : checkScopedProgram F bodies P borrows uniqs = true)
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) {f : Nat} (range : f < P.base.size)
    (ll : ListLayout := {}) :
    ∃ original fd starts,
      P.base.fun? f = some original ∧
      ArrayNative.consumeFunction P (layoutOf P) (arrLayoutOf F) f original uniqSets = .ok fd ∧
      (consumed P pairs).fun? f = some fd ∧
      (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[f]? =
        some (arrPtrEqSource config F P borrows pairs f) ∧
      LoweredRaw (arrRawTablesOf F P pairs) f fd (arrPtrEqSource config F P borrows pairs f) starts ∧
      (PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = none →
        LoweredRaw.Unguarded (arrPtrEqSource config F P borrows pairs f) starts) ∧
      (arrRawSource config F P pairs f).blocks.isEmpty = false ∧
      (∀ p ∈ (arrRawSource config F P pairs f).params, p < arrPtrEqBase config F P pairs f) ∧
      (∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
        e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true) := by
  obtain ⟨original, fd, params, raw, target, starts, horiginal, hc, hfd, hraw, _, _, htarget, layout, hung⟩ :=
    arrFunction_receipt consuming lowered range
  have hrawNe : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
    simp only [arrRawSource, hfd, hraw]
    exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
  have hparamsEq : (arrPrunedSource config F P pairs f).splitCriticalEdges.params =
      (arrRawSource config F P pairs f).params := by
    have hsp := (Lir.split_sim (arrPrunedSource config F P pairs f)).params
    rw [hsp]; simp [arrPrunedSource, arrRawSource, hfd, hraw]
  have hbaseGt : ∀ p ∈ (arrRawSource config F P pairs f).params, p < arrPtrEqBase config F P pairs f := by
    intro p hp
    rw [← hparamsEq] at hp
    exact PtrEq.freshBase_gt_param _ hp
  have hrawLayout : LoweredRaw (arrRawTablesOf F P pairs) f fd (arrRawSource config F P pairs f) starts := by
    simpa [arrRawSource, hfd, hraw] using layout
  have hrawUng : LoweredRaw.Unguarded (arrRawSource config F P pairs f) starts := by
    simpa [arrRawSource, hfd, hraw] using hung
  have hselfLoop : ∀ e, PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
    fun _ he hst => arr_ptrEq_isLoopEntry checked consuming lowered range he hst
  have hfGet : (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll).funcs[f]? =
      some (arrPtrEqSource config F P borrows pairs f) := by
    rw [arrSourceStage_get, ite_eq_left range]
  cases he : PtrEq.lookupEntry (arrPtrEqPlan F borrows) f with
  | none =>
    have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
      simp [arrPtrEqSource, PtrEq.instrumentAtBase, he]
    exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
      (fun _ => hsrc ▸ hrawUng), hrawNe, hbaseGt, (fun _ h => by cases h)⟩
  | some e =>
    have hsrcEq : arrPtrEqSource config F P borrows pairs f =
        PtrEq.instrumentFuncAtBase (layoutOf P) e (arrPtrEqBase config F P pairs f)
          (arrRawSource config F P pairs f) := by
      simp [arrPtrEqSource, PtrEq.instrumentAtBase, he]
    have hselfSome : ∀ e', some e = some e' → e'.hasSelfTail = true →
        PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
      fun e' he' hst => hselfLoop e' (he.trans he') hst
    cases hdrop : (arrRawSource config F P pairs f).params.drop e.prefixLen with
    | nil =>
      have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
        rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
      exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
        (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
    | cons pa r1 =>
      cases r1 with
      | nil =>
        have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
          rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
        exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
          (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
      | cons pb r2 =>
        cases r2 with
        | nil =>
          cases hloop : PtrEq.isLoopGuard e (arrRawSource config F P pairs f) with
          | false =>
            exact ⟨original, fd, starts.map (· + 2), horiginal, hc, hfd, hfGet,
              hsrcEq ▸ loweredRaw_instrumentFuncAtBase hrawLayout hrawUng hrawNe hdrop hloop,
              (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
          | true =>
            have hst : e.hasSelfTail = true := (Bool.and_eq_true _ _ |>.mp hloop).1
            obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
            obtain ⟨hfid', _, _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
              PtrEq.buildEntry?_spec hbuild
            have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
            have hmerged : Rt.Proof.mergedOf fd = false :=
              (arr_codeHasSelfTail_isLoopEntry checked consuming lowered range (hcfEq ▸ hfdFLkp) hfd
                (by rw [← hcfEq, ← hhasSelf]; exact hst)).1
            have hlenP : (arrRawSource config F P pairs f).params.length = e.prefixLen + 2 := by
              have hlenDrop := congrArg List.length hdrop
              simp only [List.length_drop, List.length_cons, List.length_nil] at hlenDrop
              omega
            exact ⟨original, fd, starts.map PtrEq.shiftLoopTarget, horiginal, hc, hfd, hfGet,
              hsrcEq ▸ loweredRaw_instrumentFuncAtBase_loop hrawLayout hrawUng hmerged hloop hlenP hdrop hbaseGt,
              (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩
        | cons pc r3 =>
          have hsrc : arrPtrEqSource config F P borrows pairs f = arrRawSource config F P pairs f := by
            rw [hsrcEq]; simp [PtrEq.instrumentFuncAtBase, hrawNe, hdrop]
          exact ⟨original, fd, starts, horiginal, hc, hfd, hfGet, hsrc ▸ hrawLayout,
            (fun h => by cases h), hrawNe, hbaseGt, hselfSome⟩

def arrSourcePruneLabels (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    match (consumed P pairs).fun? f with
    | none => Eq
    | some fd => match Rt.LowerRaw.functionRaw' (arrRawTablesOf F P pairs) f fd with
      | .error _ => Eq
      | .ok (_, raw) => Rt.Proof.Kept raw (Rt.Lower.reachable raw)
  else Eq

def arrSourceSplitLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (f : Nat) : Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then Lir.splitRel (arrPrunedSource config F P pairs f) else Eq

theorem arrSource_raw_pruned {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrRawSource config F P pairs) main ll)
      (arrSourceStage P (arrPrunedSource config F P pairs) main ll)
      (arrSourcePruneLabels F P pairs) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionRaw_spec hfunction
      refine ⟨arrPrunedSource config F P pairs f, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_left hf]
      · have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
          simp [arrRawSource, hfd, hraw]
        have equal : arrPrunedSource config F P pairs f =
            { arrRawSource config F P pairs f with
              blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
          simp [arrRawSource, arrPrunedSource, hfd, hraw]
        rw [equal, show arrSourcePruneLabels F P pairs f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_right hf]; exact lookup
      · simpa [arrSourcePruneLabels, hf] using Lir.funcSim_refl source

theorem arrSource_pruned_split {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPrunedSource config F P pairs) main ll)
      (rawPublicArrProgram (layoutOf P) funcs main ll)
      (arrSourceSplitLabels config F P pairs) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (functionsRaw_spec lowered).1
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, _, equal⟩ := functionRaw_spec hfunction
      refine ⟨target, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_left hf]; exact index
      · have result : target = (arrPrunedSource config F P pairs f).splitCriticalEdges := by
          simpa [arrPrunedSource, hfd, hraw] using equal
        rw [result]
        simpa [arrSourceSplitLabels, hf] using Lir.split_sim (arrPrunedSource config F P pairs f)
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, length, ite_eq_right hf]; exact lookup
      · simpa [arrSourceSplitLabels, hf] using Lir.funcSim_refl source

def arrSourcePtrEqPruneLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    PtrEq.instrumentAtRel (arrPtrEqPlan F borrows) f (arrRawSource config F P pairs f)
      (arrSourcePruneLabels F P pairs f)
  else Eq

def arrSourcePtrEqSplitLabels (config : Rt.Config) (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (pairs : List (Nat × Cfg.Fun)) (f : Nat) :
    Lir.Label → Lir.Label → Prop :=
  if f < P.base.size then
    PtrEq.instrumentAtRel (arrPtrEqPlan F borrows) f (arrPrunedSource config F P pairs f)
      (arrSourceSplitLabels config F P pairs f)
  else Eq

private theorem arrSource_ptrEq_pruned_plan {config : Rt.Config} {F : Fir.Program} {P : Program}
    (plan : List PtrEq.PtrEqEntry) {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry plan f = some e → e.hasSelfTail = true →
      PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim
      (arrSourceStage P (fun f => PtrEq.instrumentAtBase (layoutOf P) plan
        (arrPtrEqBase config F P pairs f) f (arrRawSource config F P pairs f)) main ll)
      (arrSourceStage P (fun f => PtrEq.instrumentAtBase (layoutOf P) plan
        (arrPtrEqBase config F P pairs f) f (arrPrunedSource config F P pairs f)) main ll)
      (fun f => if f < P.base.size then
        PtrEq.instrumentAtRel plan f (arrRawSource config F P pairs f)
          (arrSourcePruneLabels F P pairs f)
        else Eq) where
  main := rfl
  funcs := by
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, _⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, _⟩ := functionRaw_spec hfunction
      have hneRaw : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
        simp only [arrRawSource, hfd, hraw]
        exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
      have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
        simp [arrRawSource, hfd, hraw]
      have equal : arrPrunedSource config F P pairs f =
          { arrRawSource config F P pairs f with
            blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
        simp [arrRawSource, arrPrunedSource, hfd, hraw]
      have hlab : arrSourcePruneLabels F P pairs f = Rt.Proof.Kept raw (Rt.Lower.reachable raw) := by
        simp [arrSourcePruneLabels, hf, hfd, hraw]
      have hsimRaw : Lir.FuncSim (arrRawSource config F P pairs f)
          (arrPrunedSource config F P pairs f) (arrSourcePruneLabels F P pairs f) := by
        rw [equal, hlab]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
      have hnePruned : (arrPrunedSource config F P pairs f).blocks.isEmpty = false := by
        cases h0 : (arrRawSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrRawSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hneRaw
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimRaw.block hsimRaw.entry h0
          have hlt0 : 0 < (arrPrunedSource config F P pairs f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      refine ⟨PtrEq.instrumentAtBase (layoutOf P) plan (arrPtrEqBase config F P pairs f) f
        (arrPrunedSource config F P pairs f), ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_left hf]
      · rw [ite_eq_left hf]
        refine PtrEq.instrumentAtBase_funcSim (layoutOf P) plan
          (arrPtrEqBase config F P pairs f) f hsimRaw hneRaw hnePruned ?_
        intro e he hst
        have hle1 := hloop f e hf he hst
        obtain ⟨hle2, hK11, h01⟩ :=
          PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero raw) hle1
        exact ⟨hle1, equal ▸ hle2, hlab ▸ hK11, fun a b => hlab ▸ h01 a b⟩
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [arrSourceStage_get, ite_eq_right hf]; exact lookup
      · rw [ite_eq_right hf]
        exact Lir.funcSim_refl source

theorem arrSource_ptrEq_pruned {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      (arrSourceStage P (arrPtrEqPrunedSource config F P borrows pairs) main ll)
      (arrSourcePtrEqPruneLabels config F P borrows pairs) :=
  arrSource_ptrEq_pruned_plan (arrPtrEqPlan F borrows) lowered hloop main ll

theorem arrSource_ptrEq_split {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (main : Nat) (ll : ListLayout := {}) :
    Lir.ProgSim (arrSourceStage P (arrPtrEqPrunedSource config F P borrows pairs) main ll)
      (rawPublicArrProgram (layoutOf P)
        (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) main ll)
      (arrSourcePtrEqSplitLabels config F P borrows pairs) where
  main := rfl
  funcs := by
    have length : funcs.length = P.base.size := by simpa using (functionsRaw_spec lowered).1
    have instLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
      rw [PtrEq.instrumentFuncs_length, length]
    intro f source lookup
    rw [arrSourceStage_get] at lookup
    split at lookup
    · next hf =>
      simp only [Option.some.injEq] at lookup; subst source
      obtain ⟨fd, target, hfd, hfunction, index⟩ :=
        (functionsRaw_spec lowered).2 (i := f) (f := f) (by simp [hf])
      obtain ⟨params, raw, hraw, closed, equal⟩ := functionRaw_spec hfunction
      have result : target = (arrPrunedSource config F P pairs f).splitCriticalEdges := by
        simpa [arrPrunedSource, hfd, hraw] using equal
      have hlabS : arrSourceSplitLabels config F P pairs f =
          Lir.splitRel (arrPrunedSource config F P pairs f) := by
        simp [arrSourceSplitLabels, hf]
      have hsimSplit : Lir.FuncSim (arrPrunedSource config F P pairs f) target
          (arrSourceSplitLabels config F P pairs f) := by
        rw [result, hlabS]
        exact Lir.split_sim (arrPrunedSource config F P pairs f)
      have blocks : (arrRawSource config F P pairs f).blocks = raw.toArray := by
        simp [arrRawSource, hfd, hraw]
      have eqP : arrPrunedSource config F P pairs f =
          { arrRawSource config F P pairs f with
            blocks := (Rt.Lower.pruneWith (Rt.Lower.reachable raw) raw).toArray } := by
        simp [arrRawSource, arrPrunedSource, hfd, hraw]
      have hsimRaw : Lir.FuncSim (arrRawSource config F P pairs f)
          (arrPrunedSource config F P pairs f) (arrSourcePruneLabels F P pairs f) := by
        rw [eqP, show arrSourcePruneLabels F P pairs f =
          Rt.Proof.Kept raw (Rt.Lower.reachable raw) by simp [arrSourcePruneLabels, hf, hfd, hraw]]
        exact Rt.Proof.prune_sim blocks closed (Rt.Proof.reachable_zero raw)
          (functionRaw'_ne_nil hraw)
      have hneRaw : (arrRawSource config F P pairs f).blocks.isEmpty = false := by
        simp only [arrRawSource, hfd, hraw]
        exact toArray_isEmpty_false (functionRaw'_ne_nil hraw)
      have hnePruned : (arrPrunedSource config F P pairs f).blocks.isEmpty = false := by
        cases h0 : (arrRawSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrRawSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hneRaw
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimRaw.block hsimRaw.entry h0
          have hlt0 : 0 < (arrPrunedSource config F P pairs f).blocks.size :=
            (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      have hneTarget : target.blocks.isEmpty = false := by
        cases h0 : (arrPrunedSource config F P pairs f).blocks[0]? with
        | none =>
          have hsz0 : (arrPrunedSource config F P pairs f).blocks.size = 0 := by
            have := Array.getElem?_eq_none_iff.mp h0; omega
          simp [Array.isEmpty, hsz0] at hnePruned
        | some B0 =>
          obtain ⟨_, _, hG0, _⟩ := hsimSplit.block hsimSplit.entry h0
          have hlt0 : 0 < target.blocks.size := (Array.getElem?_eq_some_iff.mp hG0).1
          simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
      refine ⟨PtrEq.instrumentAt (layoutOf P) (arrPtrEqPlan F borrows) f target, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, instLen, ite_eq_left hf, PtrEq.instrumentFuncs_getElem?, index]
        rfl
      · have hinstEq : PtrEq.instrumentAt (layoutOf P) (arrPtrEqPlan F borrows) f target =
            PtrEq.instrumentAtBase (layoutOf P) (arrPtrEqPlan F borrows)
              (arrPtrEqBase config F P pairs f) f target := by
          simp only [PtrEq.instrumentAt, PtrEq.instrumentFunc, PtrEq.instrumentAtBase, arrPtrEqBase, ← result]
        rw [hinstEq]
        simp only [arrSourcePtrEqSplitLabels, hf, ↓reduceIte, arrPtrEqPrunedSource]
        refine PtrEq.instrumentAtBase_funcSim (layoutOf P) (arrPtrEqPlan F borrows)
          (arrPtrEqBase config F P pairs f) f hsimSplit hnePruned hneTarget ?_
        intro e he hst
        have hleRaw := hloop f e hf he hst
        have hlePruned : PtrEq.isLoopEntry (arrPrunedSource config F P pairs f) = true :=
          eqP ▸ (PtrEq.prune_isLoopEntry_and_kept blocks closed (Rt.Proof.reachable_zero raw) hleRaw).1
        obtain ⟨hleSplit, hS11, hS01⟩ := PtrEq.split_isLoopEntry_and_rel hlePruned
        exact ⟨hlePruned, result ▸ hleSplit, hlabS ▸ hS11, fun a b => hlabS ▸ hS01 a b⟩
    · next hf =>
      refine ⟨source, ?_, ?_⟩
      · rw [rawPublicArrProgram_get, instLen, ite_eq_right hf]; exact lookup
      · rw [arrSourcePtrEqSplitLabels, ite_eq_right hf]
        exact Lir.funcSim_refl source

/-- Same-clock non-stuck preservation from `arrSourceStage` (with `PtrEq` entry guards) to
`rawPublicArrProgram` (with instrumented `funcs`), composing pruning and critical-edge splitting. -/
theorem arr_raw_eval_transfer {config : Rt.Config} {F : Fir.Program} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {ll : ListLayout}
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word)
    (clock : Nat)
    (regular : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
      clock words memory context ≠ .stuck) :
    Lir.eval (rawPublicArrProgram (layoutOf P)
        (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) root ll)
        clock words memory context =
      Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context := by
  have h1 := program_eval_transfer (arrSource_ptrEq_pruned (borrows := borrows) hfn hloop root ll)
    clock words memory context regular
  have h2 := program_eval_transfer (arrSource_ptrEq_split (borrows := borrows) hfn hloop root ll)
    clock words memory context (by rw [h1]; exact regular)
  exact h2.trans h1

/-- Program equality between `{ lowered.runtime.program with main := target }` and
`(ArrayInline.finishProgram (layoutOf P) (rawPublicArrProgram (layoutOf P) (PtrEq.instrumentFuncs ...) target ll)).splitCriticalEdges`. -/
theorem arr_inlined_program_eq {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (target : Nat) :
    { lowered.runtime.program with main := target } =
      (ArrayInline.finishProgram (layoutOf P)
        (rawPublicArrProgram (layoutOf P)
          (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) target ll)).splitCriticalEdges := by
  obtain ⟨original, native, rfl, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main', pairs', funcs', _, _, _, _, _, _, _, _, _, _, hca', hfn', hlen, hprog, _⟩ :=
    arrayInline_lowerNative_parts native
  rw [hca] at hca'; cases hca'
  rw [hfn] at hfn'; cases hfn'
  have hinstLen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length = P.base.size := by
    rw [PtrEq.instrumentFuncs_length, hlen]
  generalize PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs = instFuncs at hprog hinstLen ⊢
  have hsz : (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size =
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := rfl
  have hgeDrop : (layoutOf P).sourceCount ≤
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := by
    simp only [layoutOf, ArrayNative.rawProgram, List.size_toArray, List.length_append, hinstLen]
    omega
  have hdropSplit : (Public.dropWrapper (layoutOf P).decProc).splitCriticalEdges =
      Public.dropWrapper (layoutOf P).decProc := by
    rfl
  have hdecLt : (layoutOf P).decProc <
      (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size := by
    simp only [layoutOf, Layout.decProc, Layout.incProc, ArrayNative.rawProgram, ArrayNative.wrappers,
      ArrayNative.procedures, List.size_toArray, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_zipIdx, hinstLen]
    omega
  change ({ funcs := original.program.funcs.push (Public.dropWrapper (layoutOf P).decProc), main := target } : Lir.Program) = _
  rw [hprog]
  simp only [Lir.Program.splitCriticalEdges_eq]
  congr 1
  apply Array.ext
  · simp [rawPublicArrProgram, hsz]
  · intro i hi1 hi2
    have hiSz : i < (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size + 1 := by
      simpa using hi1
    by_cases hlt : i < (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size
    · have hlt' : i < ((ArrayInline.finishProgram (layoutOf P)
          (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll)).funcs.map Lir.Func.splitCriticalEdges).size := by
        simpa using hlt
      rw [Array.getElem_push_lt hlt', Array.getElem_map, Array.getElem_map]
      simp only [ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
        Array.getElem_mapIdx, rawPublicArrProgram, Array.getElem_push_lt (hsz ▸ hlt)]
      rfl
    · have heq : i = (ArrayNative.rawProgram (layoutOf P) instFuncs main' ll).funcs.size := by omega
      subst heq
      have hgeT : ¬ (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size <
          (layoutOf P).sourceCount := Nat.not_lt.mpr hgeDrop
      have hneDec : (ArrayNative.rawProgram (layoutOf P) instFuncs target ll).funcs.size ≠
          (layoutOf P).decProc := by omega
      simp [ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
        rawPublicArrProgram, Array.getElem_push, hsz, hgeT, hneDec] <;> exact hdropSplit.symm

private theorem result_refines_refl {α : Type} (r : Sem.Result α) : Sem.Result.Refines Eq r r := by
  cases r with
  | ok _ => exact .ok rfl
  | trap => exact .trap
  | timeout => exact .timeout
  | resource _ => exact .resource _
  | stuck => exact .stuck

/-- Full simulation from `arrSourceStage` (with `PtrEq` entry guards) to
`{ lowered.runtime.program with main := root }`
(composing pruning, source critical-edge split, `ArrayInline.inlineProgram_sim_clock`,
`FastDecArr.install_sim_clock`, and final critical-edge split). -/
theorem arr_inlined_eval_sim {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered)
    (hca : ArrayNative.consumeAll P (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs) = .ok pairs)
    (hfn : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (root : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (ArrayInline.arrLoweredClock lowered.runtime.program)
      (fun clock => Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root }
        clock words memory context) := by
  have hlen : (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs).length =
      (layoutOf P).sourceCount := by
    rw [PtrEq.instrumentFuncs_length]
    simpa [layoutOf] using (functionsRaw_spec hfn).1
  let raw := rawPublicArrProgram (layoutOf P)
    (PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs) root ll
  let inl := ArrayInline.inlineProgram (layoutOf P) raw
  let inst := ArrayInline.finishProgram (layoutOf P) raw
  have hrt : ArrayInline.ArrRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrRuntimeFuncs hlen root ll
  have hrtReuse : ArrayInline.ArrReuseRuntimeFuncs (layoutOf P) raw :=
    rawPublicArrProgram_arrReuseRuntimeFuncs hlen root ll
  have hdecGe : (layoutOf P).sourceCount ≤ (layoutOf P).decProc := by
    simp only [Layout.decProc, Layout.incProc]; omega
  have hdecInl : inl.funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.decArr := by
    rw [ArrayInline.inlineProgram_get_ge (layoutOf P) raw hdecGe]
    exact hrt.decProc
  have hsplitEq : { lowered.runtime.program with main := root } = inst.splitCriticalEdges :=
    arr_inlined_program_eq accepted hca hfn root
  have hleInst : ∀ n, Lir.fuelFor inst n ≤ Lir.fuelFor lowered.runtime.program n := fun n => by
    have h1 := Inline.fuelFor_le_split inst n
    have hsame : Lir.fuelFor inst.splitCriticalEdges n = Lir.fuelFor lowered.runtime.program n := by
      rw [← hsplitEq]; rfl
    omega
  have hle : ∀ n, Lir.fuelFor inl n ≤ Lir.fuelFor lowered.runtime.program n := fun n =>
    Nat.le_trans (FastDecArr.fuelFor_le_install hdecInl n) (hleInst n)
  have hmono : ∀ {a b}, a ≤ b → Lir.fuelFor lowered.runtime.program a ≤ Lir.fuelFor lowered.runtime.program b :=
    fun hab => by unfold Lir.fuelFor; exact Nat.mul_le_mul_right _ (by omega)
  have hfuel : ∀ k, ArrayInline.arrInlineClock inl k ≤ ArrayInline.arrInlineClock lowered.runtime.program k := by
    intro k
    unfold ArrayInline.arrInlineClock
    dsimp only
    have h0 := hle k
    have hk1 : k + 4 * Lir.fuelFor inl k ≤ k + 4 * Lir.fuelFor lowered.runtime.program k := by omega
    have h1 := Nat.le_trans (hle (k + 4 * Lir.fuelFor inl k)) (hmono hk1)
    omega
  have hsimInl := ArrayInline.inlineProgram_sim_clock hrt hrtReuse words memory context hfuel
  have hsimInst : Sem.Sim Eq (fun k => k + 3 * Lir.fuelFor lowered.runtime.program k)
      (fun clock => Lir.eval inl clock words memory context)
      (fun clock => Lir.eval inst clock words memory context) :=
    FastDecArr.install_sim_clock hdecInl words memory context (fun k => by
      have := hleInst k
      change k + 3 * Lir.fuelFor inst k ≤ k + 3 * Lir.fuelFor lowered.runtime.program k
      omega)
  obtain ⟨origNative, native, _, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨_, _, _, hchecked, _⟩ := arrayInline_lowerNative_parts native
  have hloop : ∀ f e, f < P.base.size → PtrEq.lookupEntry (arrPtrEqPlan F borrows) f = some e →
      e.hasSelfTail = true → PtrEq.isLoopEntry (arrRawSource config F P pairs f) = true :=
    fun _ _ hf he hst => arr_ptrEq_isLoopEntry hchecked hca hfn hf he hst
  have hsim1 : Sem.Sim Eq id
      (fun clock => Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll)
        clock words memory context)
      (fun clock => Lir.eval raw clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · exact ⟨k, by rw [arr_raw_eval_transfer (borrows := borrows) hfn hloop root words memory context k hst]; exact result_refines_refl _⟩
    timeout := fun k hto => by
      have hst : Lir.eval (arrSourceStage P (arrPtrEqSource config F P borrows pairs) root ll) k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((arr_raw_eval_transfer (borrows := borrows) hfn hloop root words memory context k hst).trans hto) }
  have hsim2 : Sem.Sim Eq id
      (fun clock => Lir.eval inst clock words memory context)
      (fun clock => Lir.eval { lowered.runtime.program with main := root } clock words memory context) := {
    forward := fun k _ => by
      by_cases hst : Lir.eval inst k words memory context = .stuck
      · exact ⟨k, by rw [hst]; exact .stuck⟩
      · have htr := program_eval_transfer (hsplitEq ▸ Public.Spec.program_split inst) k words memory context hst
        exact ⟨k, by rw [htr]; exact result_refines_refl _⟩
    timeout := fun k hto => by
      have hst : Lir.eval inst k words memory context ≠ .stuck := by
        intro h; cases h.symm.trans hto
      exact .inl ((program_eval_transfer (hsplitEq ▸ Public.Spec.program_split inst) k words memory context hst).trans hto) }
  have hcomp12 := Sem.Sim.comp (Lir.eval_mono inl words memory context) hsim1 hsimInl
  have hcomp123 := Sem.Sim.comp (Lir.eval_mono inst words memory context) hcomp12 hsimInst
  have hcomp := Sem.Sim.comp (Lir.eval_mono { lowered.runtime.program with main := root } words memory context) hcomp123 hsim2
  exact hcomp.mono (by rintro _ _ ⟨_, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, rfl⟩; rfl)

/-! ## Section 5: Heap Live-Back, Shape State, Cursor, Frame, Activation, and Result Relations -/

/-- Monotone live-cell pullback across a heap transition `H₀ → H₁`: the heap only grows, and any
location `< H₀.size` still live in `H₁` was already live with the exact same mode and body in `H₀`. -/
def LiveBack (H₀ H₁ : Own.Heap nc) : Prop :=
  H₀.size ≤ H₁.size ∧
  ∀ l r m b, l < H₀.size → H₁.cell? l = some (.live r m b) → ∃ r0, H₀.cell? l = some (.live r0 m b)

theorem LiveBack.refl (H : Own.Heap nc) : LiveBack H H :=
  ⟨Nat.le_refl _, fun _ r _ _ _ h => ⟨r, h⟩⟩

theorem LiveBack.trans {H₀ H₁ H₂ : Own.Heap nc} (h01 : LiveBack H₀ H₁) (h12 : LiveBack H₁ H₂) :
    LiveBack H₀ H₂ :=
  ⟨Nat.le_trans h01.1 h12.1, fun l r m b hl hc2 => by
    obtain ⟨r1, hc1⟩ := h12.2 l r m b (Nat.lt_of_lt_of_le hl h01.1) hc2
    exact h01.2 l r1 m b hl hc1⟩

theorem LiveBack.of_inc {H H' : Own.Heap nc} {v : Own.RVal} {n : Nat}
    (h : Own.Rc.inc H v n = some H') : LiveBack H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.inc, Own.Rc.changeCount, Option.some.injEq] at h; subst h; exact .refl H
  | loc l =>
    unfold Own.Rc.inc Own.Rc.changeCount at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live r m b =>
        simp only [hc] at h
        cases m with
        | static =>
          simp only [Option.some.injEq] at h; subst h; exact .refl H
        | dyn =>
          simp only [bind, Option.bind] at h
          split at h
          · cases h
          · split at h
            · cases h
            · simp only [Option.some.injEq] at h
              subst h
              have hl : l < H.size := Own.Proof.cell?_some hc
              refine ⟨by simp [Own.Rc.setCell_size], fun l' r' m' b' hl' hc' => ?_⟩
              rw [Own.Rc.setCell_cell H l _ hl l'] at hc'
              by_cases heq : l = l'
              · subst heq; simp only [↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc'
                obtain ⟨_, rfl, rfl⟩ := hc'; exact ⟨r, hc⟩
              · simp only [heq, ↓reduceIte] at hc'; exact ⟨r', hc'⟩

theorem LiveBack.of_alloc (H : Own.Heap nc) (pol : Own.AllocPol) (b : Own.Body) :
    LiveBack H (H.alloc pol b).2 := by
  refine ⟨by rw [Own.Proof.alloc_size]; omega, fun l r m b' hl hc => ?_⟩
  have hne : l ≠ H.size := Nat.ne_of_lt hl
  have hcell : (H.alloc pol b).2.cell? l = H.cell? l := by
    simp only [Own.Heap.alloc, Own.Heap.cell?, Array.getElem?_push, Own.Heap.size] at *
    exact ite_eq_right hne
  rw [hcell] at hc
  exact ⟨r, hc⟩

theorem LiveBack.of_setCell_dead (H : Own.Heap nc) (k : Nat) (hk : k < H.size) :
    LiveBack H (Own.Rc.setCell H k .dead) := by
  refine ⟨by simp [Own.Rc.setCell_size], fun l r m b hl hc => ?_⟩
  rw [Own.Rc.setCell_cell H k _ hk l] at hc
  by_cases heq : k = l
  · subst heq; simp at hc
  · simp only [heq, ↓reduceIte] at hc; exact ⟨r, hc⟩

theorem LiveBack.of_dec_cell {H : Own.Heap nc} {k r : Nat} {b : Own.Body}
    (hc0 : H.cell? k = some (.live r .dyn b)) (r' : Nat) :
    LiveBack H (Own.Rc.setCell H k (.live r' .dyn b)) := by
  have hk : k < H.size := Own.Proof.cell?_some hc0
  refine ⟨by simp [Own.Rc.setCell_size], fun l r1 m1 b1 hl hc => ?_⟩
  rw [Own.Rc.setCell_cell H k _ hk l] at hc
  by_cases heq : k = l
  · subst heq; simp only [↓reduceIte, Option.some.injEq, Own.Cell.live.injEq] at hc
    obtain ⟨_, rfl, rfl⟩ := hc; exact ⟨r, hc0⟩
  · simp only [heq, ↓reduceIte] at hc; exact ⟨r1, hc⟩

theorem LiveBack.of_releaseOne {H H' : Own.Heap nc} {v : Own.RVal} {ps ps' : List Own.RVal}
    (h : Own.Rc.releaseOne H v ps = some (H', ps')) : LiveBack H H' := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact .refl H
  | loc l =>
    unfold Own.Rc.releaseOne at h
    cases hc : H.cell? l with
    | none => simp [hc] at h
    | some cell =>
      cases cell with
      | dead => simp [hc] at h
      | live r m b =>
        simp only [hc] at h
        cases m with
        | static =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact .refl H
        | dyn =>
          cases r with
          | zero => simp at h
          | succ r' =>
            cases r' with
            | zero =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact .of_setCell_dead H l (Own.Proof.cell?_some hc)
            | succ r'' =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1]; exact .of_dec_cell hc (r'' + 1)

theorem LiveBack.of_dropAll (H : Own.Heap nc) (pending : List Own.RVal) {H' : Own.Heap nc}
    (h : Own.Rc.dropAll H pending = some H') : LiveBack H H' := by
  match pending with
  | [] =>
    rw [Own.Rc.dropAll] at h; simp only [Option.some.injEq] at h
    rw [← h]; exact .refl H
  | v :: ps =>
    rw [Own.Rc.dropAll] at h
    cases hr : Own.Rc.releaseOne H v ps with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      exact (LiveBack.of_releaseOne hr).trans (of_dropAll p.1 p.2 h)
termination_by (Own.Rc.mass H, pending.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

theorem LiveBack.of_incList : ∀ {H H' : Own.Heap nc} {vs : List Own.RVal},
    Own.Plain.incList H vs = some H' → LiveBack H H'
  | H, H', [], h => by simp only [Own.Plain.incList, Option.some.injEq] at h; rw [← h]; exact .refl H
  | H, H', v :: vs, h => by
    simp only [Own.Plain.incList] at h
    cases hi : Own.Rc.inc H v 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact (LiveBack.of_inc hi).trans (LiveBack.of_incList h)

theorem LiveBack.of_reuseCell {H H' : Own.Heap nc} {l : Nat} {r : Own.RVal} {b : Own.Body}
    (h : Own.Rc.reuseCell H l b = some (r, H')) : LiveBack H H' := by
  unfold Own.Rc.reuseCell at h
  cases hc : H.cell? l with
  | none => simp [hc] at h
  | some cell =>
    cases cell with
    | dead => simp [hc] at h
    | live rc m body =>
      cases m with
      | static => simp [hc] at h
      | dyn =>
        cases rc with
        | zero => simp [hc] at h
        | succ rc' =>
          cases rc' with
          | zero =>
            simp only [hc, Option.some.injEq] at h
            have h2 : (Own.Heap.alloc .rc (Own.Rc.setCell H l .dead) b).2 = H' := congrArg Prod.snd h
            rw [← h2]
            exact (LiveBack.of_setCell_dead H l (Own.Proof.cell?_some hc)).trans
              (LiveBack.of_alloc _ .rc b)
          | succ _ => simp [hc] at h

theorem LiveBack.of_allocListStep {consC : Fir.CtorInfo} :
    ∀ {H H' : Own.Heap nc} {xs : List Own.RVal} {acc res : Own.RVal},
      Own.Plain.allocListStep consC H acc xs = some (res, H') → LiveBack H H'
  | H, H', [], _, _, h => by
    simp only [Own.Plain.allocListStep, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact .refl H
  | H, H', x :: xs, acc, _, h => by
    simp only [Own.Plain.allocListStep] at h
    cases hi : Own.Rc.inc H x 1 with
    | none => simp [hi] at h
    | some H₁ =>
      simp only [hi] at h
      exact ((LiveBack.of_inc hi).trans (LiveBack.of_alloc H₁ .rc _)).trans
        (LiveBack.of_allocListStep h)

theorem LiveBack.of_allocList {nilC consC : Fir.CtorInfo} {H H' : Own.Heap nc}
    {vs : List Own.RVal} {res : Own.RVal}
    (h : Own.Plain.allocList nilC consC H vs = some (res, H')) : LiveBack H H' :=
  LiveBack.of_allocListStep h

theorem LiveBack.of_placeVal (op : Src.ArrOp) (u : Own.RVal) (H : Own.Heap nc) :
    LiveBack H (Own.Plain.placeVal op u H).2 := by
  unfold Own.Plain.placeVal
  split
  · cases nc
    · exact .refl H
    · simp only [↓reduceIte, Own.Plain.placeNat]
      split
      · exact .refl H
      · exact LiveBack.of_alloc H .rc _
  · exact .refl H

theorem LiveBack.of_evalArr {H H' : Own.Heap nc} {op : Src.ArrOp} {vs : List Own.RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)} {res : Own.RVal}
    (he : Own.Plain.evalArr H op vs lc = .ok (res, H')) : LiveBack H H' := by
  unfold Own.Plain.evalArr at he
  cases hop : op.eval (Own.pmodel H lc) (vs.map .val) with
  | trap | stuck | timeout | resource _ => simp [hop] at he
  | ok pv =>
    simp only [hop] at he
    cases pv with
    | val u =>
      dsimp only at he
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at he
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq] at he
        rw [← show (Own.Plain.placeVal op u H₁).2 = H' by rw [he]]
        exact (LiveBack.of_dropAll _ _ hd).trans (LiveBack.of_placeVal op u H₁)
    | list ps =>
      cases hlc : lc with
      | none => simp [hlc] at he
      | some nc =>
        simp only [hlc] at he
        cases hpv : Own.Plain.pvals ps with
        | none => simp [hpv] at he
        | some us =>
          simp only [hpv] at he
          cases hal : Own.Plain.allocList nc.1 nc.2 H us with
          | none => simp [hal] at he
          | some q =>
            simp only [hal] at he
            cases hd : Own.Rc.dropAll q.2 (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
            | none => simp [hd, Sem.Result.ofOption] at he
            | some H₂ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
              rcases he with ⟨_, rfl⟩
              exact (LiveBack.of_allocList hal).trans (LiveBack.of_dropAll _ _ hd)
    | arr ps =>
      cases hpv : Own.Plain.pvals ps with
      | none => simp [hpv] at he
      | some us =>
        simp only [hpv, Own.Plain.placeArr] at he
        cases us with
        | nil =>
          cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
          | none => simp [hd, Sem.Result.ofOption] at he
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
            rcases he with ⟨_, rfl⟩
            exact LiveBack.of_dropAll _ _ hd
        | cons u us' =>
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
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                rcases he with ⟨_, rfl⟩
                exact (LiveBack.of_reuseCell hre).trans (LiveBack.of_dropAll _ _ hd)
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
                simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at he
                rcases he with ⟨_, rfl⟩
                exact ((LiveBack.of_incList hi).trans (LiveBack.of_alloc H₁ .rc _)).trans
                  (LiveBack.of_dropAll _ _ hd)

theorem arrKindsPreserved_refl (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory) :
    ArrKindsPreserved H H addresses addresses mem mem :=
  fun _ _ _ _ _ _ _ hk => hk

theorem arrKindsPreserved_trans {H₀ H₁ H₂ : Own.Heap nc} {a₀ a₁ a₂ : AddressMap}
    {m₀ m₁ m₂ : X86.Memory}
    (h01 : ArrKindsPreserved H₀ H₁ a₀ a₁ m₀ m₁)
    (h12 : ArrKindsPreserved H₁ H₂ a₁ a₂ m₁ m₂)
    (hlb01 : LiveBack H₀ H₁) (hlb12 : LiveBack H₁ H₂) :
    ArrKindsPreserved H₀ H₂ a₀ a₂ m₀ m₂ := by
  intro l r m b k hl hc2 hk0
  have hl1 : l < H₁.size := Nat.lt_of_lt_of_le hl hlb01.1
  obtain ⟨r1, hc1⟩ := hlb12.2 l r m b hl1 hc2
  exact h12 l r m b k hl1 hc2 (h01 l r1 m b k hl hc1 hk0)

theorem arrRepModel_imm_eq {H₁ H₂ : Own.Heap nc} {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory}
    {v : Own.RVal} (himm : Own.Plain.ImmVal v) :
    (arrRepModel H₁ a₁ m₁).asArr v = (arrRepModel H₂ a₂ m₂).asArr v ∧
    (arrRepModel H₁ a₁ m₁).asCtor v = (arrRepModel H₂ a₂ m₂).asCtor v := by
  cases v with
  | lit _ | ctor0 _ | erased => exact ⟨rfl, rfl⟩
  | loc l => exact absurd rfl (himm l)

theorem AllBoxed_imm_irrel {H₁ H₂ : Own.Heap nc} {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory}
    {v : Own.RVal} (himm : Own.Plain.ImmVal v)
    (h : RawW.AllBoxed (arrRepModel H₁ a₁ m₁) v) :
    RawW.AllBoxed (arrRepModel H₂ a₂ m₂) v := by
  obtain ⟨hA, hC⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
    (m₁ := m₁) (m₂ := m₂) himm
  cases h with
  | @arr _ k xs hArr hk hxs =>
    have hxsNil : xs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hArr
      | loc l => exact absurd rfl (himm l)
      | ctor0 c => simp only [arrRepModel] at hArr; split at hArr <;> simp_all
    subst hxsNil
    exact .arr (hA.symm.trans hArr) hk (fun _ hm => nomatch hm)
  | @ctor _ c fs hNoArr hCtor hfs =>
    have hfsNil : fs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hCtor
      | loc l => exact absurd rfl (himm l)
      | ctor0 ci => simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
    subst hfsNil
    exact .ctor (hA.symm.trans hNoArr) (hC.symm.trans hCtor) (fun _ hm => nomatch hm)
  | atom hNoArr hNoCtor =>
    exact .atom (hA.symm.trans hNoArr) (hC.symm.trans hNoCtor)

theorem ValRepOk_imm_irrel {cert : Fir.Shape.ShapeCert} {H₁ H₂ : Own.Heap nc}
    {a₁ a₂ : AddressMap} {m₁ m₂ : X86.Memory} {σ : Shape.Shape} {v : Own.RVal}
    (himm : Own.Plain.ImmVal v)
    (h : RawW.ValRepOk cert (arrRepModel H₁ a₁ m₁) σ v) :
    RawW.ValRepOk cert (arrRepModel H₂ a₂ m₂) σ v :=
  match h with
  | .any hb => .any (AllBoxed_imm_irrel himm hb)
  | .irr hb => .irr (AllBoxed_imm_irrel himm hb)
  | .nat hb => .nat (AllBoxed_imm_irrel himm hb)
  | .natLt hb => .natLt (AllBoxed_imm_irrel himm hb)
  | .word hb => .word (AllBoxed_imm_irrel himm hb)
  | .enum hb => .enum (AllBoxed_imm_irrel himm hb)
  | .fn hb => .fn (AllBoxed_imm_irrel himm hb)
  | .inter ha hb => .inter (ValRepOk_imm_irrel himm ha) (ValRepOk_imm_irrel himm hb)
  | @RawW.ValRepOk.arr _ _ _ _ _ k _ xs hArr hk _ => by
    obtain ⟨hA, _⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
      (m₁ := m₁) (m₂ := m₂) himm
    have hxsNil : xs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hArr
      | loc l => exact absurd rfl (himm l)
      | ctor0 c => simp only [arrRepModel] at hArr; split at hArr <;> simp_all
    subst hxsNil
    exact .arr (hA.symm.trans hArr) hk (fun _ hm => nomatch hm)
  | @RawW.ValRepOk.data _ _ _ _ _ _ _ _ fs hD hc hNoArr hCtor hfs => by
    obtain ⟨hA, hC⟩ := arrRepModel_imm_eq (H₁ := H₁) (H₂ := H₂) (a₁ := a₁) (a₂ := a₂)
      (m₁ := m₁) (m₂ := m₂) himm
    have hfsNil : fs = [] := by
      cases v with
      | lit _ | erased => simp [arrRepModel] at hCtor
      | loc l => exact absurd rfl (himm l)
      | ctor0 ci => simp only [arrRepModel] at hCtor; split at hCtor <;> simp_all
    subst hfsNil
    cases hfs
    exact .data hD hc (hA.symm.trans hNoArr) (hC.symm.trans hCtor) .nil

private theorem natMap_contains_insert {α : Type} (s : Src.NatMap α) (k : Nat) (v : α) (x : Nat) :
    (s.insert k v).contains x = (x == k || s.contains x) := by
  simp only [Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : x = k
  · subst h; simp
  · simp [h, beq_false_of_ne h]

mutual
theorem nonNatSwitchVars_mono (K : Lam.Known) (c : Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchVars K c s).contains x = true := by
  cases c with
  | bind _ _ k =>
    exact nonNatSwitchVars_mono K k s x hx
  | jp _ _ _ b k =>
    exact nonNatSwitchVars_mono K k _ x (nonNatSwitchVars_mono K b s x hx)
  | case y alts d =>
    apply nonNatSwitchOpt_mono K d _ x
    apply nonNatSwitchAlts_mono K alts _ x
    split
    · exact hx
    · simp [Src.NatSet.insert, natMap_contains_insert, hx]
  | jmp _ _ | ret _ | tcall _ _ | trap => exact hx

theorem nonNatSwitchAlts_mono (K : Lam.Known) (alts : List Fir.Alt) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchAlts K alts s).contains x = true := by
  cases alts with
  | nil => exact hx
  | cons a rest =>
    cases a with
    | mk _ b => exact nonNatSwitchAlts_mono K rest _ x (nonNatSwitchVars_mono K b s x hx)

theorem nonNatSwitchOpt_mono (K : Lam.Known) (o : Option Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : s.contains x = true) : (Raw.nonNatSwitchOpt K o s).contains x = true := by
  cases o with
  | none => exact hx
  | some c => exact nonNatSwitchVars_mono K c s x hx
end

mutual
theorem nonNatSwitchVars_sub (K : Lam.Known) (c : Fir.Code) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchVars K c s₁).contains x = true) :
    (Raw.nonNatSwitchVars K c s₂).contains x = true := by
  cases c with
  | bind _ _ k =>
    exact nonNatSwitchVars_sub K k s₁ s₂ hsub x hx
  | jp _ _ _ b k =>
    exact nonNatSwitchVars_sub K k _ _ (nonNatSwitchVars_sub K b s₁ s₂ hsub) x hx
  | case z alts d =>
    apply nonNatSwitchOpt_sub K d _ _ _ x hx
    apply nonNatSwitchAlts_sub K alts _ _
    intro y hy
    split at hy <;> rename_i hnat
    · rw [ite_eq_left hnat]; exact hsub y hy
    · rw [ite_eq_right hnat]
      simp only [Src.NatSet.insert, natMap_contains_insert, Bool.or_eq_true] at hy ⊢
      rcases hy with h1 | h2
      · exact .inl h1
      · exact .inr (hsub y h2)
  | jmp _ _ | ret _ | tcall _ _ | trap => exact hsub x hx

theorem nonNatSwitchAlts_sub (K : Lam.Known) (alts : List Fir.Alt) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchAlts K alts s₁).contains x = true) :
    (Raw.nonNatSwitchAlts K alts s₂).contains x = true := by
  cases alts with
  | nil => exact hsub x hx
  | cons a rest =>
    cases a with
    | mk _ b =>
      exact nonNatSwitchAlts_sub K rest _ _ (nonNatSwitchVars_sub K b s₁ s₂ hsub) x hx

theorem nonNatSwitchOpt_sub (K : Lam.Known) (o : Option Fir.Code) (s₁ s₂ : Src.NatSet)
    (hsub : ∀ x, s₁.contains x = true → s₂.contains x = true) (x : Nat)
    (hx : (Raw.nonNatSwitchOpt K o s₁).contains x = true) :
    (Raw.nonNatSwitchOpt K o s₂).contains x = true := by
  cases o with
  | none => exact hsub x hx
  | some c => exact nonNatSwitchVars_sub K c s₁ s₂ hsub x hx
end

theorem nonNatSwitchVars_of_leaf (K : Lam.Known) (c : Fir.Code) (s : Src.NatSet) (x : Nat)
    (hx : (Raw.nonNatSwitchVars K c .leaf).contains x = true) :
    (Raw.nonNatSwitchVars K c s).contains x = true :=
  nonNatSwitchVars_sub K c .leaf s (fun _ h => by simp [Src.NatMap.contains, Src.NatMap.get?] at h) x hx

theorem nonNatSwitchAlts_mem (K : Lam.Known) {alts : List Fir.Alt} {s : Src.NatSet}
    {a : Fir.Alt} (ha : a ∈ alts) {x : Nat}
    (hx : (Raw.nonNatSwitchVars K a.body .leaf).contains x = true) :
    (Raw.nonNatSwitchAlts K alts s).contains x = true := by
  induction alts generalizing s with
  | nil => cases ha
  | cons hd tl ih =>
    cases hd with
    | mk _ b =>
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact nonNatSwitchAlts_mono K tl _ x (nonNatSwitchVars_of_leaf K b s x hx)
      · exact ih hmem

/-- Consumed cursor for `ArrayNative.consume` over `arrRawTablesOf` (`LowerRaw`). -/
def ArrConsumedCursor (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop :=
  ∃ rest, source.rest.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) = .ok rest ∧
    CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs) lp { source with rest } target

theorem ArrConsumedCursor.withEnvs {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    ArrConsumedCursor F P pairs lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } uniqSets := by
  obtain ⟨rest, lowering, position⟩ := cursor
  exact ⟨rest, lowering, position.withEnvs sourceEnv targetEnv destinations⟩

theorem ArrConsumedCursor.next {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (cursor : ArrConsumedCursor F P pairs lp source target uniqSets)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail) :
    ∃ actual rest,
      ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets = .ok actual ∧
      tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) = .ok rest ∧
      CursorRaw (arrRawTablesOf F P pairs) (consumed P pairs) lp
        { source with rest := actual :: rest } target := by
  obtain ⟨rest, lowering, position⟩ := cursor
  rw [head, List.mapM_cons] at lowering
  cases hc : ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instruction uniqSets with
  | error _ => simp [hc, bind, Except.bind] at lowering
  | ok actual =>
    cases ht : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (arrLayoutOf F) source.fn instr uniqSets) with
    | error _ => simp [hc, ht, bind, Except.bind] at lowering
    | ok remaining =>
      simp only [hc, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at lowering
      subst rest
      exact ⟨actual, remaining, rfl, rfl, position⟩

theorem ArrConsumedCursor.head {config : Rt.Config} {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (consuming : ArrayNative.consumeAll P (arrLayoutOf F) uniqSets = .ok pairs)
    (lowered : Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs)
    (main : Nat) {f i : Nat} (range : f < P.base.size)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? f = some fd)
    (blockLookup : fd.blocks[i]? = some block) (sourceEnv : Own.Env) (targetEnv : Lir.Env)
    (ll : ListLayout := {}) :
    ∃ offset, ArrConsumedCursor F P pairs
      (arrSourceStage P (arrRawSource config F P pairs) main ll)
      { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } uniqSets := by
  obtain ⟨original, consumedFd, starts, originalLookup, receipt, consumedLookup, targetLookup, layout, hung⟩ :=
    arrSource_raw_layout consuming lowered main range ll
  rw [lookup] at originalLookup; cases originalLookup
  obtain ⟨body, consumedBody, targetBlock⟩ := (arrConsume_function_parts receipt).2.2.2.2.2 blockLookup
  obtain ⟨offset, _, _, _, ⟨eoff, start, _, rfl | ⟨rfl, _, _, hlg⟩⟩, _⟩ := layout.chunk targetBlock
  · exact ⟨offset, body, consumedBody,
      CursorRaw.head consumedLookup targetLookup layout targetBlock start
        (fun hi => by subst hi; exact hung.2 consumedFd _ targetBlock) sourceEnv targetEnv⟩
  · exact False.elim (hung.2 consumedFd _ targetBlock hlg)

/-- Concrete frame invariant on the certified RC array route (with width-indexed raw scalars). -/
structure ArrFrameState (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (addresses : AddressMap) (heapSize bound : Nat) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : ArrConsumedCursor F P pairs lp source target uniqSets
  words : FusedWords addresses
    (RawW.OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
    bound source.env target.env
  raws : RawW.RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env target.env
  bounded : Own.Plain.EnvBounded heapSize source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function)
    source.env

theorem ArrFrameState.placeFresh {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {addresses : AddressMap} {oldSize newSize bound : Nat} {function : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets}
    (before : ArrFrameState F P pairs lp addresses oldSize bound function source target uniqSets)
    (growth : oldSize ≤ newSize) (address : Lir.Word) :
    ArrFrameState F P pairs lp (placeAddr addresses oldSize address) newSize bound function source target uniqSets :=
  ⟨before.lookup, before.cursor,
    before.words.placeFresh before.bounded address,
    before.raws,
    before.bounded.mono growth, before.compatible⟩

/-- Unified heap invariant shared across activations and callers on the certified RC array route. -/
structure ArrHeapState (P : Program) (pairs : List (Nat × Cfg.Fun))
    (H : Own.Heap nc) (addresses : AddressMap) (mem : X86.Memory)
    (external : Nat → Nat) (roots : List Own.RVal)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) : Prop where
  ready : UnifiedAllocatorReady H addresses mem (Own.Rc.holdRoots external roots)
    context base bump limit slots lists
  ordered : Own.Rc.HeapOk H
  compatible : ArrHeapCtorOk (arrTablesOf P pairs) H
  extent : limit.toNat - base.toNat ≤ regionBytes

/-- `fs` is a branch-narrowing refinement of `fs0` (via zero or more `FunShapes.refineVar` steps):
same `ret` and `joins`, and every variable either has its original shape or a tighter `.natLt k`. -/
structure FsRefines (fs fs0 : Fir.Shape.FunShapes) : Prop where
  retEq : fs.ret = fs0.ret
  joinsEq : fs.joins = fs0.joins
  varEqOrNatLt : ∀ z, fs.var z = fs0.var z ∨
    ∃ k, fs.var z = .natLt k ∧ (Shape.Shape.natLt k).le (fs0.var z) = true

theorem FsRefines.refl (fs : Fir.Shape.FunShapes) : FsRefines fs fs :=
  ⟨rfl, rfl, fun _ => .inl rfl⟩

theorem FsRefines.var_le {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (z : Fir.Var) :
    (fs.var z).le (fs0.var z) = true := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle⟩
  · rw [heq]; exact Shape.Shape.le_refl _
  · rw [hk]; exact hle

theorem FsRefines.join_eq {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (j : Fir.JoinId) :
    fs.join j = fs0.join j := by
  simp only [Fir.Shape.FunShapes.join, h.joinsEq]

theorem FsRefines.refineVar {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (x : Fir.Var) (bound : Nat) : FsRefines (fs.refineVar x bound) fs0 where
  retEq := (Fir.Proof.Shape.refineVar_ret fs x bound).trans h.retEq
  joinsEq := (Fir.Proof.Shape.refineVar_joins fs x bound).trans h.joinsEq
  varEqOrNatLt := fun z => by
    by_cases hzx : z = x
    · subst hzx
      unfold Fir.Shape.FunShapes.refineVar
      dsimp only
      split
      · rename_i hcond
        rw [Bool.and_eq_true] at hcond
        right
        refine ⟨bound, by simp [Fir.Shape.FunShapes.var, Src.NatMap.getD, Src.NatMap.get?_insert], ?_⟩
        rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle0⟩
        · rw [← heq]; exact hcond.1
        · rw [hk] at hcond
          cases hσ : fs0.var z <;> rw [hσ] at hle0 <;> simp [Shape.Shape.le] at hle0 hcond ⊢ <;> omega
      · exact h.varEqOrNatLt z
    · rw [Fir.Proof.Shape.refineVar_var_ne fs bound hzx]
      exact h.varEqOrNatLt z

theorem FsRefines.var_eq_of_not_natLt {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (z : Fir.Var) (hnot : ∀ k, fs.var z ≠ .natLt k) : fs.var z = fs0.var z := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, _⟩
  · exact heq
  · exact absurd hk (hnot k)

theorem FsRefines.argShape_eq_or_natLt {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0)
    (a : Fir.Arg) :
    Fir.Shape.argShape fs a = Fir.Shape.argShape fs0 a ∨
      ∃ k, Fir.Shape.argShape fs a = .natLt k ∧
        (Shape.Shape.natLt k).le (Fir.Shape.argShape fs0 a) = true := by
  cases a with
  | var z => exact h.varEqOrNatLt z
  | lit l => cases l <;> exact .inl rfl
  | erased => exact .inl rfl

theorem FsRefines.valRepOk_iff {α : Type} {cert : Fir.Shape.ShapeCert} {rep : RawW.RepModel α}
    {fs fs0 : Fir.Shape.FunShapes} (h : FsRefines fs fs0) (z : Fir.Var) (v : α) :
    RawW.ValRepOk cert rep (fs.var z) v ↔ RawW.ValRepOk cert rep (fs0.var z) v := by
  rcases h.varEqOrNatLt z with heq | ⟨k, hk, hle⟩
  · rw [heq]
  · rw [hk]
    cases hσ : fs0.var z with
    | any => exact ⟨fun hv => by cases hv with | natLt hb => exact .any hb,
        fun hv => by cases hv with | any hb => exact .natLt hb⟩
    | nat => exact ⟨fun hv => by cases hv with | natLt hb => exact .nat hb,
        fun hv => by cases hv with | nat hb => exact .natLt hb⟩
    | natLt _ => exact ⟨fun hv => by cases hv with | natLt hb => exact .natLt hb,
        fun hv => by cases hv with | natLt hb => exact .natLt hb⟩
    | word _ => exact ⟨fun hv => by cases hv with | natLt hb => exact .word hb,
        fun hv => by cases hv with | word hb => exact .natLt hb⟩
    | _ => rw [hσ] at hle; simp [Shape.Shape.le] at hle

/-- Active `CodeOk` invariant for an activation: either ordinary `CodeOk` under `fs`, or the
post-comparison intermediate state of `CodeOk.caseNatBound` right before `.case b alts d`
(preserved across any `.inc`/`.dec` instructions inserted between the comparison and the case). -/
def ArrCodeOk (F : Fir.Program) (fs : Fir.Shape.FunShapes) (sourceEnv : Fir.Env)
    (code : Fir.Code) : Prop :=
  Fir.Shape.CodeOk F (arrLayoutOf F).cert fs code ∨
    ∃ (b : Fir.Var) (fact : Fir.Shape.NatBoundFact) (alts : List Fir.Alt)
      (d : Option Fir.Code) (rv : Fir.Val),
      code = .case b alts d ∧
      sourceEnv.get? b = some rv ∧
      (∀ key flds, rv.asCtor F.known = some (key, flds) →
        fact.matchesKey F.known key = true →
        ∃ n, sourceEnv.get? fact.var = some (.lit (.nat n)) ∧ n < fact.bound) ∧
      Fir.Shape.AltsOkBound F (arrLayoutOf F).cert fs fact alts ∧
      Fir.Shape.OptOk F (arrLayoutOf F).cert fs d

theorem ArrCodeOk.of_nonCase {F : Fir.Program} {fs : Fir.Shape.FunShapes} {sourceEnv : Fir.Env}
    {c : Fir.Code} (h : ArrCodeOk F fs sourceEnv c) (hne : ∀ b alts d, c ≠ .case b alts d) :
    Fir.Shape.CodeOk F (arrLayoutOf F).cert fs c := by
  rcases h with hco | ⟨b, _, alts, d, _, heq, _⟩
  · exact hco
  · exact absurd heq (hne b alts d)

theorem ArrCodeOk.step_prim {F : Fir.Program} {fs : Fir.Shape.FunShapes} {sourceEnv : Fir.Env}
    {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg} {k : Fir.Code} {rv : Fir.Val}
    (h : ArrCodeOk F fs sourceEnv (.bind x (.prim op args) k))
    (heval : Fir.evalRhs F sourceEnv (.prim op args) = .ok rv) :
    Fir.Shape.RhsOk F (arrLayoutOf F).cert fs (.prim op args) (fs.var x) ∧
      ArrCodeOk F fs (sourceEnv.insert x rv) k := by
  have hco := h.of_nonCase (fun _ _ _ heq => by cases heq)
  cases hco with
  | bind hrhsOk hkOk => exact ⟨hrhsOk, .inl hkOk⟩
  | caseNatBound hfact hne hboolNe hrhsOk haltsB hd =>
    rename_i fact alts d
    refine ⟨hrhsOk, .inr ⟨x, fact, alts, d, rv, rfl,
      by rw [Src.NatMap.get?_insert_self], ?_, haltsB, hd⟩⟩
    intro key flds hasc hmatch
    obtain ⟨n, hget, hltN⟩ := Fir.Proof.Shape.natBound_sound hfact hboolNe heval hasc hmatch
    exact ⟨n, by rw [Src.NatMap.get?_insert, ite_eq_right hne]; exact hget, hltN⟩

/-- Certified shape & static array-representation invariant for an activation on the array route. -/
structure ArrShapeState (F : Fir.Program) (H : Own.Heap nc) (addresses : AddressMap)
    (memory : X86.Memory) (f : Nat) (Γ : Ctx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (sourceJoins : List Fir.JEntry) (ownedJoins : List Own.Plain.JEntry)
    (code : Own.Plain.Code) : Prop where
  codeOk : ∃ fs : Fir.Shape.FunShapes,
    FsRefines fs ((arrLayoutOf F).cert.fn f) ∧
    ArrCodeOk F fs sourceEnv (Own.Plain.eraseCode code) ∧
    Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fs sourceEnv
  codeFlows : Fir.ShapeInfer.codeFlowsData F (arrLayoutOf F).cert
    (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert) ((arrLayoutOf F).cert.fn f)
    (Own.Plain.eraseCode code) = true
  arrCode : Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f)
    (Own.Plain.eraseCode code) = true
  noSwitchRaw : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode code) .leaf).contains x = true →
    (arrLayoutOf F).varWidth f x = none
  envOk : Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc
    ((arrLayoutOf F).cert.fn f) sourceEnv
  envRepOk : ∀ x v, Γ.avail x = true → ownedEnv.get? x = some v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v
  immEnvRepOk : ∀ x v, ownedEnv.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v
  joinsOk : ∀ je ∈ sourceJoins,
    ∃ fsJ : Fir.Shape.FunShapes,
      FsRefines fsJ ((arrLayoutOf F).cert.fn f) ∧
      Fir.Shape.ParamsOk fsJ je.params (fsJ.join je.id) ∧
      Fir.Shape.CodeOk F (arrLayoutOf F).cert fsJ je.body ∧
      Fir.ShapeInfer.codeFlowsData F (arrLayoutOf F).cert
        (Fir.ShapeInfer.allBoxedTable (arrLayoutOf F).cert) ((arrLayoutOf F).cert.fn f) je.body = true ∧
      Raw.arrCodeConsistent F (arrLayoutOf F).cert ((arrLayoutOf F).cert.fn f) je.body = true ∧
      (∀ x, (Raw.nonNatSwitchVars F.known je.body .leaf).contains x = true →
        (arrLayoutOf F).varWidth f x = none) ∧
      Fir.Shape.EnvOk (arrLayoutOf F).cert Fir.Shape.arrEnc fsJ je.env
  joinsImmRepOk : ∀ je ∈ ownedJoins, ∀ x v, je.env.get? x = some v → Own.Plain.ImmVal v →
    RawW.ValRepOk (arrLayoutOf F).cert (arrRepModel H addresses memory)
      (((arrLayoutOf F).cert.fn f).var x) v

theorem ArrShapeState.preserve {F : Fir.Program} {H H' : Own.Heap nc}
    {addresses addresses' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f : Nat} {Γ Γ' : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code}
    (before : ArrShapeState F H addresses mem f Γ sourceEnv ownedEnv sourceJoins ownedJoins code)
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hak : ArrKindsPreserved H H' addresses addresses' mem mem')
    (hlb : LiveBack H H')
    (hbnd : Own.Plain.EnvBounded H.size ownedEnv)
    (havailSub : ∀ x, Γ'.avail x = true → Γ.avail x = true)
    (hden' : ∀ x v, Γ'.avail x = true → ownedEnv.get? x = some v → ∃ w, Own.Proof.Den H' v w) :
    ArrShapeState F H' addresses' mem' f Γ' sourceEnv ownedEnv sourceJoins ownedJoins code where
  codeOk := before.codeOk
  codeFlows := before.codeFlows
  arrCode := before.arrCode
  noSwitchRaw := before.noSwitchRaw
  envOk := before.envOk
  envRepOk := fun x v ha hx =>
    ValRepOk_preserve hready hHok hak hlb.2
      (before.envRepOk x v (havailSub x ha) hx) (hden' x v ha hx) (hbnd x v hx)
  immEnvRepOk := fun x v hx himm => ValRepOk_imm_irrel himm (before.immEnvRepOk x v hx himm)
  joinsOk := before.joinsOk
  joinsImmRepOk := fun je hje x v hx himm =>
    ValRepOk_imm_irrel himm (before.joinsImmRepOk je hje x v hx himm)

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

/-- Every live cell stored in an active reset slot is a constructor cell (never an array cell). -/
def SlotsNonArr {nc : Bool} (H : Own.Heap nc) (Γ : Ctx) (rslots : Src.NatMap Own.RVal) : Prop :=
  ∀ s l r m b, Γ.rset.contains s = true → rslots.get? s = some (.loc l) →
    H.cell? l = some (.live r m b) → b.ctor.key ≠ .arr

theorem SlotsNonArr.empty {nc : Bool} {H : Own.Heap nc} {Γ : Ctx} :
    SlotsNonArr H Γ .leaf := fun _ _ _ _ _ _ hr => by simp [Src.NatMap.get?] at hr

theorem SlotsNonArr.of_rset_sub {nc : Bool} {H : Own.Heap nc} {Γ Γ' : Ctx}
    {rslots : Src.NatMap Own.RVal} (h : SlotsNonArr H Γ rslots)
    (hr : ∀ s, Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H Γ' rslots := fun s l r m b hs => h s l r m b (hr s hs)

theorem SlotsNonArr.of_liveBack_owned {nc : Bool} {functions : Own.Plain.Signatures}
    {H H' : Own.Heap nc} {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal} {lex : Own.Plain.Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (h : SlotsNonArr H Γ rslots)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hlb : LiveBack H H')
    (hr : ∀ s, Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H' Γ' rslots := by
  intro s l r m b hs hrs hcl
  have hs0 := hr s hs
  cases hg : Γ.rset.get? s with
  | none => simp [Src.NatMap.contains, hg] at hs0
  | some p =>
    obtain ⟨sv, hsv, hcase⟩ := st.rsetOk s p.1 p.2 hg
    rw [hrs] at hsv; cases hsv
    rcases hcase with ⟨hEq, _⟩ | ⟨l', b', hEq, hcl0, _⟩
    · cases hEq
    · cases hEq
      have hlt : l < H.size := Own.Proof.cell?_some hcl0
      obtain ⟨r0, hcl1⟩ := hlb.2 l r m b hlt hcl
      exact h s l r0 m b hs0 hrs hcl1

theorem SlotsNonArr.of_erase {nc : Bool} {functions : Own.Plain.Signatures}
    {H H' : Own.Heap nc} {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal} {lex : Own.Plain.Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun} {s0 : Nat}
    (h : SlotsNonArr H Γ rslots)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hlb : LiveBack H H')
    (hr : ∀ s, s ≠ s0 → Γ'.rset.contains s = true → Γ.rset.contains s = true) :
    SlotsNonArr H' Γ' (rslots.erase s0) := by
  intro s l r m b hs hrs hcl
  by_cases hss : s = s0
  · subst hss; simp [Src.NatMap.get?_erase] at hrs
  · rw [Src.NatMap.get?_erase, ite_eq_right hss] at hrs
    have hs0 := hr s hss hs
    cases hg : Γ.rset.get? s with
    | none => simp [Src.NatMap.contains, hg] at hs0
    | some p =>
      obtain ⟨sv, hsv, hcase⟩ := st.rsetOk s p.1 p.2 hg
      rw [hrs] at hsv; cases hsv
      rcases hcase with ⟨hEq, _⟩ | ⟨l', b', hEq, hcl0, _⟩
      · cases hEq
      · cases hEq
        obtain ⟨r0, hcl1⟩ := hlb.2 l r m b (Own.Proof.cell?_some hcl0) hcl
        exact h s l r0 m b hs0 hrs hcl1

private theorem rset_takeConsumed {Γ Γ' : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg}
    (ht : Own.Plain.takeConsumed Γ modes args = .ok Γ') : Γ'.rset = Γ.rset := by
  induction modes generalizing Γ args with
  | nil =>
    cases args <;> (simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl)
  | cons m ms ih =>
    cases args with
    | nil =>
      simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl
    | cons a as =>
      cases m with
      | consume =>
        cases a with
        | var x =>
          simp only [Own.Plain.takeConsumed, bind, Except.bind] at ht
          cases h1 : Γ.take x with
          | error _ => simp [h1] at ht
          | ok Γ₁ =>
            rw [h1] at ht
            exact (ih ht).trans (Own.Plain.Ctx.take_weaker h1).rset
        | lit _ | erased => exact ih ht
      | read | imm => exact ih ht

private theorem rset_markImm {Γ : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg} :
    (Own.Plain.markImm Γ modes args).rset = Γ.rset := by
  induction modes generalizing Γ args with
  | nil => cases args <;> rfl
  | cons m ms ih =>
    cases args with
    | nil => cases m <;> rfl
    | cons a as =>
      cases m with
      | imm =>
        cases a with
        | var y => exact ih
        | lit _ | erased => exact ih
      | consume | read => exact ih

theorem rset_primStep {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var} {args : List Fir.Arg}
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.primStep at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  cases hn : Γ.needArgs args with
  | error _ => simp [hn] at hp
  | ok _ =>
    simp only [hn] at hp
    cases ht : Own.Plain.takeConsumed Γ sig.args args with
    | error _ => simp [ht] at hp
    | ok Γ₁ =>
      simp only [ht] at hp
      cases hc : Own.Plain.checkRead Γ₁ sig.args args with
      | error _ => simp [hc] at hp
      | ok _ =>
        simp only [hc] at hp
        have hr1 : Γ₁.rset = Γ.rset := rset_takeConsumed ht
        have hr2 : (Own.Plain.markImm Γ₁ sig.args args).rset = Γ₁.rset := rset_markImm
        have hr3 : (if sig.release then (Own.Plain.markImm Γ₁ sig.args args).release
            else Own.Plain.markImm Γ₁ sig.args args).rset = Γ.rset := by
          split <;> simp [Ctx.release, hr2, hr1]
        cases hres : sig.result with
        | imm => rw [hres] at hp; cases hp; exact hr3
        | fresh u => cases u <;> (rw [hres] at hp; cases hp; exact hr3)
        | borrowed _ => rw [hres] at hp; cases hp; exact hr3

private theorem rset_clearBorrowedUniq {Γ : Ctx} {bs : List Bool} {args : List Fir.Arg} :
    (Γ.clearBorrowedUniq bs args).rset = Γ.rset := by
  induction bs generalizing Γ args with
  | nil => cases args <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
  | cons b bs ih =>
    cases args with
    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
    | cons a as =>
      cases b with
      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih
      | true =>
        cases a with
        | var y =>
          simp only [Own.Plain.Ctx.clearBorrowedUniq]
          split
          · exact ih
          · exact ih
        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih

theorem rset_bindStep {Γ Γ' : Ctx} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {nc : Bool} (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    Γ'.rset = Γ.rset := by
  cases r with
  | prim op args => exact rset_primStep hb
  | arg a =>
    cases a with
    | lit _ | erased => simp only [Own.Plain.bindStep, Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb; rfl
    | var y =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
      split at hb
      · simp only [Except.ok.injEq] at hb; subst hb; split <;> rfl
      · split at hb
        · simp only [Except.ok.injEq] at hb; subst hb; rfl
        · simp only [bind, Except.bind, pure, Except.pure] at hb
          cases ht : Γ.take y with
          | error _ => simp [ht] at hb
          | ok Γ₁ =>
            simp only [ht, Except.ok.injEq] at hb; subst hb
            have hw := Own.Plain.Ctx.take_weaker ht
            split <;> exact hw.rset
  | ctor c args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
    split at hb
    · simp only [Except.ok.injEq] at hb; subst hb; split <;> rfl
    · simp only [bind, Except.bind, pure, Except.pure] at hb
      cases ht : Γ.takeArgs args with
      | error _ => simp [ht] at hb
      | ok Γ₁ =>
        simp only [ht, Except.ok.injEq] at hb; subst hb
        exact (Own.Plain.Ctx.takeArgs_weaker ht).rset
  | proj y key idx =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases hn : Γ.need y "projected" with
    | error _ => simp [hn] at hb
    | ok _ =>
      simp only [hn, Except.ok.injEq] at hb; subst hb
      split
      · rfl
      · split <;> rfl
  | call f args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases ht : Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args with
    | error _ => simp [ht] at hb
    | ok Γ₁ =>
      simp only [ht] at hb
      cases hc : Γ₁.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hc] at hb
      | ok _ =>
        simp only [hc, Except.ok.injEq] at hb; subst hb
        have hw := Own.Plain.Ctx.takeOwnedUniqueArgs_weaker ht
        have hr := rset_clearBorrowedUniq (Γ := Γ₁) (bs := borrows.getD f []) (args := args)
        split <;> exact hr.trans hw.rset

theorem rset_inc {Γ Γ' : Ctx} {x n : Nat} (hinc : Γ.inc x n = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.inc at hinc
  split at hinc
  · cases hinc
  · split at hinc
    · cases hinc; rfl
    · split at hinc
      · cases hinc; rfl
      · split at hinc
        · cases hinc; rfl
        · split at hinc
          · cases hinc; rfl
          · split at hinc <;> cases hinc

theorem rset_dec {Γ Γ' : Ctx} {x : Fir.Var} (hdec : Γ.dec x = .ok Γ') : Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.dec at hdec
  cases ht : Γ.take x with
  | error _ => simp [ht] at hdec
  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hdec; subst hdec; exact (Own.Plain.Ctx.take_weaker ht).rset

theorem rset_ensureUnique {Γ Γ' : Ctx} {dst src : Fir.Var} (heu : Γ.ensureUnique dst src = .ok Γ') :
    Γ'.rset = Γ.rset := by
  unfold Own.Plain.Ctx.ensureUnique at heu
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at heu
  split at heu
  · cases heu
  · split at heu
    · simp only [Except.ok.injEq] at heu; subst heu; split <;> rfl
    · cases ht : Γ.take src with
      | error _ => simp [ht] at heu
      | ok Γ₁ => simp only [ht, Except.ok.injEq] at heu; subst heu; exact (Own.Plain.Ctx.take_weaker ht).rset

private theorem projOf_takeConsumed {Γ Γ' : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg}
    (ht : Own.Plain.takeConsumed Γ modes args = .ok Γ') : Γ'.projOf = Γ.projOf := by
  induction modes generalizing Γ args with
  | nil =>
    cases args <;> (simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl)
  | cons m ms ih =>
    cases args with
    | nil =>
      simp only [Own.Plain.takeConsumed, Except.ok.injEq] at ht; subst ht; rfl
    | cons a as =>
      cases m with
      | consume =>
        cases a with
        | var x =>
          simp only [Own.Plain.takeConsumed, bind, Except.bind] at ht
          cases h1 : Γ.take x with
          | error _ => simp [h1] at ht
          | ok Γ₁ =>
            rw [h1] at ht
            exact (ih ht).trans (Own.Plain.Ctx.take_weaker h1).projOf
        | lit _ | erased => exact ih ht
      | read | imm => exact ih ht

private theorem projOf_markImm {Γ : Ctx} {modes : List Own.Plain.ArgUse} {args : List Fir.Arg} :
    (Own.Plain.markImm Γ modes args).projOf = Γ.projOf := by
  induction modes generalizing Γ args with
  | nil => cases args <;> rfl
  | cons m ms ih =>
    cases args with
    | nil => cases m <;> rfl
    | cons a as =>
      cases m with
      | imm =>
        cases a with
        | var y => exact ih
        | lit _ | erased => exact ih
      | consume | read => exact ih

theorem projOf_primStep {Γ Γ' : Ctx} {sig : Own.Plain.PrimSig} {x : Fir.Var} {args : List Fir.Arg}
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.primStep at hp
  simp only [bind, Except.bind, pure, Except.pure] at hp
  cases hn : Γ.needArgs args with
  | error _ => simp [hn] at hp
  | ok _ =>
    simp only [hn] at hp
    cases ht : Own.Plain.takeConsumed Γ sig.args args with
    | error _ => simp [ht] at hp
    | ok Γ₁ =>
      simp only [ht] at hp
      cases hc : Own.Plain.checkRead Γ₁ sig.args args with
      | error _ => simp [hc] at hp
      | ok _ =>
        simp only [hc] at hp
        have hr1 : Γ₁.projOf = Γ.projOf := projOf_takeConsumed ht
        have hr2 : (Own.Plain.markImm Γ₁ sig.args args).projOf = Γ₁.projOf := projOf_markImm
        have hr3 : (if sig.release then (Own.Plain.markImm Γ₁ sig.args args).release
            else Own.Plain.markImm Γ₁ sig.args args).projOf = Γ.projOf := by
          split <;> simp [Ctx.release, hr2, hr1]
        cases hres : sig.result with
        | imm => rw [hres] at hp; cases hp; exact hr3
        | fresh u => cases u <;> (rw [hres] at hp; cases hp; exact hr3)
        | borrowed _ => rw [hres] at hp; cases hp; exact hr3

theorem projOf_clearBorrowedUniq {Γ : Ctx} {bs : List Bool} {args : List Fir.Arg} :
    (Γ.clearBorrowedUniq bs args).projOf = Γ.projOf := by
  induction bs generalizing Γ args with
  | nil => cases args <;> simp only [Own.Plain.Ctx.clearBorrowedUniq]
  | cons b bs ih =>
    cases args with
    | nil => simp only [Own.Plain.Ctx.clearBorrowedUniq]
    | cons a as =>
      cases b with
      | false => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih
      | true =>
        cases a with
        | var y =>
          simp only [Own.Plain.Ctx.clearBorrowedUniq]
          split
          · exact ih
          · exact ih
        | lit _ | erased => simp only [Own.Plain.Ctx.clearBorrowedUniq]; exact ih

/-- A binding leaves `projOf` unchanged, except that a projection binding records its destination. -/
theorem projOf_bindStep {Γ Γ' : Ctx} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    {nc : Bool} (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    Γ'.projOf = Γ.projOf ∨
      ∃ y key idx, r = .proj y key idx ∧ Γ'.projOf = Γ.projOf.insert x (y, key, idx) := by
  cases r with
  | prim op args => exact .inl (projOf_primStep hb)
  | arg a =>
    cases a with
    | lit _ | erased =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx, Except.ok.injEq] at hb; subst hb; exact .inl rfl
    | var y =>
      simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
      split at hb
      · simp only [Except.ok.injEq] at hb; subst hb; exact .inl (by split <;> rfl)
      · split at hb
        · simp only [Except.ok.injEq] at hb; subst hb; exact .inl rfl
        · simp only [bind, Except.bind, pure, Except.pure] at hb
          cases ht : Γ.take y with
          | error _ => simp [ht] at hb
          | ok Γ₁ =>
            simp only [ht, Except.ok.injEq] at hb; subst hb
            have hw := Own.Plain.Ctx.take_weaker ht
            exact .inl (by split <;> exact hw.projOf)
  | ctor c args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx] at hb
    split at hb
    · simp only [Except.ok.injEq] at hb; subst hb; exact .inl (by split <;> rfl)
    · simp only [bind, Except.bind, pure, Except.pure] at hb
      cases ht : Γ.takeArgs args with
      | error _ => simp [ht] at hb
      | ok Γ₁ =>
        simp only [ht, Except.ok.injEq] at hb; subst hb
        exact .inl (Own.Plain.Ctx.takeArgs_weaker ht).projOf
  | proj y key idx =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases hn : Γ.need y "projected" with
    | error _ => simp [hn] at hb
    | ok _ =>
      simp only [hn, Except.ok.injEq] at hb; subst hb
      refine .inr ⟨y, key, idx, rfl, ?_⟩
      split
      · rfl
      · split <;> rfl
  | call f args =>
    simp only [Own.Plain.bindStep, Own.Plain.bindCtx, bind, Except.bind, pure, Except.pure] at hb
    cases ht : Γ.takeOwnedUniqueArgs (borrows.getD f []) (uniqs.getD f ([], false)).1 args with
    | error _ => simp [ht] at hb
    | ok Γ₁ =>
      simp only [ht] at hb
      cases hc : Γ₁.checkCallBorrowed (borrows.getD f []) args with
      | error _ => simp [hc] at hb
      | ok _ =>
        simp only [hc, Except.ok.injEq] at hb; subst hb
        have hw := Own.Plain.Ctx.takeOwnedUniqueArgs_weaker ht
        have hr := projOf_clearBorrowedUniq (Γ := Γ₁) (bs := borrows.getD f []) (args := args)
        exact .inl (by split <;> exact hr.trans hw.projOf)

theorem projOf_inc {Γ Γ' : Ctx} {x n : Nat} (hinc : Γ.inc x n = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.inc at hinc
  split at hinc
  · cases hinc
  · split at hinc
    · cases hinc; rfl
    · split at hinc
      · cases hinc; rfl
      · split at hinc
        · cases hinc; rfl
        · split at hinc
          · cases hinc; rfl
          · split at hinc <;> cases hinc

theorem projOf_dec {Γ Γ' : Ctx} {x : Fir.Var} (hdec : Γ.dec x = .ok Γ') : Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.dec at hdec
  cases ht : Γ.take x with
  | error _ => simp [ht] at hdec
  | ok Γ₁ => simp only [ht, Except.ok.injEq] at hdec; subst hdec; exact (Own.Plain.Ctx.take_weaker ht).projOf

theorem projOf_ensureUnique {Γ Γ' : Ctx} {dst src : Fir.Var} (heu : Γ.ensureUnique dst src = .ok Γ') :
    Γ'.projOf = Γ.projOf := by
  unfold Own.Plain.Ctx.ensureUnique at heu
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at heu
  split at heu
  · cases heu
  · split at heu
    · simp only [Except.ok.injEq] at heu; subst heu; split <;> rfl
    · cases ht : Γ.take src with
      | error _ => simp [ht] at heu
      | ok Γ₁ => simp only [ht, Except.ok.injEq] at heu; subst heu; exact (Own.Plain.Ctx.take_weaker ht).projOf

/-- No variable recorded as a constructor field projection is in the replayed `@unique` set `U`.
`ArrayUniq` inserts only binding destinations, which are fresh, and erases the destination of a
projection. Used to keep `ArrayUniq.UOk` across `Ctx.promoteResetFields`, which drops the
uniqueness of a projected field that it does not promote. -/
def ProjNotIn (Γ : Ctx) (U : Src.NatSet) : Prop :=
  ∀ z, Γ.projOf.get? z ≠ none → U.contains z = false

theorem ProjNotIn.of_sub {Γ Γ' : Ctx} {U U' : Src.NatSet} (h : ProjNotIn Γ U)
    (hproj : Γ'.projOf = Γ.projOf) (hU : ∀ z, U'.contains z = true → U.contains z = true) :
    ProjNotIn Γ' U' := by
  intro z hp
  rw [hproj] at hp
  cases hc : U'.contains z with
  | false => rfl
  | true => have h1 := hU z hc; rw [h z hp] at h1; cases h1

/-- The set may also gain one variable that is not a projection. -/
theorem ProjNotIn.of_insert {Γ Γ' : Ctx} {U U' : Src.NatSet} {x : Fir.Var} (h : ProjNotIn Γ U)
    (hproj : Γ'.projOf = Γ.projOf) (hx : Γ.projOf.get? x = none)
    (hU : ∀ z, U'.contains z = true → U.contains z = true ∨ z = x) :
    ProjNotIn Γ' U' := by
  intro z hp
  rw [hproj] at hp
  cases hc : U'.contains z with
  | false => rfl
  | true =>
    rcases hU z hc with h1 | rfl
    · rw [h z hp] at h1; cases h1
    · exact absurd hx hp

theorem ProjNotIn.erase_sub {U : Src.NatSet} {y z : Fir.Var} (h : (U.erase y).contains z = true) :
    U.contains z = true :=
  ((Own.Plain.Ctx.contains_erase_iff _ _ _).1 h).2

theorem ProjNotIn.eraseArgs_sub {U : Src.NatSet} {args : List Fir.Arg} {z : Fir.Var}
    (h : (ArrayUniq.eraseArgs U args).contains z = true) : U.contains z = true := by
  induction args generalizing U with
  | nil => exact h
  | cons a as ih =>
    cases a with
    | var y => exact ProjNotIn.erase_sub (ih h)
    | lit _ | erased => exact ih h

theorem ProjNotIn.eraseConsumed_sub {U : Src.NatSet} {us : List Own.Plain.ArgUse}
    {args : List Fir.Arg} {z : Fir.Var}
    (h : (ArrayUniq.eraseConsumed U us args).contains z = true) : U.contains z = true := by
  induction us generalizing U args with
  | nil => cases args <;> exact h
  | cons u us ih =>
    cases args with
    | nil => simp only [ArrayUniq.eraseConsumed] at h; exact h
    | cons a as =>
      cases u with
      | consume =>
        cases a with
        | var y => exact ProjNotIn.erase_sub (ih h)
        | lit _ | erased => exact ih h
      | read | imm => exact ih h

theorem ProjNotIn.insert_sub {U : Src.NatSet} {x z : Fir.Var}
    (h : (Src.NatSet.insert U x).contains z = true) : U.contains z = true ∨ z = x :=
  ((Own.Plain.Ctx.contains_insert_iff _ _ _).1 h).symm

theorem ProjNotIn.stepUniqBind_sub {U : Src.NatSet} {x : Fir.Var} {r : Fir.Rhs}
    {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo} {z : Fir.Var}
    (h : (ArrayUniq.stepUniqBind U x r uniqs ctors).contains z = true) : U.contains z = true ∨ z = x := by
  cases r with
  | arg a =>
    cases a with
    | var y =>
      simp only [ArrayUniq.stepUniqBind] at h
      split at h
      · rcases ProjNotIn.insert_sub h with h1 | h1
        · exact .inl (ProjNotIn.erase_sub h1)
        · exact .inr h1
      · exact .inl (ProjNotIn.erase_sub h)
    | lit _ | erased => simp only [ArrayUniq.stepUniqBind] at h; exact ProjNotIn.insert_sub h
  | ctor c args =>
    simp only [ArrayUniq.stepUniqBind] at h
    rcases ProjNotIn.insert_sub h with h1 | h1
    · exact .inl (ProjNotIn.eraseArgs_sub h1)
    · exact .inr h1
  | call f args =>
    simp only [ArrayUniq.stepUniqBind] at h
    split at h
    · rcases ProjNotIn.insert_sub h with h1 | h1
      · exact .inl (ProjNotIn.eraseArgs_sub h1)
      · exact .inr h1
    · exact .inl (ProjNotIn.eraseArgs_sub (ProjNotIn.erase_sub h))
  | proj y key idx => simp only [ArrayUniq.stepUniqBind] at h; exact .inl (ProjNotIn.erase_sub h)
  | prim op args =>
    simp only [ArrayUniq.stepUniqBind] at h
    split at h <;>
      first
      | exact .inl (ProjNotIn.eraseConsumed_sub (ProjNotIn.erase_sub h))
      | exact (ProjNotIn.insert_sub h).imp_left ProjNotIn.eraseConsumed_sub

theorem ProjNotIn.of_bindStep {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} {r : Fir.Rhs}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ctors ctors' : List Lam.CtorInfo}
    {nc : Bool} (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? x = none)
    (hb : Own.Plain.bindStep Γ x r borrows uniqs ctors nc = .ok Γ') :
    ProjNotIn Γ' (ArrayUniq.stepUniqBind U x r uniqs ctors') := by
  rcases projOf_bindStep hb with hp | ⟨y, key, idx, rfl, hp⟩
  · exact h.of_insert hp hfresh (fun z hz => ProjNotIn.stepUniqBind_sub hz)
  · intro z hz
    simp only [ArrayUniq.stepUniqBind]
    by_cases hzx : z = x
    · subst hzx
      cases hc : (U.erase z).contains z with
      | false => rfl
      | true => exact absurd ((Own.Plain.Ctx.contains_erase_iff _ _ _).1 hc).1 (fun h => h rfl)
    · rw [hp, Src.NatMap.get?_insert_ne _ _ hzx] at hz
      cases hc : (U.erase x).contains z with
      | false => rfl
      | true => have h1 := ProjNotIn.erase_sub hc; rw [h z hz] at h1; cases h1

theorem ProjNotIn.of_primStep {Γ Γ' : Ctx} {U : Src.NatSet} {sig : Own.Plain.PrimSig} {x : Fir.Var}
    {op : Lam.Prim} {args : List Fir.Arg} {uniqs : Own.Plain.UniqSigs} {ctors : List Lam.CtorInfo}
    (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? x = none)
    (hp : Own.Plain.primStep Γ sig x args = .ok Γ') :
    ProjNotIn Γ' (ArrayUniq.stepUniqBind U x (.prim op args) uniqs ctors) :=
  h.of_insert (projOf_primStep hp) hfresh (fun _ hz => ProjNotIn.stepUniqBind_sub hz)

theorem ProjNotIn.of_inc {Γ Γ' : Ctx} {U : Src.NatSet} {x n : Nat} (h : ProjNotIn Γ U)
    (hinc : Γ.inc x n = .ok Γ') : ProjNotIn Γ' (U.erase x) :=
  h.of_sub (projOf_inc hinc) (fun _ hz => ProjNotIn.erase_sub hz)

theorem ProjNotIn.of_dec {Γ Γ' : Ctx} {U : Src.NatSet} {x : Fir.Var} (h : ProjNotIn Γ U)
    (hdec : Γ.dec x = .ok Γ') : ProjNotIn Γ' (U.erase x) :=
  h.of_sub (projOf_dec hdec) (fun _ hz => ProjNotIn.erase_sub hz)

theorem ProjNotIn.of_ensureUnique {Γ Γ' : Ctx} {U : Src.NatSet} {dst src : Fir.Var}
    (h : ProjNotIn Γ U) (hfresh : Γ.projOf.get? dst = none)
    (heu : Γ.ensureUnique dst src = .ok Γ') :
    ProjNotIn Γ' (Src.NatSet.insert (U.erase src) dst) :=
  h.of_insert (projOf_ensureUnique heu) hfresh (fun _ hz =>
    (ProjNotIn.insert_sub hz).imp_left ProjNotIn.erase_sub)

theorem ProjNotIn.entryWith (params : List Fir.Var) (bs us ds : List Bool) (U : Src.NatSet) :
    ProjNotIn (Ctx.entryWith params bs us ds) U := by
  intro z h; simp [Ctx.entryWith, Src.NatMap.get?] at h

theorem ProjNotIn.enterWith (Γ : Ctx) (captured params : List Fir.Var) (ju ds : List Bool)
    (U : Src.NatSet) : ProjNotIn (Γ.enterWith captured params ju ds) U := by
  intro z h; simp [Ctx.enterWith, Src.NatMap.get?] at h

theorem projOf_none_of_fresh {nc : Bool} {functions : Own.Plain.Signatures} {H : Own.Heap nc}
    {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx} {ρf : Fir.Env} {ρo : Own.Env}
    {owned : List Own.RVal} {lex : Own.Plain.Joins} {Δ : JCtx} {Jf : List Fir.JEntry}
    {Jo : List Own.Plain.JEntry} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {retUniq : Bool} {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {slots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv slots slotVals jUniqs strictCtor0 duns retDun jDuns)
    {x : Fir.Var} (hfresh : x ∉ live) :
    Γ.projOf.get? x = none ∧ Γ.isUniq x = false := by
  constructor
  · cases h : Γ.projOf.get? x with
    | none => rfl
    | some p => exact absurd (st.projOfKnown x p.1 p.2.1 p.2.2 h).1 hfresh
  · cases h : Γ.isUniq x with
    | false => rfl
    | true =>
      exfalso
      apply hfresh
      apply st.known x
      have h1 := (st.uniqOk x h).1
      cases him : Γ.isImm x with
      | true =>
        simp only [Ctx.isImm] at him
        simp [Ctx.known, him]
      | false =>
        have ht := (h1 him).1
        have ho : Γ.own.contains x = true := by
          simp only [Ctx.tokens, Src.NatMap.getD] at ht
          cases hg : Γ.own.get? x with
          | none => simp [hg] at ht
          | some _ => simp [Src.NatMap.contains, hg]
        simp [Ctx.known, ho]

/-- Combined source/native activation invariant for the certified RC array route. -/
structure ArrActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (lp : Lir.Program) (H : Own.Heap nc) (addresses : AddressMap) (memory : X86.Memory)
    (external : Nat → Nat)
    (live : List Fir.Var) (Γ : Ctx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf)
    (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (rslots : Src.NatMap Own.RVal := .leaf)
    (slotVals : List Own.RVal := [])
    (jUniqs : Own.Plain.JUniq := .leaf)
    (uniqSets : ArrayUniq.ProgramUniqSets := .leaf)
    (uniqVars : Src.NatSet := .leaf)
    (strictCtor0 : Bool := true)
    (duns : Own.Plain.DunSigs := .leaf) (retDun : Bool := false)
    (jDuns : Own.Plain.JDun := .leaf) : Prop where
  owned : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv roots
    lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
    jUniqs strictCtor0 duns retDun jDuns
  typed : checkCode Δ Γ code borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 nc
    duns retDun jDuns = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : ArrFrameState F P pairs lp addresses H.size bound function source target uniqSets
  shape : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv sourceJoins ownedJoins code
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  fused : ∀ block, function.blocks[source.blk]? = some block →
    Rt.Proof.FusedDone (arrTablesOf P pairs) function block source
  noToList : F.hasToList = false → (Own.Plain.eraseCode code).hasToList = false
  joinsNoToList : F.hasToList = false → ∀ je ∈ sourceJoins, je.body.hasToList = false
  uok : ArrayUniq.UOk Γ uniqVars
  uniqSetsOk : ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf) uniqVars code
  joinsUniqOk : ∀ je ∈ ownedJoins,
    ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  /-- Lane D: the release classification holds along the code (as `uniqSetsOk` for `set`). -/
  uniqDecsOk : DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
    uniqVars code
  /-- Lane D: and from the entry set of every saved join body. -/
  joinsDecsOk : ∀ je ∈ ownedJoins,
    DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  projNotIn : ProjNotIn Γ uniqVars
  slotsNonArr : SlotsNonArr H Γ rslots

theorem ArrActivation.lexical {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap nc} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {code : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : ArrActivation F P pairs lp H addresses memory external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins code bound function source target borrows uniqs retUniq priv
      rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns) :
    EnvSub ownedEnv source.env ∧
    FusedWords addresses
      (RawW.OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
      bound ownedEnv target.env ∧
    RawW.RawWordsW ((arrLayoutOf F).varWidth source.fn) ownedEnv target.env ∧
    Own.Plain.EnvBounded H.size ownedEnv ∧
    ArrFusedCtorOk (arrTablesOf P pairs) (Rt.Proof.Fused (arrTablesOf P pairs) function) ownedEnv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  exact ⟨sub, before.frame.words.restrict sub,
    ⟨fun hy hW => before.frame.raws.word (sub _ _ hy) hW⟩,
    fun x v hx => before.frame.bounded x v (sub x v hx),
    before.frame.compatible.restrict sub⟩

theorem ArrActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {lp : Lir.Program} {H : Own.Heap nc} {addresses : AddressMap} {memory : X86.Memory}
    {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : ArrActivation F P pairs lp H addresses memory external live Γ Δ sourceEnv ownedEnv roots
      lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns) :
    ArrActivation F P pairs lp H addresses memory external live Γ (Δ.insert j captured) sourceEnv
      ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals
      jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp_with before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | jp hpsOk hbodyOk hcontOk =>
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnswB : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode body) .leaf).contains x = true →
      (arrLayoutOf F).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_mono F.known (Own.Plain.eraseCode cont) _ x hx)
  have hnswC : ∀ x, (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode cont) .leaf).contains x = true →
      (arrLayoutOf F).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode cont) _ x hx)
  have hshape' : ArrShapeState F H addresses memory source.fn Γ sourceEnv ownedEnv
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont := {
    codeOk := ⟨fs, href, .inl hcontOk, henvFs⟩
    codeFlows := hflows.2
    arrCode := harrC.2
    noSwitchRaw := hnswC
    envOk := before.shape.envOk
    envRepOk := before.shape.envRepOk
    immEnvRepOk := before.shape.immEnvRepOk
    joinsOk := fun je hje => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact ⟨fs, href, hpsOk, hbodyOk, hflows.1, harrC.1, hnswB, henvFs⟩
      · exact before.shape.joinsOk je hmem
    joinsImmRepOk := fun je hje x v hx himm => by
      rcases List.mem_cons.mp hje with rfl | hmem
      · exact before.shape.immEnvRepOk x v hx himm
      · exact before.shape.joinsImmRepOk je hmem x v hx himm }
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, hshape', ?_, before.running, before.fused,
    fun hno => (code_hasToList_jp (before.noToList hno)).2, ?_,
    before.uok, before.uniqSetsOk.2, ?_, before.uniqDecsOk.jpCont, ?_, before.projNotIn,
    before.slotsNonArr⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro hno je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact (code_hasToList_jp (before.noToList hno)).1
    · exact before.joinsNoToList hno je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqSetsOk.1
    · exact before.joinsUniqOk je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqDecsOk.jpBody
    · exact before.joinsDecsOk je hmem

/-- Returned physical state for the certified RC array route.
Defaulted trailing parameters `retW := none`, `originMem := none`, `retShape := none` preserve
exact definitional compatibility with `UnifiedSound.lean`'s `arrReturned_observe` / `arrReturned_view`. -/
structure ArrReturned (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap nc) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes : Nat) (logical : Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (retW : Option Src.Width := none)
    (originMem : Option X86.Memory := none)
    (retShape : Option (Fir.Shape.ShapeCert × Shape.Shape) := none)
    (strictCtor0 : Bool := true) (retDun : Bool := false) where
  heap : Own.Heap nc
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
  represented : RawW.SlotValW addresses retW value word
  bounded : Own.Plain.Bounded heap.size value
  compatible : ArrValueCtorOk (arrTablesOf P pairs) value
  preserved : Own.Plain.ExternalPreserved origin heap external
  reachable : Own.Plain.ReachablePreserved origin heap external
  history : HeapHistory origin.size originAddresses heap.size addresses
  privPreserved : Own.Plain.PrivPreserved origin heap priv
  retNoPriv : ∀ k, priv k → value ≠ .loc k
  uniqRet : retUniq = true → Own.Plain.UniqVal ctors heap external [value] value strictCtor0
  dunRet : retDun = true → Own.Plain.DeepUniqVal ctors heap external [value] value strictCtor0
  liveBack : LiveBack origin heap
  arrKinds : match originMem with
    | none => True
    | some mem₀ => ArrKindsPreserved origin heap originAddresses addresses mem₀ memory
  retValOk : match retShape with
    | none => True
    | some (cert, σ) => Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical
  retRepOk : match retShape with
    | none => True
    | some (cert, σ) => RawW.ValRepOk cert (arrRepModel heap addresses memory) σ value

def ArrReturned.preheap {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (after : ArrReturned P pairs lp H₁ addresses₁ external context base limit regionBytes logical
      ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := {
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
  uniqRet := after.uniqRet
  dunRet := after.dunRet
  liveBack := hlb.trans after.liveBack
  arrKinds := by
    cases originMem₀ with
    | none => trivial
    | some m₀ =>
      obtain ⟨m₁, hm₁, hak01⟩ := hak
      subst hm₁
      exact arrKindsPreserved_trans hak01 after.arrKinds hlb after.liveBack
  retValOk := after.retValOk
  retRepOk := after.retRepOk }

def ArrReturned.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes : Nat} {logical : Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    {retW : Option Src.Width} {originMem originMem' : Option X86.Memory}
    {retShape retShape' : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 strictCtor0' : Bool} {retDun retDun' : Bool}
    (after : ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors retUniq priv retW originMem retShape strictCtor0 retDun)
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hpriv : ∀ l, priv' l → priv l)
    (hom : originMem' = none ∨ originMem' = originMem)
    (hrs : retShape' = none ∨ retShape' = retShape) :
    ArrReturned P pairs lp H₀ addresses₀ external context base limit regionBytes logical
      ctors' retUniq' priv' retW originMem' retShape' strictCtor0' retDun' := {
  heap := after.heap, addresses := after.addresses, memory := after.memory, bump := after.bump
  slots := after.slots, lists := after.lists, frame := after.frame, value := after.value
  word := after.word, den := after.den, balance := after.balance, state := after.state
  terminator := after.terminator, represented := after.represented, bounded := after.bounded
  compatible := after.compatible, preserved := after.preserved, reachable := after.reachable
  history := after.history
  privPreserved := after.privPreserved.mono hpriv
  retNoPriv := fun k hk => after.retNoPriv k (hpriv k hk)
  uniqRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hret hr; subst hc; subst hs; exact after.uniqRet hr1
  dunRet := fun hr => by
    obtain ⟨hr1, hc, hs⟩ := hretD hr; subst hc; subst hs; exact after.dunRet hr1
  liveBack := after.liveBack
  arrKinds := by
    rcases hom with rfl | rfl
    · trivial
    · exact after.arrKinds
  retValOk := by
    rcases hrs with rfl | rfl
    · trivial
    · exact after.retValOk
  retRepOk := by
    rcases hrs with rfl | rfl
    · trivial
    · exact after.retRepOk }

/-- Result relation for the physical whole-code induction on the certified RC array route. -/
def ArrResultAt (P : Program) (pairs : List (Nat × Cfg.Fun)) (lp : Lir.Program)
    (origin : Own.Heap nc) (originAddresses : AddressMap) (external : Nat → Nat)
    (context base limit : Lir.Word) (regionBytes clock : Nat)
    (initial : Lir.State) (callers : List Lir.Frame) (result : Sem.Result Fir.Val)
    (ctors : List Lam.CtorInfo := []) (retUniq : Bool := false)
    (priv : Nat → Prop := fun _ => False)
    (retW : Option Src.Width := none)
    (originMem : Option X86.Memory := none)
    (retShape : Option (Fir.Shape.ShapeCert × Shape.Shape) := none)
    (strictCtor0 : Bool := true) (retDun : Bool := false) : Prop :=
  match result with
  | .ok logical =>
      (∃ after : ArrReturned P pairs lp origin originAddresses external context base limit
          regionBytes logical ctors retUniq priv retW originMem retShape strictCtor0 retDun,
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
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (failed : Sem.Fails (Lir.semStep lp) initial) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors retUniq priv retW originMem retShape strictCtor0 retDun := by
  cases result with
  | ok _ | trap => exact .inr failed
  | timeout => exact Sem.Forward.TimeoutOrFail.of_fails failed clock
  | resource _ => exact failed
  | stuck => trivial

theorem ArrResultAt.weaken {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ : Own.Heap nc} {addresses₀ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock : Nat}
    {initial : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors ctors' : List Lam.CtorInfo} {retUniq retUniq' : Bool} {priv priv' : Nat → Prop}
    {retW : Option Src.Width} {originMem originMem' : Option X86.Memory}
    {retShape retShape' : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 strictCtor0' : Bool} {retDun retDun' : Bool}
    (hret : retUniq' = true → retUniq = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hretD : retDun' = true → retDun = true ∧ ctors' = ctors ∧ strictCtor0' = strictCtor0)
    (hpriv : ∀ l, priv' l → priv l)
    (execution : ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock
      initial callers result ctors retUniq priv retW originMem retShape strictCtor0 retDun)
    (hom : originMem' = none ∨ originMem' = originMem)
    (hrs : retShape' = none ∨ retShape' = retShape) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers result ctors' retUniq' priv' retW originMem' retShape' strictCtor0' retDun' := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, cost, trace⟩ | failed
    · exact .inl ⟨after.weaken hret hretD hpriv hom hrs, cost, trace⟩
    · exact .inr failed
  | trap | timeout | resource _ | stuck => exact execution

theorem ArrResultAt.prefix {P : Program} {pairs : List (Nat × Cfg.Fun)} {lp : Lir.Program}
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock₀ clock₁ cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame} {result : Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁)
    (clockBound : clock₀ ≤ clock₁ + cost)
    (execution : ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes
      clock₁ middle callers result ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock₀ initial
      callers result ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := by
  cases result with
  | ok logical =>
    rcases execution with ⟨after, more, rest⟩ | failed
    · exact .inl ⟨after.preheap reachable hpriv history hlb hak, cost + more, trace.trans rest⟩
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
    {H₀ H₁ : Own.Heap nc} {addresses₀ addresses₁ : AddressMap} {external : Nat → Nat}
    {context base limit : Lir.Word} {regionBytes clock cost : Nat}
    {initial middle : Lir.State} {callers : List Lir.Frame}
    {body : Nat → Sem.Result Fir.Val}
    {ctors : List Lam.CtorInfo} {retUniq : Bool} {priv : Nat → Prop}
    {retW : Option Src.Width} {originMem₀ originMem₁ : Option X86.Memory}
    {retShape : Option (Fir.Shape.ShapeCert × Shape.Shape)} {strictCtor0 : Bool} {retDun : Bool}
    (trace : Sem.Star (Lir.semStep lp) initial cost middle) (charged : 1 ≤ cost)
    (reachable : Own.Plain.ReachablePreserved H₀ H₁ external)
    (hpriv : Own.Plain.PrivPreserved H₀ H₁ priv)
    (history : HeapHistory H₀.size addresses₀ H₁.size addresses₁)
    (hlb : LiveBack H₀ H₁)
    (hak : match originMem₀ with
      | none => True
      | some m₀ => ∃ m₁, originMem₁ = some m₁ ∧
          ArrKindsPreserved H₀ H₁ addresses₀ addresses₁ m₀ m₁)
    (next : ∀ smaller, clock = smaller + 1 →
      ArrResultAt P pairs lp H₁ addresses₁ external context base limit regionBytes smaller middle
        callers (body smaller) ctors retUniq priv retW originMem₁ retShape strictCtor0 retDun) :
    ArrResultAt P pairs lp H₀ addresses₀ external context base limit regionBytes clock initial
      callers (match clock with | 0 => .timeout | smaller + 1 => body smaller)
      ctors retUniq priv retW originMem₀ retShape strictCtor0 retDun := by
  cases clock with
  | zero => exact Sem.Forward.TimeoutOrFail.star trace fun h => by omega
  | succ smaller =>
    exact ArrResultAt.prefix trace reachable hpriv history hlb hak (by omega) (next smaller rfl)

/-- The source functions of the consumed program `pairs` lowered to `functions` in mode `natCells`,
as `ArrayInline.lowerNative` lowers them: `Rt.LowerRaw.functions` over `arrRawTablesOf` at
`false`; `NatCells.lowerFunctions` with the slow entries `slow` at `true`. -/
def ArrLowersTo (natCells : Bool) (slow : Rt.NatCells.NatSlow) (F : Fir.Program) (P : Program)
    (config : Rt.Config) (pairs : List (Nat × Cfg.Fun)) (functions : List Lir.Func) : Prop :=
  match natCells with
  | false => Rt.LowerRaw.functions (arrRawTablesOf F P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok functions
  | true => Cfg.Rc.NatCells.lowerFunctions F (layoutOf P) (arrLayoutOf F)
      (Cfg.Rc.WordDefs.checkedWordDefs P.base (layoutOf P) (arrLayoutOf F)) (consumed P pairs) slow
      P.base.size = .ok functions

/-- Static admission contract for the certified RC array route (all 12/12 `Src.ArrOp`s,
static `ElemKind` specialization, and width-indexed raw scalars) in mode `natCells` (slow
entries `slow`). At the default, `false`, the gate, the consumption and the lowering are those
of `ArrayPublic.lower` (`ArrCodeAdmission.of_public`). -/
structure ArrCodeAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (P : Program) (config : Rt.Config) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) (borrows : Own.Plain.BorrowSigs := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {}) (natCells : Bool := false)
    (slow : Rt.NatCells.NatSlow := {}) : Prop where
  scopedProgram : checkScopedProgramN natCells F bodies P borrows uniqs = true
  noArrCtor : !P.base.ctors.any (·.key == .arr) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  listLayoutOk : ll.ok = true
  listMatch : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
    ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true
  arrLayoutOk : Raw.arrLayoutOk F (arrLayoutOf F) = true
  consuming : ArrayNative.consumeAll P
    (if natCells then
      Cfg.Rc.NatCells.cellsLayout
        (Cfg.Rc.WordDefs.checkedWordDefs P.base (layoutOf P) (arrLayoutOf F)) (arrLayoutOf F)
    else arrLayoutOf F)
    (arrUniqSetsOf F bodies borrows uniqs natCells) true natCells = .ok pairs
  lowering : ArrLowersTo natCells slow F P config pairs functions
  switches : Rt.checkSwitches P.base = .ok ()

theorem ArrCodeAdmission.arrLayoutParts {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout}
    (adm : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll) :
    ArrLayoutOkParts F (arrLayoutOf F) :=
  arrLayoutOk_parts adm.arrLayoutOk

theorem ArrCodeAdmission.of_public {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {lowered : Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    (accepted : ArrayPublic.lower config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ main pairs functions,
      ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll ∧
      P.base.exports.head? = some main := by
  obtain ⟨original, native, _, _⟩ := arrayPublic_lower_parts accepted
  obtain ⟨main, pairs, functions, hsc, hna, hnz, hns, hll, hlm, hsw, hmain, _, hal, hca, hfn, _⟩ :=
    arrayInline_lowerNative_parts native
  exact ⟨main, pairs, functions, ⟨hsc, hna, hnz, hns, hll, hlm, hal, hca, hfn, hsw⟩, hmain⟩

/-- Inductive simulation hypothesis at a source clock on the certified RC array route. -/
def ArrPhysicalAtClock (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {})
    (natCells : Bool := false) (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap natCells) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses memory external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
      (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-- Single-code slice of `ArrPhysicalAtClock`. -/
def ArrPhysicalCode (F : Fir.Program) (P : Program) (config : Rt.Config)
    (pairs : List (Nat × Cfg.Fun)) (main clock : Nat) (sourceJoins : List Fir.JEntry)
    (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs := .leaf)
    (bodies : Src.NatMap Own.Plain.Code := .leaf)
    (uniqs : Own.Plain.UniqSigs := .leaf) (ll : ListLayout := {})
    (natCells : Bool := false) (duns : Own.Plain.DunSigs := .leaf) : Prop :=
  ∀ (H : Own.Heap natCells) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    ArrActivation F P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses memory external live Γ Δ sourceEnv ownedEnv roots lex sourceJoins ownedJoins
      code (funcFirst bodies source.fn sourceFunction) function source target
      borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns →
    ArrHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    ArrResultAt P pairs (arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll)
      H addresses external context base limit regionBytes
      (clock / PtrEq.ptrClockScale F (arrLayoutOf F).cert regionBytes)
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((arrLayoutOf F).retWidth source.fn) (some memory)
      (some ((arrLayoutOf F).cert, ((arrLayoutOf F).cert.fn source.fn).ret))
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

end IxCC.Cfg.Rc.Proof.Array

namespace IxCC.Cfg.Rc.ArrayInline

abbrev arr_inlined_program_eq := @IxCC.Cfg.Rc.Proof.Array.arr_inlined_program_eq
abbrev arr_inlined_eval_sim := @IxCC.Cfg.Rc.Proof.Array.arr_inlined_eval_sim

end IxCC.Cfg.Rc.ArrayInline
