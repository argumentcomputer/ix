import IxCC.Own.Plain.ProjHoist
import IxCC.Own.Plain.Proof.ProjHoistJp

/-! # Soundness proof for `IxCC.Own.Plain.ProjHoist`

Proves exact-clock semantic equivalence `Sim Eq id` for Stage 2 (`projHoistProg`: dominated
`.proj` CSE + pre-call canonical-constructor `.proj` hoisting) and composes it with Stage 1
(`jpFoldProg_sim` from `IxCC.Own.Plain.Proof.ProjHoistJp`) to obtain `ProjHoist.run_sim` and
`ProjHoist.run_refines`. -/

set_option autoImplicit false

namespace IxCC.Own.Plain.ProjHoist

open IxCC.Fir
open IxCC.Sem (Result Sim Forall2 Lang)
open IxCC.Own.Plain.SpecInline

/-! ## Local map & metadata helpers -/

private theorem nm_get?_insert_self {α : Type} (m : Src.NatMap α) (x : Nat) (v : α) :
    (m.insert x v).get? x = some v :=
  Src.NatMap.get?_insert_self m x v

private theorem nm_get?_insert_ne {α : Type} {m : Src.NatMap α} {x y : Nat} {v : α} (h : y ≠ x) :
    (m.insert x v).get? y = m.get? y :=
  Src.NatMap.get?_insert_ne m v h

private theorem nm_get?_erase_self {α : Type} (m : Src.NatMap α) (x : Nat) :
    (m.erase x).get? x = none := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp

private theorem nm_get?_erase_ne {α : Type} {m : Src.NatMap α} {x y : Nat} (h : y ≠ x) :
    (m.erase x).get? y = m.get? y := by
  unfold Src.NatMap.erase
  rw [Src.NatMap.get?_setF _ _ _ _ _ (Nat.lt_succ_self x)]
  simp [h]

private theorem nm_map_get? {α β : Type} (f : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map f).get? k = (m.get? k).map f
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?]
    split
    · rfl
    · split
      · exact nm_map_get? f z (k / 2)
      · exact nm_map_get? f o (k / 2)

private theorem bindAll_get?_not_mem {ρ : Env} :
    ∀ {ps : List Var} {vs : List Val} {x : Var},
      ps.contains x = false → (bindAll ρ ps vs).get? x = ρ.get? x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, v :: vs, x, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [bindAll]
    rw [bindAll_get?_not_mem h.2, nm_get?_insert_ne h.1]

private theorem lookupJ_forall2 {R : JEntry → JEntry → Prop}
    (hId : ∀ e₁ e₂, R e₁ e₂ → e₁.id = e₂.id) (j : JoinId) :
    ∀ {J₁ J₂ : List JEntry}, Forall2 R J₁ J₂ →
      match lookupJ j J₁, lookupJ j J₂ with
      | none, none => True
      | some (e₁, r₁), some (e₂, r₂) => R e₁ e₂ ∧ Forall2 R r₁ r₂
      | _, _ => False
  | [], [], .nil => trivial
  | e₁ :: r₁, e₂ :: r₂, .cons he hr => by
    simp only [lookupJ, hId e₁ e₂ he]
    by_cases heq : e₂.id = j
    · simp only [heq, ↓reduceIte]; exact ⟨he, hr⟩
    · simp only [heq, ↓reduceIte]; exact lookupJ_forall2 hId j hr

private theorem lookupJ_weight (j : JoinId) :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j J = some (e, rest) → e.weight + jweight rest ≤ jweight J
  | [], _, _, h => by simp [lookupJ] at h
  | a :: l, e, rest, h => by
    simp only [lookupJ] at h; split at h
    · cases h; simp [jweight]
    · have ih := lookupJ_weight j h; simp [jweight]; omega

private theorem lookupJ_some_mem {j : JoinId} :
    ∀ {J : List JEntry} {e : JEntry} {rest : List JEntry},
      lookupJ j J = some (e, rest) → e ∈ J ∧ ∀ x ∈ rest, x ∈ J
  | [], _, _, h => by simp [lookupJ] at h
  | a :: l, e, rest, h => by
    simp only [lookupJ] at h; split at h
    · cases h; exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    · obtain ⟨h1, h2⟩ := lookupJ_some_mem h
      exact ⟨List.mem_cons_of_mem _ h1, fun x hx => List.mem_cons_of_mem _ (h2 x hx)⟩

private theorem evalRhs_same_meta {P Q : Program}
    (hc : Q.ctors = P.ctors) (hk : Q.known = P.known) (ρ : Env) (r : Rhs) :
    evalRhs Q ρ r = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp only [evalRhs, hk]
  | prim _ _ => simp only [evalRhs, primResult, boolVal, Program.ctorInfo?, hc, hk]

private theorem sim_of_call_eq {P Q : Program}
    (hexp : Q.exports = P.exports)
    (hfun : ∀ f, match P.fun? f, Q.fun? f with
      | none, none => True
      | some fd, some fd' => fd'.params.length = fd.params.length
      | _, _ => False)
    (hcall : ∀ k f vs, evalCall Q k f vs = evalCall P k f vs)
    (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun Q i) := by
  have hCallSim : ∀ f vs, Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run Q k f vs) := by
    intro f vs
    exact {
      forward := fun k _ => ⟨k, by
        show Result.Refines Eq (evalCall P k f vs) (evalCall Q k f vs)
        rw [hcall k f vs]
        cases evalCall P k f vs with
        | ok _ => exact .ok rfl | trap => exact .trap | stuck => exact .stuck
        | timeout => exact .timeout | resource r => exact .resource r⟩
      timeout := fun k h => Or.inl (by
        show evalCall Q k f vs = .timeout
        rw [hcall k f vs]; exact h)
    }
  obtain ⟨r, ns⟩ := i
  show Sim Eq id (firRun P (r, ns)) (firRun Q (r, ns))
  unfold firRun; dsimp only; rw [hexp]
  cases hE : P.exports[r]? with
  | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
  | some f =>
    have hf := hfun f
    cases hfp : P.fun? f with
    | none =>
      rw [hfp] at hf
      cases hfq : Q.fun? f with
      | none => simp only [hfp, hfq]; exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some _ => rw [hfq] at hf; exact False.elim hf
    | some fd =>
      rw [hfp] at hf
      cases hfq : Q.fun? f with
      | none => rw [hfq] at hf; exact False.elim hf
      | some fd' =>
        rw [hfq] at hf
        simp only [hfp, hfq]
        dsimp only at hf ⊢
        rw [hf]
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]; exact hCallSim f (litArgs ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hCallSim f (litArgs (ns.take fd.params.length))) fun _ _ _ => rfl

/-! ## Canonical value preservation under `allCtorsCanonical P = true` -/

private theorem ctorInfo?_key {P : Program} {k : Key.CtorKey} {ci : CtorInfo}
    (h : P.ctorInfo? k = some ci) : ci.key = k := by
  unfold Program.ctorInfo? CtorInfo.ofKey at h
  cases hf : P.ctors.find? (·.key == k) with
  | none => simp [hf] at h
  | some r => simp only [hf, Option.map_some, Option.some.injEq] at h; rw [← h]

/-- Values whose constructors carry `P`'s canonical `CtorInfo` (or are arrays) at the declared arity. -/
inductive ValCanonical (P : Program) : Val → Prop
  | lit (l : Lam.Lit) : ValCanonical P (.lit l)
  | erased : ValCanonical P .erased
  | ctor {c : CtorInfo} {fs : List Val} :
      fs.length = c.arity →
      (c.key = .arr ∨ P.ctorInfo? c.key = some c) →
      (∀ f ∈ fs, ValCanonical P f) →
      ValCanonical P (.ctor c fs)

private def EnvCanonical (P : Program) (ρ : Env) : Prop :=
  ∀ x v, ρ.get? x = some v → ValCanonical P v

private def ArgsCanonical (P : Program) (vs : List Val) : Prop :=
  ∀ v ∈ vs, ValCanonical P v

private theorem envCanonical_leaf (P : Program) : EnvCanonical P .leaf := by
  intro x v h; simp [Src.NatMap.get?] at h

private theorem envCanonical_insert {P : Program} {ρ : Env} {x : Var} {v : Val}
    (hρ : EnvCanonical P ρ) (hv : ValCanonical P v) : EnvCanonical P (ρ.insert x v) := by
  intro z w h
  by_cases hzx : z = x
  · subst hzx; rw [nm_get?_insert_self] at h; cases h; exact hv
  · rw [nm_get?_insert_ne hzx] at h; exact hρ z w h

private theorem bindAll_canonical {P : Program} :
    ∀ {ps : List Var} {vs : List Val} {ρ : Env},
      EnvCanonical P ρ → ArgsCanonical P vs → EnvCanonical P (bindAll ρ ps vs)
  | [], _, _, hρ, _ => hρ
  | _ :: _, [], _, hρ, _ => hρ
  | p :: ps, v :: vs, ρ, hρ, hvs => by
    simp only [bindAll]
    exact bindAll_canonical
      (envCanonical_insert hρ (hvs v List.mem_cons_self))
      (fun w hw => hvs w (List.mem_cons_of_mem _ hw))

private theorem evalArg_canonical {P : Program} {ρ : Env} (hρ : EnvCanonical P ρ)
    {a : Arg} {v : Val} (h : a.eval ρ = some v) : ValCanonical P v := by
  cases a with
  | var x => exact hρ x v h
  | lit l => simp only [Arg.eval, Option.some.injEq] at h; subst h; exact .lit l
  | erased => simp only [Arg.eval, Option.some.injEq] at h; subst h; exact .erased

private theorem evalArgs_canonical {P : Program} {ρ : Env} (hρ : EnvCanonical P ρ) :
    ∀ {as : List Arg} {vs : List Val}, evalArgs ρ as = some vs → ArgsCanonical P vs
  | [], vs, h => by
    simp only [evalArgs, Option.some.injEq] at h; subst h; intro _ hm; cases hm
  | a :: rest, vs, h => by
    simp only [evalArgs] at h
    cases ha : a.eval ρ with
    | none => simp [ha] at h
    | some v0 =>
      cases hr : evalArgs ρ rest with
      | none => simp [ha, hr] at h
      | some vr =>
        simp only [ha, hr, Option.some.injEq] at h; subst h
        intro w hw
        rcases List.mem_cons.mp hw with rfl | htail
        · exact evalArg_canonical hρ ha
        · exact evalArgs_canonical hρ hr w htail

private theorem litArgs_canonical (P : Program) : ∀ ns : List Nat, ArgsCanonical P (litArgs ns)
  | [], _, hm => nomatch hm
  | _ :: ns, v, hm => by
    rcases List.mem_cons.mp hm with rfl | htail
    · exact .lit _
    · exact litArgs_canonical P ns v htail

private theorem mem_set_of {α : Type} :
    ∀ {xs : List α} {i : Nat} {v x : α}, x ∈ xs.set i v → x = v ∨ x ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ ht)
  | a :: rest, i + 1, v, x, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inr List.mem_cons_self
    · rcases mem_set_of ht with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hr)

private theorem mem_dropLast_of {α : Type} :
    ∀ {xs : List α} {x : α}, x ∈ xs.dropLast → x ∈ xs
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, x, h => by
    simp only [List.dropLast, List.mem_cons] at h
    rcases h with rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dropLast_of ht)

private theorem mem_extractList_of {α : Type} {xs : List α} {s e : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.extractList xs s e) : x ∈ xs :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem mem_copySliceList_of {α : Type} {src dest : List α} {so doff len : Nat} {x : α}
    (h : x ∈ Src.ArraySpec.copySliceList src so dest doff len) : x ∈ src ∨ x ∈ dest := by
  unfold Src.ArraySpec.copySliceList at h
  simp only [List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · exact Or.inr (mem_extractList_of h1)
  · exact Or.inl (mem_extractList_of h2)
  · exact Or.inr (mem_extractList_of h3)

private theorem asList_canonical {P : Program} {nilC consC : CtorInfo} :
    ∀ {v : Val} {xs : List Val}, ValCanonical P v →
      Val.asList nilC consC v = some xs → ArgsCanonical P xs
  | .lit _, _, _, h => by simp [Val.asList] at h
  | .erased, _, _, h => by simp [Val.asList] at h
  | .ctor c [], xs, _, h => by
    simp only [Val.asList] at h
    split at h
    · cases h; intro _ hm; cases hm
    · cases h
  | .ctor c [hd, tl], xs, hv, h => by
    simp only [Val.asList] at h
    split at h
    · cases htl : Val.asList nilC consC tl with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, Option.map_some, Option.some.injEq] at h; subst h
        cases hv with
        | ctor _ _ hfs =>
          have hhd : ValCanonical P hd := hfs hd List.mem_cons_self
          have htlc : ValCanonical P tl := hfs tl (List.mem_cons_of_mem _ List.mem_cons_self)
          have hrest := asList_canonical htlc htl
          intro w hw
          rcases List.mem_cons.mp hw with rfl | ht
          · exact hhd
          · exact hrest w ht
    · cases h
  | .ctor c [_], _, _, h => by simp [Val.asList] at h
  | .ctor c (_ :: _ :: _ :: _), _, _, h => by simp [Val.asList] at h

private theorem ofList_canonical {P : Program} {nilC consC : CtorInfo}
    (hspec : listCtors P.ctors P.known = some (nilC, consC)) :
    ∀ {xs : List Val}, ArgsCanonical P xs → ValCanonical P (Val.ofList nilC consC xs)
  | [], _ => by
    obtain ⟨hnAr, _, _, _, hnKey, _⟩ := listCtors_spec hspec
    exact .ctor (by simpa using hnAr.symm) (Or.inr hnKey) (fun _ hm => nomatch hm)
  | x :: rest, hxs => by
    obtain ⟨_, hcAr, _, _, _, hcKey⟩ := listCtors_spec hspec
    have hx : ValCanonical P x := hxs x List.mem_cons_self
    have hr := ofList_canonical hspec (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
    refine .ctor (by simpa using hcAr.symm) (Or.inr hcKey) ?_
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf1
    · exact hx
    · rcases List.mem_cons.mp hf1 with rfl | hf2
      · exact hr
      · cases hf2

private theorem arrInfo_arity (n : Nat) : (arrInfo n).arity = n := by
  simp [arrInfo, CtorInfo.arity]

private theorem mkArr_canonical {P : Program} {xs : List Val} (hxs : ArgsCanonical P xs) :
    ValCanonical P (.ctor (arrInfo xs.length) xs) :=
  .ctor (arrInfo_arity xs.length).symm (Or.inl rfl) hxs

private theorem asArr_canonical {P : Program} {v : Val} {xs : List Val}
    (hv : ValCanonical P v) (h : Val.asArr v = some xs) : ArgsCanonical P xs := by
  cases v with
  | lit _ | erased => simp [Val.asArr] at h
  | ctor c fs =>
    simp only [Val.asArr] at h
    split at h
    · cases h; cases hv with | ctor _ _ hfs => exact hfs
    · cases h

private theorem boolVal_canonical {P : Program} (hcan : allCtorsCanonical P = true) (b : Bool)
    {v : Val} (h : boolVal P b = some v) : ValCanonical P v := by
  simp only [allCtorsCanonical, Bool.and_eq_true] at hcan
  unfold boolVal at h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    cases hk : P.known.boolTrue with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h; subst h
        have har : ci.arity = 0 := by
          have hb := hcan.1.1; simp only [hk, Option.bind_some, hc, beq_iff_eq] at hb; exact hb
        have hkey := ctorInfo?_key hc
        exact .ctor (by simpa using har.symm) (Or.inr (by rwa [hkey])) (fun _ hm => nomatch hm)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases hk : P.known.boolFalse with
    | none => simp [hk] at h
    | some k =>
      rw [hk] at h
      cases hc : P.ctorInfo? k with
      | none => simp [hc] at h
      | some ci =>
        simp only [hc, Option.map_some, Option.some.injEq] at h; subst h
        have har : ci.arity = 0 := by
          have hb := hcan.1.2; simp only [hk, Option.bind_some, hc, beq_iff_eq] at hb; exact hb
        have hkey := ctorInfo?_key hc
        exact .ctor (by simpa using har.symm) (Or.inr (by rwa [hkey])) (fun _ hm => nomatch hm)

private theorem arrResult_canonical {P : Program} {p : Lam.Prim} {vs : List Val} {v : Val}
    (hvs : ArgsCanonical P vs) (h : arrResult (listCtors P.ctors P.known) p vs = .ok v) :
    ValCanonical P v := by
  cases p with
  | arr op =>
    simp only [arrResult, Src.ArrOp.eval, modelOf] at h
    cases op with
    | empty =>
      cases vs with
      | cons c rest =>
        cases rest with
        | nil =>
          cases hc : Val.asNat c with
          | none => simp [hc] at h
          | some _ => simp only [hc, Result.ok.injEq] at h; subst h; exact mkArr_canonical (fun _ hm => nomatch hm)
        | cons _ _ => simp at h
      | nil => simp at h
    | replicate =>
      cases vs with
      | cons n rest =>
        cases rest with
        | cons val rest2 =>
          cases rest2 with
          | nil =>
            cases hn : Val.asNat n with
            | none => simp [hn] at h
            | some k =>
              simp only [hn, Result.ok.injEq] at h; subst h
              refine mkArr_canonical (fun w hw => ?_)
              rw [(List.mem_replicate.mp hw).2]
              exact hvs val (List.mem_cons_of_mem _ List.mem_cons_self)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | size =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs => simp only [ha, Result.ok.injEq] at h; subst h; exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
    | get =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons idx rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              cases hi : Val.asNat idx with
              | none => simp [ha, hi] at h
              | some i =>
                simp only [ha, hi] at h
                cases hxi : xs[i]? with
                | none => simp [hxi] at h
                | some x =>
                  simp only [hxi, Result.ok.injEq] at h; subst h
                  exact asArr_canonical (hvs a List.mem_cons_self) ha x (List.mem_of_getElem? hxi)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | set =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons idx rest2 =>
          cases rest2 with
          | cons val rest3 =>
            cases rest3 with
            | nil =>
              cases ha : Val.asArr a with
              | none => simp [ha] at h
              | some xs =>
                cases hi : Val.asNat idx with
                | none => simp [ha, hi] at h
                | some i =>
                  simp only [ha, hi] at h
                  split at h
                  · simp only [Result.ok.injEq] at h; subst h
                    refine mkArr_canonical (fun w hw => ?_)
                    rcases mem_set_of hw with hEq | hmem
                    · rw [hEq]; exact hvs val (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    · exact asArr_canonical (hvs a List.mem_cons_self) ha w hmem
                  · cases h
            | cons _ _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | push =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons val rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              simp only [ha, Result.ok.injEq] at h; subst h
              refine mkArr_canonical (fun w hw => ?_)
              simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hxs | hEq
              · exact asArr_canonical (hvs a List.mem_cons_self) ha w hxs
              · rw [hEq]; exact hvs val (List.mem_cons_of_mem _ List.mem_cons_self)
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | pop =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha, Result.ok.injEq] at h; subst h
            exact mkArr_canonical (fun w hw => asArr_canonical (hvs a List.mem_cons_self) ha w (mem_dropLast_of hw))
        | cons _ _ => simp at h
      | nil => simp at h
    | append =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            cases ha : Val.asArr a with
            | none => simp [ha] at h
            | some xs =>
              cases hb : Val.asArr b with
              | none => simp [ha, hb] at h
              | some ys =>
                simp only [ha, hb, Result.ok.injEq] at h; subst h
                refine mkArr_canonical (fun w hw => ?_)
                rcases List.mem_append.mp hw with h1 | h2
                · exact asArr_canonical (hvs a List.mem_cons_self) ha w h1
                · exact asArr_canonical (hvs b (List.mem_cons_of_mem _ List.mem_cons_self)) hb w h2
          | cons _ _ => simp at h
        | nil => simp at h
      | nil => simp at h
    | extract =>
      cases vs with
      | cons a rest =>
        cases rest with
        | cons st rest2 =>
          cases rest2 with
          | cons sp rest3 =>
            cases rest3 with
            | nil =>
              cases ha : Val.asArr a with
              | none => simp [ha] at h
              | some xs =>
                cases hst : Val.asNat st with
                | none => simp [ha, hst] at h
                | some s =>
                  cases hsp : Val.asNat sp with
                  | none => simp [ha, hst, hsp] at h
                  | some e =>
                    simp only [ha, hst, hsp, Result.ok.injEq] at h; subst h
                    exact mkArr_canonical (fun w hw => asArr_canonical (hvs a List.mem_cons_self) ha w (mem_extractList_of hw))
            | cons _ _ => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | copySlice =>
      cases vs with
      | cons src rest =>
        cases rest with
        | cons so rest2 =>
          cases rest2 with
          | cons dst rest3 =>
            cases rest3 with
            | cons doff rest4 =>
              cases rest4 with
              | cons len rest5 =>
                cases rest5 with
                | nil =>
                  cases hs : Val.asArr src with
                  | none => simp [hs] at h
                  | some xs =>
                    cases hso : Val.asNat so with
                    | none => simp [hs, hso] at h
                    | some so' =>
                      cases hd : Val.asArr dst with
                      | none => simp [hs, hso, hd] at h
                      | some ys =>
                        cases hdo : Val.asNat doff with
                        | none => simp [hs, hso, hd, hdo] at h
                        | some do' =>
                          cases hl : Val.asNat len with
                          | none => simp [hs, hso, hd, hdo, hl] at h
                          | some l' =>
                            simp only [hs, hso, hd, hdo, hl, Result.ok.injEq] at h; subst h
                            refine mkArr_canonical (fun w hw => ?_)
                            rcases mem_copySliceList_of hw with h1 | h2
                            · exact asArr_canonical (hvs src List.mem_cons_self) hs w h1
                            · exact asArr_canonical (hvs dst (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hd w h2
                | cons _ _ => simp at h
              | nil => simp at h
            | nil => simp at h
          | nil => simp at h
        | nil => simp at h
      | nil => simp at h
    | ofList =>
      cases vs with
      | cons l rest =>
        cases rest with
        | nil =>
          cases hlc : listCtors P.ctors P.known with
          | none => simp [hlc] at h
          | some nc =>
            obtain ⟨nilC, consC⟩ := nc; simp only [hlc] at h
            cases hal : Val.asList nilC consC l with
            | none => simp [hal] at h
            | some xs =>
              simp only [hal, Result.ok.injEq] at h; subst h
              exact mkArr_canonical (asList_canonical (hvs l List.mem_cons_self) hal)
        | cons _ _ => simp at h
      | nil => simp at h
    | toList =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha, Result.ok.injEq] at h; subst h
            cases hlc : listCtors P.ctors P.known with
            | none => exact .erased
            | some nc => obtain ⟨nilC, consC⟩ := nc; exact ofList_canonical hlc (asArr_canonical (hvs a List.mem_cons_self) ha)
        | cons _ _ => simp at h
      | nil => simp at h
    | toLimbs =>
      cases vs with
      | cons n rest =>
        cases rest with
        | nil =>
          cases hn : Val.asNat n with
          | none => simp [hn] at h
          | some k =>
            simp only [hn, Result.ok.injEq] at h; subst h
            refine mkArr_canonical (fun w hw => ?_)
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
    | ofLimbs =>
      cases vs with
      | cons a rest =>
        cases rest with
        | nil =>
          cases ha : Val.asArr a with
          | none => simp [ha] at h
          | some xs =>
            simp only [ha] at h
            cases hlv : Src.ArrOp.limbVals Val.asNat xs with
            | none => simp [hlv] at h
            | some ls => simp only [hlv, Result.ok.injEq] at h; subst h; exact .lit _
        | cons _ _ => simp at h
      | nil => simp at h
  | _ => simp [arrResult] at h

private theorem primResult_canonical {P : Program} (hcan : allCtorsCanonical P = true)
    {op : Lam.Prim} {vs : List Val} {v : Val}
    (hvs : ArgsCanonical P vs) (h : primResult P op vs = .ok v) : ValCanonical P v := by
  unfold primResult at h
  cases hna : natArgs vs with
  | none => simp only [hna] at h; exact arrResult_canonical hvs h
  | some ns =>
    simp only [hna] at h
    cases hsem : op.sem ns with
    | none => simp only [hsem] at h; exact arrResult_canonical hvs h
    | some sv =>
      simp only [hsem] at h
      cases sv with
      | nat n => simp only [Result.ok.injEq] at h; subst h; exact .lit _
      | bool b =>
        simp only [Result.ofOption] at h
        cases hbv : boolVal P b with
        | none => simp [hbv] at h
        | some bv => simp only [hbv, Result.ok.injEq] at h; subst h; exact boolVal_canonical hcan b hbv

private theorem evalRhs_canonical {P : Program} (hcan : allCtorsCanonical P = true)
    {ρ : Env} (hρ : EnvCanonical P ρ) {r : Rhs}
    (hrc : ∀ c as, r = .ctor c as → ctorCanonical P c = true)
    {v : Val} (hev : evalRhs P ρ r = .ok v) : ValCanonical P v := by
  cases r with
  | arg a =>
    simp only [evalRhs, Result.ofOption] at hev
    cases ha : a.eval ρ with
    | none => simp [ha] at hev
    | some w => simp only [ha, Result.ok.injEq] at hev; subst hev; exact evalArg_canonical hρ ha
  | ctor c as =>
    simp only [evalRhs] at hev
    cases has : evalArgs ρ as with
    | none => simp [has] at hev
    | some vs =>
      simp only [has] at hev
      split at hev
      · next hlen =>
        simp only [Result.ok.injEq] at hev; subst hev
        have hcc := hrc c as rfl
        simp only [ctorCanonical, Bool.or_eq_true, beq_iff_eq] at hcc
        exact .ctor hlen hcc (evalArgs_canonical hρ has)
      · cases hev
  | proj y ck idx =>
    simp only [evalRhs] at hev
    cases hy : ρ.get? y with
    | none => simp [hy] at hev
    | some vy =>
      simp only [hy] at hev
      cases vy with
      | lit l =>
        cases l with
        | str _ => simp [Val.asCtor] at hev
        | nat n =>
          cases n with
          | zero =>
            simp only [Val.asCtor] at hev
            cases hnz : P.known.natZero with
            | none => simp [hnz] at hev
            | some zk => simp only [hnz, Option.map_some] at hev; split at hev <;> simp [Result.ofOption] at hev
          | succ n' =>
            simp only [Val.asCtor] at hev
            cases hns : P.known.natSucc with
            | none => simp [hns] at hev
            | some sk =>
              simp only [hns, Option.map_some] at hev
              split at hev
              · cases idx with
                | zero => simp only [List.getElem?_cons_zero, Result.ofOption, Result.ok.injEq] at hev; subst hev; exact .lit _
                | succ _ => simp [Result.ofOption] at hev
              · cases hev
      | erased => simp [Val.asCtor] at hev
      | ctor cy fs =>
        simp only [Val.asCtor] at hev
        split at hev
        · simp only [Result.ofOption] at hev
          cases hf : fs[idx]? with
          | none => simp [hf] at hev
          | some w =>
            simp only [hf, Result.ok.injEq] at hev; subst hev
            cases hρ y (.ctor cy fs) hy with
            | ctor _ _ hfs => exact hfs w (List.mem_of_getElem? hf)
        · cases hev
  | prim op as =>
    simp only [evalRhs] at hev
    cases has : evalArgs ρ as with
    | none => simp [has] at hev
    | some vs => simp only [has] at hev; exact primResult_canonical hcan (evalArgs_canonical hρ has) hev
  | call _ _ => simp [evalRhs] at hev

private theorem funsCtorsCanonical_get? {P : Program} :
    ∀ {m : Src.NatMap Fun} {f : FunId} {fd : Fun},
      funsCtorsCanonical P m = true → m.get? f = some fd → codeCtorsCanonical P fd.body = true
  | .leaf, _, _, _, h => by simp [Src.NatMap.get?] at h
  | .node v z o, f, fd, hcan, hget => by
    simp only [funsCtorsCanonical, Bool.and_eq_true] at hcan
    simp only [Src.NatMap.get?] at hget
    split at hget
    · rw [hget] at hcan; exact hcan.1.1
    · split at hget
      · exact funsCtorsCanonical_get? hcan.1.2 hget
      · exact funsCtorsCanonical_get? hcan.2 hget

private theorem eval_canonical_step (P : Program) (hcan : allCtorsCanonical P = true) (k : Nat)
    (hCall : ∀ g vs v, ArgsCanonical P vs → evalCall P k g vs = .ok v → ValCanonical P v)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c : Code) (ρ : Env) (J : List JEntry) (v : Val),
        EnvCanonical P ρ → codeCtorsCanonical P c = true →
        (∀ e ∈ J, EnvCanonical P e.env ∧ codeCtorsCanonical P e.body = true) →
        eval P k0 ρ J c = .ok v → ValCanonical P v) :
    ∀ (m : Nat) (c : Code) (ρ : Env) (J : List JEntry) (v : Val),
      c.size + jweight J ≤ m →
      EnvCanonical P ρ → codeCtorsCanonical P c = true →
      (∀ e ∈ J, EnvCanonical P e.env ∧ codeCtorsCanonical P e.body = true) →
      eval P k ρ J c = .ok v → ValCanonical P v := by
  intro m; induction m with
  | zero => intro c _ J _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c ρ J v hm hρ hcc hJ hev
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J ≤ m := by simp [Code.size] at hm; omega
      cases r with
      | call g as =>
        simp only [codeCtorsCanonical] at hcc
        simp only [eval] at hev
        cases has : evalArgs ρ as with
        | none => simp [has] at hev
        | some vs =>
          simp only [has] at hev
          cases hc : evalCall P k g vs with
          | ok w =>
            simp only [hc] at hev
            exact ih body (ρ.insert x w) J v hbsz
              (envCanonical_insert hρ (hCall g vs w (evalArgs_canonical hρ has) hc)) hcc hJ hev
          | timeout | resource _ | trap | stuck => simp [hc] at hev
      | ctor ci as =>
        simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
        simp only [eval] at hev
        cases hr : evalRhs P ρ (.ctor ci as) with
        | ok w =>
          simp only [hr] at hev
          have hw := evalRhs_canonical hcan hρ (fun _ _ h => by cases h; exact hcc.1) hr
          exact ih body (ρ.insert x w) J v hbsz (envCanonical_insert hρ hw) hcc.2 hJ hev
        | timeout | resource _ | trap | stuck => simp [hr] at hev
      | arg a =>
        simp only [codeCtorsCanonical] at hcc; simp only [eval] at hev
        cases hr : evalRhs P ρ (.arg a) with
        | ok w =>
          simp only [hr] at hev
          have hw := evalRhs_canonical hcan hρ (fun _ _ h => by cases h) hr
          exact ih body (ρ.insert x w) J v hbsz (envCanonical_insert hρ hw) hcc hJ hev
        | timeout | resource _ | trap | stuck => simp [hr] at hev
      | proj y ck idx =>
        simp only [codeCtorsCanonical] at hcc; simp only [eval] at hev
        cases hr : evalRhs P ρ (.proj y ck idx) with
        | ok w =>
          simp only [hr] at hev
          have hw := evalRhs_canonical hcan hρ (fun _ _ h => by cases h) hr
          exact ih body (ρ.insert x w) J v hbsz (envCanonical_insert hρ hw) hcc hJ hev
        | timeout | resource _ | trap | stuck => simp [hr] at hev
      | prim op as =>
        simp only [codeCtorsCanonical] at hcc; simp only [eval] at hev
        cases hr : evalRhs P ρ (.prim op as) with
        | ok w =>
          simp only [hr] at hev
          have hw := evalRhs_canonical hcan hρ (fun _ _ h => by cases h) hr
          exact ih body (ρ.insert x w) J v hbsz (envCanonical_insert hρ hw) hcc hJ hev
        | timeout | resource _ | trap | stuck => simp [hr] at hev
    | jp j ps rec b body =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
      simp only [eval] at hev
      have hsz : body.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := rec } :: J) ≤ m := by
        simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
      refine ih body ρ _ v hsz hρ hcc.2 ?_ hev
      intro e he; rcases List.mem_cons.mp he with rfl | ht
      · exact ⟨hρ, hcc.1⟩
      · exact hJ e ht
    | jmp j as =>
      simp only [eval] at hev
      cases hlu : lookupJ j J with
      | none => rw [hlu] at hev; cases hev
      | some p =>
        obtain ⟨e, rest⟩ := p
        cases has : evalArgs ρ as with
        | none => rw [hlu, has] at hev; cases hev
        | some vs =>
          rw [hlu, has] at hev
          dsimp only at hev
          split at hev
          · obtain ⟨heMem, hrestMem⟩ := lookupJ_some_mem hlu
            obtain ⟨heEnv, heBody⟩ := hJ e heMem
            have hAfterJ : ∀ x ∈ e.after rest, EnvCanonical P x.env ∧ codeCtorsCanonical P x.body = true := by
              intro x hx; unfold JEntry.after at hx; split at hx
              · rcases List.mem_cons.mp hx with rfl | ht
                · exact ⟨heEnv, heBody⟩
                · exact hJ x (hrestMem x ht)
              · exact hJ x (hrestMem x hx)
            have hEnvB := bindAll_canonical (ps := e.params) heEnv (evalArgs_canonical hρ has)
            cases hch : e.charged with
            | true =>
              simp only [hch] at hev
              cases k with
              | zero => simp at hev
              | succ k0 => exact hSmall k0 rfl e.body _ (e.after rest) v hEnvB heBody hAfterJ hev
            | false =>
              simp only [hch, Bool.false_eq_true] at hev
              have hw := lookupJ_weight j hlu
              have hwa := e.jweight_after rest
              exact ih e.body _ (e.after rest) v
                (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                hEnvB heBody hAfterJ hev
          · simp at hev
    | case s alts d =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
      simp only [eval] at hev
      cases hs : ρ.get? s with
      | none => simp [hs] at hev
      | some vs =>
        simp only [hs] at hev
        cases hac : vs.asCtor P.known with
        | none => simp [hac] at hev
        | some kv =>
          obtain ⟨key, _⟩ := kv; simp only [hac] at hev
          have hAlts : ∀ (as : List Alt),
              Code.altsSize as + Code.optSize d + jweight J ≤ m →
              altsCtorsCanonical P as = true →
              evalAlts P k ρ J key as d = .ok v → ValCanonical P v := by
            intro as; induction as with
            | nil =>
              intro hsz _ he
              cases d with
              | none => simp [evalAlts] at he
              | some dc =>
                simp only [evalAlts] at he
                exact ih dc ρ J v (by simp [Code.optSize] at hsz; omega) hρ
                  (by simpa [optCtorsCanonical] using hcc.2) hJ he
            | cons alt rest iha =>
              obtain ⟨ak, ab⟩ := alt
              intro hsz ha he
              simp only [altsCtorsCanonical, Bool.and_eq_true] at ha
              simp only [evalAlts] at he
              split at he
              · exact ih ab ρ J v (by simp [Code.altsSize] at hsz; omega) hρ ha.1 hJ he
              · exact iha (by simp [Code.altsSize] at hsz; omega) ha.2 he
          exact hAlts alts (by simp [Code.size] at hm; omega) hcc.1 hev
    | ret a =>
      simp only [eval, Result.ofOption] at hev
      cases ha : a.eval ρ with
      | none => simp [ha] at hev
      | some w => simp only [ha, Result.ok.injEq] at hev; subst hev; exact evalArg_canonical hρ ha
    | tcall g as =>
      simp only [eval] at hev
      cases has : evalArgs ρ as with
      | none => simp [has] at hev
      | some vs => simp only [has] at hev; exact hCall g vs v (evalArgs_canonical hρ has) hev
    | trap => simp [eval] at hev

private theorem evalCall_canonical (P : Program) (hcan : allCtorsCanonical P = true) :
    ∀ (k : Nat),
      (∀ (c : Code) (ρ : Env) (J : List JEntry) (v : Val),
        EnvCanonical P ρ → codeCtorsCanonical P c = true →
        (∀ e ∈ J, EnvCanonical P e.env ∧ codeCtorsCanonical P e.body = true) →
        eval P k ρ J c = .ok v → ValCanonical P v) ∧
      (∀ (g : FunId) (vs : List Val) (v : Val),
        ArgsCanonical P vs → evalCall P k g vs = .ok v → ValCanonical P v) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs v, ArgsCanonical P vs → evalCall P 0 g vs = .ok v → ValCanonical P v := by
      intro g vs v _ h; simp only [evalCall] at h
      cases hfg : P.fun? g with
      | none => simp [hfg] at h
      | some fd => simp only [hfg] at h; split at h <;> cases h
    exact ⟨fun c ρ J v hρ hcc hJ hev =>
      eval_canonical_step P hcan 0 hCall (fun _ h => nomatch h) (c.size + jweight J) c ρ J v
        (Nat.le_refl _) hρ hcc hJ hev, hCall⟩
  | succ k ih =>
    have hCall : ∀ g vs v, ArgsCanonical P vs → evalCall P (k + 1) g vs = .ok v → ValCanonical P v := by
      intro g vs v hvs hev
      simp only [evalCall] at hev
      cases hfg : P.fun? g with
      | none => simp [hfg] at hev
      | some fd =>
        simp only [hfg] at hev
        split at hev
        · have hfcan : codeCtorsCanonical P fd.body = true := by
            simp only [allCtorsCanonical, Bool.and_eq_true] at hcan
            exact funsCtorsCanonical_get? hcan.2 hfg
          exact ih.1 fd.body (bindAll .leaf (fd.params.map (·.1)) vs) [] v
            (bindAll_canonical (envCanonical_leaf P) hvs) hfcan (fun _ hm => nomatch hm) hev
        · simp at hev
    exact ⟨fun c ρ J v hρ hcc hJ hev =>
      eval_canonical_step P hcan (k + 1) hCall (fun k0 hk => by cases hk; exact ih.1)
        (c.size + jweight J) c ρ J v (Nat.le_refl _) hρ hcc hJ hev, hCall⟩

/-! ## Stage 2: Soundness of `projHoistProg` -/

theorem projHoistProg_size (P : Program) : (projHoistProg P).size = P.size := by
  unfold projHoistProg; split <;> rfl

theorem projHoistProg_exports (P : Program) : (projHoistProg P).exports = P.exports := by
  unfold projHoistProg; split <;> rfl

theorem projHoistProg_ctors (P : Program) : (projHoistProg P).ctors = P.ctors := by
  unfold projHoistProg; split <;> rfl

theorem projHoistProg_known (P : Program) : (projHoistProg P).known = P.known := by
  unfold projHoistProg; split <;> rfl

private theorem projHoistProg_fun? {P : Program} (hcan : allCtorsCanonical P = true) (f : FunId) :
    (projHoistProg P).fun? f = (P.fun? f).map (projHoistFun P) := by
  unfold projHoistProg Program.fun?
  simp only [hcan, ↓reduceIte]
  exact nm_map_get? (projHoistFun P) P.funs f

private theorem foldl_hoist_le :
    ∀ (cands : List HoistCand) (pe : ProjEnv) (nv : Nat),
      nv ≤ (cands.foldl (fun (pe, n) (y, ck, idx) => ((n, y, ck, idx) :: pe, n + 1)) (pe, nv)).2
  | [], _, nv => Nat.le_refl nv
  | (y, ck, idx) :: rest, pe, nv => by
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_succ nv) (foldl_hoist_le rest ((nv, y, ck, idx) :: pe) (nv + 1))

private theorem projHoistCode_nextV_le_aux {P : Program} :
    ∀ (n : Nat) (c : Code) (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
      (v0 v1 : Nat) (c' : Code),
      c.size ≤ n → projHoistCode P cinfo penv al v0 c = (c', v1) → v0 ≤ v1 := by
  intro n; induction n with
  | zero => intro c _ _ _ _ _ _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c cinfo penv al v0 v1 c' hsz h
    cases c with
    | bind x r k =>
      have hk : k.size ≤ n := by simp [Code.size] at hsz; omega
      cases r with
      | proj y ck idx =>
        simp only [projHoistCode] at h
        cases hl : lookupProjExact (al.getD y y) ck idx penv with
        | some w =>
          simp only [hl] at h
          split at h
          · exact ihn k cinfo penv (al.insert x w) v0 v1 c' hk h
          · cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) v0 k with
            | mk k' v' => simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
        | none =>
          simp only [hl] at h
          let cinfo1 := if (x != al.getD y y) = true then addCInfoIfCanonical P (cinfoKill cinfo x) (al.getD y y) ck else cinfoKill cinfo x
          let penv2 := if (x != al.getD y y) = true then (x, al.getD y y, ck, idx) :: penvKill penv x else penvKill penv x
          cases h1 : projHoistCode P cinfo1 penv2 (al.erase x) v0 k with
          | mk k' v' =>
            simp only [cinfo1, penv2] at h1
            simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
      | ctor ci as =>
        simp only [projHoistCode] at h
        cases hm : matchCtorEta P cinfo penv ci (substVarArgs al as) with
        | some y =>
          simp only [hm] at h
          split at h
          · exact ihn k cinfo penv (al.insert x y) v0 v1 c' hk h
          · cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) v0 k with
            | mk k' v' => simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
        | none =>
          simp only [hm] at h
          let cinfo1 := if ((substVarArgs al as).length == ci.arity) = true then addCInfoIfCanonical P (cinfoKill cinfo x) x ci.key else cinfoKill cinfo x
          cases h1 : projHoistCode P cinfo1 (penvKill penv x) (al.erase x) v0 k with
          | mk k' v' =>
            simp only [cinfo1] at h1
            simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
      | call g as =>
        simp only [projHoistCode] at h
        generalize hfold :
          (collectHoistCode (callHoistCInfo cinfo x (substVarArgs al as)) (penvKill penv x) (al.erase x) [] k).reverse.foldl
            (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penvKill penv x, v0) = fp at h
        obtain ⟨peMid, vMid⟩ := fp
        have hle1 : v0 ≤ vMid := by
          have := foldl_hoist_le
            (collectHoistCode (callHoistCInfo cinfo x (substVarArgs al as)) (penvKill penv x) (al.erase x) [] k).reverse
            (penvKill penv x) v0
          rw [hfold] at this; exact this
        cases h1 : projHoistCode P (cinfoKill cinfo x) peMid (al.erase x) vMid k with
        | mk k' vEnd =>
          simp only [h1, Prod.mk.injEq] at h
          exact h.2 ▸ Nat.le_trans hle1 (ihn k _ _ _ vMid vEnd k' hk h1)
      | arg a =>
        simp only [projHoistCode] at h
        cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) v0 k with
        | mk k' v' => simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
      | prim op as =>
        simp only [projHoistCode] at h
        cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) v0 k with
        | mk k' v' => simp only [h1, Prod.mk.injEq] at h; exact h.2 ▸ ihn k _ _ _ v0 v' k' hk h1
    | jp j ps rec b k =>
      simp only [projHoistCode] at h
      let cands := if (jpHoistCInfo cinfo penv ps rec).isEmpty then [] else
        (collectHoistCode (jpHoistCInfo cinfo penv ps rec) (penvKillAll penv ps) (eraseAllVar al ps) [] b).reverse
      generalize hfold : cands.foldl (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penv, v0) = fp at h
      obtain ⟨peMid, vMid⟩ := fp
      have hle0 : v0 ≤ vMid := by
        have := foldl_hoist_le cands penv v0
        rw [hfold] at this; exact this
      cases h1 : projHoistCode P (cinfoKillAll cinfo ps) (penvKillAll peMid ps) (eraseAllVar al ps) vMid b with
      | mk b' v1' =>
        cases h2 : projHoistCode P cinfo peMid al v1' k with
        | mk k' v2' =>
          simp only [h1, h2, Prod.mk.injEq] at h
          exact h.2 ▸ Nat.le_trans hle0 (Nat.le_trans (ihn b _ _ _ vMid v1' b' (by simp [Code.size] at hsz; omega) h1)
            (ihn k _ _ _ v1' v2' k' (by simp [Code.size] at hsz; omega) h2))
    | case s alts d =>
      simp only [projHoistCode] at h
      have hAlts : ∀ (as : List Alt) (a0 a1 : Nat) (as' : List Alt),
          Code.altsSize as ≤ n → projHoistAlts P (al.getD s s) cinfo penv al a0 as = (as', a1) → a0 ≤ a1 := by
        intro as; induction as with
        | nil => intro a0 a1 _ _ ha; simp only [projHoistAlts, Prod.mk.injEq] at ha; omega
        | cons alt rest iha =>
          obtain ⟨ak, ab⟩ := alt
          intro a0 a1 _ hsza ha
          simp only [projHoistAlts] at ha
          cases h1 : projHoistCode P (addCInfoIfCanonical P cinfo (al.getD s s) ak) penv al a0 ab with
          | mk ab' va =>
            cases h2 : projHoistAlts P (al.getD s s) cinfo penv al va rest with
            | mk r' vr =>
              simp only [h1, h2, Prod.mk.injEq] at ha
              exact Nat.le_trans (ihn ab _ _ _ a0 va ab' (by simp [Code.altsSize] at hsza; omega) h1)
                (ha.2 ▸ iha va vr r' (by simp [Code.altsSize] at hsza; omega) h2)
      cases ha : projHoistAlts P (al.getD s s) cinfo penv al v0 alts with
      | mk alts' va =>
        cases hd : projHoistOpt P cinfo penv al va d with
        | mk d' vd =>
          simp only [ha, hd, Prod.mk.injEq] at h
          have h1 := hAlts alts v0 va alts' (by simp [Code.size] at hsz; omega) ha
          have h2 : va ≤ vd := by
            cases d with
            | none => simp only [projHoistOpt, Prod.mk.injEq] at hd; omega
            | some dc =>
              simp only [projHoistOpt] at hd
              cases h3 : projHoistCode P cinfo penv al va dc with
              | mk dc' vdc =>
                simp only [h3, Prod.mk.injEq] at hd
                exact hd.2 ▸ ihn dc _ _ _ va vdc dc' (by simp [Code.size, Code.optSize] at hsz; omega) h3
          omega
    | jmp _ _ | ret _ | tcall _ _ | trap =>
      simp only [projHoistCode, Prod.mk.injEq] at h; omega

private theorem projHoistCode_nextV_le {P : Program} {c : Code} {cinfo : CInfoEnv} {penv : ProjEnv}
    {al : Src.NatMap Var} {v0 v1 : Nat} {c' : Code}
    (h : projHoistCode P cinfo penv al v0 c = (c', v1)) : v0 ≤ v1 :=
  projHoistCode_nextV_le_aux c.size c cinfo penv al v0 v1 c' (Nat.le_refl _) h

/-! ### Stage 2 Invariants (`AlOk`, `PEnvOk2`, `CInfoOk`) -/

private def AlOk (al : Src.NatMap Var) (vOrig nextV : Nat) (c : Code) (ρ₁ ρ₂ : Env) : Prop :=
  (∀ z, z < vOrig → ρ₁.get? z = ρ₂.get? (al.getD z z)) ∧
  (∀ z w, al.get? z = some w → w < nextV ∧ varNotBound w c = true)

private def PEnvOk2 (P : Program) (penv : ProjEnv) (nextV : Nat) (ρ₂ : Env) : Prop :=
  ∀ w y ck idx, (w, y, ck, idx) ∈ penv →
    w < nextV ∧ y < nextV ∧
    ∃ v, ρ₂.get? w = some v ∧ evalRhs P ρ₂ (.proj y ck idx) = .ok v

private def CInfoOk (P : Program) (cinfo : CInfoEnv) (nextV : Nat) (ρ₂ : Env) : Prop :=
  ∀ y ck ar, (y, ck, ar) ∈ cinfo →
    y < nextV ∧
    ∃ ci fs, ρ₂.get? y = some (.ctor ci fs) ∧ ci.key = ck ∧ P.ctorInfo? ck = some ci ∧ fs.length = ar

private theorem alOk_mono {al : Src.NatMap Var} {vOrig nv1 nv2 : Nat} {c : Code} {ρ₁ ρ₂ : Env}
    (h : AlOk al vOrig nv1 c ρ₁ ρ₂) (hle : nv1 ≤ nv2) : AlOk al vOrig nv2 c ρ₁ ρ₂ :=
  ⟨h.1, fun z w hg => let ⟨hw, hnb⟩ := h.2 z w hg; ⟨Nat.lt_of_lt_of_le hw hle, hnb⟩⟩

private theorem penvOk2_mono {P : Program} {penv : ProjEnv} {nv1 nv2 : Nat} {ρ₂ : Env}
    (h : PEnvOk2 P penv nv1 ρ₂) (hle : nv1 ≤ nv2) : PEnvOk2 P penv nv2 ρ₂ :=
  fun w y ck idx hm =>
    let ⟨hw, hy, hv⟩ := h w y ck idx hm
    ⟨Nat.lt_of_lt_of_le hw hle, Nat.lt_of_lt_of_le hy hle, hv⟩

private theorem cinfoOk_mono {P : Program} {cinfo : CInfoEnv} {nv1 nv2 : Nat} {ρ₂ : Env}
    (h : CInfoOk P cinfo nv1 ρ₂) (hle : nv1 ≤ nv2) : CInfoOk P cinfo nv2 ρ₂ :=
  fun y ck ar hm =>
    let ⟨hy, hci⟩ := h y ck ar hm
    ⟨Nat.lt_of_lt_of_le hy hle, hci⟩

private theorem lookupProjExact_mem {y : Var} {ck : Key.CtorKey} {idx : Nat} {w : Var} :
    ∀ {penv : ProjEnv}, lookupProjExact y ck idx penv = some w → (w, y, ck, idx) ∈ penv
  | [], h => by simp [lookupProjExact] at h
  | (w0, y0, ck0, idx0) :: rest, h => by
    simp only [lookupProjExact] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
      simp only [Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupProjExact_mem h)

private theorem lookupCInfo_mem {y : Var} {ck : Key.CtorKey} {ar : Nat} :
    ∀ {cinfo : CInfoEnv}, lookupCInfo y cinfo = some (ck, ar) → (y, ck, ar) ∈ cinfo
  | [], h => by simp [lookupCInfo] at h
  | (y0, ck0, ar0) :: rest, h => by
    simp only [lookupCInfo] at h
    split at h
    · next heq =>
      simp only [beq_iff_eq] at heq; subst heq
      injection h with hp; cases hp; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupCInfo_mem h)

private theorem cinfoOk_kill {P : Program} {cinfo : CInfoEnv} {nv : Nat} {ρ₂ : Env}
    (h : CInfoOk P cinfo nv ρ₂) (x : Var) (v : Val) :
    CInfoOk P (cinfoKill cinfo x) nv (ρ₂.insert x v) := by
  intro y ck ar hm
  simp only [cinfoKill, List.mem_filter, bne_iff_ne] at hm
  obtain ⟨hm0, hyx⟩ := hm
  obtain ⟨hy, ci, fs, hρy, hkey, hci, hlen⟩ := h y ck ar hm0
  exact ⟨hy, ci, fs, by rw [nm_get?_insert_ne hyx]; exact hρy, hkey, hci, hlen⟩

private theorem cinfoOk_killAll {P : Program} {cinfo : CInfoEnv} {nv : Nat}
    {ps : List Var} {vs : List Val} {ρ₂ : Env}
    (h : CInfoOk P cinfo nv ρ₂) :
    CInfoOk P (cinfoKillAll cinfo ps) nv (bindAll ρ₂ ps vs) := by
  intro y ck ar hm
  simp only [cinfoKillAll, List.mem_filter, Bool.not_eq_true'] at hm
  obtain ⟨hm0, hnp⟩ := hm
  obtain ⟨hy, ci, fs, hρy, hkey, hci, hlen⟩ := h y ck ar hm0
  exact ⟨hy, ci, fs, by rw [bindAll_get?_not_mem hnp]; exact hρy, hkey, hci, hlen⟩

private theorem penvOk2_kill {P : Program} {penv : ProjEnv} {nv : Nat} {ρ₂ : Env}
    (h : PEnvOk2 P penv nv ρ₂) (x : Var) (v : Val) :
    PEnvOk2 P (penvKill penv x) nv (ρ₂.insert x v) := by
  intro w y ck idx hm
  simp only [penvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hm
  obtain ⟨hm0, hwx, hyx⟩ := hm
  obtain ⟨hw, hy, val, hρw, hproj⟩ := h w y ck idx hm0
  refine ⟨hw, hy, val, by rw [nm_get?_insert_ne hwx]; exact hρw, ?_⟩
  simpa [evalRhs, nm_get?_insert_ne hyx] using hproj

private theorem penvOk2_killAll {P : Program} {penv : ProjEnv} {nv : Nat}
    {ps : List Var} {vs : List Val} {ρ₂ : Env}
    (h : PEnvOk2 P penv nv ρ₂) :
    PEnvOk2 P (penvKillAll penv ps) nv (bindAll ρ₂ ps vs) := by
  intro w y ck idx hm
  simp only [penvKillAll, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨hm0, hwp, hyp⟩ := hm
  obtain ⟨hw, hy, val, hρw, hproj⟩ := h w y ck idx hm0
  refine ⟨hw, hy, val, by rw [bindAll_get?_not_mem hwp]; exact hρw, ?_⟩
  simpa [evalRhs, bindAll_get?_not_mem hyp] using hproj

private theorem addCInfoIfCanonical_ok {P : Program} {cinfo : CInfoEnv} {nv : Nat} {ρ₂ : Env}
    (h : CInfoOk P cinfo nv ρ₂) {y : Var} {ck : Key.CtorKey} {vy : Val} {fs : List Val}
    (hylt : y < nv) (hρy : ρ₂.get? y = some vy) (hcan : ValCanonical P vy)
    (hasCtor : vy.asCtor P.known = some (ck, fs)) :
    CInfoOk P (addCInfoIfCanonical P cinfo y ck) nv ρ₂ := by
  unfold addCInfoIfCanonical
  split
  · exact h
  · next hnot =>
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
    obtain ⟨⟨hneArr, hneZero⟩, hneSucc⟩ := hnot
    cases hci : P.ctorInfo? ck with
    | none => exact h
    | some ci =>
      dsimp only; split
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        intro z ck' ar' hm
        rcases List.mem_cons.mp hm with heq | htail
        · cases heq
          refine ⟨hylt, ci, fs, ?_, hcond.1, hci, ?_⟩
          cases vy with
          | lit l =>
            cases l with
            | str _ => simp [Val.asCtor] at hasCtor
            | nat n =>
              cases n with
              | zero =>
                simp only [Val.asCtor] at hasCtor
                cases hnz : P.known.natZero with
                | none => simp [hnz] at hasCtor
                | some zk =>
                  simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  exact absurd (hnz.trans (congrArg some hasCtor.1)) hneZero
              | succ n' =>
                simp only [Val.asCtor] at hasCtor
                cases hns : P.known.natSucc with
                | none => simp [hns] at hasCtor
                | some sk =>
                  simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  exact absurd (hns.trans (congrArg some hasCtor.1)) hneSucc
          | erased => simp [Val.asCtor] at hasCtor
          | ctor cy fs' =>
            simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
            obtain ⟨hcyKey, rfl⟩ := hasCtor
            cases hcan with
            | ctor hlen hor _ =>
              rcases hor with harr | hinfo
              · exact absurd (hcyKey.symm.trans harr) hneArr
              · rw [hcyKey] at hinfo
                have hcyEq : cy = ci := Option.some.inj (hinfo.symm.trans hci)
                subst hcyEq
                exact hρy
          -- second field: `fs.length = ci.arity`
          cases vy with
          | lit l =>
            cases l with
            | str _ => simp [Val.asCtor] at hasCtor
            | nat n =>
              cases n with
              | zero =>
                simp only [Val.asCtor] at hasCtor
                cases hnz : P.known.natZero with
                | none => simp [hnz] at hasCtor
                | some zk =>
                  simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  exact absurd (hnz.trans (congrArg some hasCtor.1)) hneZero
              | succ n' =>
                simp only [Val.asCtor] at hasCtor
                cases hns : P.known.natSucc with
                | none => simp [hns] at hasCtor
                | some sk =>
                  simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasCtor
                  exact absurd (hns.trans (congrArg some hasCtor.1)) hneSucc
          | erased => simp [Val.asCtor] at hasCtor
          | ctor cy fs' =>
            simp only [Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasCtor
            obtain ⟨hcyKey, rfl⟩ := hasCtor
            cases hcan with
            | ctor hlen hor _ =>
              rcases hor with harr | hinfo
              · exact absurd (hcyKey.symm.trans harr) hneArr
              · rw [hcyKey] at hinfo
                have hcyEq : cy = ci := Option.some.inj (hinfo.symm.trans hci)
                subst hcyEq
                exact hlen
        · exact h z ck' ar' (List.mem_filter.mp htail).1
      · exact h

private theorem findCtorEta_mem {penv : ProjEnv} {ci : CtorInfo} {as' : List Arg} {y : Var} :
    ∀ {cinfo : CInfoEnv}, findCtorEta penv ci as' cinfo = some y →
      (y, ci.key, ci.arity) ∈ cinfo ∧ argsMatchProjFields penv y ci.key 0 as' = true
  | [], h => by simp [findCtorEta] at h
  | (y0, ck0, ar0) :: rest, h => by
    simp only [findCtorEta] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hm⟩ := hcond
      simp only [Option.some.injEq] at h; subst h
      exact ⟨List.mem_cons_self, hm⟩
    · obtain ⟨hmem, hm⟩ := findCtorEta_mem h
      exact ⟨List.mem_cons_of_mem _ hmem, hm⟩

private theorem argsMatchProjFields_eval {P : Program} {penv : ProjEnv} {nv : Nat} {ρ₂ : Env}
    (hPE : PEnvOk2 P penv nv ρ₂) {y : Var} {ci : CtorInfo} {fs : List Val}
    (hρy : ρ₂.get? y = some (.ctor ci fs)) :
    ∀ (idx : Nat) (as : List Arg),
      argsMatchProjFields penv y ci.key idx as = true →
      idx + as.length = fs.length →
      evalArgs ρ₂ as = some (fs.drop idx)
  | idx, [], _, hlen => by
    have hEq : idx = fs.length := by simpa using hlen
    subst hEq; simp [evalArgs]
  | idx, a :: rest, hm, hlen => by
    cases a with
    | lit _ | erased => simp [argsMatchProjFields] at hm
    | var w =>
      simp only [argsMatchProjFields, Bool.and_eq_true] at hm
      obtain ⟨hany, hrest⟩ := hm
      rw [List.any_eq_true] at hany
      obtain ⟨⟨w', y', ck', idx'⟩, hmem, heqs⟩ := hany
      simp only [Bool.and_eq_true, beq_iff_eq] at heqs
      obtain ⟨⟨⟨hwEq, hyEq⟩, hckEq⟩, hidxEq⟩ := heqs
      rw [hwEq, hyEq, hckEq, hidxEq] at hmem
      obtain ⟨_, _, val, hρw, hproj⟩ := hPE w y ci.key idx hmem
      simp only [evalRhs, hρy, Val.asCtor, ↓reduceIte] at hproj
      have hidxLt : idx < fs.length := by simp only [List.length_cons] at hlen; omega
      have hfsGet : fs[idx]? = some val := by
        cases hfg : fs[idx]? with
        | none => simp [hfg, Result.ofOption] at hproj
        | some v0 =>
          simp only [hfg, Result.ofOption, Result.ok.injEq] at hproj
          rw [hproj]
      have hvalEq : fs[idx] = val := by
        rw [List.getElem?_eq_getElem hidxLt] at hfsGet
        exact Option.some.inj hfsGet
      have htail := argsMatchProjFields_eval hPE hρy (idx + 1) rest hrest
        (by simp only [List.length_cons] at hlen; omega)
      simp only [evalArgs, Arg.eval, hρw, htail]
      rw [List.drop_eq_getElem_cons hidxLt, hvalEq]

private theorem matchCtorEta_sound {P : Program} {cinfo : CInfoEnv} {penv : ProjEnv} {nv : Nat}
    {ρ₂ : Env} (hPE : PEnvOk2 P penv nv ρ₂) (hCI : CInfoOk P cinfo nv ρ₂)
    {ci : CtorInfo} {as' : List Arg} {y : Var}
    (hm : matchCtorEta P cinfo penv ci as' = some y) :
    y < nv ∧
    ∃ fs, ρ₂.get? y = some (.ctor ci fs) ∧ fs.length = ci.arity ∧ evalArgs ρ₂ as' = some fs := by
  unfold matchCtorEta at hm
  split at hm
  · next hcond =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨⟨⟨hasLen, _⟩, _⟩, _⟩, _⟩, hciInfo⟩ := hcond
    obtain ⟨hmemCI, hfields⟩ := findCtorEta_mem hm
    obtain ⟨hyLt, ci', fs, hρy, hkey', hciInfo', hfsLen⟩ := hCI y ci.key ci.arity hmemCI
    have hciEq : ci' = ci := Option.some.inj (hciInfo'.symm.trans hciInfo)
    subst hciEq
    have hev := argsMatchProjFields_eval hPE hρy 0 as' hfields (by omega)
    simp only [List.drop_zero] at hev
    exact ⟨hyLt, fs, hρy, hfsLen, hev⟩
  · cases hm

private theorem evalArg_alOk {al : Src.NatMap Var} {vOrig nv : Nat} {c : Code} {ρ₁ ρ₂ : Env}
    (hAl : AlOk al vOrig nv c ρ₁ ρ₂) {a : Arg} (hb : jpVarBoundArg a ≤ vOrig) :
    (substVarArg al a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | lit _ | erased => rfl
  | var x =>
    simp only [jpVarBoundArg] at hb
    simp only [substVarArg, Arg.eval]
    exact (hAl.1 x (Nat.lt_of_succ_le hb)).symm

private theorem evalArgs_alOk {al : Src.NatMap Var} {vOrig nv : Nat} {c : Code} {ρ₁ ρ₂ : Env}
    (hAl : AlOk al vOrig nv c ρ₁ ρ₂) :
    ∀ {as : List Arg}, jpVarBoundArgs as ≤ vOrig → evalArgs ρ₂ (substVarArgs al as) = evalArgs ρ₁ as
  | [], _ => rfl
  | a :: rest, hb => by
    simp only [jpVarBoundArgs, Nat.max_le] at hb
    simp only [substVarArgs, evalArgs, evalArg_alOk hAl hb.1, evalArgs_alOk hAl hb.2]

private theorem evalRhs_alOk {P : Program} {al : Src.NatMap Var} {vOrig nv : Nat} {c : Code} {ρ₁ ρ₂ : Env}
    (hAl : AlOk al vOrig nv c ρ₁ ρ₂) {r : Rhs} (hb : jpVarBoundRhs r ≤ vOrig) :
    evalRhs P ρ₂ (substVarRhs al r) = evalRhs P ρ₁ r := by
  cases r with
  | arg a => simp only [substVarRhs, evalRhs, evalArg_alOk hAl hb]
  | ctor ci as => simp only [substVarRhs, evalRhs, evalArgs_alOk hAl hb]
  | prim op as => simp only [substVarRhs, evalRhs, evalArgs_alOk hAl hb]
  | proj y ck idx =>
    simp only [jpVarBoundRhs] at hb
    simp only [substVarRhs, evalRhs, (hAl.1 y (Nat.lt_of_succ_le hb)).symm]
  | call _ _ => rfl

private theorem alOk_bind_erase {al : Src.NatMap Var} {vOrig nv : Nat} {x : Var} {r : Rhs} {k : Code}
    {ρ₁ ρ₂ : Env} (hAl : AlOk al vOrig nv (.bind x r k) ρ₁ ρ₂) (v : Val) :
    AlOk (al.erase x) vOrig nv k (ρ₁.insert x v) (ρ₂.insert x v) := by
  refine ⟨fun z hz => ?_, fun z w hg => ?_⟩
  · by_cases hzx : z = x
    · subst hzx; simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, nm_get?_insert_self]
    · rw [nm_get?_insert_ne hzx]
      have hge : (al.erase x).getD z z = al.getD z z := by simp only [Src.NatMap.getD, nm_get?_erase_ne hzx]
      rw [hge]
      have hneX : al.getD z z ≠ x := by
        simp only [Src.NatMap.getD]
        cases hg : al.get? z with
        | none => simp only [Option.getD_none]; exact hzx
        | some w =>
          have ⟨_, hnb⟩ := hAl.2 z w hg
          simp only [varNotBound, Bool.and_eq_true, bne_iff_ne] at hnb
          simp only [Option.getD_some]; exact Ne.symm hnb.1
      rw [nm_get?_insert_ne hneX]; exact hAl.1 z hz
  · by_cases hzx : z = x
    · subst hzx; simp [nm_get?_erase_self] at hg
    · rw [nm_get?_erase_ne hzx] at hg
      have ⟨hw, hnb⟩ := hAl.2 z w hg
      simp only [varNotBound, Bool.and_eq_true] at hnb
      exact ⟨hw, hnb.2⟩

private theorem alOk_jp_body {vOrig nv : Nat} {b : Code} :
    ∀ {ps : List Var} {vs : List Val} {al : Src.NatMap Var} {ρ₁ ρ₂ : Env},
      vs.length = ps.length →
      (∀ z, z < vOrig → ρ₁.get? z = ρ₂.get? (al.getD z z)) →
      (∀ z w, al.get? z = some w → w < nv ∧ ps.contains w = false ∧ varNotBound w b = true) →
      AlOk (eraseAllVar al ps) vOrig nv b (bindAll ρ₁ ps vs) (bindAll ρ₂ ps vs) := by
  intro ps; induction ps with
  | nil =>
    intro vs al ρ₁ ρ₂ _ h1 h2
    exact ⟨h1, fun z w hg => let ⟨hw, _, hnb⟩ := h2 z w hg; ⟨hw, hnb⟩⟩
  | cons q qs ih =>
    intro vs al ρ₁ ρ₂ hlen h1 h2
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [eraseAllVar, bindAll]
      apply ih (by simpa using hlen)
      · intro z hz
        by_cases hzq : z = q
        · subst hzq; simp only [Src.NatMap.getD, nm_get?_erase_self, Option.getD_none, nm_get?_insert_self]
        · rw [nm_get?_insert_ne hzq]
          have hge : (al.erase q).getD z z = al.getD z z := by simp only [Src.NatMap.getD, nm_get?_erase_ne hzq]
          rw [hge]
          have hneQ : al.getD z z ≠ q := by
            simp only [Src.NatMap.getD]
            cases hg : al.get? z with
            | none => simp only [Option.getD_none]; exact hzq
            | some w =>
              have ⟨_, hnp, _⟩ := h2 z w hg
              simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnp
              simp only [Option.getD_some]; exact hnp.1
          rw [nm_get?_insert_ne hneQ]; exact h1 z hz
      · intro z w hg
        by_cases hzq : z = q
        · subst hzq; simp [nm_get?_erase_self] at hg
        · rw [nm_get?_erase_ne hzq] at hg
          have ⟨hw, hnp, hnb⟩ := h2 z w hg
          simp only [List.contains_cons, Bool.or_eq_false_iff] at hnp
          exact ⟨hw, hnp.2, hnb⟩

private theorem collectHoistCode_sound_aux {cinfo : CInfoEnv} :
    ∀ (n : Nat) (c : Code) (ci0 : CInfoEnv) (pe : ProjEnv) (al : Src.NatMap Var) (acc : List HoistCand),
      c.size ≤ n →
      (∀ y ck ar, (y, ck, ar) ∈ ci0 → (y, ck, ar) ∈ cinfo) →
      (∀ y ck idx, (y, ck, idx) ∈ acc → ∃ ar, (y, ck, ar) ∈ cinfo ∧ idx < ar) →
      ∀ y ck idx, (y, ck, idx) ∈ collectHoistCode ci0 pe al acc c →
        ∃ ar, (y, ck, ar) ∈ cinfo ∧ idx < ar := by
  intro n; induction n with
  | zero => intro c _ _ _ _ hsz; cases c <;> simp [Code.size] at hsz
  | succ n ihn =>
    intro c ci0 pe al acc hsz hSub hAcc y ck idx hm
    cases c with
    | bind x r k =>
      have hk : k.size ≤ n := by simp [Code.size] at hsz; omega
      cases r with
      | proj y0 ck0 idx0 =>
        simp only [collectHoistCode] at hm
        refine ihn k (cinfoKill ci0 x) (penvKill pe x) (al.erase x) _ hk
          (fun a b c h => hSub a b c (List.mem_filter.mp h).1) ?_ y ck idx hm
        intro a b d ha
        split at ha
        · cases hl : lookupCInfo (al.getD y0 y0) ci0 with
          | none => simp only [hl] at ha; exact hAcc a b d ha
          | some p =>
            obtain ⟨ck', ar⟩ := p; simp only [hl] at ha
            split at ha
            · next hcond =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
              rcases List.mem_cons.mp ha with heq | ht
              · cases heq; exact ⟨ar, hSub _ _ _ (hcond.1 ▸ lookupCInfo_mem hl), hcond.2⟩
              · exact hAcc a b d ht
            · exact hAcc a b d ha
        · exact hAcc a b d ha
      | arg _ | ctor _ _ | prim _ _ | call _ _ =>
        simp only [collectHoistCode] at hm
        exact ihn k (cinfoKill ci0 x) (penvKill pe x) (al.erase x) acc hk
          (fun a b c h => hSub a b c (List.mem_filter.mp h).1) hAcc y ck idx hm
    | jp _ ps _ b k =>
      simp only [collectHoistCode] at hm
      have hAcc1 := ihn b (cinfoKillAll ci0 ps) (penvKillAll pe ps) (eraseAllVar al ps) acc
        (by simp [Code.size] at hsz; omega)
        (fun a b c h => hSub a b c (List.mem_filter.mp h).1) hAcc
      exact ihn k ci0 pe al _ (by simp [Code.size] at hsz; omega) hSub hAcc1 y ck idx hm
    | case _ alts d =>
      simp only [collectHoistCode] at hm
      have hAlts : ∀ (as : List Alt) (acc0 : List HoistCand),
          Code.altsSize as ≤ n →
          (∀ a b c, (a, b, c) ∈ acc0 → ∃ ar, (a, b, ar) ∈ cinfo ∧ c < ar) →
          ∀ a b c, (a, b, c) ∈ collectHoistAlts ci0 pe al acc0 as →
            ∃ ar, (a, b, ar) ∈ cinfo ∧ c < ar := by
        intro as; induction as with
        | nil => intro _ _ h0 a b c h; exact h0 a b c h
        | cons alt rest iha =>
          obtain ⟨_, ab⟩ := alt
          intro acc0 hsza h0 a b c h
          simp only [collectHoistAlts] at h
          exact iha _ (by simp [Code.altsSize] at hsza; omega)
            (ihn ab ci0 pe al acc0 (by simp [Code.altsSize] at hsza; omega) hSub h0) a b c h
      have hAcc1 := hAlts alts acc (by simp [Code.size] at hsz; omega) hAcc
      cases d with
      | none => exact hAcc1 y ck idx hm
      | some dc => exact ihn dc ci0 pe al _ (by simp [Code.size, Code.optSize] at hsz; omega) hSub hAcc1 y ck idx hm
    | jmp _ _ | ret _ | tcall _ _ | trap => exact hAcc y ck idx hm

private theorem collectHoistCode_sound {cinfo : CInfoEnv} {pe : ProjEnv} {al : Src.NatMap Var} {c : Code}
    {y : Var} {ck : Key.CtorKey} {idx : Nat}
    (hm : (y, ck, idx) ∈ (collectHoistCode cinfo pe al [] c).reverse) :
    ∃ ar, (y, ck, ar) ∈ cinfo ∧ idx < ar :=
  collectHoistCode_sound_aux c.size c cinfo pe al [] (Nat.le_refl _) (fun _ _ _ h => h)
    (fun _ _ _ h => nomatch h) y ck idx (List.mem_reverse.mp hm)

private theorem eval_wrapHoistedProjs_jp (Q P : Program)
    (hctors : Q.ctors = P.ctors) (hknown : Q.known = P.known)
    (k : Nat) (J : List JEntry) (tail : Code) :
    ∀ (cands : List HoistCand) (nv : Nat) (pe0 : ProjEnv) (ρ : Env),
      (∀ y ck idx, (y, ck, idx) ∈ cands →
        y < nv ∧ ∃ ci fs, ρ.get? y = some (.ctor ci fs) ∧ ci.key = ck ∧ idx < fs.length) →
      PEnvOk2 P pe0 nv ρ →
      let fp := cands.foldl (fun (pe, n) (y, ck, idx) => ((n, y, ck, idx) :: pe, n + 1)) (pe0, nv)
      ∃ ρ',
        (∀ z < nv, ρ'.get? z = ρ.get? z) ∧
        nv ≤ fp.2 ∧
        PEnvOk2 P fp.1 fp.2 ρ' ∧
        eval Q k ρ J (wrapHoistedProjs cands nv tail) = eval Q k ρ' J tail := by
  intro cands; induction cands with
  | nil =>
    intro nv pe0 ρ _ hPE
    exact ⟨ρ, fun _ _ => rfl, Nat.le_refl _, hPE, rfl⟩
  | cons cand rest ih =>
    obtain ⟨y, ck, idx⟩ := cand
    intro nv pe0 ρ hCands hPE
    obtain ⟨hylt, ci, fs, hρy, hkey, hidxLt⟩ := hCands y ck idx List.mem_cons_self
    have hv : ∃ v, fs[idx]? = some v := ⟨fs[idx], getElem?_pos fs idx hidxLt⟩
    obtain ⟨v, hvi⟩ := hv
    have hProjP : evalRhs P ρ (.proj y ck idx) = .ok v := by
      simp only [evalRhs, hρy, Val.asCtor, hkey, ↓reduceIte, hvi, Result.ofOption]
    have hProjQ : evalRhs Q ρ (.proj y ck idx) = .ok v := by
      rw [evalRhs_same_meta hctors hknown]; exact hProjP
    have hStep : eval Q k ρ J (wrapHoistedProjs ((y, ck, idx) :: rest) nv tail) =
        eval Q k (ρ.insert nv v) J (wrapHoistedProjs rest (nv + 1) tail) := by
      simp only [wrapHoistedProjs, eval, hProjQ]
    have hCands' : ∀ y' ck' idx', (y', ck', idx') ∈ rest →
        y' < nv + 1 ∧
        ∃ ci' fs', (ρ.insert nv v).get? y' = some (.ctor ci' fs') ∧ ci'.key = ck' ∧ idx' < fs'.length := by
      intro y' ck' idx' hm
      obtain ⟨hylt', ci', fs', hρy', hkey', hidx'⟩ := hCands y' ck' idx' (List.mem_cons_of_mem _ hm)
      exact ⟨Nat.lt_succ_of_lt hylt', ci', fs',
        by rw [nm_get?_insert_ne (Nat.ne_of_lt hylt')]; exact hρy', hkey', hidx'⟩
    have hPE' : PEnvOk2 P ((nv, y, ck, idx) :: pe0) (nv + 1) (ρ.insert nv v) := by
      intro w0 y0 ck0 idx0 hm
      rcases List.mem_cons.mp hm with heq | htail
      · cases heq
        refine ⟨Nat.lt_succ_self nv, Nat.lt_succ_of_lt hylt, v, nm_get?_insert_self ρ nv v, ?_⟩
        simpa [evalRhs, nm_get?_insert_ne (Nat.ne_of_lt hylt)] using hProjP
      · obtain ⟨hw0, hy0, v0, hρw0, hpr0⟩ := hPE w0 y0 ck0 idx0 htail
        refine ⟨Nat.lt_succ_of_lt hw0, Nat.lt_succ_of_lt hy0, v0,
          by rw [nm_get?_insert_ne (Nat.ne_of_lt hw0)]; exact hρw0, ?_⟩
        simpa [evalRhs, nm_get?_insert_ne (Nat.ne_of_lt hy0)] using hpr0
    obtain ⟨ρ', hAg, hle, hPEEnd, hEv⟩ :=
      ih (nv + 1) ((nv, y, ck, idx) :: pe0) (ρ.insert nv v) hCands' hPE'
    refine ⟨ρ', fun z hz => ?_, Nat.le_trans (Nat.le_succ nv) hle, hPEEnd, hStep.trans hEv⟩
    rw [hAg z (Nat.lt_succ_of_lt hz), nm_get?_insert_ne (Nat.ne_of_lt hz)]

private theorem eval_wrapHoistedProjs (Q P : Program)
    (hctors : Q.ctors = P.ctors) (hknown : Q.known = P.known)
    (k : Nat) (J : List JEntry) (tail : Code) (x : Var) :
    ∀ (cands : List HoistCand) (nv : Nat) (pe0 : ProjEnv) (ρ : Env),
      x < nv →
      (∀ y ck idx, (y, ck, idx) ∈ cands →
        y < nv ∧ y ≠ x ∧ ∃ ci fs, ρ.get? y = some (.ctor ci fs) ∧ ci.key = ck ∧ idx < fs.length) →
      PEnvOk2 P pe0 nv ρ →
      (∀ w y ck idx, (w, y, ck, idx) ∈ pe0 → w ≠ x ∧ y ≠ x) →
      let fp := cands.foldl (fun (pe, n) (y, ck, idx) => ((n, y, ck, idx) :: pe, n + 1)) (pe0, nv)
      ∃ ρ',
        (∀ z < nv, ρ'.get? z = ρ.get? z) ∧
        nv ≤ fp.2 ∧
        PEnvOk2 P fp.1 fp.2 ρ' ∧
        (∀ w y ck idx, (w, y, ck, idx) ∈ fp.1 → w ≠ x ∧ y ≠ x) ∧
        eval Q k ρ J (wrapHoistedProjs cands nv tail) = eval Q k ρ' J tail := by
  intro cands; induction cands with
  | nil =>
    intro nv pe0 ρ _ _ hPE hNeX
    exact ⟨ρ, fun _ _ => rfl, Nat.le_refl _, hPE, hNeX, rfl⟩
  | cons cand rest ih =>
    obtain ⟨y, ck, idx⟩ := cand
    intro nv pe0 ρ hxlt hCands hPE hNeX
    obtain ⟨hylt, hyneX, ci, fs, hρy, hkey, hidxLt⟩ := hCands y ck idx List.mem_cons_self
    have hv : ∃ v, fs[idx]? = some v := ⟨fs[idx], getElem?_pos fs idx hidxLt⟩
    obtain ⟨v, hvi⟩ := hv
    have hProjP : evalRhs P ρ (.proj y ck idx) = .ok v := by
      simp only [evalRhs, hρy, Val.asCtor, hkey, ↓reduceIte, hvi, Result.ofOption]
    have hProjQ : evalRhs Q ρ (.proj y ck idx) = .ok v := by
      rw [evalRhs_same_meta hctors hknown]; exact hProjP
    have hStep : eval Q k ρ J (wrapHoistedProjs ((y, ck, idx) :: rest) nv tail) =
        eval Q k (ρ.insert nv v) J (wrapHoistedProjs rest (nv + 1) tail) := by
      simp only [wrapHoistedProjs, eval, hProjQ]
    have hCands' : ∀ y' ck' idx', (y', ck', idx') ∈ rest →
        y' < nv + 1 ∧ y' ≠ x ∧
        ∃ ci' fs', (ρ.insert nv v).get? y' = some (.ctor ci' fs') ∧ ci'.key = ck' ∧ idx' < fs'.length := by
      intro y' ck' idx' hm
      obtain ⟨hylt', hyneX', ci', fs', hρy', hkey', hidx'⟩ := hCands y' ck' idx' (List.mem_cons_of_mem _ hm)
      exact ⟨Nat.lt_succ_of_lt hylt', hyneX', ci', fs',
        by rw [nm_get?_insert_ne (Nat.ne_of_lt hylt')]; exact hρy', hkey', hidx'⟩
    have hPE' : PEnvOk2 P ((nv, y, ck, idx) :: pe0) (nv + 1) (ρ.insert nv v) := by
      intro w0 y0 ck0 idx0 hm
      rcases List.mem_cons.mp hm with heq | htail
      · cases heq
        refine ⟨Nat.lt_succ_self nv, Nat.lt_succ_of_lt hylt, v, nm_get?_insert_self ρ nv v, ?_⟩
        simpa [evalRhs, nm_get?_insert_ne (Nat.ne_of_lt hylt)] using hProjP
      · obtain ⟨hw0, hy0, v0, hρw0, hpr0⟩ := hPE w0 y0 ck0 idx0 htail
        refine ⟨Nat.lt_succ_of_lt hw0, Nat.lt_succ_of_lt hy0, v0,
          by rw [nm_get?_insert_ne (Nat.ne_of_lt hw0)]; exact hρw0, ?_⟩
        simpa [evalRhs, nm_get?_insert_ne (Nat.ne_of_lt hy0)] using hpr0
    have hNeX' : ∀ w0 y0 ck0 idx0, (w0, y0, ck0, idx0) ∈ ((nv, y, ck, idx) :: pe0) → w0 ≠ x ∧ y0 ≠ x := by
      intro w0 y0 ck0 idx0 hm
      rcases List.mem_cons.mp hm with heq | htail
      · cases heq; exact ⟨Nat.ne_of_gt hxlt, hyneX⟩
      · exact hNeX w0 y0 ck0 idx0 htail
    obtain ⟨ρ', hAg, hle, hPEEnd, hNeXEnd, hEv⟩ :=
      ih (nv + 1) ((nv, y, ck, idx) :: pe0) (ρ.insert nv v) (Nat.lt_succ_of_lt hxlt) hCands' hPE' hNeX'
    refine ⟨ρ', fun z hz => ?_, Nat.le_trans (Nat.le_succ nv) hle, hPEEnd, hNeXEnd, hStep.trans hEv⟩
    rw [hAg z (Nat.lt_succ_of_lt hz), nm_get?_insert_ne (Nat.ne_of_lt hz)]

private theorem evalArgs_agree_lt {nv : Nat} {ρ₁ ρ₂ : Env}
    (hAg : ∀ z < nv, ρ₁.get? z = ρ₂.get? z) :
    ∀ {as : List Arg}, jpVarBoundArgs as ≤ nv → evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: rest, hb => by
    simp only [jpVarBoundArgs, Nat.max_le] at hb
    have ha : a.eval ρ₁ = a.eval ρ₂ := by
      cases a with
      | lit _ | erased => rfl
      | var z => exact hAg z (Nat.lt_of_succ_le hb.1)
    simp only [evalArgs, ha, evalArgs_agree_lt hAg hb.2]

private theorem jpVarBoundArgs_subst_lt {al : Src.NatMap Var} {vOrig nv : Nat}
    (hle : vOrig ≤ nv) (hal : ∀ z w, al.get? z = some w → w < nv) :
    ∀ {as : List Arg}, jpVarBoundArgs as ≤ vOrig → jpVarBoundArgs (substVarArgs al as) ≤ nv
  | [], _ => Nat.zero_le _
  | a :: rest, hb => by
    simp only [jpVarBoundArgs, Nat.max_le] at hb
    simp only [substVarArgs, jpVarBoundArgs, Nat.max_le]
    refine ⟨?_, jpVarBoundArgs_subst_lt hle hal hb.2⟩
    cases a with
    | lit _ | erased => exact Nat.zero_le _
    | var x =>
      simp only [substVarArg, Src.NatMap.getD]
      cases hg : al.get? x with
      | none => simp only [Option.getD_none, jpVarBoundArg]; exact Nat.le_trans hb.1 hle
      | some w => simp only [Option.getD_some, jpVarBoundArg]; exact hal x w hg

private def JProjHoist (P : Program) (e₁ e₂ : JEntry) : Prop :=
  e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.isRec = e₂.isRec ∧
  e₁.params = e₂.params ∧
  EnvCanonical P e₁.env ∧ codeCtorsCanonical P e₁.body = true ∧
  ∃ cinfo penv al vOrig nv0 nv1,
    jpVarBoundCode e₁.body ≤ vOrig ∧ vOrig ≤ nv0 ∧
    (∀ z, z < vOrig → e₁.env.get? z = e₂.env.get? (al.getD z z)) ∧
    (∀ z w, al.get? z = some w → w < nv0 ∧ e₁.params.contains w = false ∧ varNotBound w e₁.body = true) ∧
    PEnvOk2 P penv nv0 e₂.env ∧
    CInfoOk P cinfo nv0 e₂.env ∧
    projHoistCode P (cinfoKillAll cinfo e₁.params) (penvKillAll penv e₁.params)
      (eraseAllVar al e₁.params) nv0 e₁.body = (e₂.body, nv1)

private theorem jProjHoist_after {P : Program} {e₁ e₂ : JEntry} {r₁ r₂ : List JEntry}
    (he : JProjHoist P e₁ e₂) (hr : Forall2 (JProjHoist P) r₁ r₂) :
    Forall2 (JProjHoist P) (e₁.after r₁) (e₂.after r₂) := by
  unfold JEntry.after
  cases h1 : e₁.isRec with
  | false =>
    have h2 : e₂.isRec = false := he.2.2.1.symm.trans h1
    simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact hr
  | true =>
    have h2 : e₂.isRec = true := he.2.2.1.symm.trans h1
    simp only [h2, ↓reduceIte]
    exact .cons ⟨he.1, rfl, rfl, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1, he.2.2.2.2.2.2⟩ hr

private theorem projHoistProg_step (P : Program) (hcan : allCtorsCanonical P = true) (k : Nat)
    (hCall : ∀ g vs, ArgsCanonical P vs → evalCall (projHoistProg P) k g vs = evalCall P k g vs)
    (hSmall : ∀ k0, k = k0 + 1 →
      ∀ (c c' : Code) (ρ₁ ρ₂ : Env) (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
        (vOrig nv0 nv1 : Nat) (J₁ J₂ : List JEntry),
        EnvCanonical P ρ₁ → codeCtorsCanonical P c = true →
        jpVarBoundCode c ≤ vOrig → vOrig ≤ nv0 →
        AlOk al vOrig nv0 c ρ₁ ρ₂ → PEnvOk2 P penv nv0 ρ₂ → CInfoOk P cinfo nv0 ρ₂ →
        projHoistCode P cinfo penv al nv0 c = (c', nv1) →
        Forall2 (JProjHoist P) J₁ J₂ →
        eval (projHoistProg P) k0 ρ₂ J₂ c' = eval P k0 ρ₁ J₁ c) :
    ∀ (m : Nat) (c c' : Code) (ρ₁ ρ₂ : Env) (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
      (vOrig nv0 nv1 : Nat) (J₁ J₂ : List JEntry),
      c.size + jweight J₁ ≤ m →
      EnvCanonical P ρ₁ → codeCtorsCanonical P c = true →
      jpVarBoundCode c ≤ vOrig → vOrig ≤ nv0 →
      AlOk al vOrig nv0 c ρ₁ ρ₂ → PEnvOk2 P penv nv0 ρ₂ → CInfoOk P cinfo nv0 ρ₂ →
      projHoistCode P cinfo penv al nv0 c = (c', nv1) →
      Forall2 (JProjHoist P) J₁ J₂ →
      eval (projHoistProg P) k ρ₂ J₂ c' = eval P k ρ₁ J₁ c := by
  intro m; induction m with
  | zero => intro c _ _ _ _ _ _ _ _ _ J₁ _ hm; cases c <;> simp [Code.size] at hm
  | succ m ih =>
    intro c c' ρ₁ ρ₂ cinfo penv al vOrig nv0 nv1 J₁ J₂ hm hEnvC hcc hBnd hLe hAl hPE hCI hPH hJ
    cases c with
    | bind x r body =>
      have hbsz : body.size + jweight J₁ ≤ m := by simp [Code.size] at hm; omega
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      cases r with
      | proj y ck idx =>
        simp only [codeCtorsCanonical] at hcc
        simp only [projHoistCode] at hPH
        have hyLtOrig : y < vOrig := Nat.lt_of_succ_le hBnd.2.1
        have hY'Lt : al.getD y y < nv0 := by
          simp only [Src.NatMap.getD]
          cases hg : al.get? y with
          | none => simp only [Option.getD_none]; exact Nat.lt_of_lt_of_le hyLtOrig hLe
          | some w => simp only [Option.getD_some]; exact (hAl.2 y w hg).1
        have hrEq : evalRhs P ρ₂ (.proj (al.getD y y) ck idx) = evalRhs P ρ₁ (.proj y ck idx) := by
          simp only [evalRhs, (hAl.1 y hyLtOrig).symm]
        cases hl : lookupProjExact (al.getD y y) ck idx penv with
        | some w =>
          simp only [hl] at hPH
          obtain ⟨hwLt, _, v, hρw, hproj⟩ := hPE w (al.getD y y) ck idx (lookupProjExact_mem hl)
          have hProj1 : evalRhs P ρ₁ (.proj y ck idx) = .ok v := hrEq.symm.trans hproj
          have hvCan : ValCanonical P v := evalRhs_canonical hcan hEnvC (fun _ _ h => by cases h) hProj1
          by_cases hNb : varNotBound w body = true
          · simp only [hNb, ↓reduceIte] at hPH
            have hEvR : eval P k ρ₁ J₁ (.bind x (.proj y ck idx) body) = eval P k (ρ₁.insert x v) J₁ body := by
              simp only [eval, hProj1]
            rw [hEvR]
            refine ih body c' (ρ₁.insert x v) ρ₂ cinfo penv (al.insert x w) vOrig nv0 nv1 J₁ J₂
              hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2 hLe ?_ hPE hCI hPH hJ
            refine ⟨fun z hz => ?_, fun z u hg => ?_⟩
            · by_cases hzx : z = x
              · subst hzx; rw [nm_get?_insert_self]
                simp only [Src.NatMap.getD, nm_get?_insert_self, Option.getD_some, hρw]
              · rw [nm_get?_insert_ne hzx]
                simp only [Src.NatMap.getD, nm_get?_insert_ne hzx]
                exact hAl.1 z hz
            · by_cases hzx : z = x
              · subst hzx; rw [nm_get?_insert_self] at hg; cases hg; exact ⟨hwLt, hNb⟩
              · rw [nm_get?_insert_ne hzx] at hg
                have ⟨hu, hnbU⟩ := hAl.2 z u hg
                simp only [varNotBound, Bool.and_eq_true] at hnbU
                exact ⟨hu, hnbU.2⟩
          · simp only [hNb] at hPH
            cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nv0 body with
            | mk k' v1' =>
              simp only [h1] at hPH; obtain ⟨rfl, rfl⟩ := hPH
              have hEvL : eval (projHoistProg P) k ρ₂ J₂ (.bind x (.arg (.var w)) k') =
                  eval (projHoistProg P) k (ρ₂.insert x v) J₂ k' := by
                simp only [eval, evalRhs, Arg.eval, hρw, Result.ofOption]
              have hEvR : eval P k ρ₁ J₁ (.bind x (.proj y ck idx) body) =
                  eval P k (ρ₁.insert x v) J₁ body := by
                simp only [eval, hProj1]
              rw [hEvL, hEvR]
              exact ih body k' (ρ₁.insert x v) (ρ₂.insert x v) (cinfoKill cinfo x) (penvKill penv x)
                (al.erase x) vOrig nv0 nv1 J₁ J₂ hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2 hLe
                (alOk_bind_erase hAl v) (penvOk2_kill hPE x v) (cinfoOk_kill hCI x v) h1 hJ
        | none =>
          simp only [hl] at hPH
          let cinfo1 := if (x != al.getD y y) = true then addCInfoIfCanonical P (cinfoKill cinfo x) (al.getD y y) ck else cinfoKill cinfo x
          let penv2 := if (x != al.getD y y) = true then (x, al.getD y y, ck, idx) :: penvKill penv x else penvKill penv x
          cases h1 : projHoistCode P cinfo1 penv2 (al.erase x) nv0 body with
          | mk k' v1' =>
            simp only [cinfo1, penv2] at h1
            simp only [h1, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
            simp only [eval, evalRhs_same_meta (projHoistProg_ctors P) (projHoistProg_known P), hrEq]
            cases hpr : evalRhs P ρ₁ (.proj y ck idx) with
            | ok v =>
              dsimp only
              have hvCan : ValCanonical P v := evalRhs_canonical hcan hEnvC (fun _ _ h => by cases h) hpr
              have hPE1 : PEnvOk2 P (if (x != al.getD y y) = true then (x, al.getD y y, ck, idx) :: penvKill penv x else penvKill penv x) nv0 (ρ₂.insert x v) := by
                split
                · next hne =>
                  simp only [bne_iff_ne] at hne
                  intro w0 y0 ck0 idx0 hm'
                  rcases List.mem_cons.mp hm' with heq | htail
                  · cases heq
                    refine ⟨Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hBnd.1) hLe, hY'Lt, v, nm_get?_insert_self ρ₂ x v, ?_⟩
                    simpa [evalRhs, nm_get?_insert_ne (Ne.symm hne)] using hrEq.trans hpr
                  · exact penvOk2_kill hPE x v w0 y0 ck0 idx0 htail
                · exact penvOk2_kill hPE x v
              have hCI1 : CInfoOk P (if (x != al.getD y y) = true then addCInfoIfCanonical P (cinfoKill cinfo x) (al.getD y y) ck else cinfoKill cinfo x) nv0 (ρ₂.insert x v) := by
                split
                · next hne =>
                  simp only [bne_iff_ne] at hne
                  have hpr2 : evalRhs P ρ₂ (.proj (al.getD y y) ck idx) = .ok v := hrEq.trans hpr
                  simp only [evalRhs] at hpr2
                  cases hρy2 : ρ₂.get? (al.getD y y) with
                  | none => simp [hρy2] at hpr2
                  | some vy =>
                    simp only [hρy2] at hpr2
                    cases hac : vy.asCtor P.known with
                    | none => simp [hac] at hpr2
                    | some kv =>
                      obtain ⟨ck0, fs0⟩ := kv
                      simp only [hac] at hpr2
                      split at hpr2
                      · next hckEq =>
                        subst hckEq
                        have hvyCan : ValCanonical P vy := hEnvC y vy ((hAl.1 y hyLtOrig).trans hρy2)
                        exact addCInfoIfCanonical_ok (cinfoOk_kill hCI x v) hY'Lt
                          (by rw [nm_get?_insert_ne (Ne.symm hne)]; exact hρy2) hvyCan hac
                      · cases hpr2
                · exact cinfoOk_kill hCI x v
              exact ih body k' (ρ₁.insert x v) (ρ₂.insert x v) _ _ (al.erase x) vOrig nv0 v1' J₁ J₂
                hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2 hLe
                (alOk_bind_erase hAl v) hPE1 hCI1 h1 hJ
            | timeout | resource _ | trap | stuck => rfl
      | ctor ci as =>
        simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
        simp only [projHoistCode] at hPH
        have hasEq : evalArgs ρ₂ (substVarArgs al as) = evalArgs ρ₁ as := evalArgs_alOk hAl hBnd.2.1
        cases hmEta : matchCtorEta P cinfo penv ci (substVarArgs al as) with
        | some y =>
          simp only [hmEta] at hPH
          obtain ⟨hyLt, fs, hρy, hfsLen, hevFs⟩ := matchCtorEta_sound hPE hCI hmEta
          have has1 : evalArgs ρ₁ as = some fs := hasEq.symm.trans hevFs
          have hvCan : ValCanonical P (.ctor ci fs) := by
            have hcc1 := hcc.1; simp only [ctorCanonical, Bool.or_eq_true, beq_iff_eq] at hcc1
            exact .ctor hfsLen hcc1 (evalArgs_canonical hEnvC has1)
          have hEvR : eval P k ρ₁ J₁ (.bind x (.ctor ci as) body) =
              eval P k (ρ₁.insert x (.ctor ci fs)) J₁ body := by
            simp only [eval, evalRhs, has1, hfsLen, ↓reduceIte]
          by_cases hNb : varNotBound y body = true
          · simp only [hNb, ↓reduceIte] at hPH
            rw [hEvR]
            refine ih body c' (ρ₁.insert x (.ctor ci fs)) ρ₂ cinfo penv (al.insert x y) vOrig nv0 nv1 J₁ J₂
              hbsz (envCanonical_insert hEnvC hvCan) hcc.2 hBnd.2.2 hLe ?_ hPE hCI hPH hJ
            refine ⟨fun z hz => ?_, fun z u hg => ?_⟩
            · by_cases hzx : z = x
              · subst hzx; rw [nm_get?_insert_self]
                simp only [Src.NatMap.getD, nm_get?_insert_self, Option.getD_some, hρy]
              · rw [nm_get?_insert_ne hzx]
                simp only [Src.NatMap.getD, nm_get?_insert_ne hzx]
                exact hAl.1 z hz
            · by_cases hzx : z = x
              · subst hzx; rw [nm_get?_insert_self] at hg; cases hg; exact ⟨hyLt, hNb⟩
              · rw [nm_get?_insert_ne hzx] at hg
                have ⟨hu, hnbU⟩ := hAl.2 z u hg
                simp only [varNotBound, Bool.and_eq_true] at hnbU
                exact ⟨hu, hnbU.2⟩
          · simp only [hNb] at hPH
            cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nv0 body with
            | mk k' v1' =>
              simp only [h1] at hPH; obtain ⟨rfl, rfl⟩ := hPH
              have hEvL : eval (projHoistProg P) k ρ₂ J₂ (.bind x (.arg (.var y)) k') =
                  eval (projHoistProg P) k (ρ₂.insert x (.ctor ci fs)) J₂ k' := by
                simp only [eval, evalRhs, Arg.eval, hρy, Result.ofOption]
              rw [hEvL, hEvR]
              exact ih body k' (ρ₁.insert x (.ctor ci fs)) (ρ₂.insert x (.ctor ci fs))
                (cinfoKill cinfo x) (penvKill penv x) (al.erase x) vOrig nv0 nv1 J₁ J₂
                hbsz (envCanonical_insert hEnvC hvCan) hcc.2 hBnd.2.2 hLe
                (alOk_bind_erase hAl (.ctor ci fs)) (penvOk2_kill hPE x (.ctor ci fs))
                (cinfoOk_kill hCI x (.ctor ci fs)) h1 hJ
        | none =>
          simp only [hmEta] at hPH
          let cinfo1 := if ((substVarArgs al as).length == ci.arity) = true then addCInfoIfCanonical P (cinfoKill cinfo x) x ci.key else cinfoKill cinfo x
          cases h1 : projHoistCode P cinfo1 (penvKill penv x) (al.erase x) nv0 body with
          | mk k' v1' =>
            simp only [cinfo1] at h1
            simp only [h1, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
            simp only [eval, evalRhs, hasEq]
            cases has : evalArgs ρ₁ as with
            | none => rfl
            | some vs =>
              dsimp only
              by_cases hlen : vs.length = ci.arity
              · simp only [hlen, ↓reduceIte]
                have hvCan : ValCanonical P (.ctor ci vs) := by
                  have hcc1 := hcc.1; simp only [ctorCanonical, Bool.or_eq_true, beq_iff_eq] at hcc1
                  exact .ctor hlen hcc1 (evalArgs_canonical hEnvC has)
                have hCI1 : CInfoOk P
                    (if ((substVarArgs al as).length == ci.arity) = true then
                      addCInfoIfCanonical P (cinfoKill cinfo x) x ci.key
                     else cinfoKill cinfo x) nv0 (ρ₂.insert x (.ctor ci vs)) := by
                  split
                  · exact addCInfoIfCanonical_ok (cinfoOk_kill hCI x (.ctor ci vs))
                      (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hBnd.1) hLe)
                      (nm_get?_insert_self ρ₂ x _) hvCan rfl
                  · exact cinfoOk_kill hCI x (.ctor ci vs)
                exact ih body k' (ρ₁.insert x (.ctor ci vs)) (ρ₂.insert x (.ctor ci vs)) _ (penvKill penv x)
                  (al.erase x) vOrig nv0 v1' J₁ J₂ hbsz (envCanonical_insert hEnvC hvCan) hcc.2 hBnd.2.2 hLe
                  (alOk_bind_erase hAl (.ctor ci vs)) (penvOk2_kill hPE x (.ctor ci vs)) hCI1 h1 hJ
              · simp only [hlen, ↓reduceIte]
      | call g as =>
        simp only [codeCtorsCanonical] at hcc
        simp only [projHoistCode] at hPH
        let as' := substVarArgs al as
        let eligCInfo := callHoistCInfo cinfo x as'
        let cands := (collectHoistCode eligCInfo (penvKill penv x) (al.erase x) [] body).reverse
        generalize hfold :
          cands.foldl (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penvKill penv x, nv0) = fp at hPH
        obtain ⟨peMid, vMid⟩ := fp
        cases h1 : projHoistCode P (cinfoKill cinfo x) peMid (al.erase x) vMid body with
        | mk k' vEnd =>
          simp only [h1, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
          have hxLtNv0 : x < nv0 := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hBnd.1) hLe
          have hCandsOk : ∀ y ck idx, (y, ck, idx) ∈ cands →
              y < nv0 ∧ y ≠ x ∧ ∃ ci fs, ρ₂.get? y = some (.ctor ci fs) ∧ ci.key = ck ∧ idx < fs.length := by
            intro y ck idx hmc
            obtain ⟨ar, hmemElig, hidxLt⟩ := collectHoistCode_sound hmc
            simp only [eligCInfo, callHoistCInfo, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hmemElig
            obtain ⟨hyLt, ci, fs, hρy, hkey, _, hflen⟩ := hCI y ck ar hmemElig.1
            exact ⟨hyLt, hmemElig.2.1, ci, fs, hρy, hkey, hflen.symm ▸ hidxLt⟩
          have hNeX0 : ∀ w y ck idx, (w, y, ck, idx) ∈ penvKill penv x → w ≠ x ∧ y ≠ x := by
            intro w y ck idx hm'
            simp only [penvKill, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hm'
            exact hm'.2
          have hPE0 : PEnvOk2 P (penvKill penv x) nv0 ρ₂ :=
            fun w y ck idx hm' => hPE w y ck idx (List.mem_filter.mp hm').1
          have hWrap := eval_wrapHoistedProjs (projHoistProg P) P (projHoistProg_ctors P)
            (projHoistProg_known P) k J₂ (.bind x (.call g as') k') x cands nv0 (penvKill penv x) ρ₂
            hxLtNv0 hCandsOk hPE0 hNeX0
          rw [hfold] at hWrap
          obtain ⟨ρ', hAg', hleMid, hPEMid, hNeXMid, hWrapEv⟩ := hWrap
          rw [hWrapEv]
          have hAs'Bnd : jpVarBoundArgs as' ≤ nv0 :=
            jpVarBoundArgs_subst_lt hLe (fun z w hg => (hAl.2 z w hg).1) hBnd.2.1
          have hAs'Eq : evalArgs ρ' as' = evalArgs ρ₁ as :=
            (evalArgs_agree_lt hAg' hAs'Bnd).trans (evalArgs_alOk hAl hBnd.2.1)
          simp only [eval, hAs'Eq]
          cases has : evalArgs ρ₁ as with
          | none => rfl
          | some vs =>
            dsimp only
            rw [hCall g vs (evalArgs_canonical hEnvC has)]
            cases hca : evalCall P k g vs with
            | ok v =>
              dsimp only
              have hvCan : ValCanonical P v :=
                (evalCall_canonical P hcan k).2 g vs v (evalArgs_canonical hEnvC has) hca
              have hAl' : AlOk al vOrig nv0 (.bind x (.call g as) body) ρ₁ ρ' := by
                refine ⟨fun z hz => ?_, hAl.2⟩
                have hgt : al.getD z z < nv0 := by
                  simp only [Src.NatMap.getD]
                  cases hg : al.get? z with
                  | none => simp only [Option.getD_none]; exact Nat.lt_of_lt_of_le hz hLe
                  | some w => simp only [Option.getD_some]; exact (hAl.2 z w hg).1
                rw [hAg' (al.getD z z) hgt]; exact hAl.1 z hz
              have hAlNext := alOk_mono (alOk_bind_erase hAl' v) hleMid
              have hPENext : PEnvOk2 P peMid vMid (ρ'.insert x v) := by
                intro w y ck idx hm'
                obtain ⟨hw, hy, val, hρw, hproj⟩ := hPEMid w y ck idx hm'
                obtain ⟨hwx, hyx⟩ := hNeXMid w y ck idx hm'
                refine ⟨hw, hy, val, by rw [nm_get?_insert_ne hwx]; exact hρw, ?_⟩
                simpa [evalRhs, nm_get?_insert_ne hyx] using hproj
              have hCINext : CInfoOk P (cinfoKill cinfo x) vMid (ρ'.insert x v) := by
                intro y ck ar hm'
                simp only [cinfoKill, List.mem_filter, bne_iff_ne] at hm'
                obtain ⟨hy, ci, fs, hρy, hkey, hci, hflen⟩ := hCI y ck ar hm'.1
                refine ⟨Nat.lt_of_lt_of_le hy hleMid, ci, fs, ?_, hkey, hci, hflen⟩
                rw [nm_get?_insert_ne hm'.2, hAg' y hy]; exact hρy
              exact ih body k' (ρ₁.insert x v) (ρ'.insert x v) (cinfoKill cinfo x) peMid
                (al.erase x) vOrig vMid vEnd J₁ J₂ hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2
                (Nat.le_trans hLe hleMid) hAlNext hPENext hCINext h1 hJ
            | timeout | resource _ | trap | stuck => rfl
      | arg a =>
        simp only [codeCtorsCanonical] at hcc; simp only [projHoistCode] at hPH
        cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nv0 body with
        | mk k' v1' =>
          simp only [h1, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
          have hrEq := evalRhs_alOk (P := P) (r := .arg a) hAl hBnd.2.1
          simp only [substVarRhs] at hrEq ⊢
          simp only [eval, evalRhs_same_meta (projHoistProg_ctors P) (projHoistProg_known P), hrEq]
          cases hr : evalRhs P ρ₁ (.arg a) with
          | ok v =>
            dsimp only
            have hvCan := evalRhs_canonical hcan hEnvC (fun _ _ h => by cases h) hr
            exact ih body k' (ρ₁.insert x v) (ρ₂.insert x v) (cinfoKill cinfo x) (penvKill penv x)
              (al.erase x) vOrig nv0 v1' J₁ J₂ hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2 hLe
              (alOk_bind_erase hAl v) (penvOk2_kill hPE x v) (cinfoOk_kill hCI x v) h1 hJ
          | timeout | resource _ | trap | stuck => rfl
      | prim op as =>
        simp only [codeCtorsCanonical] at hcc; simp only [projHoistCode] at hPH
        cases h1 : projHoistCode P (cinfoKill cinfo x) (penvKill penv x) (al.erase x) nv0 body with
        | mk k' v1' =>
          simp only [h1, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
          have hrEq := evalRhs_alOk (P := P) (r := .prim op as) hAl hBnd.2.1
          simp only [substVarRhs] at hrEq ⊢
          simp only [eval, evalRhs_same_meta (projHoistProg_ctors P) (projHoistProg_known P), hrEq]
          cases hr : evalRhs P ρ₁ (.prim op as) with
          | ok v =>
            dsimp only
            have hvCan := evalRhs_canonical hcan hEnvC (fun _ _ h => by cases h) hr
            exact ih body k' (ρ₁.insert x v) (ρ₂.insert x v) (cinfoKill cinfo x) (penvKill penv x)
              (al.erase x) vOrig nv0 v1' J₁ J₂ hbsz (envCanonical_insert hEnvC hvCan) hcc hBnd.2.2 hLe
              (alOk_bind_erase hAl v) (penvOk2_kill hPE x v) (cinfoOk_kill hCI x v) h1 hJ
          | timeout | resource _ | trap | stuck => rfl
    | jp j ps rec b body =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [projHoistCode] at hPH
      let eligCInfo := jpHoistCInfo cinfo penv ps rec
      let cands := if eligCInfo.isEmpty then [] else
        (collectHoistCode eligCInfo (penvKillAll penv ps) (eraseAllVar al ps) [] b).reverse
      generalize hfold : cands.foldl (fun (pe, nv) (y, ck, idx) => ((nv, y, ck, idx) :: pe, nv + 1)) (penv, nv0) = fp at hPH
      obtain ⟨peMid, vMid⟩ := fp
      cases h1 : projHoistCode P (cinfoKillAll cinfo ps) (penvKillAll peMid ps) (eraseAllVar al ps) vMid b with
      | mk b' v1' =>
        cases h2 : projHoistCode P cinfo peMid al v1' body with
        | mk k' v2' =>
          simp only [h1, h2, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
          have hCandsOk : ∀ y ck idx, (y, ck, idx) ∈ cands →
              y < nv0 ∧ ∃ ci fs, ρ₂.get? y = some (.ctor ci fs) ∧ ci.key = ck ∧ idx < fs.length := by
            intro y ck idx hmc
            dsimp only [cands] at hmc
            split at hmc
            · cases hmc
            · obtain ⟨ar, hmemElig, hidxLt⟩ := collectHoistCode_sound hmc
              have hmemCI : (y, ck, ar) ∈ cinfo := by
                dsimp only [eligCInfo, jpHoistCInfo] at hmemElig
                split at hmemElig
                · cases hmemElig
                · exact (List.mem_filter.mp hmemElig).1
              obtain ⟨hyLt, ci, fs, hρy, hkey, _, hflen⟩ := hCI y ck ar hmemCI
              exact ⟨hyLt, ci, fs, hρy, hkey, hflen.symm ▸ hidxLt⟩
          have hWrap := eval_wrapHoistedProjs_jp (projHoistProg P) P (projHoistProg_ctors P)
            (projHoistProg_known P) k J₂ (.jp j ps rec b' k') cands nv0 penv ρ₂ hCandsOk hPE
          rw [hfold] at hWrap
          obtain ⟨ρ', hAg', hleMid, hPEMid, hWrapEv⟩ := hWrap
          rw [hWrapEv]
          have hle1 := projHoistCode_nextV_le h1
          have hsz : body.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁) ≤ m := by
            simp [Code.size, jweight, JEntry.weight] at hm ⊢; omega
          have hAl0 : ∀ z < vOrig, ρ₁.get? z = ρ'.get? (al.getD z z) := by
            intro z hz
            have hgt : al.getD z z < nv0 := by
              simp only [Src.NatMap.getD]
              cases hg : al.get? z with
              | none => simp only [Option.getD_none]; exact Nat.lt_of_lt_of_le hz hLe
              | some w => simp only [Option.getD_some]; exact (hAl.2 z w hg).1
            rw [hAg' (al.getD z z) hgt]; exact hAl.1 z hz
          have hAlK : AlOk al vOrig v1' body ρ₁ ρ' :=
            ⟨hAl0, fun z w hg => by
              have ⟨hw, hnb⟩ := hAl.2 z w hg
              simp only [varNotBound, Bool.and_eq_true] at hnb
              exact ⟨Nat.lt_of_lt_of_le hw (Nat.le_trans hleMid hle1), hnb.2⟩⟩
          have hAlB : ∀ z w, al.get? z = some w → w < vMid ∧ ps.contains w = false ∧ varNotBound w b = true := by
            intro z w hg
            have ⟨hw, hnb⟩ := hAl.2 z w hg
            simp only [varNotBound, Bool.and_eq_true, Bool.not_eq_true'] at hnb
            exact ⟨Nat.lt_of_lt_of_le hw hleMid, hnb.1.1, hnb.1.2⟩
          have hCIMid : CInfoOk P cinfo vMid ρ' := by
            intro y ck ar hm'
            obtain ⟨hy, ci, fs, hρy, hkey, hci, hflen⟩ := hCI y ck ar hm'
            exact ⟨Nat.lt_of_lt_of_le hy hleMid, ci, fs, by rw [hAg' y hy]; exact hρy, hkey, hci, hflen⟩
          simp only [eval]
          exact ih body k' ρ₁ ρ' cinfo peMid al vOrig v1' v2'
            ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec := rec } :: J₁)
            ({ id := j, charged := false, env := ρ', params := ps, body := b', isRec := rec } :: J₂)
            hsz hEnvC hcc.2 hBnd.2.2 (Nat.le_trans (Nat.le_trans hLe hleMid) hle1) hAlK
            (penvOk2_mono hPEMid hle1) (cinfoOk_mono hCIMid hle1) h2
            (.cons ⟨rfl, rfl, rfl, rfl, hEnvC, hcc.1, cinfo, peMid, al, vOrig, vMid, v1',
              hBnd.2.1, Nat.le_trans hLe hleMid, hAl0, hAlB, hPEMid, hCIMid, h1⟩ hJ)
    | jmp j as =>
      simp only [jpVarBoundCode] at hBnd
      simp only [projHoistCode, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
      simp only [eval, evalArgs_alOk hAl hBnd]
      have hlu := lookupJ_forall2 (fun _ _ h => h.1) j hJ
      cases hl1 : lookupJ j J₁ with
      | none =>
        rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rfl
        | some _ => rw [hl2] at hlu; exact False.elim hlu
      | some p1 =>
        obtain ⟨e₁, r₁⟩ := p1; rw [hl1] at hlu
        cases hl2 : lookupJ j J₂ with
        | none => rw [hl2] at hlu; exact False.elim hlu
        | some p2 =>
          obtain ⟨e₂, r₂⟩ := p2; rw [hl2] at hlu
          obtain ⟨he, hr⟩ := hlu
          cases has : evalArgs ρ₁ as with
          | none => rfl
          | some vs =>
            dsimp only
            rw [← he.2.2.2.1, ← he.2.1]
            by_cases hlen : vs.length = e₁.params.length
            · simp only [hlen, ↓reduceIte]
              obtain ⟨ciE, peE, alE, vOE, nv0E, nv1E, hBndE, hLeE, hAgE, hAlBE, hPEE, hCIE, hPHE⟩ :=
                he.2.2.2.2.2.2
              have hEnvB := bindAll_canonical (ps := e₁.params) he.2.2.2.2.1 (evalArgs_canonical hEnvC has)
              have hAlB := alOk_jp_body hlen hAgE hAlBE
              have hPEB := penvOk2_killAll (ps := e₁.params) (vs := vs) hPEE
              have hCIB := cinfoOk_killAll (ps := e₁.params) (vs := vs) hCIE
              cases hch : e₁.charged with
              | true =>
                cases k with
                | zero => rfl
                | succ k0 =>
                  exact hSmall k0 rfl e₁.body e₂.body _ _ _ _ _ vOE nv0E nv1E (e₁.after r₁) (e₂.after r₂)
                    hEnvB he.2.2.2.2.2.1 hBndE hLeE hAlB hPEB hCIB hPHE (jProjHoist_after he hr)
              | false =>
                have hw := lookupJ_weight j hl1
                have hwa := e₁.jweight_after r₁
                exact ih e₁.body e₂.body _ _ _ _ _ vOE nv0E nv1E (e₁.after r₁) (e₂.after r₂)
                  (by simp [Code.size, JEntry.weight, hch] at hm hw hwa ⊢; omega)
                  hEnvB he.2.2.2.2.2.1 hBndE hLeE hAlB hPEB hCIB hPHE (jProjHoist_after he hr)
            · simp only [hlen, ↓reduceIte]
    | case s alts d =>
      simp only [codeCtorsCanonical, Bool.and_eq_true] at hcc
      simp only [jpVarBoundCode, Nat.max_le] at hBnd
      simp only [projHoistCode] at hPH
      cases ha : projHoistAlts P (al.getD s s) cinfo penv al nv0 alts with
      | mk alts' va =>
        cases hd : projHoistOpt P cinfo penv al va d with
        | mk d' vd =>
          simp only [ha, hd, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
          have hsLtOrig : s < vOrig := Nat.lt_of_succ_le hBnd.1
          have hS'Lt : al.getD s s < nv0 := by
            simp only [Src.NatMap.getD]
            cases hg : al.get? s with
            | none => simp only [Option.getD_none]; exact Nat.lt_of_lt_of_le hsLtOrig hLe
            | some w => simp only [Option.getD_some]; exact (hAl.2 s w hg).1
          simp only [eval, projHoistProg_known, (hAl.1 s hsLtOrig).symm]
          cases hρs : ρ₁.get? s with
          | none => rfl
          | some vy =>
            dsimp only
            have hvyCan : ValCanonical P vy := hEnvC s vy hρs
            have hρs2 : ρ₂.get? (al.getD s s) = some vy := (hAl.1 s hsLtOrig).symm.trans hρs
            cases hac : vy.asCtor P.known with
            | none => rfl
            | some kv =>
              obtain ⟨key, fs⟩ := kv; dsimp only
              have hAlts : ∀ (as as' : List Alt) (a0 a1 : Nat),
                  Code.altsSize as + Code.optSize d + jweight J₁ ≤ m →
                  altsCtorsCanonical P as = true → jpVarBoundAlts as ≤ vOrig →
                  (∀ z w, al.get? z = some w → w < a0 ∧ varNotBoundAlts w as = true ∧ varNotBoundOpt w d = true) →
                  nv0 ≤ a0 → projHoistAlts P (al.getD s s) cinfo penv al a0 as = (as', a1) → a1 = va →
                  evalAlts (projHoistProg P) k ρ₂ J₂ key as' d' = evalAlts P k ρ₁ J₁ key as d := by
                intro as; induction as with
                | nil =>
                  intro as' a0 a1 hsz _ _ hAlA hleA hua hEq
                  simp only [projHoistAlts, Prod.mk.injEq] at hua; obtain ⟨rfl, rfl⟩ := hua
                  subst hEq
                  cases d with
                  | none => simp only [projHoistOpt, Prod.mk.injEq] at hd; obtain ⟨rfl, _⟩ := hd; simp only [evalAlts]
                  | some dc =>
                    simp only [projHoistOpt] at hd
                    cases h3 : projHoistCode P cinfo penv al a0 dc with
                    | mk dc' vdc =>
                      simp only [h3, Prod.mk.injEq] at hd; obtain ⟨rfl, _⟩ := hd
                      simp only [evalAlts]
                      exact ih dc dc' ρ₁ ρ₂ cinfo penv al vOrig a0 vdc J₁ J₂
                        (by simp [Code.optSize] at hsz; omega) hEnvC
                        (by simpa [optCtorsCanonical] using hcc.2) hBnd.2.2 (Nat.le_trans hLe hleA)
                        ⟨hAl.1, fun z w hg => let ⟨hw, _, hopt⟩ := hAlA z w hg; ⟨hw, by simpa [varNotBoundOpt] using hopt⟩⟩
                        (penvOk2_mono hPE hleA) (cinfoOk_mono hCI hleA) h3 hJ
                | cons alt rest iha =>
                  obtain ⟨ak, ab⟩ := alt
                  intro as' a0 a1 hsz hccA hba hAlA hleA hua hEq
                  simp only [altsCtorsCanonical, Bool.and_eq_true] at hccA
                  simp only [jpVarBoundAlts, Nat.max_le] at hba
                  simp only [projHoistAlts] at hua
                  cases h1 : projHoistCode P (addCInfoIfCanonical P cinfo (al.getD s s) ak) penv al a0 ab with
                  | mk ab' vab =>
                    cases h2 : projHoistAlts P (al.getD s s) cinfo penv al vab rest with
                    | mk r' vr =>
                      simp only [h1, h2, Prod.mk.injEq] at hua; obtain ⟨rfl, rfl⟩ := hua
                      have hle1 := projHoistCode_nextV_le h1
                      simp only [evalAlts]
                      split
                      · next hkeyEq =>
                        subst hkeyEq
                        have hCIarm := addCInfoIfCanonical_ok (cinfoOk_mono hCI hleA)
                          (Nat.lt_of_lt_of_le hS'Lt hleA) hρs2 hvyCan hac
                        exact ih ab ab' ρ₁ ρ₂ _ penv al vOrig a0 vab J₁ J₂
                          (by simp [Code.altsSize] at hsz; omega) hEnvC hccA.1 hba.1 (Nat.le_trans hLe hleA)
                          ⟨hAl.1, fun z w hg => by
                            have ⟨hw, hnbA, _⟩ := hAlA z w hg
                            simp only [varNotBoundAlts, Bool.and_eq_true] at hnbA
                            exact ⟨hw, hnbA.1⟩⟩
                          (penvOk2_mono hPE hleA) hCIarm h1 hJ
                      · exact iha r' vab vr (by simp [Code.altsSize] at hsz; omega) hccA.2 hba.2
                          (fun z w hg => by
                            have ⟨hw, hnbA, hopt⟩ := hAlA z w hg
                            simp only [varNotBoundAlts, Bool.and_eq_true] at hnbA
                            exact ⟨Nat.lt_of_lt_of_le hw hle1, hnbA.2, hopt⟩)
                          (Nat.le_trans hleA hle1) h2 hEq
              have hAlCase : ∀ z w, al.get? z = some w → w < nv0 ∧ varNotBoundAlts w alts = true ∧ varNotBoundOpt w d = true := by
                intro z w hg
                have ⟨hw, hnb⟩ := hAl.2 z w hg
                simp only [varNotBound, Bool.and_eq_true] at hnb
                exact ⟨hw, hnb.1, hnb.2⟩
              exact hAlts alts alts' nv0 va (by simp [Code.size] at hm; omega) hcc.1 hBnd.2.1 hAlCase
                (Nat.le_refl _) ha rfl
    | ret a =>
      simp only [jpVarBoundCode] at hBnd
      simp only [projHoistCode, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
      simp only [eval, evalArg_alOk hAl hBnd]
    | tcall g as =>
      simp only [jpVarBoundCode] at hBnd
      simp only [projHoistCode, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
      simp only [eval, evalArgs_alOk hAl hBnd]
      cases has : evalArgs ρ₁ as with
      | none => rfl
      | some vs => exact hCall g vs (evalArgs_canonical hEnvC has)
    | trap =>
      simp only [projHoistCode, Prod.mk.injEq] at hPH; obtain ⟨rfl, rfl⟩ := hPH
      simp only [eval]

private theorem projHoistProg_ind (P : Program) (hcan : allCtorsCanonical P = true) :
    ∀ (k : Nat),
      (∀ (c c' : Code) (ρ₁ ρ₂ : Env) (cinfo : CInfoEnv) (penv : ProjEnv) (al : Src.NatMap Var)
        (vOrig nv0 nv1 : Nat) (J₁ J₂ : List JEntry),
        EnvCanonical P ρ₁ → codeCtorsCanonical P c = true →
        jpVarBoundCode c ≤ vOrig → vOrig ≤ nv0 →
        AlOk al vOrig nv0 c ρ₁ ρ₂ → PEnvOk2 P penv nv0 ρ₂ → CInfoOk P cinfo nv0 ρ₂ →
        projHoistCode P cinfo penv al nv0 c = (c', nv1) →
        Forall2 (JProjHoist P) J₁ J₂ →
        eval (projHoistProg P) k ρ₂ J₂ c' = eval P k ρ₁ J₁ c) ∧
      (∀ (g : FunId) (vs : List Val),
        ArgsCanonical P vs → evalCall (projHoistProg P) k g vs = evalCall P k g vs) := by
  intro k; induction k with
  | zero =>
    have hCall : ∀ g vs, ArgsCanonical P vs → evalCall (projHoistProg P) 0 g vs = evalCall P 0 g vs := by
      intro g vs _; simp only [evalCall, projHoistProg_fun? hcan]
      cases P.fun? g with
      | none => rfl
      | some fd => simp [projHoistFun]
    exact ⟨fun c c' ρ₁ ρ₂ cinfo penv al vOrig nv0 nv1 J₁ J₂ hEC hcc hB hLe hAl hPE hCI hPH hJ =>
      projHoistProg_step P hcan 0 hCall (fun _ h => nomatch h) (c.size + jweight J₁) c c' ρ₁ ρ₂
        cinfo penv al vOrig nv0 nv1 J₁ J₂ (Nat.le_refl _) hEC hcc hB hLe hAl hPE hCI hPH hJ,
      hCall⟩
  | succ k ih =>
    have hCall : ∀ g vs, ArgsCanonical P vs → evalCall (projHoistProg P) (k + 1) g vs = evalCall P (k + 1) g vs := by
      intro g vs hvs
      simp only [evalCall, projHoistProg_fun? hcan]
      cases hfg : P.fun? g with
      | none => rfl
      | some fd =>
        simp only [Option.map_some, projHoistFun]
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases hph : projHoistCode P [] [] .leaf (max fd.vars (jpVarBoundFun fd)) fd.body with
          | mk body' v1 =>
            have hBnd : jpVarBoundCode fd.body ≤ max fd.vars (jpVarBoundFun fd) :=
              Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            have hfcan : codeCtorsCanonical P fd.body = true := by
              simp only [allCtorsCanonical, Bool.and_eq_true] at hcan
              exact funsCtorsCanonical_get? hcan.2 hfg
            exact ih.1 fd.body body' (bindAll .leaf (fd.params.map (·.1)) vs)
              (bindAll .leaf (fd.params.map (·.1)) vs) [] [] .leaf
              (max fd.vars (jpVarBoundFun fd)) (max fd.vars (jpVarBoundFun fd)) v1 [] []
              (bindAll_canonical (envCanonical_leaf P) hvs) hfcan hBnd (Nat.le_refl _)
              ⟨fun z _ => by simp [Src.NatMap.getD, Src.NatMap.get?],
               fun _ _ hg => by simp [Src.NatMap.get?] at hg⟩
              (fun _ _ _ _ hm => nomatch hm) (fun _ _ _ hm => nomatch hm) hph .nil
        · simp only [hlen, ↓reduceIte]
    exact ⟨fun c c' ρ₁ ρ₂ cinfo penv al vOrig nv0 nv1 J₁ J₂ hEC hcc hB hLe hAl hPE hCI hPH hJ =>
      projHoistProg_step P hcan (k + 1) hCall (fun k0 hk => by cases hk; exact ih.1)
        (c.size + jweight J₁) c c' ρ₁ ρ₂ cinfo penv al vOrig nv0 nv1 J₁ J₂ (Nat.le_refl _)
        hEC hcc hB hLe hAl hPE hCI hPH hJ,
      hCall⟩

theorem projHoistProg_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (projHoistProg P) i) := by
  by_cases hcan : allCtorsCanonical P = true
  · have hCallSim : ∀ f vs, ArgsCanonical P vs →
        Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (projHoistProg P) k f vs) := by
      intro f vs hvs
      exact {
        forward := fun k _ => ⟨k, by
          show Result.Refines Eq (evalCall P k f vs) (evalCall (projHoistProg P) k f vs)
          rw [(projHoistProg_ind P hcan k).2 f vs hvs]
          cases evalCall P k f vs with
          | ok _ => exact .ok rfl | trap => exact .trap | stuck => exact .stuck
          | timeout => exact .timeout | resource r => exact .resource r⟩
        timeout := fun k h => Or.inl (by
          show evalCall (projHoistProg P) k f vs = .timeout
          rw [(projHoistProg_ind P hcan k).2 f vs hvs]; exact h)
      }
    obtain ⟨r, ns⟩ := i
    show Sim Eq id (firRun P (r, ns)) (firRun (projHoistProg P) (r, ns))
    unfold firRun; dsimp only; rw [projHoistProg_exports P]
    cases hE : P.exports[r]? with
    | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
    | some f =>
      simp only [projHoistProg_fun? hcan]
      cases hfp : P.fun? f with
      | none => exact { forward := fun _ _ => ⟨0, .stuck⟩, timeout := fun _ h => nomatch h }
      | some fd =>
        simp only [Option.map_some, projHoistFun]
        by_cases he : ns.length = fd.params.length
        · simp only [Sem.entryRun, he, ↓reduceIte]
          exact hCallSim f (litArgs ns) (litArgs_canonical P ns)
        · by_cases hlt : ns.length < fd.params.length
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            by_cases hn : ns = []
            · simp only [hn, ↓reduceIte]; exact Sim.okConst rfl
            · simp only [hn, ↓reduceIte]; exact Sim.laterConst rfl (fun _ h => h)
          · simp only [Sem.entryRun, he, hlt, ↓reduceIte]
            exact Sim.bindStuck (hCallSim f (litArgs (ns.take fd.params.length))
              (litArgs_canonical P (ns.take fd.params.length))) fun _ _ _ => rfl
  · have hEq : projHoistProg P = P := by unfold projHoistProg; simp [hcan]
    rw [hEq]
    exact sim_of_call_eq rfl (fun f => by cases P.fun? f <;> trivial) (fun _ _ _ => rfl) i

/-! ## Combined `ProjHoist.run` theorems -/

theorem run_size (P : Program) : (run P).size = P.size := by
  unfold run; rw [projHoistProg_size, jpFoldProg_size]

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  unfold run; rw [projHoistProg_exports, jpFoldProg_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  unfold run; rw [projHoistProg_ctors, jpFoldProg_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  unfold run; rw [projHoistProg_known, jpFoldProg_known]

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq id (firRun P i) (firRun (run P) i) := by
  unfold run
  let P1 := jpFoldProg P
  exact (Sim.comp (Lang.mono (projHoistProg P1) i) (jpFoldProg_sim P i) (projHoistProg_sim P1 i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨id, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

/-! ## Call-level simulation and parameter preservation -/

/-- `ValCanonical` depends on the program only through its constructor table. -/
theorem ValCanonical.of_ctors {P Q : Program} (h : Q.ctors = P.ctors) {v : Val}
    (hv : ValCanonical P v) : ValCanonical Q v := by
  induction hv with
  | lit l => exact .lit l
  | erased => exact .erased
  | @ctor c fs hlen hkey _ ih =>
    refine .ctor hlen ?_ ih
    rcases hkey with hk | hk
    · exact .inl hk
    · right; unfold Program.ctorInfo? at hk ⊢; rw [h]; exact hk

/-- Call-level identity-clock simulation for `projHoistProg` on canonical arguments. -/
theorem projHoistProg_call_sim (P : Program) (f : FunId) (vs : List Val)
    (hvs : ∀ v ∈ vs, ValCanonical P v) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (projHoistProg P) k f vs) := by
  by_cases hcan : allCtorsCanonical P = true
  · exact {
      forward := fun k _ => ⟨k, by
        show Result.Refines Eq (evalCall P k f vs) (evalCall (projHoistProg P) k f vs)
        rw [(projHoistProg_ind P hcan k).2 f vs hvs]
        exact Result.Refines.refl (fun _ => rfl)⟩
      timeout := fun k h => Or.inl (by
        show evalCall (projHoistProg P) k f vs = .timeout
        rw [(projHoistProg_ind P hcan k).2 f vs hvs]; exact h) }
  · have hEq : projHoistProg P = P := by unfold projHoistProg; simp [hcan]
    rw [hEq]
    exact Sim.refl (fun _ => rfl) _

/-- Call-level identity-clock simulation for `ProjHoist.run` on canonical arguments. -/
theorem run_call_sim (P : Program) (f : FunId) (vs : List Val)
    (hvs : ∀ v ∈ vs, ValCanonical P v) :
    Sim Eq id (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) := by
  unfold run
  let P1 := jpFoldProg P
  have hvs1 : ∀ v ∈ vs, ValCanonical P1 v := fun v hv =>
    (hvs v hv).of_ctors (jpFoldProg_ctors P)
  exact (Sim.comp (Fir.run_mono (projHoistProg P1) f vs) (jpFoldProg_call_sim P f vs)
    (projHoistProg_call_sim P1 f vs hvs1)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem projHoistProg_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (projHoistProg P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  by_cases hcan : allCtorsCanonical P = true
  · exact ⟨projHoistFun P fd, by rw [projHoistProg_fun? hcan, hfd]; rfl, rfl⟩
  · have hEq : projHoistProg P = P := by unfold projHoistProg; simp [hcan]
    exact ⟨fd, by rw [hEq]; exact hfd, rfl⟩

theorem run_fun_params (P : Program) {f : FunId} {fd : Fun} (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  obtain ⟨fd1, h1, hp1⟩ := jpFoldProg_fun_params P hfd
  obtain ⟨fd2, h2, hp2⟩ := projHoistProg_fun_params (jpFoldProg P) h1
  exact ⟨fd2, h2, hp2.trans hp1⟩

end IxCC.Own.Plain.ProjHoist
