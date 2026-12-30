import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Run
import IxCC.Sem.Forward

/-!
# Soundness of forward jump-block coalescing (`Lir.Opt.MergeJump`)

Proves `mergeJumpSite_sim`: `mergeJumpSite p fi a b = some q` simulates `p` with exact
value/memory equality and identity clock map `id`, via a direct `Sem.Forward` simulation.
Covers both sole-predecessor parameterless merges (`clearB = true`) and multi-predecessor
def-free (`.store`-only) merges with parameter substitution (`clearB = false`).
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir

/-! ## Environment agreement and substitution lemmas -/

private def EnvAgree (ρ₁ ρ₂ : Env) : Prop :=
  ∀ (x : VReg), ρ₁[x]? = ρ₂[x]?

private def EnvAgreeOff (ps : List VReg) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ (x : VReg), x ∉ ps → ρ₁[x]? = ρ₂[x]?

private def EnvSubRel (ps : List VReg) (sub : List (VReg × Arg)) (ρ₁ ρ₂ : Env) : Prop :=
  EnvAgreeOff ps ρ₁ ρ₂ ∧ ∀ (x : VReg) (a' : Arg), mjLookupSub sub x = some a' → ρ₁[x]? = a'.eval ρ₂

private theorem envAgree_refl (ρ : Env) : EnvAgree ρ ρ := fun _ => rfl

private theorem envAgree_to_off {ps : List VReg} {ρ₁ ρ₂ : Env} (h : EnvAgree ρ₁ ρ₂) :
    EnvAgreeOff ps ρ₁ ρ₂ := fun x _ => h x

private theorem envAgreeOff_nil {ρ₁ ρ₂ : Env} (h : EnvAgreeOff [] ρ₁ ρ₂) : EnvAgree ρ₁ ρ₂ :=
  fun x => h x (by simp)

private theorem envAgree_insert {ρ₁ ρ₂ : Env} (h : EnvAgree ρ₁ ρ₂) (x : VReg) (v : Word) :
    EnvAgree (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y
  rw [env_insert_get, env_insert_get]
  split
  · rfl
  · exact h y

private theorem envAgreeOff_insert {ps : List VReg} {ρ₁ ρ₂ : Env}
    (h : EnvAgreeOff ps ρ₁ ρ₂) (x : VReg) (v : Word) :
    EnvAgreeOff ps (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro y hy
  rw [env_insert_get, env_insert_get]
  split
  · rfl
  · exact h y hy

private theorem bindParams_not_mem' :
    ∀ {ρ ρ' : Env} {xs : List VReg} {vs : List Word},
      bindParams ρ xs vs = some ρ' →
      ∀ y, y ∉ xs → ρ'[y]? = ρ[y]?
  | _, _, [], [], h, _, _ => by simp only [bindParams, Option.some.injEq] at h; subst h; rfl
  | ρ, _, x :: xs, v :: vs, h, y, hnot => by
      simp only [List.mem_cons, not_or] at hnot
      simp only [bindParams] at h
      rw [bindParams_not_mem' (ρ := ρ.insert x v) h y hnot.2, env_insert_ne _ _ (Ne.symm hnot.1)]
  | _, _, [], _ :: _, h, _, _ | _, _, _ :: _, [], h, _, _ => by cases h

private theorem bindParams_agreeOff {ps : List VReg} :
    ∀ {xs : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' : Env},
      EnvAgreeOff ps ρ₁ ρ₂ →
      bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ xs vs = some ρ₂' ∧ EnvAgreeOff ps ρ₁' ρ₂'
  | [], [], _, ρ₂, _, hag, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp
      exact ⟨ρ₂, rfl, hag⟩
  | x :: xs, v :: vs, ρ₁, ρ₂, ρ₁', hag, hbp => by
      simp only [bindParams] at hbp ⊢
      exact bindParams_agreeOff (envAgreeOff_insert hag x v) hbp
  | [], _ :: _, _, _, _, _, hbp | _ :: _, [], _, _, _, _, hbp => by cases hbp

private theorem bindParams_agree :
    ∀ {xs : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' : Env},
      EnvAgree ρ₁ ρ₂ →
      bindParams ρ₁ xs vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ xs vs = some ρ₂' ∧ EnvAgree ρ₁' ρ₂'
  | [], [], _, ρ₂, _, hag, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp
      exact ⟨ρ₂, rfl, hag⟩
  | x :: xs, v :: vs, ρ₁, ρ₂, ρ₁', hag, hbp => by
      simp only [bindParams] at hbp ⊢
      exact bindParams_agree (envAgree_insert hag x v) hbp
  | [], _ :: _, _, _, _, _, hbp | _ :: _, [], _, _, _, _, hbp => by cases hbp

private theorem bindParams_mem_eq' :
    ∀ {xs : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' ρ₂' : Env},
      bindParams ρ₁ xs vs = some ρ₁' →
      bindParams ρ₂ xs vs = some ρ₂' →
      ∀ y ∈ xs, ρ₁'[y]? = ρ₂'[y]?
  | [], [], _, _, _, _, _, _, _, hy => by cases hy
  | x :: xs, v :: vs, ρ₁, ρ₂, ρ₁', ρ₂', h1, h2, y, hy => by
      simp only [bindParams] at h1 h2
      by_cases htail : y ∈ xs
      · exact bindParams_mem_eq' h1 h2 y htail
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · rw [bindParams_not_mem' h1 y htail, bindParams_not_mem' h2 y htail,
              env_insert_self, env_insert_self]
        · exact absurd hmem htail
  | [], _ :: _, _, _, _, _, h1, _, _, _ | _ :: _, [], _, _, _, _, h1, _, _, _ => by cases h1

private theorem bindParams_agree_same {ps : List VReg} {vs : List Word} {ρ₁ ρ₂ ρ₁' : Env}
    (hag : EnvAgreeOff ps ρ₁ ρ₂) (hbp : bindParams ρ₁ ps vs = some ρ₁') :
    ∃ ρ₂', bindParams ρ₂ ps vs = some ρ₂' ∧ EnvAgree ρ₁' ρ₂' := by
  obtain ⟨ρ₂', hbp2, hoff⟩ := bindParams_agreeOff hag hbp
  refine ⟨ρ₂', hbp2, fun y => ?_⟩
  by_cases hmem : y ∈ ps
  · exact bindParams_mem_eq' hbp hbp2 y hmem
  · exact hoff y hmem

private theorem evalArgs_cons {ρ : Env} {a : Arg} {as : List Arg} {vs : List Word}
    (h : evalArgs ρ (a :: as) = some vs) :
    ∃ v vs', vs = v :: vs' ∧ a.eval ρ = some v ∧ evalArgs ρ as = some vs' := by
  unfold evalArgs at h ⊢
  simp only [List.mapM_cons, bind, Option.bind_eq_some_iff,
    pure, Option.some.injEq] at h
  obtain ⟨v, hv, vs', hvs', rfl⟩ := h
  exact ⟨v, vs', rfl, hv, hvs'⟩

private theorem bindParams_sub_lookup :
    ∀ {ps : List VReg} {jArgs : List Arg} {vals : List Word} {ρ₁ ρ₂ ρ₁' : Env},
      noDupRegs ps = true →
      ps.length = jArgs.length →
      evalArgs ρ₂ jArgs = some vals →
      bindParams ρ₁ ps vals = some ρ₁' →
      ∀ x a', mjLookupSub (ps.zip jArgs) x = some a' → ρ₁'[x]? = a'.eval ρ₂
  | [], [], [], _, _, _, _, _, _, _, _, _, hlk => by cases hlk
  | p :: ps, a :: as, v :: vs, ρ₁, ρ₂, ρ₁', hnd, hlen, hev, hbp, x, a', hlk => by
      simp only [noDupRegs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have hnotmem : p ∉ ps := by
        intro hm; have : ps.contains p = true := List.contains_iff_mem.2 hm
        rw [this] at hnd; cases hnd.1
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      obtain ⟨v', vs', hcons, ha, hev'⟩ := evalArgs_cons hev
      cases hcons
      simp only [bindParams] at hbp
      simp only [List.zip_cons_cons, mjLookupSub] at hlk
      by_cases hpx : p = x
      · subst hpx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlk
        subst hlk
        rw [bindParams_not_mem' hbp p hnotmem, env_insert_self, ha]
      · have hbeq : (p == x) = false := beq_false_of_ne hpx
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlk
        exact bindParams_sub_lookup hnd.2 hlen hev' hbp x a' hlk
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | [], [], _ :: _, _, _, _, _, _, _, hbp, _, _, _
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hbp, _, _, _ => by cases hbp

private theorem bindParams_subRel {ps : List VReg} {jArgs : List Arg} {vals : List Word}
    {ρ₁ ρ₂ ρ₁' : Env}
    (hnd : noDupRegs ps = true) (hlen : ps.length = jArgs.length)
    (hag : EnvAgreeOff ps ρ₁ ρ₂) (hev2 : evalArgs ρ₂ jArgs = some vals)
    (hbp : bindParams ρ₁ ps vals = some ρ₁') :
    EnvSubRel ps (ps.zip jArgs) ρ₁' ρ₂ := by
  refine ⟨fun y hy => ?_, bindParams_sub_lookup hnd hlen hev2 hbp⟩
  rw [bindParams_not_mem' hbp y hy]
  exact hag y hy

/-! ## Evaluation congruence under `EnvAgreeOff` / `EnvAgree` -/

private theorem arg_eval_congr {ρ₁ ρ₂ : Env} {a : Arg}
    (h : ∀ x ∈ a.uses, ρ₁[x]? = ρ₂[x]?) : a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | imm _ => rfl
  | v x => exact h x (by simp [Arg.uses, Arg.vreg?])

private theorem evalArgs_congr {ρ₁ ρ₂ : Env} :
    ∀ {as : List Arg}, (∀ x ∈ argsUses as, ρ₁[x]? = ρ₂[x]?) →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _ => rfl
  | a :: as, h => by
      have ha : a.eval ρ₁ = a.eval ρ₂ :=
        arg_eval_congr fun x hx => h x (by simp only [argsUses, List.flatMap_cons, List.mem_append]; left; exact hx)
      have has : evalArgs ρ₁ as = evalArgs ρ₂ as :=
        evalArgs_congr fun x hx => h x (by simp only [argsUses, List.flatMap_cons, List.mem_append]; right; exact hx)
      unfold evalArgs at has ⊢
      simp only [List.mapM_cons, bind, ha, has]

private theorem addr_eval_congr {ρ₁ ρ₂ : Env} {ctx : Word} {m : Addr}
    (h : ∀ x ∈ m.uses, ρ₁[x]? = ρ₂[x]?) : m.eval ρ₁ ctx = m.eval ρ₂ ctx := by
  rcases m with ⟨mb, mi, disp⟩
  unfold Addr.eval
  have hb : (match mb with | none => some 0 | some (.v x) => ρ₁[x]? | some .ctx => some ctx) =
            (match mb with | none => some 0 | some (.v x) => ρ₂[x]? | some .ctx => some ctx) := by
    cases mb with
    | none => rfl
    | some b =>
        cases b with
        | ctx => rfl
        | v x => exact h x (by simp [Addr.uses, Base.uses])
  have hi : (match mi with | none => some 0 | some (x, s) => (· * s.word) <$> ρ₁[x]?) =
            (match mi with | none => some 0 | some (x, s) => (· * s.word) <$> ρ₂[x]?) := by
    cases mi with
    | none => rfl
    | some xs =>
        rcases xs with ⟨x, s⟩
        dsimp only
        rw [h x (by simp [Addr.uses])]
  dsimp only
  cases mb with
  | none =>
      cases mi with
      | none => rfl
      | some xs => rcases xs with ⟨x, s⟩; dsimp only at hi ⊢; rw [h x (by simp [Addr.uses])]
  | some b =>
      cases b with
      | ctx =>
          cases mi with
          | none => rfl
          | some xs => rcases xs with ⟨x, s⟩; dsimp only at hi ⊢; rw [h x (by simp [Addr.uses])]
      | v bx =>
          have hbx : ρ₁[bx]? = ρ₂[bx]? := h bx (by simp [Addr.uses, Base.uses])
          cases mi with
          | none => simp only [hbx]
          | some xs => rcases xs with ⟨x, s⟩; simp only [hbx, h x (by simp [Addr.uses])]

private theorem rhs_eval_congr {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word} {r : Rhs}
    (h : ∀ x ∈ r.uses, ρ₁[x]? = ρ₂[x]?) : r.eval ρ₁ mem ctx = r.eval ρ₂ mem ctx := by
  cases r with
  | arg a => exact arg_eval_congr h
  | bin o w a b =>
      have ha : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      have hb : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      simp only [Rhs.eval, ha, hb]
  | load w e m =>
      simp only [Rhs.eval, addr_eval_congr h]
  | addr m =>
      exact addr_eval_congr h
  | select c w a b t f =>
      have ha : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      have hb : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      have ht : t.eval ρ₁ = t.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      have hf : f.eval ρ₁ = f.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      simp only [Rhs.eval, ha, hb, ht, hf]
  | test c w a b =>
      have ha : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      have hb : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [Rhs.uses, hx])
      simp only [Rhs.eval, ha, hb]
  | bsr64 a =>
      simp only [Rhs.eval, arg_eval_congr h]

private theorem limbOp_eval_congr {ρ₁ ρ₂ : Env} {op : LimbOp}
    (h : ∀ x ∈ op.uses, ρ₁[x]? = ρ₂[x]?) : op.eval ρ₁ = op.eval ρ₂ := by
  cases op with
  | mulWide64 a b =>
      have ha : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have hb : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      simp only [LimbOp.eval, ha, hb]
  | divWide64 hi lo d =>
      have h1 : hi.eval ρ₁ = hi.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h2 : lo.eval ρ₁ = lo.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h3 : d.eval ρ₁ = d.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      simp only [LimbOp.eval, h1, h2, h3]
  | addCarry64 a b c =>
      have h1 : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h2 : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h3 : c.eval ρ₁ = c.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      simp only [LimbOp.eval, h1, h2, h3]
  | subBorrow64 a b c =>
      have h1 : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h2 : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h3 : c.eval ρ₁ = c.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      simp only [LimbOp.eval, h1, h2, h3]
  | mulAddCarry64 a b acc carry =>
      have h1 : a.eval ρ₁ = a.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h2 : b.eval ρ₁ = b.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h3 : acc.eval ρ₁ = acc.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      have h4 : carry.eval ρ₁ = carry.eval ρ₂ := arg_eval_congr fun x hx => h x (by simp [LimbOp.uses, hx])
      simp only [LimbOp.eval, h1, h2, h3, h4]

private theorem stmt_exec_agreeOff {ps : List VReg} {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory}
    {ctx : Word} {s : Stmt}
    (hag : EnvAgreeOff ps ρ₁ ρ₂)
    (huses : ∀ x ∈ s.uses, x ∉ ps)
    (hex : s.exec ρ₁ mem ctx = some (ρ₁', mem')) :
    ∃ ρ₂', s.exec ρ₂ mem ctx = some (ρ₂', mem') ∧ EnvAgreeOff ps ρ₁' ρ₂' := by
  have hcongr : ∀ x ∈ s.uses, ρ₁[x]? = ρ₂[x]? := fun x hx => hag x (huses x hx)
  cases s with
  | assign x r =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      rw [rhs_eval_congr hcongr] at hv
      exact ⟨ρ₂.insert x v, ⟨v, hv, rfl, rfl⟩, envAgreeOff_insert hag x v⟩
  | limb r1 r2 op =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex ⊢
      obtain ⟨⟨v1, v2⟩, hv, rfl, rfl⟩ := hex
      rw [limbOp_eval_congr hcongr] at hv
      exact ⟨(ρ₂.insert r1 v1).insert r2 v2, ⟨(v1, v2), hv, rfl, rfl⟩,
        envAgreeOff_insert (envAgreeOff_insert hag r1 v1) r2 v2⟩
  | store w m a =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex ⊢
      obtain ⟨va, hva, vv, hvv, hwr⟩ := hex
      rw [addr_eval_congr (fun x hx => hcongr x (by simp [Stmt.uses, hx]))] at hva
      rw [arg_eval_congr (fun x hx => hcongr x (by simp [Stmt.uses, hx]))] at hvv
      cases hw : mem.write? w va vv with
      | error e => rw [hw] at hwr; cases hwr
      | ok m' =>
          rw [hw] at hwr; simp only [Option.some.injEq, Prod.mk.injEq] at hwr
          obtain ⟨rfl, rfl⟩ := hwr
          exact ⟨ρ₂, ⟨va, hva, vv, hvv, by rw [hw]⟩, hag⟩
  | call _ _ _ => simp [Stmt.exec] at hex

private theorem stmt_exec_agree {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory}
    {ctx : Word} {s : Stmt}
    (hag : EnvAgree ρ₁ ρ₂)
    (hex : s.exec ρ₁ mem ctx = some (ρ₁', mem')) :
    ∃ ρ₂', s.exec ρ₂ mem ctx = some (ρ₂', mem') ∧ EnvAgree ρ₁' ρ₂' := by
  obtain ⟨ρ₂', hex2, hoff⟩ :=
    stmt_exec_agreeOff (ps := []) (envAgree_to_off hag) (fun _ _ => by simp) hex
  exact ⟨ρ₂', hex2, envAgreeOff_nil hoff⟩

/-! ## Substitution evaluation under `EnvSubRel` -/

private theorem mjLookupSub_none_of_not_mem {ps : List VReg} {jArgs : List Arg}
    (hlen : ps.length = jArgs.length) {x : VReg}
    (hnone : mjLookupSub (ps.zip jArgs) x = none) : x ∉ ps := by
  induction ps generalizing jArgs with
  | nil => simp
  | cons p ps ih =>
      cases jArgs with
      | nil => simp at hlen
      | cons a as =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zip_cons_cons, mjLookupSub] at hnone
          by_cases hpx : p = x
          · subst hpx; simp at hnone
          · have hbeq : (p == x) = false := beq_false_of_ne hpx
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hnone
            simp only [List.mem_cons, not_or]
            exact ⟨Ne.symm hpx, ih hlen hnone⟩

private theorem mjSubstArg_eval {ps : List VReg} {jArgs : List Arg} {ρ₁ ρ₂ : Env}
    (hlen : ps.length = jArgs.length)
    (hsub : EnvSubRel ps (ps.zip jArgs) ρ₁ ρ₂) (a : Arg) :
    (mjSubstArg (ps.zip jArgs) a).eval ρ₂ = a.eval ρ₁ := by
  cases a with
  | imm _ => rfl
  | v x =>
      unfold mjSubstArg; dsimp only
      cases hlk : mjLookupSub (ps.zip jArgs) x with
      | some a' => exact (hsub.2 x a' hlk).symm
      | none => exact (hsub.1 x (mjLookupSub_none_of_not_mem hlen hlk)).symm

private theorem evalArgs_subst {ps : List VReg} {jArgs : List Arg} {ρ₁ ρ₂ : Env}
    (hlen : ps.length = jArgs.length)
    (hsub : EnvSubRel ps (ps.zip jArgs) ρ₁ ρ₂) (as : List Arg) :
    evalArgs ρ₂ (as.map (mjSubstArg (ps.zip jArgs))) = evalArgs ρ₁ as := by
  induction as with
  | nil => rfl
  | cons a rest ih =>
      unfold evalArgs at ih ⊢
      simp only [List.map_cons, List.mapM_cons, bind,
        mjSubstArg_eval hlen hsub a, ih]

private theorem mjSubstAddr?_eval {ps : List VReg} {jArgs : List Arg} {ρ₁ ρ₂ : Env} {ctx : Word}
    (hlen : ps.length = jArgs.length)
    (hsub : EnvSubRel ps (ps.zip jArgs) ρ₁ ρ₂) {m m' : Addr}
    (hm : mjSubstAddr? (ps.zip jArgs) m = some m') :
    m'.eval ρ₂ ctx = m.eval ρ₁ ctx := by
  have addr_eval_eq : ∀ (b1 b2 : Option Base) (i1 i2 : Option (VReg × X86.Scale)) (disp : Int),
      (match b1 with | none => some 0 | some (.v x) => ρ₂[x]? | some .ctx => some ctx) =
      (match b2 with | none => some 0 | some (.v x) => ρ₁[x]? | some .ctx => some ctx) →
      (match i1 with | none => some 0 | some (x, s) => (· * s.word) <$> ρ₂[x]?) =
      (match i2 with | none => some 0 | some (x, s) => (· * s.word) <$> ρ₁[x]?) →
      ({ base := b1, index := i1, disp := disp } : Addr).eval ρ₂ ctx =
      ({ base := b2, index := i2, disp := disp } : Addr).eval ρ₁ ctx := by
    intro b1 b2 i1 i2 disp hb hi
    unfold Addr.eval; dsimp only
    have hdo : ∀ (ob1 ob2 oi1 oi2 : Option Word),
        ob1 = ob2 → oi1 = oi2 →
        (do let b ← ob1; let i ← oi1; some (b + i + dispWord disp)) =
        (do let b ← ob2; let i ← oi2; some (b + i + dispWord disp)) := by
      intro _ _ _ _ h1 h2; rw [h1, h2]
    rcases b1 with _ | (_ | _) <;> rcases b2 with _ | (_ | _) <;>
      rcases i1 with _ | ⟨_, _⟩ <;> rcases i2 with _ | ⟨_, _⟩ <;>
      (dsimp only at hb hi ⊢; try exact hdo _ _ _ _ hb hi)
  have hidx_fin : ∀ (b1 b2 : Option Base) (mi : Option (VReg × X86.Scale)) (disp : Int),
      (match b1 with | none => some 0 | some (.v x) => ρ₂[x]? | some .ctx => some ctx) =
      (match b2 with | none => some 0 | some (.v x) => ρ₁[x]? | some .ctx => some ctx) →
      (match mi with
       | none => some { base := b1, index := none, disp := disp }
       | some (x, s) =>
           match mjLookupSub (ps.zip jArgs) x with
           | none => some { base := b1, index := some (x, s), disp := disp }
           | some (.v y) => some { base := b1, index := some (y, s), disp := disp }
           | some (.imm _) => none.bind fun idx' => some { base := b1, index := idx', disp := disp }) = some m' →
      m'.eval ρ₂ ctx = ({ base := b2, index := mi, disp := disp } : Addr).eval ρ₁ ctx := by
    intro b1 b2 mi disp hb h
    cases mi with
    | none =>
        simp only [Option.some.injEq] at h; rw [← h]
        exact addr_eval_eq b1 b2 none none disp hb rfl
    | some xs =>
        rcases xs with ⟨x, s⟩
        dsimp only at h
        cases hlk : mjLookupSub (ps.zip jArgs) x with
        | none =>
            rw [hlk] at h; simp only [Option.some.injEq] at h; rw [← h]
            exact addr_eval_eq b1 b2 (some (x, s)) (some (x, s)) disp hb
              (by dsimp only; rw [(hsub.1 x (mjLookupSub_none_of_not_mem hlen hlk)).symm])
        | some a' =>
            rw [hlk] at h
            cases a' with
            | imm _ => simp at h
            | v y =>
                simp only [Option.some.injEq] at h; rw [← h]
                have hxy : ρ₂[y]? = ρ₁[x]? := (hsub.2 x (.v y) hlk).symm
                exact addr_eval_eq b1 b2 (some (y, s)) (some (x, s)) disp hb (by dsimp only; rw [hxy])
  rcases m with ⟨mb, mi, disp⟩
  unfold mjSubstAddr? at hm; dsimp only at hm
  cases mb with
  | none =>
      simp only [bind, Option.bind_some] at hm
      exact hidx_fin none none mi disp rfl hm
  | some b =>
      cases b with
      | ctx =>
          simp only [bind, Option.bind_some] at hm
          exact hidx_fin (some .ctx) (some .ctx) mi disp rfl hm
      | v x =>
          dsimp only at hm
          cases hlk : mjLookupSub (ps.zip jArgs) x with
          | none =>
              rw [hlk] at hm; simp only [bind, Option.bind_some] at hm
              exact hidx_fin (some (.v x)) (some (.v x)) mi disp
                ((hsub.1 x (mjLookupSub_none_of_not_mem hlen hlk)).symm) hm
          | some a' =>
              rw [hlk] at hm
              cases a' with
              | imm _ => simp [bind] at hm
              | v y =>
                  simp only [bind, Option.bind_some] at hm
                  exact hidx_fin (some (.v y)) (some (.v x)) mi disp
                    ((hsub.2 x (.v y) hlk).symm) hm

private theorem mjSubstStoreStmt?_exec {ps : List VReg} {jArgs : List Arg} {ρ₁ ρ₂ : Env}
    {ctx : Word}
    (hlen : ps.length = jArgs.length)
    (hsub : EnvSubRel ps (ps.zip jArgs) ρ₁ ρ₂) {s s' : Stmt}
    (hs : mjSubstStoreStmt? (ps.zip jArgs) s = some s') :
    (∃ w m a m' a', s = .store w m a ∧ s' = .store w m' a' ∧
      m'.eval ρ₂ ctx = m.eval ρ₁ ctx ∧ a'.eval ρ₂ = a.eval ρ₁) := by
  cases s with
  | store w m a =>
      unfold mjSubstStoreStmt? at hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hs
      obtain ⟨m', hm', rfl⟩ := hs
      exact ⟨w, m, a, m', mjSubstArg (ps.zip jArgs) a, rfl, rfl,
        mjSubstAddr?_eval hlen hsub hm', mjSubstArg_eval hlen hsub a⟩
  | _ => cases hs

private theorem mjSubstStmts?_length {sub : List (VReg × Arg)} :
    ∀ {xs ys : List Stmt}, mjSubstStmts? sub xs = some ys → ys.length = xs.length
  | [], ys, h => by simp only [mjSubstStmts?, Option.some.injEq] at h; subst h; rfl
  | s :: rest, ys, h => by
      simp only [mjSubstStmts?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨s', _, rest', hrest', rfl⟩ := h
      simp [mjSubstStmts?_length hrest']

private theorem mjSubstStmts?_getElem {sub : List (VReg × Arg)} :
    ∀ {xs ys : List Stmt}, mjSubstStmts? sub xs = some ys →
      ∀ (i : Nat) (hi1 : i < xs.length) (hi2 : i < ys.length),
        mjSubstStoreStmt? sub xs[i] = some ys[i]
  | [], _, _, _, hi1, _ => by cases hi1
  | s :: rest, ys, h, i, hi1, hi2 => by
      simp only [mjSubstStmts?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨s', hs', rest', hrest', rfl⟩ := h
      cases i with
      | zero => exact hs'
      | succ j => exact mjSubstStmts?_getElem hrest' j (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

/-! ## Structural facts from `mergeJumpMode` -/

private structure MJFacts (F : Func) (a b : Label) (blkA blkB : Block) (clearB : Bool) where
  hlt : a < b
  ha : F.blocks[a]? = some blkA
  hb : F.blocks[b]? = some blkB
  haLt : a < F.blocks.size
  hbLt : b < F.blocks.size
  jArgs : List Arg
  htermA : blkA.term = .jump { target := b, args := jArgs }
  hedgesB : ∀ e ∈ blkB.term.edges, decide (e.target ≤ a) = decide (e.target ≤ b)
  hsole : clearB = true → jArgs.length = blkB.params.length ∧
    (∀ u, u < F.blocks.size → ∀ blk, F.blocks[u]? = some blk →
      (∀ s ∈ blk.body.toList, ∀ x ∈ s.uses, x ∉ blkB.params) ∧
      (∀ x ∈ blk.term.uses, x ∉ blkB.params) ∧
      (∀ x ∈ blk.term.edgeUses, x ∉ blkB.params)) ∧
    ∀ u, u < F.blocks.size → u ≠ a →
      ∀ blk, F.blocks[u]? = some blk → ∀ e ∈ blk.term.edges, e.target ≠ b
  bodyB' : List Stmt
  termB' : Term
  hbodyEq : clearB = true → bodyB' = blkB.body.toList ∧ termB' = blkB.term
  hsub : clearB = false →
    jArgs.length = blkB.params.length ∧
    noDupRegs blkB.params = true ∧
    (∀ u, u < F.blocks.size → u ≠ b → ∀ blk, F.blocks[u]? = some blk →
      (∀ s ∈ blk.body.toList, ∀ x ∈ s.uses, x ∉ blkB.params) ∧
      (∀ x ∈ blk.term.uses, x ∉ blkB.params) ∧
      (∀ x ∈ blk.term.edgeUses, x ∉ blkB.params)) ∧
    mjSubstStmts? (blkB.params.zip jArgs) blkB.body.toList = some bodyB' ∧
    mjSubstTerm? (blkB.params.zip jArgs) blkB.term = some termB'

private theorem paramsLocalTo_sound {F : Func} {b : Label} {ps : List VReg}
    (h : paramsLocalTo F b ps = true) :
    ∀ u, u < F.blocks.size → u ≠ b → ∀ blk, F.blocks[u]? = some blk →
      (∀ s ∈ blk.body.toList, ∀ x ∈ s.uses, x ∉ ps) ∧
      (∀ x ∈ blk.term.uses, x ∉ ps) ∧
      (∀ x ∈ blk.term.edgeUses, x ∉ ps) := by
  intro u hu hne blk hbu
  unfold paramsLocalTo at h
  by_cases hemp : ps.isEmpty = true
  · have hnil : ps = [] := List.isEmpty_iff.1 hemp
    subst hnil
    exact ⟨fun _ _ _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
    have hu' := h u (List.mem_range.2 hu)
    have hbeq : (u == b) = false := beq_false_of_ne hne
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbu, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hu'
    obtain ⟨⟨hbody, htuse⟩, heuse⟩ := hu'
    have hnc : ∀ x, ps.contains x = false → x ∉ ps := fun x hf hm => by
      have := List.contains_iff_mem.2 hm; rw [this] at hf; cases hf
    exact ⟨fun s hs x hx => hnc x (hbody s hs x hx),
           fun x hx => hnc x (htuse x hx),
           fun x hx => hnc x (heuse x hx)⟩

private theorem paramsUnused_sound {F : Func} {ps : List VReg}
    (h : paramsUnused F ps = true) :
    ∀ u, u < F.blocks.size → ∀ blk, F.blocks[u]? = some blk →
      (∀ s ∈ blk.body.toList, ∀ x ∈ s.uses, x ∉ ps) ∧
      (∀ x ∈ blk.term.uses, x ∉ ps) ∧
      (∀ x ∈ blk.term.edgeUses, x ∉ ps) := by
  intro u hu blk hbu
  unfold paramsUnused at h
  by_cases hemp : ps.isEmpty = true
  · have hnil : ps = [] := List.isEmpty_iff.1 hemp
    subst hnil
    exact ⟨fun _ _ _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h
    have hu' := h u (List.mem_range.2 hu)
    simp only [hbu, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hu'
    obtain ⟨⟨hbody, htuse⟩, heuse⟩ := hu'
    have hnc : ∀ x, ps.contains x = false → x ∉ ps := fun x hf hm => by
      have := List.contains_iff_mem.2 hm; rw [this] at hf; cases hf
    exact ⟨fun s hs x hx => hnc x (hbody s hs x hx),
           fun x hx => hnc x (htuse x hx),
           fun x hx => hnc x (heuse x hx)⟩

private theorem mjFacts_of_mode {F : Func} {a b : Label} {clearB : Bool}
    (hmode : mergeJumpMode F a b = some clearB) :
    ∃ blkA blkB, Nonempty (MJFacts F a b blkA blkB clearB) := by
  unfold mergeJumpMode at hmode
  by_cases hlt : a < b
  · rw [ite_eq_right (by simp [hlt])] at hmode
    cases ha : F.blocks[a]? with
    | none => rw [ha] at hmode; cases hmode
    | some blkA =>
        cases hb : F.blocks[b]? with
        | none => rw [ha, hb] at hmode; cases hmode
        | some blkB =>
            rw [ha, hb] at hmode; dsimp only at hmode
            cases htA : blkA.term with
            | jump eA =>
                rw [htA] at hmode; dsimp only at hmode
                rcases eA with ⟨b', jArgs⟩
                dsimp only at hmode
                split at hmode
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                  obtain ⟨hbEq, hedgesB⟩ := hcond
                  subst hbEq
                  have haLt : a < F.blocks.size := (Array.getElem?_eq_some_iff.1 ha).1
                  have hbLt : b' < F.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
                  split at hmode
                  · rename_i hsoleCond
                    cases hmode
                    simp only [Bool.and_eq_true, beq_iff_eq] at hsoleCond
                    obtain ⟨⟨hlen, hunused⟩, his⟩ := hsoleCond
                    refine ⟨blkA, blkB, ⟨MJFacts.mk hlt ha hb haLt hbLt jArgs htA hedgesB ?_
                      blkB.body.toList blkB.term (fun _ => ⟨rfl, rfl⟩) (fun hc => by cases hc)⟩⟩
                    intro _
                    refine ⟨hlen, paramsUnused_sound hunused, fun u hu hne blk hbu e he => ?_⟩
                    unfold isSolePred at his
                    rw [List.all_eq_true] at his
                    have hu' := his u (List.mem_range.2 hu)
                    have hbeq : (u == a) = false := beq_false_of_ne hne
                    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbu, List.all_eq_true] at hu'
                    simpa [bne_iff_ne] using hu' e he
                  · split at hmode
                    · rename_i hsubCond
                      cases hmode
                      simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hsubCond
                      obtain ⟨⟨⟨⟨hlen, hnd⟩, hloc⟩, ⟨bodyB', hsb⟩⟩, ⟨termB', hst⟩⟩ := hsubCond
                      exact ⟨blkA, blkB, ⟨MJFacts.mk hlt ha hb haLt hbLt jArgs htA hedgesB
                        (fun hc => by cases hc) bodyB' termB' (fun hc => by cases hc)
                        (fun _ => ⟨hlen, hnd, paramsLocalTo_sound hloc, hsb, hst⟩)⟩⟩
                    · cases hmode
                · cases hmode
            | _ => rw [htA] at hmode; cases hmode
  · rw [ite_eq_left (by simp [hlt])] at hmode; cases hmode

private theorem mjFacts_ne_b_of_edge {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) {e : Edge} (he : e ∈ blkB.term.edges) :
    e.target ≠ b := by
  intro hEq
  have h1 := hf.hedgesB e he
  rw [hEq] at h1
  have hgt : ¬(b ≤ a) := Nat.not_le.2 hf.hlt
  simp [hgt] at h1

private theorem mjFacts_bodyB'_length {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) :
    hf.bodyB'.length = blkB.body.size := by
  cases clearB with
  | true =>
      obtain ⟨hb, _⟩ := hf.hbodyEq rfl
      rw [hb]; simp
  | false =>
      obtain ⟨_, _, _, hsb, _⟩ := hf.hsub rfl
      have hl := mjSubstStmts?_length hsb
      simpa using hl

private theorem mjFacts_params_local {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) {u : Label} (hu : u < F.blocks.size) (hne : u ≠ b)
    {blk : Block} (hbu : F.blocks[u]? = some blk) :
    (∀ s ∈ blk.body.toList, ∀ x ∈ s.uses, x ∉ blkB.params) ∧
    (∀ x ∈ blk.term.uses, x ∉ blkB.params) ∧
    (∀ x ∈ blk.term.edgeUses, x ∉ blkB.params) := by
  cases clearB with
  | true =>
      exact (hf.hsole rfl).2.1 u hu blk hbu
  | false =>
      exact (hf.hsub rfl).2.2.1 u hu hne blk hbu

/-! ## Block lookup lemmas for `buildMergedJumpFunc` -/

private def mergedBlk (blkA : Block) (bodyB' : List Stmt) (termB' : Term) : Block :=
  { blkA with body := blkA.body ++ bodyB'.toArray, term := termB' }

private theorem buildMJ_params (F : Func) (a b : Label) (clearB : Bool) :
    (buildMergedJumpFunc F a b clearB).params = F.params := by
  unfold buildMergedJumpFunc
  cases F.blocks[a]? <;> cases F.blocks[b]? <;> rfl

private theorem buildMJ_blocks_a {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) :
    (buildMergedJumpFunc F a b clearB).blocks[a]? = some (mergedBlk blkA hf.bodyB' hf.termB') := by
  unfold buildMergedJumpFunc mergedBlk
  rw [hf.ha, hf.hb]; dsimp only
  have hne : a ≠ b := Nat.ne_of_lt hf.hlt
  cases clearB with
  | true =>
      obtain ⟨hb, ht⟩ := hf.hbodyEq rfl
      simp [hf.haLt, Ne.symm hne, hb, ht]
  | false =>
      obtain ⟨_, _, _, hsb, hst⟩ := hf.hsub rfl
      simp [hf.htermA, hsb, hst, hf.haLt]

private theorem buildMJ_blocks_other {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) {u : Label} (hna : u ≠ a) (hnb : clearB = true → u ≠ b) :
    (buildMergedJumpFunc F a b clearB).blocks[u]? = F.blocks[u]? := by
  unfold buildMergedJumpFunc
  rw [hf.ha, hf.hb]; dsimp only
  cases clearB with
  | false => simp [Ne.symm hna]
  | true =>
      have hnb' : u ≠ b := hnb rfl
      simp [Ne.symm hna, Ne.symm hnb']

/-! ## Simulation relation -/

private inductive MJCallerRel (fi : FunId) (a b : Label) (ps : List VReg) (nA : Nat) (clearB : Bool) :
    Frame → Frame → Prop
  | other {fr : Frame} (hne : fr.fn ≠ fi) : MJCallerRel fi a b ps nA clearB fr fr
  | same {fr₁ fr₂ : Frame}
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hl : fr₂.label = fr₁.label) (hp : fr₂.pos = fr₁.pos) (hd : fr₂.dsts = fr₁.dsts)
      (hna : fr₁.label = a → fr₁.pos ≤ nA)
      (hnb : clearB = true → fr₁.label ≠ b)
      (henv : if fr₁.label = b then EnvAgree fr₁.env fr₂.env else EnvAgreeOff ps fr₁.env fr₂.env) :
      MJCallerRel fi a b ps nA clearB fr₁ fr₂
  | mergedSole {fr₁ fr₂ : Frame}
      (hcb : clearB = true)
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hl₁ : fr₁.label = b) (hl₂ : fr₂.label = a)
      (hp : fr₂.pos = nA + fr₁.pos) (hd : fr₂.dsts = fr₁.dsts)
      (henv : EnvAgreeOff ps fr₁.env fr₂.env) :
      MJCallerRel fi a b ps nA clearB fr₁ fr₂

private inductive MJFrameRel (fi : FunId) (a b : Label) (ps : List VReg) (sub : List (VReg × Arg))
    (nA : Nat) (clearB : Bool) : Frame → Frame → Prop
  | caller {fr₁ fr₂ : Frame} :
      MJCallerRel fi a b ps nA clearB fr₁ fr₂ → MJFrameRel fi a b ps sub nA clearB fr₁ fr₂
  | mergedSub {fr₁ fr₂ : Frame}
      (hcb : clearB = false)
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hl₁ : fr₁.label = b) (hl₂ : fr₂.label = a)
      (hp : fr₂.pos = nA + fr₁.pos) (hd : fr₂.dsts = fr₁.dsts)
      (henv : EnvSubRel ps sub fr₁.env fr₂.env) :
      MJFrameRel fi a b ps sub nA clearB fr₁ fr₂

private inductive MJRestRel (fi : FunId) (a b : Label) (ps : List VReg) (nA : Nat) (clearB : Bool) :
    List Frame → List Frame → Prop
  | nil : MJRestRel fi a b ps nA clearB [] []
  | cons {fr₁ fr₂ : Frame} {r₁ r₂ : List Frame} :
      MJCallerRel fi a b ps nA clearB fr₁ fr₂ → MJRestRel fi a b ps nA clearB r₁ r₂ →
      MJRestRel fi a b ps nA clearB (fr₁ :: r₁) (fr₂ :: r₂)

private inductive MJStackRel (fi : FunId) (a b : Label) (ps : List VReg) (sub : List (VReg × Arg))
    (nA : Nat) (clearB : Bool) : List Frame → List Frame → Prop
  | nil : MJStackRel fi a b ps sub nA clearB [] []
  | cons {fr₁ fr₂ : Frame} {r₁ r₂ : List Frame} :
      MJFrameRel fi a b ps sub nA clearB fr₁ fr₂ → MJRestRel fi a b ps nA clearB r₁ r₂ →
      MJStackRel fi a b ps sub nA clearB (fr₁ :: r₁) (fr₂ :: r₂)

private def MJStateRel (fi : FunId) (a b : Label) (ps : List VReg) (sub : List (VReg × Arg))
    (nA : Nat) (clearB : Bool) (s₁ s₂ : State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧ MJStackRel fi a b ps sub nA clearB s₁.stack s₂.stack

private theorem mj_enter_rel {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) })
    {g : FunId} {vals : List Word} {callee : Frame}
    (hent : enter p g vals = some callee) :
    enter q g vals = some callee ∧
      MJCallerRel fi a b blkB.params blkA.body.size clearB callee callee := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hent2 : enter q g vals = some callee := by
    unfold enter at hent ⊢
    by_cases hgf : g = fi
    · subst hgf
      have hget : q.funcs[g]? = some (buildMergedJumpFunc F a b clearB) := by
        rw [hq]; simp [hfiLt]
      rw [hpfi] at hent; rw [hget]
      simpa [buildMJ_params] using hent
    · have hget : q.funcs[g]? = p.funcs[g]? := by
        rw [hq]; simp [Ne.symm hgf]
      rw [hget]; exact hent
  have hfn : callee.fn = g := by
    unfold enter at hent
    cases hpg : p.funcs[g]? with
    | none => simp [hpg] at hent
    | some G =>
        rw [hpg] at hent; simp only [Option.bind_eq_bind, Option.bind_some] at hent
        cases hbp : bindParams ∅ G.params vals with
        | none => simp [hbp] at hent
        | some ρ => rw [hbp] at hent; cases hent; rfl
  have hl0 : callee.label = 0 := by
    unfold enter at hent
    cases hpg : p.funcs[g]? with
    | none => simp [hpg] at hent
    | some G =>
        rw [hpg] at hent; simp only [Option.bind_eq_bind, Option.bind_some] at hent
        cases hbp : bindParams ∅ G.params vals with
        | none => simp [hbp] at hent
        | some ρ => rw [hbp] at hent; cases hent; rfl
  have hp0 : callee.pos = 0 := by
    unfold enter at hent
    cases hpg : p.funcs[g]? with
    | none => simp [hpg] at hent
    | some G =>
        rw [hpg] at hent; simp only [Option.bind_eq_bind, Option.bind_some] at hent
        cases hbp : bindParams ∅ G.params vals with
        | none => simp [hbp] at hent
        | some ρ => rw [hbp] at hent; cases hent; rfl
  refine ⟨hent2, ?_⟩
  by_cases hgf : g = fi
  · refine MJCallerRel.same (hfn.trans hgf) (hfn.trans hgf) rfl rfl rfl
      (fun _ => by rw [hp0]; exact Nat.zero_le _)
      (fun _ => by rw [hl0]; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) hf.hlt)) ?_
    split
    · exact envAgree_refl _
    · exact envAgree_to_off (envAgree_refl _)
  · exact MJCallerRel.other (hfn.symm ▸ hgf)

private theorem mj_ret_caller {fi : FunId} {a b : Label} {ps : List VReg} {nA : Nat} {clearB : Bool}
    {c₁ c₂ : Frame} {vals : List Word} {ρ₁' : Env}
    (hc : MJCallerRel fi a b ps nA clearB c₁ c₂)
    (hbp : bindParams c₁.env c₁.dsts vals = some ρ₁') :
    ∃ ρ₂', bindParams c₂.env c₂.dsts vals = some ρ₂' ∧
      MJCallerRel fi a b ps nA clearB
        { c₁ with env := ρ₁', dsts := [] } { c₂ with env := ρ₂', dsts := [] } := by
  cases hc with
  | other hne => exact ⟨ρ₁', hbp, MJCallerRel.other hne⟩
  | same hfn₁ hfn₂ hl hp hd hna hnb henv =>
      rw [hd]
      by_cases hlb : c₁.label = b
      · rw [ite_eq_left hlb] at henv
        obtain ⟨ρ₂', hbp2, hag'⟩ := bindParams_agree henv hbp
        exact ⟨ρ₂', hbp2, MJCallerRel.same hfn₁ hfn₂ hl hp rfl hna hnb (by simp [hlb, hag'])⟩
      · rw [ite_eq_right hlb] at henv
        obtain ⟨ρ₂', hbp2, hoff'⟩ := bindParams_agreeOff henv hbp
        exact ⟨ρ₂', hbp2, MJCallerRel.same hfn₁ hfn₂ hl hp rfl hna hnb (by simp [hlb, hoff'])⟩
  | mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp hd henv =>
      rw [hd]
      obtain ⟨ρ₂', hbp2, hag'⟩ := bindParams_agreeOff henv hbp
      exact ⟨ρ₂', hbp2, MJCallerRel.mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp rfl hag'⟩

/-! ## Terminator helpers for `¬pos < body.size` -/

private theorem takeEdge_ne_done {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {vs : List Word} {m : X86.Memory} :
    takeEdge F s fr rest ρ e ≠ .done vs m := by
  unfold takeEdge
  cases F.blocks[e.target]? <;> simp
  cases evalArgs ρ e.args <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem takeEdge_ne_fail {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {fl : Sem.Resource} :
    takeEdge F s fr rest ρ e ≠ .fail fl := by
  unfold takeEdge
  cases F.blocks[e.target]? <;> simp
  cases evalArgs ρ e.args <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem takeEdge_ne_trap {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} :
    takeEdge F s fr rest ρ e ≠ .trap := by
  unfold takeEdge
  cases F.blocks[e.target]? <;> simp
  cases evalArgs ρ e.args <;> simp
  cases bindParams ρ _ _ <;> simp

private theorem step_ge_jump {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {e : Edge}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .jump e) :
    step p { mem, ctx, stack := fr :: rest } = takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env e := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]

private theorem step_ge_br {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {c : Cond} {w : Width} {a b : Arg} {t e : Edge} {va vb : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .br c w a b t e)
    (ha : a.eval fr.env = some va) (hb' : b.eval fr.env = some vb) :
    step p { mem, ctx, stack := fr :: rest } =
      takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env (if c.holds w va vb then t else e) := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]; dsimp only; rw [ha, hb']

private theorem step_ge_brOvf {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {o : Ovf} {x : VReg} {a b : Arg} {ok ovf : Edge} {va vb : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .brOvf o x a b ok ovf)
    (ha : a.eval fr.env = some va) (hb' : b.eval fr.env = some vb) :
    step p { mem, ctx, stack := fr :: rest } =
      takeEdge F { mem, ctx, stack := fr :: rest } fr rest (fr.env.insert x (o.eval va vb).1)
        (if (o.eval va vb).2 then ovf else ok) := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]; dsimp only; rw [ha, hb']

private theorem step_ge_ret_caller {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr caller : Frame} {rest : List Frame} {as : List Arg} {vals : List Word} {ρ : Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .ret as)
    (hev : evalArgs fr.env as = some vals) (hbp : bindParams caller.env caller.dsts vals = some ρ) :
    step p { mem, ctx, stack := fr :: caller :: rest } =
      .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]; dsimp only; rw [hev]; dsimp only; rw [hbp]

private theorem step_ge_ret_done {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {as : List Arg} {vals : List Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .ret as)
    (hev : evalArgs fr.env as = some vals) :
    step p { mem, ctx, stack := [fr] } = .done vals mem := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]; dsimp only; rw [hev]

private theorem step_ge_tail {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr callee : Frame} {rest : List Frame} {g : FunId} {as : List Arg} {vals : List Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .tail g as)
    (hev : evalArgs fr.env as = some vals) (hent : enter p g vals = some callee) :
    step p { mem, ctx, stack := fr :: rest } = .next { mem, ctx, stack := callee :: rest } true := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]; dsimp only; rw [hev]; simp [hent]

private theorem step_ge_fail {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {fl : Sem.Resource}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .fail fl) :
    step p { mem, ctx, stack := fr :: rest } = .fail fl := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]

private theorem step_ge_trap {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .trap) :
    step p { mem, ctx, stack := fr :: rest } = .trap := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dite_eq_right (fun h => absurd h hpos), ht]

/-! ## Edge transfer helper inside `fi` -/

private theorem mj_takeEdge_fi {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB)
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {ρ₁ ρ₂ : Env} {e₁ e₂ : Edge} {s₁' : State} {tick : Bool}
    (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi) (hd : fr₂.dsts = fr₁.dsts)
    (hrest : MJRestRel fi a b blkB.params blkA.body.size clearB rest₁ rest₂)
    (htgt : e₂.target = e₁.target)
    (hnb : clearB = true → e₁.target ≠ b)
    (htick : decide (e₁.target ≤ fr₂.label) = decide (e₁.target ≤ fr₁.label))
    (hag : EnvAgreeOff blkB.params ρ₁ ρ₂)
    (hevEq : evalArgs ρ₂ e₂.args = evalArgs ρ₁ e₁.args)
    (ht : takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ₁ e₁ = .next s₁' tick) :
    ∃ s₂', takeEdge (buildMergedJumpFunc F a b clearB) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ₂ e₂ = .next s₂' tick ∧
      MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB s₁' s₂' := by
  unfold takeEdge at ht ⊢
  rw [htgt]
  cases htb : F.blocks[e₁.target]? with
  | none => simp [htb] at ht
  | some tb =>
      rw [htb] at ht
      have htb2 : ∃ tb2, (buildMergedJumpFunc F a b clearB).blocks[e₁.target]? = some tb2 ∧ tb2.params = tb.params := by
        by_cases hta : e₁.target = a
        · subst hta
          have hEq : tb = blkA := Option.some.inj (htb.symm.trans hf.ha)
          subst tb
          exact ⟨mergedBlk blkA hf.bodyB' hf.termB', buildMJ_blocks_a hf, rfl⟩
        · exact ⟨tb, by rw [buildMJ_blocks_other hf hta hnb, htb], rfl⟩
      obtain ⟨tb2, htb2Eq, hparamsEq⟩ := htb2
      rw [htb2Eq, hevEq]
      cases hev : evalArgs ρ₁ e₁.args with
      | none => simp [hev] at ht
      | some vals =>
          rw [hev] at ht; dsimp only at ht ⊢
          rw [hparamsEq]
          cases hbp : bindParams ρ₁ tb.params vals with
          | none => simp [hbp] at ht
          | some ρ₁' =>
              rw [hbp] at ht
              simp only [Step.next.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              rw [htick]
              by_cases htbB : e₁.target = b
              · have hEq : tb = blkB := Option.some.inj (htb.symm.trans (htbB ▸ hf.hb))
                subst tb
                obtain ⟨ρ₂', hbp2, hag'⟩ := bindParams_agree_same hag hbp
                rw [hbp2]
                refine ⟨_, rfl, rfl, rfl, .cons (.caller ?_) hrest⟩
                exact MJCallerRel.same hfn₁ hfn₂ rfl rfl hd (fun _ => Nat.zero_le _) hnb
                  (by simp [htbB, hag'])
              · obtain ⟨ρ₂', hbp2, hoff'⟩ := bindParams_agreeOff hag hbp
                rw [hbp2]
                refine ⟨_, rfl, rfl, rfl, .cons (.caller ?_) hrest⟩
                exact MJCallerRel.same hfn₁ hfn₂ rfl rfl hd (fun _ => Nat.zero_le _) hnb
                  (by simp [htbB, hoff'])

/-! ## Step simulation for `next` -/

private theorem mj_step_next {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) })
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {s₁' : State} {tick : Bool}
    (hfr : MJFrameRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB fr₁ fr₂)
    (hrest : MJRestRel fi a b blkB.params blkA.body.size clearB rest₁ rest₂)
    (hs : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' tick) :
    ∃ c s₂', Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      tick.toNat ≤ c ∧ MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB s₁' s₂' := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildMergedJumpFunc F a b clearB) := by
    rw [hq]; simp [hfiLt]
  have hOne : ∀ {s₂' : State},
      step q { mem, ctx, stack := fr₂ :: rest₂ } = .next s₂' tick →
      MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB s₁' s₂' →
      ∃ c s₂', Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
        tick.toNat ≤ c ∧ MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB s₁' s₂' :=
    fun hqst hrel' => ⟨tick.toNat, _, Sem.Star.single (semStep_next.2 hqst), Nat.le_refl _, hrel'⟩
  cases hfr with
  | caller hcal =>
    cases hcal with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by
          rw [hq]; simp [Ne.symm hne]
        unfold step at hs; dsimp only at hs
        cases hpg : p.funcs[fr₁.fn]? with
        | none => rw [hpg] at hs; cases hs
        | some G =>
            rw [hpg] at hs; dsimp only at hs
            cases hblk : G.blocks[fr₁.label]? with
            | none => rw [hblk] at hs; cases hs
            | some blk =>
                rw [hblk] at hs; dsimp only at hs
                by_cases hpos : fr₁.pos < blk.body.size
                · rw [dite_eq_left hpos] at hs
                  cases hst : blk.body[fr₁.pos] with
                  | call rs g as =>
                      rw [hst] at hs; dsimp only at hs
                      cases hev : evalArgs fr₁.env as with
                      | none => simp [hev] at hs
                      | some vals =>
                          rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                          cases hent : enter p g vals with
                          | none => rw [hent] at hs; cases hs
                          | some callee =>
                              rw [hent] at hs; simp only [Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                              exact hOne (step_call (hqg.trans hpg) hblk hpos hst hev hent2)
                                ⟨rfl, rfl, .cons (.caller hcal) (.cons (MJCallerRel.other hne) hrest)⟩
                  | assign x rhs =>
                      rw [hst] at hs; dsimp only at hs
                      cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                      | none => rw [hex] at hs; cases hs
                      | some pair =>
                          rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                          exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                            ⟨rfl, rfl, .cons (.caller (MJCallerRel.other hne)) hrest⟩
                  | limb r1 r2 op =>
                      rw [hst] at hs; dsimp only at hs
                      cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                      | none => rw [hex] at hs; cases hs
                      | some pair =>
                          rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                          exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                            ⟨rfl, rfl, .cons (.caller (MJCallerRel.other hne)) hrest⟩
                  | store w m' a' =>
                      rw [hst] at hs; dsimp only at hs
                      cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
                      | none => rw [hex] at hs; cases hs
                      | some pair =>
                          rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                          exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                            ⟨rfl, rfl, .cons (.caller (MJCallerRel.other hne)) hrest⟩
                · rw [dite_eq_right (fun h => absurd h hpos)] at hs
                  have hte : ∀ (ρ : Env) (e : Edge),
                      takeEdge G { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ e = .next s₁' tick →
                      ∃ s₂', takeEdge G { mem, ctx, stack := fr₁ :: rest₂ } fr₁ rest₂ ρ e = .next s₂' tick ∧
                        MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB s₁' s₂' := by
                    intro ρ e hte
                    unfold takeEdge at hte ⊢
                    cases htb : G.blocks[e.target]? with
                    | none => simp [htb] at hte
                    | some tb =>
                        rw [htb] at hte
                        cases hev : evalArgs ρ e.args with
                        | none => simp [hev] at hte
                        | some vs =>
                            rw [hev] at hte; dsimp only at hte ⊢
                            cases hbp : bindParams ρ tb.params vs with
                            | none => simp [hbp] at hte
                            | some ρ' =>
                                rw [hbp] at hte; simp only [Step.next.injEq] at hte
                                obtain ⟨rfl, rfl⟩ := hte
                                exact ⟨_, rfl, rfl, rfl, .cons (.caller (MJCallerRel.other hne)) hrest⟩
                  cases ht : blk.term with
                  | jump e =>
                      rw [ht] at hs; dsimp only at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := hte fr₁.env e hs
                      exact hOne (by rw [step_ge_jump (hqg.trans hpg) hblk hpos ht]; exact hte2) hrel'
                  | br c w a' b' t f =>
                      rw [ht] at hs; dsimp only at hs
                      cases ha' : a'.eval fr₁.env with
                      | none => simp [ha'] at hs
                      | some va =>
                          cases hb' : b'.eval fr₁.env with
                          | none => simp [ha', hb'] at hs
                          | some vb =>
                              rw [ha', hb'] at hs; dsimp only at hs
                              obtain ⟨s₂', hte2, hrel'⟩ := hte fr₁.env _ hs
                              exact hOne (by rw [step_ge_br (hqg.trans hpg) hblk hpos ht ha' hb']; exact hte2) hrel'
                  | brOvf o x a' b' ok ovf =>
                      rw [ht] at hs; dsimp only at hs
                      cases ha' : a'.eval fr₁.env with
                      | none => simp [ha'] at hs
                      | some va =>
                          cases hb' : b'.eval fr₁.env with
                          | none => simp [ha', hb'] at hs
                          | some vb =>
                              rw [ha', hb'] at hs; dsimp only at hs
                              obtain ⟨s₂', hte2, hrel'⟩ := hte _ _ hs
                              exact hOne (by rw [step_ge_brOvf (hqg.trans hpg) hblk hpos ht ha' hb']; exact hte2) hrel'
                  | ret as =>
                      rw [ht] at hs; dsimp only at hs
                      cases hev : evalArgs fr₁.env as with
                      | none => simp [hev] at hs
                      | some vals =>
                          rw [hev] at hs; dsimp only at hs
                          cases hrest with
                          | nil => cases hs
                          | cons hc hr =>
                              rename_i c₁ c₂ r₁ r₂
                              dsimp only at hs
                              cases hbp : bindParams c₁.env c₁.dsts vals with
                              | none => simp [hbp] at hs
                              | some ρ' =>
                                  rw [hbp] at hs; simp only [Step.next.injEq] at hs
                                  obtain ⟨rfl, rfl⟩ := hs
                                  obtain ⟨ρ₂', hbp2, hc'⟩ := mj_ret_caller hc hbp
                                  exact hOne (step_ge_ret_caller (hqg.trans hpg) hblk hpos ht hev hbp2)
                                    ⟨rfl, rfl, .cons (.caller hc') hr⟩
                  | tail g as =>
                      rw [ht] at hs; dsimp only at hs
                      cases hev : evalArgs fr₁.env as with
                      | none => simp [hev] at hs
                      | some vals =>
                          rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                          cases hent : enter p g vals with
                          | none => rw [hent] at hs; cases hs
                          | some callee =>
                              rw [hent] at hs; simp only [Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                              exact hOne (step_ge_tail (hqg.trans hpg) hblk hpos ht hev hent2)
                                ⟨rfl, rfl, .cons (.caller hcal) hrest⟩
                  | fail _ => rw [ht] at hs; cases hs
                  | trap => rw [ht] at hs; cases hs
    | same hfn₁ hfn₂ hl hp hd hna hnb henv =>
        have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
        have hqfi' : q.funcs[fr₂.fn]? = some (buildMergedJumpFunc F a b clearB) := hfn₂ ▸ hqfi
        by_cases hla : fr₁.label = a
        · have hneB : fr₁.label ≠ b := hla ▸ Nat.ne_of_lt hf.hlt
          rw [ite_eq_right hneB] at henv
          have hlocA := mjFacts_params_local hf hf.haLt (Nat.ne_of_lt hf.hlt) hf.ha
          have hposLe : fr₁.pos ≤ blkA.body.size := hna hla
          have hblk1 : F.blocks[fr₁.label]? = some blkA := hla ▸ hf.ha
          have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₂.label]? =
              some (mergedBlk blkA hf.bodyB' hf.termB') := by
            rw [hl, hla]; exact buildMJ_blocks_a hf
          by_cases hpos : fr₁.pos < blkA.body.size
          · have hpos2 : fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
              simp only [mergedBlk, Array.size_append, hp]; omega
            have hstEq : (mergedBlk blkA hf.bodyB' hf.termB').body[fr₂.pos]'hpos2 = blkA.body[fr₁.pos]'hpos := by
              simp [mergedBlk, hp, Array.getElem_append_left hpos]
            have hleNext : fr₁.pos + 1 ≤ blkA.body.size := hpos
            have hstMem : blkA.body[fr₁.pos] ∈ blkA.body.toList := by simp
            have hstUses : ∀ x ∈ blkA.body[fr₁.pos].uses, x ∉ blkB.params :=
              hlocA.1 _ hstMem
            unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs
            rw [hblk1] at hs; dsimp only at hs; rw [dite_eq_left hpos] at hs
            cases hst : blkA.body[fr₁.pos] with
            | call rs g as =>
                rw [hst] at hs; dsimp only at hs
                have husesAs : ∀ x ∈ argsUses as, x ∉ blkB.params := by
                  intro x hx; exact hstUses x (by rw [hst]; exact hx)
                have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                  (evalArgs_congr fun x hx => henv x (husesAs x hx)).symm
                cases hev : evalArgs fr₁.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                    cases hent : enter p g vals with
                    | none => rw [hent] at hs; cases hs
                    | some callee =>
                        rw [hent] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                        exact hOne (step_call hqfi' hblk2 hpos2 (hstEq.trans hst) (hevEq.trans hev) hent2)
                          ⟨rfl, rfl, .cons (.caller hcal) (.cons
                            (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) rfl (fun _ => hleNext) hnb
                              (by simp [hneB, henv])) hrest)⟩
            | assign x rhs =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                | none => rw [hex] at hs; cases hs
                | some pair =>
                    rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨ρ₂', hex2, hoff'⟩ := stmt_exec_agreeOff henv (hst ▸ hstUses) hex
                    exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                      ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                        (fun _ => hleNext) hnb (by simp [hneB, hoff']))) hrest⟩
            | limb r1 r2 op =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                | none => rw [hex] at hs; cases hs
                | some pair =>
                    rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨ρ₂', hex2, hoff'⟩ := stmt_exec_agreeOff henv (hst ▸ hstUses) hex
                    exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                      ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                        (fun _ => hleNext) hnb (by simp [hneB, hoff']))) hrest⟩
            | store w m' a' =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
                | none => rw [hex] at hs; cases hs
                | some pair =>
                    rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨ρ₂', hex2, hoff'⟩ := stmt_exec_agreeOff henv (hst ▸ hstUses) hex
                    exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                      ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                        (fun _ => hleNext) hnb (by simp [hneB, hoff']))) hrest⟩
          · -- `fr₁.pos = blkA.body.size`: source jumps `a → b(jArgs)` in 0 ticks; target stutters!
            have hpEq : fr₁.pos = blkA.body.size := Nat.le_antisymm hposLe (Nat.le_of_not_lt hpos)
            rw [step_ge_jump hpfi' hblk1 hpos hf.htermA] at hs
            unfold takeEdge at hs
            rw [hf.hb] at hs
            cases hev : evalArgs fr₁.env hf.jArgs with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; dsimp only at hs
                cases hbp : bindParams fr₁.env blkB.params vals with
                | none => simp [hbp] at hs
                | some ρ₁' =>
                    rw [hbp] at hs
                    simp only [hla, Nat.not_le.2 hf.hlt, decide_false, Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    by_cases hcb : clearB = true
                    · have hag : EnvAgreeOff blkB.params ρ₁' fr₂.env := fun y hy => by
                        rw [bindParams_not_mem' hbp y hy]
                        exact henv y hy
                      exact ⟨0, _, Sem.Star.refl _, Nat.le_refl 0, rfl, rfl, .cons (.caller
                        (MJCallerRel.mergedSole hcb hfn₁ hfn₂ rfl (hl.trans hla)
                          (by simp [hp, hpEq]) hd hag)) hrest⟩
                    · have hcbF : clearB = false := Bool.eq_false_iff.2 hcb
                      obtain ⟨hlen, hnd, _, _, _⟩ := hf.hsub hcbF
                      have husesJ : ∀ x ∈ argsUses hf.jArgs, x ∉ blkB.params := by
                        intro x hx
                        exact hlocA.2.2 x (by simp [hf.htermA, Term.edgeUses, Term.edges, hx])
                      have hev2 : evalArgs fr₂.env hf.jArgs = some vals :=
                        (evalArgs_congr fun x hx => henv x (husesJ x hx)).symm.trans hev
                      have hsubRel := bindParams_subRel hnd hlen.symm henv hev2 hbp
                      exact ⟨0, _, Sem.Star.refl _, Nat.le_refl 0, rfl, rfl, .cons
                        (MJFrameRel.mergedSub hcbF hfn₁ hfn₂ rfl (hl.trans hla)
                          (by simp [hp, hpEq]) hd hsubRel) hrest⟩
        · -- `fr₁.label ≠ a` (and `clearB = true → fr₁.label ≠ b`): block is identical in `q`!
          unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs
          cases hblk : F.blocks[fr₁.label]? with
          | none => rw [hblk] at hs; cases hs
          | some blk =>
              rw [hblk] at hs; dsimp only at hs
              have hlblLt : fr₁.label < F.blocks.size := (Array.getElem?_eq_some_iff.1 hblk).1
              have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₂.label]? = some blk := by
                rw [hl, buildMJ_blocks_other hf hla hnb, hblk]
              have hAgreeUse : ∀ x, (fr₁.label ≠ b → x ∉ blkB.params) → fr₁.env[x]? = fr₂.env[x]? := by
                intro x hx
                by_cases hlb : fr₁.label = b
                · rw [ite_eq_left hlb] at henv; exact henv x
                · rw [ite_eq_right hlb] at henv; exact henv x (hx hlb)
              have hEnvOff : EnvAgreeOff blkB.params fr₁.env fr₂.env := by
                by_cases hlb : fr₁.label = b
                · rw [ite_eq_left hlb] at henv; exact envAgree_to_off henv
                · rw [ite_eq_right hlb] at henv; exact henv
              by_cases hpos : fr₁.pos < blk.body.size
              · rw [dite_eq_left hpos] at hs
                have hpos2 : fr₂.pos < blk.body.size := hp ▸ hpos
                have hstEq : blk.body[fr₂.pos]'hpos2 = blk.body[fr₁.pos]'hpos := by simp [hp]
                have hstMem : blk.body[fr₁.pos] ∈ blk.body.toList := by simp
                have hstUses : ∀ x ∈ blk.body[fr₁.pos].uses, fr₁.label ≠ b → x ∉ blkB.params :=
                  fun x hx hne => (mjFacts_params_local hf hlblLt hne hblk).1 _ hstMem x hx
                have hstExec : ∀ {ρ₁' mem'} (s : Stmt),
                    blk.body[fr₁.pos] = s →
                    s.exec fr₁.env mem ctx = some (ρ₁', mem') →
                    ∃ ρ₂', s.exec fr₂.env mem ctx = some (ρ₂', mem') ∧
                      (if fr₁.label = b then EnvAgree ρ₁' ρ₂' else EnvAgreeOff blkB.params ρ₁' ρ₂') := by
                  intro ρ₁' mem' s hsEq hex
                  by_cases hlb : fr₁.label = b
                  · simp only [hlb, ↓reduceIte] at henv ⊢
                    exact stmt_exec_agree henv hex
                  · simp only [hlb, ↓reduceIte] at henv ⊢
                    exact stmt_exec_agreeOff henv (fun x hx => hstUses x (hsEq ▸ hx) hlb) hex
                cases hst : blk.body[fr₁.pos] with
                | call rs g as =>
                    rw [hst] at hs; dsimp only at hs
                    have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                      (evalArgs_congr fun x hx => hAgreeUse x (hstUses x (by rw [hst]; exact hx))).symm
                    cases hev : evalArgs fr₁.env as with
                    | none => simp [hev] at hs
                    | some vals =>
                        rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                        cases hent : enter p g vals with
                        | none => rw [hent] at hs; cases hs
                        | some callee =>
                            rw [hent] at hs; simp only [Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                            exact hOne (step_call hqfi' hblk2 hpos2 (hstEq.trans hst) (hevEq.trans hev) hent2)
                              ⟨rfl, rfl, .cons (.caller hcal) (.cons
                                (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) rfl
                                  (fun h => absurd h hla) hnb henv) hrest)⟩
                | assign x rhs =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hex2, henv'⟩ := hstExec _ hst hex
                        exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                          ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                            (fun h => absurd h hla) hnb henv')) hrest⟩
                | limb r1 r2 op =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hex2, henv'⟩ := hstExec _ hst hex
                        exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                          ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                            (fun h => absurd h hla) hnb henv')) hrest⟩
                | store w m' a' =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hex2, henv'⟩ := hstExec _ hst hex
                        exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                          ⟨rfl, rfl, .cons (.caller (MJCallerRel.same hfn₁ hfn₂ hl (by simp [hp]) hd
                            (fun h => absurd h hla) hnb henv')) hrest⟩
              · rw [dite_eq_right (fun h => absurd h hpos)] at hs
                have hpos2 : ¬fr₂.pos < blk.body.size := hp ▸ hpos
                have hEdgeNeB : ∀ e ∈ blk.term.edges, clearB = true → e.target ≠ b :=
                  fun e he hcb => (hf.hsole hcb).2.2 fr₁.label hlblLt hla blk hblk e he
                have hTermUse : ∀ x ∈ blk.term.uses, fr₁.env[x]? = fr₂.env[x]? :=
                  fun x hx => hAgreeUse x fun hne => (mjFacts_params_local hf hlblLt hne hblk).2.1 x hx
                have hEdgeUse : ∀ e ∈ blk.term.edges, ∀ x ∈ argsUses e.args, fr₁.env[x]? = fr₂.env[x]? := by
                  intro e he x hx
                  apply hAgreeUse x
                  intro hne
                  apply (mjFacts_params_local hf hlblLt hne hblk).2.2 x
                  exact List.mem_flatMap.2 ⟨e, he, hx⟩
                cases ht : blk.term with
                | jump e =>
                    rw [ht] at hs; dsimp only at hs
                    have heMem : e ∈ blk.term.edges := by simp [ht, Term.edges]
                    obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                      (hEdgeNeB e heMem) (by rw [hl]) hEnvOff
                      ((evalArgs_congr (hEdgeUse e heMem)).symm) hs
                    exact hOne (by rw [step_ge_jump hqfi' hblk2 hpos2 ht]; exact hte2) hrel'
                | br c w a' b' t f =>
                    rw [ht] at hs; dsimp only at hs
                    have haEq : a'.eval fr₂.env = a'.eval fr₁.env :=
                      (arg_eval_congr fun x hx => hTermUse x (by simp [ht, Term.uses, hx])).symm
                    have hbEq : b'.eval fr₂.env = b'.eval fr₁.env :=
                      (arg_eval_congr fun x hx => hTermUse x (by simp [ht, Term.uses, hx])).symm
                    cases ha' : a'.eval fr₁.env with
                    | none => simp [ha'] at hs
                    | some va =>
                        cases hb' : b'.eval fr₁.env with
                        | none => simp [ha', hb'] at hs
                        | some vb =>
                            rw [ha', hb'] at hs; dsimp only at hs
                            have heMem : (if c.holds w va vb then t else f) ∈ blk.term.edges := by
                              rw [ht]; split <;> simp [Term.edges]
                            obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                              (hEdgeNeB _ heMem) (by rw [hl]) hEnvOff
                              ((evalArgs_congr (hEdgeUse _ heMem)).symm) hs
                            exact hOne (by rw [step_ge_br hqfi' hblk2 hpos2 ht (haEq.trans ha') (hbEq.trans hb')]; exact hte2) hrel'
                | brOvf o x a' b' ok ovf =>
                    rw [ht] at hs; dsimp only at hs
                    have haEq : a'.eval fr₂.env = a'.eval fr₁.env :=
                      (arg_eval_congr fun x' hx => hTermUse x' (by simp [ht, Term.uses, hx])).symm
                    have hbEq : b'.eval fr₂.env = b'.eval fr₁.env :=
                      (arg_eval_congr fun x' hx => hTermUse x' (by simp [ht, Term.uses, hx])).symm
                    cases ha' : a'.eval fr₁.env with
                    | none => simp [ha'] at hs
                    | some va =>
                        cases hb' : b'.eval fr₁.env with
                        | none => simp [ha', hb'] at hs
                        | some vb =>
                            rw [ha', hb'] at hs; dsimp only at hs
                            have heMem : (if (o.eval va vb).2 then ovf else ok) ∈ blk.term.edges := by
                              rw [ht]; split <;> simp [Term.edges]
                            have hEnvOff' := envAgreeOff_insert hEnvOff x (o.eval va vb).1
                            have hevEq : evalArgs (fr₂.env.insert x (o.eval va vb).1)
                                (if (o.eval va vb).2 then ovf else ok).args =
                                evalArgs (fr₁.env.insert x (o.eval va vb).1)
                                (if (o.eval va vb).2 then ovf else ok).args := by
                              symm
                              apply evalArgs_congr
                              intro y hy
                              rw [env_insert_get, env_insert_get]
                              split
                              · rfl
                              · exact hEdgeUse _ heMem y hy
                            obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                              (hEdgeNeB _ heMem) (by rw [hl]) hEnvOff' hevEq hs
                            exact hOne (by rw [step_ge_brOvf hqfi' hblk2 hpos2 ht (haEq.trans ha') (hbEq.trans hb')]; exact hte2) hrel'
                | ret as =>
                    rw [ht] at hs; dsimp only at hs
                    have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                      (evalArgs_congr fun x hx => hTermUse x (by simp [ht, Term.uses, hx])).symm
                    cases hev : evalArgs fr₁.env as with
                    | none => simp [hev] at hs
                    | some vals =>
                        rw [hev] at hs; dsimp only at hs
                        cases hrest with
                        | nil => cases hs
                        | cons hc hr =>
                            rename_i c₁ c₂ r₁ r₂
                            dsimp only at hs
                            cases hbp : bindParams c₁.env c₁.dsts vals with
                            | none => simp [hbp] at hs
                            | some ρ' =>
                                rw [hbp] at hs; simp only [Step.next.injEq] at hs
                                obtain ⟨rfl, rfl⟩ := hs
                                obtain ⟨ρ₂', hbp2, hc'⟩ := mj_ret_caller hc hbp
                                exact hOne (step_ge_ret_caller hqfi' hblk2 hpos2 ht (hevEq.trans hev) hbp2)
                                  ⟨rfl, rfl, .cons (.caller hc') hr⟩
                | tail g as =>
                    rw [ht] at hs; dsimp only at hs
                    have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                      (evalArgs_congr fun x hx => hTermUse x (by simp [ht, Term.uses, hx])).symm
                    cases hev : evalArgs fr₁.env as with
                    | none => simp [hev] at hs
                    | some vals =>
                        rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                        cases hent : enter p g vals with
                        | none => rw [hent] at hs; cases hs
                        | some callee =>
                            rw [hent] at hs; simp only [Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                            exact hOne (step_ge_tail hqfi' hblk2 hpos2 ht (hevEq.trans hev) hent2)
                              ⟨rfl, rfl, .cons (.caller hcal) hrest⟩
                | fail _ => rw [ht] at hs; cases hs
                | trap => rw [ht] at hs; cases hs
    | mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp hd henv =>
        obtain ⟨hbEq, htEq⟩ := hf.hbodyEq hcb
        have hunusedB := (hf.hsole hcb).2.1 b hf.hbLt blkB hf.hb
        have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
        have hqfi' : q.funcs[fr₂.fn]? = some (buildMergedJumpFunc F a b clearB) := hfn₂ ▸ hqfi
        have hblk1 : F.blocks[fr₁.label]? = some blkB := hl₁ ▸ hf.hb
        have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₂.label]? =
            some (mergedBlk blkA hf.bodyB' hf.termB') := by
          rw [hl₂]; exact buildMJ_blocks_a hf
        unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs; rw [hblk1] at hs; dsimp only at hs
        by_cases hpos : fr₁.pos < blkB.body.size
        · rw [dite_eq_left hpos] at hs
          have hpos2 : fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
            simp only [mergedBlk, Array.size_append, hbEq, List.size_toArray, Array.length_toList, hp]; omega
          have hstEq : (mergedBlk blkA hf.bodyB' hf.termB').body[fr₂.pos]'hpos2 = blkB.body[fr₁.pos]'hpos := by
            simp only [mergedBlk, hbEq, Array.toArray_toList]
            have hge : blkA.body.size ≤ fr₂.pos := by omega
            rw [Array.getElem_append_right hge]
            congr 1; omega
          have hstMem : blkB.body[fr₁.pos] ∈ blkB.body.toList := by simp
          have hstUses : ∀ x ∈ blkB.body[fr₁.pos].uses, x ∉ blkB.params :=
            fun x hx => hunusedB.1 _ hstMem x hx
          cases hst : blkB.body[fr₁.pos] with
          | call rs g as =>
              rw [hst] at hs; dsimp only at hs
              have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                (evalArgs_congr fun x hx => henv x (hstUses x (by simp [hst, Stmt.uses, hx]))).symm
              cases hev : evalArgs fr₁.env as with
              | none => simp [hev] at hs
              | some vals =>
                  rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                  cases hent : enter p g vals with
                  | none => rw [hent] at hs; cases hs
                  | some callee =>
                      rw [hent] at hs; simp only [Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                      exact hOne (step_call hqfi' hblk2 hpos2 (hstEq.trans hst) (hevEq.trans hev) hent2)
                        ⟨rfl, rfl, .cons (.caller hcal) (.cons
                          (MJCallerRel.mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) rfl henv) hrest)⟩
          | assign x rhs =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  obtain ⟨ρ₂', hex2, hag'⟩ := stmt_exec_agreeOff henv (by rw [← hst]; exact hstUses) hex
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                    ⟨rfl, rfl, .cons (.caller
                      (MJCallerRel.mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) hd hag')) hrest⟩
          | limb r1 r2 op =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  obtain ⟨ρ₂', hex2, hag'⟩ := stmt_exec_agreeOff henv (by rw [← hst]; exact hstUses) hex
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                    ⟨rfl, rfl, .cons (.caller
                      (MJCallerRel.mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) hd hag')) hrest⟩
          | store w m' a' =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  obtain ⟨ρ₂', hex2, hag'⟩ := stmt_exec_agreeOff henv (by rw [← hst]; exact hstUses) hex
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex2)
                    ⟨rfl, rfl, .cons (.caller
                      (MJCallerRel.mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) hd hag')) hrest⟩
        · rw [dite_eq_right (fun h => absurd h hpos)] at hs
          have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
            simp only [mergedBlk, Array.size_append, hbEq, List.size_toArray, Array.length_toList, hp]; omega
          cases ht : blkB.term with
          | jump e =>
              rw [ht] at hs; dsimp only at hs
              have heMem : e ∈ blkB.term.edges := by simp [ht, Term.edges]
              have ht2 : (mergedBlk blkA hf.bodyB' hf.termB').term = .jump e := by simp [mergedBlk, htEq, ht]
              have hevEq : evalArgs fr₂.env e.args = evalArgs fr₁.env e.args :=
                (evalArgs_congr fun x hx => henv x (hunusedB.2.2 x (by simp [ht, Term.edgeUses, Term.edges, hx]))).symm
              obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                (fun _ => mjFacts_ne_b_of_edge hf heMem)
                (by rw [hl₁, hl₂]; exact hf.hedgesB e heMem)
                henv hevEq hs
              exact hOne (by rw [step_ge_jump hqfi' hblk2 hpos2 ht2]; exact hte2) hrel'
          | br c w a' b' t f =>
              rw [ht] at hs; dsimp only at hs
              have haEq : a'.eval fr₂.env = a'.eval fr₁.env :=
                (arg_eval_congr fun x hx => henv x (hunusedB.2.1 x (by simp [ht, Term.uses, hx]))).symm
              have hbEq' : b'.eval fr₂.env = b'.eval fr₁.env :=
                (arg_eval_congr fun x hx => henv x (hunusedB.2.1 x (by simp [ht, Term.uses, hx]))).symm
              cases ha' : a'.eval fr₁.env with
              | none => simp [ha'] at hs
              | some va =>
                  cases hb' : b'.eval fr₁.env with
                  | none => simp [ha', hb'] at hs
                  | some vb =>
                      rw [ha', hb'] at hs; dsimp only at hs
                      have heMem : (if c.holds w va vb then t else f) ∈ blkB.term.edges := by
                        rw [ht]; split <;> simp [Term.edges]
                      have ht2 : (mergedBlk blkA hf.bodyB' hf.termB').term = .br c w a' b' t f := by
                        simp [mergedBlk, htEq, ht]
                      have hevEq : evalArgs fr₂.env (if c.holds w va vb then t else f).args =
                          evalArgs fr₁.env (if c.holds w va vb then t else f).args :=
                        (evalArgs_congr fun x hx => henv x (hunusedB.2.2 x (by
                          simp only [Term.edgeUses, List.mem_flatMap]
                          exact ⟨_, heMem, hx⟩))).symm
                      obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                        (fun _ => mjFacts_ne_b_of_edge hf heMem)
                        (by rw [hl₁, hl₂]; exact hf.hedgesB _ heMem)
                        henv hevEq hs
                      exact hOne (by rw [step_ge_br hqfi' hblk2 hpos2 ht2 (haEq.trans ha') (hbEq'.trans hb')]; exact hte2) hrel'
          | brOvf o x a' b' ok ovf =>
              rw [ht] at hs; dsimp only at hs
              have haEq : a'.eval fr₂.env = a'.eval fr₁.env :=
                (arg_eval_congr fun x' hx => henv x' (hunusedB.2.1 x' (by simp [ht, Term.uses, hx]))).symm
              have hbEq' : b'.eval fr₂.env = b'.eval fr₁.env :=
                (arg_eval_congr fun x' hx => henv x' (hunusedB.2.1 x' (by simp [ht, Term.uses, hx]))).symm
              cases ha' : a'.eval fr₁.env with
              | none => simp [ha'] at hs
              | some va =>
                  cases hb' : b'.eval fr₁.env with
                  | none => simp [ha', hb'] at hs
                  | some vb =>
                      rw [ha', hb'] at hs; dsimp only at hs
                      have heMem : (if (o.eval va vb).2 then ovf else ok) ∈ blkB.term.edges := by
                        rw [ht]; split <;> simp [Term.edges]
                      have ht2 : (mergedBlk blkA hf.bodyB' hf.termB').term = .brOvf o x a' b' ok ovf := by
                        simp [mergedBlk, htEq, ht]
                      have henv' := envAgreeOff_insert henv x (o.eval va vb).1
                      have hevEq : evalArgs (fr₂.env.insert x (o.eval va vb).1) (if (o.eval va vb).2 then ovf else ok).args =
                          evalArgs (fr₁.env.insert x (o.eval va vb).1) (if (o.eval va vb).2 then ovf else ok).args :=
                        (evalArgs_congr fun y hy => henv' y (hunusedB.2.2 y (by
                          simp only [Term.edgeUses, List.mem_flatMap]
                          exact ⟨_, heMem, hy⟩))).symm
                      obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest rfl
                        (fun _ => mjFacts_ne_b_of_edge hf heMem)
                        (by rw [hl₁, hl₂]; exact hf.hedgesB _ heMem)
                        henv' hevEq hs
                      exact hOne (by rw [step_ge_brOvf hqfi' hblk2 hpos2 ht2 (haEq.trans ha') (hbEq'.trans hb')]; exact hte2) hrel'
          | ret as =>
              rw [ht] at hs; dsimp only at hs
              have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                (evalArgs_congr fun x hx => henv x (hunusedB.2.1 x (by simp [ht, Term.uses, hx]))).symm
              cases hev : evalArgs fr₁.env as with
              | none => simp [hev] at hs
              | some vals =>
                  rw [hev] at hs; dsimp only at hs
                  cases hrest with
                  | nil => cases hs
                  | cons hc hr =>
                      rename_i c₁ c₂ r₁ r₂
                      dsimp only at hs
                      cases hbp : bindParams c₁.env c₁.dsts vals with
                      | none => simp [hbp] at hs
                      | some ρ' =>
                          rw [hbp] at hs; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          obtain ⟨ρ₂', hbp2, hc'⟩ := mj_ret_caller hc hbp
                          exact hOne (step_ge_ret_caller hqfi' hblk2 hpos2 (by simp [mergedBlk, htEq, ht])
                            (hevEq.trans hev) hbp2) ⟨rfl, rfl, .cons (.caller hc') hr⟩
          | tail g as =>
              rw [ht] at hs; dsimp only at hs
              have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
                (evalArgs_congr fun x hx => henv x (hunusedB.2.1 x (by simp [ht, Term.uses, hx]))).symm
              cases hev : evalArgs fr₁.env as with
              | none => simp [hev] at hs
              | some vals =>
                  rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                  cases hent : enter p g vals with
                  | none => rw [hent] at hs; cases hs
                  | some callee =>
                      rw [hent] at hs; simp only [Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                      exact hOne (step_ge_tail hqfi' hblk2 hpos2 (by simp [mergedBlk, htEq, ht])
                        (hevEq.trans hev) hent2) ⟨rfl, rfl, .cons (.caller hcal) hrest⟩
          | fail _ => rw [ht] at hs; cases hs
          | trap => rw [ht] at hs; cases hs
  | mergedSub hcb hfn₁ hfn₂ hl₁ hl₂ hp hd henv =>
      obtain ⟨hlen, _, _, hsb, hst⟩ := hf.hsub hcb
      have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
      have hqfi' : q.funcs[fr₂.fn]? = some (buildMergedJumpFunc F a b clearB) := hfn₂ ▸ hqfi
      have hblk1 : F.blocks[fr₁.label]? = some blkB := hl₁ ▸ hf.hb
      have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₂.label]? =
          some (mergedBlk blkA hf.bodyB' hf.termB') := by
        rw [hl₂]; exact buildMJ_blocks_a hf
      have hblen := mjFacts_bodyB'_length hf
      unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs; rw [hblk1] at hs; dsimp only at hs
      by_cases hpos : fr₁.pos < blkB.body.size
      · rw [dite_eq_left hpos] at hs
        have hpos2 : fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
          simp only [mergedBlk, Array.size_append, List.size_toArray, hblen, hp]; omega
        have hi1 : fr₁.pos < blkB.body.toList.length := by simpa using hpos
        have hi2 : fr₁.pos < hf.bodyB'.length := by omega
        have hsubSt := mjSubstStmts?_getElem hsb fr₁.pos hi1 hi2
        obtain ⟨w, m, a', m', a'', hst1, hst2, hmEq, haEq⟩ :=
          mjSubstStoreStmt?_exec (ctx := ctx) hlen.symm henv hsubSt
        have hst1' : blkB.body[fr₁.pos]'hpos = .store w m a' := by
          simpa using hst1
        have hst2' : (mergedBlk blkA hf.bodyB' hf.termB').body[fr₂.pos]'hpos2 = .store w m' a'' := by
          simp only [mergedBlk]
          have hge : blkA.body.size ≤ fr₂.pos := by omega
          rw [Array.getElem_append_right hge]
          have hidx : fr₂.pos - blkA.body.size = fr₁.pos := by omega
          simpa [hidx] using hst2
        rw [hst1'] at hs; dsimp only at hs
        cases hex : (Stmt.store w m a').exec fr₁.env mem ctx with
        | none => rw [hex] at hs; cases hs
        | some pair =>
            rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
            simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
            obtain ⟨va, hva, vv, hvv, hwr⟩ := hex
            cases hmem : mem.write? w va vv with
            | error _ => rw [hmem] at hwr; cases hwr
            | ok mem' =>
                rw [hmem] at hwr; simp only [Option.some.injEq] at hwr; subst hwr
                have hex2 : (Stmt.store w m' a'').exec fr₂.env mem ctx = some (fr₂.env, mem') := by
                  simp only [Stmt.exec, Option.bind_eq_bind, hmEq, hva, haEq, hvv, Option.bind_some, hmem]
                exact hOne (step_stmt hqfi' hblk2 hpos2 hst2' rfl hex2)
                  ⟨rfl, rfl, .cons (MJFrameRel.mergedSub hcb hfn₁ hfn₂ hl₁ hl₂
                    (by simp [hp, Nat.add_assoc]) hd henv) hrest⟩
      · rw [dite_eq_right (fun h => absurd h hpos)] at hs
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
          simp only [mergedBlk, Array.size_append, List.size_toArray, hblen, hp]; omega
        cases ht : blkB.term with
        | jump e =>
            rw [ht] at hs hst; dsimp only at hs
            simp only [mjSubstTerm?, Option.some.injEq] at hst
            have heMem : e ∈ blkB.term.edges := by simp [ht, Term.edges]
            have ht2 : (mergedBlk blkA hf.bodyB' hf.termB').term = .jump (mjSubstEdge (blkB.params.zip hf.jArgs) e) := by
              simp [mergedBlk, ← hst]
            obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf (e₁ := e) (e₂ := mjSubstEdge (blkB.params.zip hf.jArgs) e)
              hfn₁ hfn₂ hd hrest rfl
              (fun _ => mjFacts_ne_b_of_edge hf heMem)
              (by rw [hl₁, hl₂]; exact hf.hedgesB e heMem)
              henv.1 (evalArgs_subst hlen.symm henv e.args) hs
            exact hOne (by rw [step_ge_jump hqfi' hblk2 hpos2 ht2]; exact hte2) hrel'
        | br c w a' b' t f =>
            rw [ht] at hs hst; dsimp only at hs
            simp only [mjSubstTerm?, Option.some.injEq] at hst
            have haEq := mjSubstArg_eval hlen.symm henv a'
            have hbEq := mjSubstArg_eval hlen.symm henv b'
            cases ha' : a'.eval fr₁.env with
            | none => simp [ha'] at hs
            | some va =>
                cases hb' : b'.eval fr₁.env with
                | none => simp [ha', hb'] at hs
                | some vb =>
                    rw [ha', hb'] at hs; dsimp only at hs
                    have heMem : (if c.holds w va vb then t else f) ∈ blkB.term.edges := by
                      rw [ht]; split <;> simp [Term.edges]
                    have ht2 : (mergedBlk blkA hf.bodyB' hf.termB').term =
                        .br c w (mjSubstArg (blkB.params.zip hf.jArgs) a')
                                (mjSubstArg (blkB.params.zip hf.jArgs) b')
                                (mjSubstEdge (blkB.params.zip hf.jArgs) t)
                                (mjSubstEdge (blkB.params.zip hf.jArgs) f) := by
                      simp [mergedBlk, ← hst]
                    have he2Eq : (if c.holds w va vb then mjSubstEdge (blkB.params.zip hf.jArgs) t
                                  else mjSubstEdge (blkB.params.zip hf.jArgs) f) =
                                 mjSubstEdge (blkB.params.zip hf.jArgs) (if c.holds w va vb then t else f) := by
                      split <;> rfl
                    obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf
                      (e₂ := if c.holds w va vb then mjSubstEdge (blkB.params.zip hf.jArgs) t
                             else mjSubstEdge (blkB.params.zip hf.jArgs) f)
                      hfn₁ hfn₂ hd hrest
                      (by rw [he2Eq]; rfl)
                      (fun _ => mjFacts_ne_b_of_edge hf heMem)
                      (by rw [hl₁, hl₂]; exact hf.hedgesB _ heMem)
                      henv.1 (by rw [he2Eq]; exact evalArgs_subst hlen.symm henv _) hs
                    exact hOne (by rw [step_ge_br hqfi' hblk2 hpos2 ht2 (haEq.trans ha') (hbEq.trans hb')]; exact hte2) hrel'
        | brOvf _ _ _ _ _ _ => rw [ht] at hst; cases hst
        | ret as =>
            rw [ht] at hs hst; dsimp only at hs
            simp only [mjSubstTerm?, Option.some.injEq] at hst
            have hevEq := evalArgs_subst hlen.symm henv as
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; dsimp only at hs
                cases hrest with
                | nil => cases hs
                | cons hc hr =>
                    rename_i c₁ c₂ r₁ r₂
                    dsimp only at hs
                    cases hbp : bindParams c₁.env c₁.dsts vals with
                    | none => simp [hbp] at hs
                    | some ρ' =>
                        rw [hbp] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hbp2, hc'⟩ := mj_ret_caller hc hbp
                        exact hOne (step_ge_ret_caller hqfi' hblk2 hpos2
                          (by simp [mergedBlk, ← hst]) (hevEq.trans hev) hbp2)
                          ⟨rfl, rfl, .cons (.caller hc') hr⟩
        | tail g as =>
            rw [ht] at hs hst; dsimp only at hs
            simp only [mjSubstTerm?, Option.some.injEq] at hst
            have hevEq := evalArgs_subst hlen.symm henv as
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                cases hent : enter p g vals with
                | none => rw [hent] at hs; cases hs
                | some callee =>
                    rw [hent] at hs; simp only [Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hent2, hcal⟩ := mj_enter_rel hpfi hf hq hent
                    exact hOne (step_ge_tail hqfi' hblk2 hpos2
                      (by simp [mergedBlk, ← hst]) (hevEq.trans hev) hent2)
                      ⟨rfl, rfl, .cons (.caller hcal) hrest⟩
        | fail _ => rw [ht] at hs; cases hs
        | trap => rw [ht] at hs; cases hs

/-! ## Step inversion and `final` simulation -/

private theorem mj_done_inv {p : Program} {mem m : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {vs : List Word}
    (hs : step p { mem, ctx, stack := fr :: rest } = .done vs m) :
    ∃ F B as, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .ret as ∧ evalArgs fr.env as = some vs ∧
      rest = [] ∧ m = mem := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => rw [hpf] at hs; cases hs
  | some F =>
      rw [hpf] at hs; dsimp only at hs
      cases hblk : F.blocks[fr.label]? with
      | none => rw [hblk] at hs; cases hs
      | some B =>
          rw [hblk] at hs; dsimp only at hs
          by_cases hpos : fr.pos < B.body.size
          · rw [dite_eq_left hpos] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dite_eq_right (fun h => absurd h hpos)] at hs
            cases ht : B.term with
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil => simp only [Step.done.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs; exact ⟨F, B, as, rfl, hblk, hpos, ht, hev, rfl, rfl⟩
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | jump _ => rw [ht] at hs; exact absurd hs takeEdge_ne_done
            | br _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_done
            | brOvf _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_done
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ => rw [ht] at hs; cases hs
            | trap => rw [ht] at hs; cases hs

private theorem mj_fail_inv {p : Program} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {fl : Sem.Resource}
    (hs : step p { mem, ctx, stack := fr :: rest } = .fail fl) :
    ∃ F B, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .fail fl := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => rw [hpf] at hs; cases hs
  | some F =>
      rw [hpf] at hs; dsimp only at hs
      cases hblk : F.blocks[fr.label]? with
      | none => rw [hblk] at hs; cases hs
      | some B =>
          rw [hblk] at hs; dsimp only at hs
          by_cases hpos : fr.pos < B.body.size
          · rw [dite_eq_left hpos] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dite_eq_right (fun h => absurd h hpos)] at hs
            cases ht : B.term with
            | fail fl' => rw [ht] at hs; simp only [Step.fail.injEq] at hs; subst hs; exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump _ => rw [ht] at hs; exact absurd hs takeEdge_ne_fail
            | br _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_fail
            | brOvf _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_fail
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | trap => rw [ht] at hs; cases hs

private theorem mj_trap_inv {p : Program} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame}
    (hs : step p { mem, ctx, stack := fr :: rest } = .trap) :
    ∃ F B, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
      ¬fr.pos < B.body.size ∧ B.term = .trap := by
  unfold step at hs; dsimp only at hs
  cases hpf : p.funcs[fr.fn]? with
  | none => rw [hpf] at hs; cases hs
  | some F =>
      rw [hpf] at hs; dsimp only at hs
      cases hblk : F.blocks[fr.label]? with
      | none => rw [hblk] at hs; cases hs
      | some B =>
          rw [hblk] at hs; dsimp only at hs
          by_cases hpos : fr.pos < B.body.size
          · rw [dite_eq_left hpos] at hs
            cases hst : B.body[fr.pos] with
            | call _ g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a' => rw [hst] at hs; dsimp only at hs; cases hex : (Stmt.store w m' a').exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dite_eq_right (fun h => absurd h hpos)] at hs
            cases ht : B.term with
            | trap => exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump _ => rw [ht] at hs; exact absurd hs takeEdge_ne_trap
            | br _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_trap
            | brOvf _ _ a' b' _ _ => rw [ht] at hs; dsimp only at hs; cases ha' : a'.eval fr.env <;> cases hb' : b'.eval fr.env <;> simp [ha', hb'] at hs; exact absurd hs takeEdge_ne_trap
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r => dsimp only at hs; cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals => rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs; cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ => rw [ht] at hs; cases hs

private theorem mj_step_final {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) })
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {r : Sem.Result (List Word × X86.Memory)}
    (hfr : MJFrameRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB fr₁ fr₂)
    (hrest : MJRestRel fi a b blkB.params blkA.body.size clearB rest₁ rest₂)
    (hfin : Sem.Final (semStep p { mem, ctx, stack := fr₁ :: rest₁ }) r)
    (hns : r ≠ .stuck) :
    Sem.Final (semStep q { mem, ctx, stack := fr₂ :: rest₂ }) r := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildMergedJumpFunc F a b clearB) := by
    rw [hq]; simp [hfiLt]
  have hblen := mjFacts_bodyB'_length hf
  have hFinalOfStep :
      (∀ vs m, step p { mem, ctx, stack := fr₁ :: rest₁ } = .done vs m → step q { mem, ctx, stack := fr₂ :: rest₂ } = .done vs m) →
      (∀ fl, step p { mem, ctx, stack := fr₁ :: rest₁ } = .fail fl → step q { mem, ctx, stack := fr₂ :: rest₂ } = .fail fl) →
      (step p { mem, ctx, stack := fr₁ :: rest₁ } = .trap → step q { mem, ctx, stack := fr₂ :: rest₂ } = .trap) →
      Sem.Final (semStep q { mem, ctx, stack := fr₂ :: rest₂ }) r := by
    intro hD hF hT
    cases hst : step p { mem, ctx, stack := fr₁ :: rest₁ } with
    | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
    | stuck =>
        have : semStep p { mem, ctx, stack := fr₁ :: rest₁ } = .stuck := by simp [semStep, Step.toSem, hst]
        rw [this] at hfin; cases hfin; exact absurd rfl hns
    | done vs m => rw [semStep_done.2 hst] at hfin; cases hfin; rw [semStep_done.2 (hD vs m hst)]; exact .done
    | fail fl => rw [semStep_fail.2 hst] at hfin; cases hfin; rw [semStep_fail.2 (hF fl hst)]; exact .fail
    | trap => rw [semStep_trap.2 hst] at hfin; cases hfin; rw [semStep_trap.2 (hT hst)]; exact .trap
  apply hFinalOfStep
  · intro vs m hs
    obtain ⟨G, B, as, hpg, hblk, hpos, ht, hev, hrestNil, rfl⟩ := mj_done_inv hs
    subst hrestNil; cases hrest
    cases hfr with
    | caller hcal =>
      cases hcal with
      | other hne =>
          have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
          exact step_ge_ret_done (hqg.trans hpg) hblk hpos ht hev
      | same hfn₁ hfn₂ hl hp _ _ hnb henv =>
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          by_cases hla : fr₁.label = a
          · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
            rw [hB, hf.htermA] at ht; cases ht
          · have hlblLt : fr₁.label < F.blocks.size := (Array.getElem?_eq_some_iff.1 hblk).1
            have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as := by
              symm; apply evalArgs_congr
              intro x hx
              by_cases hlb : fr₁.label = b
              · rw [ite_eq_left hlb] at henv; exact henv x
              · rw [ite_eq_right hlb] at henv
                exact henv x ((mjFacts_params_local hf hlblLt hlb hblk).2.1 x (by simp [ht, Term.uses, hx]))
            exact step_ge_ret_done (hfn₂ ▸ hqfi) (by rw [hl, buildMJ_blocks_other hf hla hnb, hblk])
              (hp ▸ hpos) ht (hevEq.trans hev)
      | mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp _ henv =>
          obtain ⟨hbEq, htEq⟩ := hf.hbodyEq hcb
          have hunusedB := (hf.hsole hcb).2.1 b hf.hbLt blkB hf.hb
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
          have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
            simp only [mergedBlk, Array.size_append, hbEq, List.size_toArray, Array.length_toList, hp]; omega
          have hevEq : evalArgs fr₂.env as = evalArgs fr₁.env as :=
            (evalArgs_congr fun x hx => henv x (hunusedB.2.1 x (by simp [ht, Term.uses, hx]))).symm
          exact step_ge_ret_done (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
            (by simp [mergedBlk, htEq, ht]) (hevEq.trans hev)
    | mergedSub hcb hfn₁ hfn₂ hl₁ hl₂ hp _ henv =>
        obtain ⟨hlen, _, _, _, hst⟩ := hf.hsub hcb
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
          simp only [mergedBlk, Array.size_append, List.size_toArray, hblen, hp]; omega
        rw [ht] at hst; simp only [mjSubstTerm?, Option.some.injEq] at hst
        exact step_ge_ret_done (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
          (by simp [mergedBlk, ← hst]) ((evalArgs_subst hlen.symm henv as).trans hev)
  · intro fl hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := mj_fail_inv hs
    cases hfr with
    | caller hcal =>
      cases hcal with
      | other hne =>
          have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
          exact step_ge_fail (hqg.trans hpg) hblk hpos ht
      | same hfn₁ hfn₂ hl hp _ _ hnb _ =>
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          by_cases hla : fr₁.label = a
          · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
            rw [hB, hf.htermA] at ht; cases ht
          · exact step_ge_fail (hfn₂ ▸ hqfi) (by rw [hl, buildMJ_blocks_other hf hla hnb, hblk]) (hp ▸ hpos) ht
      | mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
          obtain ⟨hbEq, htEq⟩ := hf.hbodyEq hcb
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
          have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
            simp only [mergedBlk, Array.size_append, hbEq, List.size_toArray, Array.length_toList, hp]; omega
          exact step_ge_fail (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
            (by simp [mergedBlk, htEq, ht])
    | mergedSub hcb hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
        obtain ⟨_, _, _, _, hst⟩ := hf.hsub hcb
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
          simp only [mergedBlk, Array.size_append, List.size_toArray, hblen, hp]; omega
        rw [ht] at hst; simp only [mjSubstTerm?, Option.some.injEq] at hst
        exact step_ge_fail (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
          (by simp [mergedBlk, ← hst])
  · intro hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := mj_trap_inv hs
    cases hfr with
    | caller hcal =>
      cases hcal with
      | other hne =>
          have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
          exact step_ge_trap (hqg.trans hpg) hblk hpos ht
      | same hfn₁ hfn₂ hl hp _ _ hnb _ =>
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          by_cases hla : fr₁.label = a
          · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
            rw [hB, hf.htermA] at ht; cases ht
          · exact step_ge_trap (hfn₂ ▸ hqfi) (by rw [hl, buildMJ_blocks_other hf hla hnb, hblk]) (hp ▸ hpos) ht
      | mergedSole hcb hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
          obtain ⟨hbEq, htEq⟩ := hf.hbodyEq hcb
          have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
          have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
          have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
            simp only [mergedBlk, Array.size_append, hbEq, List.size_toArray, Array.length_toList, hp]; omega
          exact step_ge_trap (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
            (by simp [mergedBlk, htEq, ht])
    | mergedSub hcb hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
        obtain ⟨_, _, _, _, hst⟩ := hf.hsub hcb
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA hf.bodyB' hf.termB').body.size := by
          simp only [mergedBlk, Array.size_append, List.size_toArray, hblen, hp]; omega
        rw [ht] at hst; simp only [mjSubstTerm?, Option.some.injEq] at hst
        exact step_ge_trap (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2
          (by simp [mergedBlk, ← hst])

/-! ## Main `Sem.Forward` and `Sem.Sim` theorems -/

private theorem mergeJumpSite_forward {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }) :
    Sem.Forward (semStep p) (semStep q) Eq
      (MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB) := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₁' s₂ tick hrel hsem
    have hs := semStep_next.1 hsem
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hst⟩
    cases hst with
    | nil => simp [step] at hs
    | cons hfr hrest =>
        obtain ⟨c, s₂', hstar, hle, hrel'⟩ := mj_step_next hpfi hf hq hfr hrest hs
        exact .inl ⟨c, s₂', hstar, hle, hrel'⟩
  · intro s₁ s₂ r hrel hfin hns
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hst⟩
    cases hst with
    | nil =>
        have : semStep p { mem := mem₁, ctx := ctx₁, stack := [] } = .stuck := by
          simp [semStep, step, Step.toSem]
        rw [this] at hfin; cases hfin; exact absurd rfl hns
    | cons hfr hrest =>
        have hfin2 := mj_step_final hpfi hf hq hfr hrest hfin hns
        exact .inl ⟨0, _, r, Sem.Star.refl _, hfin2, Sem.Result.Refines.refl (fun _ => rfl)⟩

/-- **Single-site forward jump-block coalescing simulation**:
`mergeJumpSite p fi a b = some q` simulates `p` with exact value/memory equality
and identity clock map `id`. -/
theorem mergeJumpSite_sim {p q : Program} {fi : FunId} {a b : Label}
    (hmj : mergeJumpSite p fi a b = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  unfold mergeJumpSite at hmj
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at hmj; cases hmj
  | some F =>
      rw [hpfi] at hmj; dsimp only at hmj
      cases hmode : mergeJumpMode F a b with
      | none => rw [hmode] at hmj; cases hmj
      | some clearB =>
          rw [hmode] at hmj; cases hmj
          obtain ⟨blkA, blkB, ⟨hf⟩⟩ := mjFacts_of_mode hmode
          have hfwd := mergeJumpSite_forward hpfi hf rfl
          cases hinit1 : Lir.State.initial p args mem ctx with
          | none =>
              have hinit2 : Lir.State.initial
                  { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }
                  args mem ctx = none := by
                unfold Lir.State.initial at hinit1 ⊢
                cases he1 : enter p p.main args with
                | some fr₁ => simp [he1] at hinit1
                | none =>
                    have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
                    have he2 : enter
                        { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }
                        p.main args = none := by
                      unfold enter at he1 ⊢
                      by_cases hm : p.main = fi
                      · subst hm
                        have hget : (p.funcs.set! p.main (buildMergedJumpFunc F a b clearB))[p.main]? =
                            some (buildMergedJumpFunc F a b clearB) := by simp [hfiLt]
                        rw [hpfi] at he1; rw [hget]
                        simpa [buildMJ_params] using he1
                      · have hget : (p.funcs.set! fi (buildMergedJumpFunc F a b clearB))[p.main]? =
                            p.funcs[p.main]? := by simp [Ne.symm hm]
                        rw [hget]; exact he1
                    rw [he2]; rfl
              refine ⟨fun k _ => ⟨0, by simp [eval, hinit1]; exact .stuck⟩,
                fun k hk => by simp [eval, hinit1] at hk⟩
          | some s₁ =>
              simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq] at hinit1
              obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
              obtain ⟨hent₂, hfrRel⟩ := mj_enter_rel hpfi hf rfl hent₁
              have hinit2 : Lir.State.initial
                  { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }
                  args mem ctx = some { mem := mem, ctx := ctx, stack := [fr₁] } := by
                unfold Lir.State.initial; rw [hent₂]; rfl
              have hrel0 : MJStateRel fi a b blkB.params (blkB.params.zip hf.jArgs) blkA.body.size clearB
                  { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] } :=
                ⟨rfl, rfl, .cons (.caller hfrRel) .nil⟩
              exact hfwd.sim hrel0
                (runs_eval (by unfold Lir.State.initial; rw [hent₁]; rfl))
                (runs_eval hinit2)

theorem mergeJumpSiteChecked_wellFormed {p : Program} {fi : FunId} {a b : Label}
    (hwf : p.wellFormed = true) : (mergeJumpSiteChecked p fi a b).1.wellFormed = true := by
  unfold mergeJumpSiteChecked
  cases h : mergeJumpSite p fi a b with
  | none => exact hwf
  | some q =>
      dsimp only
      by_cases hq : q.wellFormed = true
      · simp [hwf, hq]
      · simp [hwf, hq]

theorem mergeJumpSiteChecked_sim {p : Program} {fi : FunId} {a b : Label}
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpSiteChecked p fi a b).1 k args mem ctx) := by
  unfold mergeJumpSiteChecked
  cases h : mergeJumpSite p fi a b with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some q =>
      dsimp only
      split
      · exact mergeJumpSite_sim h args mem ctx
      · exact Sem.Sim.refl (fun _ => rfl) _

/-! ## Soundness of block relabeling (`relabelSite`) -/

private structure PermFacts (n : Nat) (perm : Array Label) where
  hnPos : 0 < n
  hsize : perm.size = n
  hzero : perm[0]? = some 0
  hfwd : ∀ i, i < n → ∃ p, perm[i]? = some p ∧ p < n ∧ (buildPermInv n perm)[p]? = some i
  hbwd : ∀ j, j < n → ∃ i, (buildPermInv n perm)[j]? = some i ∧ i < n ∧ perm[i]? = some j

private theorem permFacts_of_valid {n : Nat} {perm : Array Label}
    (hv : isValidBlockPerm n perm = true) : PermFacts n perm := by
  unfold isValidBlockPerm at hv
  dsimp only at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hv
  obtain ⟨⟨⟨hnPos, hsize⟩, hzero⟩, hfwd, hbwd⟩ := hv
  refine ⟨hnPos, hsize, hzero, ?_, ?_⟩
  · intro i hi
    have h := hfwd i (List.mem_range.2 hi)
    cases hp : perm[i]? with
    | none => simp [hp] at h
    | some p =>
        simp only [hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨p, rfl, h.1, h.2⟩
  · intro j hj
    have h := hbwd j (List.mem_range.2 hj)
    cases hi : (buildPermInv n perm)[j]? with
    | none => simp [hi] at h
    | some i =>
        simp only [hi, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨i, rfl, h.1, h.2⟩

private theorem buildRelabel_blocks_at {F : Func} {perm : Array Label}
    (hp : PermFacts F.blocks.size perm) {i p : Label}
    (hi : i < F.blocks.size) (hpi : perm[i]? = some p) :
    (buildRelabelFunc F perm).blocks[p]? = (F.blocks[i]?).map (relabelBlock perm) := by
  obtain ⟨p', hp', hpLt, hinv⟩ := hp.hfwd i hi
  have hpp : p' = p := Option.some.inj (hp'.symm.trans hpi)
  subst hpp
  unfold buildRelabelFunc
  dsimp only
  have hrng : (List.range F.blocks.size).toArray[p']? = some p' := by
    rw [Array.getElem?_eq_getElem (by simp [hpLt])]
    simp
  rw [Array.getElem?_map, hrng]
  simp [hinv, Array.getElem?_eq_getElem hi]

private theorem buildRelabel_params (F : Func) (perm : Array Label) :
    (buildRelabelFunc F perm).params = F.params := rfl

private theorem relabelEdge_target {n : Nat} {perm : Array Label}
    (hp : PermFacts n perm) {e : Edge} {p : Label}
    (hi : e.target < n) (hpi : perm[e.target]? = some p) :
    (relabelEdge perm e).target = p := by
  unfold relabelEdge Array.getD
  have hlt : e.target < perm.size := by rw [hp.hsize]; exact hi
  rw [dite_eq_left hlt]
  have heq : perm[e.target]? = some perm[e.target] := Array.getElem?_eq_getElem hlt
  exact Option.some.inj (heq.symm.trans hpi)

private theorem relabelEdge_args (perm : Array Label) (e : Edge) :
    (relabelEdge perm e).args = e.args := rfl

private def RelabelFrameRel (fi n : Nat) (perm : Array Label) (fr₁ fr₂ : Frame) : Prop :=
  fr₁.fn = fr₂.fn ∧ fr₁.pos = fr₂.pos ∧ fr₁.env = fr₂.env ∧ fr₁.dsts = fr₂.dsts ∧
  if fr₁.fn = fi then fr₁.label < n ∧ perm[fr₁.label]? = some fr₂.label
  else fr₁.label = fr₂.label

private inductive RelabelStackRel (fi n : Nat) (perm : Array Label) : List Frame → List Frame → Prop
  | nil : RelabelStackRel fi n perm [] []
  | cons {fr₁ fr₂ rest₁ rest₂} :
      RelabelFrameRel fi n perm fr₁ fr₂ →
      RelabelStackRel fi n perm rest₁ rest₂ →
      RelabelStackRel fi n perm (fr₁ :: rest₁) (fr₂ :: rest₂)

private def RelabelStateRel (fi n : Nat) (perm : Array Label) (s₁ s₂ : State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧ RelabelStackRel fi n perm s₁.stack s₂.stack

private def relabelPhi (fi n : Nat) : List Frame → Nat
  | [] => 0
  | fr :: rest => (if fr.fn = fi then n - 1 - fr.label else 0) + relabelPhi fi n rest

private theorem relabel_enter_rel {p q : Program} {F : Func} {fi : FunId} {perm : Array Label}
    (hpfi : p.funcs[fi]? = some F)
    (hp : PermFacts F.blocks.size perm)
    (hq : q = { p with funcs := p.funcs.set! fi (buildRelabelFunc F perm) })
    {g : FunId} {vals : List Word} {callee : Frame}
    (hent : enter p g vals = some callee) :
    enter q g vals = some callee ∧
    RelabelFrameRel fi F.blocks.size perm callee callee ∧
    (if callee.fn = fi then F.blocks.size - 1 - callee.label else 0) ≤ F.blocks.size - 1 := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildRelabelFunc F perm) := by rw [hq]; simp [hfiLt]
  have hent2 : enter q g vals = some callee := by
    unfold enter at hent ⊢
    by_cases hgf : g = fi
    · subst hgf; rw [hpfi] at hent; rw [hqfi]; simpa [buildRelabel_params] using hent
    · have hqg : q.funcs[g]? = p.funcs[g]? := by rw [hq]; simp [Ne.symm hgf]
      rw [hqg]; exact hent
  have hfn : callee.fn = g := by
    unfold enter at hent
    cases hpg : p.funcs[g]? with
    | none => simp [hpg] at hent
    | some G =>
        rw [hpg] at hent; simp only [Option.bind_eq_bind, Option.bind_some] at hent
        cases hbp : bindParams ∅ G.params vals with
        | none => simp [hbp] at hent
        | some ρ => rw [hbp] at hent; cases hent; rfl
  have hl0 : callee.label = 0 := by
    unfold enter at hent
    cases hpg : p.funcs[g]? with
    | none => simp [hpg] at hent
    | some G =>
        rw [hpg] at hent; simp only [Option.bind_eq_bind, Option.bind_some] at hent
        cases hbp : bindParams ∅ G.params vals with
        | none => simp [hbp] at hent
        | some ρ => rw [hbp] at hent; cases hent; rfl
  refine ⟨hent2, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_⟩
  · split
    · exact ⟨hl0 ▸ hp.hnPos, hl0 ▸ hp.hzero⟩
    · rfl
  · split <;> omega

private theorem relabelPhi_edge_le (n l p r : Nat) (hl : l < n) (hp : p < n) (t1 : Bool) :
    t1.toNat + ((n - 1 - p) + r) ≤ n * (decide (p ≤ l)).toNat + ((n - 1 - l) + r) := by
  by_cases h : p ≤ l
  · cases t1 <;> simp [h] <;> omega
  · have hlt : l < p := Nat.lt_of_not_le h
    cases t1 <;> simp [h] <;> omega

private theorem relabel_takeEdge {F : Func} {perm : Array Label}
    (hp : PermFacts F.blocks.size perm) {fi : FunId}
    {s₁ s₂ : State} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame} {ρ : Env} {e : Edge}
    {s₁' : State} {tick₁ : Bool}
    (hmem : s₁.mem = s₂.mem) (hctx : s₁.ctx = s₂.ctx)
    (hrest : RelabelStackRel fi F.blocks.size perm rest₁ rest₂)
    (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
    (hd : fr₁.dsts = fr₂.dsts)
    (hl₁ : fr₁.label < F.blocks.size) (hpl : perm[fr₁.label]? = some fr₂.label)
    (ht : takeEdge F s₁ fr₁ rest₁ ρ e = .next s₁' tick₁) :
    ∃ s₂' tick₂,
      takeEdge (buildRelabelFunc F perm) s₂ fr₂ rest₂ ρ (relabelEdge perm e) = .next s₂' tick₂ ∧
      RelabelStateRel fi F.blocks.size perm s₁' s₂' ∧
      tick₁.toNat + relabelPhi fi F.blocks.size s₂'.stack ≤
        F.blocks.size * tick₂.toNat + relabelPhi fi F.blocks.size (fr₂ :: rest₂) := by
  unfold takeEdge at ht ⊢
  cases htb : F.blocks[e.target]? with
  | none => simp [htb] at ht
  | some tb =>
      have htLt : e.target < F.blocks.size := (Array.getElem?_eq_some_iff.1 htb).1
      obtain ⟨pT, hpT, hpTLt, _⟩ := hp.hfwd e.target htLt
      obtain ⟨pL, hpL, hpLLt, _⟩ := hp.hfwd fr₁.label hl₁
      have hl₂Eq : fr₂.label = pL := Option.some.inj (hpl.symm.trans hpL)
      have hl₂Lt : fr₂.label < F.blocks.size := hl₂Eq ▸ hpLLt
      have hrt : (relabelEdge perm e).target = pT := relabelEdge_target hp htLt hpT
      have htb2 : (buildRelabelFunc F perm).blocks[(relabelEdge perm e).target]? =
          some (relabelBlock perm tb) := by
        rw [hrt, buildRelabel_blocks_at hp htLt hpT, htb]; rfl
      rw [htb] at ht; rw [htb2, relabelEdge_args]
      cases hev : evalArgs ρ e.args with
      | none => simp [hev] at ht
      | some vals =>
          rw [hev] at ht; dsimp only at ht ⊢
          cases hbp : bindParams ρ tb.params vals with
          | none => simp [hbp] at ht
          | some ρ' =>
              rw [hbp] at ht
              simp only [relabelBlock, hbp]
              simp only [Step.next.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              refine ⟨_, _, rfl, ⟨hmem, hctx, .cons ⟨hfn₁.trans hfn₂.symm, rfl, rfl, hd, ?_⟩ hrest⟩, ?_⟩
              · simp only [hfn₁, ↓reduceIte]; exact ⟨htLt, hrt ▸ hpT⟩
              · simp only [relabelPhi, hfn₂, ↓reduceIte, hrt]
                exact relabelPhi_edge_le F.blocks.size fr₂.label pT
                  (relabelPhi fi F.blocks.size rest₂) hl₂Lt hpTLt _

private theorem relabel_step_next {p q : Program} {F : Func} {fi : FunId} {perm : Array Label}
    (hpfi : p.funcs[fi]? = some F)
    (hp : PermFacts F.blocks.size perm)
    (hq : q = { p with funcs := p.funcs.set! fi (buildRelabelFunc F perm) })
    {s₁ s₁' s₂ : State} {tick₁ : Bool}
    (hrel : RelabelStateRel fi F.blocks.size perm s₁ s₂)
    (hs : step p s₁ = .next s₁' tick₁) :
    ∃ s₂' tick₂, step q s₂ = .next s₂' tick₂ ∧
      RelabelStateRel fi F.blocks.size perm s₁' s₂' ∧
      tick₁.toNat + relabelPhi fi F.blocks.size s₂'.stack ≤
        F.blocks.size * tick₂.toNat + relabelPhi fi F.blocks.size s₂.stack := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildRelabelFunc F perm) := by rw [hq]; simp [hfiLt]
  rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
  rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
  rcases hrel with ⟨rfl, rfl, hst⟩
  cases hst with
  | nil => simp [step] at hs
  | cons hfr hrest =>
      rename_i fr₁ fr₂ rest₁ rest₂
      rcases hfr with ⟨hfn, hpos, henv, hdsts, hlbl⟩
      unfold step at hs ⊢
      dsimp only at hs ⊢
      by_cases hfi : fr₁.fn = fi
      · have hfn₂ : fr₂.fn = fi := hfn.symm.trans hfi
        simp only [hfi, ↓reduceIte] at hlbl
        obtain ⟨hlLt, hpl⟩ := hlbl
        rw [hfi, hpfi] at hs; rw [hfn₂, hqfi]
        dsimp only at hs ⊢
        cases hblk : F.blocks[fr₁.label]? with
        | none => rw [hblk] at hs; cases hs
        | some blk =>
            have hblk2 : (buildRelabelFunc F perm).blocks[fr₂.label]? = some (relabelBlock perm blk) := by
              rw [buildRelabel_blocks_at hp hlLt hpl, hblk]; rfl
            rw [hblk] at hs; rw [hblk2]; dsimp only at hs ⊢
            by_cases hlt : fr₁.pos < blk.body.size
            · have hlt2 : fr₂.pos < (relabelBlock perm blk).body.size := hpos ▸ hlt
              rw [dite_eq_left hlt] at hs; rw [dite_eq_left hlt2]
              have hstEq : (relabelBlock perm blk).body[fr₂.pos]'hlt2 = blk.body[fr₁.pos]'hlt := by
                simp only [relabelBlock, hpos]
              rw [hstEq]
              cases hst1 : blk.body[fr₁.pos]'hlt with
              | call rs g as =>
                  rw [hst1] at hs; dsimp only at hs ⊢
                  rw [← henv]
                  cases hev : evalArgs fr₁.env as with
                  | none => rw [hev] at hs; cases hs
                  | some vals =>
                      rw [hev] at hs; simp only [bind, Option.bind_some] at hs ⊢
                      cases hent : enter p g vals with
                      | none => rw [hent] at hs; cases hs
                      | some callee =>
                          obtain ⟨hent2, hcalRel, hcalPhi⟩ := relabel_enter_rel hpfi hp hq hent
                          rw [hent] at hs; rw [hent2]; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨_, _, rfl, ⟨rfl, rfl, .cons hcalRel (.cons ⟨rfl, congrArg (· + 1) hpos, rfl, rfl, ?_⟩ hrest)⟩, ?_⟩
                          · simp only [↓reduceIte]; exact ⟨hlLt, hpl⟩
                          · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_true, Nat.mul_one]
                            have hnPos := hp.hnPos; omega
              | assign x r =>
                  rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                  cases hex : (Stmt.assign x r).exec fr₁.env mem₁ ctx₁ with
                  | none => rw [hex] at hs; simp at hs
                  | some pair =>
                      rcases pair with ⟨ρ', mem'⟩
                      rw [hex] at hs; simp only [Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨rfl, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                      · simp only [↓reduceIte]; exact ⟨hlLt, hpl⟩
                      · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
              | limb r1 r2 op =>
                  rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                  cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem₁ ctx₁ with
                  | none => rw [hex] at hs; simp at hs
                  | some pair =>
                      rcases pair with ⟨ρ', mem'⟩
                      rw [hex] at hs; simp only [Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨rfl, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                      · simp only [↓reduceIte]; exact ⟨hlLt, hpl⟩
                      · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
              | store w m a =>
                  rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                  cases hex : (Stmt.store w m a).exec fr₁.env mem₁ ctx₁ with
                  | none => rw [hex] at hs; simp at hs
                  | some pair =>
                      rcases pair with ⟨ρ', mem'⟩
                      rw [hex] at hs; simp only [Step.next.injEq] at hs
                      obtain ⟨rfl, rfl⟩ := hs
                      refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨rfl, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                      · simp only [↓reduceIte]; exact ⟨hlLt, hpl⟩
                      · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
            · have hlt2 : ¬fr₂.pos < (relabelBlock perm blk).body.size := hpos ▸ hlt
              rw [dite_eq_right hlt] at hs; rw [dite_eq_right hlt2]
              simp only [relabelBlock]
              cases ht : blk.term with
              | jump e =>
                  rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢
                  rw [← henv]
                  exact relabel_takeEdge hp rfl rfl hrest hfi hfn₂ hdsts hlLt hpl hs
              | br c w a b' t f =>
                  rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; rw [← henv]
                  cases ha : a.eval fr₁.env with
                  | none => rw [ha] at hs; cases hs
                  | some va =>
                      cases hb : b'.eval fr₁.env with
                      | none => rw [ha, hb] at hs; cases hs
                      | some vb =>
                          rw [ha, hb] at hs; dsimp only at hs ⊢
                          by_cases hc : c.holds w va vb = true
                          · rw [ite_eq_left hc] at hs ⊢
                            exact relabel_takeEdge hp rfl rfl hrest hfi hfn₂ hdsts hlLt hpl hs
                          · rw [ite_eq_right hc] at hs ⊢
                            exact relabel_takeEdge hp rfl rfl hrest hfi hfn₂ hdsts hlLt hpl hs
              | brOvf o x a b' ok ovf =>
                  rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; rw [← henv]
                  cases ha : a.eval fr₁.env with
                  | none => rw [ha] at hs; cases hs
                  | some va =>
                      cases hb : b'.eval fr₁.env with
                      | none => rw [ha, hb] at hs; cases hs
                      | some vb =>
                          rw [ha, hb] at hs; dsimp only at hs ⊢
                          by_cases hc : (o.eval va vb).2 = true
                          · rw [ite_eq_left hc] at hs ⊢
                            exact relabel_takeEdge hp rfl rfl hrest hfi hfn₂ hdsts hlLt hpl hs
                          · rw [ite_eq_right hc] at hs ⊢
                            exact relabel_takeEdge hp rfl rfl hrest hfi hfn₂ hdsts hlLt hpl hs
              | ret as =>
                  rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; rw [← henv]
                  cases hev : evalArgs fr₁.env as with
                  | none => rw [hev] at hs; cases hs
                  | some vals =>
                      rw [hev] at hs; dsimp only at hs ⊢
                      cases hrest with
                      | nil => cases hs
                      | cons hcal hrest' =>
                          rcases hcal with ⟨hcfn, hcpos, hcenv, hcdsts, hclbl⟩
                          dsimp only at hs ⊢
                          rw [← hcenv, ← hcdsts]
                          cases hbp : bindParams _ _ vals with
                          | none => rw [hbp] at hs; cases hs
                          | some ρ' =>
                              rw [hbp] at hs; simp only [Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hcfn, hcpos, rfl, rfl, hclbl⟩ hrest'⟩, ?_⟩
                              simp only [relabelPhi, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; omega
              | tail g as =>
                  rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; rw [← henv]
                  cases hev : evalArgs fr₁.env as with
                  | none => rw [hev] at hs; cases hs
                  | some vals =>
                      rw [hev] at hs; simp only [bind, Option.bind_some] at hs ⊢
                      cases hent : enter p g vals with
                      | none => rw [hent] at hs; cases hs
                      | some callee =>
                          obtain ⟨hent2, hcalRel, hcalPhi⟩ := relabel_enter_rel hpfi hp hq hent
                          rw [hent] at hs; rw [hent2]; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨_, _, rfl, ⟨rfl, rfl, .cons hcalRel hrest⟩, ?_⟩
                          simp only [relabelPhi, Bool.toNat_true, Nat.mul_one]
                          have hnPos := hp.hnPos; omega
              | fail _ => rw [ht] at hs; cases hs
              | trap => rw [ht] at hs; cases hs
      · have hfn₂ : fr₂.fn ≠ fi := hfn ▸ hfi
        simp only [hfi, ↓reduceIte] at hlbl
        have hqg : q.funcs[fr₂.fn]? = p.funcs[fr₁.fn]? := by rw [← hfn, hq]; simp [Ne.symm hfi]
        rw [hqg]
        cases hpg : p.funcs[fr₁.fn]? with
        | none => rw [hpg] at hs; cases hs
        | some G =>
            rw [hpg] at hs; dsimp only at hs ⊢
            rw [← hlbl]
            cases hblk : G.blocks[fr₁.label]? with
            | none => rw [hblk] at hs; cases hs
            | some blk =>
                rw [hblk] at hs; dsimp only at hs ⊢
                by_cases hlt : fr₁.pos < blk.body.size
                · have hlt2 : fr₂.pos < blk.body.size := hpos ▸ hlt
                  rw [dite_eq_left hlt] at hs; rw [dite_eq_left hlt2]
                  have hstEq : blk.body[fr₂.pos]'hlt2 = blk.body[fr₁.pos]'hlt := by simp only [hpos]
                  rw [hstEq]
                  cases hst1 : blk.body[fr₁.pos]'hlt with
                  | call rs g as =>
                      rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hev : evalArgs fr₁.env as with
                      | none => rw [hev] at hs; simp at hs
                      | some vals =>
                          rw [hev] at hs; simp only [bind, Option.bind_some] at hs ⊢
                          cases hent : enter p g vals with
                          | none => rw [hent] at hs; cases hs
                          | some callee =>
                              obtain ⟨hent2, hcalRel, hcalPhi⟩ := relabel_enter_rel hpfi hp hq hent
                              rw [hent] at hs; rw [hent2]; simp only [Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              refine ⟨_, _, rfl, ⟨rfl, rfl, .cons hcalRel (.cons ⟨hfn, congrArg (· + 1) hpos, rfl, rfl, ?_⟩ hrest)⟩, ?_⟩
                              · simp [hfi]
                              · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_true, Nat.mul_one]
                                have hnPos := hp.hnPos; omega
                  | assign x r =>
                      rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hex : (Stmt.assign x r).exec fr₁.env mem₁ ctx₁ with
                      | none => rw [hex] at hs; simp at hs
                      | some pair =>
                          rcases pair with ⟨ρ', mem'⟩
                          rw [hex] at hs; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hfn, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                          · simp [hfi]
                          · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
                  | limb r1 r2 op =>
                      rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem₁ ctx₁ with
                      | none => rw [hex] at hs; simp at hs
                      | some pair =>
                          rcases pair with ⟨ρ', mem'⟩
                          rw [hex] at hs; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hfn, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                          · simp [hfi]
                          · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
                  | store w m a =>
                      rw [hst1] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hex : (Stmt.store w m a).exec fr₁.env mem₁ ctx₁ with
                      | none => rw [hex] at hs; simp at hs
                      | some pair =>
                          rcases pair with ⟨ρ', mem'⟩
                          rw [hex] at hs; simp only [Step.next.injEq] at hs
                          obtain ⟨rfl, rfl⟩ := hs
                          refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hfn, congrArg (· + 1) hpos, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                          · simp [hfi]
                          · simp only [relabelPhi, hfn₂, ↓reduceIte, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _
                · have hlt2 : ¬fr₂.pos < blk.body.size := hpos ▸ hlt
                  rw [dite_eq_right hlt] at hs; rw [dite_eq_right hlt2]
                  have hTakeOther : ∀ (ρ : Env) (e : Edge),
                      takeEdge G { mem := mem₁, ctx := ctx₁, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ e = .next s₁' tick₁ →
                      ∃ s₂' tick₂,
                        takeEdge G { mem := mem₁, ctx := ctx₁, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ e = .next s₂' tick₂ ∧
                        RelabelStateRel fi F.blocks.size perm s₁' s₂' ∧
                        tick₁.toNat + relabelPhi fi F.blocks.size s₂'.stack ≤
                          F.blocks.size * tick₂.toNat + relabelPhi fi F.blocks.size (fr₂ :: rest₂) := by
                    intro ρ e hte
                    unfold takeEdge at hte ⊢
                    cases htb : G.blocks[e.target]? with
                    | none => rw [htb] at hte; simp at hte
                    | some tb =>
                        rw [htb] at hte
                        cases hev : evalArgs ρ e.args with
                        | none => rw [hev] at hte; simp at hte
                        | some vals =>
                            rw [hev] at hte; dsimp only at hte ⊢
                            cases hbp : bindParams ρ tb.params vals with
                            | none => rw [hbp] at hte; simp at hte
                            | some ρ' =>
                                rw [hbp] at hte; simp only [Step.next.injEq] at hte
                                obtain ⟨rfl, rfl⟩ := hte
                                refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hfn, rfl, rfl, hdsts, ?_⟩ hrest⟩, ?_⟩
                                · simp only [hfi, ↓reduceIte]
                                · simp only [relabelPhi, hfn₂, ↓reduceIte, hlbl]
                                  have hnPos := hp.hnPos
                                  cases decide (e.target ≤ fr₂.label) <;> simp <;> omega
                  cases ht : blk.term with
                  | jump e => rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]; exact hTakeOther fr₁.env e hs
                  | br c w a b' t f =>
                      rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases ha : a.eval fr₁.env with
                      | none => rw [ha] at hs; cases hs
                      | some va =>
                          cases hb : b'.eval fr₁.env with
                          | none => rw [ha, hb] at hs; cases hs
                          | some vb =>
                              rw [ha, hb] at hs; dsimp only at hs ⊢
                              exact hTakeOther fr₁.env _ hs
                  | brOvf o x a b' ok ovf =>
                      rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases ha : a.eval fr₁.env with
                      | none => rw [ha] at hs; cases hs
                      | some va =>
                          cases hb : b'.eval fr₁.env with
                          | none => rw [ha, hb] at hs; cases hs
                          | some vb =>
                              rw [ha, hb] at hs; dsimp only at hs ⊢
                              exact hTakeOther (fr₁.env.insert x (o.eval va vb).1) _ hs
                  | ret as =>
                      rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hev : evalArgs fr₁.env as with
                      | none => rw [hev] at hs; cases hs
                      | some vals =>
                          rw [hev] at hs; dsimp only at hs ⊢
                          cases hrest with
                          | nil => cases hs
                          | cons hcal hrest' =>
                              rcases hcal with ⟨hcfn, hcpos, hcenv, hcdsts, hclbl⟩
                              dsimp only at hs ⊢
                              rw [← hcenv, ← hcdsts]
                              cases hbp : bindParams _ _ vals with
                              | none => rw [hbp] at hs; cases hs
                              | some ρ' =>
                                  rw [hbp] at hs; simp only [Step.next.injEq] at hs
                                  obtain ⟨rfl, rfl⟩ := hs
                                  refine ⟨_, _, rfl, ⟨rfl, rfl, .cons ⟨hcfn, hcpos, rfl, rfl, hclbl⟩ hrest'⟩, ?_⟩
                                  simp only [relabelPhi, Bool.toNat_false, Nat.mul_zero, Nat.zero_add]; omega
                  | tail g as =>
                      rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]
                      cases hev : evalArgs fr₁.env as with
                      | none => rw [hev] at hs; simp at hs
                      | some vals =>
                          rw [hev] at hs; simp only [bind, Option.bind_some] at hs ⊢
                          cases hent : enter p g vals with
                          | none => rw [hent] at hs; cases hs
                          | some callee =>
                              obtain ⟨hent2, hcalRel, hcalPhi⟩ := relabel_enter_rel hpfi hp hq hent
                              rw [hent] at hs; rw [hent2]; simp only [Step.next.injEq] at hs
                              obtain ⟨rfl, rfl⟩ := hs
                              refine ⟨_, _, rfl, ⟨rfl, rfl, .cons hcalRel hrest⟩, ?_⟩
                              simp only [relabelPhi, Bool.toNat_true, Nat.mul_one]
                              have hnPos := hp.hnPos; omega
                  | fail _ => rw [ht] at hs; cases hs
                  | trap => rw [ht] at hs; cases hs

private theorem takeEdge_not_final (f : Func) (s : State) (fr : Frame) (rest : List Frame)
    (ρ : Env) (e : Edge) :
    (match takeEdge f s fr rest ρ e with | .done _ _ | .fail _ | .trap => true | _ => false) = false := by
  unfold takeEdge
  cases evalArgs ρ e.args <;> cases f.blocks[e.target]? <;> dsimp only <;> try rfl
  cases bindParams ρ _ _ <;> rfl

private theorem relabel_step_final {p q : Program} {F : Func} {fi : FunId} {perm : Array Label}
    (hpfi : p.funcs[fi]? = some F)
    (hp : PermFacts F.blocks.size perm)
    (hq : q = { p with funcs := p.funcs.set! fi (buildRelabelFunc F perm) })
    {s₁ s₂ : State} {r : Sem.Result (List Word × X86.Memory)}
    (hrel : RelabelStateRel fi F.blocks.size perm s₁ s₂)
    (hfin : Sem.Final (semStep p s₁) r) (hns : r ≠ .stuck) :
    Sem.Final (semStep q s₂) r := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildRelabelFunc F perm) := by rw [hq]; simp [hfiLt]
  rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
  rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
  rcases hrel with ⟨rfl, rfl, hst⟩
  have hstep : ∀ {st : Lir.Step}, step p { mem := mem₁, ctx := ctx₁, stack := st₁ } = st →
      (match st with | .done _ _ | .fail _ | .trap => true | _ => false) = true →
      step q { mem := mem₁, ctx := ctx₁, stack := st₂ } = st := by
    intro st hs hnon
    cases hst with
    | nil => simp [step] at hs; subst hs; cases hnon
    | cons hfr hrest =>
        rename_i fr₁ fr₂ rest₁ rest₂
        rcases hfr with ⟨hfn, hpos, henv, hdsts, hlbl⟩
        unfold step at hs ⊢; dsimp only at hs ⊢
        by_cases hfi : fr₁.fn = fi
        · have hfn₂ : fr₂.fn = fi := hfn.symm.trans hfi
          simp only [hfi, ↓reduceIte] at hlbl
          obtain ⟨hlLt, hpl⟩ := hlbl
          rw [hfi, hpfi] at hs; rw [hfn₂, hqfi]; dsimp only at hs ⊢
          cases hblk : F.blocks[fr₁.label]? with
          | none => rw [hblk] at hs; subst hs; cases hnon
          | some blk =>
              have hblk2 : (buildRelabelFunc F perm).blocks[fr₂.label]? = some (relabelBlock perm blk) := by
                rw [buildRelabel_blocks_at hp hlLt hpl, hblk]; rfl
              rw [hblk] at hs; rw [hblk2]; dsimp only at hs ⊢
              by_cases hlt : fr₁.pos < blk.body.size
              · rw [dite_eq_left hlt] at hs
                cases hst1 : blk.body[fr₁.pos]'hlt with
                | call _ _ _ =>
                    rw [hst1] at hs; dsimp only at hs
                    cases hm : (evalArgs fr₁.env _ >>= enter p _) <;> (rw [hm] at hs; subst hs; cases hnon)
                | assign _ _ | limb _ _ _ | store _ _ _ =>
                    rw [hst1] at hs; dsimp only at hs
                    cases hm : Stmt.exec _ _ _ _ <;> (rw [hm] at hs; subst hs; cases hnon)
              · have hlt2 : ¬fr₂.pos < (relabelBlock perm blk).body.size := hpos ▸ hlt
                rw [dite_eq_right hlt] at hs; rw [dite_eq_right hlt2]; simp only [relabelBlock]
                cases ht : blk.term with
                | ret as =>
                    rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; rw [← henv]
                    cases hev : evalArgs fr₁.env as with
                    | none => rw [hev] at hs; subst hs; cases hnon
                    | some vals =>
                        rw [hev] at hs; dsimp only at hs ⊢
                        cases hrest with
                        | nil => exact hs
                        | cons _ _ =>
                            dsimp only at hs
                            cases hm : bindParams _ _ vals <;> (rw [hm] at hs; subst hs; cases hnon)
                | fail fl => rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; exact hs
                | trap => rw [ht] at hs; dsimp only [relabelTerm] at hs ⊢; exact hs
                | jump e =>
                    rw [ht] at hs; dsimp only at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                | br c w a b' t f =>
                    rw [ht] at hs; dsimp only at hs
                    cases ha : a.eval fr₁.env with
                    | none => rw [ha] at hs; subst hs; cases hnon
                    | some _ =>
                        cases hb : b'.eval fr₁.env with
                        | none => rw [ha, hb] at hs; subst hs; cases hnon
                        | some _ => rw [ha, hb] at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                | brOvf o x a b' ok ovf =>
                    rw [ht] at hs; dsimp only at hs
                    cases ha : a.eval fr₁.env with
                    | none => rw [ha] at hs; subst hs; cases hnon
                    | some _ =>
                        cases hb : b'.eval fr₁.env with
                        | none => rw [ha, hb] at hs; subst hs; cases hnon
                        | some _ => rw [ha, hb] at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                | tail g as =>
                    rw [ht] at hs; dsimp only at hs
                    cases hm : (evalArgs fr₁.env as >>= enter p g) <;> (rw [hm] at hs; subst hs; cases hnon)
        · simp only [hfi, ↓reduceIte] at hlbl
          have hqg : q.funcs[fr₂.fn]? = p.funcs[fr₁.fn]? := by rw [← hfn, hq]; simp [Ne.symm hfi]
          rw [hqg]
          cases hpg : p.funcs[fr₁.fn]? with
          | none => rw [hpg] at hs; subst hs; cases hnon
          | some G =>
              rw [hpg] at hs; dsimp only at hs ⊢; rw [← hlbl]
              cases hblk : G.blocks[fr₁.label]? with
              | none => rw [hblk] at hs; subst hs; cases hnon
              | some blk =>
                  rw [hblk] at hs; dsimp only at hs ⊢
                  by_cases hlt : fr₁.pos < blk.body.size
                  · rw [dite_eq_left hlt] at hs
                    cases hst1 : blk.body[fr₁.pos]'hlt with
                    | call _ _ _ =>
                        rw [hst1] at hs; dsimp only at hs
                        cases hm : (evalArgs fr₁.env _ >>= enter p _) <;> (rw [hm] at hs; subst hs; cases hnon)
                    | assign _ _ | limb _ _ _ | store _ _ _ =>
                        rw [hst1] at hs; dsimp only at hs
                        cases hm : Stmt.exec _ _ _ _ <;> (rw [hm] at hs; subst hs; cases hnon)
                  · have hlt2 : ¬fr₂.pos < blk.body.size := hpos ▸ hlt
                    rw [dite_eq_right hlt] at hs; rw [dite_eq_right hlt2]
                    cases ht : blk.term with
                    | ret as =>
                        rw [ht] at hs; dsimp only at hs ⊢; rw [← henv]
                        cases hev : evalArgs fr₁.env as with
                        | none => rw [hev] at hs; subst hs; cases hnon
                        | some vals =>
                            rw [hev] at hs; dsimp only at hs ⊢
                            cases hrest with
                            | nil => exact hs
                            | cons _ _ =>
                                dsimp only at hs
                                cases hm : bindParams _ _ vals <;> (rw [hm] at hs; subst hs; cases hnon)
                    | fail fl => rw [ht] at hs; dsimp only at hs ⊢; exact hs
                    | trap => rw [ht] at hs; dsimp only at hs ⊢; exact hs
                    | jump e =>
                        rw [ht] at hs; dsimp only at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                    | br _ _ a b' _ _ =>
                        rw [ht] at hs; dsimp only at hs
                        cases ha : a.eval fr₁.env with
                        | none => rw [ha] at hs; subst hs; cases hnon
                        | some _ =>
                            cases hb : b'.eval fr₁.env with
                            | none => rw [ha, hb] at hs; subst hs; cases hnon
                            | some _ => rw [ha, hb] at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                    | brOvf _ _ a b' _ _ =>
                        rw [ht] at hs; dsimp only at hs
                        cases ha : a.eval fr₁.env with
                        | none => rw [ha] at hs; subst hs; cases hnon
                        | some _ =>
                            cases hb : b'.eval fr₁.env with
                            | none => rw [ha, hb] at hs; subst hs; cases hnon
                            | some _ => rw [ha, hb] at hs; subst hs; rw [takeEdge_not_final] at hnon; cases hnon
                    | tail g as =>
                        rw [ht] at hs; dsimp only at hs
                        cases hm : (evalArgs fr₁.env as >>= enter p g) <;> (rw [hm] at hs; subst hs; cases hnon)
  cases hst_p : step p { mem := mem₁, ctx := ctx₁, stack := st₁ } with
  | next _ _ =>
      simp only [semStep, hst_p, Step.toSem] at hfin; cases hfin
  | done vals mem =>
      have hq2 := hstep hst_p rfl
      simp only [semStep, hst_p, hq2, Step.toSem] at hfin ⊢; exact hfin
  | fail fl =>
      have hq2 := hstep hst_p rfl
      simp only [semStep, hst_p, hq2, Step.toSem] at hfin ⊢; exact hfin
  | trap =>
      have hq2 := hstep hst_p rfl
      simp only [semStep, hst_p, hq2, Step.toSem] at hfin ⊢; exact hfin
  | stuck =>
      simp only [semStep, hst_p, Step.toSem] at hfin
      cases hfin; exact absurd rfl hns

private theorem relabel_reaches_forward {p q : Program} {F : Func} {fi : FunId} {perm : Array Label}
    (hpfi : p.funcs[fi]? = some F)
    (hp : PermFacts F.blocks.size perm)
    (hq : q = { p with funcs := p.funcs.set! fi (buildRelabelFunc F perm) })
    {s₁ s₂ : State} {k : Nat} {r : Sem.Result (List Word × X86.Memory)}
    (hr : Sem.Reaches (semStep p) s₁ k r) (hnt : r ≠ .timeout) (hns : r ≠ .stuck)
    (hrel : RelabelStateRel fi F.blocks.size perm s₁ s₂) :
    ∃ k', Sem.Reaches (semStep q) s₂ k' r := by
  induction hr generalizing s₂ with
  | final hfin =>
      exact ⟨0, .final (relabel_step_final hpfi hp hq hrel hfin hns)⟩
  | free hsem _ ih =>
      obtain ⟨s₂', tick₂, hs2, hrel', _⟩ := relabel_step_next hpfi hp hq hrel (semStep_next.1 hsem)
      obtain ⟨k', hr2⟩ := ih hnt hns hrel'
      cases tick₂ with
      | false => exact ⟨k', .free (semStep_next.2 hs2) hr2⟩
      | true => exact ⟨k' + 1, .charge (semStep_next.2 hs2) hr2⟩
  | charge hsem _ ih =>
      obtain ⟨s₂', tick₂, hs2, hrel', _⟩ := relabel_step_next hpfi hp hq hrel (semStep_next.1 hsem)
      obtain ⟨k', hr2⟩ := ih hnt hns hrel'
      cases tick₂ with
      | false => exact ⟨k', .free (semStep_next.2 hs2) hr2⟩
      | true => exact ⟨k' + 1, .charge (semStep_next.2 hs2) hr2⟩
  | timeout _ => exact absurd rfl hnt

private theorem relabel_reaches_timeout {p q : Program} {F : Func} {fi : FunId} {perm : Array Label}
    (hpfi : p.funcs[fi]? = some F)
    (hp : PermFacts F.blocks.size perm)
    (hq : q = { p with funcs := p.funcs.set! fi (buildRelabelFunc F perm) })
    {s₁ : State} {k₁ : Nat} {r : Sem.Result (List Word × X86.Memory)}
    (hr : Sem.Reaches (semStep p) s₁ k₁ r) (ht : r = .timeout) :
    ∀ {s₂ : State} {k₂ : Nat},
      RelabelStateRel fi F.blocks.size perm s₁ s₂ →
      F.blocks.size * k₂ + relabelPhi fi F.blocks.size s₂.stack ≤ k₁ →
      Sem.Reaches (semStep q) s₂ k₂ .timeout := by
  induction hr with
  | final hfin => intro _ _ _ _; exact absurd ht hfin.ne_timeout
  | free hsem _ ih =>
      intro s₂ k₂ hrel hle
      obtain ⟨s₂', tick₂, hs2, hrel', hphi⟩ := relabel_step_next hpfi hp hq hrel (semStep_next.1 hsem)
      cases tick₂ with
      | false =>
          simp only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add] at hphi
          exact .free (semStep_next.2 hs2) (ih ht hrel' (by omega))
      | true =>
          simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_one, Nat.zero_add] at hphi
          cases k₂ with
          | zero => exact .timeout (semStep_next.2 hs2)
          | succ k₂' =>
              have hmul : F.blocks.size * (k₂' + 1) = F.blocks.size * k₂' + F.blocks.size :=
                Nat.mul_succ F.blocks.size k₂'
              exact .charge (semStep_next.2 hs2) (ih ht hrel' (by omega))
  | charge hsem _ ih =>
      intro s₂ k₂ hrel hle
      obtain ⟨s₂', tick₂, hs2, hrel', hphi⟩ := relabel_step_next hpfi hp hq hrel (semStep_next.1 hsem)
      cases tick₂ with
      | false =>
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.zero_add] at hphi
          exact .free (semStep_next.2 hs2) (ih ht hrel' (by omega))
      | true =>
          simp only [Bool.toNat_true, Nat.mul_one] at hphi
          cases k₂ with
          | zero => exact .timeout (semStep_next.2 hs2)
          | succ k₂' =>
              have hmul : F.blocks.size * (k₂' + 1) = F.blocks.size * k₂' + F.blocks.size :=
                Nat.mul_succ F.blocks.size k₂'
              exact .charge (semStep_next.2 hs2) (ih ht hrel' (by omega))
  | timeout hsem =>
      intro s₂ k₂ hrel hle
      obtain ⟨s₂', tick₂, hs2, _, hphi⟩ := relabel_step_next hpfi hp hq hrel (semStep_next.1 hsem)
      cases tick₂ with
      | false =>
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.mul_zero, Nat.zero_add] at hphi
          omega
      | true =>
          cases k₂ with
          | zero => exact .timeout (semStep_next.2 hs2)
          | succ k₂' =>
              have hnPos := hp.hnPos
              have hmul : F.blocks.size * (k₂' + 1) = F.blocks.size * k₂' + F.blocks.size :=
                Nat.mul_succ F.blocks.size k₂'
              omega

/-- **Single-function block-relabeling simulation**:
`relabelSite p fi perm = some q` simulates `p` with exact value/memory equality and
clock map `k ↦ perm.length * k + perm.length`. -/
theorem relabelSite_sim {p q : Program} {fi : FunId} {perm : List Label}
    (hr : relabelSite p fi perm = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (fun k => perm.length * k + perm.length)
      (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  unfold relabelSite at hr
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at hr; cases hr
  | some F =>
      rw [hpfi] at hr; dsimp only at hr
      cases hval : isValidBlockPerm F.blocks.size perm.toArray with
      | false => rw [hval] at hr; cases hr
      | true =>
          rw [hval] at hr; simp only [ite_true, Option.some.injEq] at hr
          have hp := permFacts_of_valid hval
          have hlenEq : perm.length = F.blocks.size := by
            have := hp.hsize; simpa using this
          have hmain : q.main = p.main := by rw [← hr]
          cases hinit1 : Lir.State.initial p args mem ctx with
          | none =>
              have hinit2 : Lir.State.initial q args mem ctx = none := by
                unfold Lir.State.initial at hinit1 ⊢
                cases he1 : enter p p.main args with
                | some fr₁ => simp [he1] at hinit1
                | none =>
                    have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
                    have he2 : enter q p.main args = none := by
                      unfold enter at he1 ⊢
                      by_cases hm : p.main = fi
                      · subst hm
                        have hget : q.funcs[p.main]? = some (buildRelabelFunc F perm.toArray) := by
                          rw [← hr]; simp [hfiLt]
                        rw [hpfi] at he1; rw [hget]
                        simpa [buildRelabel_params] using he1
                      · have hget : q.funcs[p.main]? = p.funcs[p.main]? := by
                          rw [← hr]; simp [Ne.symm hm]
                        rw [hget]; exact he1
                    rw [hmain, he2]; rfl
              refine ⟨fun k _ => ⟨0, by simp [eval, hinit1]; exact .stuck⟩,
                fun k hk => by simp [eval, hinit1] at hk⟩
          | some s₁ =>
              simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.some.injEq] at hinit1
              obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
              obtain ⟨hent₂, hfrRel, hphi0⟩ := relabel_enter_rel hpfi hp hr.symm hent₁
              have hinit2 : Lir.State.initial q args mem ctx = some { mem := mem, ctx := ctx, stack := [fr₁] } := by
                unfold Lir.State.initial; rw [hmain, hent₂]; rfl
              have hrel0 : RelabelStateRel fi F.blocks.size perm.toArray
                  { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] } :=
                ⟨rfl, rfl, .cons hfrRel .nil⟩
              have hinit1' : Lir.State.initial p args mem ctx = some { mem := mem, ctx := ctx, stack := [fr₁] } := by
                unfold Lir.State.initial; rw [hent₁]; rfl
              have h1 := runs_eval hinit1'
              have h2 := runs_eval hinit2
              refine ⟨?_, ?_⟩
              · intro k hk
                by_cases hst : eval p k args mem ctx = .stuck
                · exact ⟨0, hst ▸ .stuck⟩
                · obtain ⟨k', hr2⟩ := relabel_reaches_forward hpfi hp hr.symm (h1 k) hk hst hrel0
                  exact ⟨k', by rw [h2.eq hr2]; exact Sem.Result.Refines.refl (fun _ => rfl)⟩
              · intro k hk
                have hreach : Sem.Reaches (semStep p) { mem := mem, ctx := ctx, stack := [fr₁] }
                    (perm.length * k + perm.length) .timeout := by
                  have h := h1 (perm.length * k + perm.length)
                  dsimp only at h
                  rwa [hk] at h
                have hphiLe : F.blocks.size * k + relabelPhi fi F.blocks.size [fr₁] ≤
                    perm.length * k + perm.length := by
                  simp only [relabelPhi, Nat.add_zero, hlenEq]; omega
                have hr2 := relabel_reaches_timeout hpfi hp hr.symm hreach rfl hrel0 hphiLe
                exact .inl (h2.eq hr2)

end IxCC.Lir.Opt
