import IxCC.Lir.Opt.Unroll
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Eval
import IxCC.Src.Proof.NatMap
import IxCC.Sem.Forward
import IxCC.Sem.Simulation

/-!
# Direct soundness proof for odd-fixnum entry function versioning (`versionOddFuncSite`)

Proves `versionOddFuncSite_sim : Sem.Sim Eq id`, `versionOddFuncSiteChecked_wellFormed`,
and `versionOddFuncSiteChecked_sim` directly via `Sem.Forward`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word Env Frame State Step semStep
  semStep_next semStep_fail semStep_trap semStep_done evalArgs bindParams enter
  takeEdge step step_stmt step_call step_term step_jump step_br step_brOvf
  step_ret_done step_ret_caller step_tail step_fail step_trap
  eval eval_mono runs_eval env_insert_self env_insert_ne env_empty)

/-! ## Helpers -/

private theorem natSet_contains_leaf (k : Nat) : (Src.NatMap.leaf : Src.NatSet).contains k = false := rfl

private theorem natSet_contains_insert (s : Src.NatSet) (k k' : Nat) :
    (s.insert k).contains k' = (k' == k || s.contains k') := by
  simp only [Src.NatSet.insert, Src.NatMap.contains, Src.NatMap.get?_insert]
  by_cases h : k' = k
  · subst h; simp
  · have hne : (k' == k) = false := beq_false_of_ne h
    simp [h, hne]

private theorem natSet_ofList_contains (xs : List Nat) (k : Nat) :
    (Src.NatSet.ofList xs).contains k = true ↔ k ∈ xs := by
  have hfold : ∀ (ys : List Nat) (m : Src.NatSet),
      ((ys.map (·, ())).foldl (fun m (p : Nat × Unit) => Src.NatMap.insert m p.1 p.2) m).contains k = true ↔
        k ∈ ys ∨ m.contains k = true := by
    intro ys
    induction ys with
    | nil => intro m; simp
    | cons y rest ih =>
        intro m
        simp only [List.map_cons, List.foldl_cons, List.mem_cons]
        rw [ih (Src.NatMap.insert m y ())]
        have hi : (Src.NatMap.insert m y ()).contains k = (k == y || m.contains k) := natSet_contains_insert m y k
        rw [hi]; simp only [Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro (hr | (rfl | hm))
          · exact .inl (.inr hr)
          · exact .inl (.inl rfl)
          · exact .inr hm
        · rintro ((rfl | hr) | hm)
          · exact .inr (.inl rfl)
          · exact .inl hr
          · exact .inr (.inr hm)
  simpa [Src.NatSet.ofList, Src.NatMap.ofList, natSet_contains_leaf] using hfold xs .leaf

private theorem natSet_ofList_contains_false (xs : List Nat) (k : Nat) :
    (Src.NatSet.ofList xs).contains k = false ↔ k ∉ xs := by
  cases h : (Src.NatSet.ofList xs).contains k
  · constructor
    · intro _ hmem; have := (natSet_ofList_contains xs k).2 hmem; rw [h] at this; cases this
    · intro _; rfl
  · constructor
    · intro hf; cases hf
    · intro hnm; exact absurd ((natSet_ofList_contains xs k).1 h) hnm

private theorem listLt_mem {off : VReg} {xs : List VReg} (h : listLt off xs = true) :
    ∀ x ∈ xs, x < off := by
  intro x hx
  unfold listLt at h
  exact of_decide_eq_true (List.all_eq_true.1 h x hx)

private theorem bindParams_dom : ∀ (ρ : Env) (ps : List VReg) (vs : List Word) (ρ' : Env),
    bindParams ρ ps vs = some ρ' →
    ∀ x, ρ'[x]?.isSome = true → x ∈ ps ∨ ρ[x]?.isSome = true
  | ρ, [], [], ρ', h, x, hx => by
      simp only [bindParams, Option.some.injEq] at h; subst h; exact .inr hx
  | _, [], _ :: _, _, h, _, _ => by simp [bindParams] at h
  | _, _ :: _, [], _, h, _, _ => by simp [bindParams] at h
  | ρ, p :: ps, v :: vs, ρ', h, x, hx => by
      simp only [bindParams] at h
      rcases bindParams_dom (ρ.insert p v) ps vs ρ' h x hx with hmem | hins
      · exact .inl (List.mem_cons_of_mem _ hmem)
      · by_cases hxp : x = p
        · subst hxp; exact .inl (List.mem_cons_self ..)
        · rw [env_insert_ne _ _ (Ne.symm hxp)] at hins; exact .inr hins

private theorem bindParams_mem_some : ∀ (ρ : Env) (ps : List VReg) (vs : List Word) (ρ' : Env),
    bindParams ρ ps vs = some ρ' →
    ∀ x ∈ ps, ρ'[x]?.isSome = true
  | _, [], [], _, _, _, hx => by cases hx
  | _, [], _ :: _, _, h, _, _ => by simp [bindParams] at h
  | _, _ :: _, [], _, h, _, _ => by simp [bindParams] at h
  | ρ, p :: ps, v :: vs, ρ', h, x, hx => by
      simp only [bindParams] at h
      rcases List.mem_cons.1 hx with rfl | hmem
      · by_cases hpin : x ∈ ps
        · exact bindParams_mem_some (ρ.insert x v) ps vs ρ' h x hpin
        · have hkeep : ∀ (ρ0 : Env) (qs : List VReg) (ws : List Word) (ρ1 : Env),
              bindParams ρ0 qs ws = some ρ1 → x ∉ qs → ρ1[x]? = ρ0[x]? := by
            intro ρ0 qs
            induction qs generalizing ρ0 with
            | nil =>
                intro ws ρ1 hb _
                cases ws with
                | nil => simp only [bindParams, Option.some.injEq] at hb; subst hb; rfl
                | cons _ _ => simp [bindParams] at hb
            | cons q qs ih =>
                intro ws ρ1 hb hnx
                cases ws with
                | nil => simp [bindParams] at hb
                | cons w ws =>
                    simp only [bindParams] at hb
                    have hne : q ≠ x := fun heq => hnx (heq ▸ List.mem_cons_self ..)
                    have hnq : x ∉ qs := fun hm => hnx (List.mem_cons_of_mem _ hm)
                    rw [ih (ρ0.insert q w) ws ρ1 hb hnq, env_insert_ne _ _ hne]
          rw [hkeep (ρ.insert x v) ps vs ρ' h hpin, env_insert_self]
          rfl
      · exact bindParams_mem_some (ρ.insert p v) ps vs ρ' h x hmem

/-! ## Unpacked facts from `versionOddFuncOk` -/

private structure VFuncFacts (F : Func) (oddParams : List VReg) (off : VReg) : Prop where
  hM : 0 < F.blocks.size
  hne : oddParams ≠ []
  hb0 : ∃ b0, F.blocks[0]? = some b0 ∧ b0.params = []
  hParamsLt : ∀ x ∈ F.params, x < off
  hBlkRegsLt : ∀ b (hb : b < F.blocks.size), blockRegsLt off F.blocks[b] = true
  hOddIn : ∀ r ∈ oddParams, r ∈ F.params
  hBlkEdges : ∀ b (hb : b < F.blocks.size), ∀ e ∈ F.blocks[b].term.edges, 0 < e.target ∧ e.target < F.blocks.size

private theorem vfuncFacts_of_ok {F : Func} {oddParams : List VReg} {off : VReg}
    (hok : versionOddFuncOk F oddParams off = true) : VFuncFacts F oddParams off := by
  unfold versionOddFuncOk at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hM, hneB⟩, hb0⟩, hRegs⟩, hOdd⟩, hBlks⟩ := hok
  unfold funcRegsLt at hRegs
  simp only [Bool.and_eq_true, List.all_eq_true] at hRegs
  refine ⟨hM, ?_, ?_, listLt_mem hRegs.1, ?_, ?_, ?_⟩
  · intro heq; subst heq; simp at hneB
  · cases h0 : F.blocks[0]? with
    | none => simp [h0] at hb0
    | some b0 =>
        simp only [h0, List.isEmpty_iff] at hb0
        exact ⟨b0, rfl, hb0⟩
  · intro b hb
    exact hRegs.2 F.blocks[b] (Array.getElem_mem_toList hb)
  · intro r hr
    exact List.contains_iff_mem.1 (hOdd r hr)
  · intro b hb e he
    have hbi := hBlks F.blocks[b] (Array.getElem_mem_toList hb)
    have hbe := hbi.2 e he
    exact hbe

/-! ## `fastMapReg` injectivity and environment relations -/

private theorem fastMapReg_lt {paramSet : Src.NatSet} {off x : Nat} (hx : x < off) :
    fastMapReg paramSet off x < 2 * off := by
  unfold fastMapReg
  cases hc : paramSet.contains x with
  | true =>
      change (if true = true then x else off + x) < 2 * off
      simp only [↓reduceIte]; omega
  | false =>
      change (if false = true then x else off + x) < 2 * off
      simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem fastMapReg_inj {paramSet : Src.NatSet} {off x y : Nat}
    (hx : x < off) (hy : y < off) (h : fastMapReg paramSet off x = fastMapReg paramSet off y) :
    x = y := by
  unfold fastMapReg at h
  cases hcx : paramSet.contains x <;> cases hcy : paramSet.contains y <;>
    rw [hcx, hcy] at h
  · change (if false = true then x else off + x) = (if false = true then y else off + y) at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
  · change (if false = true then x else off + x) = (if true = true then y else off + y) at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
  · change (if true = true then x else off + x) = (if false = true then y else off + y) at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
  · change (if true = true then x else off + x) = (if true = true then y else off + y) at h
    simp only [↓reduceIte] at h; exact h

private def EnvRelSlow (off : VReg) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x < off, ρ₂[x]? = ρ₁[x]?

private def EnvRelFast (paramSet : Src.NatSet) (off : VReg) (ρ₁ ρ₂ : Env) : Prop :=
  ∀ x < off, ρ₂[fastMapReg paramSet off x]? = ρ₁[x]?

private theorem envRelSlow_insert {off : VReg} {ρ₁ ρ₂ : Env} (h : EnvRelSlow off ρ₁ ρ₂)
    {x : VReg} (v : Word) : EnvRelSlow off (ρ₁.insert x v) (ρ₂.insert x v) := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; rw [env_insert_self, env_insert_self]
  · rw [env_insert_ne _ _ (Ne.symm hzx), env_insert_ne _ _ (Ne.symm hzx)]; exact h z hz

private theorem envRelFast_insert {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) {x : VReg} (hx : x < off) (v : Word) :
    EnvRelFast paramSet off (ρ₁.insert x v) (ρ₂.insert (fastMapReg paramSet off x) v) := by
  intro z hz
  by_cases hzx : z = x
  · subst hzx; rw [env_insert_self, env_insert_self]
  · have hne : fastMapReg paramSet off x ≠ fastMapReg paramSet off z :=
      fun heq => hzx (fastMapReg_inj hz hx heq.symm)
    rw [env_insert_ne _ _ hne, env_insert_ne _ _ (Ne.symm hzx)]
    exact h z hz

private theorem bindParams_slow {off : VReg} :
    ∀ (ps : List VReg) (vs : List Word) {ρ₁ ρ₂ ρ₁' : Env},
      EnvRelSlow off ρ₁ ρ₂ →
      bindParams ρ₁ ps vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ ps vs = some ρ₂' ∧ EnvRelSlow off ρ₁' ρ₂'
  | [], [], _, ρ₂, _, hrel, hb => by
      simp only [bindParams, Option.some.injEq] at hb; subst hb
      exact ⟨ρ₂, rfl, hrel⟩
  | [], _ :: _, _, _, _, _, hb => by simp [bindParams] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [bindParams] at hb
  | p :: ps, v :: vs, ρ₁, ρ₂, ρ₁', hrel, hb => by
      simp only [bindParams] at hb ⊢
      exact bindParams_slow ps vs (envRelSlow_insert hrel v) hb

private theorem bindParams_fast {paramSet : Src.NatSet} {off : VReg} :
    ∀ (ps : List VReg) (vs : List Word) {ρ₁ ρ₂ ρ₁' : Env},
      (∀ x ∈ ps, x < off) →
      EnvRelFast paramSet off ρ₁ ρ₂ →
      bindParams ρ₁ ps vs = some ρ₁' →
      ∃ ρ₂', bindParams ρ₂ (ps.map (fastMapReg paramSet off)) vs = some ρ₂' ∧
        EnvRelFast paramSet off ρ₁' ρ₂'
  | [], [], _, ρ₂, _, _, hrel, hb => by
      simp only [bindParams, Option.some.injEq] at hb; subst hb
      exact ⟨ρ₂, rfl, hrel⟩
  | [], _ :: _, _, _, _, _, _, hb => by simp [bindParams] at hb
  | _ :: _, [], _, _, _, _, _, hb => by simp [bindParams] at hb
  | p :: ps, v :: vs, ρ₁, ρ₂, ρ₁', hlt, hrel, hb => by
      simp only [List.map_cons, bindParams] at hb ⊢
      exact bindParams_fast ps vs
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (envRelFast_insert hrel (hlt p (List.mem_cons_self ..)) v) hb

/-! ## Evaluation congruence for `slow` and `fast` -/

private theorem arg_eval_slow {off : VReg} {ρ₁ ρ₂ : Env} (h : EnvRelSlow off ρ₁ ρ₂) :
    ∀ {a : Arg}, (∀ x ∈ a.uses, x < off) → a.eval ρ₂ = a.eval ρ₁
  | .v x, hlt => h x (hlt x (by simp [Arg.uses, Arg.vreg?]))
  | .imm _, _ => rfl

private theorem evalArgs_slow {off : VReg} {ρ₁ ρ₂ : Env} (h : EnvRelSlow off ρ₁ ρ₂) :
    ∀ {as : List Arg}, (∀ a ∈ as, ∀ x ∈ a.uses, x < off) → evalArgs ρ₂ as = evalArgs ρ₁ as
  | [], _ => rfl
  | a :: as, hlt => by
      unfold evalArgs
      rw [List.mapM_cons, List.mapM_cons, arg_eval_slow h (hlt a (List.mem_cons_self ..))]
      have ih : List.mapM (Arg.eval ρ₂) as = List.mapM (Arg.eval ρ₁) as :=
        evalArgs_slow h (fun a' ha' => hlt a' (List.mem_cons_of_mem _ ha'))
      rw [ih]

private theorem addr_eval_slow {off : VReg} {ρ₁ ρ₂ : Env} {ctx : Word}
    (h : EnvRelSlow off ρ₁ ρ₂) {m : Addr} (hlt : ∀ x ∈ m.uses, x < off) :
    m.eval ρ₂ ctx = m.eval ρ₁ ctx := by
  rcases m with ⟨base, idx, disp⟩
  unfold Addr.eval; dsimp only
  cases base with
  | none =>
      dsimp only
      cases idx with
      | none => rfl
      | some p =>
          rcases p with ⟨x, s⟩
          dsimp only
          rw [h x (hlt x (by simp [Addr.uses]))]
  | some b =>
      cases b with
      | ctx =>
          dsimp only
          cases idx with
          | none => rfl
          | some p =>
              rcases p with ⟨x, s⟩
              dsimp only
              rw [h x (hlt x (by simp [Addr.uses]))]
      | v xb =>
          dsimp only
          rw [h xb (hlt xb (by simp [Addr.uses, Lir.Base.uses]))]
          cases idx with
          | none => rfl
          | some p =>
              rcases p with ⟨x, s⟩
              dsimp only
              rw [h x (hlt x (by simp [Addr.uses]))]

private theorem rhs_eval_slow {off : VReg} {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word}
    (h : EnvRelSlow off ρ₁ ρ₂) :
    ∀ {r : Rhs}, (∀ x ∈ r.uses, x < off) → r.eval ρ₂ mem ctx = r.eval ρ₁ mem ctx
  | .arg a, hlt => arg_eval_slow h hlt
  | .bin o w a b, hlt => by
      simp only [Rhs.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .load w e m, hlt => by
      simp only [Rhs.eval, addr_eval_slow h hlt]
  | .addr m, hlt => addr_eval_slow h hlt
  | .select c w a b t f, hlt => by
      simp only [Rhs.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_slow h (a := t) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_slow h (a := f) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .test c w a b, hlt => by
      simp only [Rhs.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .bsr64 a, hlt => by
      simp only [Rhs.eval, arg_eval_slow h (a := a) hlt]

private theorem limb_eval_slow {off : VReg} {ρ₁ ρ₂ : Env} (h : EnvRelSlow off ρ₁ ρ₂) :
    ∀ {op : LimbOp}, (∀ x ∈ op.uses, x < off) → op.eval ρ₂ = op.eval ρ₁
  | .mulWide64 a b, hlt => by
      simp only [LimbOp.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .divWide64 hi lo d, hlt => by
      simp only [LimbOp.eval,
        arg_eval_slow h (a := hi) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := lo) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := d) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .addCarry64 a b c, hlt => by
      simp only [LimbOp.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .subBorrow64 a b c, hlt => by
      simp only [LimbOp.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .mulAddCarry64 a b acc c, hlt => by
      simp only [LimbOp.eval,
        arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := acc) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_slow h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]

private theorem stmt_exec_slow {off : VReg} {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word}
    (h : EnvRelSlow off ρ₁ ρ₂) :
    ∀ {s : Stmt}, (∀ x ∈ s.uses, x < off) →
      s.exec ρ₁ mem ctx = some (ρ₁', mem') →
      ∃ ρ₂', s.exec ρ₂ mem ctx = some (ρ₂', mem') ∧ EnvRelSlow off ρ₁' ρ₂'
  | .assign x r, hlt, hex => by
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      refine ⟨ρ₂.insert x v, ⟨v, ?_, rfl, rfl⟩, envRelSlow_insert h v⟩
      rw [rhs_eval_slow h hlt]; exact hv
  | .limb r1 r2 op, hlt, hex => by
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Prod.mk.injEq] at hex ⊢
      obtain ⟨⟨v1, v2⟩, hv, rfl, rfl⟩ := hex
      refine ⟨(ρ₂.insert r1 v1).insert r2 v2, ⟨(v1, v2), ?_, rfl, rfl⟩,
        envRelSlow_insert (envRelSlow_insert h v1) v2⟩
      rw [limb_eval_slow h hlt]; exact hv
  | .store w m a, hlt, hex => by
      simp only [Stmt.exec] at hex ⊢
      rw [addr_eval_slow h (fun x hx => hlt x (by simp [Stmt.uses, hx])),
          arg_eval_slow h (a := a) (fun x hx => hlt x (by simp [Stmt.uses, hx]))]
      cases hm : m.eval ρ₁ ctx with
      | none => simp [hm] at hex
      | some addr =>
          cases ha : a.eval ρ₁ with
          | none => simp [hm, ha] at hex
          | some v =>
              simp only [hm, ha, bind, Option.bind] at hex ⊢
              cases hw : mem.write? w addr v with
              | error e => simp [hw] at hex
              | ok m2 =>
                  simp only [hw, Option.some.injEq, Prod.mk.injEq] at hex ⊢
                  obtain ⟨rfl, rfl⟩ := hex
                  exact ⟨ρ₂, ⟨rfl, rfl⟩, h⟩
  | .call _ _ _, _, hex => by simp [Stmt.exec] at hex

private theorem arg_eval_fast {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) :
    ∀ {a : Arg}, (∀ x ∈ a.uses, x < off) → (fastMapArg paramSet off a).eval ρ₂ = a.eval ρ₁
  | .v x, hlt => h x (hlt x (by simp [Arg.uses, Arg.vreg?]))
  | .imm _, _ => rfl

private theorem evalArgs_fast {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) :
    ∀ {as : List Arg}, (∀ a ∈ as, ∀ x ∈ a.uses, x < off) →
      evalArgs ρ₂ (as.map (fastMapArg paramSet off)) = evalArgs ρ₁ as
  | [], _ => rfl
  | a :: as, hlt => by
      unfold evalArgs
      rw [List.map_cons, List.mapM_cons, List.mapM_cons, arg_eval_fast h (hlt a (List.mem_cons_self ..))]
      have ih : List.mapM (Arg.eval ρ₂) (as.map (fastMapArg paramSet off)) = List.mapM (Arg.eval ρ₁) as :=
        evalArgs_fast h (fun a' ha' => hlt a' (List.mem_cons_of_mem _ ha'))
      rw [ih]

private theorem addr_eval_fast {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env} {ctx : Word}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) {m : Addr} (hlt : ∀ x ∈ m.uses, x < off) :
    (fastMapAddr paramSet off m).eval ρ₂ ctx = m.eval ρ₁ ctx := by
  rcases m with ⟨base, idx, disp⟩
  unfold fastMapAddr Addr.eval; dsimp only
  cases base with
  | none =>
      simp only [Option.map_none]
      cases idx with
      | none => rfl
      | some p =>
          rcases p with ⟨x, s⟩
          simp only [Option.map_some]
          rw [h x (hlt x (by simp [Addr.uses]))]
  | some b =>
      cases b with
      | ctx =>
          simp only [Option.map_some, fastMapBase]
          cases idx with
          | none => rfl
          | some p =>
              rcases p with ⟨x, s⟩
              simp only [Option.map_some]
              rw [h x (hlt x (by simp [Addr.uses]))]
      | v xb =>
          simp only [Option.map_some, fastMapBase]
          rw [h xb (hlt xb (by simp [Addr.uses, Lir.Base.uses]))]
          cases idx with
          | none => rfl
          | some p =>
              rcases p with ⟨x, s⟩
              simp only [Option.map_some]
              rw [h x (hlt x (by simp [Addr.uses]))]

private theorem rhs_eval_fast {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env}
    {mem : X86.Memory} {ctx : Word} (h : EnvRelFast paramSet off ρ₁ ρ₂) :
    ∀ {r : Rhs}, (∀ x ∈ r.uses, x < off) →
      (fastMapRhs paramSet off r).eval ρ₂ mem ctx = r.eval ρ₁ mem ctx
  | .arg a, hlt => arg_eval_fast h hlt
  | .bin o w a b, hlt => by
      simp only [fastMapRhs, Rhs.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .load w e m, hlt => by
      simp only [fastMapRhs, Rhs.eval, addr_eval_fast h hlt]
  | .addr m, hlt => addr_eval_fast h hlt
  | .select c w a b t f, hlt => by
      simp only [fastMapRhs, Rhs.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_fast h (a := t) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_fast h (a := f) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .test c w a b, hlt => by
      simp only [fastMapRhs, Rhs.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [Rhs.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [Rhs.uses, hx]))]
  | .bsr64 a, hlt => by
      simp only [fastMapRhs, Rhs.eval, arg_eval_fast h (a := a) hlt]

private theorem limb_eval_fast {paramSet : Src.NatSet} {off : VReg} {ρ₁ ρ₂ : Env}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) :
    ∀ {op : LimbOp}, (∀ x ∈ op.uses, x < off) → (fastMapLimb paramSet off op).eval ρ₂ = op.eval ρ₁
  | .mulWide64 a b, hlt => by
      simp only [fastMapLimb, LimbOp.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .divWide64 hi lo d, hlt => by
      simp only [fastMapLimb, LimbOp.eval,
        arg_eval_fast h (a := hi) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := lo) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := d) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .addCarry64 a b c, hlt => by
      simp only [fastMapLimb, LimbOp.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .subBorrow64 a b c, hlt => by
      simp only [fastMapLimb, LimbOp.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]
  | .mulAddCarry64 a b acc c, hlt => by
      simp only [fastMapLimb, LimbOp.eval,
        arg_eval_fast h (a := a) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := b) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := acc) (fun x hx => hlt x (by simp [LimbOp.uses, hx])),
        arg_eval_fast h (a := c) (fun x hx => hlt x (by simp [LimbOp.uses, hx]))]

private theorem stmt_exec_fast {paramSet : Src.NatSet} {off : VReg}
    {ρ₁ ρ₂ ρ₁' : Env} {mem mem' : X86.Memory} {ctx : Word}
    (h : EnvRelFast paramSet off ρ₁ ρ₂) :
    ∀ {s : Stmt}, (∀ x ∈ s.uses, x < off) → (∀ x ∈ s.defs, x < off) →
      s.exec ρ₁ mem ctx = some (ρ₁', mem') →
      ∃ ρ₂', (fastMapStmt paramSet off s).exec ρ₂ mem ctx = some (ρ₂', mem') ∧
        EnvRelFast paramSet off ρ₁' ρ₂'
  | .assign x r, hu, hd, hex => by
      simp only [fastMapStmt, Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hex ⊢
      obtain ⟨v, hv, rfl, rfl⟩ := hex
      refine ⟨ρ₂.insert (fastMapReg paramSet off x) v, ⟨v, ?_, rfl, rfl⟩,
        envRelFast_insert h (hd x (by simp [Stmt.defs])) v⟩
      rw [rhs_eval_fast h hu]; exact hv
  | .limb r1 r2 op, hu, hd, hex => by
      simp only [fastMapStmt, Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hex ⊢
      obtain ⟨⟨v1, v2⟩, hv, rfl, rfl⟩ := hex
      refine ⟨(ρ₂.insert (fastMapReg paramSet off r1) v1).insert (fastMapReg paramSet off r2) v2,
        ⟨(v1, v2), ?_, rfl, rfl⟩,
        envRelFast_insert (envRelFast_insert h (hd r1 (by simp [Stmt.defs])) v1)
          (hd r2 (by simp [Stmt.defs])) v2⟩
      rw [limb_eval_fast h hu]; exact hv
  | .store w m a, hu, _, hex => by
      simp only [fastMapStmt, Stmt.exec] at hex ⊢
      rw [addr_eval_fast h (fun x hx => hu x (by simp [Stmt.uses, hx])),
          arg_eval_fast h (a := a) (fun x hx => hu x (by simp [Stmt.uses, hx]))]
      cases hm : m.eval ρ₁ ctx with
      | none => simp [hm] at hex
      | some addr =>
          cases ha : a.eval ρ₁ with
          | none => simp [hm, ha] at hex
          | some v =>
              simp only [hm, ha, bind, Option.bind] at hex ⊢
              cases hw : mem.write? w addr v with
              | error e => simp [hw] at hex
              | ok m2 =>
                  simp only [hw, Option.some.injEq, Prod.mk.injEq] at hex ⊢
                  obtain ⟨rfl, rfl⟩ := hex
                  exact ⟨ρ₂, ⟨rfl, rfl⟩, h⟩
  | .call _ _ _, _, _, hex => by simp [Stmt.exec] at hex

/-! ## Dispatch block execution (`step_dispBody`) -/

private theorem step_dispBody_aux {q : Program} {F' : Func} {fi lbl : Nat} {dispBlk : Block}
    {mem : X86.Memory} {ctx : Word} {d₂ : List VReg} {rest₂ : List Frame}
    (hqfi : q.funcs[fi]? = some F') (hdisp : F'.blocks[lbl]? = some dispBlk) :
    ∀ (regs : List Nat) (k : Nat) (accReg nextReg : Nat) (bound : Nat) (ρ : Env),
      k ≤ dispBlk.body.size →
      dispBlk.body.toList.drop k = (buildDispAndChainAux accReg nextReg regs).1 →
      bound ≤ nextReg →
      ρ[accReg]?.isSome = true →
      (∀ r ∈ regs, r < nextReg ∧ ρ[r]?.isSome = true) →
      ∃ ρ' vFinal,
        Sem.Star (semStep q) { mem, ctx, stack := ⟨fi, lbl, k, ρ, d₂⟩ :: rest₂ } 0
          { mem, ctx, stack := ⟨fi, lbl, dispBlk.body.size, ρ', d₂⟩ :: rest₂ } ∧
        (∀ z < bound, ρ'[z]? = ρ[z]?) ∧
        ρ'[(buildDispAndChainAux accReg nextReg regs).2]? = some vFinal
  | [], k, accReg, _, _, ρ, hkle, hdrop, _, hacc, _ => by
      simp only [buildDispAndChainAux] at hdrop ⊢
      have hkeq : k = dispBlk.body.size := by
        have := congrArg List.length hdrop
        simp only [List.length_drop, Array.length_toList, List.length_nil] at this; omega
      cases hga : ρ[accReg]? with
      | none => simp [hga] at hacc
      | some v => exact ⟨ρ, v, hkeq ▸ Sem.Star.refl _, fun _ _ => rfl, hga⟩
  | r :: rest, k, accReg, nextReg, bound, ρ, hkle, hdrop, hbound, hacc, hregs => by
      simp only [buildDispAndChainAux] at hdrop ⊢
      have hlen : dispBlk.body.size - k = ((buildDispAndChainAux nextReg (nextReg + 1) rest).1).length + 1 := by
        have := congrArg List.length hdrop
        simp only [List.length_drop, Array.length_toList, List.length_cons] at this; exact this
      have hklt : k < dispBlk.body.size := by omega
      have hget : dispBlk.body[k]'hklt = .assign nextReg (.bin .and .w64 (.v accReg) (.v r)) := by
        have h1 : (dispBlk.body.toList.drop k)[0]? = some (.assign nextReg (.bin .and .w64 (.v accReg) (.v r))) := by
          rw [hdrop]; rfl
        rw [List.getElem?_drop, Nat.add_zero, Array.getElem?_toList, Array.getElem?_eq_getElem hklt] at h1
        exact Option.some.inj h1
      have hdrop1 : dispBlk.body.toList.drop (k + 1) = (buildDispAndChainAux nextReg (nextReg + 1) rest).1 := by
        rw [← List.drop_drop, hdrop]; rfl
      cases hva : ρ[accReg]? with
      | none => simp [hva] at hacc
      | some va =>
          have hrInfo := hregs r (by simp)
          cases hvr : ρ[r]? with
          | none => simp [hvr] at hrInfo
          | some vr =>
              let ρ1 : Env := ρ.insert nextReg (X86.Width.w64.truncate (va &&& vr))
              have hx : (Stmt.assign nextReg (.bin .and .w64 (.v accReg) (.v r))).exec ρ mem ctx =
                  some (ρ1, mem) := by
                simp [Stmt.exec, Rhs.eval, Arg.eval, BinOp.eval, hva, hvr, ρ1]
              have hstep1 : step q { mem, ctx, stack := ⟨fi, lbl, k, ρ, d₂⟩ :: rest₂ } =
                  .next { mem, ctx, stack := ⟨fi, lbl, k + 1, ρ1, d₂⟩ :: rest₂ } false :=
                step_stmt (fr := ⟨fi, lbl, k, ρ, d₂⟩) hqfi hdisp hklt hget rfl hx
              have hacc1 : ρ1[nextReg]?.isSome = true := by
                rw [show ρ1[nextReg]? = some (X86.Width.w64.truncate (va &&& vr)) from env_insert_self _ _ _]
                rfl
              have hregs1 : ∀ r' ∈ rest, r' < nextReg + 1 ∧ ρ1[r']?.isSome = true := by
                intro r' hr'
                obtain ⟨hlt', his'⟩ := hregs r' (by simp [hr'])
                refine ⟨Nat.lt_succ_of_lt hlt', ?_⟩
                rw [show ρ1[r']? = ρ[r']? from env_insert_ne _ _ (Nat.ne_of_gt hlt')]; exact his'
              obtain ⟨ρ', vFinal, hstar, hpres, hfin⟩ :=
                step_dispBody_aux hqfi hdisp rest (k + 1) nextReg (nextReg + 1) bound ρ1
                  (by omega) hdrop1 (by omega) hacc1 hregs1
              refine ⟨ρ', vFinal, Sem.Star.free (by rw [semStep_next]; exact hstep1) hstar, ?_, hfin⟩
              intro z hz
              rw [hpres z hz]
              exact env_insert_ne _ _ (by omega)

private theorem step_dispBody {q : Program} {F' : Func} {fi lbl : Nat} {dispBlk : Block}
    {mem : X86.Memory} {ctx : Word} {d₂ : List VReg} {rest₂ : List Frame}
    (hqfi : q.funcs[fi]? = some F') (hdisp : F'.blocks[lbl]? = some dispBlk)
    {regs : List Nat} {andBase : Nat} {bound : Nat} {ρ : Env}
    (hne : regs ≠ [])
    (hbody : dispBlk.body.toList = (buildDispAndChain regs andBase).1)
    (hbound : bound ≤ andBase)
    (hregs : ∀ r ∈ regs, r < andBase ∧ ρ[r]?.isSome = true) :
    ∃ ρ' vFinal,
      Sem.Star (semStep q) { mem, ctx, stack := ⟨fi, lbl, 0, ρ, d₂⟩ :: rest₂ } 0
        { mem, ctx, stack := ⟨fi, lbl, dispBlk.body.size, ρ', d₂⟩ :: rest₂ } ∧
      (∀ z < bound, ρ'[z]? = ρ[z]?) ∧
      ρ'[(buildDispAndChain regs andBase).2]? = some vFinal := by
  cases regs with
  | nil => exact absurd rfl hne
  | cons r0 rest =>
      cases rest with
      | nil =>
          simp only [buildDispAndChain] at hbody ⊢
          have hsz : dispBlk.body.size = 0 := by
            have := congrArg List.length hbody; simpa using this
          have hr0 := hregs r0 (by simp)
          cases hg : ρ[r0]? with
          | none => simp [hg] at hr0
          | some v =>
              refine ⟨ρ, v, ?_, fun _ _ => rfl, hg⟩
              rw [hsz]; exact Sem.Star.refl _
      | cons r1 rs =>
          simp only [buildDispAndChain] at hbody ⊢
          exact step_dispBody_aux hqfi hdisp (r1 :: rs) 0 r0 andBase bound ρ
            (Nat.zero_le _) (by simpa using hbody) hbound (hregs r0 (by simp)).2
            (fun r hr => hregs r (by simp [hr]))

/-! ## Block lookup lemmas for `buildVersionedOddFuncEntry` -/

private def slowBlk (blk : Block) : Block :=
  { blk with
    term := blk.term.setEdges (blk.term.edges.map fun e => { e with target := e.target + 1 })
    cold := true }

private def fastBlk (paramSet : Src.NatSet) (off M : Nat) (blk : Block) : Block :=
  { params := blk.params.map (fastMapReg paramSet off)
    body := blk.body.map (fastMapStmt paramSet off)
    term := fastMapTerm paramSet off (M + 1) blk.term
    cold := blk.cold }

private theorem buildVFunc_blocks_0 (F : Func) (oddParams : List VReg) (off : VReg) :
    let (dispBody, testReg) := buildDispAndChain oddParams (2 * off)
    (buildVersionedOddFuncEntry F oddParams off).blocks[0]? = some
      { params := []
        body := dispBody.toArray
        term := .br .tnz .w64 (.v testReg) (.imm 1)
          { target := F.blocks.size + 1, args := [] } { target := 1, args := [] }
        cold := false } := by
  simp [buildVersionedOddFuncEntry]

private theorem buildVFunc_blocks_slow (F : Func) (oddParams : List VReg) (off : VReg)
    {b : Label} {blk : Block} (hb : F.blocks[b]? = some blk) :
    (buildVersionedOddFuncEntry F oddParams off).blocks[b + 1]? = some (slowBlk blk) := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hb
  unfold buildVersionedOddFuncEntry slowBlk
  dsimp only
  simp only [List.getElem?_toArray, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem hlt]
  rfl

private theorem buildVFunc_blocks_fast (F : Func) (oddParams : List VReg) (off : VReg)
    {b : Label} {blk : Block} (hb : F.blocks[b]? = some blk) :
    (buildVersionedOddFuncEntry F oddParams off).blocks[b + F.blocks.size + 1]? =
      some (fastBlk (Src.NatSet.ofList F.params) off F.blocks.size blk) := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hb
  unfold buildVersionedOddFuncEntry fastBlk
  dsimp only
  have hidx : b + F.blocks.size + 1 = (b + F.blocks.size) + 1 := rfl
  rw [hidx]
  simp only [List.getElem?_toArray, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, Array.length_toList, Nat.add_sub_cancel, List.getElem?_map,
    Array.getElem?_toList, Array.getElem?_eq_getElem hlt]
  rfl

/-! ## Simulation relation (`VFuncTailRel`, `VFuncHeadRel`, `VFuncStateRel`) -/

private inductive VFuncTailRel (F : Func) (fi : FunId) (off : VReg) : Frame → Frame → Prop
  | other {fr : Frame} (hne : fr.fn ≠ fi) : VFuncTailRel F fi off fr fr
  | slow {fr₁ fr₂ : Frame}
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hlt : fr₁.label < F.blocks.size)
      (hl₂ : fr₂.label = fr₁.label + 1)
      (hp : fr₂.pos = fr₁.pos)
      (hd : fr₂.dsts = fr₁.dsts)
      (hdlt : ∀ x ∈ fr₁.dsts, x < off)
      (henv : EnvRelSlow off fr₁.env fr₂.env) :
      VFuncTailRel F fi off fr₁ fr₂
  | fast {fr₁ fr₂ : Frame}
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hlt : fr₁.label < F.blocks.size)
      (hl₂ : fr₂.label = fr₁.label + F.blocks.size + 1)
      (hp : fr₂.pos = fr₁.pos)
      (hd : fr₂.dsts = fr₁.dsts.map (fastMapReg (Src.NatSet.ofList F.params) off))
      (hdlt : ∀ x ∈ fr₁.dsts, x < off)
      (henv : EnvRelFast (Src.NatSet.ofList F.params) off fr₁.env fr₂.env) :
      VFuncTailRel F fi off fr₁ fr₂

private inductive VFuncHeadRel (F : Func) (fi : FunId) (off : VReg) : Frame → Frame → Prop
  | tail {fr₁ fr₂ : Frame} (h : VFuncTailRel F fi off fr₁ fr₂) : VFuncHeadRel F fi off fr₁ fr₂
  | entry {fr₁ : Frame}
      (hfn : fr₁.fn = fi)
      (hl : fr₁.label = 0) (hp : fr₁.pos = 0)
      (hd : fr₁.dsts = [])
      (hdom : ∀ x, fr₁.env[x]?.isSome = true → x ∈ F.params)
      (hpdef : ∀ x ∈ F.params, fr₁.env[x]?.isSome = true) :
      VFuncHeadRel F fi off fr₁ fr₁

private inductive VFuncRestRel (F : Func) (fi : FunId) (off : VReg) :
    List Frame → List Frame → Prop
  | nil : VFuncRestRel F fi off [] []
  | cons {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
      (hfr : VFuncTailRel F fi off fr₁ fr₂)
      (hrest : VFuncRestRel F fi off rest₁ rest₂) :
      VFuncRestRel F fi off (fr₁ :: rest₁) (fr₂ :: rest₂)

private def VFuncStateRel (F : Func) (fi : FunId) (off : VReg) (s₁ s₂ : State) : Prop :=
  s₂.mem = s₁.mem ∧ s₂.ctx = s₁.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => True
  | fr₁ :: rest₁, fr₂ :: rest₂ =>
      VFuncHeadRel F fi off fr₁ fr₂ ∧ VFuncRestRel F fi off rest₁ rest₂
  | _, _ => False

/-! ## `enter` correspondence -/

private theorem vfunc_enter_rel {p q : Program} {F : Func} {fi g : FunId}
    {oddParams : List VReg} {off : VReg}
    (hpfi : p.funcs[fi]? = some F)
    (hq : q = { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams off) })
    {args : List Word} {fr₁ : Frame}
    (he₁ : enter p g args = some fr₁) :
    enter q g args = some fr₁ ∧ VFuncHeadRel F fi off fr₁ fr₁ := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  unfold enter at he₁ ⊢
  by_cases hgf : g = fi
  · subst hgf
    rw [hpfi] at he₁
    have hqfi : q.funcs[g]? = some (buildVersionedOddFuncEntry F oddParams off) := by
      rw [hq]; simp [hfiLt]
    rw [hqfi]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at he₁ ⊢
    obtain ⟨ρ, hbp, rfl⟩ := he₁
    have hpar : (buildVersionedOddFuncEntry F oddParams off).params = F.params := rfl
    refine ⟨⟨ρ, by rw [hpar]; exact hbp, rfl⟩, VFuncHeadRel.entry rfl rfl rfl rfl ?_ ?_⟩
    · intro x hx
      rcases bindParams_dom (∅ : Env) F.params args ρ hbp x hx with hmem | hemp
      · exact hmem
      · rw [env_empty] at hemp; simp at hemp
    · exact bindParams_mem_some (∅ : Env) F.params args ρ hbp
  · have hqg : q.funcs[g]? = p.funcs[g]? := by
      rw [hq]; simp [Array.getElem?_setIfInBounds, Ne.symm hgf]
    rw [hqg]
    refine ⟨he₁, VFuncHeadRel.tail (VFuncTailRel.other ?_)⟩
    cases hpg : p.funcs[g]? with
    | none => rw [hpg] at he₁; cases he₁
    | some G =>
        rw [hpg] at he₁
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at he₁
        obtain ⟨_, _, rfl⟩ := he₁
        exact hgf

/-! ## Single-step correspondence for tail frames (`other` / `slow` / `fast`) -/

private theorem takeEdge_slow {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    {s₁ s₁' : State} {tick : Bool} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {ρ₁ ρ₂ : Env} {e : Edge}
    (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
    (hl₂ : fr₂.label = fr₁.label + 1)
    (hd : fr₂.dsts = fr₁.dsts) (hdlt : ∀ x ∈ fr₁.dsts, x < off)
    (henv : EnvRelSlow off ρ₁ ρ₂)
    (hrest : VFuncRestRel F fi off rest₁ rest₂)
    (heTgt : 0 < e.target ∧ e.target < F.blocks.size)
    (heUses : ∀ a ∈ e.args, ∀ x ∈ a.uses, x < off)
    (ht : takeEdge F s₁ fr₁ rest₁ ρ₁ e = .next s₁' tick) :
    ∃ s₂', takeEdge (buildVersionedOddFuncEntry F oddParams off)
      { mem := s₁.mem, ctx := s₁.ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ₂
      { e with target := e.target + 1 } = .next s₂' tick ∧
      VFuncStateRel F fi off s₁' s₂' := by
  unfold takeEdge at ht ⊢
  cases htb : F.blocks[e.target]? with
  | none => simp [htb] at ht
  | some tBlk =>
      rw [htb] at ht
      have htb2 := buildVFunc_blocks_slow F oddParams off htb
      rw [htb2]; dsimp only [slowBlk]
      rw [evalArgs_slow henv heUses]
      cases hev : evalArgs ρ₁ e.args with
      | none => simp [hev] at ht
      | some vals =>
          rw [hev] at ht; dsimp only at ht ⊢
          cases hbp : bindParams ρ₁ tBlk.params vals with
          | none => simp [hbp] at ht
          | some ρ₁' =>
              rw [hbp] at ht; dsimp only at ht
              obtain ⟨ρ₂', hbp2, hrel'⟩ := bindParams_slow tBlk.params vals henv hbp
              rw [hbp2]; dsimp only
              simp only [Step.next.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              have htick : decide (e.target + 1 ≤ fr₂.label) = decide (e.target ≤ fr₁.label) := by
                rw [hl₂]; simp
              rw [htick]
              refine ⟨_, rfl, rfl, rfl,
                VFuncHeadRel.tail (VFuncTailRel.slow hfn₁ hfn₂ heTgt.2 rfl rfl hd hdlt hrel'), hrest⟩

private theorem takeEdge_fast {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    (hf : VFuncFacts F oddParams off)
    {s₁ s₁' : State} {tick : Bool} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {ρ₁ ρ₂ : Env} {e : Edge}
    (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
    (hl₂ : fr₂.label = fr₁.label + F.blocks.size + 1)
    (hd : fr₂.dsts = fr₁.dsts.map (fastMapReg (Src.NatSet.ofList F.params) off))
    (hdlt : ∀ x ∈ fr₁.dsts, x < off)
    (henv : EnvRelFast (Src.NatSet.ofList F.params) off ρ₁ ρ₂)
    (hrest : VFuncRestRel F fi off rest₁ rest₂)
    (heTgt : 0 < e.target ∧ e.target < F.blocks.size)
    (heUses : ∀ a ∈ e.args, ∀ x ∈ a.uses, x < off)
    (ht : takeEdge F s₁ fr₁ rest₁ ρ₁ e = .next s₁' tick) :
    ∃ s₂', takeEdge (buildVersionedOddFuncEntry F oddParams off)
      { mem := s₁.mem, ctx := s₁.ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ₂
      { target := e.target + (F.blocks.size + 1),
        args := e.args.map (fastMapArg (Src.NatSet.ofList F.params) off) } = .next s₂' tick ∧
      VFuncStateRel F fi off s₁' s₂' := by
  unfold takeEdge at ht ⊢
  cases htb : F.blocks[e.target]? with
  | none => simp [htb] at ht
  | some tBlk =>
      rw [htb] at ht
      have htb2 := buildVFunc_blocks_fast F oddParams off htb
      have heqIdx : e.target + (F.blocks.size + 1) = e.target + F.blocks.size + 1 :=
        (Nat.add_assoc e.target F.blocks.size 1).symm
      rw [heqIdx, htb2]; dsimp only [fastBlk]
      rw [evalArgs_fast henv heUses]
      cases hev : evalArgs ρ₁ e.args with
      | none => simp [hev] at ht
      | some vals =>
          rw [hev] at ht; dsimp only at ht ⊢
          cases hbp : bindParams ρ₁ tBlk.params vals with
          | none => simp [hbp] at ht
          | some ρ₁' =>
              rw [hbp] at ht; dsimp only at ht
              have htRegs := hf.hBlkRegsLt e.target heTgt.2
              have htEq : F.blocks[e.target]'(heTgt.2) = tBlk := by
                have := Array.getElem?_eq_getElem heTgt.2
                rw [htb] at this; exact (Option.some.inj this).symm
              rw [htEq] at htRegs
              unfold blockRegsLt at htRegs
              simp only [Bool.and_eq_true] at htRegs
              obtain ⟨ρ₂', hbp2, hrel'⟩ := bindParams_fast tBlk.params vals
                (listLt_mem htRegs.1.1.1.1) henv hbp
              rw [hbp2]; dsimp only
              simp only [Step.next.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              have htick : decide (e.target + F.blocks.size + 1 ≤ fr₂.label) =
                  decide (e.target ≤ fr₁.label) := by
                rw [hl₂]; simp
              rw [htick]
              refine ⟨_, rfl, rfl, rfl,
                VFuncHeadRel.tail (VFuncTailRel.fast hfn₁ hfn₂ heTgt.2 rfl rfl hd hdlt hrel'), hrest⟩

private theorem edgeUses_mem {t : Term} {off : VReg}
    (h : listLt off t.edgeUses = true) :
    ∀ e ∈ t.edges, ∀ a ∈ e.args, ∀ x ∈ a.uses, x < off := by
  intro e he a ha x hx
  apply listLt_mem h
  unfold Term.edgeUses
  exact List.mem_flatMap.2 ⟨e, he, List.mem_flatMap.2 ⟨a, ha, hx⟩⟩

private theorem ret_caller_step {F : Func} {fi : FunId} {off : VReg}
    {c₁ c₂ : Frame} {vals : List Word} {ρ₁' : Env}
    (hc : VFuncTailRel F fi off c₁ c₂)
    (hbp : bindParams c₁.env c₁.dsts vals = some ρ₁') :
    ∃ ρ₂', bindParams c₂.env c₂.dsts vals = some ρ₂' ∧
      VFuncHeadRel F fi off { c₁ with env := ρ₁', dsts := [] } { c₂ with env := ρ₂', dsts := [] } := by
  cases hc with
  | other hne =>
      exact ⟨ρ₁', hbp, VFuncHeadRel.tail (VFuncTailRel.other hne)⟩
  | slow hfn₁ hfn₂ hlt hl₂ hp hd _ henv =>
      rw [hd]
      obtain ⟨ρ₂', hbp2, hrel'⟩ := bindParams_slow c₁.dsts vals henv hbp
      exact ⟨ρ₂', hbp2, VFuncHeadRel.tail (VFuncTailRel.slow hfn₁ hfn₂ hlt hl₂ hp rfl (by simp) hrel')⟩
  | fast hfn₁ hfn₂ hlt hl₂ hp hd hdlt henv =>
      rw [hd]
      obtain ⟨ρ₂', hbp2, hrel'⟩ := bindParams_fast c₁.dsts vals hdlt henv hbp
      exact ⟨ρ₂', hbp2, VFuncHeadRel.tail (VFuncTailRel.fast hfn₁ hfn₂ hlt hl₂ hp rfl (by simp) hrel')⟩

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
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]

private theorem step_ge_br {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {c : Cond} {w : Width} {a b : Arg} {t e : Edge} {va vb : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .br c w a b t e)
    (ha : a.eval fr.env = some va) (hb' : b.eval fr.env = some vb) :
    step p { mem, ctx, stack := fr :: rest } =
      takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env (if c.holds w va vb then t else e) := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]; dsimp only; rw [ha, hb']

private theorem step_ge_brOvf {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {o : Ovf} {x : VReg} {a b : Arg} {ok ovf : Edge} {va vb : Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .brOvf o x a b ok ovf)
    (ha : a.eval fr.env = some va) (hb' : b.eval fr.env = some vb) :
    step p { mem, ctx, stack := fr :: rest } =
      takeEdge F { mem, ctx, stack := fr :: rest } fr rest (fr.env.insert x (o.eval va vb).1)
        (if (o.eval va vb).2 then ovf else ok) := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]; dsimp only; rw [ha, hb']

private theorem step_ge_ret_caller {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr caller : Frame} {rest : List Frame} {as : List Arg} {vals : List Word} {ρ : Env}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .ret as)
    (hev : evalArgs fr.env as = some vals) (hbp : bindParams caller.env caller.dsts vals = some ρ) :
    step p { mem, ctx, stack := fr :: caller :: rest } =
      .next { mem, ctx, stack := { caller with env := ρ, dsts := [] } :: rest } false := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]; dsimp only; rw [hev]; dsimp only; rw [hbp]

private theorem step_ge_ret_done {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {as : List Arg} {vals : List Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .ret as)
    (hev : evalArgs fr.env as = some vals) :
    step p { mem, ctx, stack := [fr] } = .done vals mem := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]; dsimp only; rw [hev]

private theorem step_ge_tail {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr callee : Frame} {rest : List Frame} {g : FunId} {as : List Arg} {vals : List Word}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .tail g as)
    (hev : evalArgs fr.env as = some vals) (hent : enter p g vals = some callee) :
    step p { mem, ctx, stack := fr :: rest } = .next { mem, ctx, stack := callee :: rest } true := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]; dsimp only; rw [hev]; simp [hent]

private theorem step_ge_fail {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame} {fl : Sem.Resource}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .fail fl) :
    step p { mem, ctx, stack := fr :: rest } = .fail fl := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]

private theorem step_ge_trap {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame}
    (hf : p.funcs[fr.fn]? = some F) (hb : F.blocks[fr.label]? = some B)
    (hpos : ¬fr.pos < B.body.size) (ht : B.term = .trap) :
    step p { mem, ctx, stack := fr :: rest } = .trap := by
  unfold step; dsimp only; rw [hf]; dsimp only; rw [hb]; dsimp only; rw [dif_neg hpos, ht]

private theorem step_tail_next {p q : Program} {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    (hpfi : p.funcs[fi]? = some F)
    (hf : VFuncFacts F oddParams off)
    (hq : q = { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams off) })
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {s₁' : State} {tick : Bool}
    (hfr : VFuncTailRel F fi off fr₁ fr₂)
    (hrest : VFuncRestRel F fi off rest₁ rest₂)
    (hs : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' tick) :
    ∃ s₂', step q { mem, ctx, stack := fr₂ :: rest₂ } = .next s₂' tick ∧
      VFuncStateRel F fi off s₁' s₂' := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildVersionedOddFuncEntry F oddParams off) := by
    rw [hq]; simp [hfiLt]
  cases hfr with
  | other hne =>
      have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by
        rw [hq]; simp [Array.getElem?_setIfInBounds, Ne.symm hne]
      unfold step at hs; dsimp only at hs
      cases hpg : p.funcs[fr₁.fn]? with
      | none => rw [hpg] at hs; dsimp only at hs; cases hs
      | some G =>
          rw [hpg] at hs; dsimp only at hs
          cases hblk : G.blocks[fr₁.label]? with
          | none => rw [hblk] at hs; dsimp only at hs; cases hs
          | some blk =>
              rw [hblk] at hs; dsimp only at hs
              by_cases hpos : fr₁.pos < blk.body.size
              · rw [dif_pos hpos] at hs
                cases hst : blk.body[fr₁.pos] with
                | call rs g as =>
                    rw [hst] at hs; dsimp only at hs
                    cases hev : evalArgs fr₁.env as with
                    | none => rw [hev] at hs; simp at hs
                    | some vals =>
                        rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                        cases hent : enter p g vals with
                        | none => rw [hent] at hs; cases hs
                        | some callee =>
                            rw [hent] at hs; simp only [Step.next.injEq] at hs
                            obtain ⟨rfl, rfl⟩ := hs
                            obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                            exact ⟨_, step_call (hqg.trans hpg) hblk hpos hst hev hent2,
                              rfl, rfl, hcalRel, .cons (VFuncTailRel.other hne) hrest⟩
                | assign x rhs =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        exact ⟨_, step_stmt (hqg.trans hpg) hblk hpos hst rfl hex,
                          rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.other hne), hrest⟩
                | limb r1 r2 op =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        exact ⟨_, step_stmt (hqg.trans hpg) hblk hpos hst rfl hex,
                          rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.other hne), hrest⟩
                | store w m a =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.store w m a).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        exact ⟨_, step_stmt (hqg.trans hpg) hblk hpos hst rfl hex,
                          rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.other hne), hrest⟩
              · rw [dif_neg hpos] at hs
                have hte : ∀ (ρ : Env) (e : Edge),
                    takeEdge G { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ e = .next s₁' tick →
                    ∃ s₂', takeEdge G { mem, ctx, stack := fr₁ :: rest₂ } fr₁ rest₂ ρ e = .next s₂' tick ∧
                      VFuncStateRel F fi off s₁' s₂' := by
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
                              exact ⟨_, rfl, rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.other hne), hrest⟩
                cases ht : blk.term with
                | jump e =>
                    rw [ht] at hs; dsimp only at hs
                    obtain ⟨s₂', hte2, hrel'⟩ := hte fr₁.env e hs
                    exact ⟨s₂', by rw [step_ge_jump (hqg.trans hpg) hblk hpos ht]; exact hte2, hrel'⟩
                | br c w a b' t f =>
                    rw [ht] at hs; dsimp only at hs
                    cases ha : a.eval fr₁.env with
                    | none => simp [ha] at hs
                    | some va =>
                        cases hb : b'.eval fr₁.env with
                        | none => simp [ha, hb] at hs
                        | some vb =>
                            rw [ha, hb] at hs; dsimp only at hs
                            obtain ⟨s₂', hte2, hrel'⟩ := hte fr₁.env _ hs
                            exact ⟨s₂', by rw [step_ge_br (hqg.trans hpg) hblk hpos ht ha hb]; exact hte2, hrel'⟩
                | brOvf o x a b' ok ovf =>
                    rw [ht] at hs; dsimp only at hs
                    cases ha : a.eval fr₁.env with
                    | none => simp [ha] at hs
                    | some va =>
                        cases hb : b'.eval fr₁.env with
                        | none => simp [ha, hb] at hs
                        | some vb =>
                            rw [ha, hb] at hs; dsimp only at hs
                            obtain ⟨s₂', hte2, hrel'⟩ := hte _ _ hs
                            exact ⟨s₂', by rw [step_ge_brOvf (hqg.trans hpg) hblk hpos ht ha hb]; exact hte2, hrel'⟩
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
                            | some ρ₁' =>
                                rw [hbp] at hs; simp only [Step.next.injEq] at hs
                                obtain ⟨rfl, rfl⟩ := hs
                                obtain ⟨ρ₂', hbp2, hhead'⟩ := ret_caller_step hc hbp
                                exact ⟨_, step_ge_ret_caller (hqg.trans hpg) hblk hpos ht hev hbp2,
                                  rfl, rfl, hhead', hr⟩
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
                            obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                            exact ⟨_, step_ge_tail (hqg.trans hpg) hblk hpos ht hev hent2,
                              rfl, rfl, hcalRel, hrest⟩
                | fail _ => rw [ht] at hs; cases hs
                | trap => rw [ht] at hs; cases hs
  | slow hfn₁ hfn₂ hlt hl₂ hp hd hdlt henv =>
      have hblk : F.blocks[fr₁.label]? = some F.blocks[fr₁.label] := Array.getElem?_eq_getElem hlt
      have hblk2 := buildVFunc_blocks_slow F oddParams off hblk
      have hbRegs := hf.hBlkRegsLt fr₁.label hlt
      unfold blockRegsLt at hbRegs
      simp only [Bool.and_eq_true, List.all_eq_true] at hbRegs
      obtain ⟨⟨⟨⟨_, hBodyRegs⟩, htUses⟩, _⟩, htEdgeUses⟩ := hbRegs
      have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
      have hqfi' : q.funcs[fr₂.fn]? = some (buildVersionedOddFuncEntry F oddParams off) := hfn₂ ▸ hqfi
      have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
          some (slowBlk F.blocks[fr₁.label]) := hl₂ ▸ hblk2
      unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs; rw [hblk] at hs; dsimp only at hs
      by_cases hpos : fr₁.pos < F.blocks[fr₁.label].body.size
      · rw [dif_pos hpos] at hs
        have hpos2 : fr₂.pos < (slowBlk F.blocks[fr₁.label]).body.size := hp ▸ hpos
        have hsRegs := hBodyRegs F.blocks[fr₁.label].body[fr₁.pos] (Array.getElem_mem_toList hpos)
        have hsU := listLt_mem hsRegs.1
        have hsD := listLt_mem hsRegs.2
        cases hst : F.blocks[fr₁.label].body[fr₁.pos] with
        | call rs g as =>
            rw [hst] at hs hsU hsD; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                cases hent : enter p g vals with
                | none => rw [hent] at hs; cases hs
                | some callee =>
                    rw [hent] at hs; simp only [Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                    have hev2 : evalArgs fr₂.env as = some vals := by
                      rw [evalArgs_slow henv (fun a ha x hx => hsU x (by simp [Stmt.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                    have hst2 : (slowBlk F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 = .call rs g as := by
                      simpa [slowBlk, hp] using hst
                    exact ⟨_, step_call hqfi' hblk2' hpos2 hst2 hev2 hent2,
                      rfl, rfl, hcalRel,
                      .cons (VFuncTailRel.slow hfn₁ hfn₂ hlt hl₂ (by simp [hp]) rfl hsD henv) hrest⟩
        | assign x rhs =>
            rw [hst] at hs hsU; dsimp only at hs
            cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_slow henv hsU hex
                have hst2 : (slowBlk F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 = .assign x rhs := by
                  simpa [slowBlk, hp] using hst
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.slow hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
        | limb r1 r2 op =>
            rw [hst] at hs hsU; dsimp only at hs
            cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_slow henv hsU hex
                have hst2 : (slowBlk F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 = .limb r1 r2 op := by
                  simpa [slowBlk, hp] using hst
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.slow hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
        | store w m a =>
            rw [hst] at hs hsU; dsimp only at hs
            cases hex : (Stmt.store w m a).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_slow henv hsU hex
                have hst2 : (slowBlk F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 = .store w m a := by
                  simpa [slowBlk, hp] using hst
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.slow hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
      · rw [dif_neg hpos] at hs
        have hpos2 : ¬fr₂.pos < (slowBlk F.blocks[fr₁.label]).body.size := hp ▸ hpos
        have hEd := hf.hBlkEdges fr₁.label hlt
        have hEU := edgeUses_mem htEdgeUses
        have hTU := listLt_mem htUses
        cases ht : F.blocks[fr₁.label].term with
        | jump e =>
            rw [ht] at hs hEd hEU
            obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_slow hfn₁ hfn₂ hl₂ hd hdlt henv hrest
              (hEd e (by simp [Term.edges])) (hEU e (by simp [Term.edges])) hs
            have ht2 : (slowBlk F.blocks[fr₁.label]).term = .jump { e with target := e.target + 1 } := by
              simp [slowBlk, ht, Term.edges, Term.setEdges]
            exact ⟨s₂', by rw [step_ge_jump hqfi' hblk2' hpos2 ht2]; exact hte2, hrel'⟩
        | br c w a b' t f =>
            rw [ht] at hs hEd hEU hTU; dsimp only at hs
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hs; cases hs
            | some va =>
                cases hb : b'.eval fr₁.env with
                | none => rw [ha, hb] at hs; cases hs
                | some vb =>
                    rw [ha, hb] at hs; dsimp only at hs
                    have ha2 : a.eval fr₂.env = some va := by
                      rw [arg_eval_slow henv (a := a) (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact ha
                    have hb2 : b'.eval fr₂.env = some vb := by
                      rw [arg_eval_slow henv (a := b') (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact hb
                    have ht2 : (slowBlk F.blocks[fr₁.label]).term =
                        .br c w a b' { t with target := t.target + 1 } { f with target := f.target + 1 } := by
                      simp [slowBlk, ht, Term.edges, Term.setEdges]
                    by_cases hc : c.holds w va vb
                    · simp only [hc, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_slow hfn₁ hfn₂ hl₂ hd hdlt henv hrest
                        (hEd t (by simp [Term.edges])) (hEU t (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_br hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hc, ↓reduceIte]; exact hte2, hrel'⟩
                    · simp only [hc, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_slow hfn₁ hfn₂ hl₂ hd hdlt henv hrest
                        (hEd f (by simp [Term.edges])) (hEU f (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_br hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hc, ↓reduceIte]; exact hte2, hrel'⟩
        | brOvf o x a b' ok ovf =>
            rw [ht] at hs hEd hEU hTU; dsimp only at hs
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hs; cases hs
            | some va =>
                cases hb : b'.eval fr₁.env with
                | none => rw [ha, hb] at hs; cases hs
                | some vb =>
                    rw [ha, hb] at hs; dsimp only at hs
                    have ha2 : a.eval fr₂.env = some va := by
                      rw [arg_eval_slow henv (a := a) (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact ha
                    have hb2 : b'.eval fr₂.env = some vb := by
                      rw [arg_eval_slow henv (a := b') (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact hb
                    have ht2 : (slowBlk F.blocks[fr₁.label]).term =
                        .brOvf o x a b' { ok with target := ok.target + 1 } { ovf with target := ovf.target + 1 } := by
                      simp [slowBlk, ht, Term.edges, Term.setEdges]
                    have henv' := envRelSlow_insert (x := x) henv (o.eval va vb).1
                    by_cases hcarry : (o.eval va vb).2 = true
                    · simp only [hcarry, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_slow hfn₁ hfn₂ hl₂ hd hdlt henv' hrest
                        (hEd ovf (by simp [Term.edges])) (hEU ovf (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_brOvf hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hcarry, ↓reduceIte]; exact hte2, hrel'⟩
                    · simp only [hcarry, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_slow hfn₁ hfn₂ hl₂ hd hdlt henv' hrest
                        (hEd ok (by simp [Term.edges])) (hEU ok (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_brOvf hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hcarry, ↓reduceIte]; exact hte2, hrel'⟩
        | ret as =>
            rw [ht] at hs hTU; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; dsimp only at hs
                have hev2 : evalArgs fr₂.env as = some vals := by
                  rw [evalArgs_slow henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                have ht2 : (slowBlk F.blocks[fr₁.label]).term = .ret as := by
                  simp [slowBlk, ht, Term.edges, Term.setEdges]
                cases hrest with
                | nil => cases hs
                | cons hc hr =>
                    rename_i c₁ c₂ r₁ r₂
                    dsimp only at hs
                    cases hbp : bindParams c₁.env c₁.dsts vals with
                    | none => simp [hbp] at hs
                    | some ρ₁' =>
                        rw [hbp] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hbp2, hhead'⟩ := ret_caller_step hc hbp
                        exact ⟨_, step_ge_ret_caller hqfi' hblk2' hpos2 ht2 hev2 hbp2, rfl, rfl, hhead', hr⟩
        | tail g as =>
            rw [ht] at hs hTU; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                cases hent : enter p g vals with
                | none => rw [hent] at hs; cases hs
                | some callee =>
                    rw [hent] at hs; simp only [Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                    have hev2 : evalArgs fr₂.env as = some vals := by
                      rw [evalArgs_slow henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                    have ht2 : (slowBlk F.blocks[fr₁.label]).term = .tail g as := by
                      simp [slowBlk, ht, Term.edges, Term.setEdges]
                    exact ⟨_, step_ge_tail hqfi' hblk2' hpos2 ht2 hev2 hent2, rfl, rfl, hcalRel, hrest⟩
        | fail _ => rw [ht] at hs; cases hs
        | trap => rw [ht] at hs; cases hs
  | fast hfn₁ hfn₂ hlt hl₂ hp hd hdlt henv =>
      let paramSet := Src.NatSet.ofList F.params
      have hblk : F.blocks[fr₁.label]? = some F.blocks[fr₁.label] := Array.getElem?_eq_getElem hlt
      have hblk2 := buildVFunc_blocks_fast F oddParams off hblk
      have hbRegs := hf.hBlkRegsLt fr₁.label hlt
      unfold blockRegsLt at hbRegs
      simp only [Bool.and_eq_true, List.all_eq_true] at hbRegs
      obtain ⟨⟨⟨⟨_, hBodyRegs⟩, htUses⟩, htDefs⟩, htEdgeUses⟩ := hbRegs
      have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
      have hqfi' : q.funcs[fr₂.fn]? = some (buildVersionedOddFuncEntry F oddParams off) := hfn₂ ▸ hqfi
      have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
          some (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]) := hl₂ ▸ hblk2
      unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs; rw [hblk] at hs; dsimp only at hs
      by_cases hpos : fr₁.pos < F.blocks[fr₁.label].body.size
      · rw [dif_pos hpos] at hs
        have hpos2 : fr₂.pos < (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body.size := by
          simpa [fastBlk, hp] using hpos
        have hsRegs := hBodyRegs F.blocks[fr₁.label].body[fr₁.pos] (Array.getElem_mem_toList hpos)
        have hsU := listLt_mem hsRegs.1
        have hsD := listLt_mem hsRegs.2
        cases hst : F.blocks[fr₁.label].body[fr₁.pos] with
        | call rs g as =>
            rw [hst] at hs hsU hsD; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                cases hent : enter p g vals with
                | none => rw [hent] at hs; cases hs
                | some callee =>
                    rw [hent] at hs; simp only [Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                    have hev2 : evalArgs fr₂.env (as.map (fastMapArg paramSet off)) = some vals := by
                      rw [evalArgs_fast henv (fun a ha x hx => hsU x (by simp [Stmt.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                    have hst2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 =
                        .call (rs.map (fastMapReg paramSet off)) g (as.map (fastMapArg paramSet off)) := by
                      simp only [fastBlk, Array.getElem_map]
                      have : F.blocks[fr₁.label].body[fr₂.pos]'(hp ▸ hpos) = .call rs g as := by simpa [hp] using hst
                      rw [this]; rfl
                    exact ⟨_, step_call hqfi' hblk2' hpos2 hst2 hev2 hent2,
                      rfl, rfl, hcalRel,
                      .cons (VFuncTailRel.fast hfn₁ hfn₂ hlt hl₂ (by simp [hp]) rfl hsD henv) hrest⟩
        | assign x rhs =>
            rw [hst] at hs hsU hsD; dsimp only at hs
            cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_fast henv hsU hsD hex
                have hst2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 =
                    fastMapStmt paramSet off (.assign x rhs) := by
                  simp only [fastBlk, Array.getElem_map]
                  have : F.blocks[fr₁.label].body[fr₂.pos]'(hp ▸ hpos) = .assign x rhs := by simpa [hp] using hst
                  rw [this]
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.fast hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
        | limb r1 r2 op =>
            rw [hst] at hs hsU hsD; dsimp only at hs
            cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_fast henv hsU hsD hex
                have hst2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 =
                    fastMapStmt paramSet off (.limb r1 r2 op) := by
                  simp only [fastBlk, Array.getElem_map]
                  have : F.blocks[fr₁.label].body[fr₂.pos]'(hp ▸ hpos) = .limb r1 r2 op := by simpa [hp] using hst
                  rw [this]
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.fast hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
        | store w m a =>
            rw [hst] at hs hsU hsD; dsimp only at hs
            cases hex : (Stmt.store w m a).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rcases pair with ⟨ρ₁', mem'⟩
                rw [hex] at hs; simp only [Step.next.injEq] at hs
                obtain ⟨rfl, rfl⟩ := hs
                obtain ⟨ρ₂', hex2, hrel'⟩ := stmt_exec_fast henv hsU hsD hex
                have hst2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body[fr₂.pos]'hpos2 =
                    fastMapStmt paramSet off (.store w m a) := by
                  simp only [fastBlk, Array.getElem_map]
                  have : F.blocks[fr₁.label].body[fr₂.pos]'(hp ▸ hpos) = .store w m a := by simpa [hp] using hst
                  rw [this]
                exact ⟨_, step_stmt hqfi' hblk2' hpos2 hst2 rfl hex2,
                  rfl, rfl, VFuncHeadRel.tail (VFuncTailRel.fast hfn₁ hfn₂ hlt hl₂ (by simp [hp]) hd hdlt hrel'), hrest⟩
      · rw [dif_neg hpos] at hs
        have hpos2 : ¬fr₂.pos < (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).body.size := by
          simpa [fastBlk, hp] using hpos
        have hEd := hf.hBlkEdges fr₁.label hlt
        have hEU := edgeUses_mem htEdgeUses
        have hTU := listLt_mem htUses
        have hTD := listLt_mem htDefs
        cases ht : F.blocks[fr₁.label].term with
        | jump e =>
            rw [ht] at hs hEd hEU
            obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_fast hf hfn₁ hfn₂ hl₂ hd hdlt henv hrest
              (hEd e (by simp [Term.edges])) (hEU e (by simp [Term.edges])) hs
            have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
                .jump { target := e.target + (F.blocks.size + 1), args := e.args.map (fastMapArg paramSet off) } := by
              simp [fastBlk, ht, fastMapTerm]
            exact ⟨s₂', by rw [step_ge_jump hqfi' hblk2' hpos2 ht2]; exact hte2, hrel'⟩
        | br c w a b' t f =>
            rw [ht] at hs hEd hEU hTU; dsimp only at hs
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hs; cases hs
            | some va =>
                cases hb : b'.eval fr₁.env with
                | none => rw [ha, hb] at hs; cases hs
                | some vb =>
                    rw [ha, hb] at hs; dsimp only at hs
                    have ha2 : (fastMapArg paramSet off a).eval fr₂.env = some va := by
                      rw [arg_eval_fast henv (a := a) (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact ha
                    have hb2 : (fastMapArg paramSet off b').eval fr₂.env = some vb := by
                      rw [arg_eval_fast henv (a := b') (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact hb
                    have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
                        .br c w (fastMapArg paramSet off a) (fastMapArg paramSet off b')
                          { target := t.target + (F.blocks.size + 1), args := t.args.map (fastMapArg paramSet off) }
                          { target := f.target + (F.blocks.size + 1), args := f.args.map (fastMapArg paramSet off) } := by
                      simp [fastBlk, ht, fastMapTerm]
                    by_cases hc : c.holds w va vb
                    · simp only [hc, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_fast hf hfn₁ hfn₂ hl₂ hd hdlt henv hrest
                        (hEd t (by simp [Term.edges])) (hEU t (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_br hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hc, ↓reduceIte]; exact hte2, hrel'⟩
                    · simp only [hc, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_fast hf hfn₁ hfn₂ hl₂ hd hdlt henv hrest
                        (hEd f (by simp [Term.edges])) (hEU f (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_br hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hc, ↓reduceIte]; exact hte2, hrel'⟩
        | brOvf o x a b' ok ovf =>
            rw [ht] at hs hEd hEU hTU hTD; dsimp only at hs
            cases ha : a.eval fr₁.env with
            | none => rw [ha] at hs; cases hs
            | some va =>
                cases hb : b'.eval fr₁.env with
                | none => rw [ha, hb] at hs; cases hs
                | some vb =>
                    rw [ha, hb] at hs; dsimp only at hs
                    have ha2 : (fastMapArg paramSet off a).eval fr₂.env = some va := by
                      rw [arg_eval_fast henv (a := a) (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact ha
                    have hb2 : (fastMapArg paramSet off b').eval fr₂.env = some vb := by
                      rw [arg_eval_fast henv (a := b') (fun x hx => hTU x (by simp [Term.uses, hx]))]; exact hb
                    have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
                        .brOvf o (fastMapReg paramSet off x) (fastMapArg paramSet off a) (fastMapArg paramSet off b')
                          { target := ok.target + (F.blocks.size + 1), args := ok.args.map (fastMapArg paramSet off) }
                          { target := ovf.target + (F.blocks.size + 1), args := ovf.args.map (fastMapArg paramSet off) } := by
                      simp [fastBlk, ht, fastMapTerm]
                    have henv' := envRelFast_insert henv (hTD x (by simp [Term.defs])) (o.eval va vb).1
                    by_cases hcarry : (o.eval va vb).2 = true
                    · simp only [hcarry, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_fast hf hfn₁ hfn₂ hl₂ hd hdlt henv' hrest
                        (hEd ovf (by simp [Term.edges])) (hEU ovf (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_brOvf hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hcarry, ↓reduceIte]; exact hte2, hrel'⟩
                    · simp only [hcarry, ↓reduceIte] at hs
                      obtain ⟨s₂', hte2, hrel'⟩ := takeEdge_fast hf hfn₁ hfn₂ hl₂ hd hdlt henv' hrest
                        (hEd ok (by simp [Term.edges])) (hEU ok (by simp [Term.edges])) hs
                      exact ⟨s₂', by rw [step_ge_brOvf hqfi' hblk2' hpos2 ht2 ha2 hb2]; simp only [hcarry, ↓reduceIte]; exact hte2, hrel'⟩
        | ret as =>
            rw [ht] at hs hTU; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; dsimp only at hs
                have hev2 : evalArgs fr₂.env (as.map (fastMapArg paramSet off)) = some vals := by
                  rw [evalArgs_fast henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
                    .ret (as.map (fastMapArg paramSet off)) := by
                  simp [fastBlk, ht, fastMapTerm]
                cases hrest with
                | nil => cases hs
                | cons hc hr =>
                    rename_i c₁ c₂ r₁ r₂
                    dsimp only at hs
                    cases hbp : bindParams c₁.env c₁.dsts vals with
                    | none => simp [hbp] at hs
                    | some ρ₁' =>
                        rw [hbp] at hs; simp only [Step.next.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        obtain ⟨ρ₂', hbp2, hhead'⟩ := ret_caller_step hc hbp
                        exact ⟨_, step_ge_ret_caller hqfi' hblk2' hpos2 ht2 hev2 hbp2, rfl, rfl, hhead', hr⟩
        | tail g as =>
            rw [ht] at hs hTU; dsimp only at hs
            cases hev : evalArgs fr₁.env as with
            | none => simp [hev] at hs
            | some vals =>
                rw [hev] at hs; simp only [Option.bind_eq_bind, Option.bind_some] at hs
                cases hent : enter p g vals with
                | none => rw [hent] at hs; cases hs
                | some callee =>
                    rw [hent] at hs; simp only [Step.next.injEq] at hs
                    obtain ⟨rfl, rfl⟩ := hs
                    obtain ⟨hent2, hcalRel⟩ := vfunc_enter_rel hpfi hq hent
                    have hev2 : evalArgs fr₂.env (as.map (fastMapArg paramSet off)) = some vals := by
                      rw [evalArgs_fast henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
                    have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
                        .tail g (as.map (fastMapArg paramSet off)) := by
                      simp [fastBlk, ht, fastMapTerm]
                    exact ⟨_, step_ge_tail hqfi' hblk2' hpos2 ht2 hev2 hent2, rfl, rfl, hcalRel, hrest⟩
        | fail _ => rw [ht] at hs; cases hs
        | trap => rw [ht] at hs; cases hs

private theorem step_done_inv {p : Program} {mem m : X86.Memory} {ctx : Word}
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
          · rw [dif_pos hpos] at hs
            cases hst : B.body[fr.pos] with
            | call rs g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.store w m' a).exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dif_neg hpos] at hs
            cases ht : B.term with
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil =>
                        simp only [Step.done.injEq] at hs
                        obtain ⟨rfl, rfl⟩ := hs
                        exact ⟨F, B, as, rfl, hblk, hpos, ht, hev, rfl, rfl⟩
                    | cons c r =>
                        dsimp only at hs
                        cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | jump e => rw [ht] at hs; exact absurd hs takeEdge_ne_done
            | br c w a b' t f =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_done
            | brOvf o x a b' ok ovf =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_done
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ => rw [ht] at hs; cases hs
            | trap => rw [ht] at hs; cases hs

private theorem step_fail_inv {p : Program} {mem : X86.Memory} {ctx : Word}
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
          · rw [dif_pos hpos] at hs
            cases hst : B.body[fr.pos] with
            | call rs g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.store w m' a).exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dif_neg hpos] at hs
            cases ht : B.term with
            | fail fl' =>
                rw [ht] at hs; simp only [Step.fail.injEq] at hs; subst hs
                exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump e => rw [ht] at hs; exact absurd hs takeEdge_ne_fail
            | br c w a b' t f =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_fail
            | brOvf o x a b' ok ovf =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_fail
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r =>
                        dsimp only at hs
                        cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | trap => rw [ht] at hs; cases hs

private theorem step_trap_inv {p : Program} {mem : X86.Memory} {ctx : Word}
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
          · rw [dif_pos hpos] at hs
            cases hst : B.body[fr.pos] with
            | call rs g as =>
                rw [hst] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | assign x rhs =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.assign x rhs).exec fr.env mem ctx <;> simp [hex] at hs
            | limb r1 r2 op =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.limb r1 r2 op).exec fr.env mem ctx <;> simp [hex] at hs
            | store w m' a =>
                rw [hst] at hs; dsimp only at hs
                cases hex : (Stmt.store w m' a).exec fr.env mem ctx <;> simp [hex] at hs
          · rw [dif_neg hpos] at hs
            cases ht : B.term with
            | trap => exact ⟨F, B, rfl, hblk, hpos, ht⟩
            | jump e => rw [ht] at hs; exact absurd hs takeEdge_ne_trap
            | br c w a b' t f =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_trap
            | brOvf o x a b' ok ovf =>
                rw [ht] at hs; dsimp only at hs
                cases ha : a.eval fr.env <;> cases hb : b'.eval fr.env <;> simp [ha, hb] at hs
                exact absurd hs takeEdge_ne_trap
            | ret as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs; dsimp only at hs
                    cases rest with
                    | nil => simp at hs
                    | cons c r =>
                        dsimp only at hs
                        cases hbp : bindParams c.env c.dsts vals <;> simp [hbp] at hs
            | tail g as =>
                rw [ht] at hs; dsimp only at hs
                cases hev : evalArgs fr.env as with
                | none => simp [hev] at hs
                | some vals =>
                    rw [hev] at hs
                    cases hent : enter p g vals <;> simp [hent] at hs
            | fail _ => rw [ht] at hs; cases hs

private theorem step_tail_final {p q : Program} {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    (hpfi : p.funcs[fi]? = some F)
    (hf : VFuncFacts F oddParams off)
    (hq : q = { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams off) })
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {r : Sem.Result (List Word × X86.Memory)}
    (hfr : VFuncTailRel F fi off fr₁ fr₂)
    (hrest : VFuncRestRel F fi off rest₁ rest₂)
    (hfin : Sem.Final (semStep p { mem, ctx, stack := fr₁ :: rest₁ }) r)
    (hns : r ≠ .stuck) :
    Sem.Final (semStep q { mem, ctx, stack := fr₂ :: rest₂ }) r := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildVersionedOddFuncEntry F oddParams off) := by
    rw [hq]; simp [hfiLt]
  have hFinalOfStep : ∀ {s₂ : State},
      (∀ vs m, step p { mem, ctx, stack := fr₁ :: rest₁ } = .done vs m → step q s₂ = .done vs m) →
      (∀ fl, step p { mem, ctx, stack := fr₁ :: rest₁ } = .fail fl → step q s₂ = .fail fl) →
      (step p { mem, ctx, stack := fr₁ :: rest₁ } = .trap → step q s₂ = .trap) →
      Sem.Final (semStep q s₂) r := by
    intro s₂ hD hF hT
    cases hst : step p { mem, ctx, stack := fr₁ :: rest₁ } with
    | next _ _ => rw [semStep_next.2 hst] at hfin; cases hfin
    | stuck =>
        have : semStep p { mem, ctx, stack := fr₁ :: rest₁ } = .stuck := by
          simp [semStep, Step.toSem, hst]
        rw [this] at hfin; cases hfin; exact absurd rfl hns
    | done vs m =>
        rw [semStep_done.2 hst] at hfin; cases hfin
        rw [semStep_done.2 (hD vs m hst)]; exact .done
    | fail fl =>
        rw [semStep_fail.2 hst] at hfin; cases hfin
        rw [semStep_fail.2 (hF fl hst)]; exact .fail
    | trap =>
        rw [semStep_trap.2 hst] at hfin; cases hfin
        rw [semStep_trap.2 (hT hst)]; exact .trap
  apply hFinalOfStep
  · intro vs m hs
    obtain ⟨G, B, as, hpg, hblk, hpos, ht, hev, hrestNil, rfl⟩ := step_done_inv hs
    subst hrestNil
    cases hrest
    cases hfr with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by
          rw [hq]; simp [Array.getElem?_setIfInBounds, Ne.symm hne]
        exact step_ge_ret_done (hqg.trans hpg) hblk hpos ht hev
    | slow hfn₁ hfn₂ hlt hl₂ hp _ _ henv =>
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (slowBlk F.blocks[fr₁.label]) := hl₂ ▸ buildVFunc_blocks_slow F oddParams off hblk
        have hbRegs := hf.hBlkRegsLt fr₁.label hlt
        unfold blockRegsLt at hbRegs; simp only [Bool.and_eq_true] at hbRegs
        have hTU := listLt_mem hbRegs.1.1.2
        rw [ht] at hTU
        have hev2 : evalArgs fr₂.env as = some vs := by
          rw [evalArgs_slow henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
        have ht2 : (slowBlk F.blocks[fr₁.label]).term = .ret as := by
          simp [slowBlk, ht, Term.edges, Term.setEdges]
        exact step_ge_ret_done (hfn₂ ▸ hqfi) hblk2' (hp ▸ hpos) ht2 hev2
    | fast hfn₁ hfn₂ hlt hl₂ hp _ _ henv =>
        let paramSet := Src.NatSet.ofList F.params
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]) :=
          hl₂ ▸ buildVFunc_blocks_fast F oddParams off hblk
        have hbRegs := hf.hBlkRegsLt fr₁.label hlt
        unfold blockRegsLt at hbRegs; simp only [Bool.and_eq_true] at hbRegs
        have hTU := listLt_mem hbRegs.1.1.2
        rw [ht] at hTU
        have hev2 : evalArgs fr₂.env (as.map (fastMapArg paramSet off)) = some vs := by
          rw [evalArgs_fast henv (fun a ha x hx => hTU x (by simp [Term.uses, Lir.argsUses]; exact ⟨a, ha, hx⟩))]; exact hev
        have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term =
            .ret (as.map (fastMapArg paramSet off)) := by
          simp [fastBlk, ht, fastMapTerm]
        exact step_ge_ret_done (hfn₂ ▸ hqfi) hblk2' (by simpa [fastBlk, hp] using hpos) ht2 hev2
  · intro fl hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := step_fail_inv hs
    cases hfr with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by
          rw [hq]; simp [Array.getElem?_setIfInBounds, Ne.symm hne]
        exact step_ge_fail (hqg.trans hpg) hblk hpos ht
    | slow hfn₁ hfn₂ hlt hl₂ hp _ _ _ =>
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (slowBlk F.blocks[fr₁.label]) := hl₂ ▸ buildVFunc_blocks_slow F oddParams off hblk
        have ht2 : (slowBlk F.blocks[fr₁.label]).term = .fail fl := by
          simp [slowBlk, ht, Term.edges, Term.setEdges]
        exact step_ge_fail (hfn₂ ▸ hqfi) hblk2' (hp ▸ hpos) ht2
    | fast hfn₁ hfn₂ hlt hl₂ hp _ _ _ =>
        let paramSet := Src.NatSet.ofList F.params
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]) :=
          hl₂ ▸ buildVFunc_blocks_fast F oddParams off hblk
        have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term = .fail fl := by
          simp [fastBlk, ht, fastMapTerm]
        exact step_ge_fail (hfn₂ ▸ hqfi) hblk2' (by simpa [fastBlk, hp] using hpos) ht2
  · intro hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := step_trap_inv hs
    cases hfr with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by
          rw [hq]; simp [Array.getElem?_setIfInBounds, Ne.symm hne]
        exact step_ge_trap (hqg.trans hpg) hblk hpos ht
    | slow hfn₁ hfn₂ hlt hl₂ hp _ _ _ =>
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (slowBlk F.blocks[fr₁.label]) := hl₂ ▸ buildVFunc_blocks_slow F oddParams off hblk
        have ht2 : (slowBlk F.blocks[fr₁.label]).term = .trap := by
          simp [slowBlk, ht, Term.edges, Term.setEdges]
        exact step_ge_trap (hfn₂ ▸ hqfi) hblk2' (hp ▸ hpos) ht2
    | fast hfn₁ hfn₂ hlt hl₂ hp _ _ _ =>
        let paramSet := Src.NatSet.ofList F.params
        have hFG : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi))
        subst G
        have hB : B = F.blocks[fr₁.label] := Option.some.inj (hblk.symm.trans (Array.getElem?_eq_getElem hlt))
        subst B
        have hblk2' : (buildVersionedOddFuncEntry F oddParams off).blocks[fr₂.label]? =
            some (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]) :=
          hl₂ ▸ buildVFunc_blocks_fast F oddParams off hblk
        have ht2 : (fastBlk paramSet off F.blocks.size F.blocks[fr₁.label]).term = .trap := by
          simp [fastBlk, ht, fastMapTerm]
        exact step_ge_trap (hfn₂ ▸ hqfi) hblk2' (by simpa [fastBlk, hp] using hpos) ht2

/-! ## Dispatch helper: from `entry` to a `tail` frame in 0 ticks -/

private theorem entry_to_tail {p q : Program} {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    (hpfi : p.funcs[fi]? = some F)
    (hf : VFuncFacts F oddParams off)
    (hq : q = { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams off) })
    {mem : X86.Memory} {ctx : Word} {fr₁ : Frame} {rest₂ : List Frame}
    (hfn : fr₁.fn = fi) (hl : fr₁.label = 0) (hp : fr₁.pos = 0) (hd : fr₁.dsts = [])
    (hdom : ∀ x, fr₁.env[x]?.isSome = true → x ∈ F.params)
    (hpdef : ∀ x ∈ F.params, fr₁.env[x]?.isSome = true) :
    ∃ fr₂', Sem.Star (semStep q) { mem, ctx, stack := fr₁ :: rest₂ } 0
      { mem, ctx, stack := fr₂' :: rest₂ } ∧ VFuncTailRel F fi off fr₁ fr₂' := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildVersionedOddFuncEntry F oddParams off) := by
    rw [hq]; simp [hfiLt]
  have hdisp0 := buildVFunc_blocks_0 F oddParams off
  generalize hdc : buildDispAndChain oddParams (2 * off) = dc at hdisp0
  rcases dc with ⟨dispBody, testReg⟩
  dsimp only at hdisp0
  let dispBlk : Block :=
    { params := []
      body := dispBody.toArray
      term := .br .tnz .w64 (.v testReg) (.imm 1)
        { target := F.blocks.size + 1, args := [] } { target := 1, args := [] }
      cold := false }
  have hdisp0' : (buildVersionedOddFuncEntry F oddParams off).blocks[0]? = some dispBlk := hdisp0
  have hregs : ∀ r ∈ oddParams, r < 2 * off ∧ fr₁.env[r]?.isSome = true := by
    intro r hr
    have hm := hf.hOddIn r hr
    exact ⟨Nat.lt_of_lt_of_le (hf.hParamsLt r hm) (Nat.le_mul_of_pos_left off (by decide)), hpdef r hm⟩
  obtain ⟨ρ', vFinal, hstarDisp, hpres, hfin⟩ :=
    step_dispBody (mem := mem) (ctx := ctx) (d₂ := []) (rest₂ := rest₂) hqfi hdisp0' hf.hne
      (by simp [dispBlk, hdc]) (Nat.le_refl (2 * off)) hregs
  rw [hdc] at hfin; dsimp only at hfin
  let dispFr : Frame := ⟨fi, 0, dispBlk.body.size, ρ', []⟩
  have hbrStep : step q { mem, ctx, stack := dispFr :: rest₂ } =
      takeEdge (buildVersionedOddFuncEntry F oddParams off)
        { mem, ctx, stack := dispFr :: rest₂ } dispFr rest₂ ρ'
        (if Cond.tnz.holds .w64 vFinal 1 then { target := F.blocks.size + 1, args := [] }
         else { target := 1, args := [] }) :=
    step_ge_br hqfi hdisp0' (Nat.lt_irrefl _) rfl (by simp [dispFr, Arg.eval, hfin]) rfl
  obtain ⟨b0, hb0, hb0p⟩ := hf.hb0
  have hfrEq : fr₁ = ⟨fi, 0, 0, fr₁.env, []⟩ := by
    cases fr₁; simp only at hfn hl hp hd; subst hfn hl hp hd; rfl
  cases hcond : Cond.tnz.holds .w64 vFinal 1 with
  | true =>
    simp only [hcond, ↓reduceIte] at hbrStep
    have hfb := buildVFunc_blocks_fast F oddParams off hb0
    have hfb' : (buildVersionedOddFuncEntry F oddParams off).blocks[F.blocks.size + 1]? =
        some (fastBlk (Src.NatSet.ofList F.params) off F.blocks.size b0) := by
      simpa using hfb
    have hbrNext : step q { mem, ctx, stack := dispFr :: rest₂ } =
        .next { mem, ctx, stack := ⟨fi, F.blocks.size + 1, 0, ρ', []⟩ :: rest₂ } false := by
      rw [hbrStep]; unfold takeEdge; rw [hfb']; simp [dispFr, fastBlk, hb0p, evalArgs, bindParams]
    have hstar0 : Sem.Star (semStep q) { mem, ctx, stack := fr₁ :: rest₂ } 0
        { mem, ctx, stack := ⟨fi, F.blocks.size + 1, 0, ρ', []⟩ :: rest₂ } := by
      rw [hfrEq]
      exact hstarDisp.trans (Sem.Star.free (semStep_next.2 hbrNext) (Sem.Star.refl _))
    have henvFast : EnvRelFast (Src.NatSet.ofList F.params) off fr₁.env ρ' := by
      intro x hx
      rw [hpres (fastMapReg (Src.NatSet.ofList F.params) off x) (fastMapReg_lt hx)]
      unfold fastMapReg
      cases hc : (Src.NatSet.ofList F.params).contains x with
      | true => rfl
      | false =>
          have hnx : x ∉ F.params := (natSet_ofList_contains_false F.params x).1 hc
          have h1 : fr₁.env[x]? = none := by
            cases hg : fr₁.env[x]? with
            | none => rfl
            | some v => exact absurd (hdom x (by simp [hg])) hnx
          have h2 : fr₁.env[off + x]? = none := by
            cases hg : fr₁.env[off + x]? with
            | none => rfl
            | some v =>
                have := hf.hParamsLt (off + x) (hdom (off + x) (by simp [hg]))
                dsimp only [VReg] at *
                omega
          simp [h1, h2]
    exact ⟨⟨fi, F.blocks.size + 1, 0, ρ', []⟩, hstar0,
      VFuncTailRel.fast hfn rfl (hl ▸ hf.hM) (by simp [hl]) (by simp [hp]) (by simp [hd]) (by simp [hd]) henvFast⟩
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbrStep
    have hsb := buildVFunc_blocks_slow F oddParams off hb0
    have hbrNext : step q { mem, ctx, stack := dispFr :: rest₂ } =
        .next { mem, ctx, stack := ⟨fi, 1, 0, ρ', []⟩ :: rest₂ } false := by
      rw [hbrStep]; unfold takeEdge; rw [hsb]; simp [dispFr, slowBlk, hb0p, evalArgs, bindParams]
    have hstar0 : Sem.Star (semStep q) { mem, ctx, stack := fr₁ :: rest₂ } 0
        { mem, ctx, stack := ⟨fi, 1, 0, ρ', []⟩ :: rest₂ } := by
      rw [hfrEq]
      exact hstarDisp.trans (Sem.Star.free (semStep_next.2 hbrNext) (Sem.Star.refl _))
    have henvSlow : EnvRelSlow off fr₁.env ρ' := fun x hx =>
      hpres x (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left off (by decide)))
    exact ⟨⟨fi, 1, 0, ρ', []⟩, hstar0,
      VFuncTailRel.slow hfn rfl (hl ▸ hf.hM) (by simp [hl]) (by simp [hp]) (by simp [hd]) (by simp [hd]) henvSlow⟩

/-! ## Main `Sem.Forward` theorem for `versionOddFuncSite` -/

private theorem star_of_next {q : Program} {s s' : State} {b : Bool}
    (h : step q s = .next s' b) :
    Sem.Star (semStep q) s b.toNat s' :=
  Sem.Star.single (semStep_next.2 h)

private theorem versionOddFuncSite_forward {p q : Program} {F : Func} {fi : FunId}
    {oddParams : List VReg} {off : VReg}
    (hpfi : p.funcs[fi]? = some F)
    (hok : versionOddFuncOk F oddParams off = true)
    (hq : q = { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams off) }) :
    Sem.Forward (semStep p) (semStep q) Eq (VFuncStateRel F fi off) := by
  have hf := vfuncFacts_of_ok hok
  refine ⟨?_, ?_⟩
  · -- next
    intro s₁ s₁' s₂ b hrel hsem
    have hs := semStep_next.1 hsem
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hst⟩
    cases st₁ with
    | nil => simp [step] at hs
    | cons fr₁ rest₁ =>
        cases st₂ with
        | nil => exact False.elim hst
        | cons fr₂ rest₂ =>
            obtain ⟨hhead, hrest⟩ := hst
            cases hhead with
            | tail htail =>
                obtain ⟨s₂', hqstep, hrel'⟩ := step_tail_next hpfi hf hq htail hrest hs
                exact .inl ⟨b.toNat, s₂', star_of_next hqstep, Nat.le_refl _, hrel'⟩
            | entry hfn hl hp hd hdom hpdef =>
                obtain ⟨fr₂', hstar0, htail⟩ := entry_to_tail hpfi hf hq hfn hl hp hd hdom hpdef
                obtain ⟨s₂', hqstep, hrel'⟩ := step_tail_next hpfi hf hq htail hrest hs
                exact .inl ⟨b.toNat, s₂', by simpa using hstar0.trans (star_of_next hqstep),
                  Nat.le_refl _, hrel'⟩
  · -- final
    intro s₁ s₂ r hrel hfin hns
    rcases s₁ with ⟨mem₁, ctx₁, st₁⟩
    rcases s₂ with ⟨mem₂, ctx₂, st₂⟩
    rcases hrel with ⟨rfl, rfl, hst⟩
    cases st₁ with
    | nil =>
        have : semStep p { mem := mem₂, ctx := ctx₂, stack := [] } = .stuck := by
          simp [semStep, step, Step.toSem]
        rw [this] at hfin; cases hfin; exact absurd rfl hns
    | cons fr₁ rest₁ =>
        cases st₂ with
        | nil => exact False.elim hst
        | cons fr₂ rest₂ =>
            obtain ⟨hhead, hrest⟩ := hst
            cases hhead with
            | tail htail =>
                have hfin2 := step_tail_final hpfi hf hq htail hrest hfin hns
                exact .inl ⟨0, _, r, Sem.Star.refl _, hfin2, Sem.Result.Refines.refl (fun _ => rfl)⟩
            | entry hfn hl hp hd hdom hpdef =>
                obtain ⟨fr₂', hstar0, htail⟩ := entry_to_tail hpfi hf hq hfn hl hp hd hdom hpdef
                have hfin2 := step_tail_final hpfi hf hq htail hrest hfin hns
                exact .inl ⟨0, _, r, hstar0, hfin2, Sem.Result.Refines.refl (fun _ => rfl)⟩

/-! ## Public `versionOddFuncSite` theorems -/

/-- **Single-site odd-entry function versioning simulation**:
`versionOddFuncSite p fi oddParams = some q` simulates `p` with exact
value/memory equality and identity clock map `id`. -/
theorem versionOddFuncSite_sim {p q : Program} {fi : FunId} {oddParams : List VReg}
    (hver : versionOddFuncSite p fi oddParams = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  unfold versionOddFuncSite at hver
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at hver; cases hver
  | some F =>
      rw [hpfi] at hver; dsimp only at hver
      split at hver
      · rename_i hok
        cases hver
        have hfwd := versionOddFuncSite_forward hpfi hok rfl
        cases hinit1 : Lir.State.initial p args mem ctx with
        | none =>
            have hinit2 : Lir.State.initial
                { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)) }
                args mem ctx = none := by
              unfold Lir.State.initial at hinit1 ⊢
              cases he1 : enter p p.main args with
              | some fr₁ => simp [he1] at hinit1
              | none =>
                  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
                  have he2 : enter
                      { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)) }
                      p.main args = none := by
                    unfold enter at he1 ⊢
                    by_cases hm : p.main = fi
                    · subst hm
                      have hget : (p.funcs.set! p.main (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)))[p.main]? =
                          some (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)) := by
                        simp [hfiLt]
                      rw [hpfi] at he1
                      rw [hget]
                      simpa [buildVersionedOddFuncEntry] using he1
                    · have hget : (p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)))[p.main]? =
                          p.funcs[p.main]? := by
                        simp [Ne.symm hm]
                      rw [hget]
                      exact he1
                  rw [he2]; rfl
            refine ⟨fun k _ => ⟨0, by simp [eval, hinit1, hinit2]; exact .stuck⟩,
              fun k hk => by simp [eval, hinit1] at hk⟩
        | some s₁ =>
            simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.some.injEq] at hinit1
            obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
            obtain ⟨hent₂, hhead⟩ := vfunc_enter_rel hpfi rfl hent₁
            have hinit2 : Lir.State.initial
                { p with funcs := p.funcs.set! fi (buildVersionedOddFuncEntry F oddParams (nextFreshVReg F)) }
                args mem ctx = some { mem := mem, ctx := ctx, stack := [fr₁] } := by
              unfold Lir.State.initial; rw [hent₂]; rfl
            have hrel0 : VFuncStateRel F fi (nextFreshVReg F)
                { mem := mem, ctx := ctx, stack := [fr₁] }
                { mem := mem, ctx := ctx, stack := [fr₁] } :=
              ⟨rfl, rfl, hhead, .nil⟩
            exact hfwd.sim hrel0
              (runs_eval (by unfold Lir.State.initial; rw [hent₁]; rfl))
              (runs_eval hinit2)
      · cases hver

theorem versionOddFuncSiteChecked_wellFormed {p : Program} {fi : FunId} {oddParams : List VReg}
    (hwf : p.wellFormed = true) :
    (versionOddFuncSiteChecked p fi oddParams).1.wellFormed = true := by
  unfold versionOddFuncSiteChecked
  cases versionOddFuncSite p fi oddParams with
  | none => exact hwf
  | some q =>
      dsimp only
      split
      · rename_i hok; simp [hwf] at hok; exact hok
      · exact hwf

theorem versionOddFuncSiteChecked_sim (p : Program) (fi : FunId) (oddParams : List VReg)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (versionOddFuncSiteChecked p fi oddParams).1 k args mem ctx) := by
  unfold versionOddFuncSiteChecked
  cases hv : versionOddFuncSite p fi oddParams with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some q =>
      dsimp only
      split
      · exact versionOddFuncSite_sim hv args mem ctx
      · exact Sem.Sim.refl (fun _ => rfl) _

end IxCC.Lir.Opt
