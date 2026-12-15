import IxCC.Xv.Validate.Proof.RowChecks

/-!
# One instruction

The validator's transfer for one instruction is sound for its Xl image
(the per-instruction step of `Validate.sound`): if the abstract state
agrees with the Xv environment and the Xl locations before, and Xv runs the
instruction, then Xl runs the substituted instruction with the same memory
and the new abstract state agrees afterwards (`stepInst_sound`, calls
aside, which `Proof.Sound` handles with frames). An edit is a move whose
source holds a known value (`stepEdit_sound`), and a `jcc` producer runs
with the same flags (`stepJcc_sound`).
-/

namespace IxCC.Xv.Validate

open IxCC.Lir (VReg Word Env Operand Kind Pos Con)
open IxCC.Xv.Xl (placeL xlLocs xlNamed xlCells xlFree xlTable WriteOk)
open IxCC.Xv

/-- The Xl locations as a valuation. -/
abbrev XlVal (regs : Xl.Regs) (fr : Xl.Frame) : Loc → Option Word := Xl.read regs fr

@[simp] theorem kind_use_beq_use : (Kind.use == Kind.use) = true := rfl
@[simp] theorem kind_use_beq_define : (Kind.use == Kind.define) = false := rfl
@[simp] theorem kind_define_beq_use : (Kind.define == Kind.use) = false := rfl
@[simp] theorem kind_define_beq_define : (Kind.define == Kind.define) = true := rfl

/-! ## Generic operands -/

set_option linter.unusedSimpArgs false in
theorem stepOperands_ok {c : Ctx} {a a' : AState} {ops : List (Operand VReg)} {ls : List Loc}
    {row : Bool} (h : stepOperands c a ops ls row = .ok a') :
    ops.length = ls.length ∧ operandCode c (ops.zip ls) row = none ∧
      usesHold a (ops.zip ls) = true ∧ a' = a.define (defsOfPairs (ops.zip ls)) [] := by
  unfold stepOperands at h
  cases h1 : (ops.length == ls.length) <;>
    simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, reduceCtorEq] at h
  cases h2 : operandCode c (ops.zip ls) row <;> simp only [h2] at h
  · cases h3 : usesHold a (ops.zip ls) <;>
      simp only [h3, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceCtorEq, Except.ok.injEq, Bool.not_true, Bool.not_false] at h
    exact ⟨by simpa using h1, rfl, rfl, h.symm⟩
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem zip_pairs (ops : List (Operand (VReg × Loc))) :
    (ops.map (opMap Prod.fst)).zip (ops.map (·.v.2)) = pairsOf ops := List.zip_map'

theorem defsOfPairs_pairs {bs : List (Bound (VReg × Loc))} {z : Bool} :
    defsOfPairs (pairsOf (boundOperands bs z)) = bs.flatMap Bound.defs := by
  unfold defsOfPairs
  rw [defsOf_pairs, ← boundDefs_v z 0]
  unfold pairsOf
  rw [List.map_map]
  rfl

/-- An instruction's rows under the validator's operand checks. -/
theorem rows_sound {c : Ctx} {a a' : AState} {parts : List (X86.Op × List (Bound (VReg × Loc)))} {z : Bool}
    (hv : stepOperands c a ((boundOperands (parts.flatMap Prod.snd) z).map (opMap Prod.fst))
      ((boundOperands (parts.flatMap Prod.snd) z).map (·.v.2)) true = .ok a')
    (hshape : ∀ q ∈ parts, ∃ defs args, bindRow q.1 defs args = some q.2)
    (hstack : ∀ q ∈ parts, (X86.desc q.1).stack = .none)
    (hvec : ∀ q ∈ parts, (X86.desc q.1).vecSem = none)
    (hwide : ∀ q ∈ parts, ∀ i ∈ (X86.desc q.1).implicit, i.role.reads = true ∨ Wide i.width)
    (hnarrow : ∀ q ∈ parts, ∀ b ∈ q.2, b.narrowOutput = true → z = true ∧ parts.getLast? = some q)
    (honly : ∀ q ∈ parts.dropLast, q.2.flatMap Bound.defs = [])
    {ρ ρ' : Env} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    {flags : X86.ByteEval.Flags}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.fst))) ρ mem ctx =
      some (ρ', mem', flags)) :
    ∃ regs' fr', Xl.execBound (parts.map fun q => (q.1, q.2.map (Bound.map Prod.snd))) regs fr mem ctx z =
        some (regs', fr', mem', flags) ∧ regs'.size = 16 ∧ Xl.Frame.SameCtl fr fr' ∧
      a'.Agree ρ' (Xl.read regs' fr') := by
  obtain ⟨-, hcode, hholds, rfl⟩ := stepOperands_ok hv
  rw [zip_pairs] at hcode hholds ⊢
  have hops := operandCode_none hcode
  have hf := rowFacts_of_checks hin hshape hstack hvec hwide hnarrow honly hops
  have hagree' : ∀ u ∈ (parts.flatMap Prod.snd).flatMap Bound.uses,
      ∃ w, ρ[u.1]? = some w ∧ Xl.read regs fr u.2 = some w := by
    intro u hu
    obtain ⟨o, -, rfl, hp⟩ := use_pair (z := z) hu
    have := List.all_eq_true.1 hholds _ hp
    exact hagree.holds (by simpa using this)
  obtain ⟨regs', fr', hxl, hs, hctl, hdefs, hρ, hℓ⟩ := execBound_sim hf hsize hagree' hxv
  refine ⟨regs', fr', hxl, hs, hctl, ?_⟩
  rw [defsOfPairs_pairs]
  exact hagree.define (fun v l h => hdefs (v, l) h) hρ (fun l hl _ => hℓ l hl)

/-! ## Pairing an instruction with its locations -/

theorem Inst.map_eq_op {pi : Inst (VReg × Loc)} {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    (h : pi.map Prod.fst = .op o defs args) :
    ∃ pd pa, pi = .op o pd pa ∧ pd.map Prod.fst = defs ∧ pa.map (XArg.map Prod.fst) = args := by
  cases pi <;> simp [Inst.map] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem Inst.map_eq_fused {pi : Inst (VReg × Loc)} {p c : X86.Op} {defs : List VReg}
    {pargs cargs : List (XArg VReg)} (h : pi.map Prod.fst = .fused p pargs c defs cargs) :
    ∃ ppa pd pca, pi = .fused p ppa c pd pca ∧ ppa.map (XArg.map Prod.fst) = pargs ∧
      pd.map Prod.fst = defs ∧ pca.map (XArg.map Prod.fst) = cargs := by
  cases pi <;> simp [Inst.map] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem bindRow_pair {o : X86.Op} {pd : List (VReg × Loc)} {pa : List (XArg (VReg × Loc))}
    {bs : List (Bound VReg)} (h : bindRow o (pd.map Prod.fst) (pa.map (XArg.map Prod.fst)) = some bs) :
    ∃ pbs, bindRow o pd pa = some pbs ∧ bs = pbs.map (Bound.map Prod.fst) := by
  rw [bindRow_map] at h
  cases hb : bindRow o pd pa with
  | none => rw [hb] at h; simp at h
  | some pbs => rw [hb] at h; simp at h; exact ⟨pbs, rfl, h.symm⟩

theorem locs_of_pair {i : Inst VReg} {ls : List Loc} {pi : Inst (VReg × Loc)}
    (hsub : i.substitute ls = some (pi.map Prod.snd)) (hc : pi.consumed = i.consumed.zip ls) :
    pi.consumed.map Prod.snd = ls := by
  rw [hc]
  exact List.map_snd_zip (by rw [(Inst.substitute_consumed hsub).2]; exact Nat.le_refl _)

theorem unless_ok {b : Bool} {e : Code} {k : Except Code AState} {a' : AState}
    (h : ((unless b do throw e) >>= fun _ => k : Except Code AState) = .ok a') : b = true ∧ k = .ok a' := by
  cases b <;> simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-! ## Row instructions -/

theorem rowShape_facts {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)} {z : Bool}
    (h : rowShapeOk o defs args z = true) :
    (X86.desc o).stack = .none ∧ (X86.desc o).vecSem = none ∧
      (∀ i ∈ (X86.desc o).implicit, i.role.reads = true ∨ Wide i.width) ∧
      (∀ bs, bindRow o defs args = some bs → z = false → ∀ b ∈ bs, b.narrowOutput = false) := by
  unfold rowShapeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨hstk, hvec⟩, hw⟩, hn⟩ := h
  refine ⟨hstk, hvec, fun i hi => ?_, fun bs hbs hz b hb => ?_⟩
  · rcases hw i hi with (h | h) | h
    · exact .inl h
    · exact .inr (.inl (by simpa using h))
    · exact .inr (.inr (by simpa using h))
  · rw [hbs, hz] at hn
    simp only [Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
    simpa using List.any_eq_false.1 hn b hb

/-- A one-row instruction (`op`, or a `jcc` producer) under the validator's
checks. -/
theorem single_sound {c : Ctx} {a a' : AState} {o : X86.Op} {defs : List VReg}
    {args : List (XArg VReg)} {ls : List Loc} {defs' : List Loc} {args' : List (XArg Loc)}
    (hshape : rowShapeOk o defs args false = true)
    (hv : stepOperands c a (Inst.op o defs args).operands ls true = .ok a')
    (hsub : (Inst.op o defs args).substitute ls = some (.op o defs' args'))
    {bs : List (Bound VReg)} (hbs : bindRow o defs args = some bs)
    {ρ ρ' : Env} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    {flags : X86.ByteEval.Flags}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hrun : execBound [(o, bs)] ρ mem ctx = some (ρ', mem', flags)) :
    ∃ bs', bindRow o defs' args' = some bs' ∧ ∃ regs' fr',
      Xl.execBound [(o, bs')] regs fr mem ctx = some (regs', fr', mem', flags) ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  obtain ⟨pi, hfst, hsnd, hcons⟩ := Inst.pair_of_substitute hsub
  obtain ⟨pd, pa, rfl, rfl, rfl⟩ := Inst.map_eq_op hfst
  simp only [Inst.map, Inst.op.injEq, true_and] at hsnd
  obtain ⟨rfl, rfl⟩ := hsnd
  obtain ⟨pbs, hpbs, rfl⟩ := bindRow_pair hbs
  have hls : ls = (boundOperands pbs false).map (·.v.2) := by
    have := locs_of_pair (pi := .op o pd pa) hsub hcons
    rw [← this]
    simp only [Inst.consumed, ← boundOperands_v hpbs false, List.map_map]
    rfl
  have hops : (Inst.op o (pd.map Prod.fst) (pa.map (XArg.map Prod.fst))).operands =
      (boundOperands pbs false).map (opMap Prod.fst) := by
    simp [Inst.operands, bindRow_map, hpbs, boundOperands_map]
  rw [hops, hls] at hv
  obtain ⟨hstk, hvec, hw, hn⟩ := rowShape_facts hshape
  have hn' : ∀ b ∈ pbs, b.narrowOutput = false := fun b hb => by
    have := hn _ (by rw [bindRow_map, hpbs]; rfl) rfl (b.map Prod.fst) (List.mem_map_of_mem hb)
    simpa using this
  obtain ⟨regs', fr', hxl, hs, hctl, hag⟩ := rows_sound (parts := [(o, pbs)]) (z := false)
    (by simpa using hv) (by simp; exact ⟨pd, pa, hpbs⟩) (by simpa using hstk) (by simpa using hvec)
    (by simpa using hw)
    (by
      simp only [List.mem_singleton, forall_eq]
      intro b hb hnb
      rw [hn' b hb] at hnb
      cases hnb)
    (by simp) hagree hsize hin (by simpa using hrun)
  refine ⟨pbs.map (Bound.map Prod.snd), by rw [bindRow_map, hpbs]; rfl, regs', fr', ?_, hs, hctl, hag⟩
  simpa using hxl

theorem op_sound {c : Ctx} {a a' : AState} {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.op o defs args) ls = .ok a') (hsub : (Inst.op o defs args).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : (Inst.op o defs args).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  simp only [stepInst] at hv
  have hshapeRow : rowShapeOk o defs args false = true := by
    cases h : rowShapeOk o defs args false
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · rfl
  simp only [hshapeRow, ↓reduceIte] at hv
  simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
  obtain ⟨bs, hbs, ⟨ρ₁, mem₁, fl⟩, hrun, he⟩ := hxv
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨pi, hfst, hsnd, -⟩ := Inst.pair_of_substitute hsub
  obtain ⟨pd, pa, rfl, -, -⟩ := Inst.map_eq_op hfst
  subst hsnd
  obtain ⟨bs', hbs', regs', fr', hxl, hs, hctl, hag⟩ :=
    single_sound hshapeRow hv hsub hbs hagree hsize hin hrun
  refine ⟨regs', fr', ?_, hs, hctl, hag⟩
  simp only [Inst.map, Xl.execInst, Option.bind_eq_bind] at hbs' ⊢
  rw [hbs', Option.bind_some, hxl]
  rfl

set_option linter.unusedSimpArgs false in
theorem fused_sound {c : Ctx} {a a' : AState} {p q : X86.Op} {defs : List VReg}
    {pargs qargs : List (XArg VReg)} {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.fused p pargs q defs qargs) ls = .ok a')
    (hsub : (Inst.fused p pargs q defs qargs).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : (Inst.fused p pargs q defs qargs).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  simp only [stepInst] at hv
  have hshapeRow : (rowShapeOk p [] pargs false && rowShapeOk q defs qargs true) = true := by
    cases h : (rowShapeOk p [] pargs false && rowShapeOk q defs qargs true)
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · rfl
  simp only [hshapeRow, ↓reduceIte] at hv
  rw [Bool.and_eq_true] at hshapeRow
  simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
  obtain ⟨pb, hpb, cb, hcb, ⟨ρ₁, mem₁, fl⟩, hrun, he⟩ := hxv
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨pi, hfst, hsnd, hcons⟩ := Inst.pair_of_substitute hsub
  obtain ⟨ppa, pd, pqa, rfl, rfl, rfl, rfl⟩ := Inst.map_eq_fused hfst
  subst hsnd
  obtain ⟨ppb, hppb, rfl⟩ := bindRow_pair (pd := ([] : List (VReg × Loc))) hpb
  obtain ⟨pqb, hpqb, rfl⟩ := bindRow_pair hcb
  have hls : ls = (boundOperands (ppb ++ pqb) true).map (·.v.2) := by
    have := locs_of_pair hsub hcons
    rw [← this]
    have r₁ := bindRow_regs hppb
    have r₂ := bindRow_regs hpqb
    have e₁ : (boundUses (ppb ++ pqb)).map (fun x => x.v.2) =
        ((ppb ++ pqb).flatMap Bound.uses).map Prod.snd := by
      rw [← boundUses_v, List.map_map]; rfl
    have e₂ : (boundDefs true 0 (ppb ++ pqb)).map (fun x => x.v.2) =
        ((ppb ++ pqb).flatMap Bound.defs).map Prod.snd := by
      rw [← boundDefs_v true 0, List.map_map]; rfl
    simp only [Inst.consumed, boundOperands, List.map_append]
    rw [e₁, e₂]
    simp [List.flatMap_append, r₁.1, r₁.2, r₂.1, r₂.2]
  have hops : (Inst.fused p (ppa.map (XArg.map Prod.fst)) q (pd.map Prod.fst)
      (pqa.map (XArg.map Prod.fst))).operands = (boundOperands (ppb ++ pqb) true).map (opMap Prod.fst) := by
    have e₁ := bindRow_map Prod.fst p [] ppa
    simp only [List.map_nil] at e₁
    simp [Inst.operands, e₁, hppb, bindRow_map, hpqb, ← boundOperands_map, List.map_append]
  rw [hops, hls] at hv
  obtain ⟨hstk₁, hvec₁, hw₁, hn₁⟩ := rowShape_facts hshapeRow.1
  obtain ⟨hstk₂, hvec₂, hw₂, -⟩ := rowShape_facts hshapeRow.2
  have hn₁' : ∀ b ∈ ppb, b.narrowOutput = false := fun b hb => by
    have e₁ := bindRow_map Prod.fst p [] ppa
    simp only [List.map_nil] at e₁
    have := hn₁ _ (by rw [e₁, hppb]; rfl) rfl (b.map Prod.fst) (List.mem_map_of_mem hb)
    simpa using this
  have hnod : ppb.flatMap Bound.defs = [] := by
    have := (bindRow_regs hppb).2
    exact this
  obtain ⟨regs', fr', hxl, hs, hctl, hag⟩ := rows_sound (parts := [(p, ppb), (q, pqb)]) (z := true)
    (by simpa using hv)
    (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨⟨[], ppa, hppb⟩, ⟨pd, pqa, hpqb⟩⟩)
    (by simp [hstk₁, hstk₂])
    (by simp [hvec₁, hvec₂])
    (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨hw₁, hw₂⟩)
    (by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      refine ⟨fun b hb hnb => ?_, fun b _ _ => by simp⟩
      rw [hn₁' b hb] at hnb
      cases hnb)
    (by simpa [List.flatMap_eq_nil_iff] using hnod) hagree hsize hin (by simpa using hrun)
  refine ⟨regs', fr', ?_, hs, hctl, hag⟩
  have e₂ := bindRow_map Prod.snd p [] ppa
  simp only [List.map_nil] at e₂
  simp only [Inst.map, Xl.execInst, Option.bind_eq_bind, List.map_nil]
  rw [e₂, hppb, bindRow_map, hpqb]
  simp only [Option.map_some, Option.bind_some]
  simp only [List.map_cons, List.map_nil] at hxl
  rw [hxl]
  rfl

theorem move_sound {c : Ctx} {a a' : AState} {dst src : VReg} {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.move dst src) ls = .ok a') (hsub : (Inst.move dst src).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : (Inst.move dst src).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  rcases ls with _ | ⟨ls₁, _ | ⟨ld, _ | ⟨_, _⟩⟩⟩ <;> simp [Inst.substitute] at hsub
  subst hsub
  have hv' : stepOperands c a (Inst.move dst src).operands [ls₁, ld] false = .ok a' := by
    simp only [stepInst] at hv
    cases h : (ls₁.isCell && ld.isCell)
    · simpa [h] using hv
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
  obtain ⟨-, hcode, hholds, rfl⟩ := stepOperands_ok hv'
  have hf := operandCode_none hcode
  simp only [Inst.operands, List.zip_cons_cons, List.zip_nil_right] at hf hholds ⊢
  have hsrc : a.holds ls₁ src = true := by
    simpa [usesHold, usesOf, useAt, defAt] using hholds
  obtain ⟨w, hw, hr⟩ := hagree.holds hsrc
  simp only [Inst.execXmm, Option.bind_eq_bind, hw, Option.bind_some, pure, Option.some.injEq,
    Prod.mk.injEq] at hxv
  obtain ⟨rfl, rfl, rfl⟩ := hxv
  have hloc := hf.loc (defAt .any dst, ld) (by simp)
  have hok : WriteOk fr ld := by
    cases ld with
    | reg r =>
      simp only [WriteOk]
      simp only [locCode] at hloc
      split at hloc
      · rename_i ha; exact reserved_false_of_allocatableIn ha
      · cases hloc
    | slot i => trivial
    | inArg i => simp only [locCode] at hloc; simp only [WriteOk, hin]; split at hloc <;> simp_all
    | outArg i => simp [locCode] at hloc
  obtain ⟨regs', fr', hwr⟩ := Xl.write_ok (regs := regs) hok w
  obtain ⟨hread, hother, hctl, hs⟩ := Xl.write_spec hsize hwr
  refine ⟨regs', fr', by simp [Xl.execInst, hr, hwr], hs, hctl, ?_⟩
  simp only [defsOfPairs, defsOf, List.filter_cons, useAt, defAt, List.filter_nil]
  simp only [kind_use_beq_define, kind_define_beq_define, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil]
  refine hagree.define (fun v l h => ?_) (fun v hv => ?_) (fun l hl _ => ?_)
  ·
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨w, by simp, hread⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
    rw [Std.HashMap.getElem?_insert]
    have : (dst == v) = false := by simpa [beq_iff_eq] using fun e => hv e.symm
    simp [this]
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
    exact hother l hl

theorem zeroRow_run (core : X86.Core) (r : X86.GPR) :
    ∃ core' f, execRows [(zeroRow, [.reg r, .reg r])] core = some (core', f) ∧
      core'.readReg r = 0 ∧ core'.memory = core.memory := by
  have hstack : (X86.desc zeroRow).stack = .none := rfl
  have hvec : (X86.desc zeroRow).vecSem = none := rfl
  simp only [execRows, List.foldlM_cons, List.foldlM_nil, execRow, X86.Op.exec, run_eq hstack hvec]
  simp [zeroRow, X86.desc, X86.Table.arithDesc, X86.Table.xorArith, X86.Table.Arith.sem,
    X86.Table.Arith.role, X86.Table.aluSem, X86.readSlots, X86.writeSlots, X86.Table.rmSlot,
    X86.Table.regSlot, X86.Arg.load, X86.Arg.store, readReg_writeReg, mergeWrite, X86.Width.truncate,
    bind, Except.bind, pure, Except.pure, X86.AluOp.eval]

theorem zero_sound {c : Ctx} {a a' : AState} {y : VReg} {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.zero y) ls = .ok a') (hsub : (Inst.zero y).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16)
    (hxv : (Inst.zero y).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [Inst.substitute] at hsub
  subst hsub
  have hv' : stepOperands c a (Inst.zero y).operands [l] false = .ok a' := hv
  obtain ⟨-, hcode, -, rfl⟩ := stepOperands_ok hv'
  have hf := operandCode_none hcode
  simp only [Inst.operands, List.zip_cons_cons, List.zip_nil_right] at hf ⊢
  have hcon := hf.con (defAt .reg y, l) (by simp)
  have hloc := hf.loc (defAt .reg y, l) (by simp)
  simp only [defAt] at hcon
  cases l with
  | reg r =>
    have hres : Xl.reserved r = false := by
      simp only [locCode] at hloc
      split at hloc
      · rename_i ha; exact reserved_false_of_allocatableIn ha
      · cases hloc
    obtain ⟨core₁, f₁, hrun₁, hr₁, hm₁⟩ := zeroRow_run { registers := fun _ => 0, memory := mem } .rax
    obtain ⟨core₂, f₂, hrun₂, hr₂, hm₂⟩ :=
      zeroRow_run { registers := fun q => (regs.get q).getD 0, memory := mem } r
    simp only [Inst.execXmm, hrun₁, Option.bind_eq_bind, Option.bind_some, pure, Option.some.injEq,
      Prod.mk.injEq] at hxv
    obtain ⟨rfl, rfl, rfl⟩ := hxv
    refine ⟨regs.set r (some (core₂.readReg r)), fr, ?_, by rw [Xl.Regs.size_set, hsize],
      Xl.Frame.SameCtl.refl _, ?_⟩
    · simp [Xl.execInst, hres, hrun₂, hm₁, hm₂, guard]
    · simp only [defsOfPairs, defsOf, List.filter_cons, List.filter_nil, defAt, kind_define_beq_define,
        ↓reduceIte,
        List.map_cons, List.map_nil]
      refine hagree.define (fun v l h => ?_) (fun v hv => ?_) (fun l hl _ => ?_)
      · simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨0, by simp [hr₁], ?_⟩
        rw [Xl.read_reg hres, Xl.Regs.get_set _ hsize, ite_eq_left rfl, hr₂]
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
        rw [Std.HashMap.getElem?_insert]
        have : (y == v) = false := by simpa [beq_iff_eq] using fun e => hv e.symm
        simp [this]
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
        cases l with
        | reg r' =>
          have hne : r' ≠ r := fun e => hl (e ▸ rfl)
          simp [Xl.read, Xl.Regs.get_set _ hsize, hne]
        | _ => rfl
  | _ => simp [conOk] at hcon

private theorem evalAmode_sub_sound {c : Ctx} {a : AState} {ρ : Env} {regs : Xl.Regs} {fr : Xl.Frame} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr))
    {am : Amode VReg} {am' : Amode Loc} {ls rest : List Loc}
    (hsub : am.substitute ls = some (am', rest))
    (hcode : ∀ p ∈ (am.regs.map (useAt .reg)).zip ls, conOk p.1.con p.2 = true ∧ locCode c p.2 = none)
    (hholds : ∀ p ∈ (am.regs.map (useAt .reg)).zip ls, a.holds p.2 p.1.v = true)
    {w : Word} (heval : evalAmode ρ ctx am = some w) :
    Xl.evalAmode regs ctx am' = some w := by
  have hreg : ∀ v l, (useAt .reg v, l) ∈ (am.regs.map (useAt .reg)).zip ls →
      ∀ val, ρ[v]? = some val → ∃ r, l = .reg r ∧ Xl.reserved r = false ∧ regs.get r = some val := by
    intro v l hmem val hv
    have ⟨hcon, hloc⟩ := hcode _ hmem
    have hh := hholds _ hmem
    cases l with
    | reg r =>
      have hres : Xl.reserved r = false := by
        simp only [locCode] at hloc
        split at hloc
        · rename_i ha; exact reserved_false_of_allocatableIn ha
        · cases hloc
      obtain ⟨w', hw', hr⟩ := hagree.holds hh
      dsimp only [useAt] at hw'
      rw [hv] at hw'; cases hw'
      rw [Xl.read_reg hres] at hr
      exact ⟨r, rfl, hres, hr⟩
    | _ => simp [useAt, conOk] at hcon
  rcases am with ⟨base, index, disp⟩
  cases base with
  | none =>
    cases index with
    | none =>
      simp [Amode.substitute] at hsub
      obtain ⟨rfl, rfl⟩ := hsub
      simp [evalAmode] at heval
      simp [Xl.evalAmode, ← heval]
    | some p =>
      obtain ⟨x, s⟩ := p
      cases ls with
      | nil => simp [Amode.substitute, takeOne] at hsub
      | cons l₁ ls' =>
        simp [Amode.substitute, takeOne] at hsub
        obtain ⟨rfl, rfl⟩ := hsub
        simp only [evalAmode, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map,
          Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at heval
        obtain ⟨iv, ⟨val, hx, rfl⟩, rfl⟩ := heval
        obtain ⟨r, rfl, hres, hget⟩ := hreg x l₁ (by simp [Amode.regs]) val hx
        simp [Xl.evalAmode, hres, hget]
  | some b =>
    cases b with
    | ctx =>
      cases index with
      | none =>
        simp [Amode.substitute] at hsub
        obtain ⟨rfl, rfl⟩ := hsub
        simp [evalAmode] at heval
        simp [Xl.evalAmode, ← heval]
      | some p =>
        obtain ⟨x, s⟩ := p
        cases ls with
        | nil => simp [Amode.substitute, takeOne] at hsub
        | cons l₁ ls' =>
          simp [Amode.substitute, takeOne] at hsub
          obtain ⟨rfl, rfl⟩ := hsub
          simp only [evalAmode, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map,
            Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at heval
          obtain ⟨iv, ⟨val, hx, rfl⟩, rfl⟩ := heval
          obtain ⟨r, rfl, hres, hget⟩ := hreg x l₁ (by simp [Amode.regs]) val hx
          simp [Xl.evalAmode, hres, hget]
    | r b =>
      cases ls with
      | nil => simp [Amode.substitute, takeOne] at hsub
      | cons l₁ ls' =>
        cases index with
        | none =>
          simp [Amode.substitute, takeOne] at hsub
          obtain ⟨rfl, rfl⟩ := hsub
          simp only [evalAmode, Option.bind_eq_bind, Option.bind_some,
            Option.bind_eq_some_iff, Option.some.injEq] at heval
          obtain ⟨val, hb, rfl⟩ := heval
          obtain ⟨r, rfl, hres, hget⟩ := hreg b l₁ (by simp [Amode.regs]) val hb
          simp [Xl.evalAmode, hres, hget]
        | some p =>
          obtain ⟨x, s⟩ := p
          cases ls' with
          | nil => simp [Amode.substitute, takeOne] at hsub
          | cons l₂ ls'' =>
            simp [Amode.substitute, takeOne] at hsub
            obtain ⟨rfl, rfl⟩ := hsub
            simp only [evalAmode, Option.bind_eq_bind, Option.map_eq_map,
              Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.some.injEq] at heval
            obtain ⟨vb, hb, iv, ⟨vx, hx, rfl⟩, rfl⟩ := heval
            obtain ⟨rb, rfl, hresb, hgetb⟩ := hreg b l₁ (by simp [Amode.regs]) vb hb
            obtain ⟨rx, rfl, hresx, hgetx⟩ := hreg x l₂ (by simp [Amode.regs]) vx hx
            simp [Xl.evalAmode, hresb, hgetb, hresx, hgetx]

private theorem optEvalAmode_sub_sound {c : Ctx} {a : AState} {ρ : Env} {regs : Xl.Regs} {fr : Xl.Frame} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr))
    {m : Option (Amode VReg)} {m' : Option (Amode Loc)} {ls rest : List Loc}
    (hsub : optAmodeSubstitute m ls = some (m', rest))
    (hcode : ∀ p ∈ (((m.map Amode.regs).getD []).map (useAt .reg)).zip ls, conOk p.1.con p.2 = true ∧ locCode c p.2 = none)
    (hholds : ∀ p ∈ (((m.map Amode.regs).getD []).map (useAt .reg)).zip ls, a.holds p.2 p.1.v = true)
    {w : Option Word} (heval : m.mapM (evalAmode ρ ctx) = some w) :
    m'.mapM (Xl.evalAmode regs ctx) = some w := by
  cases m with
  | none =>
    simp [optAmodeSubstitute] at hsub
    obtain ⟨rfl, rfl⟩ := hsub
    simpa using heval
  | some am =>
    simp only [optAmodeSubstitute, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at hsub
    obtain ⟨⟨am', rest'⟩, hs, rfl, rfl⟩ := hsub
    cases hv : evalAmode ρ ctx am with
    | none => simp [Option.mapM, hv] at heval
    | some v =>
      simp only [Option.mapM, hv, Option.map_eq_map, Option.map_some, Option.some.injEq] at heval
      subst heval
      simp [Option.mapM, evalAmode_sub_sound hagree hs hcode hholds hv]

private theorem zip_append_split {α β : Type} (xs ys : List α) (l1 l2 : List β) (h : xs.length = l1.length) :
    (xs ++ ys).zip (l1 ++ l2) = xs.zip l1 ++ ys.zip l2 := by
  induction xs generalizing l1 with
  | nil => cases l1 <;> simp at h ⊢
  | cons x xs ih =>
    cases l1 with
    | nil => simp at h
    | cons a l1 =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih l1 h]

theorem vec16_sound {c : Ctx} {a a' : AState} {op : X86.Vec16Op} {dst : Amode VReg}
    {s1 s2 : Option (Amode VReg)} {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.vec16 op dst s1 s2) ls = .ok a')
    (hsub : (Inst.vec16 op dst s1 s2).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16)
    (hxv : (Inst.vec16 op dst s1 s2).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  simp only [Inst.substitute, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsub
  obtain ⟨⟨dst', ls1⟩, hsd, ⟨s1', ls2⟩, hss1, ⟨s2', rest⟩, hss2, hguard⟩ := hsub
  cases rest with
  | cons _ _ => simp [guard, failure] at hguard
  | nil =>
    simp [guard] at hguard
    subst hguard
    have h0 := Amode.substitute_eq hsd
    have h1 := optAmodeSubstitute_eq hss1
    have h2 := optAmodeSubstitute_eq hss2
    have h0eq : dst'.regs ++ ls1 = ls := h0.1
    have h1eq : (s1'.map Amode.regs).getD [] ++ ls2 = ls1 := h1.1
    have h2eq : (s2'.map Amode.regs).getD [] = ls2 := by simpa using h2.1
    have hv' : stepOperands c a (Inst.vec16 op dst s1 s2).operands ls false = .ok a' := hv
    obtain ⟨hlen, hcode, huses, rfl⟩ := stepOperands_ok hv'
    have hf := operandCode_none hcode
    have hAllCode : ∀ p ∈ (Inst.vec16 op dst s1 s2).operands.zip ls, conOk p.1.con p.2 = true ∧ locCode c p.2 = none :=
      fun p hp => ⟨hf.con p hp, hf.loc p hp⟩
    have hAllHolds : ∀ p ∈ (Inst.vec16 op dst s1 s2).operands.zip ls, a.holds p.2 p.1.v = true := by
      intro p hp
      have hk : p.1.kind = .use := by
        have hm := List.of_mem_zip hp
        simp only [Inst.operands, List.mem_map] at hm
        obtain ⟨_, _, he⟩ := hm.1
        rw [← he]; rfl
      have hpU : p ∈ usesOf ((Inst.vec16 op dst s1 s2).operands.zip ls) := by
        simp [usesOf, hp, hk]
      exact List.all_eq_true.1 huses p hpU
    have hzip : (Inst.vec16 op dst s1 s2).operands.zip ls =
        (dst.regs.map (useAt .reg)).zip dst'.regs ++
          (((s1.map Amode.regs).getD []).map (useAt .reg)).zip ((s1'.map Amode.regs).getD []) ++
          (((s2.map Amode.regs).getD []).map (useAt .reg)).zip ((s2'.map Amode.regs).getD []) := by
      simp only [Inst.operands, List.map_append]
      rw [← h0eq, ← h1eq, ← h2eq, List.append_assoc, List.append_assoc,
        zip_append_split _ _ _ _ (by simp [h0.2.1]),
        zip_append_split _ _ _ _ (by simp [h1.2]), ← List.append_assoc]
    have hzip_prefix : ∀ {α β : Type} (xs : List α) (l1 l2 : List β), xs.length = l1.length →
        xs.zip (l1 ++ l2) = xs.zip l1 := by
      intro α β xs l1 l2 hl
      induction xs generalizing l1 with
      | nil => cases l1 <;> simp at hl ⊢
      | cons y ys ih =>
        cases l1 with
        | nil => simp at hl
        | cons b l1 => simp [ih l1 (by simpa using hl)]
    have hcode_d : ∀ p ∈ (dst.regs.map (useAt .reg)).zip ls, conOk p.1.con p.2 = true ∧ locCode c p.2 = none := by
      intro p hp
      rw [← h0eq, hzip_prefix _ _ _ (by simp [h0.2.1])] at hp
      exact hAllCode p (by rw [hzip]; exact List.mem_append_left _ (List.mem_append_left _ hp))
    have hholds_d : ∀ p ∈ (dst.regs.map (useAt .reg)).zip ls, a.holds p.2 p.1.v = true := by
      intro p hp
      rw [← h0eq, hzip_prefix _ _ _ (by simp [h0.2.1])] at hp
      exact hAllHolds p (by rw [hzip]; exact List.mem_append_left _ (List.mem_append_left _ hp))
    have hcode_1 : ∀ p ∈ (((s1.map Amode.regs).getD []).map (useAt .reg)).zip ls1,
        conOk p.1.con p.2 = true ∧ locCode c p.2 = none := by
      intro p hp
      rw [← h1eq, hzip_prefix _ _ _ (by simp [h1.2])] at hp
      exact hAllCode p (by rw [hzip]; exact List.mem_append_left _ (List.mem_append_right _ hp))
    have hholds_1 : ∀ p ∈ (((s1.map Amode.regs).getD []).map (useAt .reg)).zip ls1, a.holds p.2 p.1.v = true := by
      intro p hp
      rw [← h1eq, hzip_prefix _ _ _ (by simp [h1.2])] at hp
      exact hAllHolds p (by rw [hzip]; exact List.mem_append_left _ (List.mem_append_right _ hp))
    have hcode_2 : ∀ p ∈ (((s2.map Amode.regs).getD []).map (useAt .reg)).zip ls2,
        conOk p.1.con p.2 = true ∧ locCode c p.2 = none := by
      intro p hp
      rw [← h2eq] at hp
      exact hAllCode p (by rw [hzip]; exact List.mem_append_right _ hp)
    have hholds_2 : ∀ p ∈ (((s2.map Amode.regs).getD []).map (useAt .reg)).zip ls2, a.holds p.2 p.1.v = true := by
      intro p hp
      rw [← h2eq] at hp
      exact hAllHolds p (by rw [hzip]; exact List.mem_append_right _ hp)
    simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at hxv
    obtain ⟨d, hd, os1, hos1, os2, hos2, m', hm', rfl, rfl, rfl⟩ := hxv
    have hd' := evalAmode_sub_sound hagree hsd hcode_d hholds_d hd
    have hs1' := optEvalAmode_sub_sound hagree hss1 hcode_1 hholds_1 hos1
    have hs2' := optEvalAmode_sub_sound hagree hss2 hcode_2 hholds_2 hos2
    have hdefs : defsOfPairs ((Inst.vec16 op dst s1 s2).operands.zip ls) = [] := by
      have hnone : ∀ p ∈ (Inst.vec16 op dst s1 s2).operands.zip ls, (p.1.kind == .define) = false := by
        intro p hp
        have hm := List.of_mem_zip hp
        simp only [Inst.operands, List.mem_map] at hm
        obtain ⟨_, _, he⟩ := hm.1
        rw [← he]; rfl
      simp only [defsOfPairs, defsOf]
      rw [List.filter_eq_nil_iff.2 (fun p hp => by simp [hnone p hp])]
      rfl
    refine ⟨regs, fr, ?_, hsize, Xl.Frame.SameCtl.refl _, ?_⟩
    · simp [Xl.execInst, hd', hs1', hs2', hm']
    · rw [hdefs]
      exact hagree.define (by simp) (by simp) (by simp)

private theorem vec_amode_sound {c : Ctx} {a a' : AState} {am : Amode VReg} {am' : Amode Loc}
    {ls : List Loc} (hv : stepOperands c a (am.regs.map (useAt .reg)) ls false = .ok a')
    (hsub : am.substitute ls = some (am', []))
    {ρ : Env} {regs : Xl.Regs} {fr : Xl.Frame} {ctx w : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hev : evalAmode ρ ctx am = some w) :
    Xl.evalAmode regs ctx am' = some w ∧ a'.Agree ρ (Xl.read regs fr) := by
  obtain ⟨_, hcode, huses, rfl⟩ := stepOperands_ok hv
  have hf := operandCode_none hcode
  have hAllCode : ∀ p ∈ (am.regs.map (useAt .reg)).zip ls, conOk p.1.con p.2 = true ∧ locCode c p.2 = none :=
    fun p hp => ⟨hf.con p hp, hf.loc p hp⟩
  have hAllHolds : ∀ p ∈ (am.regs.map (useAt .reg)).zip ls, a.holds p.2 p.1.v = true := by
    intro p hp
    have hk : p.1.kind = .use := by
      have hm := List.of_mem_zip hp
      simp only [List.mem_map] at hm
      obtain ⟨_, _, he⟩ := hm.1
      rw [← he]; rfl
    exact List.all_eq_true.1 huses p (by simp [usesOf, hp, hk])
  have hdefs : defsOfPairs ((am.regs.map (useAt .reg)).zip ls) = [] := by
    have hnone : ∀ p ∈ (am.regs.map (useAt .reg)).zip ls, (p.1.kind == .define) = false := by
      intro p hp
      have hm := List.of_mem_zip hp
      simp only [List.mem_map] at hm
      obtain ⟨_, _, he⟩ := hm.1
      rw [← he]; rfl
    simp only [defsOfPairs, defsOf]
    rw [List.filter_eq_nil_iff.2 (fun p hp => by simp [hnone p hp])]
    rfl
  refine ⟨evalAmode_sub_sound hagree hsub hAllCode hAllHolds hev, ?_⟩
  rw [hdefs]
  exact hagree.define (by simp) (by simp) (by simp)

private theorem vec_gprDef_sound {c : Ctx} {a a' : AState} {y : VReg} {l : Loc}
    (hv : stepOperands c a [defAt .reg y] [l] false = .ok a')
    {ρ : Env} {regs : Xl.Regs} {fr : Xl.Frame} (w : Word)
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) :
    ∃ r, l = .reg r ∧ Xl.reserved r = false ∧
      (regs.set r (some w)).size = 16 ∧ a'.Agree (ρ.insert y w) (Xl.read (regs.set r (some w)) fr) := by
  obtain ⟨-, hcode, -, rfl⟩ := stepOperands_ok hv
  have hf := operandCode_none hcode
  simp only [List.zip_cons_cons, List.zip_nil_right] at hf ⊢
  have hcon := hf.con (defAt .reg y, l) (by simp)
  have hloc := hf.loc (defAt .reg y, l) (by simp)
  simp only [defAt] at hcon
  cases l with
  | reg r =>
    have hres : Xl.reserved r = false := by
      simp only [locCode] at hloc
      split at hloc
      · rename_i ha; exact reserved_false_of_allocatableIn ha
      · cases hloc
    refine ⟨r, rfl, hres, by rw [Xl.Regs.size_set, hsize], ?_⟩
    simp only [defsOfPairs, defsOf, List.filter_cons, List.filter_nil, defAt, kind_define_beq_define,
      ↓reduceIte, List.map_cons, List.map_nil]
    refine hagree.define (fun v l h => ?_) (fun v hv => ?_) (fun l hl _ => ?_)
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w, by simp, by rw [Xl.read_reg hres, Xl.Regs.get_set _ hsize, ite_eq_left rfl]⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
      rw [Std.HashMap.getElem?_insert]
      have : (y == v) = false := by simpa [beq_iff_eq] using fun e => hv e.symm
      simp [this]
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
      cases l with
      | reg q =>
        by_cases hrq : Xl.reserved q = true
        · simp [Xl.read, hrq]
        · have hne : q ≠ r := fun e => hl (by subst e; rfl)
          simp only [Xl.read, hrq, Bool.false_eq_true, ↓reduceIte]
          rw [Xl.Regs.get_set _ hsize, ite_eq_right hne]
      | _ => rfl
  | slot _ | inArg _ | outArg _ => simp [conOk] at hcon

private theorem vec_gprUse_sound {c : Ctx} {a a' : AState} {y : VReg} {l : Loc}
    (hv : stepOperands c a [useAt .reg y] [l] false = .ok a')
    {ρ : Env} {regs : Xl.Regs} {fr : Xl.Frame} {w : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hy : ρ[y]? = some w) :
    ∃ r, l = .reg r ∧ Xl.reserved r = false ∧ regs.get r = some w ∧ a'.Agree ρ (Xl.read regs fr) := by
  obtain ⟨-, hcode, huses, ha'⟩ := stepOperands_ok hv
  have hf := operandCode_none hcode
  simp only [List.zip_cons_cons, List.zip_nil_right] at hf huses ha' ⊢
  have hcon := hf.con (useAt .reg y, l) (by simp)
  have hloc := hf.loc (useAt .reg y, l) (by simp)
  have hhold : a.holds l y = true := by simpa [usesHold, usesOf, useAt] using huses
  obtain ⟨w', hw', hr⟩ := hagree.holds hhold
  rw [hy] at hw'; cases hw'
  simp only [useAt] at hcon
  cases l with
  | reg r =>
    have hres : Xl.reserved r = false := by
      simp only [locCode] at hloc
      split at hloc
      · rename_i ha; exact reserved_false_of_allocatableIn ha
      · cases hloc
    rw [Xl.read_reg hres] at hr
    refine ⟨r, rfl, hres, hr, ?_⟩
    rw [ha']
    simp only [defsOfPairs, defsOf, List.filter_cons, List.filter_nil, useAt,
      kind_use_beq_define, Bool.false_eq_true, ↓reduceIte, List.map_nil]
    exact hagree.define (by simp) (by simp) (by simp)
  | slot _ | inArg _ | outArg _ => simp [conOk] at hcon

theorem vec_sound {c : Ctx} {a a' : AState} {vi : VecInst VReg} {ls : List Loc} {x : Inst Loc}
    (hv : stepInst c a (.vec vi) ls = .ok a')
    (hsub : (Inst.vec vi).substitute ls = some x)
    {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16)
    (hxv : (Inst.vec vi).execXmm ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx x = some (regs', fr', xmms', mem') ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ' (Xl.read regs' fr') := by
  have hv' : stepOperands c a vi.operands ls false = .ok a' := hv
  simp only [Inst.substitute, Option.map_eq_map, Option.map_eq_some_iff] at hsub
  obtain ⟨vi', hsub', rfl⟩ := hsub
  cases vi with
  | vload128 d src =>
    simp only [VecInst.substitute, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsub'
    obtain ⟨⟨src', rest⟩, hs, hg⟩ := hsub'
    cases rest with
    | cons _ _ => simp [guard, failure] at hg
    | nil =>
      simp [guard] at hg; subst hg
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
      obtain ⟨addr, haddr, hread⟩ := hxv
      cases hmr : mem.read128? addr with
      | error e => rw [hmr] at hread; cases hread
      | ok v =>
        rw [hmr] at hread
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hread
        obtain ⟨rfl, rfl, rfl⟩ := hread
        obtain ⟨haddr', hag⟩ := vec_amode_sound hv' hs hagree haddr
        exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, haddr', hmr], hsize, Xl.Frame.SameCtl.refl _, hag⟩
  | vstore128 dst s =>
    simp only [VecInst.substitute, Option.bind_eq_bind, Option.bind_eq_some_iff] at hsub'
    obtain ⟨⟨dst', rest⟩, hs, hg⟩ := hsub'
    cases rest with
    | cons _ _ => simp [guard, failure] at hg
    | nil =>
      simp [guard] at hg; subst hg
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
      obtain ⟨addr, haddr, v, hvx, hwrite⟩ := hxv
      cases hmw : mem.write128? addr v with
      | error e => rw [hmw] at hwrite; cases hwrite
      | ok m' =>
        rw [hmw] at hwrite
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at hwrite
        obtain ⟨rfl, rfl, rfl⟩ := hwrite
        obtain ⟨haddr', hag⟩ := vec_amode_sound hv' hs hagree haddr
        exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, haddr', hvx, hmw], hsize, Xl.Frame.SameCtl.refl _, hag⟩
  | vmov d s =>
    cases ls with
    | cons _ _ => simp [VecInst.substitute, guard, failure] at hsub'
    | nil =>
      simp [VecInst.substitute, guard] at hsub'; subst hsub'
      obtain ⟨_, _, _, ha'⟩ := stepOperands_ok hv'
      simp only [VecInst.operands, List.zip_nil_left, defsOfPairs, defsOf, List.filter_nil, List.map_nil] at ha'
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hxv
      obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
      exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hvx], hsize, Xl.Frame.SameCtl.refl _,
        by rw [ha']; exact hagree.define (by simp) (by simp) (by simp)⟩
  | vzero d =>
    cases ls with
    | cons _ _ => simp [VecInst.substitute, guard, failure] at hsub'
    | nil =>
      simp [VecInst.substitute, guard] at hsub'; subst hsub'
      obtain ⟨_, _, _, ha'⟩ := stepOperands_ok hv'
      simp only [VecInst.operands, List.zip_nil_left, defsOfPairs, defsOf, List.filter_nil, List.map_nil] at ha'
      simp only [Inst.execXmm, VecInst.exec, pure, Option.some.injEq, Prod.mk.injEq] at hxv
      obtain ⟨rfl, rfl, rfl⟩ := hxv
      exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst], hsize, Xl.Frame.SameCtl.refl _,
        by rw [ha']; exact hagree.define (by simp) (by simp) (by simp)⟩
  | vbin op d s =>
    cases ls with
    | cons _ _ => simp [VecInst.substitute, guard, failure] at hsub'
    | nil =>
      simp [VecInst.substitute, guard] at hsub'; subst hsub'
      obtain ⟨_, _, _, ha'⟩ := stepOperands_ok hv'
      simp only [VecInst.operands, List.zip_nil_left, defsOfPairs, defsOf, List.filter_nil, List.map_nil] at ha'
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hxv
      obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := hxv
      exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hv1, hv2], hsize, Xl.Frame.SameCtl.refl _,
        by rw [ha']; exact hagree.define (by simp) (by simp) (by simp)⟩
  | vshift op d imm =>
    cases ls with
    | cons _ _ => simp [VecInst.substitute, guard, failure] at hsub'
    | nil =>
      simp [VecInst.substitute, guard] at hsub'; subst hsub'
      obtain ⟨_, _, _, ha'⟩ := stepOperands_ok hv'
      simp only [VecInst.operands, List.zip_nil_left, defsOfPairs, defsOf, List.filter_nil, List.map_nil] at ha'
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hxv
      obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
      exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hvx], hsize, Xl.Frame.SameCtl.refl _,
        by rw [ha']; exact hagree.define (by simp) (by simp) (by simp)⟩
  | vpshufd d s imm =>
    cases ls with
    | cons _ _ => simp [VecInst.substitute, guard, failure] at hsub'
    | nil =>
      simp [VecInst.substitute, guard] at hsub'; subst hsub'
      obtain ⟨_, _, _, ha'⟩ := stepOperands_ok hv'
      simp only [VecInst.operands, List.zip_nil_left, defsOfPairs, defsOf, List.filter_nil, List.map_nil] at ha'
      simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hxv
      obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
      exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hvx], hsize, Xl.Frame.SameCtl.refl _,
        by rw [ha']; exact hagree.define (by simp) (by simp) (by simp)⟩
  | vmovdFromGpr d src =>
    rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [VecInst.substitute] at hsub'
    subst hsub'
    simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hxv
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := hxv
    obtain ⟨r, rfl, hres, hr, hag⟩ := vec_gprUse_sound hv' hagree hw
    exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hres, hr, guard], hsize, Xl.Frame.SameCtl.refl _, hag⟩
  | vmovdToGpr dst s =>
    rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [VecInst.substitute] at hsub'
    subst hsub'
    simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hxv
    obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
    obtain ⟨r, rfl, hres, hsz', hag⟩ := vec_gprDef_sound hv' _ hagree hsize
    exact ⟨regs.set r (some _), fr, by simp [Xl.execInst, Xl.execVecInst, hres, hvx, guard], hsz', Xl.Frame.SameCtl.refl _, hag⟩
  | vmovqFromGpr d src =>
    rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [VecInst.substitute] at hsub'
    subst hsub'
    simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hxv
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := hxv
    obtain ⟨r, rfl, hres, hr, hag⟩ := vec_gprUse_sound hv' hagree hw
    exact ⟨regs, fr, by simp [Xl.execInst, Xl.execVecInst, hres, hr, guard], hsize, Xl.Frame.SameCtl.refl _, hag⟩
  | vmovqToGpr dst s =>
    rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [VecInst.substitute] at hsub'
    subst hsub'
    simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hxv
    obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
    obtain ⟨r, rfl, hres, hsz', hag⟩ := vec_gprDef_sound hv' _ hagree hsize
    exact ⟨regs.set r (some _), fr, by simp [Xl.execInst, Xl.execVecInst, hres, hvx, guard], hsz', Xl.Frame.SameCtl.refl _, hag⟩
  | vpmovmskb dst s =>
    rcases ls with _ | ⟨l, _ | ⟨_, _⟩⟩ <;> simp [VecInst.substitute] at hsub'
    subst hsub'
    simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hxv
    obtain ⟨v, hvx, rfl, rfl, rfl⟩ := hxv
    obtain ⟨r, rfl, hres, hsz', hag⟩ := vec_gprDef_sound hv' _ hagree hsize
    exact ⟨regs.set r (some _), fr, by simp [Xl.execInst, Xl.execVecInst, hres, hvx, guard], hsz', Xl.Frame.SameCtl.refl _, hag⟩

/-! ## Edits -/

theorem stepEdit_sound {c : Ctx} {a a' : AState} {dst src : Loc}
    (hv : stepEdit c a (.move dst src) = .ok a')
    {ρ : Env} {xmms : X86.Xmms} {regs : Xl.Regs} {fr : Xl.Frame} {mem : X86.Memory} {ctx : Word}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams) :
    ∃ regs' fr', Xl.execInst regs fr xmms mem ctx (.move dst src) = some (regs', fr', xmms, mem) ∧ regs'.size = 16 ∧
      Xl.Frame.SameCtl fr fr' ∧ a'.Agree ρ (Xl.read regs' fr') := by
  simp only [stepEdit, bind, Except.bind] at hv
  cases hd : editLocCode c dst with
  | some code => simp [hd, throw, throwThe, MonadExceptOf.throw] at hv
  | none =>
  cases hs : editLocCode c src with
  | some code => simp [hd, hs, throw, throwThe, MonadExceptOf.throw] at hv
  | none =>
  cases hcell : (dst.isCell && src.isCell)
  · cases hk : (a.get src).isEmpty
    · simp only [hd, hs, hcell, hk, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at hv
      subst hv
      obtain ⟨v, hvm⟩ : ∃ v, v ∈ a.get src := by
        cases h : a.get src with
        | nil => rw [h] at hk; simp at hk
        | cons v vs => exact ⟨v, by simp⟩
      obtain ⟨w, -, hr⟩ := hagree src v hvm
      have hok : WriteOk fr dst := by
        cases dst with
        | reg r =>
          simp only [WriteOk]
          simp only [editLocCode, locCode] at hd
          split at hd
          · rename_i ha; exact reserved_false_of_allocatableIn ha
          · cases hd
        | slot i => trivial
        | inArg i =>
          simp only [editLocCode, locCode] at hd
          simp only [WriteOk, hin]
          split at hd <;> simp_all
        | outArg i => trivial
      obtain ⟨regs', fr', hwr⟩ := Xl.write_ok (regs := regs) hok w
      obtain ⟨hread, hother, hctl, hsz⟩ := Xl.write_spec hsize hwr
      refine ⟨regs', fr', by simp [Xl.execInst, hr, hwr], hsz, hctl, ?_⟩
      exact hagree.stepMove (by rw [hread, hr]) hother
    · simp [hd, hs, hcell, hk, throw, throwThe, MonadExceptOf.throw] at hv
  · simp [hd, hs, hcell, throw, throwThe, MonadExceptOf.throw] at hv

/-! ## Conditional branches -/

theorem jcc_substitute {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {cond : X86.Condition}
    {t f : Edge VReg} {ls : List Loc} {t' : Term Loc}
    (h : (Term.jcc p pargs defs cond t f).substitute ls [[], []] = some t') :
    ∃ pargs' defs', t' = .jcc p pargs' defs' cond ⟨t.target, []⟩ ⟨f.target, []⟩ ∧
      (Inst.op p defs pargs).substitute ls = some (.op p defs' pargs') := by
  simp only [Term.substitute, Term.edges, List.length_cons, List.length_nil, beq_self_eq_true,
    ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil] at h
  simp only [Inst.substitute, Option.bind_eq_bind]
  cases hs : substituteArgs pargs ls with
  | none => simp [hs] at h
  | some r =>
    obtain ⟨pargs', rest⟩ := r
    by_cases hl : rest.length = defs.length
    · simp [hs, hl, guard] at h ⊢
      exact ⟨pargs', rest, h.symm, rfl, rfl⟩
    · simp [hs, hl, guard, failure] at h

theorem jcc_sound {c : Ctx} {a a' : AState} {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg}
    {cond : X86.Condition} {t f : Edge VReg} {ls : List Loc} {defs' : List Loc} {pargs' : List (XArg Loc)}
    (hv : stepTerm c a (.jcc p pargs defs cond t f) ls = .ok a')
    (hsub : (Inst.op p defs pargs).substitute ls = some (.op p defs' pargs'))
    {ρ ρ' : Env} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : X86.Memory} {ctx : Word} {taken : Bool}
    (hagree : a.Agree ρ (Xl.read regs fr)) (hsize : regs.size = 16) (hin : fr.inArgs.size = c.stackParams)
    (hxv : execJcc p pargs defs cond ρ mem ctx = some (ρ', mem', taken)) :
    ∃ bs', bindRow p defs' pargs' = some bs' ∧ ∃ regs' fr' flags,
      Xl.execBound [(p, bs')] regs fr mem ctx = some (regs', fr', mem', flags) ∧
      jccTaken cond flags = some taken ∧ regs'.size = 16 ∧ Xl.Frame.SameCtl fr fr' ∧
      a'.Agree ρ' (Xl.read regs' fr') := by
  simp only [stepTerm] at hv
  have hshapeRow : rowShapeOk p defs pargs false = true := by
    cases h : rowShapeOk p defs pargs false
    · simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hv
    · rfl
  simp only [hshapeRow, ↓reduceIte] at hv
  simp only [execJcc, Option.bind_eq_bind, Option.bind_eq_some_iff] at hxv
  obtain ⟨bs, hbs, ⟨ρ₁, mem₁, fl⟩, hrun, tk, htk, he⟩ := hxv
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨bs', hbs', regs', fr', hxl, hs, hctl, hag⟩ :=
    single_sound (a' := a') hshapeRow hv hsub hbs hagree hsize hin hrun
  exact ⟨bs', hbs', regs', fr', fl, hxl, htk, hs, hctl, hag⟩

end IxCC.Xv.Validate

