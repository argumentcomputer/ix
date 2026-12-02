import IxCC.Lir.Opt.MergeJump
import IxCC.Lir.Proof.Steps
import IxCC.Lir.Proof.Run
import IxCC.Sem.Forward

/-!
# Soundness of forward jump-block coalescing (`Lir.Opt.MergeJump`)

Proves `mergeJumpSite_sim`: `mergeJumpSite p fi a b = some q` simulates `p` with exact
value/memory equality and identity clock map `id`, via a direct `Sem.Forward` simulation.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir

/-! ## Structural facts from `mergeJumpMode` -/

private structure MJFacts (F : Func) (a b : Label) (blkA blkB : Block) (clearB : Bool) : Prop where
  hlt : a < b
  ha : F.blocks[a]? = some blkA
  hb : F.blocks[b]? = some blkB
  haLt : a < F.blocks.size
  hbLt : b < F.blocks.size
  htermA : blkA.term = .jump { target := b, args := [] }
  hparamsB : blkB.params = []
  hedgesB : ∀ e ∈ blkB.term.edges, decide (e.target ≤ a) = decide (e.target ≤ b)
  hsole : clearB = true → ∀ u, u < F.blocks.size → u ≠ a →
    ∀ blk, F.blocks[u]? = some blk → ∀ e ∈ blk.term.edges, e.target ≠ b

private theorem mjFacts_of_mode {F : Func} {a b : Label} {clearB : Bool}
    (hmode : mergeJumpMode F a b = some clearB) :
    ∃ blkA blkB, MJFacts F a b blkA blkB clearB := by
  unfold mergeJumpMode at hmode
  by_cases hlt : a < b
  · rw [ite_eq_right (by simp [hlt])] at hmode
    cases ha : F.blocks[a]? with
    | none => rw [ha] at hmode; cases hmode
    | some blkA =>
        cases hb : F.blocks[b]? with
        | none => rw [ha, hb] at hmode; cases hmode
        | some blkB =>
            rw [ha, hb] at hmode
            dsimp only at hmode
            split at hmode
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true] at hcond
              obtain ⟨⟨htermA, hparamsB⟩, hedgesB⟩ := hcond
              have haLt : a < F.blocks.size := (Array.getElem?_eq_some_iff.1 ha).1
              have hbLt : b < F.blocks.size := (Array.getElem?_eq_some_iff.1 hb).1
              have hsole : clearB = true → ∀ u, u < F.blocks.size → u ≠ a →
                  ∀ blk, F.blocks[u]? = some blk → ∀ e ∈ blk.term.edges, e.target ≠ b := by
                intro hcb u hu hne blk hbu e he
                split at hmode
                · rename_i his
                  unfold isSolePred at his
                  rw [List.all_eq_true] at his
                  have hu' := his u (List.mem_range.2 hu)
                  have hbeq : (u == a) = false := beq_false_of_ne hne
                  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbu, List.all_eq_true] at hu'
                  have he' := hu' e he
                  simpa [bne_iff_ne] using he'
                · split at hmode
                  · cases hmode; cases hcb
                  · cases hmode
              exact ⟨blkA, blkB, ⟨hlt, ha, hb, haLt, hbLt, htermA, hparamsB, hedgesB, hsole⟩⟩
            · cases hmode
  · rw [ite_eq_left (by simp [hlt])] at hmode; cases hmode

private theorem mjFacts_ne_b_of_edge {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) {e : Edge} (he : e ∈ blkB.term.edges) :
    e.target ≠ b := by
  intro hEq
  have h1 := hf.hedgesB e he
  rw [hEq] at h1
  have hgt : ¬(b ≤ a) := Nat.not_le.2 hf.hlt
  simp [hgt] at h1

/-! ## Block lookup lemmas for `buildMergedJumpFunc` -/

private def mergedBlk (blkA blkB : Block) : Block :=
  { blkA with body := blkA.body ++ blkB.body, term := blkB.term }

private theorem buildMJ_params (F : Func) (a b : Label) (clearB : Bool) :
    (buildMergedJumpFunc F a b clearB).params = F.params := by
  unfold buildMergedJumpFunc
  cases F.blocks[a]? <;> cases F.blocks[b]? <;> rfl

private theorem buildMJ_blocks_a {F : Func} {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hf : MJFacts F a b blkA blkB clearB) :
    (buildMergedJumpFunc F a b clearB).blocks[a]? = some (mergedBlk blkA blkB) := by
  unfold buildMergedJumpFunc mergedBlk
  rw [hf.ha, hf.hb]; dsimp only
  have hne : a ≠ b := Nat.ne_of_lt hf.hlt
  cases clearB <;> simp [hf.haLt, Ne.symm hne]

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

private inductive MJFrameRel (fi : FunId) (a b : Label) (nA : Nat) (clearB : Bool) : Frame → Frame → Prop
  | other {fr : Frame} (hne : fr.fn ≠ fi) : MJFrameRel fi a b nA clearB fr fr
  | same {fr : Frame} (hfn : fr.fn = fi)
      (hna : fr.label = a → fr.pos ≤ nA)
      (hnb : clearB = true → fr.label ≠ b) :
      MJFrameRel fi a b nA clearB fr fr
  | merged {fr₁ fr₂ : Frame}
      (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi)
      (hl₁ : fr₁.label = b) (hl₂ : fr₂.label = a)
      (hp : fr₂.pos = nA + fr₁.pos)
      (he : fr₂.env = fr₁.env)
      (hd : fr₂.dsts = fr₁.dsts) :
      MJFrameRel fi a b nA clearB fr₁ fr₂

private inductive MJRestRel (fi : FunId) (a b : Label) (nA : Nat) (clearB : Bool) :
    List Frame → List Frame → Prop
  | nil : MJRestRel fi a b nA clearB [] []
  | cons {fr₁ fr₂ : Frame} {r₁ r₂ : List Frame} :
      MJFrameRel fi a b nA clearB fr₁ fr₂ → MJRestRel fi a b nA clearB r₁ r₂ →
      MJRestRel fi a b nA clearB (fr₁ :: r₁) (fr₂ :: r₂)

private def MJStateRel (fi : FunId) (a b : Label) (nA : Nat) (clearB : Bool) (s₁ s₂ : State) : Prop :=
  s₁.mem = s₂.mem ∧ s₁.ctx = s₂.ctx ∧ MJRestRel fi a b nA clearB s₁.stack s₂.stack

private theorem mj_enter_rel {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) })
    {g : FunId} {vals : List Word} {callee : Frame}
    (hent : enter p g vals = some callee) :
    enter q g vals = some callee ∧ MJFrameRel fi a b blkA.body.size clearB callee callee := by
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
  · exact MJFrameRel.same (hfn.trans hgf) (fun _ => by rw [hp0]; exact Nat.zero_le _)
      (fun _ => by rw [hl0]; exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) hf.hlt))
  · exact MJFrameRel.other (hfn.symm ▸ hgf)

private theorem mj_ret_caller {fi : FunId} {a b : Label} {nA : Nat} {clearB : Bool}
    {c₁ c₂ : Frame} {vals : List Word} {ρ : Env}
    (hc : MJFrameRel fi a b nA clearB c₁ c₂)
    (hbp : bindParams c₁.env c₁.dsts vals = some ρ) :
    bindParams c₂.env c₂.dsts vals = some ρ ∧
      MJFrameRel fi a b nA clearB { c₁ with env := ρ, dsts := [] } { c₂ with env := ρ, dsts := [] } := by
  cases hc with
  | other hne => exact ⟨hbp, MJFrameRel.other hne⟩
  | same hfn hna hnb => exact ⟨hbp, MJFrameRel.same hfn hna hnb⟩
  | merged hfn₁ hfn₂ hl₁ hl₂ hp he hd =>
      rw [he, hd]
      exact ⟨hbp, MJFrameRel.merged hfn₁ hfn₂ hl₁ hl₂ hp rfl rfl⟩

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
    {ρ : Env} {e : Edge} {s₁' : State} {tick : Bool}
    (hfn₁ : fr₁.fn = fi) (hfn₂ : fr₂.fn = fi) (hd : fr₂.dsts = fr₁.dsts)
    (hrest : MJRestRel fi a b blkA.body.size clearB rest₁ rest₂)
    (hnb : clearB = true → e.target ≠ b)
    (htick : decide (e.target ≤ fr₂.label) = decide (e.target ≤ fr₁.label))
    (ht : takeEdge F { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ e = .next s₁' tick) :
    ∃ s₂', takeEdge (buildMergedJumpFunc F a b clearB) { mem, ctx, stack := fr₂ :: rest₂ } fr₂ rest₂ ρ e = .next s₂' tick ∧
      MJStateRel fi a b blkA.body.size clearB s₁' s₂' := by
  unfold takeEdge at ht ⊢
  cases htb : F.blocks[e.target]? with
  | none => simp [htb] at ht
  | some tb =>
      rw [htb] at ht
      have htb2 : ∃ tb2, (buildMergedJumpFunc F a b clearB).blocks[e.target]? = some tb2 ∧ tb2.params = tb.params := by
        by_cases hta : e.target = a
        · subst hta
          have hEq : tb = blkA := Option.some.inj (htb.symm.trans hf.ha)
          subst tb
          exact ⟨mergedBlk blkA blkB, buildMJ_blocks_a hf, rfl⟩
        · exact ⟨tb, by rw [buildMJ_blocks_other hf hta hnb, htb], rfl⟩
      obtain ⟨tb2, htb2Eq, hparamsEq⟩ := htb2
      rw [htb2Eq]
      cases hev : evalArgs ρ e.args with
      | none => simp [hev] at ht
      | some vals =>
          rw [hev] at ht; dsimp only at ht ⊢
          rw [hparamsEq]
          cases hbp : bindParams ρ tb.params vals with
          | none => simp [hbp] at ht
          | some ρ' =>
              rw [hbp] at ht; dsimp only at ⊢
              simp only [Step.next.injEq] at ht
              obtain ⟨rfl, rfl⟩ := ht
              rw [htick]
              have hfrEq : ({ fr₂ with label := e.target, pos := 0, env := ρ' } : Frame) =
                  { fr₁ with label := e.target, pos := 0, env := ρ' } := by
                cases fr₁; cases fr₂; simp only at hfn₁ hfn₂ hd; simp [hfn₁, hfn₂, hd]
              exact ⟨_, rfl, rfl, rfl, .cons
                (by rw [hfrEq]; exact MJFrameRel.same hfn₁ (fun _ => Nat.zero_le _) hnb) hrest⟩

/-! ## Step simulation for `next` -/

private theorem mj_step_next {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) })
    {mem : X86.Memory} {ctx : Word} {fr₁ fr₂ : Frame} {rest₁ rest₂ : List Frame}
    {s₁' : State} {tick : Bool}
    (hfr : MJFrameRel fi a b blkA.body.size clearB fr₁ fr₂)
    (hrest : MJRestRel fi a b blkA.body.size clearB rest₁ rest₂)
    (hs : step p { mem, ctx, stack := fr₁ :: rest₁ } = .next s₁' tick) :
    ∃ c s₂', Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
      tick.toNat ≤ c ∧ MJStateRel fi a b blkA.body.size clearB s₁' s₂' := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildMergedJumpFunc F a b clearB) := by
    rw [hq]; simp [hfiLt]
  have hOne : ∀ {s₂' : State},
      step q { mem, ctx, stack := fr₂ :: rest₂ } = .next s₂' tick →
      MJStateRel fi a b blkA.body.size clearB s₁' s₂' →
      ∃ c s₂', Sem.Star (semStep q) { mem, ctx, stack := fr₂ :: rest₂ } c s₂' ∧
        tick.toNat ≤ c ∧ MJStateRel fi a b blkA.body.size clearB s₁' s₂' :=
    fun hqst hrel' => ⟨tick.toNat, _, Sem.Star.single (semStep_next.2 hqst), Nat.le_refl _, hrel'⟩
  cases hfr with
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
                              ⟨rfl, rfl, .cons hcal (.cons (MJFrameRel.other hne) hrest)⟩
                | assign x rhs =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                          ⟨rfl, rfl, .cons (MJFrameRel.other hne) hrest⟩
                | limb r1 r2 op =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                          ⟨rfl, rfl, .cons (MJFrameRel.other hne) hrest⟩
                | store w m' a' =>
                    rw [hst] at hs; dsimp only at hs
                    cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
                    | none => rw [hex] at hs; cases hs
                    | some pair =>
                        rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                        exact hOne (step_stmt (hqg.trans hpg) hblk hpos hst rfl hex)
                          ⟨rfl, rfl, .cons (MJFrameRel.other hne) hrest⟩
              · rw [dite_eq_right (fun h => absurd h hpos)] at hs
                have hte : ∀ (ρ : Env) (e : Edge),
                    takeEdge G { mem, ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ e = .next s₁' tick →
                    ∃ s₂', takeEdge G { mem, ctx, stack := fr₁ :: rest₂ } fr₁ rest₂ ρ e = .next s₂' tick ∧
                      MJStateRel fi a b blkA.body.size clearB s₁' s₂' := by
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
                              exact ⟨_, rfl, rfl, rfl, .cons (MJFrameRel.other hne) hrest⟩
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
                                obtain ⟨hbp2, hc'⟩ := mj_ret_caller hc hbp
                                exact hOne (step_ge_ret_caller (hqg.trans hpg) hblk hpos ht hev hbp2)
                                  ⟨rfl, rfl, .cons hc' hr⟩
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
                              ⟨rfl, rfl, .cons hcal hrest⟩
                | fail _ => rw [ht] at hs; cases hs
                | trap => rw [ht] at hs; cases hs
  | same hfn hna hnb =>
      have hpfi' : p.funcs[fr₁.fn]? = some F := hfn ▸ hpfi
      have hqfi' : q.funcs[fr₁.fn]? = some (buildMergedJumpFunc F a b clearB) := hfn ▸ hqfi
      by_cases hla : fr₁.label = a
      · have hposLe : fr₁.pos ≤ blkA.body.size := hna hla
        have hblk1 : F.blocks[fr₁.label]? = some blkA := hla ▸ hf.ha
        have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₁.label]? = some (mergedBlk blkA blkB) := by
          rw [hla]; exact buildMJ_blocks_a hf
        by_cases hpos : fr₁.pos < blkA.body.size
        · have hpos2 : fr₁.pos < (mergedBlk blkA blkB).body.size := by
            simp only [mergedBlk, Array.size_append]; omega
          have hstEq : (mergedBlk blkA blkB).body[fr₁.pos]'hpos2 = blkA.body[fr₁.pos]'hpos := by
            simp [mergedBlk, Array.getElem_append_left hpos]
          have hleNext : fr₁.pos + 1 ≤ blkA.body.size := hpos
          unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs
          rw [hblk1] at hs; dsimp only at hs; rw [dite_eq_left hpos] at hs
          cases hst : blkA.body[fr₁.pos] with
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
                      exact hOne (step_call hqfi' hblk2 hpos2 (hstEq.trans hst) hev hent2)
                        ⟨rfl, rfl, .cons hcal (.cons (MJFrameRel.same hfn (fun _ => hleNext) hnb) hrest)⟩
          | assign x rhs =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex)
                    ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun _ => hleNext) hnb) hrest⟩
          | limb r1 r2 op =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex)
                    ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun _ => hleNext) hnb) hrest⟩
          | store w m' a' =>
              rw [hst] at hs; dsimp only at hs
              cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
              | none => rw [hex] at hs; cases hs
              | some pair =>
                  rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                  exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl hex)
                    ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun _ => hleNext) hnb) hrest⟩
        · -- `fr₁.pos = blkA.body.size`: source jumps `a → b` in 0 ticks; target stutters!
          have hpEq : fr₁.pos = blkA.body.size := Nat.le_antisymm hposLe (Nat.le_of_not_lt hpos)
          rw [step_ge_jump hpfi' hblk1 hpos hf.htermA] at hs
          unfold takeEdge at hs
          rw [hf.hb] at hs
          simp only [hf.hparamsB, evalArgs, bindParams, List.mapM_nil, pure,
            hla, Nat.not_le.2 hf.hlt, decide_false, Step.next.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          exact ⟨0, _, Sem.Star.refl _, Nat.le_refl 0,
            rfl, rfl, .cons (MJFrameRel.merged hfn hfn rfl hla (by simp [hpEq]) rfl rfl) hrest⟩
      · -- `fr₁.label ≠ a` (and `clearB = true → fr₁.label ≠ b`): block is identical in `q`!
        unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs
        cases hblk : F.blocks[fr₁.label]? with
        | none => rw [hblk] at hs; cases hs
        | some blk =>
            rw [hblk] at hs; dsimp only at hs
            have hlblLt : fr₁.label < F.blocks.size := (Array.getElem?_eq_some_iff.1 hblk).1
            have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₁.label]? = some blk := by
              rw [buildMJ_blocks_other hf hla hnb, hblk]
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
                          exact hOne (step_call hqfi' hblk2 hpos hst hev hent2)
                            ⟨rfl, rfl, .cons hcal (.cons (MJFrameRel.same hfn (fun h => absurd h hla) hnb) hrest)⟩
              | assign x rhs =>
                  rw [hst] at hs; dsimp only at hs
                  cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
                  | none => rw [hex] at hs; cases hs
                  | some pair =>
                      rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                      exact hOne (step_stmt hqfi' hblk2 hpos hst rfl hex)
                        ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun h => absurd h hla) hnb) hrest⟩
              | limb r1 r2 op =>
                  rw [hst] at hs; dsimp only at hs
                  cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
                  | none => rw [hex] at hs; cases hs
                  | some pair =>
                      rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                      exact hOne (step_stmt hqfi' hblk2 hpos hst rfl hex)
                        ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun h => absurd h hla) hnb) hrest⟩
              | store w m' a' =>
                  rw [hst] at hs; dsimp only at hs
                  cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
                  | none => rw [hex] at hs; cases hs
                  | some pair =>
                      rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                      exact hOne (step_stmt hqfi' hblk2 hpos hst rfl hex)
                        ⟨rfl, rfl, .cons (MJFrameRel.same hfn (fun h => absurd h hla) hnb) hrest⟩
            · rw [dite_eq_right (fun h => absurd h hpos)] at hs
              have hEdgeNeB : ∀ e ∈ blk.term.edges, clearB = true → e.target ≠ b :=
                fun e he hcb => hf.hsole hcb fr₁.label hlblLt hla blk hblk e he
              cases ht : blk.term with
              | jump e =>
                  rw [ht] at hs; dsimp only at hs
                  obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn hfn rfl hrest
                    (hEdgeNeB e (by simp [ht, Term.edges])) rfl hs
                  exact hOne (by rw [step_ge_jump hqfi' hblk2 hpos ht]; exact hte2) hrel'
              | br c w a' b' t f =>
                  rw [ht] at hs; dsimp only at hs
                  cases ha' : a'.eval fr₁.env with
                  | none => simp [ha'] at hs
                  | some va =>
                      cases hb' : b'.eval fr₁.env with
                      | none => simp [ha', hb'] at hs
                      | some vb =>
                          rw [ha', hb'] at hs; dsimp only at hs
                          have heMem : (if c.holds w va vb then t else f) ∈ blk.term.edges := by
                            rw [ht]; split <;> simp [Term.edges]
                          obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn hfn rfl hrest
                            (hEdgeNeB _ heMem) rfl hs
                          exact hOne (by rw [step_ge_br hqfi' hblk2 hpos ht ha' hb']; exact hte2) hrel'
              | brOvf o x a' b' ok ovf =>
                  rw [ht] at hs; dsimp only at hs
                  cases ha' : a'.eval fr₁.env with
                  | none => simp [ha'] at hs
                  | some va =>
                      cases hb' : b'.eval fr₁.env with
                      | none => simp [ha', hb'] at hs
                      | some vb =>
                          rw [ha', hb'] at hs; dsimp only at hs
                          have heMem : (if (o.eval va vb).2 then ovf else ok) ∈ blk.term.edges := by
                            rw [ht]; split <;> simp [Term.edges]
                          obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn hfn rfl hrest
                            (hEdgeNeB _ heMem) rfl hs
                          exact hOne (by rw [step_ge_brOvf hqfi' hblk2 hpos ht ha' hb']; exact hte2) hrel'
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
                              obtain ⟨hbp2, hc'⟩ := mj_ret_caller hc hbp
                              exact hOne (step_ge_ret_caller hqfi' hblk2 hpos ht hev hbp2)
                                ⟨rfl, rfl, .cons hc' hr⟩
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
                          exact hOne (step_ge_tail hqfi' hblk2 hpos ht hev hent2)
                            ⟨rfl, rfl, .cons hcal hrest⟩
              | fail _ => rw [ht] at hs; cases hs
              | trap => rw [ht] at hs; cases hs
  | merged hfn₁ hfn₂ hl₁ hl₂ hp he hd =>
      have hpfi' : p.funcs[fr₁.fn]? = some F := hfn₁ ▸ hpfi
      have hqfi' : q.funcs[fr₂.fn]? = some (buildMergedJumpFunc F a b clearB) := hfn₂ ▸ hqfi
      have hblk1 : F.blocks[fr₁.label]? = some blkB := hl₁ ▸ hf.hb
      have hblk2 : (buildMergedJumpFunc F a b clearB).blocks[fr₂.label]? = some (mergedBlk blkA blkB) := by
        rw [hl₂]; exact buildMJ_blocks_a hf
      unfold step at hs; dsimp only at hs; rw [hpfi'] at hs; dsimp only at hs; rw [hblk1] at hs; dsimp only at hs
      by_cases hpos : fr₁.pos < blkB.body.size
      · rw [dite_eq_left hpos] at hs
        have hpos2 : fr₂.pos < (mergedBlk blkA blkB).body.size := by
          simp only [mergedBlk, Array.size_append, hp]; omega
        have hstEq : (mergedBlk blkA blkB).body[fr₂.pos]'hpos2 = blkB.body[fr₁.pos]'hpos := by
          simp only [mergedBlk]
          have hge : blkA.body.size ≤ fr₂.pos := by omega
          rw [Array.getElem_append_right hge]
          congr 1; omega
        cases hst : blkB.body[fr₁.pos] with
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
                    exact hOne (step_call hqfi' hblk2 hpos2 (hstEq.trans hst) (he ▸ hev) hent2)
                      ⟨rfl, rfl, .cons hcal (.cons (MJFrameRel.merged hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) he rfl) hrest)⟩
        | assign x rhs =>
            rw [hst] at hs; dsimp only at hs
            cases hex : (Stmt.assign x rhs).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl (he ▸ hex))
                  ⟨rfl, rfl, .cons (MJFrameRel.merged hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) rfl hd) hrest⟩
        | limb r1 r2 op =>
            rw [hst] at hs; dsimp only at hs
            cases hex : (Stmt.limb r1 r2 op).exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl (he ▸ hex))
                  ⟨rfl, rfl, .cons (MJFrameRel.merged hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) rfl hd) hrest⟩
        | store w m' a' =>
            rw [hst] at hs; dsimp only at hs
            cases hex : (Stmt.store w m' a').exec fr₁.env mem ctx with
            | none => rw [hex] at hs; cases hs
            | some pair =>
                rw [hex] at hs; simp only [Step.next.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
                exact hOne (step_stmt hqfi' hblk2 hpos2 (hstEq.trans hst) rfl (he ▸ hex))
                  ⟨rfl, rfl, .cons (MJFrameRel.merged hfn₁ hfn₂ hl₁ hl₂ (by simp [hp, Nat.add_assoc]) rfl hd) hrest⟩
      · rw [dite_eq_right (fun h => absurd h hpos)] at hs
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA blkB).body.size := by
          simp only [mergedBlk, Array.size_append, hp]; omega
        cases ht : blkB.term with
        | jump e =>
            rw [ht] at hs; dsimp only at hs
            have heMem : e ∈ blkB.term.edges := by simp [ht, Term.edges]
            have ht2 : (mergedBlk blkA blkB).term = .jump e := by simp [mergedBlk, ht]
            obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest
              (fun _ => mjFacts_ne_b_of_edge hf heMem)
              (by rw [hl₁, hl₂]; exact hf.hedgesB e heMem) hs
            exact hOne (by rw [step_ge_jump hqfi' hblk2 hpos2 ht2, he]; exact hte2) hrel'
        | br c w a' b' t f =>
            rw [ht] at hs; dsimp only at hs
            cases ha' : a'.eval fr₁.env with
            | none => simp [ha'] at hs
            | some va =>
                cases hb' : b'.eval fr₁.env with
                | none => simp [ha', hb'] at hs
                | some vb =>
                    rw [ha', hb'] at hs; dsimp only at hs
                    have heMem : (if c.holds w va vb then t else f) ∈ blkB.term.edges := by
                      rw [ht]; split <;> simp [Term.edges]
                    have ht2 : (mergedBlk blkA blkB).term = .br c w a' b' t f := by simp [mergedBlk, ht]
                    obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest
                      (fun _ => mjFacts_ne_b_of_edge hf heMem)
                      (by rw [hl₁, hl₂]; exact hf.hedgesB _ heMem) hs
                    exact hOne (by rw [step_ge_br hqfi' hblk2 hpos2 ht2 (he ▸ ha') (he ▸ hb'), he]; exact hte2) hrel'
        | brOvf o x a' b' ok ovf =>
            rw [ht] at hs; dsimp only at hs
            cases ha' : a'.eval fr₁.env with
            | none => simp [ha'] at hs
            | some va =>
                cases hb' : b'.eval fr₁.env with
                | none => simp [ha', hb'] at hs
                | some vb =>
                    rw [ha', hb'] at hs; dsimp only at hs
                    have heMem : (if (o.eval va vb).2 then ovf else ok) ∈ blkB.term.edges := by
                      rw [ht]; split <;> simp [Term.edges]
                    have ht2 : (mergedBlk blkA blkB).term = .brOvf o x a' b' ok ovf := by simp [mergedBlk, ht]
                    obtain ⟨s₂', hte2, hrel'⟩ := mj_takeEdge_fi hf hfn₁ hfn₂ hd hrest
                      (fun _ => mjFacts_ne_b_of_edge hf heMem)
                      (by rw [hl₁, hl₂]; exact hf.hedgesB _ heMem) hs
                    exact hOne (by rw [step_ge_brOvf hqfi' hblk2 hpos2 ht2 (he ▸ ha') (he ▸ hb'), he]; exact hte2) hrel'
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
                        obtain ⟨hbp2, hc'⟩ := mj_ret_caller hc hbp
                        exact hOne (step_ge_ret_caller hqfi' hblk2 hpos2 (by simp [mergedBlk, ht]) (he ▸ hev) hbp2)
                          ⟨rfl, rfl, .cons hc' hr⟩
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
                    exact hOne (step_ge_tail hqfi' hblk2 hpos2 (by simp [mergedBlk, ht]) (he ▸ hev) hent2)
                      ⟨rfl, rfl, .cons hcal hrest⟩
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
    (hfr : MJFrameRel fi a b blkA.body.size clearB fr₁ fr₂)
    (hrest : MJRestRel fi a b blkA.body.size clearB rest₁ rest₂)
    (hfin : Sem.Final (semStep p { mem, ctx, stack := fr₁ :: rest₁ }) r)
    (hns : r ≠ .stuck) :
    Sem.Final (semStep q { mem, ctx, stack := fr₂ :: rest₂ }) r := by
  have hfiLt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hpfi).1
  have hqfi : q.funcs[fi]? = some (buildMergedJumpFunc F a b clearB) := by
    rw [hq]; simp [hfiLt]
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
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
        exact step_ge_ret_done (hqg.trans hpg) hblk hpos ht hev
    | same hfn _ hnb =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn ▸ hpfi)); subst G
        by_cases hla : fr₁.label = a
        · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
          rw [hB, hf.htermA] at ht; cases ht
        · exact step_ge_ret_done (hfn ▸ hqfi) (by rw [buildMJ_blocks_other hf hla hnb, hblk]) hpos ht hev
    | merged hfn₁ hfn₂ hl₁ hl₂ hp he _ =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA blkB).body.size := by simp only [mergedBlk, Array.size_append, hp]; omega
        exact step_ge_ret_done (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2 (by simp [mergedBlk, ht]) (he ▸ hev)
  · intro fl hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := mj_fail_inv hs
    cases hfr with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
        exact step_ge_fail (hqg.trans hpg) hblk hpos ht
    | same hfn _ hnb =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn ▸ hpfi)); subst G
        by_cases hla : fr₁.label = a
        · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
          rw [hB, hf.htermA] at ht; cases ht
        · exact step_ge_fail (hfn ▸ hqfi) (by rw [buildMJ_blocks_other hf hla hnb, hblk]) hpos ht
    | merged hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA blkB).body.size := by simp only [mergedBlk, Array.size_append, hp]; omega
        exact step_ge_fail (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2 (by simp [mergedBlk, ht])
  · intro hs
    obtain ⟨G, B, hpg, hblk, hpos, ht⟩ := mj_trap_inv hs
    cases hfr with
    | other hne =>
        have hqg : q.funcs[fr₁.fn]? = p.funcs[fr₁.fn]? := by rw [hq]; simp [Ne.symm hne]
        exact step_ge_trap (hqg.trans hpg) hblk hpos ht
    | same hfn _ hnb =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn ▸ hpfi)); subst G
        by_cases hla : fr₁.label = a
        · have hB : B = blkA := Option.some.inj (hblk.symm.trans (hla ▸ hf.ha))
          rw [hB, hf.htermA] at ht; cases ht
        · exact step_ge_trap (hfn ▸ hqfi) (by rw [buildMJ_blocks_other hf hla hnb, hblk]) hpos ht
    | merged hfn₁ hfn₂ hl₁ hl₂ hp _ _ =>
        have hGF : G = F := Option.some.inj (hpg.symm.trans (hfn₁ ▸ hpfi)); subst G
        have hB : B = blkB := Option.some.inj (hblk.symm.trans (hl₁ ▸ hf.hb)); subst B
        have hpos2 : ¬fr₂.pos < (mergedBlk blkA blkB).body.size := by simp only [mergedBlk, Array.size_append, hp]; omega
        exact step_ge_trap (hfn₂ ▸ hqfi) (by rw [hl₂]; exact buildMJ_blocks_a hf) hpos2 (by simp [mergedBlk, ht])

/-! ## Main `Sem.Forward` and `Sem.Sim` theorems -/

private theorem mergeJumpSite_forward {p q : Program} {F : Func} {fi : FunId}
    {a b : Label} {blkA blkB : Block} {clearB : Bool}
    (hpfi : p.funcs[fi]? = some F)
    (hf : MJFacts F a b blkA blkB clearB)
    (hq : q = { p with funcs := p.funcs.set! fi (buildMergedJumpFunc F a b clearB) }) :
    Sem.Forward (semStep p) (semStep q) Eq (MJStateRel fi a b blkA.body.size clearB) := by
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
          obtain ⟨blkA, blkB, hf⟩ := mjFacts_of_mode hmode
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
              have hrel0 : MJStateRel fi a b blkA.body.size clearB
                  { mem := mem, ctx := ctx, stack := [fr₁] }
                  { mem := mem, ctx := ctx, stack := [fr₁] } :=
                ⟨rfl, rfl, .cons hfrRel .nil⟩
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

end IxCC.Lir.Opt
