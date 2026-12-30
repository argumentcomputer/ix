import IxCC.Lir.Opt.Driver
import IxCC.Lir.Proof.Opt.Summary
import IxCC.Lir.Proof.Opt.Inline
import IxCC.Lir.Proof.Opt.Unroll
import IxCC.Lir.Opt.Proof.Unroll
import IxCC.Lir.Proof.Opt.VersionFunc
import IxCC.Lir.Proof.Opt.MergeJump
import IxCC.Lir.Proof.Opt.IfConv
import IxCC.Lir.Proof.Opt.SinkLoad
import IxCC.Lir.Proof.Run
import IxCC.Lir.Proof.Split
import IxCC.Sem.Forward
import IxCC.Sem.Simulation

/-!
# End-to-end simulation and refinement soundness for `Lir.Opt`

Proves the formal soundness theorems for the validated Lir SSA optimizer using
a **Lazy-Segment-Sync** forward simulation (`Sem.Forward`):
- `checkProgramWithPlan_forward`: any program pair `(p, q)` accepted by the
  trusted validator `checkProgramWithPlan p q plan` satisfies a `Sem.Forward`
  diagram preserving exact values, memory, traps, and divergence.
- `checkProgramWithPlan_sim` & `check_sim`: clocked simulation `Sem.Sim Eq id`
  between `Lir.eval p` and `Lir.eval q`.
- `check_refines`: behaviour refinement `Sem.Behaviour.Refines Eq` (including
  termination, divergence, traps, and resource failures).
- `run_wellFormed`, `run_sim`, `run_refines`: end-to-end soundness of
  `Lir.Opt.run`.
- `validateCert_wellFormed`, `validateCert_sim`, `validateCert_refines`:
  soundness of external certificate replay `Lir.Opt.validateCert`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word Env Frame State Step semStep semStep_next
  semStep_fail semStep_trap semStep_done evalArgs bindParams execList enter takeEdge
  step step_stmt step_call step_term step_jump step_br step_brOvf step_ret_done
  step_ret_caller step_tail step_fail step_trap star_stmts fails_of_star star_of_step
  eval eval_mono runs_eval atState)

/-! ## `self` only adds accepted pairs -/

private theorem checkTerm_self_mono {F G : Func} {plan : FuncPlan} {L L' : Label} {st : SegState}
    {self : Option FunId} {t1 t2 : Term} (h : checkTerm F G plan L L' st t1 t2 = true) :
    checkTerm F G plan L L' st t1 t2 self = true := by
  cases t1 <;> cases t2 <;> first | exact h | simp [checkTerm] at h

private theorem checkCallsAndTerm_self_mono {F G : Func} {plan : FuncPlan}
    {sums : Array (Option CallSummary)} {self : Option FunId} {L L' : Label} {t1 t2 : Term} :
    ∀ (c1 c2 : List CallSplit) (invs : List BlockInv) (st : SegState),
      checkCallsAndTerm F G plan sums none L L' t1 t2 st c1 c2 invs = true →
      checkCallsAndTerm F G plan sums self L L' t1 t2 st c1 c2 invs = true
  | [], [], [], _, h => checkTerm_self_mono h
  | c1 :: r1, c2 :: r2, inv :: invs, st, h => by
      simp only [checkCallsAndTerm] at h ⊢
      cases hs : checkSeg (funcRegBound F) inv c1.after c2.after with
      | none => simp [hs] at h
      | some st' =>
          simp only [hs, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, checkCallsAndTerm_self_mono r1 r2 invs st' h.2⟩
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
      simp [checkCallsAndTerm] at h

private theorem checkBlock_self_mono {F G : Func} {plan : FuncPlan} {L : Label} {bp : BlockPlan}
    {sums : Array (Option CallSummary)} {self : Option FunId}
    (h : checkBlock F G plan L bp sums = true) : checkBlock F G plan L bp sums self = true := by
  unfold checkBlock at h ⊢
  cases hb1 : F.blocks[L]? with
  | none => rw [hb1] at h; cases h
  | some b1 =>
      cases hb2 : G.blocks[bp.target]? with
      | none => rw [hb1, hb2] at h; cases h
      | some b2 =>
          rw [hb1, hb2] at h
          simp only [Bool.and_eq_true] at h ⊢
          refine ⟨h.1, ?_⟩
          have h2 := h.2
          revert h2
          rcases splitByCalls b1.body.toList with ⟨seg1, calls1⟩
          rcases splitByCalls b2.body.toList with ⟨seg2, calls2⟩
          dsimp only
          cases checkSeg (funcRegBound F) bp.entryInv seg1 seg2 with
          | none => exact id
          | some st => exact checkCallsAndTerm_self_mono _ _ _ _

private theorem checkFuncWithPlan_self_mono {F G : Func} {fplan : FuncPlan}
    {sums : Array (Option CallSummary)} {self : Option FunId}
    (h : checkFuncWithPlan F G fplan sums = true) : checkFuncWithPlan F G fplan sums self = true := by
  unfold checkFuncWithPlan at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, checkBlockAt_eq] at h ⊢
  obtain ⟨⟨hhead, hall⟩, hextra⟩ := h
  refine ⟨⟨hhead, fun L hL => ?_⟩, fun ⟨L, bp⟩ hx => checkBlock_self_mono (hextra (L, bp) hx)⟩
  have hL' := hall L hL
  revert hL'
  cases fplan.blocks[L]? with
  | none => exact id
  | some o =>
      cases o with
      | none => exact id
      | some bp => exact checkBlock_self_mono

/-! ## Extracting validated facts from `checkProgramWithPlan` -/

private theorem checkProgramWithPlan_func {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true) {fi : FunId} {F : Func}
    (hF : p.funcs[fi]? = some F) :
    (q.funcs[fi]? = some F ∧ plan.funcs[fi]? = some none) ∨
    (∃ G fplan, q.funcs[fi]? = some G ∧ plan.funcs[fi]? = some (some fplan) ∧
      checkFuncWithPlan F G fplan plan.sums (some fi) = true) := by
  unfold checkProgramWithPlan at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨_, hszq⟩, hszp⟩, _⟩, hall⟩ := hp
  have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  have hmem : fi ∈ List.range p.funcs.size := List.mem_range.2 hlt
  have hfi := hall fi hmem
  have hltq : fi < q.funcs.size := by rw [hszq]; exact hlt
  have hltp : fi < plan.funcs.size := by rw [hszp]; exact hlt
  rw [hF, Array.getElem?_eq_getElem hltq, Array.getElem?_eq_getElem hltp] at hfi
  cases hpf : plan.funcs[fi] with
  | none =>
      rw [hpf] at hfi; simp only [beq_iff_eq] at hfi
      exact .inl ⟨by rw [Array.getElem?_eq_getElem hltq, ← hfi], by rw [Array.getElem?_eq_getElem hltp, hpf]⟩
  | some fplan =>
      rw [hpf] at hfi
      exact .inr ⟨q.funcs[fi], fplan, Array.getElem?_eq_getElem hltq,
        by rw [Array.getElem?_eq_getElem hltp, hpf], hfi⟩

/-- `fplan` contains plan `bp` for source block `L` (either as primary `blocks[L]` or in `extra`). -/
private def FuncPlan.HasPlan (fplan : FuncPlan) (L : Label) (bp : BlockPlan) : Prop :=
  fplan.blocks[L]? = some (some bp) ∨ (L, bp) ∈ fplan.extra

private theorem FuncPlan.findPlan_spec {fplan : FuncPlan} {L tgt : Label} {bp : BlockPlan}
    (h : fplan.findPlan L tgt = some bp) :
    fplan.HasPlan L bp ∧ bp.target = tgt := by
  unfold FuncPlan.findPlan at h
  have hExtra : ∀ {o : Option BlockPlan},
      (fplan.extra.find? fun (s, bp') => s == L && bp'.target == tgt).map Prod.snd = some bp →
      (L, bp) ∈ fplan.extra ∧ bp.target = tgt := by
    intro _ he
    rw [Option.map_eq_some_iff] at he
    obtain ⟨⟨s, bp'⟩, hfind, rfl⟩ := he
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨rfl, ht⟩ := hpred
    exact ⟨hmem, ht⟩
  cases hb : fplan.blocks[L]? with
  | none =>
      rw [hb] at h
      obtain ⟨hmem, ht⟩ := hExtra (o := none) h
      exact ⟨.inr hmem, ht⟩
  | some obp =>
      cases obp with
      | none =>
          rw [hb] at h
          obtain ⟨hmem, ht⟩ := hExtra (o := none) h
          exact ⟨.inr hmem, ht⟩
      | some bp0 =>
          rw [hb] at h
          by_cases ht : (bp0.target == tgt) = true
          · simp only [ht, ↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨.inl hb, by simpa using ht⟩
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hmem, ht'⟩ := hExtra (o := some bp0) h
            exact ⟨.inr hmem, ht'⟩

private theorem checkFuncWithPlan_block {F G : Func} {fplan : FuncPlan} {sums : Array (Option CallSummary)}
    {self : Option FunId}
    (hfp : checkFuncWithPlan F G fplan sums self = true) {L : Label} {bp : BlockPlan}
    (hbp : fplan.HasPlan L bp) :
    checkBlock F G fplan L bp sums self = true := by
  unfold checkFuncWithPlan at hfp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, checkBlockAt_eq] at hfp
  obtain ⟨⟨⟨⟨⟨_, _⟩, hsz⟩, _⟩, hall⟩, hextra⟩ := hfp
  rcases hbp with hprim | hmem
  · have hlt : L < fplan.blocks.size := (Array.getElem?_eq_some_iff.1 hprim).1
    have hltF : L < F.blocks.size := by rw [← hsz]; exact hlt
    have hL := hall L (List.mem_range.2 hltF)
    rw [hprim] at hL
    exact hL
  · exact hextra (L, bp) hmem

private theorem checkFuncWithPlan_entry {F G : Func} {fplan : FuncPlan} {sums : Array (Option CallSummary)}
    {self : Option FunId} (hfp : checkFuncWithPlan F G fplan sums self = true) :
    G.params = F.params ∧ G.results = F.results ∧
    ∃ fb0 gb0 bp0,
      F.blocks[0]? = some fb0 ∧ G.blocks[0]? = some gb0 ∧
      fplan.HasPlan 0 bp0 ∧
      bp0.target = 0 ∧ checkEntryInv F.params bp0.entryInv = true := by
  unfold checkFuncWithPlan at hfp
  simp only [Bool.and_eq_true, beq_iff_eq] at hfp
  obtain ⟨⟨⟨⟨⟨⟨hpar, hres⟩, _⟩, _⟩, hentry⟩, _⟩, _⟩ := hfp
  refine ⟨hpar, hres, ?_⟩
  cases hf0 : F.blocks[0]? with
  | none => rw [hf0] at hentry; cases hentry
  | some fb0 =>
      cases hg0 : G.blocks[0]? with
      | none => rw [hf0, hg0] at hentry; cases hentry
      | some gb0 =>
          cases hp0 : fplan.blocks[0]? with
          | none => rw [hf0, hg0, hp0] at hentry; cases hentry
          | some obp =>
              cases obp with
              | none => rw [hf0, hg0, hp0] at hentry; cases hentry
              | some bp0 =>
                  rw [hf0, hg0, hp0] at hentry
                  simp only [Bool.and_eq_true, beq_iff_eq] at hentry
                  exact ⟨fb0, gb0, bp0, rfl, rfl, .inl hp0, hentry.1.2, hentry.2⟩

/-! ## Lazy-Segment-Sync simulation relation (`TopFrameRel`, `CallerFrameRel`, `StateRel`) -/

/-- Witness data for the active (top) execution frame: `fr₁` is mid-segment inside
`done₁ ++ rem₁`, while `fr₂` is parked at the start of `seg₂` with memory `mem₂`
(= segment-entry memory `mem₀`). -/
structure TopFrameData (p q : Program) (plan : ProgPlan) (ctx : Word)
    (mem₁ : X86.Memory) (fr₁ : Frame) (mem₂ : X86.Memory) (fr₂ : Frame) : Type where
  fnEq : fr₂.fn = fr₁.fn
  dsts1 : fr₁.dsts = []
  dsts2 : fr₂.dsts = []
  F : Func
  G : Func
  fplan : FuncPlan
  bp : BlockPlan
  B₁ : Block
  B₂ : Block
  hF : p.funcs[fr₁.fn]? = some F
  hG : q.funcs[fr₁.fn]? = some G
  hFP : plan.funcs[fr₁.fn]? = some (some fplan)
  hBP : fplan.HasPlan fr₁.label bp
  hL' : fr₂.label = bp.target
  hB₁ : F.blocks[fr₁.label]? = some B₁
  hB₂ : G.blocks[bp.target]? = some B₂
  pre₁ : List Stmt
  done₁ : List Stmt
  rem₁ : List Stmt
  calls₁ : List CallSplit
  pre₂ : List Stmt
  seg₂ : List Stmt
  calls₂ : List CallSplit
  inv : BlockInv
  afterInvs : List BlockInv
  hBody₁ : B₁.body.toList = pre₁ ++ (done₁ ++ rem₁) ++ callsTail calls₁
  hBody₂ : B₂.body.toList = pre₂ ++ seg₂ ++ callsTail calls₂
  hNoCall₁ : ∀ s ∈ done₁ ++ rem₁, s.isCall = false
  hNoCall₂ : ∀ s ∈ seg₂, s.isCall = false
  hCallsNoCall₁ : ∀ c ∈ calls₁, ∀ s ∈ c.after, s.isCall = false
  hCallsNoCall₂ : ∀ c ∈ calls₂, ∀ s ∈ c.after, s.isCall = false
  hPos₁ : fr₁.pos = pre₁.length + done₁.length
  hPos₂ : fr₂.pos = pre₂.length
  ρ₁₀ : Env
  hFresh₁ : ∀ u, funcRegBound F ≤ u → ρ₁₀[u]? = none
  hInv : inv.Holds ρ₁₀ fr₂.env mem₂ ctx
  hDone₁ : execList ρ₁₀ mem₂ ctx done₁ = some (fr₁.env, mem₁)
  st : SegState
  hCheckSeg : checkSeg (funcRegBound F) inv (done₁ ++ rem₁) seg₂ = some st
  hCheckRest : checkCallsAndTerm F G fplan plan.sums (some fr₁.fn) fr₁.label bp.target B₁.term B₂.term st calls₁ calls₂ afterInvs = true

/-- Prop-level active frame relation (`Nonempty TopFrameData` or identical unchanged function). -/
def TopFrameRel (p q : Program) (plan : ProgPlan) (ctx : Word)
    (mem₁ : X86.Memory) (fr₁ : Frame) (mem₂ : X86.Memory) (fr₂ : Frame) : Prop :=
  Nonempty (TopFrameData p q plan ctx mem₁ fr₁ mem₂ fr₂) ∨
  (mem₁ = mem₂ ∧ fr₁ = fr₂ ∧ p.funcs[fr₁.fn]? = q.funcs[fr₁.fn]?)

/-- Memory-independent witness data for a suspended caller frame waiting for a callee to return. -/
structure CallerFrameData (p q : Program) (plan : ProgPlan) (ctx : Word)
    (fr₁ fr₂ : Frame) : Type where
  fnEq : fr₂.fn = fr₁.fn
  dstsLenEq : fr₂.dsts.length = fr₁.dsts.length
  F : Func
  G : Func
  fplan : FuncPlan
  bp : BlockPlan
  B₁ : Block
  B₂ : Block
  hF : p.funcs[fr₁.fn]? = some F
  hG : q.funcs[fr₁.fn]? = some G
  hFP : plan.funcs[fr₁.fn]? = some (some fplan)
  hBP : fplan.HasPlan fr₁.label bp
  hL' : fr₂.label = bp.target
  hB₁ : F.blocks[fr₁.label]? = some B₁
  hB₂ : G.blocks[bp.target]? = some B₂
  pre₁ : List Stmt
  seg₁ : List Stmt
  calls₁ : List CallSplit
  pre₂ : List Stmt
  seg₂ : List Stmt
  calls₂ : List CallSplit
  postInv : BlockInv
  afterInvs : List BlockInv
  hBody₁ : B₁.body.toList = pre₁ ++ seg₁ ++ callsTail calls₁
  hBody₂ : B₂.body.toList = pre₂ ++ seg₂ ++ callsTail calls₂
  hNoCall₁ : ∀ s ∈ seg₁, s.isCall = false
  hNoCall₂ : ∀ s ∈ seg₂, s.isCall = false
  hCallsNoCall₁ : ∀ c ∈ calls₁, ∀ s ∈ c.after, s.isCall = false
  hCallsNoCall₂ : ∀ c ∈ calls₂, ∀ s ∈ c.after, s.isCall = false
  hPos₁ : fr₁.pos = pre₁.length
  hPos₂ : fr₂.pos = pre₂.length
  hFresh₁ : ∀ u, funcRegBound F ≤ u → fr₁.env[u]? = none
  hDstsLt : ∀ x ∈ fr₁.dsts, x < funcRegBound F
  hResume : ∀ (mem' : X86.Memory) vals ρ₁' ρ₂',
    ResultOk p plan.sums fr₁ vals →
    bindParams fr₁.env fr₁.dsts vals = some ρ₁' →
    bindParams fr₂.env fr₂.dsts vals = some ρ₂' →
    postInv.Holds ρ₁' ρ₂' mem' ctx
  st : SegState
  hCheckSeg : checkSeg (funcRegBound F) postInv seg₁ seg₂ = some st
  hCheckRest : checkCallsAndTerm F G fplan plan.sums (some fr₁.fn) fr₁.label bp.target B₁.term B₂.term st calls₁ calls₂ afterInvs = true

/-- Prop-level caller frame relation (`Nonempty CallerFrameData` or identical unchanged function). -/
def CallerFrameRel (p q : Program) (plan : ProgPlan) (ctx : Word)
    (fr₁ fr₂ : Frame) : Prop :=
  Nonempty (CallerFrameData p q plan ctx fr₁ fr₂) ∨
  (fr₁ = fr₂ ∧ p.funcs[fr₁.fn]? = q.funcs[fr₁.fn]?)

/-- Stack simulation relation between `s₁` (in `p`) and `s₂` (in `q`). -/
def StackRel (p q : Program) (plan : ProgPlan) (s₁ s₂ : State) : Prop :=
  s₂.ctx = s₁.ctx ∧
  match s₁.stack, s₂.stack with
  | fr₁ :: rest₁, fr₂ :: rest₂ =>
      TopFrameRel p q plan s₁.ctx s₁.mem fr₁ s₂.mem fr₂ ∧
      ListRel (CallerFrameRel p q plan s₁.ctx) rest₁ rest₂
  | _, _ => False

/-- Whole-state simulation relation: the stacks are related and the source state follows the call
summaries of `plan`. -/
def StateRel (p q : Program) (plan : ProgPlan) (s₁ s₂ : State) : Prop :=
  StackRel p q plan s₁ s₂ ∧ SummaryInv p plan.sums s₁

/-! ## Constructing `TopFrameRel` at block entry -/

private theorem topFrameRel_atBlock {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true)
    {fn L : Nat} {F G : Func} {fplan : FuncPlan} {bp : BlockPlan}
    {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word}
    (hF : p.funcs[fn]? = some F) (hG : q.funcs[fn]? = some G)
    (hFP : plan.funcs[fn]? = some (some fplan)) (hBP : fplan.HasPlan L bp)
    (hFresh : ∀ u, funcRegBound F ≤ u → ρ₁[u]? = none)
    (hInv : bp.entryInv.Holds ρ₁ ρ₂ mem ctx) :
    TopFrameRel p q plan ctx mem { fn, label := L, pos := 0, env := ρ₁, dsts := [] }
      mem { fn, label := bp.target, pos := 0, env := ρ₂, dsts := [] } := by
  rcases checkProgramWithPlan_func hp hF with ⟨_, hNone⟩ | ⟨G', fplan', hG', hFP', hfunc⟩
  · rw [hFP] at hNone; cases hNone
  rw [hG] at hG'; cases hG'
  rw [hFP] at hFP'; cases hFP'
  have hblk := checkFuncWithPlan_block hfunc hBP
  unfold checkBlock at hblk
  cases hB₁ : F.blocks[L]? with
  | none => rw [hB₁] at hblk; cases hblk
  | some B₁ =>
      cases hB₂ : G.blocks[bp.target]? with
      | none => rw [hB₁, hB₂] at hblk; cases hblk
      | some B₂ =>
          rw [hB₁, hB₂] at hblk
          simp only [Bool.and_eq_true] at hblk
          obtain ⟨_, hchk⟩ := hblk
          have hsp1 := splitByCalls_eq B₁.body.toList
          have hsp2 := splitByCalls_eq B₂.body.toList
          generalize hs1_eq : splitByCalls B₁.body.toList = p1 at hsp1 hchk
          generalize hs2_eq : splitByCalls B₂.body.toList = p2 at hsp2 hchk
          obtain ⟨seg1, calls1⟩ := p1
          obtain ⟨seg2, calls2⟩ := p2
          obtain ⟨hb1_eq, hnc1, hcnc1⟩ := hsp1
          obtain ⟨hb2_eq, hnc2, hcnc2⟩ := hsp2
          cases hcs : checkSeg (funcRegBound F) bp.entryInv seg1 seg2 with
          | none => rw [hcs] at hchk; cases hchk
          | some st =>
              rw [hcs] at hchk
              exact .inl
                ⟨{ fnEq := rfl, dsts1 := rfl, dsts2 := rfl
                   F, G, fplan, bp, B₁, B₂, hF, hG, hFP, hBP, hL' := rfl, hB₁, hB₂
                   pre₁ := [], done₁ := [], rem₁ := seg1, calls₁ := calls1
                   pre₂ := [], seg₂ := seg2, calls₂ := calls2
                   inv := bp.entryInv, afterInvs := bp.afterCalls
                   hBody₁ := by rw [hb1_eq, reconBody_eq_append]; simp
                   hBody₂ := by rw [hb2_eq, reconBody_eq_append]; simp
                   hNoCall₁ := by simpa using hnc1
                   hNoCall₂ := hnc2
                   hCallsNoCall₁ := hcnc1
                   hCallsNoCall₂ := hcnc2
                   hPos₁ := rfl, hPos₂ := rfl
                   ρ₁₀ := ρ₁, hFresh₁ := hFresh, hInv, hDone₁ := rfl
                   st, hCheckSeg := by simpa using hcs, hCheckRest := hchk }⟩

/-! ## Edge and terminator soundness (`checkEdge_sound`, `checkTerm_sound`) -/

private theorem fails_of_star_fails {q : Program} {s s' : State} {c : Nat}
    (hst : Sem.Star (semStep q) s c s') (hf : Sem.Fails (semStep q) s') :
    Sem.Fails (semStep q) s := by
  obtain ⟨c2, sf, r, hst2, hsf⟩ := hf
  exact ⟨c + c2, sf, r, hst.trans hst2, hsf⟩

private theorem isFailEdge_fails {q : Program} {G : Func} {fn curL' : Nat} {B : Block}
    {mem : X86.Memory} {ctx : Word} {ρ₂ : Env} {rest₂ : List Frame} {e : Edge}
    (hG : q.funcs[fn]? = some G)
    (hfe : isFailEdge G e = true)
    (hstep : step q (atState mem ctx fn curL' B.body.size ρ₂ rest₂) =
      takeEdge G (atState mem ctx fn curL' B.body.size ρ₂ rest₂)
        { fn, label := curL', pos := B.body.size, env := ρ₂, dsts := [] } rest₂ ρ₂ e) :
    Sem.Fails (semStep q) (atState mem ctx fn curL' B.body.size ρ₂ rest₂) := by
  unfold isFailEdge at hfe
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hfe
  obtain ⟨hargs, hblk⟩ := hfe
  cases hfb : G.blocks[e.target]? with
  | none => rw [hfb] at hblk; cases hblk
  | some fb =>
      rw [hfb] at hblk
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hblk
      obtain ⟨⟨hpar, hbody⟩, hterm⟩ := hblk
      cases ht : fb.term with
      | fail r =>
          have htake : takeEdge G (atState mem ctx fn curL' B.body.size ρ₂ rest₂)
              { fn, label := curL', pos := B.body.size, env := ρ₂, dsts := [] } rest₂ ρ₂ e =
              .next (atState mem ctx fn e.target 0 ρ₂ rest₂) (decide (e.target ≤ curL')) := by
            unfold takeEdge; simp [hargs, hfb, hpar, bindParams]
          rw [htake] at hstep
          have hst := star_of_step hstep
          have hpos0 : (0 : Nat) = fb.body.size := by
            simp only [Array.isEmpty, decide_eq_true_eq] at hbody; exact hbody.symm
          have hfl := step_fail (p := q) (F := G) (B := fb)
            (fr := { fn, label := e.target, pos := 0, env := ρ₂, dsts := [] }) (rest := rest₂)
            (mem := mem) (ctx := ctx) hG hfb hpos0 ht
          exact fails_of_star hst hfl
      | _ => rw [ht] at hterm; cases hterm

/-- Helper: `evalArgs` maps to `ListRel` on normalized `argToSym`. -/
private theorem evalArgs_argToSym {ρ₁ ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {srcEnv : Src.NatMap SymExpr}
    (hsrc : ∀ x v, ρ₁[x]? = some v → (srcLookup srcEnv x).eval ρ₁₀ ctx snaps = some v) :
    ∀ {args : List Arg} {vals : List Word},
      evalArgs ρ₁ args = some vals →
      ListRel (fun e v => e.eval ρ₁₀ ctx snaps = some v)
        (args.map fun a => (argToSym (srcLookup srcEnv) a).norm) vals
  | [], _, h => by simp only [evalArgs_nil, Option.some.injEq] at h; subst h; exact .nil
  | a :: rest, _, h => by
      simp only [evalArgs_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h
      exact .cons (SymExpr.norm_sound (argToSym_eval hsrc hv)) (evalArgs_argToSym hsrc hvs)

private theorem evalTgtArgs_length {tgtEnv : Src.NatMap SymExpr} :
    ∀ {as : List Arg} {es : List SymExpr}, evalTgtArgs tgtEnv as = some es → as.length = es.length
  | [], _, h => by simp only [evalTgtArgs, Option.some.injEq] at h; subst h; rfl
  | _ :: r, _, h => by
      simp only [evalTgtArgs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, es', hes', rfl⟩ := h
      simp [evalTgtArgs_length hes']

private theorem bindParams_length_eq :
    ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word}, bindParams ρ ps vs = some ρ' → ps.length = vs.length
  | _, _, [], [], _ => rfl
  | _, _, _ :: _, _ :: _, h => by simp only [bindParams] at h; simp [bindParams_length_eq h]
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by cases h

/-- Helper: adding a concrete evaluated condition fact preserves `FactsHold`. -/
private theorem addFact_holds {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {c : Cond} {w : Width} {a b : SymExpr} {va vb : Word} {res : Bool}
    (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    (ha : a.eval ρ₁₀ ctx snaps = some va) (hb : b.eval ρ₁₀ ctx snaps = some vb)
    (hc : c.holds w va vb = res) :
    FactsHold ρ₁₀ ctx snaps (addFact facts c w a b res) := by
  unfold addFact
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | hf
  · exact ⟨va, vb, SymExpr.norm_sound ha, SymExpr.norm_sound hb, hc⟩
  · exact hfacts f hf

/-- Non-overflow of `o.eval va vb` validates `addOvfOkFacts`. -/
private theorem addOvfOkFacts_holds {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} {o : Ovf} {ea eb : SymExpr} {va vb : Word}
    (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    (ha : ea.eval ρ₁₀ ctx snaps = some va) (hb : eb.eval ρ₁₀ ctx snaps = some vb)
    (hok : (o.eval va vb).2 = false) :
    FactsHold ρ₁₀ ctx snaps (addOvfOkFacts facts o ea eb) := by
  cases o with
  | mulOvf => exact hfacts
  | subB =>
      unfold addOvfOkFacts
      simp only [Ovf.eval, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt] at hok
      refine addFact_holds hfacts ha hb ?_
      simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
      exact Nat.le_of_not_lt hok
  | addC =>
      unfold addOvfOkFacts
      simp only [Ovf.eval, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at hok
      have hsum : va.toNat + vb.toNat < 2 ^ 64 := by
        have hva := va.toNat_lt
        have hvb := vb.toNat_lt
        omega
      have hule : ∀ (x k : Word), x.toNat + k.toNat < 2 ^ 64 →
          Cond.ule.holds .w64 x (0xffffffffffffffff - k) = true := by
        intro x k hxk
        have hmax : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
        have hkle : k ≤ (0xffffffffffffffff : UInt64) := by
          rw [UInt64.le_iff_toNat_le]; have hk := k.toNat_lt; omega
        have hsub : ((0xffffffffffffffff : UInt64) - k).toNat = 2 ^ 64 - 1 - k.toNat := by
          rw [UInt64.toNat_sub_of_le _ _ hkle, hmax]
        simp only [Cond.holds, X86.Encode.truncate64, decide_eq_true_eq, UInt64.le_iff_toNat_le]
        omega
      cases eb with
      | imm k =>
          simp only [SymExpr.eval, Option.some.injEq] at hb; subst hb
          exact addFact_holds (vb := 0xffffffffffffffff - k) hfacts ha rfl (hule va k hsum)
      | _ =>
          cases ea with
          | imm k =>
              simp only [SymExpr.eval, Option.some.injEq] at ha; subst ha
              exact addFact_holds (vb := 0xffffffffffffffff - k) hfacts hb rfl
                (hule vb k (by omega))
          | _ => exact hfacts

/-- `checkEdge` soundness: taking target edge `e'` from `curL'` either reaches
`(bp.target, 0)` in `c ≥ needCharge.toNat` charges with `TopFrameRel`, OR fails
on a hoisted `.fail` guard (`Sem.Fails`). -/
private theorem checkEdge_sound {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true)
    {fn : FunId} {F G : Func} {fplan : FuncPlan}
    (hF : p.funcs[fn]? = some F) (hG : q.funcs[fn]? = some G) (hFP : plan.funcs[fn]? = some (some fplan))
    {ρ₁₀ ρ₁ ρ₁' : Env} {mem : X86.Memory} {ctx : Word} {snaps : MemSnaps} {rest₂ : List Frame}
    {srcEnv : Src.NatMap SymExpr} {srcDef : Src.NatSet}
    {smem : SymMem} {memEq0 : List MemFact}
    {e : Edge} {fTgt : Block} {vals₁ : List Word}
    (hsrc : ∀ x v, ρ₁[x]? = some v → (srcLookup srcEnv x).eval ρ₁₀ ctx snaps = some v)
    (hdef : ∀ x, srcDef.contains x = true → ρ₁[x]?.isSome = true)
    (hsmem : applyWrites ρ₁₀ ctx snaps (snaps 0) smem = some mem)
    (hmemEq0 : ∀ m0 ∈ memEq0, ∃ va vv,
      m0.addr.eval ρ₁₀ ctx snaps = some va ∧ m0.val.eval ρ₁₀ ctx snaps = some vv ∧
      (snaps 0).read m0.width va = vv)
    (hftgt : F.blocks[e.target]? = some fTgt)
    (hevals₁ : evalArgs ρ₁ e.args = some vals₁)
    (hbp₁ : bindParams ρ₁ fTgt.params vals₁ = some ρ₁')
    (hFresh₁ : ∀ u, funcRegBound F ≤ u → ρ₁[u]? = none) :
    ∀ (fuel : Nat) (tgtEnv : Src.NatMap SymExpr) (allFacts : List PFact)
      (curL' curPos : Label) (needCharge : Bool) (e' : Edge) (ρ₂Orig ρ₂ : Env),
      (∀ y ey, tgtEnv.get? y = some ey → ∃ v, ρ₂[y]? = some v ∧ ey.eval ρ₁₀ ctx snaps = some v) →
      FactsHold ρ₁₀ ctx snaps allFacts →
      checkEdge F G fplan srcEnv srcDef tgtEnv allFacts smem memEq0 curL' needCharge e e' fuel = true →
      step q (atState mem ctx fn curL' curPos ρ₂Orig rest₂) =
        takeEdge G (atState mem ctx fn curL' curPos ρ₂Orig rest₂)
          { fn, label := curL', pos := curPos, env := ρ₂Orig, dsts := [] } rest₂ ρ₂ e' →
      (∃ c ρ₂' bp,
        fplan.HasPlan e.target bp ∧
        Sem.Star (semStep q) (atState mem ctx fn curL' curPos ρ₂Orig rest₂) c
          (atState mem ctx fn bp.target 0 ρ₂' rest₂) ∧
        needCharge.toNat ≤ c ∧
        TopFrameRel p q plan ctx mem { fn, label := e.target, pos := 0, env := ρ₁', dsts := [] }
          mem { fn, label := bp.target, pos := 0, env := ρ₂', dsts := [] }) ∨
      Sem.Fails (semStep q) (atState mem ctx fn curL' curPos ρ₂Orig rest₂)
  | 0, _, _, _, _, _, _, _, _, _, _, hck, _ => by simp [checkEdge] at hck
  | fuel + 1, tgtEnv, allFacts, curL', curPos, needCharge, e', ρ₂Orig, ρ₂, htgt, hfacts, hck, hstep => by
      unfold checkEdge at hck
      rw [hftgt] at hck
      dsimp only at hck
      cases hfp_eq : fplan.findPlan e.target e'.target with
      | some bp =>
          rw [hfp_eq] at hck
          dsimp only at hck
          obtain ⟨hbp_has, hsame'⟩ := FuncPlan.findPlan_spec hfp_eq
          cases hgTgt : G.blocks[bp.target]? with
          | none => rw [hgTgt] at hck; cases hck
          | some gTgt =>
              cases htargs : evalTgtArgs tgtEnv e'.args with
              | none => rw [hgTgt, htargs] at hck; cases hck
              | some tArgs =>
                  rw [hgTgt, htargs] at hck
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    beq_iff_eq] at hck
                  obtain ⟨⟨⟨hchg, _⟩, hlenG⟩, hent⟩ := hck
                  obtain ⟨vals₂, hevals₂, hfa₂⟩ := evalTgtArgs_sound htgt htargs
                  have hlen_t : tArgs.length = vals₂.length := hfa₂.length_eq
                  have hlen_e : e'.args.length = vals₂.length := (evalTgtArgs_length htargs).trans hlen_t
                  obtain ⟨ρ₂', hbp₂⟩ := bindParams_exists (ρ := ρ₂) (ps := gTgt.params) (vs := vals₂)
                    (by rw [← hlenG, hlen_e])
                  have htake : takeEdge G (atState mem ctx fn curL' curPos ρ₂Orig rest₂)
                      { fn, label := curL', pos := curPos, env := ρ₂Orig, dsts := [] } rest₂ ρ₂ e' =
                      .next (atState mem ctx fn bp.target 0 ρ₂' rest₂) (decide (e'.target ≤ curL')) := by
                    unfold takeEdge
                    rw [hevals₂, ← hsame', hgTgt]; dsimp only; rw [hbp₂]
                  rw [htake] at hstep
                  have hst := star_of_step hstep
                  have hfa₁ := evalArgs_argToSym hsrc hevals₁
                  obtain ⟨hsrc1, hdef1⟩ := bindParams_src_inv hbp₁ hfa₁ hsrc hdef
                  have htgt1 := bindParams_tgt_inv hbp₂ hfa₂ htgt
                  have hinv := checkEntails_sound hsrc1 hdef1 htgt1 hfacts hsmem hmemEq0 hent
                  have hFresh' := bindParams_keys_lt hFresh₁ (funcRegBound_block_ge hftgt).1 hbp₁
                  have htop := topFrameRel_atBlock (mem := mem) hp hF hG hFP hbp_has hFresh' hinv
                  have hc_le : needCharge.toNat ≤ (decide (e'.target ≤ curL')).toNat := by
                    rcases hchg with hn | hc
                    · simp [hn]
                    · simp [hc]; cases needCharge <;> decide
                  exact .inl ⟨(decide (e'.target ≤ curL')).toNat, ρ₂', bp, hbp_has, hst, hc_le, htop⟩
      | none =>
          rw [hfp_eq] at hck
          dsimp only at hck
          cases hph : G.blocks[e'.target]? with
          | none => rw [hph] at hck; cases hck
          | some phBlk =>
              cases htargs : evalTgtArgs tgtEnv e'.args with
              | none => rw [hph, htargs] at hck; cases hck
              | some tArgs =>
                  rw [hph, htargs] at hck
                  by_cases hlen : (e'.args.length != phBlk.params.length) = true
                  · simp [hlen] at hck
                  · have hlen_eq : e'.args.length = phBlk.params.length := by simpa [bne] using hlen
                    simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hck
                    obtain ⟨vals₂, hevals₂, hfa₂⟩ := evalTgtArgs_sound htgt htargs
                    have hlen_t : e'.args.length = vals₂.length := (evalTgtArgs_length htargs).trans hfa₂.length_eq
                    obtain ⟨ρ₂Ph0, hbpPh⟩ := bindParams_exists (ρ := ρ₂) (ps := phBlk.params) (vs := vals₂)
                      (by rw [← hlen_eq, hlen_t])
                    have htgtPh0 := bindParams_tgt_inv hbpPh hfa₂ htgt
                    have htake : takeEdge G (atState mem ctx fn curL' curPos ρ₂Orig rest₂)
                        { fn, label := curL', pos := curPos, env := ρ₂Orig, dsts := [] } rest₂ ρ₂ e' =
                        .next (atState mem ctx fn e'.target 0 ρ₂Ph0 rest₂) (decide (e'.target ≤ curL')) := by
                      unfold takeEdge; rw [hevals₂, hph]; dsimp only; rw [hbpPh]
                    rw [htake] at hstep
                    have hst1 := star_of_step hstep
                    cases htot : stepTotalTgtList (bindNatMap tgtEnv phBlk.params tArgs) phBlk.body.toList with
                    | none => rw [htot] at hck; cases hck
                    | some tgtEnvPh =>
                        rw [htot] at hck; dsimp only at hck
                        obtain ⟨hncPh, ρ₂Ph, hxPh, htgtPh⟩ := stepTotalTgtList_sound (mem := mem) htgtPh0 htot
                        have hst2 : Sem.Star (semStep q) (atState mem ctx fn e'.target 0 ρ₂Ph0 rest₂) 0
                            (atState mem ctx fn e'.target phBlk.body.size ρ₂Ph rest₂) := by
                          have := star_stmts (p := q) (F := G) (B := phBlk) (fn := fn) (L := e'.target)
                            (dsts := []) (rest := rest₂) (pre := []) (ss := phBlk.body.toList) (post := [])
                            hG hph (by simp) hncPh hxPh
                          simpa using this
                        have hst12 := hst1.trans hst2
                        have hcharge_add : ∀ c2 : Nat,
                            (needCharge && !decide (e'.target ≤ curL')).toNat ≤ c2 →
                            needCharge.toNat ≤ (decide (e'.target ≤ curL')).toNat + 0 + c2 := by
                          intro c2 hc2
                          cases hnc : needCharge <;> cases hdec : decide (e'.target ≤ curL') <;>
                            simp [hnc, hdec] at hc2 ⊢ <;> omega
                        cases hterm : phBlk.term with
                        | jump e'' =>
                            rw [hterm] at hck; dsimp only at hck
                            have hst_j := step_jump (p := q) (F := G) (B := phBlk)
                              (fr := { fn, label := e'.target, pos := phBlk.body.size, env := ρ₂Ph, dsts := [] })
                              (rest := rest₂) (mem := mem) (ctx := ctx) hG hph rfl hterm
                            rcases checkEdge_sound hp hF hG hFP hsrc hdef hsmem hmemEq0 hftgt hevals₁ hbp₁ hFresh₁ fuel
                                tgtEnvPh allFacts e'.target phBlk.body.size (needCharge && !decide (e'.target ≤ curL'))
                                e'' ρ₂Ph ρ₂Ph htgtPh hfacts hck hst_j with
                              ⟨c2, ρ₂', bp', hbp', hst3, hc2, htop'⟩ | hfail
                            · exact .inl ⟨_, ρ₂', bp', hbp', hst12.trans hst3, hcharge_add c2 hc2, htop'⟩
                            · exact .inr (fails_of_star_fails hst12 hfail)
                        | br gc gw ga gb gt gf =>
                            rw [hterm] at hck; dsimp only at hck
                            cases hea : evalTgtArg tgtEnvPh ga with
                            | none => rw [hea] at hck; cases hck
                            | some ea =>
                                cases heb : evalTgtArg tgtEnvPh gb with
                                | none => rw [hea, heb] at hck; cases hck
                                | some eb =>
                                    rw [hea, heb] at hck; dsimp only at hck
                                    obtain ⟨va, hva, heva⟩ := evalTgtArg_sound htgtPh hea
                                    obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound htgtPh heb
                                    have hst_br := step_br (p := q) (F := G) (B := phBlk)
                                      (fr := { fn, label := e'.target, pos := phBlk.body.size, env := ρ₂Ph, dsts := [] })
                                      (rest := rest₂) (mem := mem) (ctx := ctx) hG hph rfl hterm hva hvb
                                    by_cases hgf : isFailEdge G gf = true
                                    · simp only [hgf, ↓reduceIte] at hck
                                      cases hcond : gc.holds gw va vb with
                                      | false =>
                                          rw [hcond] at hst_br
                                          exact .inr (fails_of_star_fails hst12 (isFailEdge_fails hG hgf hst_br))
                                      | true =>
                                          rw [hcond] at hst_br
                                          have hfacts' : FactsHold ρ₁₀ ctx snaps
                                              (if ea.norm.isMemFree && eb.norm.isMemFree
                                               then { cond := gc, width := gw, lhs := ea.norm, rhs := eb.norm, result := true } :: allFacts
                                               else allFacts) := by
                                            split
                                            · exact addFact_holds hfacts heva hevb hcond
                                            · exact hfacts
                                          rcases checkEdge_sound hp hF hG hFP hsrc hdef hsmem hmemEq0 hftgt hevals₁ hbp₁ hFresh₁ fuel
                                              tgtEnvPh _ e'.target phBlk.body.size (needCharge && !decide (e'.target ≤ curL'))
                                              gt ρ₂Ph ρ₂Ph htgtPh hfacts' hck hst_br with
                                            ⟨c2, ρ₂', bp', hbp', hst3, hc2, htop'⟩ | hfail
                                          · exact .inl ⟨_, ρ₂', bp', hbp', hst12.trans hst3, hcharge_add c2 hc2, htop'⟩
                                          · exact .inr (fails_of_star_fails hst12 hfail)
                                    · simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hck
                                      by_cases hgt : isFailEdge G gt = true
                                      · simp only [hgt, ↓reduceIte] at hck
                                        cases hcond : gc.holds gw va vb with
                                        | true =>
                                            rw [hcond] at hst_br
                                            exact .inr (fails_of_star_fails hst12 (isFailEdge_fails hG hgt hst_br))
                                        | false =>
                                            rw [hcond] at hst_br
                                            have hfacts' : FactsHold ρ₁₀ ctx snaps
                                                (if ea.norm.isMemFree && eb.norm.isMemFree
                                                 then { cond := gc, width := gw, lhs := ea.norm, rhs := eb.norm, result := false } :: allFacts
                                                 else allFacts) := by
                                              split
                                              · exact addFact_holds hfacts heva hevb hcond
                                              · exact hfacts
                                            rcases checkEdge_sound hp hF hG hFP hsrc hdef hsmem hmemEq0 hftgt hevals₁ hbp₁ hFresh₁ fuel
                                                tgtEnvPh _ e'.target phBlk.body.size (needCharge && !decide (e'.target ≤ curL'))
                                                gf ρ₂Ph ρ₂Ph htgtPh hfacts' hck hst_br with
                                              ⟨c2, ρ₂', bp', hbp', hst3, hc2, htop'⟩ | hfail
                                            · exact .inl ⟨_, ρ₂', bp', hbp', hst12.trans hst3, hcharge_add c2 hc2, htop'⟩
                                            · exact .inr (fails_of_star_fails hst12 hfail)
                                      · simp only [hgt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hck
                                        obtain ⟨hckT, hckF⟩ := hck
                                        cases hcond : gc.holds gw va vb with
                                        | true =>
                                            rw [hcond] at hst_br
                                            rcases checkEdge_sound hp hF hG hFP hsrc hdef hsmem hmemEq0 hftgt hevals₁ hbp₁ hFresh₁ fuel
                                                tgtEnvPh _ e'.target phBlk.body.size (needCharge && !decide (e'.target ≤ curL'))
                                                gt ρ₂Ph ρ₂Ph htgtPh (addFact_holds hfacts heva hevb hcond) hckT hst_br with
                                              ⟨c2, ρ₂', bp', hbp', hst3, hc2, htop'⟩ | hfail
                                            · exact .inl ⟨_, ρ₂', bp', hbp', hst12.trans hst3, hcharge_add c2 hc2, htop'⟩
                                            · exact .inr (fails_of_star_fails hst12 hfail)
                                        | false =>
                                            rw [hcond] at hst_br
                                            rcases checkEdge_sound hp hF hG hFP hsrc hdef hsmem hmemEq0 hftgt hevals₁ hbp₁ hFresh₁ fuel
                                                tgtEnvPh _ e'.target phBlk.body.size (needCharge && !decide (e'.target ≤ curL'))
                                                gf ρ₂Ph ρ₂Ph htgtPh (addFact_holds hfacts heva hevb hcond) hckF hst_br with
                                              ⟨c2, ρ₂', bp', hbp', hst3, hc2, htop'⟩ | hfail
                                            · exact .inl ⟨_, ρ₂', bp', hbp', hst12.trans hst3, hcharge_add c2 hc2, htop'⟩
                                            · exact .inr (fails_of_star_fails hst12 hfail)
                        | _ => rw [hterm] at hck; cases hck

private theorem checkCondRelationDirect_sound {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    {c1 c2 : Cond} {w1 w2 : Width} {a1 b1 a2 b2 : SymExpr} {va1 vb1 va2 vb2 : Word} {neg : Bool}
    (hrel : checkCondRelationDirect facts c1 w1 a1 b1 c2 w2 a2 b2 = some neg)
    (ha1 : a1.eval ρ₁₀ ctx snaps = some va1) (hb1 : b1.eval ρ₁₀ ctx snaps = some vb1)
    (ha2 : a2.eval ρ₁₀ ctx snaps = some va2) (hb2 : b2.eval ρ₁₀ ctx snaps = some vb2) :
    c2.holds w2 va2 vb2 = if neg then !(c1.holds w1 va1 vb1) else c1.holds w1 va1 vb1 := by
  unfold checkCondRelationDirect at hrel
  by_cases hw : (w1 != w2) = true
  · simp [hw] at hrel
  · have hweq : w1 = w2 := by simpa [bne] using hw
    subst hweq
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at hrel
    by_cases h1 : (exprEquivFacts facts a1 a2 && exprEquivFacts facts b1 b2) = true
    · simp only [h1, ↓reduceIte] at hrel
      simp only [Bool.and_eq_true] at h1
      have ha_eq := exprEquivFacts_sound hfacts h1.1 ha1 ha2
      have hb_eq := exprEquivFacts_sound hfacts h1.2 hb1 hb2
      subst ha_eq hb_eq
      by_cases hc : (c1 == c2) = true
      · have hc' : c1 = c2 := by simpa using hc
        subst hc'; simp only [hc, ↓reduceIte, Option.some.injEq] at hrel; subst hrel; rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrel
        by_cases hcn : (c1 == condNegate c2) = true
        · have hcn' : c1 = condNegate c2 := by simpa using hcn
          subst hcn'; simp only [hcn, ↓reduceIte, Option.some.injEq] at hrel; subst hrel
          simp [condNegate_holds]
        · simp [hcn] at hrel
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrel
      by_cases h2 : (exprEquivFacts facts a1 b2 && exprEquivFacts facts b1 a2) = true
      · simp only [h2, ↓reduceIte] at hrel
        simp only [Bool.and_eq_true] at h2
        have ha_eq := exprEquivFacts_sound hfacts h2.1 ha1 hb2
        have hb_eq := exprEquivFacts_sound hfacts h2.2 hb1 ha2
        subst ha_eq hb_eq
        by_cases hc : (c1 == condSwap c2) = true
        · have hc' : c1 = condSwap c2 := by simpa using hc
          subst hc'; simp only [hc, ↓reduceIte, Option.some.injEq] at hrel; subst hrel
          rw [condSwap_holds]; rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hrel
          by_cases hcn : (c1 == condNegate (condSwap c2)) = true
          · have hcn' : c1 = condNegate (condSwap c2) := by simpa using hcn
            subst hcn'; simp only [hcn, ↓reduceIte, Option.some.injEq] at hrel; subst hrel
            simp [condNegate_holds, condSwap_holds]
          · simp [hcn] at hrel
      · simp [h2] at hrel

private theorem checkCondRelation_sound {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    {c1 c2 : Cond} {w1 w2 : Width} {a1 b1 a2 b2 : SymExpr} {va1 vb1 va2 vb2 : Word} {neg : Bool}
    (hrel : checkCondRelation facts c1 w1 a1 b1 c2 w2 a2 b2 = some neg)
    (ha1 : a1.eval ρ₁₀ ctx snaps = some va1) (hb1 : b1.eval ρ₁₀ ctx snaps = some vb1)
    (ha2 : a2.eval ρ₁₀ ctx snaps = some va2) (hb2 : b2.eval ρ₁₀ ctx snaps = some vb2) :
    c2.holds w2 va2 vb2 = if neg then !(c1.holds w1 va1 vb1) else c1.holds w1 va1 vb1 := by
  have hstep : ∀ {c1' : Cond} {w1' : Width} {a1' b1' : SymExpr} {va1' vb1' : Word},
      a1'.eval ρ₁₀ ctx snaps = some va1' → b1'.eval ρ₁₀ ctx snaps = some vb1' →
      (match checkCondRelationDirect facts c1' w1' a1' b1' c2 w2 a2 b2 with
       | some neg => some neg
       | none =>
           match unwrapOddBit2 facts c1' w1' a1' b1' with
           | some (co, wo, ao, bo) => checkCondRelationDirect facts co wo ao bo c2 w2 a2 b2
           | none => none) = some neg →
      c2.holds w2 va2 vb2 = if neg then !(c1'.holds w1' va1' vb1') else c1'.holds w1' va1' vb1' := by
    intro c1' w1' a1' b1' va1' vb1' ha1' hb1' hs
    cases hd : checkCondRelationDirect facts c1' w1' a1' b1' c2 w2 a2 b2 with
    | some n =>
        rw [hd] at hs; cases hs
        exact checkCondRelationDirect_sound hfacts hd ha1' hb1' ha2 hb2
    | none =>
        rw [hd] at hs
        cases hu : unwrapOddBit2 facts c1' w1' a1' b1' with
        | none => rw [hu] at hs; cases hs
        | some res =>
            rcases res with ⟨co, wo, ao, bo⟩
            rw [hu] at hs
            obtain ⟨vao, vbo, hao, hbo, heq⟩ := unwrapOddBit2_sound hfacts hu ha1' hb1'
            have hdir := checkCondRelationDirect_sound hfacts hs hao hbo ha2 hb2
            rw [heq] at hdir; exact hdir
  unfold checkCondRelation at hrel
  dsimp only at hrel
  split at hrel
  · rename_i n hn; cases hrel
    exact hstep ha1 hb1 hn
  · cases hu : unwrapSelectCond c1 w1 a1 b1 with
    | none => rw [hu] at hrel; cases hrel
    | some res =>
        rcases res with ⟨cs, ws, as_, bs⟩
        rw [hu] at hrel
        obtain ⟨vas, vbs, has, hbs, heq⟩ := unwrapSelectCond_sound hu ha1 hb1
        have hst := hstep has hbs hrel
        rw [heq] at hst; exact hst

private theorem checkOvfCondEquiv_sound {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {facts : List PFact} (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    {o1 o2 : Ovf} {ea1 eb1 ea2 eb2 : SymExpr} {va1 vb1 va2 vb2 : Word}
    (hck : checkOvfCondEquiv facts o1 ea1 eb1 o2 ea2 eb2 = true)
    (ha1 : ea1.eval ρ₁₀ ctx snaps = some va1) (hb1 : eb1.eval ρ₁₀ ctx snaps = some vb1)
    (ha2 : ea2.eval ρ₁₀ ctx snaps = some va2) (hb2 : eb2.eval ρ₁₀ ctx snaps = some vb2) :
    o1 = o2 ∧ (o1.eval va1 vb1).2 = (o2.eval va2 vb2).2 := by
  unfold checkOvfCondEquiv at hck
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hck
  obtain ⟨rfl, hcases⟩ := hck
  refine ⟨rfl, ?_⟩
  rcases hcases with ⟨heqa, heqb⟩ | ⟨⟨⟨rfl, hpa⟩, hpb⟩, hpair⟩
  · have ha_eq := exprEquivFacts_sound hfacts heqa ha1 ha2
    have hb_eq := exprEquivFacts_sound hfacts heqb hb1 hb2
    rw [ha_eq, hb_eq]
  · have hev1 : va1 &&& 1 = 0 := by have h := parityOf_sound hfacts ha1; rw [hpa] at h; exact h
    have hev2 : vb1 &&& 1 = 0 := by have h := parityOf_sound hfacts hb1; rw [hpb] at h; exact h
    rcases hpair with ⟨heqa, heqb⟩ | ⟨heqa, heqb⟩
    · have ha_eq := exprEquivFacts_sound hfacts heqa (mkAdd64_sound ha1 rfl) ha2
      have hb_eq := exprEquivFacts_sound hfacts heqb hb1 hb2
      rw [← ha_eq, ← hb_eq]
      exact (addC_even_ovf_eq hev1 hev2).symm
    · have ha_eq := exprEquivFacts_sound hfacts heqa ha1 ha2
      have hb_eq := exprEquivFacts_sound hfacts heqb (mkAdd64_sound hb1 rfl) hb2
      rw [← ha_eq, ← hb_eq]
      have hcomm : ∀ x y : Word, (Ovf.addC.eval x y).2 = (Ovf.addC.eval y x).2 := by
        intro x y; simp only [Ovf.eval, UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
        have hx : x.toNat < 2 ^ 64 := x.toNat_lt_size
        have hy : y.toNat < 2 ^ 64 := y.toNat_lt_size
        by_cases h : x.toNat + y.toNat < 2 ^ 64
        · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
          simp only [decide_eq_decide]; omega
        · have hm1 : (x.toNat + y.toNat) % 2 ^ 64 = x.toNat + y.toNat - 2 ^ 64 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hm2 : (y.toNat + x.toNat) % 2 ^ 64 = y.toNat + x.toNat - 2 ^ 64 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm1, hm2]; simp only [decide_eq_decide]; omega
      rw [hcomm va1 (vb1 + 1), addC_even_ovf_eq hev2 hev1, hcomm vb1 va1]

/-! ## Helper: entering a callee function preserves `TopFrameRel` -/

private theorem enter_rel {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true)
    {g : FunId} {vals : List Word} {callee₁ : Frame} {mem : X86.Memory} {ctx : Word}
    (he₁ : enter p g vals = some callee₁) :
    ∃ callee₂, enter q g vals = some callee₂ ∧
      TopFrameRel p q plan ctx mem callee₁ mem callee₂ := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he₁
  obtain ⟨F, hF, ρ, hbp, rfl⟩ := he₁
  rcases checkProgramWithPlan_func hp hF with ⟨hG, _⟩ | ⟨G, fplan, hG, hFP, hfunc⟩
  · exact ⟨{ fn := g, label := 0, pos := 0, env := ρ, dsts := [] },
      by simp [enter, hG, hbp], .inr ⟨rfl, rfl, by rw [hF, hG]⟩⟩
  · obtain ⟨hpar, _, fb0, gb0, bp0, hfb0, hgb0, hbp0, htgt0, hentry⟩ := checkFuncWithPlan_entry hfunc
    have hbp2 : bindParams {} G.params vals = some ρ := by rw [hpar]; exact hbp
    have hinv := checkEntryInv_sound (mem := mem) (ctx := ctx) hentry hbp
    have hFresh0 : ∀ u, funcRegBound F ≤ u → ρ[u]? = none :=
      bindParams_keys_lt (fun _ _ => env_empty _) (fun p hp => funcRegBound_param hp) hbp
    have htop := topFrameRel_atBlock (mem := mem) hp hF hG hFP hbp0 hFresh0 hinv
    rw [htgt0] at htop
    exact ⟨{ fn := g, label := 0, pos := 0, env := ρ, dsts := [] },
      by simp [enter, hG, hbp2], htop⟩

/-! ## Master forward simulation theorem (`checkProgramWithPlan_forward`) -/

private theorem checkSeg_sync {p q : Program} {plan : ProgPlan}
    {ctx : Word} {mem₁ mem₂ : X86.Memory} {fr₁ fr₂ : Frame} {rest₂ : List Frame}
    (htop : TopFrameData p q plan ctx mem₁ fr₁ mem₂ fr₂)
    (hrem : htop.rem₁ = []) :
    ∃ ρ_sym ρ₂' snaps,
      Sem.Star (semStep q) { mem := mem₂, ctx, stack := fr₂ :: rest₂ } 0
        (atState mem₁ ctx fr₁.fn htop.bp.target (htop.pre₂.length + htop.seg₂.length) ρ₂' rest₂) ∧
      SegInv htop.st ρ_sym mem₂ fr₁.env mem₁ ρ₂' mem₁ ctx snaps := by
  have hchk := htop.hCheckSeg
  rw [hrem, List.append_nil] at hchk
  obtain ⟨ρ_sym, ρ₂', snaps, hx2, hseg⟩ := checkSeg_sound (fun u _ hu => htop.hFresh₁ u hu) htop.hInv hchk htop.hDone₁
  have hst := star_stmts (p := q) (F := htop.G) (B := htop.B₂) (fn := fr₁.fn) (L := htop.bp.target)
    (dsts := []) (rest := rest₂) (pre := htop.pre₂) (ss := htop.seg₂) (post := callsTail htop.calls₂)
    htop.hG htop.hB₂ htop.hBody₂ htop.hNoCall₂ hx2
  have hfr2_eq : fr₂ = { fn := fr₁.fn, label := htop.bp.target, pos := htop.pre₂.length, env := fr₂.env, dsts := [] } := by
    cases fr₂; simp only [Frame.mk.injEq]
    exact ⟨htop.fnEq, htop.hL', htop.hPos₂, trivial, htop.dsts2⟩
  rw [← hfr2_eq] at hst
  exact ⟨ρ_sym, ρ₂', snaps, hst, hseg⟩

private theorem star_congr_left {q : Program} {s s' t : State} {c : Nat}
    (heq : s = s') (h : Sem.Star (semStep q) s' c t) : Sem.Star (semStep q) s c t :=
  heq ▸ h

private theorem takeEdge_not_nonstuck {F : Func} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge} {r : Sem.Result (List Word × X86.Memory)}
    (hfin : Sem.Final (takeEdge F s fr rest ρ e).toSem r) (hne : r ≠ .stuck) : False := by
  unfold takeEdge at hfin
  cases hev : evalArgs ρ e.args with
  | none => rw [hev] at hfin; dsimp only [Step.toSem] at hfin; cases hfin; exact absurd rfl hne
  | some vals =>
      cases hblk : F.blocks[e.target]? with
      | none => rw [hev, hblk] at hfin; dsimp only [Step.toSem] at hfin; cases hfin; exact absurd rfl hne
      | some target =>
          rw [hev, hblk] at hfin; dsimp only at hfin
          cases hbp : bindParams ρ target.params vals with
          | none => rw [hbp] at hfin; dsimp only [Step.toSem] at hfin; cases hfin; exact absurd rfl hne
          | some ρ' => rw [hbp] at hfin; dsimp only [Step.toSem] at hfin; cases hfin

private theorem resumeCaller_rel {p q : Program} {plan : ProgPlan}
    {mem : X86.Memory} {ctx : Word} {caller₁ caller₂ : Frame} {vals : List Word} {ρc₁ : Env}
    (hcal : CallerFrameRel p q plan ctx caller₁ caller₂) (hres : ResultOk p plan.sums caller₁ vals)
    (hbp1 : bindParams caller₁.env caller₁.dsts vals = some ρc₁) :
    ∃ ρc₂, bindParams caller₂.env caller₂.dsts vals = some ρc₂ ∧
      TopFrameRel p q plan ctx mem
        { fn := caller₁.fn, label := caller₁.label, pos := caller₁.pos, env := ρc₁, dsts := [] }
        mem
        { fn := caller₂.fn, label := caller₂.label, pos := caller₂.pos, env := ρc₂, dsts := [] } := by
  rcases hcal with ⟨⟨hcal⟩⟩ | ⟨rfl, hfnSame⟩
  · have hlen_v := bindParams_length_eq hbp1
    obtain ⟨ρc₂, hbp2⟩ := bindParams_exists (ρ := caller₂.env) (ps := caller₂.dsts) (vs := vals)
      (by rw [hcal.dstsLenEq]; exact hlen_v)
    have hinv_res := hcal.hResume mem vals ρc₁ ρc₂ hres hbp1 hbp2
    have hFresh_res := bindParams_keys_lt hcal.hFresh₁ hcal.hDstsLt hbp1
    exact ⟨ρc₂, hbp2, .inl
      ⟨{ fnEq := hcal.fnEq, dsts1 := rfl, dsts2 := rfl
         F := hcal.F, G := hcal.G, fplan := hcal.fplan, bp := hcal.bp
         B₁ := hcal.B₁, B₂ := hcal.B₂
         hF := hcal.hF, hG := hcal.hG, hFP := hcal.hFP, hBP := hcal.hBP
         hL' := hcal.hL', hB₁ := hcal.hB₁, hB₂ := hcal.hB₂
         pre₁ := hcal.pre₁, done₁ := [], rem₁ := hcal.seg₁, calls₁ := hcal.calls₁
         pre₂ := hcal.pre₂, seg₂ := hcal.seg₂, calls₂ := hcal.calls₂
         inv := hcal.postInv, afterInvs := hcal.afterInvs
         hBody₁ := by simpa using hcal.hBody₁
         hBody₂ := hcal.hBody₂
         hNoCall₁ := by simpa using hcal.hNoCall₁
         hNoCall₂ := hcal.hNoCall₂
         hCallsNoCall₁ := hcal.hCallsNoCall₁
         hCallsNoCall₂ := hcal.hCallsNoCall₂
         hPos₁ := by simpa using hcal.hPos₁
         hPos₂ := hcal.hPos₂
         ρ₁₀ := ρc₁, hFresh₁ := hFresh_res, hInv := hinv_res, hDone₁ := rfl
         st := hcal.st, hCheckSeg := by simpa using hcal.hCheckSeg
         hCheckRest := hcal.hCheckRest }⟩⟩
  · exact ⟨ρc₁, hbp1, .inr ⟨rfl, rfl, hfnSame⟩⟩

private theorem takeEdge_same_rest {F : Func} {mem : X86.Memory} {ctx : Word} {fr : Frame}
    {rest₁ rest₂ : List Frame} {ρ : Env} {e : Edge} {s₁' : State} {b : Bool}
    (hte : takeEdge F { mem, ctx, stack := fr :: rest₁ } fr rest₁ ρ e = .next s₁' b) :
    ∃ nextFr, s₁' = { mem, ctx, stack := nextFr :: rest₁ } ∧ nextFr.fn = fr.fn ∧
      takeEdge F { mem, ctx, stack := fr :: rest₂ } fr rest₂ ρ e =
        .next { mem, ctx, stack := nextFr :: rest₂ } b := by
  unfold takeEdge at hte ⊢
  cases hev : evalArgs ρ e.args with
  | none => rw [hev] at hte; cases hte
  | some vs =>
      cases hblk : F.blocks[e.target]? with
      | none => rw [hev, hblk] at hte; cases hte
      | some tgt =>
          rw [hev, hblk] at hte; dsimp only at hte
          cases hbp : bindParams ρ tgt.params vs with
          | none => rw [hbp] at hte; cases hte
          | some ρ' =>
              rw [hbp] at hte; simp only [Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              exact ⟨{ fn := fr.fn, label := e.target, pos := 0, env := ρ', dsts := fr.dsts },
                rfl, rfl, by simp [hbp]⟩

/-- `step` at a block terminator (`fr.pos` past the body), as a `match` on `B.term`. -/
private theorem step_at_term' {p : Program} {F : Func} {B : Block} {mem : X86.Memory} {ctx : Word}
    {fr : Frame} {rest : List Frame}
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) :
    step p { mem, ctx, stack := fr :: rest } =
      match B.term with
      | .jump e => takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env e
      | .br c w a b' t f =>
          match a.eval fr.env, b'.eval fr.env with
          | some va, some vb =>
              takeEdge F { mem, ctx, stack := fr :: rest } fr rest fr.env
                (if c.holds w va vb then t else f)
          | _, _ => .stuck
      | .brOvf o x a b' ok ovf =>
          match a.eval fr.env, b'.eval fr.env with
          | some va, some vb =>
              let (r, carry) := o.eval va vb
              takeEdge F { mem, ctx, stack := fr :: rest } fr rest
                (fr.env.insert x r) (if carry then ovf else ok)
          | _, _ => .stuck
      | .ret ras =>
          match evalArgs fr.env ras with
          | none => .stuck
          | some vals =>
              match rest with
              | [] => .done vals mem
              | c :: rest' =>
                  match bindParams c.env c.dsts vals with
                  | some ρ => .next { mem, ctx, stack := { c with env := ρ, dsts := [] } :: rest' } false
                  | none => .stuck
      | .tail g tas =>
          match evalArgs fr.env tas >>= enter p g with
          | some calleeF => .next { mem, ctx, stack := calleeF :: rest } true
          | none => .stuck
      | .fail r => .fail r
      | .trap => .trap := by
  unfold step; dsimp only; rw [hF]; dsimp only; rw [hB]; simp only [hlt, ↓reduceDIte]
  cases B.term with
  | jump _ | fail _ | trap => rfl
  | br _ _ a b' _ _ | brOvf _ _ a b' _ _ =>
      cases a.eval fr.env <;> cases b'.eval fr.env <;> rfl
  | ret ras =>
      cases evalArgs fr.env ras with
      | none => rfl
      | some vals =>
          cases rest with
          | nil => rfl
          | cons c rest' => cases bindParams c.env c.dsts vals <;> rfl
  | tail g tas =>
      cases evalArgs fr.env tas >>= enter p g <;> rfl

private theorem stackRel_next {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true) {s₁ s₁' s₂ : State} {b : Bool}
    (hrel : StackRel p q plan s₁ s₂)
    (hret : ∀ fr c rest vals, s₁.stack = fr :: c :: rest → Returns p fr vals →
      ResultOk p plan.sums c vals)
    (hstep : semStep p s₁ = .next s₁' b) :
    (∃ c s₂', Sem.Star (semStep q) s₂ c s₂' ∧ b.toNat ≤ c ∧ StackRel p q plan s₁' s₂') ∨
      Sem.Fails (semStep q) s₂ := by
    obtain ⟨hctx, hstack⟩ := hrel
    cases hs1 : s₁.stack with
    | nil => rw [hs1] at hstack; cases hstack
    | cons fr₁ rest₁ =>
        cases hs2 : s₂.stack with
        | nil => rw [hs1, hs2] at hstack; cases hstack
        | cons fr₂ rest₂ =>
            rw [hs1, hs2] at hstack
            obtain ⟨htopRel, hcallers⟩ := hstack
            have hstep1 : step p s₁ = .next s₁' b := semStep_next.1 hstep
            have hs1_eq : s₁ = { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ } := by
              cases s₁; cases hs1; rfl
            have hs2_eq : s₂ = { mem := s₂.mem, ctx := s₁.ctx, stack := fr₂ :: rest₂ } := by
              cases s₂; cases hs2; cases hctx; rfl
            rcases htopRel with ⟨⟨htop⟩⟩ | ⟨hmemEq, hfrEq, hfnSame⟩
            rotate_left
            · -- Identical unchanged function (`p.funcs[fr₁.fn]? = q.funcs[fr₁.fn]?`)
              rw [hs1_eq] at hstep1
              have hs2_eq' : s₂ = { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₂ } := by
                rw [hs2_eq, ← hmemEq, ← hfrEq]
              unfold step at hstep1; dsimp only at hstep1
              cases hF : p.funcs[fr₁.fn]? with
              | none => rw [hF] at hstep1; cases hstep1
              | some F =>
                  have hG : q.funcs[fr₁.fn]? = some F := hfnSame.symm.trans hF
                  rw [hF] at hstep1; dsimp only at hstep1
                  cases hB : F.blocks[fr₁.label]? with
                  | none => rw [hB] at hstep1; cases hstep1
                  | some B =>
                      rw [hB] at hstep1; dsimp only at hstep1
                      by_cases hlt : fr₁.pos < B.body.size
                      · simp only [hlt, ↓reduceDIte] at hstep1
                        cases hst : B.body[fr₁.pos] with
                        | assign x r | limb r1 r2 op | store w m a =>
                            rw [hst] at hstep1; dsimp only at hstep1; rw [← hst] at hstep1
                            cases hex : (B.body[fr₁.pos]).exec fr₁.env s₁.mem s₁.ctx with
                            | none => rw [hex] at hstep1; cases hstep1
                            | some res =>
                                obtain ⟨ρ', mem'⟩ := res
                                rw [hex] at hstep1; simp only [Step.next.injEq] at hstep1
                                obtain ⟨rfl, rfl⟩ := hstep1
                                have hstep2 : step q s₂ = .next { mem := mem', ctx := s₁.ctx, stack := { fr₁ with pos := fr₁.pos + 1, env := ρ' } :: rest₂ } false := by
                                  rw [hs2_eq']; unfold step; simp only [hG, hB, hlt, ↓reduceDIte]
                                  rw [hst]; dsimp only; rw [← hst, hex]
                                exact .inl ⟨0, _, star_of_step hstep2, Nat.le_refl _, rfl, .inr ⟨rfl, rfl, hfnSame⟩, hcallers⟩
                        | call rs g as =>
                            rw [hst] at hstep1; dsimp only at hstep1
                            cases hev : evalArgs fr₁.env as with
                            | none => rw [hev] at hstep1; cases hstep1
                            | some vals =>
                                rw [hev] at hstep1; simp only [Option.bind_eq_bind, Option.bind_some] at hstep1
                                cases hent1 : enter p g vals with
                                | none => rw [hent1] at hstep1; cases hstep1
                                | some callee₁ =>
                                    rw [hent1] at hstep1; simp only [Step.next.injEq] at hstep1
                                    obtain ⟨rfl, rfl⟩ := hstep1
                                    obtain ⟨callee₂, hent2, htop_c⟩ := enter_rel hp (mem := s₁.mem) (ctx := s₁.ctx) hent1
                                    have hstep2 : step q s₂ = .next { mem := s₁.mem, ctx := s₁.ctx, stack := callee₂ :: { fr₁ with pos := fr₁.pos + 1, dsts := rs } :: rest₂ } true := by
                                      rw [hs2_eq']; unfold step; simp only [hG, hB, hlt, ↓reduceDIte, hst, hev, Option.bind_eq_bind, Option.bind_some, hent2]
                                    exact .inl ⟨1, _, star_of_step hstep2, Nat.le_refl _, rfl, htop_c, .cons (.inr ⟨rfl, hfnSame⟩) hcallers⟩
                      · simp only [hlt, ↓reduceDIte] at hstep1
                        have hstep2_term := (congrArg (step q) hs2_eq').trans
                          (step_at_term' (p := q) (F := F) (B := B) (mem := s₁.mem) (ctx := s₁.ctx)
                            (fr := fr₁) (rest := rest₂) hG hB hlt)
                        cases ht : B.term with
                        | jump e =>
                            rw [ht] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                            obtain ⟨nFr, rfl, hfnN, hte2⟩ := takeEdge_same_rest (rest₂ := rest₂) hstep1
                            exact .inl ⟨b.toNat, _, star_of_step (hstep2_term.trans hte2), Nat.le_refl _, rfl,
                              .inr ⟨rfl, rfl, by rw [hfnN]; exact hfnSame⟩, hcallers⟩
                        | br cond w a b' t f =>
                            rw [ht] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                            cases ha : a.eval fr₁.env with
                            | none => rw [ha] at hstep1; cases hstep1
                            | some va =>
                                cases hb : b'.eval fr₁.env with
                                | none => rw [ha, hb] at hstep1; cases hstep1
                                | some vb =>
                                    rw [ha, hb] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                                    obtain ⟨nFr, rfl, hfnN, hte2⟩ := takeEdge_same_rest (rest₂ := rest₂) hstep1
                                    exact .inl ⟨b.toNat, _, star_of_step (hstep2_term.trans hte2), Nat.le_refl _, rfl,
                                      .inr ⟨rfl, rfl, by rw [hfnN]; exact hfnSame⟩, hcallers⟩
                        | brOvf op dst a b' ok ovf =>
                            rw [ht] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                            cases ha : a.eval fr₁.env with
                            | none => rw [ha] at hstep1; cases hstep1
                            | some va =>
                                cases hb : b'.eval fr₁.env with
                                | none => rw [ha, hb] at hstep1; cases hstep1
                                | some vb =>
                                    rw [ha, hb] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                                    obtain ⟨nFr, rfl, hfnN, hte2⟩ := takeEdge_same_rest (rest₂ := rest₂) hstep1
                                    exact .inl ⟨b.toNat, _, star_of_step (hstep2_term.trans hte2), Nat.le_refl _, rfl,
                                      .inr ⟨rfl, rfl, by rw [hfnN]; exact hfnSame⟩, hcallers⟩
                        | ret args =>
                            rw [ht] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                            cases hev : evalArgs fr₁.env args with
                            | none => rw [hev] at hstep1; cases hstep1
                            | some vs =>
                                rw [hev] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                                cases rest₁ with
                                | nil => cases hstep1
                                | cons c₁ r₁ =>
                                    cases hcallers with
                                    | cons hcal hcallers' =>
                                        rename_i c₂ r₂
                                        dsimp only at hstep1 hstep2_term
                                        cases hbp1 : bindParams c₁.env c₁.dsts vs with
                                        | none => rw [hbp1] at hstep1; cases hstep1
                                        | some ρc₁ =>
                                            rw [hbp1] at hstep1; simp only [Step.next.injEq] at hstep1
                                            obtain ⟨rfl, rfl⟩ := hstep1
                                            obtain ⟨ρc₂, hbp2, htop_res⟩ := resumeCaller_rel (mem := s₁.mem) hcal
                                              (hret fr₁ c₁ r₁ vs hs1 ⟨F, B, args, hF, hB, hlt, ht, hev⟩) hbp1
                                            rw [hbp2] at hstep2_term
                                            exact .inl ⟨0, _, star_of_step hstep2_term, Nat.le_refl _, rfl, htop_res, hcallers'⟩
                        | tail g args =>
                            rw [ht] at hstep1 hstep2_term; dsimp only at hstep1 hstep2_term
                            cases hev : evalArgs fr₁.env args with
                            | none => rw [hev] at hstep1; cases hstep1
                            | some vs =>
                                rw [hev] at hstep1 hstep2_term; simp only [Option.bind_eq_bind, Option.bind_some] at hstep1 hstep2_term
                                cases hent1 : enter p g vs with
                                | none => rw [hent1] at hstep1; cases hstep1
                                | some callee₁ =>
                                    rw [hent1] at hstep1; simp only [Step.next.injEq] at hstep1
                                    obtain ⟨rfl, rfl⟩ := hstep1
                                    obtain ⟨callee₂, hent2, htop_c⟩ := enter_rel hp (mem := s₁.mem) (ctx := s₁.ctx) hent1
                                    rw [hent2] at hstep2_term
                                    exact .inl ⟨1, _, star_of_step hstep2_term, Nat.le_refl _, rfl, htop_c, hcallers⟩
                        | fail _ => rw [ht] at hstep1; cases hstep1
                        | trap => rw [ht] at hstep1; cases hstep1
            -- Planned function (`htop : TopFrameData`): case split on remaining statements
            cases hrem : htop.rem₁ with
            | cons s rem₁' =>
                -- Case A: `fr₁` steps a local non-call statement; `fr₂` takes 0 steps!
                have hpos_lt : fr₁.pos < htop.B₁.body.size := by
                  have := congrArg List.length htop.hBody₁
                  simp only [Array.length_toList, List.length_append, hrem, List.length_cons] at this
                  have := htop.hPos₁; omega
                have hget : htop.B₁.body[fr₁.pos] = s := by
                  have hopt : htop.B₁.body.toList[fr₁.pos]? = some s := by
                    rw [htop.hBody₁, hrem, htop.hPos₁]
                    simp [List.append_assoc]
                  simp only [Array.getElem?_toList, Array.getElem?_eq_some_iff] at hopt
                  exact hopt.2
                have hnc_s : s.isCall = false := htop.hNoCall₁ s (by simp [hrem])
                rw [hs1_eq] at hstep1
                unfold step at hstep1
                simp only [htop.hF, htop.hB₁, hpos_lt, ↓reduceDIte, hget] at hstep1
                cases hsc : s with
                | call _ _ _ => rw [hsc] at hnc_s; cases hnc_s
                | assign _ _ | limb _ _ _ | store _ _ _ =>
                    rw [hsc] at hstep1; dsimp only at hstep1; rw [← hsc] at hstep1
                    cases hex : s.exec fr₁.env s₁.mem s₁.ctx with
                    | none => rw [hex] at hstep1; cases hstep1
                    | some res =>
                        obtain ⟨ρ₁', mem₁'⟩ := res
                        rw [hex] at hstep1
                        simp only [Step.next.injEq] at hstep1
                        obtain ⟨rfl, rfl⟩ := hstep1
                        have hdone' : execList htop.ρ₁₀ s₂.mem s₁.ctx (htop.done₁ ++ [s]) = some (ρ₁', mem₁') :=
                          execList_snoc htop.hDone₁ hex
                        have hconcat : (htop.done₁ ++ [s]) ++ rem₁' = htop.done₁ ++ htop.rem₁ := by
                          rw [hrem, List.append_assoc]; rfl
                        refine .inl ⟨0, s₂, .refl _, Nat.le_refl _, hctx, ?_⟩
                        rw [hs2]
                        refine ⟨?_, hcallers⟩
                        exact .inl
                          ⟨{ htop with
                             done₁ := htop.done₁ ++ [s]
                             rem₁ := rem₁'
                             hBody₁ := by rw [hconcat]; exact htop.hBody₁
                             hNoCall₁ := by rw [hconcat]; exact htop.hNoCall₁
                             hPos₁ := by simp [htop.hPos₁, Nat.add_assoc]
                             hDone₁ := hdone'
                             hCheckSeg := by rw [hconcat]; exact htop.hCheckSeg }⟩
            | nil =>
                -- Sync target frame `fr₂` across `seg₂` in 0 charges!
                obtain ⟨ρ_sym, ρ₂', snaps, hstar_seg, hseg⟩ := checkSeg_sync (rest₂ := rest₂) htop hrem
                have hFreshFr1 : ∀ u, funcRegBound htop.F ≤ u → fr₁.env[u]? = none :=
                  execList_keys_lt htop.hFresh₁
                    (fun s hs => (funcRegBound_block_ge htop.hB₁).2.1 s
                      (by rw [htop.hBody₁]; simp [hs]))
                    htop.hDone₁
                cases hcalls1 : htop.calls₁ with
                | cons c₁ restCalls1 =>
                    -- Case B: `fr₁` is at `.call c₁.rs c₁.fn c₁.args`!
                    have hrest_chk := htop.hCheckRest
                    rw [hcalls1] at hrest_chk
                    cases hcalls2 : htop.calls₂ with
                    | nil => rw [hcalls2] at hrest_chk; cases hrest_chk
                    | cons c₂ restCalls2 =>
                        cases hinvs : htop.afterInvs with
                        | nil => rw [hcalls2, hinvs] at hrest_chk; cases hrest_chk
                        | cons postInv restInvs =>
                            rw [hcalls2, hinvs] at hrest_chk
                            simp only [checkCallsAndTerm, Bool.and_eq_true, beq_iff_eq] at hrest_chk
                            obtain ⟨⟨⟨⟨hfn_eq, hrs_eq⟩, hargs_eq⟩, hafter_chk⟩, hnext_chk⟩ := hrest_chk
                            cases hcs_next : checkSeg (funcRegBound htop.F) postInv c₁.after c₂.after with
                            | none => rw [hcs_next] at hnext_chk; cases hnext_chk
                            | some stNext =>
                                rw [hcs_next] at hnext_chk
                                -- Decode source `.call` step
                                have hpos1_lt : fr₁.pos < htop.B₁.body.size := by
                                  have := congrArg List.length htop.hBody₁
                                  simp only [Array.length_toList, List.length_append, hrem, List.append_nil,
                                    hcalls1, callsTail, List.length_cons] at this
                                  have := htop.hPos₁; omega
                                have hget1 : htop.B₁.body[fr₁.pos] = .call c₁.rs c₁.fn c₁.args := by
                                  have hopt : htop.B₁.body.toList[fr₁.pos]? = some (.call c₁.rs c₁.fn c₁.args) := by
                                    rw [htop.hBody₁, hrem, List.append_nil, hcalls1, callsTail, htop.hPos₁]
                                    simp [List.append_assoc]
                                  simp only [Array.getElem?_toList, Array.getElem?_eq_some_iff] at hopt
                                  exact hopt.2
                                rw [hs1_eq] at hstep1
                                unfold step at hstep1
                                simp only [htop.hF, htop.hB₁, hpos1_lt, ↓reduceDIte, hget1,
                                  Option.bind_eq_bind] at hstep1
                                cases hev1 : evalArgs fr₁.env c₁.args with
                                | none => rw [hev1] at hstep1; cases hstep1
                                | some vals =>
                                    rw [hev1] at hstep1
                                    simp only [Option.bind_some] at hstep1
                                    cases hent1 : enter p c₁.fn vals with
                                    | none => rw [hent1] at hstep1; cases hstep1
                                    | some callee₁ =>
                                        rw [hent1] at hstep1
                                        simp only [Step.next.injEq] at hstep1
                                        obtain ⟨rfl, rfl⟩ := hstep1
                                        have hev2 := checkArgsEquiv_sound hseg hargs_eq hev1
                                        obtain ⟨callee₂, hent2, htop_callee⟩ := enter_rel hp (mem := s₁.mem) (ctx := s₁.ctx) hent1
                                        -- Step target `.call c₂.rs c₂.fn c₂.args`
                                        have hpos2_lt : htop.pre₂.length + htop.seg₂.length < htop.B₂.body.size := by
                                          have := congrArg List.length htop.hBody₂
                                          simp only [Array.length_toList, List.length_append, hcalls2,
                                            callsTail, List.length_cons] at this
                                          omega
                                        have hget2 : htop.B₂.body[htop.pre₂.length + htop.seg₂.length] = .call c₂.rs c₂.fn c₂.args := by
                                          have hopt : htop.B₂.body.toList[htop.pre₂.length + htop.seg₂.length]? =
                                              some (.call c₂.rs c₂.fn c₂.args) := by
                                            rw [htop.hBody₂, hcalls2, callsTail]
                                            simp [List.append_assoc]
                                          simp only [Array.getElem?_toList, Array.getElem?_eq_some_iff] at hopt
                                          exact hopt.2
                                        have hst_call := step_call (p := q) (F := htop.G) (B := htop.B₂)
                                          (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.pre₂.length + htop.seg₂.length, env := ρ₂', dsts := [] })
                                          (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx)
                                          htop.hG htop.hB₂ hpos2_lt hget2 hev2 (by rw [← hfn_eq]; exact hent2)
                                        have hstar_all := (star_congr_left hs2_eq hstar_seg).trans (star_of_step hst_call)
                                        have hcaller_new : CallerFrameRel p q plan s₁.ctx
                                            { fr₁ with pos := fr₁.pos + 1, dsts := c₁.rs }
                                            { fn := fr₁.fn, label := htop.bp.target,
                                              pos := htop.pre₂.length + htop.seg₂.length + 1,
                                              env := ρ₂', dsts := c₂.rs } := .inl
                                          ⟨{ fnEq := rfl, dstsLenEq := hrs_eq.symm
                                             F := htop.F, G := htop.G, fplan := htop.fplan, bp := htop.bp
                                             B₁ := htop.B₁, B₂ := htop.B₂
                                             hF := htop.hF, hG := htop.hG, hFP := htop.hFP, hBP := htop.hBP
                                             hL' := rfl, hB₁ := htop.hB₁, hB₂ := htop.hB₂
                                             pre₁ := htop.pre₁ ++ htop.done₁ ++ [.call c₁.rs c₁.fn c₁.args]
                                             seg₁ := c₁.after, calls₁ := restCalls1
                                             pre₂ := htop.pre₂ ++ htop.seg₂ ++ [.call c₂.rs c₂.fn c₂.args]
                                             seg₂ := c₂.after, calls₂ := restCalls2
                                             postInv, afterInvs := restInvs
                                             hBody₁ := by
                                               have hb := htop.hBody₁
                                               rw [hrem, List.append_nil, hcalls1, callsTail, reconBody_eq_append] at hb
                                               simpa [List.append_assoc] using hb
                                             hBody₂ := by
                                               have hb := htop.hBody₂
                                               rw [hcalls2, callsTail, reconBody_eq_append] at hb
                                               simpa [List.append_assoc] using hb
                                             hNoCall₁ := htop.hCallsNoCall₁ c₁ (by rw [hcalls1]; simp)
                                             hNoCall₂ := htop.hCallsNoCall₂ c₂ (by rw [hcalls2]; simp)
                                             hCallsNoCall₁ := fun c hc => htop.hCallsNoCall₁ c (by rw [hcalls1]; simp [hc])
                                             hCallsNoCall₂ := fun c hc => htop.hCallsNoCall₂ c (by rw [hcalls2]; simp [hc])
                                             hPos₁ := by simp [htop.hPos₁, Nat.add_assoc]
                                             hPos₂ := by simp [Nat.add_assoc]
                                             hFresh₁ := hFreshFr1
                                             hDstsLt := fun x hx =>
                                               (funcRegBound_block_ge htop.hB₁).2.1 (.call c₁.rs c₁.fn c₁.args)
                                                 (by rw [htop.hBody₁, hcalls1, callsTail]; simp) x (by simpa [Stmt.defs] using hx)
                                             hResume := fun mem' vals' ρa ρb hres hba hbb =>
                                               checkAfterCall_sound (mem' := mem') hseg hafter_chk hev1
                                                 (ResultOk.oddOfCall hres htop.hF htop.hB₁ hpos1_lt hget1 hev1) hba hbb
                                             st := stNext, hCheckSeg := hcs_next, hCheckRest := hnext_chk }⟩
                                        exact .inl ⟨0 + 1, _, hstar_all, Nat.le_refl _, rfl,
                                          htop_callee, .cons hcaller_new hcallers⟩
                | nil =>
                    -- Case C: `fr₁` is at `htop.B₁.term`!
                    have hrest_chk := htop.hCheckRest
                    rw [hcalls1] at hrest_chk
                    cases hcalls2 : htop.calls₂ with
                    | cons _ _ => rw [hcalls2] at hrest_chk; cases hrest_chk
                    | nil =>
                        cases hinvs : htop.afterInvs with
                        | cons _ _ => rw [hcalls2, hinvs] at hrest_chk; cases hrest_chk
                        | nil =>
                            rw [hcalls2, hinvs] at hrest_chk
                            simp only [checkCallsAndTerm] at hrest_chk
                            have hpos1_eq : fr₁.pos = htop.B₁.body.size := by
                              have := congrArg List.length htop.hBody₁
                              simp only [Array.length_toList, List.length_append, hrem, List.append_nil,
                                hcalls1, callsTail] at this
                              rw [htop.hPos₁, this]
                            have hpos2_eq : htop.pre₂.length + htop.seg₂.length = htop.B₂.body.size := by
                              have := congrArg List.length htop.hBody₂
                              simp only [Array.length_toList, List.length_append, hcalls2, callsTail,
                                List.length_nil, Nat.add_zero] at this
                              exact this.symm
                            rw [hs1_eq, step_term htop.hF htop.hB₁ hpos1_eq] at hstep1
                            rw [hpos2_eq] at hstar_seg
                            have hstar_seg' : Sem.Star (semStep q) s₂ 0
                                (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂) :=
                              star_congr_left hs2_eq hstar_seg
                            have hsmem_seg : applyWrites ρ_sym s₁.ctx snaps (snaps 0) htop.st.smem1 = some s₁.mem := by
                              rw [hseg.snaps0]; exact hseg.smem1Ok
                            have hmemEq0_seg : ∀ m0 ∈ htop.st.memEq0, ∃ va vv,
                                m0.addr.eval ρ_sym s₁.ctx snaps = some va ∧
                                m0.val.eval ρ_sym s₁.ctx snaps = some vv ∧
                                (snaps 0).read m0.width va = vv := by
                              intro m0 hm0
                              rw [hseg.snaps0]
                              exact hseg.memEq0Ok m0 hm0
                            -- Helper to finish edge transitions via `checkEdge_sound`
                            have finishEdge : ∀ (e1 : Edge) (ρ1Next : Env) (srcEnv1 : Src.NatMap SymExpr)
                                (srcDef1 : Src.NatSet) (tgtEnv1 : Src.NatMap SymExpr) (fs1 : List PFact)
                                (e2 : Edge) (ρ2Next : Env),
                                (∀ u, funcRegBound htop.F ≤ u → ρ1Next[u]? = none) →
                                (∀ x v, ρ1Next[x]? = some v → (srcLookup srcEnv1 x).eval ρ_sym s₁.ctx snaps = some v) →
                                (∀ x, srcDef1.contains x = true → ρ1Next[x]?.isSome = true) →
                                (∀ y ey, tgtEnv1.get? y = some ey → ∃ v, ρ2Next[y]? = some v ∧ ey.eval ρ_sym s₁.ctx snaps = some v) →
                                FactsHold ρ_sym s₁.ctx snaps fs1 →
                                takeEdge htop.F { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ ρ1Next e1 = .next s₁' b →
                                step q (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂) =
                                  takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂)
                                    { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] } rest₂ ρ2Next e2 →
                                checkEdge htop.F htop.G htop.fplan srcEnv1 srcDef1 tgtEnv1 fs1
                                  htop.st.smem1 htop.st.memEq0 htop.bp.target
                                  (decide (e1.target ≤ fr₁.label)) e1 e2 maxEdgeHops = true →
                                (∃ c s₂', Sem.Star (semStep q) s₂ c s₂' ∧ b.toNat ≤ c ∧ StackRel p q plan s₁' s₂') ∨
                                  Sem.Fails (semStep q) s₂ := by
                              intro e1 ρ1Next srcEnv1 srcDef1 tgtEnv1 fs1 e2 ρ2Next hFreshNext hsrc1 hdef1 htgt1 hfs1 hte1 hst2 hce
                              unfold takeEdge at hte1
                              cases hev1 : evalArgs ρ1Next e1.args with
                              | none => rw [hev1] at hte1; cases hte1
                              | some vals1 =>
                                  cases hftgt : htop.F.blocks[e1.target]? with
                                  | none => rw [hev1, hftgt] at hte1; cases hte1
                                  | some fTgt =>
                                      rw [hev1, hftgt] at hte1; dsimp only at hte1
                                      cases hbp1 : bindParams ρ1Next fTgt.params vals1 with
                                      | none => rw [hbp1] at hte1; cases hte1
                                      | some ρ1' =>
                                          rw [hbp1] at hte1
                                          simp only [Step.next.injEq] at hte1
                                          obtain ⟨rfl, rfl⟩ := hte1
                                          rcases checkEdge_sound hp htop.hF htop.hG htop.hFP hsrc1 hdef1
                                              hsmem_seg hmemEq0_seg hftgt hev1 hbp1 hFreshNext
                                              maxEdgeHops tgtEnv1 fs1 htop.bp.target htop.B₂.body.size
                                              (decide (e1.target ≤ fr₁.label)) e2 ρ₂' ρ2Next htgt1 hfs1 hce hst2 with
                                            ⟨c2, ρ2', bp', _, hst_edge, hc2, htop'⟩ | hfail
                                          · have hfr1' : { fr₁ with label := e1.target, pos := 0, env := ρ1' } =
                                                { fn := fr₁.fn, label := e1.target, pos := 0, env := ρ1', dsts := [] } := by
                                              cases fr₁; simp only [Frame.mk.injEq]; exact ⟨trivial, trivial, trivial, trivial, htop.dsts1⟩
                                            rw [hfr1']
                                            exact .inl ⟨0 + c2, _, hstar_seg'.trans hst_edge, by omega, rfl, htop', hcallers⟩
                                          · exact .inr (fails_of_star_fails hstar_seg' hfail)
                            -- Dispatch on `(htop.B₁.term, htop.B₂.term)`
                            cases ht1 : htop.B₁.term <;> cases ht2 : htop.B₂.term <;>
                              rw [ht1, ht2] at hrest_chk <;> try (simp [checkTerm] at hrest_chk; done)
                            · -- jump vs jump
                              rename_i e1 e2
                              simp only [ht1] at hstep1
                              simp only [checkTerm] at hrest_chk
                              have hst2 := step_jump (p := q) (F := htop.G) (B := htop.B₂)
                                (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                              exact finishEdge e1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv htop.st.facts
                                e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                            · -- jump vs br (hoisted `.fail` guard in existing preheader)
                              rename_i e1 gc gw ga gb gt gf
                              simp only [ht1] at hstep1
                              simp only [checkTerm] at hrest_chk
                              cases hea : evalTgtArg htop.st.tgtEnv ga with
                              | none => rw [hea] at hrest_chk; cases hrest_chk
                              | some ea =>
                                  cases heb : evalTgtArg htop.st.tgtEnv gb with
                                  | none => rw [hea, heb] at hrest_chk; cases hrest_chk
                                  | some eb =>
                                      rw [hea, heb] at hrest_chk
                                      obtain ⟨va, hva, heva⟩ := evalTgtArg_sound hseg.tgtEnvEval hea
                                      obtain ⟨vb, hvb, hevb⟩ := evalTgtArg_sound hseg.tgtEnvEval heb
                                      have hst2 := step_br (p := q) (F := htop.G) (B := htop.B₂)
                                        (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                        (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2 hva hvb
                                      by_cases hgf : isFailEdge htop.G gf = true
                                      · simp only [hgf, ↓reduceIte] at hrest_chk
                                        cases hcond : gc.holds gw va vb with
                                        | false =>
                                            rw [hcond] at hst2
                                            exact .inr (fails_of_star_fails hstar_seg' (isFailEdge_fails htop.hG hgf hst2))
                                        | true =>
                                            rw [hcond] at hst2
                                            exact finishEdge e1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                              (addFact htop.st.facts gc gw ea eb true) gt ρ₂' hFreshFr1
                                              hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                              (addFact_holds hseg.factsHold heva hevb hcond) hstep1 hst2 hrest_chk
                                      · simp only [hgf, Bool.false_eq_true, ↓reduceIte] at hrest_chk
                                        by_cases hgt : isFailEdge htop.G gt = true
                                        · simp only [hgt, ↓reduceIte] at hrest_chk
                                          cases hcond : gc.holds gw va vb with
                                          | true =>
                                              rw [hcond] at hst2
                                              exact .inr (fails_of_star_fails hstar_seg' (isFailEdge_fails htop.hG hgt hst2))
                                          | false =>
                                              rw [hcond] at hst2
                                              exact finishEdge e1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                (addFact htop.st.facts gc gw ea eb false) gf ρ₂' hFreshFr1
                                                hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                (addFact_holds hseg.factsHold heva hevb hcond) hstep1 hst2 hrest_chk
                                        · simp only [hgt, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest_chk
                                          obtain ⟨hchkT, hchkF⟩ := hrest_chk
                                          cases hcond : gc.holds gw va vb with
                                          | true =>
                                              rw [hcond] at hst2
                                              exact finishEdge e1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                (addFact htop.st.facts gc gw ea eb true) gt ρ₂' hFreshFr1
                                                hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                (addFact_holds hseg.factsHold heva hevb hcond) hstep1 hst2 hchkT
                                          | false =>
                                              rw [hcond] at hst2
                                              exact finishEdge e1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                (addFact htop.st.facts gc gw ea eb false) gf ρ₂' hFreshFr1
                                                hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                (addFact_holds hseg.factsHold heva hevb hcond) hstep1 hst2 hchkF
                            · -- br vs jump (folded branch)
                              rename_i c1 w1 a1 b1 t1 f1 e2
                              simp only [ht1] at hstep1
                              cases hva : a1.eval fr₁.env with
                              | none => rw [hva] at hstep1; cases hstep1
                              | some va1 =>
                                  cases hvb : b1.eval fr₁.env with
                                  | none => rw [hva, hvb] at hstep1; cases hstep1
                                  | some vb1 =>
                                      rw [hva, hvb] at hstep1; dsimp only at hstep1
                                      have hea1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hva)
                                      have heb1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hvb)
                                      have hst2 := step_jump (p := q) (F := htop.G) (B := htop.B₂)
                                        (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                        (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                                      simp only [checkTerm] at hrest_chk
                                      cases hcf : condFromFactsEx htop.st.facts c1 w1
                                          (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                          (argToSym (srcLookup htop.st.srcEnv) b1).norm with
                                      | some r =>
                                          have hr := condFromFactsEx_sound hseg.factsHold hcf hea1 heb1
                                          rw [hr] at hstep1
                                          cases r <;> rw [hcf] at hrest_chk
                                          · exact finishEdge f1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv htop.st.facts
                                              e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                          · exact finishEdge t1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv htop.st.facts
                                              e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                      | none =>
                                          rw [hcf] at hrest_chk
                                          by_cases htf : (t1 == f1) = true
                                          · have htf' : t1 = f1 := by simpa using htf
                                            simp only [htf, ↓reduceIte] at hrest_chk
                                            rw [← htf', ite_self] at hstep1
                                            exact finishEdge t1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv htop.st.facts
                                              e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                          · simp [htf] at hrest_chk
                            · -- br vs br
                              rename_i c1 w1 a1 b1 t1 f1 c2 w2 a2 b2 t2 f2
                              simp only [ht1] at hstep1
                              cases hva1 : a1.eval fr₁.env with
                              | none => rw [hva1] at hstep1; cases hstep1
                              | some va1 =>
                                  cases hvb1 : b1.eval fr₁.env with
                                  | none => rw [hva1, hvb1] at hstep1; cases hstep1
                                  | some vb1 =>
                                      rw [hva1, hvb1] at hstep1; dsimp only at hstep1
                                      simp only [checkTerm] at hrest_chk
                                      cases hea2 : evalTgtArg htop.st.tgtEnv a2 with
                                      | none => rw [hea2] at hrest_chk; cases hrest_chk
                                      | some ea2 =>
                                          cases heb2 : evalTgtArg htop.st.tgtEnv b2 with
                                          | none => rw [hea2, heb2] at hrest_chk; cases hrest_chk
                                          | some eb2 =>
                                              rw [hea2, heb2] at hrest_chk; dsimp only at hrest_chk
                                              obtain ⟨va2, hva2, heva2⟩ := evalTgtArg_sound hseg.tgtEnvEval hea2
                                              obtain ⟨vb2, hvb2, hevb2⟩ := evalTgtArg_sound hseg.tgtEnvEval heb2
                                              have hea1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hva1)
                                              have heb1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hvb1)
                                              have hst2 := step_br (p := q) (F := htop.G) (B := htop.B₂)
                                                (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                                (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2 hva2 hvb2
                                              cases hcrel : checkCondRelation htop.st.facts c1 w1
                                                  (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                  (argToSym (srcLookup htop.st.srcEnv) b1).norm c2 w2 ea2 eb2 with
                                              | none =>
                                                  rw [hcrel] at hrest_chk
                                                  simp only [Bool.and_eq_true] at hrest_chk
                                                  obtain ⟨hArmT, hArmF⟩ := hrest_chk
                                                  have finishSplitArm : ∀ (fsArm : List PFact) (e2 : Edge),
                                                      FactsHold ρ_sym s₁.ctx snaps fsArm →
                                                      step q (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂) =
                                                        takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂)
                                                          { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] } rest₂ ρ₂' e2 →
                                                      checkBrSplitArm htop.F htop.G htop.fplan fr₁.label htop.bp.target htop.st fsArm
                                                        c1 w1 (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                        (argToSym (srcLookup htop.st.srcEnv) b1).norm t1 f1 e2 = true →
                                                      (∃ c₂ s₂', Sem.Star (semStep q) s₂ c₂ s₂' ∧ b.toNat ≤ c₂ ∧ StackRel p q plan s₁' s₂') ∨
                                                      Sem.Fails (semStep q) s₂ := by
                                                    intro fsArm e2 hfsArm hstArm hchkArm
                                                    have finishRelay :
                                                        checkBrSplitRelay htop.F htop.G htop.fplan fr₁.label htop.bp.target htop.st fsArm
                                                          c1 w1 (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                          (argToSym (srcLookup htop.st.srcEnv) b1).norm t1 f1 e2 = true →
                                                        (∃ c₂ s₂', Sem.Star (semStep q) s₂ c₂ s₂' ∧ b.toNat ≤ c₂ ∧ StackRel p q plan s₁' s₂') ∨
                                                        Sem.Fails (semStep q) s₂ := by
                                                      intro hchkArm
                                                      unfold checkBrSplitRelay at hchkArm
                                                      have hstepOne : ∀ {curL curPos : Label} {ch0 : Bool}
                                                          {env0 : Src.NatMap SymExpr} {ρCur : Env} {eCur : Edge}
                                                          {l1 : Label} {ch1 : Bool} {env1 : Src.NatMap SymExpr} {t1' : Term},
                                                          (∀ y ey, env0.get? y = some ey → ∃ v, ρCur[y]? = some v ∧ ey.eval ρ_sym s₁.ctx snaps = some v) →
                                                          step q (atState s₁.mem s₁.ctx fr₁.fn curL curPos ρCur rest₂) =
                                                            takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn curL curPos ρCur rest₂)
                                                              { fn := fr₁.fn, label := curL, pos := curPos, env := ρCur, dsts := [] } rest₂ ρCur eCur →
                                                          stepBrSplitTarget htop.G curL ch0 env0 eCur = some (l1, ch1, env1, t1') →
                                                          ∃ (gBlk : Block) (ρ1 : Env),
                                                            htop.G.blocks[l1]? = some gBlk ∧ gBlk.term = t1' ∧
                                                            Sem.Star (semStep q)
                                                              (atState s₁.mem s₁.ctx fr₁.fn curL curPos ρCur rest₂)
                                                              (decide (eCur.target ≤ curL)).toNat
                                                              (atState s₁.mem s₁.ctx fr₁.fn l1 gBlk.body.size ρ1 rest₂) ∧
                                                            (∀ y ey, env1.get? y = some ey → ∃ v, ρ1[y]? = some v ∧ ey.eval ρ_sym s₁.ctx snaps = some v) ∧
                                                            ch1 = (ch0 || decide (eCur.target ≤ curL)) := by
                                                        intro curL curPos ch0 env0 ρCur eCur l1 ch1 env1 t1' hEnvCur hStCur hStep
                                                        unfold stepBrSplitTarget at hStep
                                                        cases hgB : htop.G.blocks[eCur.target]? with
                                                        | none => rw [hgB] at hStep; cases hStep
                                                        | some gB =>
                                                            cases htA : evalTgtArgs env0 eCur.args with
                                                            | none => rw [hgB, htA] at hStep; cases hStep
                                                            | some tA =>
                                                                rw [hgB, htA] at hStep
                                                                by_cases hlen : (eCur.args.length != gB.params.length) = true
                                                                · simp [hlen] at hStep
                                                                · have hlen_eq : eCur.args.length = gB.params.length := by simpa [bne] using hlen
                                                                  simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hStep
                                                                  cases htot : stepTotalTgtList (bindNatMap env0 gB.params tA) gB.body.toList with
                                                                  | none => rw [htot] at hStep; cases hStep
                                                                  | some envA =>
                                                                      rw [htot] at hStep
                                                                      simp only [Option.some.injEq, Prod.mk.injEq] at hStep
                                                                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hStep
                                                                      obtain ⟨vals₂, hevals₂, hfa₂⟩ := evalTgtArgs_sound hEnvCur htA
                                                                      have hlen_t : eCur.args.length = vals₂.length :=
                                                                        (evalTgtArgs_length htA).trans hfa₂.length_eq
                                                                      obtain ⟨ρA0, hbpA⟩ := bindParams_exists (ρ := ρCur) (ps := gB.params) (vs := vals₂)
                                                                        (by rw [← hlen_eq, hlen_t])
                                                                      have htgtA0 := bindParams_tgt_inv hbpA hfa₂ hEnvCur
                                                                      have htake : takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn curL curPos ρCur rest₂)
                                                                          { fn := fr₁.fn, label := curL, pos := curPos, env := ρCur, dsts := [] } rest₂ ρCur eCur =
                                                                          .next (atState s₁.mem s₁.ctx fr₁.fn eCur.target 0 ρA0 rest₂) (decide (eCur.target ≤ curL)) := by
                                                                        unfold takeEdge; rw [hevals₂, hgB]; dsimp only; rw [hbpA]
                                                                      rw [htake] at hStCur
                                                                      have hstE := star_of_step hStCur
                                                                      obtain ⟨hncA, ρA, hxA, htgtA⟩ := stepTotalTgtList_sound (mem := s₁.mem) htgtA0 htot
                                                                      have hstBody : Sem.Star (semStep q)
                                                                          (atState s₁.mem s₁.ctx fr₁.fn eCur.target 0 ρA0 rest₂) 0
                                                                          (atState s₁.mem s₁.ctx fr₁.fn eCur.target gB.body.size ρA rest₂) := by
                                                                        have := star_stmts (p := q) (F := htop.G) (B := gB) (fn := fr₁.fn) (L := eCur.target)
                                                                          (dsts := []) (rest := rest₂) (pre := []) (ss := gB.body.toList) (post := [])
                                                                          htop.hG hgB (by simp) hncA hxA
                                                                        simpa using this
                                                                      have hstAll := hstE.trans hstBody
                                                                      rw [Nat.add_zero] at hstAll
                                                                      exact ⟨gB, ρA, hgB, rfl, hstAll, htgtA, rfl⟩
                                                      have hresolve : ∀ {lArm : Label} {edgeCharged : Bool}
                                                          {tgtEnvArm : Src.NatMap SymExpr} {c3 : Cond} {w3 : Width}
                                                          {a3 b3 : Arg} {t3 f3 : Edge},
                                                          (match stepBrSplitTarget htop.G htop.bp.target false htop.st.tgtEnv e2 with
                                                           | some (l1, ch1, env1, .jump e3) => stepBrSplitTarget htop.G l1 ch1 env1 e3
                                                           | other => other) =
                                                          some (lArm, edgeCharged, tgtEnvArm, .br c3 w3 a3 b3 t3 f3) →
                                                          ∃ (gArm : Block) (ρ₂Arm : Env) (cArm : Nat),
                                                            htop.G.blocks[lArm]? = some gArm ∧
                                                            gArm.term = .br c3 w3 a3 b3 t3 f3 ∧
                                                            Sem.Star (semStep q) s₂ cArm
                                                              (atState s₁.mem s₁.ctx fr₁.fn lArm gArm.body.size ρ₂Arm rest₂) ∧
                                                            edgeCharged.toNat ≤ cArm ∧
                                                            (∀ y ey, tgtEnvArm.get? y = some ey → ∃ v, ρ₂Arm[y]? = some v ∧ ey.eval ρ_sym s₁.ctx snaps = some v) := by
                                                        intro lArm edgeCharged tgtEnvArm c3 w3 a3 b3 t3 f3 hres
                                                        cases h1 : stepBrSplitTarget htop.G htop.bp.target false htop.st.tgtEnv e2 with
                                                        | none => rw [h1] at hres; cases hres
                                                        | some r1 =>
                                                            obtain ⟨l1, ch1, env1, t1'⟩ := r1
                                                            rw [h1] at hres
                                                            obtain ⟨g1, ρ1, hg1, hgt1, hst1, henv1, hch1⟩ := hstepOne hseg.tgtEnvEval hstArm h1
                                                            cases t1' with
                                                            | jump e3 =>
                                                                have hstJ : step q (atState s₁.mem s₁.ctx fr₁.fn l1 g1.body.size ρ1 rest₂) =
                                                                    takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn l1 g1.body.size ρ1 rest₂)
                                                                      { fn := fr₁.fn, label := l1, pos := g1.body.size, env := ρ1, dsts := [] } rest₂ ρ1 e3 := by
                                                                  simp [step, atState, htop.hG, hg1, hgt1]
                                                                obtain ⟨g2, ρ2, hg2, hgt2, hst2, henv2, hch2⟩ := hstepOne henv1 hstJ hres
                                                                have hstAll := hstar_seg'.trans (hst1.trans hst2)
                                                                refine ⟨g2, ρ2, _, hg2, hgt2, hstAll, ?_, henv2⟩
                                                                subst hch1; subst hch2
                                                                cases decide (e2.target ≤ htop.bp.target) <;> cases decide (e3.target ≤ l1) <;> simp <;> omega
                                                            | br c3' w3' a3' b3' t3' f3' =>
                                                                simp only [Option.some.injEq, Prod.mk.injEq, Term.br.injEq] at hres
                                                                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hres
                                                                refine ⟨g1, ρ1, _, hg1, hgt1, hstar_seg'.trans hst1, ?_, henv1⟩
                                                                subst hch1
                                                                cases decide (e2.target ≤ htop.bp.target) <;> simp
                                                            | ret _ => cases hres
                                                            | tail _ _ => cases hres
                                                            | brOvf _ _ _ _ _ _ => cases hres
                                                            | fail _ => cases hres
                                                            | trap => cases hres
                                                      dsimp only at hchkArm
                                                      split at hchkArm
                                                      · rename_i lArm edgeCharged tgtEnvArm c3 w3 a3 b3 t3 f3 hres
                                                        obtain ⟨gArm, ρ₂Arm, cArm, hgArm, hgt3, hst12, hcArm, htgtArm⟩ := hresolve hres
                                                        cases hea3 : evalTgtArg tgtEnvArm a3 with
                                                        | none => rw [hea3] at hchkArm; cases hchkArm
                                                        | some ea3 =>
                                                            cases heb3 : evalTgtArg tgtEnvArm b3 with
                                                            | none => rw [hea3, heb3] at hchkArm; cases hchkArm
                                                            | some eb3 =>
                                                                rw [hea3, heb3] at hchkArm; dsimp only at hchkArm
                                                                obtain ⟨va3, hva3, heva3⟩ := evalTgtArg_sound htgtArm hea3
                                                                obtain ⟨vb3, hvb3, hevb3⟩ := evalTgtArg_sound htgtArm heb3
                                                                have hstBr3 := step_br (p := q) (F := htop.G) (B := gArm)
                                                                  (fr := { fn := fr₁.fn, label := lArm, pos := gArm.body.size, env := ρ₂Arm, dsts := [] })
                                                                  (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG hgArm rfl hgt3 hva3 hvb3
                                                                have finishArmEdge : ∀ (eSrc eTgt : Edge) (fsFinal : List PFact),
                                                                    FactsHold ρ_sym s₁.ctx snaps fsFinal →
                                                                    takeEdge htop.F { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ } fr₁ rest₁ fr₁.env eSrc = .next s₁' b →
                                                                    step q (atState s₁.mem s₁.ctx fr₁.fn lArm gArm.body.size ρ₂Arm rest₂) =
                                                                      takeEdge htop.G (atState s₁.mem s₁.ctx fr₁.fn lArm gArm.body.size ρ₂Arm rest₂)
                                                                        { fn := fr₁.fn, label := lArm, pos := gArm.body.size, env := ρ₂Arm, dsts := [] } rest₂ ρ₂Arm eTgt →
                                                                    checkEdge htop.F htop.G htop.fplan htop.st.srcEnv htop.st.srcDef tgtEnvArm fsFinal
                                                                      htop.st.smem1 htop.st.memEq0 lArm
                                                                      (decide (eSrc.target ≤ fr₁.label) && !edgeCharged)
                                                                      eSrc eTgt maxEdgeHops = true →
                                                                    (∃ c₂ s₂', Sem.Star (semStep q) s₂ c₂ s₂' ∧ b.toNat ≤ c₂ ∧ StackRel p q plan s₁' s₂') ∨
                                                                    Sem.Fails (semStep q) s₂ := by
                                                                  intro eSrc eTgt fsFinal hfsFinal hs1e hst3 hck3
                                                                  unfold takeEdge at hs1e
                                                                  cases hev1 : evalArgs fr₁.env eSrc.args with
                                                                  | none => rw [hev1] at hs1e; cases hs1e
                                                                  | some vals1 =>
                                                                      cases hftgt : htop.F.blocks[eSrc.target]? with
                                                                      | none => rw [hev1, hftgt] at hs1e; cases hs1e
                                                                      | some fTgt =>
                                                                          cases hbp1 : bindParams fr₁.env fTgt.params vals1 with
                                                                          | none => rw [hev1, hftgt] at hs1e; dsimp only at hs1e; rw [hbp1] at hs1e; cases hs1e
                                                                          | some ρ1' =>
                                                                              rw [hev1, hftgt] at hs1e; dsimp only at hs1e; rw [hbp1] at hs1e; simp only [Step.next.injEq] at hs1e
                                                                              obtain ⟨rfl, rfl⟩ := hs1e
                                                                              rcases checkEdge_sound hp htop.hF htop.hG htop.hFP hseg.srcEnvEval hseg.srcDefOk
                                                                                  hsmem_seg hmemEq0_seg hftgt hev1 hbp1 hFreshFr1
                                                                                  maxEdgeHops tgtEnvArm fsFinal lArm gArm.body.size
                                                                                  (decide (eSrc.target ≤ fr₁.label) && !edgeCharged)
                                                                                  eTgt ρ₂Arm ρ₂Arm htgtArm hfsFinal hck3 hst3 with
                                                                                ⟨c3, ρ₂'', bp'', _, hst_edge, hc3, htop'⟩ | hfail
                                                                              · have hfr1' : { fr₁ with label := eSrc.target, pos := 0, env := ρ1' } =
                                                                                    { fn := fr₁.fn, label := eSrc.target, pos := 0, env := ρ1', dsts := [] } := by
                                                                                  cases fr₁; simp only [Frame.mk.injEq]; exact ⟨trivial, trivial, trivial, trivial, htop.dsts1⟩
                                                                                rw [hfr1']
                                                                                have hchg : (decide (eSrc.target ≤ fr₁.label)).toNat ≤ cArm + c3 := by
                                                                                  cases hce : edgeCharged <;> cases hcb : decide (eSrc.target ≤ fr₁.label) <;>
                                                                                    simp [hce, hcb] at hcArm hc3 ⊢ <;> omega
                                                                                exact .inl ⟨_, _, hst12.trans hst_edge, hchg, rfl, htop', hcallers⟩
                                                                              · right; exact fails_of_star_fails hst12 hfail
                                                                cases hrel3 : checkCondRelation fsArm c1 w1
                                                                    (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                                    (argToSym (srcLookup htop.st.srcEnv) b1).norm
                                                                    c3 w3 ea3 eb3 with
                                                                | none => rw [hrel3] at hchkArm; cases hchkArm
                                                                | some neg3 =>
                                                                    rw [hrel3] at hchkArm
                                                                    have hc3_eq := checkCondRelation_sound hfsArm hrel3 hea1 heb1 heva3 hevb3
                                                                    cases neg3 <;> simp only [Bool.and_eq_true] at hchkArm
                                                                    · cases hcond1 : c1.holds w1 va1 vb1 with
                                                                      | true =>
                                                                          rw [hcond1] at hstep1 hc3_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hc3_eq; rw [hc3_eq] at hstBr3
                                                                          exact finishArmEdge t1 t3 _ (addFact_holds (addFact_holds hfsArm hea1 heb1 hcond1) heva3 hevb3 hc3_eq) hstep1 hstBr3 hchkArm.1
                                                                      | false =>
                                                                          rw [hcond1] at hstep1 hc3_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hc3_eq; rw [hc3_eq] at hstBr3
                                                                          exact finishArmEdge f1 f3 _ (addFact_holds (addFact_holds hfsArm hea1 heb1 hcond1) heva3 hevb3 hc3_eq) hstep1 hstBr3 hchkArm.2
                                                                    · cases hcond1 : c1.holds w1 va1 vb1 with
                                                                      | true =>
                                                                          rw [hcond1] at hstep1 hc3_eq; simp only [↓reduceIte, Bool.not_true] at hc3_eq; rw [hc3_eq] at hstBr3
                                                                          exact finishArmEdge t1 f3 _ (addFact_holds (addFact_holds hfsArm hea1 heb1 hcond1) heva3 hevb3 hc3_eq) hstep1 hstBr3 hchkArm.1
                                                                      | false =>
                                                                          rw [hcond1] at hstep1 hc3_eq; simp only [↓reduceIte, Bool.not_false] at hc3_eq; rw [hc3_eq] at hstBr3
                                                                          exact finishArmEdge f1 t3 _ (addFact_holds (addFact_holds hfsArm hea1 heb1 hcond1) heva3 hevb3 hc3_eq) hstep1 hstBr3 hchkArm.2
                                                      · cases hchkArm
                                                    unfold checkBrSplitArm at hchkArm
                                                    cases hcf : condFromFactsEx fsArm c1 w1
                                                        (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                        (argToSym (srcLookup htop.st.srcEnv) b1).norm with
                                                    | some r =>
                                                        rw [hcf] at hchkArm
                                                        have hr := condFromFactsEx_sound hfsArm hcf hea1 heb1
                                                        cases r
                                                        · rcases Bool.or_eq_true_iff.mp hchkArm with hdir | hrel
                                                          · rw [hr] at hstep1
                                                            exact finishEdge f1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv fsArm
                                                              e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hfsArm hstep1 hstArm hdir
                                                          · exact finishRelay hrel
                                                        · rcases Bool.or_eq_true_iff.mp hchkArm with hdir | hrel
                                                          · rw [hr] at hstep1
                                                            exact finishEdge t1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv fsArm
                                                              e2 ρ₂' hFreshFr1 hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval hfsArm hstep1 hstArm hdir
                                                          · exact finishRelay hrel
                                                    | none =>
                                                        rw [hcf] at hchkArm
                                                        exact finishRelay hchkArm
                                                  cases hcond2 : c2.holds w2 va2 vb2 with
                                                  | true =>
                                                      rw [hcond2] at hst2
                                                      exact finishSplitArm (addFact htop.st.facts c2 w2 ea2 eb2 true) t2
                                                        (addFact_holds hseg.factsHold heva2 hevb2 hcond2) hst2 hArmT
                                                  | false =>
                                                      rw [hcond2] at hst2
                                                      exact finishSplitArm (addFact htop.st.facts c2 w2 ea2 eb2 false) f2
                                                        (addFact_holds hseg.factsHold heva2 hevb2 hcond2) hst2 hArmF
                                              | some neg =>
                                                  rw [hcrel] at hrest_chk
                                                  have hc2_eq := checkCondRelation_sound hseg.factsHold hcrel hea1 heb1 heva2 hevb2
                                                  cases neg <;> simp only [Bool.and_eq_true] at hrest_chk
                                                  · -- same polarity
                                                    cases hcond : c1.holds w1 va1 vb1 with
                                                    | true =>
                                                        rw [hcond] at hstep1 hc2_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hc2_eq; rw [hc2_eq] at hst2
                                                        exact finishEdge t1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                          (addFact (addFact htop.st.facts c1 w1 _ _ true) c2 w2 ea2 eb2 true) t2 ρ₂' hFreshFr1
                                                          hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                          (addFact_holds (addFact_holds hseg.factsHold hea1 heb1 hcond) heva2 hevb2 hc2_eq)
                                                          hstep1 hst2 hrest_chk.1
                                                    | false =>
                                                        rw [hcond] at hstep1 hc2_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hc2_eq; rw [hc2_eq] at hst2
                                                        exact finishEdge f1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                          (addFact (addFact htop.st.facts c1 w1 _ _ false) c2 w2 ea2 eb2 false) f2 ρ₂' hFreshFr1
                                                          hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                          (addFact_holds (addFact_holds hseg.factsHold hea1 heb1 hcond) heva2 hevb2 hc2_eq)
                                                          hstep1 hst2 hrest_chk.2
                                                  · -- negated polarity
                                                    cases hcond : c1.holds w1 va1 vb1 with
                                                    | true =>
                                                        rw [hcond] at hstep1 hc2_eq; simp only [↓reduceIte, Bool.not_true] at hc2_eq; rw [hc2_eq] at hst2
                                                        exact finishEdge t1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                          (addFact (addFact htop.st.facts c1 w1 _ _ true) c2 w2 ea2 eb2 false) f2 ρ₂' hFreshFr1
                                                          hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                          (addFact_holds (addFact_holds hseg.factsHold hea1 heb1 hcond) heva2 hevb2 hc2_eq)
                                                          hstep1 hst2 hrest_chk.1
                                                    | false =>
                                                        rw [hcond] at hstep1 hc2_eq; simp only [↓reduceIte, Bool.not_false] at hc2_eq; rw [hc2_eq] at hst2
                                                        exact finishEdge f1 fr₁.env htop.st.srcEnv htop.st.srcDef htop.st.tgtEnv
                                                          (addFact (addFact htop.st.facts c1 w1 _ _ false) c2 w2 ea2 eb2 true) t2 ρ₂' hFreshFr1
                                                          hseg.srcEnvEval hseg.srcDefOk hseg.tgtEnvEval
                                                          (addFact_holds (addFact_holds hseg.factsHold hea1 heb1 hcond) heva2 hevb2 hc2_eq)
                                                          hstep1 hst2 hrest_chk.2
                            · -- brOvf vs jump (folded overflow check)
                              rename_i o1 x1 a1 b1 ok1 ovf1 e2
                              simp only [ht1] at hstep1
                              cases hva1 : a1.eval fr₁.env with
                              | none => rw [hva1] at hstep1; cases hstep1
                              | some va1 =>
                                  cases hvb1 : b1.eval fr₁.env with
                                  | none => rw [hva1, hvb1] at hstep1; cases hstep1
                                  | some vb1 =>
                                      rw [hva1, hvb1] at hstep1
                                      have hea1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hva1)
                                      have heb1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hvb1)
                                      have hres1 := ovfToSym_eval (o := o1) hea1 heb1
                                      have hFreshOvf : ∀ u, funcRegBound htop.F ≤ u → (fr₁.env.insert x1 (o1.eval va1 vb1).1)[u]? = none := by
                                        intro u hu
                                        have hx1lt : x1 < funcRegBound htop.F := (funcRegBound_block_ge htop.hB₁).2.2 x1 (by simp [ht1, Term.defs])
                                        rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx1lt hu))]; exact hFreshFr1 u hu
                                      have hsrc' : ∀ x v, (fr₁.env.insert x1 (o1.eval va1 vb1).1)[x]? = some v →
                                          (srcLookup (htop.st.srcEnv.insert x1 (ovfToSym o1
                                            (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                            (argToSym (srcLookup htop.st.srcEnv) b1).norm)) x).eval ρ_sym s₁.ctx snaps = some v := by
                                        intro x v hx
                                        rw [env_insert_get] at hx
                                        unfold srcLookup Src.NatMap.getD
                                        rw [Src.NatMap.get?_insert]
                                        by_cases hxx : x = x1
                                        · subst hxx; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
                                          simp only [↓reduceIte, Option.getD_some]; exact hres1
                                        · have hx1x : x1 ≠ x := Ne.symm hxx
                                          simp only [hx1x, ↓reduceIte] at hx; simp only [hxx, ↓reduceIte]
                                          exact hseg.srcEnvEval x v hx
                                      have hdef' : ∀ x, (htop.st.srcDef.insert x1).contains x = true →
                                          (fr₁.env.insert x1 (o1.eval va1 vb1).1)[x]?.isSome = true := by
                                        intro x hx
                                        rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                                        rw [env_insert_get]
                                        rcases hx with rfl | hx
                                        · simp
                                        · split
                                          · rfl
                                          · exact hseg.srcDefOk x hx
                                      have hst2 := step_jump (p := q) (F := htop.G) (B := htop.B₂)
                                        (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                        (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                                      simp only [checkTerm] at hrest_chk
                                      cases hof : ovfFromFacts htop.st.facts o1
                                          (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                          (argToSym (srcLookup htop.st.srcEnv) b1).norm with
                                      | some r =>
                                          have hr := ovfFromFacts_sound hseg.factsHold hof hea1 heb1
                                          dsimp only at hstep1; rw [hr] at hstep1
                                          cases r <;> rw [hof] at hrest_chk
                                          · exact finishEdge ok1 _ _ _ htop.st.tgtEnv htop.st.facts e2 ρ₂' hFreshOvf
                                              hsrc' hdef' hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                          · exact finishEdge ovf1 _ _ _ htop.st.tgtEnv htop.st.facts e2 ρ₂' hFreshOvf
                                              hsrc' hdef' hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                      | none =>
                                          rw [hof] at hrest_chk
                                          by_cases hoo : (ok1 == ovf1) = true
                                          · have hoo' : ok1 = ovf1 := by simpa using hoo
                                            simp only [hoo, ↓reduceIte] at hrest_chk
                                            dsimp only at hstep1; rw [← hoo', ite_self] at hstep1
                                            exact finishEdge ok1 _ _ _ htop.st.tgtEnv htop.st.facts e2 ρ₂' hFreshOvf
                                              hsrc' hdef' hseg.tgtEnvEval hseg.factsHold hstep1 hst2 hrest_chk
                                          · simp [hoo] at hrest_chk
                            · -- brOvf vs brOvf
                              rename_i o1 x1 a1 b1 ok1 ovf1 o2 x2 a2 b2 ok2 ovf2
                              simp only [ht1] at hstep1
                              cases hva1 : a1.eval fr₁.env with
                              | none => rw [hva1] at hstep1; cases hstep1
                              | some va1 =>
                                  cases hvb1 : b1.eval fr₁.env with
                                  | none => rw [hva1, hvb1] at hstep1; cases hstep1
                                  | some vb1 =>
                                      rw [hva1, hvb1] at hstep1; dsimp only at hstep1
                                      simp only [checkTerm] at hrest_chk
                                      cases hea2 : evalTgtArg htop.st.tgtEnv a2 with
                                      | none => rw [hea2] at hrest_chk; cases hrest_chk
                                      | some ea2 =>
                                          cases heb2 : evalTgtArg htop.st.tgtEnv b2 with
                                          | none => rw [hea2, heb2] at hrest_chk; cases hrest_chk
                                          | some eb2 =>
                                              rw [hea2, heb2] at hrest_chk; dsimp only at hrest_chk
                                              simp only [Bool.and_eq_true] at hrest_chk
                                              obtain ⟨hovf_eq, hok_chk, hovf_chk⟩ := hrest_chk
                                              obtain ⟨va2, hva2, heva2⟩ := evalTgtArg_sound hseg.tgtEnvEval hea2
                                              obtain ⟨vb2, hvb2, hevb2⟩ := evalTgtArg_sound hseg.tgtEnvEval heb2
                                              have hea1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hva1)
                                              have heb1 := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hvb1)
                                              obtain ⟨rfl, hcarry_eq⟩ := checkOvfCondEquiv_sound hseg.factsHold hovf_eq hea1 heb1 heva2 hevb2
                                              have hres1 := ovfToSym_eval (o := o1) hea1 heb1
                                              have hres2 := ovfToSym_eval (o := o1) (SymExpr.norm_sound heva2) (SymExpr.norm_sound hevb2)
                                              have hFreshOvf : ∀ u, funcRegBound htop.F ≤ u → (fr₁.env.insert x1 (o1.eval va1 vb1).1)[u]? = none := by
                                                intro u hu
                                                have hx1lt : x1 < funcRegBound htop.F := (funcRegBound_block_ge htop.hB₁).2.2 x1 (by simp [ht1, Term.defs])
                                                rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hx1lt hu))]; exact hFreshFr1 u hu
                                              have hsrc' : ∀ x v, (fr₁.env.insert x1 (o1.eval va1 vb1).1)[x]? = some v →
                                                  (srcLookup (htop.st.srcEnv.insert x1 (ovfToSym o1
                                                    (argToSym (srcLookup htop.st.srcEnv) a1).norm
                                                    (argToSym (srcLookup htop.st.srcEnv) b1).norm)) x).eval ρ_sym s₁.ctx snaps = some v := by
                                                intro x v hx
                                                rw [env_insert_get] at hx; unfold srcLookup Src.NatMap.getD; rw [Src.NatMap.get?_insert]
                                                by_cases hxx : x = x1
                                                · subst hxx; simp only [↓reduceIte, Option.some.injEq] at hx; subst hx
                                                  simp only [↓reduceIte, Option.getD_some]; exact hres1
                                                · have hx1x : x1 ≠ x := Ne.symm hxx
                                                  simp only [hx1x, ↓reduceIte] at hx; simp only [hxx, ↓reduceIte]
                                                  exact hseg.srcEnvEval x v hx
                                              have hdef' : ∀ x, (htop.st.srcDef.insert x1).contains x = true →
                                                  (fr₁.env.insert x1 (o1.eval va1 vb1).1)[x]?.isSome = true := by
                                                intro x hx
                                                rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                                                rw [env_insert_get]
                                                rcases hx with rfl | hx
                                                · simp
                                                · split
                                                  · rfl
                                                  · exact hseg.srcDefOk x hx
                                              have htgt' : ∀ y ey, (htop.st.tgtEnv.insert x2 (ovfToSym o1 ea2.norm eb2.norm)).get? y = some ey →
                                                  ∃ v, (ρ₂'.insert x2 (o1.eval va2 vb2).1)[y]? = some v ∧ ey.eval ρ_sym s₁.ctx snaps = some v := by
                                                intro y ey hy
                                                rw [Src.NatMap.get?_insert] at hy; rw [env_insert_get]
                                                by_cases hyx : y = x2
                                                · subst hyx; simp only [↓reduceIte, Option.some.injEq] at hy; subst hy
                                                  exact ⟨_, by simp, hres2⟩
                                                · simp only [hyx, ↓reduceIte] at hy
                                                  have hx2y : x2 ≠ y := Ne.symm hyx
                                                  simp only [hx2y, ↓reduceIte]; exact hseg.tgtEnvEval y ey hy
                                              have hst2 := step_brOvf (p := q) (F := htop.G) (B := htop.B₂)
                                                (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                                (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2 hva2 hvb2
                                              rw [← hcarry_eq] at hst2
                                              cases hcarry : (o1.eval va1 vb1).2 with
                                              | false =>
                                                  rw [hcarry] at hstep1 hst2
                                                  have hokF := addOvfOkFacts_holds hseg.factsHold hea1 heb1 hcarry
                                                  exact finishEdge ok1 _ _ _ _ _ ok2 _ hFreshOvf
                                                    hsrc' hdef' htgt' hokF hstep1 hst2 hok_chk
                                              | true =>
                                                  rw [hcarry] at hstep1 hst2
                                                  exact finishEdge ovf1 _ _ _ _ htop.st.facts ovf2 _ hFreshOvf
                                                    hsrc' hdef' htgt' hseg.factsHold hstep1 hst2 hovf_chk
                            · -- ret vs ret (returning to a caller frame)
                              rename_i as1 as2
                              simp only [ht1] at hstep1
                              simp only [checkTerm] at hrest_chk
                              cases hev1 : evalArgs fr₁.env as1 with
                              | none => rw [hev1] at hstep1; cases hstep1
                              | some vals =>
                                  rw [hev1] at hstep1; dsimp only at hstep1
                                  cases rest₁ with
                                  | nil => cases hstep1
                                  | cons caller₁ rest₁' =>
                                      cases hcallers with
                                      | cons hcal hcallers' =>
                                          rename_i caller₂ rest₂'
                                          dsimp only at hstep1
                                          cases hbp1 : bindParams caller₁.env caller₁.dsts vals with
                                          | none => rw [hbp1] at hstep1; cases hstep1
                                          | some ρc₁ =>
                                              rw [hbp1] at hstep1
                                              simp only [Step.next.injEq] at hstep1
                                              obtain ⟨rfl, rfl⟩ := hstep1
                                              have hev2 := checkArgsEquiv_sound hseg hrest_chk hev1
                                              obtain ⟨ρc₂, hbp2, htop_res⟩ := resumeCaller_rel (mem := s₁.mem) hcal
                                                (hret fr₁ caller₁ rest₁' vals hs1
                                                  ⟨htop.F, htop.B₁, as1, htop.hF, htop.hB₁, by omega, ht1, hev1⟩) hbp1
                                              have hst_ret := step_ret_caller (p := q) (F := htop.G) (B := htop.B₂)
                                                (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                                (caller := caller₂) (rest' := rest₂') (mem := s₁.mem) (ctx := s₁.ctx)
                                                htop.hG htop.hB₂ rfl ht2 hev2 hbp2
                                              have hstar_all := hstar_seg'.trans (star_of_step hst_ret)
                                              exact .inl ⟨0 + 0, _, hstar_all, Nat.le_refl _, rfl, htop_res, hcallers'⟩
                            · -- self tail vs jump into an image of the entry block
                              rename_i g1 as1 e2
                              simp only [ht1] at hstep1
                              simp only [checkTerm, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hrest_chk
                              obtain ⟨hg_eq, hchk⟩ := hrest_chk
                              subst hg_eq
                              unfold checkTailSelf at hchk
                              cases hev1 : evalArgs fr₁.env as1 with
                              | none => rw [hev1] at hstep1; cases hstep1
                              | some vals =>
                                  rw [hev1] at hstep1
                                  simp only [Option.bind_eq_bind, Option.bind_some] at hstep1
                                  cases hent1 : enter p fr₁.fn vals with
                                  | none => rw [hent1] at hstep1; cases hstep1
                                  | some callee₁ =>
                                      rw [hent1] at hstep1
                                      simp only [Step.next.injEq] at hstep1
                                      obtain ⟨rfl, rfl⟩ := hstep1
                                      simp only [enter, htop.hF, Option.bind_eq_bind, Option.bind_some,
                                        Option.bind_eq_some_iff, Option.some.injEq] at hent1
                                      obtain ⟨ρ₁', hbp₁, rfl⟩ := hent1
                                      cases hfp_eq : htop.fplan.findPlan 0 e2.target with
                                      | none => rw [hfp_eq] at hchk; cases hchk
                                      | some bp =>
                                          rw [hfp_eq] at hchk
                                          dsimp only at hchk
                                          obtain ⟨hbp_has, hsame'⟩ := FuncPlan.findPlan_spec hfp_eq
                                          cases hgTgt : htop.G.blocks[bp.target]? with
                                          | none => rw [hgTgt] at hchk; cases hchk
                                          | some gTgt =>
                                              cases htargs : evalTgtArgs htop.st.tgtEnv e2.args with
                                              | none => rw [hgTgt, htargs] at hchk; cases hchk
                                              | some tArgs =>
                                                  rw [hgTgt, htargs] at hchk
                                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
                                                  obtain ⟨⟨hchg, hlenG⟩, hent⟩ := hchk
                                                  obtain ⟨vals₂, hevals₂, hfa₂⟩ := evalTgtArgs_sound hseg.tgtEnvEval htargs
                                                  have hlen_e : e2.args.length = vals₂.length :=
                                                    (evalTgtArgs_length htargs).trans hfa₂.length_eq
                                                  obtain ⟨ρ₂'', hbp₂⟩ := bindParams_exists (ρ := ρ₂') (ps := gTgt.params)
                                                    (vs := vals₂) (by rw [← hlenG, hlen_e])
                                                  have hst2 := step_jump (p := q) (F := htop.G) (B := htop.B₂)
                                                    (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                                    (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                                                  have hstep2 : step q (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂) =
                                                      .next (atState s₁.mem s₁.ctx fr₁.fn bp.target 0 ρ₂'' rest₂) true := by
                                                    refine hst2.trans ?_
                                                    rw [← hsame'] at hchg
                                                    unfold takeEdge
                                                    dsimp only
                                                    rw [hevals₂, ← hsame', hgTgt]; dsimp only; rw [hbp₂, decide_eq_true hchg]
                                                  have hfa₁ := evalArgs_argToSym hseg.srcEnvEval hev1
                                                  obtain ⟨hsrc1, hdef1⟩ := bindParams_src_inv (m := .leaf) (s := .leaf) hbp₁ hfa₁
                                                    (fun _ _ hx => by rw [env_empty] at hx; cases hx)
                                                    (fun _ hx => by cases hx)
                                                  have htgt1 := bindParams_tgt_inv hbp₂ hfa₂ hseg.tgtEnvEval
                                                  have hinv := checkEntails_sound hsrc1 hdef1 htgt1 hseg.factsHold
                                                    hsmem_seg hmemEq0_seg hent
                                                  have hFresh0 : ∀ u, funcRegBound htop.F ≤ u → ρ₁'[u]? = none :=
                                                    bindParams_keys_lt (fun _ _ => env_empty _) (fun _ hp => funcRegBound_param hp) hbp₁
                                                  have htop' := topFrameRel_atBlock (mem := s₁.mem) hp htop.hF htop.hG htop.hFP
                                                    hbp_has hFresh0 hinv
                                                  exact .inl ⟨0 + 1, _, hstar_seg'.trans (star_of_step hstep2), Nat.le_refl _,
                                                    rfl, htop', hcallers⟩
                            · -- tail vs tail
                              rename_i g1 as1 g2 as2
                              simp only [ht1] at hstep1
                              simp only [checkTerm, Bool.and_eq_true, beq_iff_eq] at hrest_chk
                              obtain ⟨hg_eq, hargs_chk⟩ := hrest_chk
                              cases hev1 : evalArgs fr₁.env as1 with
                              | none => rw [hev1] at hstep1; cases hstep1
                              | some vals =>
                                  rw [hev1] at hstep1
                                  simp only [Option.bind_eq_bind, Option.bind_some] at hstep1
                                  cases hent1 : enter p g1 vals with
                                  | none => rw [hent1] at hstep1; cases hstep1
                                  | some callee₁ =>
                                      rw [hent1] at hstep1
                                      simp only [Step.next.injEq] at hstep1
                                      obtain ⟨rfl, rfl⟩ := hstep1
                                      have hev2 := checkArgsEquiv_sound hseg hargs_chk hev1
                                      obtain ⟨callee₂, hent2, htop_callee⟩ := enter_rel hp (mem := s₁.mem) (ctx := s₁.ctx) hent1
                                      have hst_tail := step_tail (p := q) (F := htop.G) (B := htop.B₂)
                                        (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                        (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx)
                                        htop.hG htop.hB₂ rfl ht2 hev2 (by rw [← hg_eq]; exact hent2)
                                      exact .inl ⟨0 + 1, _, hstar_seg'.trans (star_of_step hst_tail), Nat.le_refl _,
                                        rfl, htop_callee, hcallers⟩
                            · -- fail vs fail (not a `.next` step!)
                              simp [ht1] at hstep1
                            · -- trap vs trap (not a `.next` step!)
                              simp [ht1] at hstep1

private theorem stackRel_final {p q : Program} {plan : ProgPlan}
    {s₁ s₂ : State}
    {r : Sem.Result (List Word × X86.Memory)} (hrel : StackRel p q plan s₁ s₂)
    (hfin : Sem.Final (semStep p s₁) r) (hne_stuck : r ≠ .stuck) :
    (∃ c s₂' r₂, Sem.Star (semStep q) s₂ c s₂' ∧ Sem.Final (semStep q s₂') r₂ ∧
      Sem.Result.Refines Eq r r₂) ∨ Sem.Fails (semStep q) s₂ := by
    obtain ⟨hctx, hstack⟩ := hrel
    cases hs1 : s₁.stack with
    | nil => rw [hs1] at hstack; cases hstack
    | cons fr₁ rest₁ =>
        cases hs2 : s₂.stack with
        | nil => rw [hs1, hs2] at hstack; cases hstack
        | cons fr₂ rest₂ =>
            rw [hs1, hs2] at hstack
            obtain ⟨htopRel, hcallers⟩ := hstack
            have hs1_eq : s₁ = { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ } := by
              cases s₁; cases hs1; rfl
            have hs2_eq : s₂ = { mem := s₂.mem, ctx := s₁.ctx, stack := fr₂ :: rest₂ } := by
              cases s₂; cases hs2; cases hctx; rfl
            rcases htopRel with ⟨⟨htop⟩⟩ | ⟨hmemEq, hfrEq, hfnSame⟩
            rotate_left
            · -- Identical unchanged function final step
              have hst1 : semStep p s₁ = (step p { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ }).toSem := by
                rw [← hs1_eq]; rfl
              have hs2_eq' : s₂ = { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₂ } := by
                rw [hs2_eq, ← hmemEq, ← hfrEq]
              unfold step at hst1; dsimp only at hst1
              cases hF : p.funcs[fr₁.fn]? with
              | none => rw [hF] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
              | some F =>
                  have hG : q.funcs[fr₁.fn]? = some F := hfnSame.symm.trans hF
                  rw [hF] at hst1; dsimp only at hst1
                  cases hB : F.blocks[fr₁.label]? with
                  | none => rw [hB] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                  | some B =>
                      rw [hB] at hst1; dsimp only at hst1
                      by_cases hlt : fr₁.pos < B.body.size
                      · simp only [hlt, ↓reduceDIte] at hst1
                        cases hst : B.body[fr₁.pos] with
                        | assign _ _ | limb _ _ _ | store _ _ _ =>
                            rw [hst] at hst1; dsimp only at hst1; rw [← hst] at hst1
                            cases hex : (B.body[fr₁.pos]).exec fr₁.env s₁.mem s₁.ctx with
                            | some _ => rw [hex] at hst1; rw [hst1] at hfin; cases hfin
                            | none => rw [hex] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                        | call _ g as =>
                            rw [hst] at hst1; dsimp only at hst1
                            cases hbind : (evalArgs fr₁.env as >>= enter p g) with
                            | some _ => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin
                            | none => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                      · simp only [hlt, ↓reduceDIte] at hst1
                        have hst2 : semStep q s₂ = IxCC.Lir.Step.toSem _ :=
                          congrArg IxCC.Lir.Step.toSem ((congrArg (step q) hs2_eq').trans
                            (step_at_term' (p := q) (F := F) (B := B) (mem := s₁.mem) (ctx := s₁.ctx)
                              (fr := fr₁) (rest := rest₂) hG hB hlt))
                        cases ht : B.term with
                        | ret args =>
                            rw [ht] at hst1 hst2; dsimp only at hst1 hst2
                            cases hev : evalArgs fr₁.env args with
                            | none => rw [hev] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                            | some vs =>
                                rw [hev] at hst1 hst2; dsimp only at hst1 hst2
                                cases rest₁ with
                                | cons c₁ r₁ =>
                                    dsimp only at hst1
                                    cases hbp : bindParams c₁.env c₁.dsts vs with
                                    | some _ => rw [hbp] at hst1; rw [hst1] at hfin; cases hfin
                                    | none => rw [hbp] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                                | nil =>
                                    cases hcallers
                                    rw [hst1] at hfin; cases hfin
                                    exact .inl ⟨0, s₂, .ok (vs, s₁.mem), .refl _, by rw [hst2]; exact .done, .ok rfl⟩
                        | fail res =>
                            rw [ht] at hst1 hst2; rw [hst1] at hfin; cases hfin
                            exact .inl ⟨0, s₂, .resource res, .refl _, by rw [hst2]; exact .fail, .resource res⟩
                        | trap =>
                            rw [ht] at hst1 hst2; rw [hst1] at hfin; cases hfin
                            exact .inl ⟨0, s₂, .trap, .refl _, by rw [hst2]; exact .trap, .trap⟩
                        | jump e =>
                            rw [ht] at hst1; dsimp only at hst1; rw [hst1] at hfin
                            exact absurd hfin (fun h => takeEdge_not_nonstuck h hne_stuck)
                        | br _ _ a b' _ _ =>
                            rw [ht] at hst1; dsimp only at hst1
                            cases ha : a.eval fr₁.env with
                            | none => rw [ha] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                            | some _ =>
                                cases hb : b'.eval fr₁.env with
                                | none => rw [ha, hb] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                                | some _ =>
                                    rw [ha, hb] at hst1; dsimp only at hst1; rw [hst1] at hfin
                                    exact absurd hfin (fun h => takeEdge_not_nonstuck h hne_stuck)
                        | brOvf _ _ a b' _ _ =>
                            rw [ht] at hst1; dsimp only at hst1
                            cases ha : a.eval fr₁.env with
                            | none => rw [ha] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                            | some _ =>
                                cases hb : b'.eval fr₁.env with
                                | none => rw [ha, hb] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
                                | some _ =>
                                    rw [ha, hb] at hst1; dsimp only at hst1; rw [hst1] at hfin
                                    exact absurd hfin (fun h => takeEdge_not_nonstuck h hne_stuck)
                        | tail g as =>
                            rw [ht] at hst1; dsimp only at hst1
                            cases hbind : (evalArgs fr₁.env as >>= enter p g) with
                            | some _ => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin
                            | none => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
            -- Planned function (`htop : TopFrameData`): a non-stuck final step CANNOT happen while `fr₁.pos < B₁.body.size`!
            have hrem_nil : htop.rem₁ = [] := by
              cases hrem : htop.rem₁ with
              | nil => rfl
              | cons s rem₁' =>
                  have hpos_lt : fr₁.pos < htop.B₁.body.size := by
                    have := congrArg List.length htop.hBody₁
                    simp only [Array.length_toList, List.length_append, hrem, List.length_cons] at this
                    have := htop.hPos₁; omega
                  have hget : htop.B₁.body[fr₁.pos] = s := by
                    have hopt : htop.B₁.body.toList[fr₁.pos]? = some s := by
                      rw [htop.hBody₁, hrem, htop.hPos₁]; simp [List.append_assoc]
                    simp only [Array.getElem?_toList, Array.getElem?_eq_some_iff] at hopt; exact hopt.2
                  have hnc_s : s.isCall = false := htop.hNoCall₁ s (by simp [hrem])
                  have hst1 : semStep p s₁ = (step p { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ }).toSem := by
                    rw [← hs1_eq]; rfl
                  unfold step at hst1
                  simp only [htop.hF, htop.hB₁, hpos_lt, ↓reduceDIte, hget] at hst1
                  cases hsc : s with
                  | call _ _ _ => rw [hsc] at hnc_s; cases hnc_s
                  | assign _ _ | limb _ _ _ | store _ _ _ =>
                      rw [hsc] at hst1; dsimp only at hst1; rw [← hsc] at hst1
                      cases hex : s.exec fr₁.env s₁.mem s₁.ctx with
                      | some res => rw [hex] at hst1; rw [hst1] at hfin; cases hfin
                      | none => rw [hex] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
            have hcalls_nil : htop.calls₁ = [] := by
              cases hcalls1 : htop.calls₁ with
              | nil => rfl
              | cons c₁ restCalls1 =>
                  have hpos_lt : fr₁.pos < htop.B₁.body.size := by
                    have := congrArg List.length htop.hBody₁
                    simp only [Array.length_toList, List.length_append, hrem_nil, List.append_nil,
                      hcalls1, callsTail, List.length_cons] at this
                    have := htop.hPos₁; omega
                  have hget : htop.B₁.body[fr₁.pos] = .call c₁.rs c₁.fn c₁.args := by
                    have hopt : htop.B₁.body.toList[fr₁.pos]? = some (.call c₁.rs c₁.fn c₁.args) := by
                      rw [htop.hBody₁, hrem_nil, List.append_nil, hcalls1, callsTail, htop.hPos₁]
                      simp [List.append_assoc]
                    simp only [Array.getElem?_toList, Array.getElem?_eq_some_iff] at hopt; exact hopt.2
                  have hst1 : semStep p s₁ = (step p { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ }).toSem := by
                    rw [← hs1_eq]; rfl
                  unfold step at hst1
                  simp only [htop.hF, htop.hB₁, hpos_lt, ↓reduceDIte, hget] at hst1
                  cases hbind : (evalArgs fr₁.env c₁.args >>= enter p c₁.fn) with
                  | some _ => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin
                  | none => rw [hbind] at hst1; rw [hst1] at hfin; cases hfin; exact absurd rfl hne_stuck
            -- Sync `fr₂` to terminator in 0 charges!
            obtain ⟨_, ρ₂', snaps, hstar_seg, hseg⟩ := checkSeg_sync (rest₂ := rest₂) htop hrem_nil
            have hrest_chk := htop.hCheckRest
            rw [hcalls_nil] at hrest_chk
            cases hcalls2 : htop.calls₂ with
            | cons _ _ => rw [hcalls2] at hrest_chk; cases hrest_chk
            | nil =>
                cases hinvs : htop.afterInvs with
                | cons _ _ => rw [hcalls2, hinvs] at hrest_chk; cases hrest_chk
                | nil =>
                    rw [hcalls2, hinvs] at hrest_chk
                    simp only [checkCallsAndTerm] at hrest_chk
                    have hpos1_eq : fr₁.pos = htop.B₁.body.size := by
                      have := congrArg List.length htop.hBody₁
                      simp only [Array.length_toList, List.length_append, hrem_nil, List.append_nil,
                        hcalls_nil, callsTail] at this
                      rw [htop.hPos₁, this]
                    have hpos2_eq : htop.pre₂.length + htop.seg₂.length = htop.B₂.body.size := by
                      have := congrArg List.length htop.hBody₂
                      simp only [Array.length_toList, List.length_append, hcalls2, callsTail,
                        List.length_nil, Nat.add_zero] at this
                      exact this.symm
                    rw [hpos2_eq] at hstar_seg
                    have hstar_seg' : Sem.Star (semStep q) s₂ 0
                        (atState s₁.mem s₁.ctx fr₁.fn htop.bp.target htop.B₂.body.size ρ₂' rest₂) :=
                      star_congr_left hs2_eq hstar_seg
                    -- Decode `hfin` at terminator
                    have hst_term := step_term (p := p) (F := htop.F) (B := htop.B₁) (fr := fr₁) (rest := rest₁)
                      (mem := s₁.mem) (ctx := s₁.ctx) htop.hF htop.hB₁ hpos1_eq
                    have hst1_sem : semStep p s₁ = (step p { mem := s₁.mem, ctx := s₁.ctx, stack := fr₁ :: rest₁ }).toSem := by
                      rw [← hs1_eq]; rfl
                    rw [hst_term] at hst1_sem
                    cases ht1 : htop.B₁.term with
                    | ret as1 =>
                        rw [ht1] at hst1_sem hrest_chk; dsimp only at hst1_sem
                        cases ht2 : htop.B₂.term <;> rw [ht2] at hrest_chk <;> try cases hrest_chk
                        rename_i as2
                        simp only [checkTerm] at hrest_chk
                        cases hev1 : evalArgs fr₁.env as1 with
                        | none => rw [hev1] at hst1_sem; rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        | some vals =>
                            rw [hev1] at hst1_sem; dsimp only at hst1_sem
                            cases rest₁ with
                            | cons caller₁ rest₁' =>
                                dsimp only at hst1_sem
                                cases hbp1 : bindParams caller₁.env caller₁.dsts vals with
                                | some _ => rw [hbp1] at hst1_sem; rw [hst1_sem] at hfin; cases hfin
                                | none => rw [hbp1] at hst1_sem; rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                            | nil =>
                                cases hcallers
                                rw [hst1_sem] at hfin
                                cases hfin
                                have hev2 := checkArgsEquiv_sound hseg hrest_chk hev1
                                have hdone2 := step_ret_done (p := q) (F := htop.G) (B := htop.B₂)
                                  (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                                  (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2 hev2
                                exact .inl ⟨0, _, .ok (vals, s₁.mem), hstar_seg',
                                  by rw [semStep_done.2 hdone2]; exact .done, .ok rfl⟩
                    | fail res1 =>
                        rw [ht1] at hst1_sem hrest_chk; dsimp only at hst1_sem
                        cases ht2 : htop.B₂.term <;> rw [ht2] at hrest_chk <;> try cases hrest_chk
                        rename_i res2
                        simp only [checkTerm, beq_iff_eq] at hrest_chk; subst hrest_chk
                        rw [hst1_sem] at hfin; cases hfin
                        have hfl2 := step_fail (p := q) (F := htop.G) (B := htop.B₂)
                          (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                          (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                        exact .inl ⟨0, _, .resource res1, hstar_seg',
                          by rw [semStep_fail.2 hfl2]; exact .fail, .resource res1⟩
                    | trap =>
                        rw [ht1] at hst1_sem hrest_chk; dsimp only at hst1_sem
                        cases ht2 : htop.B₂.term <;> rw [ht2] at hrest_chk <;> try cases hrest_chk
                        rw [hst1_sem] at hfin; cases hfin
                        have htr2 := step_trap (p := q) (F := htop.G) (B := htop.B₂)
                          (fr := { fn := fr₁.fn, label := htop.bp.target, pos := htop.B₂.body.size, env := ρ₂', dsts := [] })
                          (rest := rest₂) (mem := s₁.mem) (ctx := s₁.ctx) htop.hG htop.hB₂ rfl ht2
                        exact .inl ⟨0, _, .trap, hstar_seg',
                          by rw [semStep_trap.2 htr2]; exact .trap, .trap⟩
                    | jump e1 =>
                        rw [ht1] at hst1_sem; dsimp only at hst1_sem
                        rw [hst1_sem] at hfin
                        exact False.elim (takeEdge_not_nonstuck hfin hne_stuck)
                    | br c1 w1 a1 b1 t1 f1 =>
                        rw [ht1] at hst1_sem; dsimp only at hst1_sem
                        cases ha1 : a1.eval fr₁.env <;> cases hb1 : b1.eval fr₁.env <;>
                          rw [ha1, hb1] at hst1_sem <;> dsimp only at hst1_sem
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; exact False.elim (takeEdge_not_nonstuck hfin hne_stuck)
                    | brOvf o1 x1 a1 b1 ok1 ovf1 =>
                        rw [ht1] at hst1_sem; dsimp only at hst1_sem
                        cases ha1 : a1.eval fr₁.env <;> cases hb1 : b1.eval fr₁.env <;>
                          rw [ha1, hb1] at hst1_sem <;> dsimp only at hst1_sem
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck
                        · rw [hst1_sem] at hfin; exact False.elim (takeEdge_not_nonstuck hfin hne_stuck)
                    | tail g1 as1 =>
                        rw [ht1] at hst1_sem; dsimp only at hst1_sem
                        cases hbind : (evalArgs fr₁.env as1 >>= enter p g1) with
                        | some _ => rw [hbind] at hst1_sem; rw [hst1_sem] at hfin; cases hfin
                        | none => rw [hbind] at hst1_sem; rw [hst1_sem] at hfin; cases hfin; exact absurd rfl hne_stuck

/-- **Forward diagram for `checkProgramWithPlan`**: every `next` step and non-stuck
`final` step of `p` is matched by `q` (or `q` fails with a resource error). -/
theorem checkProgramWithPlan_forward {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true) :
    Sem.Forward (semStep p) (semStep q) Eq (StateRel p q plan) where
  next := by
    intro s₁ s₁' s₂ b hrel hstep
    obtain ⟨hstk, hsum⟩ := hrel
    have hsum' := SummaryInv.preserved (checkProgramWithPlan_sums hp) hsum (semStep_next.1 hstep)
    rcases stackRel_next hp hstk (fun _ _ _ _ hs hr => hsum.retOk hs hr) hstep with
      ⟨c, s₂', hst, hc, hr⟩ | hf
    · exact .inl ⟨c, s₂', hst, hc, hr, hsum'⟩
    · exact .inr hf
  final := by
    intro s₁ s₂ r hrel hfin hne_stuck
    obtain ⟨hstk, _⟩ := hrel
    exact stackRel_final hstk hfin hne_stuck

/-! ## Public simulation & refinement theorems -/

/-- **Trusted validator clocked simulation (`Sem.Sim Eq id`)** for any accepted `plan`. -/
theorem checkProgramWithPlan_sim {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  cases hinit1 : State.initial p args mem ctx with
  | none =>
      refine ⟨fun k _ => ⟨0, by simp [eval, hinit1]; exact .stuck⟩,
        fun k hk => by simp [eval, hinit1] at hk⟩
  | some s₁ =>
      have hmain : q.main = p.main := by
        unfold checkProgramWithPlan at hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1.1.1.1
      simp only [State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hinit1
      obtain ⟨fr₁, hent₁, rfl⟩ := hinit1
      obtain ⟨fr₂, hent₂, htop⟩ := enter_rel hp (mem := mem) (ctx := ctx) hent₁
      have hinit2 : State.initial q args mem ctx = some { mem, ctx, stack := [fr₂] } := by
        simp [State.initial, hmain, hent₂]
      have hrel : StateRel p q plan { mem, ctx, stack := [fr₁] } { mem, ctx, stack := [fr₂] } :=
        ⟨⟨rfl, htop, .nil⟩, SummaryInv.single⟩
      exact (checkProgramWithPlan_forward hp).sim hrel
        (runs_eval (by simp [State.initial, hent₁]))
        (runs_eval hinit2)

/-- **Validator clocked simulation (`Lir.Opt.check_sim`)**: every program pair
accepted by `Lir.Opt.check` is simulated with exact value/memory equality and
identity clock map. -/
theorem check_sim {p q : Program} (h : check p q = true)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) :=
  checkProgramWithPlan_sim h args mem ctx

/-- **Validator behaviour refinement (`Lir.Opt.check_refines`)**: every program
pair accepted by `Lir.Opt.check` refines original `Lir.eval` behaviours
(termination with identical return words & memory, divergence, traps, and
resource failures). -/
theorem check_refines {p q : Program} (h : check p q = true)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Behaviour.Refines Eq
      (Sem.behaviour fun k => eval p k args mem ctx)
      (Sem.behaviour fun k => eval q k args mem ctx) :=
  (check_sim h args mem ctx).refines (eval_mono p args mem ctx) (eval_mono q args mem ctx)

/-! ## Interface preservation & single-function well-formedness lifting -/

/-- Whole-program interface preservation: identical `main`, function table size,
and per-function calling convention, parameter list, and result count. -/
def SameIface (p q : Program) : Prop :=
  q.main = p.main ∧
  q.funcs.size = p.funcs.size ∧
  ∀ (g : FunId) (F : Func), p.funcs[g]? = some F →
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results

theorem SameIface.refl (p : Program) : SameIface p p :=
  ⟨rfl, rfl, fun _ F hF => ⟨F, hF, rfl, rfl, rfl⟩⟩

theorem SameIface.trans {p q r : Program} (h1 : SameIface p q) (h2 : SameIface q r) :
    SameIface p r :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun g F hF => by
    obtain ⟨G, hG, hc1, hp1, hr1⟩ := h1.2.2 g F hF
    obtain ⟨H, hH, hc2, hp2, hr2⟩ := h2.2.2 g G hG
    exact ⟨H, hH, hc2.trans hc1, hp2.trans hp1, hr2.trans hr1⟩⟩

/-- Interface preservation where at most function `fi` changed. -/
def SameIfaceAt (p q : Program) (fi : FunId) : Prop :=
  SameIface p q ∧ ∀ fj, fj ≠ fi → q.funcs[fj]? = p.funcs[fj]?

theorem SameIfaceAt.refl (p : Program) (fi : FunId) : SameIfaceAt p p fi :=
  ⟨SameIface.refl p, fun _ _ => rfl⟩

theorem SameIfaceAt.trans {p q r : Program} {fi : FunId}
    (h1 : SameIfaceAt p q fi) (h2 : SameIfaceAt q r fi) : SameIfaceAt p r fi :=
  ⟨h1.1.trans h2.1, fun fj hne => (h2.2 fj hne).trans (h1.2 fj hne)⟩

theorem sameIface_of_set {p : Program} {fi : FunId} {F F' : Func}
    (hF : p.funcs[fi]? = some F)
    (hc : F'.conv = F.conv) (hp : F'.params = F.params) (hr : F'.results = F.results) :
    SameIface p { p with funcs := p.funcs.set! fi F' } := by
  have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  refine ⟨rfl, by simp [Array.set!_eq_setIfInBounds], fun g G hG => ?_⟩
  by_cases hgf : g = fi
  · subst hgf
    rw [hF] at hG; cases hG
    refine ⟨F', ?_, hc, hp, hr⟩
    simp [Array.set!_eq_setIfInBounds, hlt]
  · refine ⟨G, ?_, rfl, rfl, rfl⟩
    simp [Array.set!_eq_setIfInBounds, Ne.symm hgf, hG]

private theorem sameIfaceAt_of_set {p : Program} {fi : FunId} {F F' : Func}
    (hF : p.funcs[fi]? = some F)
    (hc : F'.conv = F.conv) (hp : F'.params = F.params) (hr : F'.results = F.results) :
    SameIfaceAt p { p with funcs := p.funcs.set! fi F' } fi :=
  ⟨sameIface_of_set hF hc hp hr, fun fj hne => by
    simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩

private theorem sameIface_of_checkProgramWithPlan {p q : Program} {plan : ProgPlan}
    (h : checkProgramWithPlan p q plan = true) : SameIface p q := by
  unfold checkProgramWithPlan at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hmain, hszq⟩, hszp⟩, _⟩, hall⟩ := h
  refine ⟨hmain, hszq, fun g F hF => ?_⟩
  have hlt : g < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  have hltq : g < q.funcs.size := by rw [hszq]; exact hlt
  have hltp : g < plan.funcs.size := by rw [hszp]; exact hlt
  have hg := hall g (List.mem_range.2 hlt)
  rw [hF, Array.getElem?_eq_getElem hltq, Array.getElem?_eq_getElem hltp] at hg
  cases hpf : plan.funcs[g] with
  | none =>
      rw [hpf] at hg
      simp only [beq_iff_eq] at hg
      exact ⟨q.funcs[g], Array.getElem?_eq_getElem hltq, by rw [← hg], by rw [← hg], by rw [← hg]⟩
  | some fplan =>
      rw [hpf] at hg
      unfold checkFuncWithPlan at hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨q.funcs[g], Array.getElem?_eq_getElem hltq, hg.1.1.1.1.2, hg.1.1.1.1.1.1, hg.1.1.1.1.1.2⟩

private theorem checkShape_call_eq {p q : Program} (hsi : SameIface p q)
    (siteStr : String) (i : Nat) (rs : List VReg) (g : FunId) (as : List Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr} statement {i}: call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr} statement {i}: call to {g} passes {as.length} arguments for {callee.params.length}"
           if (rs.length == callee.results) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr} statement {i}: call to {g} binds {rs.length} results of {callee.results}"
             pure (ForInStep.yield ())) := by
  cases hpg : p.funcs[g]? with
  | none =>
      have hge : ¬ g < p.funcs.size := fun hlt => by
        rw [Array.getElem?_eq_getElem hlt] at hpg; cases hpg
      have hge' : ¬ g < q.funcs.size := by rw [hsi.2.1]; exact hge
      rw [Array.getElem?_eq_none (Nat.not_lt.mp hge')]
  | some F =>
      obtain ⟨G, hG, _, hp, hr⟩ := hsi.2.2 g F hpg
      rw [hG]; simp only [hp, hr]

private theorem checkShape_tail_eq {p q : Program} (hsi : SameIface p q)
    (siteStr : String) (fres : Nat) (g : FunId) (as : List Arg) :
    (match q.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) =
    (match p.funcs[g]? with
     | none => do
         (throw s!"{siteStr}: tail call to missing function {g}" : Except String Unit)
         pure (ForInStep.yield ())
     | some callee => do
         if (as.length == callee.params.length) = true then
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())
         else do
           throw s!"{siteStr}: tail call to {g} passes {as.length} arguments for {callee.params.length}"
           if (callee.results == fres) = true then pure (ForInStep.yield ())
           else do
             throw s!"{siteStr}: tail call to {g} returns {callee.results} values of {fres}"
             pure (ForInStep.yield ())) := by
  cases hpg : p.funcs[g]? with
  | none =>
      have hge : ¬ g < p.funcs.size := fun hlt => by
        rw [Array.getElem?_eq_getElem hlt] at hpg; cases hpg
      have hge' : ¬ g < q.funcs.size := by rw [hsi.2.1]; exact hge
      rw [Array.getElem?_eq_none (Nat.not_lt.mp hge')]
  | some F =>
      obtain ⟨G, hG, _, hp, hr⟩ := hsi.2.2 g F hpg
      rw [hG]; simp only [hp, hr]

private theorem func_checkShape_sameIface {p q : Program} (hsi : SameIface p q)
    (fi : FunId) (f : Func) :
    f.checkShape q fi = f.checkShape p fi := by
  unfold Lir.Func.checkShape
  by_cases hn0 : f.blocks.size = 0
  · simp [hn0]
  · have hn0b : (f.blocks.size == 0) = false := beq_false_of_ne hn0
    dsimp only; rw [hn0b]
    by_cases hpe : f.blocks[0]!.params.isEmpty = true
    · rw [hpe]
      apply congrArg (fun x => x >>= fun _ => pure ())
      apply congrArg (fun fn => forIn' [:f.blocks.size] () fn)
      funext b hb _
      apply congrArg (fun k => bind _ k)
      funext _
      congr 1
      · congr 1
        funext i hi _
        apply congrArg (fun k => bind _ k)
        funext _
        cases f.blocks[b].body[i] with
        | call rs g as => exact checkShape_call_eq hsi _ i rs g as
        | _ => rfl
      · funext _
        cases f.blocks[b].term with
        | tail g as => exact checkShape_tail_eq hsi _ f.results g as
        | _ => rfl
    · have hpef : f.blocks[0]!.params.isEmpty = false := Bool.eq_false_iff.2 hpe
      rw [hpef]; rfl

private theorem except_toBool_eq_true {ε α : Type} {e : Except ε α} :
    e.toBool = true ↔ ∃ a, e = .ok a := by
  cases e <;> simp [Except.toBool]

private theorem except_unit_ok_of_toBool {e : Except String Unit} (h : e.toBool = true) :
    e = .ok () := by
  cases e with
  | ok u => cases u; rfl
  | error _ => cases h

private theorem list_forIn'_unit_eq_ok_iff {α : Type} :
    ∀ (xs : List α) (body : (a : α) → a ∈ xs → Except String Unit),
      (forIn' xs () (fun a ha _ => do body a ha; pure (.yield ())) : Except String Unit) = Except.ok () ↔
      ∀ (a : α) (ha : a ∈ xs), body a ha = Except.ok ()
  | [], _ => by simp [pure, Except.pure]
  | x :: xs, body => by
      rw [List.forIn'_cons]
      have hbind1 : ∀ (a : Except String Unit) (f : ForInStep Unit → Except String Unit),
          ((do a; pure (ForInStep.yield ())) >>= f) =
          match a with | .error e => .error e | .ok () => f (.yield ()) := by
        intro a f; cases a with | error _ => rfl | ok u => cases u; rfl
      rw [hbind1]
      cases hbx : body x (List.mem_cons_self ..) with
      | error e =>
          constructor
          · intro h; cases h
          · intro hall
            have h0 := hall x (List.mem_cons_self ..)
            rw [hbx] at h0; cases h0
      | ok u =>
          cases u
          dsimp only
          rw [list_forIn'_unit_eq_ok_iff xs (fun a ha => body a (List.mem_cons_of_mem x ha))]
          constructor
          · intro hrest a ha
            cases ha with
            | head => exact hbx
            | tail _ hm => exact hrest a hm
          · intro hall a ha
            exact hall a (List.mem_cons_of_mem x ha)

private theorem range_forIn'_unit_eq_ok_iff {n : Nat}
    (body : (i : Nat) → i ∈ [:n] → Except String Unit) :
    (forIn' [:n] () (fun j hj _ => do body j hj; pure (.yield ())) : Except String Unit) = Except.ok () ↔
    ∀ (j : Nat) (hj : j < n), body j ⟨Nat.zero_le j, hj, by dsimp; omega⟩ = Except.ok () := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  rw [list_forIn'_unit_eq_ok_iff]
  have hsz : [:n].size = n := by simp [Std.Legacy.Range.size]
  constructor
  · intro h j hj
    have hmem : j ∈ List.range' [:n].start [:n].size [:n].step := by
      rw [hsz]
      exact List.mem_range'.2 ⟨j, hj, by dsimp; omega⟩
    exact h j hmem
  · intro h j hmem
    have hlt : j < n := by
      rw [hsz] at hmem
      obtain ⟨k, hk, heq⟩ := List.mem_range'.1 hmem
      dsimp only at heq
      omega
    exact h j hlt

private theorem program_wellFormed_iff (p : Program) :
    p.wellFormed = true ↔
      p.main < p.funcs.size ∧
      ∀ (fi : FunId) (h : fi < p.funcs.size),
        p.funcs[fi].checkShape p fi = .ok () ∧ p.funcs[fi].checkSsa fi = .ok () := by
  have hbind : ∀ (a b : Except String Unit) (c : Except String (ForInStep Unit)),
      (a >>= fun _ => b >>= fun _ => c) = ((a >>= fun _ => b) >>= fun _ => c) := by
    intro a b c; cases a <;> cases b <;> rfl
  have hpure : ∀ (e : Except String Unit),
      (e >>= fun _ => (pure () : Except String Unit)) = Except.ok () ↔ e = Except.ok () := by
    intro e
    cases e with
    | error _ => simp [bind, Except.bind]
    | ok u => cases u; simp [bind, Except.bind, pure, Except.pure]
  unfold Lir.Program.wellFormed
  constructor
  · intro hwf
    have hok := except_unit_ok_of_toBool hwf
    unfold Lir.Program.check at hok
    by_cases hm : p.main < p.funcs.size
    · simp only [hm, ↓reduceIte] at hok
      have hok' := (hpure _).1 hok
      have heq : (forIn' [:p.funcs.size] () (fun fi h _ => do
          (p.funcs[fi]'h.2.1).checkShape p fi
          (p.funcs[fi]'h.2.1).checkSsa fi
          pure (.yield ())) : Except String Unit) =
        forIn' [:p.funcs.size] () (fun fi h _ => do
          (do (p.funcs[fi]'h.2.1).checkShape p fi; (p.funcs[fi]'h.2.1).checkSsa fi)
          pure (.yield ())) := by
        congr 1; funext fi h _; exact hbind _ _ _
      rw [heq] at hok'
      have hall := (range_forIn'_unit_eq_ok_iff
        (n := p.funcs.size)
        (fun fi h => do (p.funcs[fi]'h.2.1).checkShape p fi; (p.funcs[fi]'h.2.1).checkSsa fi)).1 hok'
      refine ⟨hm, fun fi hlt => ?_⟩
      have hfi := hall fi hlt
      simp only [bind, Except.bind] at hfi
      cases hs : p.funcs[fi].checkShape p fi with
      | error e => rw [hs] at hfi; cases hfi
      | ok u =>
          cases u; rw [hs] at hfi
          exact ⟨rfl, hfi⟩
    · simp only [hm, ↓reduceIte] at hok
      cases hok
  · intro ⟨hm, hall⟩
    have hok : p.check = .ok () := by
      unfold Lir.Program.check
      simp only [hm, ↓reduceIte]
      apply (hpure _).2
      have heq : (forIn' [:p.funcs.size] () (fun fi h _ => do
          (p.funcs[fi]'h.2.1).checkShape p fi
          (p.funcs[fi]'h.2.1).checkSsa fi
          pure (.yield ())) : Except String Unit) =
        forIn' [:p.funcs.size] () (fun fi h _ => do
          (do (p.funcs[fi]'h.2.1).checkShape p fi; (p.funcs[fi]'h.2.1).checkSsa fi)
          pure (.yield ())) := by
        congr 1; funext fi h _; exact hbind _ _ _
      rw [heq]
      exact (range_forIn'_unit_eq_ok_iff
        (n := p.funcs.size)
        (fun fi h => do (p.funcs[fi]'h.2.1).checkShape p fi; (p.funcs[fi]'h.2.1).checkSsa fi)).2
        fun fi hlt => by
          obtain ⟨h1, h2⟩ := hall fi hlt
          simp only [bind, Except.bind, h1, h2]
    rw [hok]; rfl

private theorem wellFormed_of_sameIface_allFuncWf {p q : Program}
    (hwf : p.wellFormed = true) (hsi : SameIface p q)
    (hall : ∀ fi, fi < q.funcs.size → q.funcs[fi]? = p.funcs[fi]? ∨ checkFuncWf q fi = true) :
    q.wellFormed = true := by
  obtain ⟨hm, hp⟩ := (program_wellFormed_iff p).1 hwf
  apply (program_wellFormed_iff q).2
  refine ⟨by rw [hsi.1, hsi.2.1]; exact hm, fun fi hlt => ?_⟩
  rcases hall fi hlt with heq | hchk
  · have hltp : fi < p.funcs.size := by rw [← hsi.2.1]; exact hlt
    rw [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hltp] at heq
    simp only [Option.some.injEq] at heq
    rw [heq, func_checkShape_sameIface hsi]
    exact hp fi hltp
  · unfold checkFuncWf at hchk
    rw [Array.getElem?_eq_getElem hlt] at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨except_unit_ok_of_toBool hchk.1, except_unit_ok_of_toBool hchk.2⟩

private theorem wellFormed_of_sameIfaceAt {p q : Program} {fi : FunId}
    (hwf : p.wellFormed = true) (h : SameIfaceAt p q fi) (hfi : checkFuncWf q fi = true) :
    q.wellFormed = true :=
  wellFormed_of_sameIface_allFuncWf hwf h.1 fun fj _ =>
    if hne : fj = fi then .inr (hne ▸ hfi) else .inl (h.2 fj hne)

theorem pruneFuncWithPlan_checked {F G : Func} {pl : FuncPlan} {sums : Array (Option CallSummary)}
    (h : pruneFuncWithPlan F sums = (G, some pl)) : checkFuncWithPlan F G pl sums = true := by
  unfold pruneFuncWithPlan at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; assumption
    · cases h

/-- Every candidate `repairFullWithPlan` returns was accepted by `checkFuncWithPlan`. -/
theorem repairFullWithPlan_checked {F G' : Func} {pl' : FuncPlan} {sums : Array (Option CallSummary)} :
    ∀ {n : Nat} {keep : List Lir.Term} {G : Func} {pl : FuncPlan},
      repairFullWithPlan F sums n keep G pl = some (G', pl') → checkFuncWithPlan F G' pl' sums = true
  | 0, _, _, _, h => by simp [repairFullWithPlan] at h
  | n + 1, keep, G, pl, h => by
    unfold repairFullWithPlan at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; assumption)
      | exact repairFullWithPlan_checked h

/-- Every tier `optimizeFuncWithPlan` returns with a plan was accepted by `checkFuncWithPlan`. -/
theorem optimizeFuncWithPlan_checked {F G : Func} {pl : FuncPlan} {sums : Array (Option CallSummary)}
    (h : optimizeFuncWithPlan F sums = (G, some pl)) : checkFuncWithPlan F G pl sums = true := by
  unfold optimizeFuncWithPlan at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | exact pruneFuncWithPlan_checked h
    | (cases h; exact repairFullWithPlan_checked (by assumption))
    | (cases h; done)
    | (cases h; simp_all; done)

private theorem localOptPair_cases (p : Program) (i : Nat) (hlt : i < p.funcs.size) :
    ((localOptPair p i).1 = p.funcs[i] ∧ (localOptPair p i).2 = none) ∨
      (∃ pl, (localOptPair p i).2 = some pl ∧
        checkFuncWithPlan p.funcs[i] (localOptPair p i).1 pl = true ∧
        (((localOptPair p i).1.checkShape p i).toBool &&
          ((localOptPair p i).1.checkSsa i).toBool) = true) := by
  have hpf : p.funcs[i]? = some p.funcs[i] := Array.getElem?_eq_getElem hlt
  unfold localOptPair
  rw [hpf]
  dsimp only
  split
  · exact .inl ⟨rfl, rfl⟩
  · cases hopt : optimizeFuncWithPlan p.funcs[i] with
    | mk G opl =>
        cases opl with
        | none => exact .inl ⟨rfl, rfl⟩
        | some pl =>
            dsimp only
            split
            · rename_i hacc
              exact .inr ⟨pl, rfl, optimizeFuncWithPlan_checked hopt, hacc⟩
            · exact .inl ⟨rfl, rfl⟩

private theorem localOptPair_fst (p : Program) (i : Nat) (hlt : i < p.funcs.size) :
    (localOptPair p i).1 = p.funcs[i] ∨
      (((localOptPair p i).1.checkShape p i).toBool &&
        ((localOptPair p i).1.checkSsa i).toBool) = true := by
  rcases localOptPair_cases p i hlt with h | ⟨_, _, _, h⟩
  · exact .inl h.1
  · exact .inr h

private theorem getElem?_map_range {α : Type} (n : Nat) (f : Nat → α) {i : Nat} (h : i < n) :
    ((List.range n).toArray.map f)[i]? = some (f i) := by
  rw [Array.getElem?_map, List.getElem?_toArray, List.getElem?_range h]; rfl

/-- `runLocal p` passes the trusted validator under `localPlan p`. -/
theorem runLocal_check (p : Program) :
    checkProgramWithPlan p (Lir.Opt.runLocal p) (Lir.Opt.localPlan p) = true := by
  unfold checkProgramWithPlan Lir.Opt.runLocal Lir.Opt.localPlan
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.size_map, List.size_toArray,
    List.length_range, and_self, true_and]
  refine ⟨checkSummaries_empty p, fun fi hfi => ?_⟩
  have hlt := List.mem_range.1 hfi
  have hpf : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hlt
  have hq : ((List.range p.funcs.size).toArray.map fun fi => (localOptPair p fi).1)[fi]? =
      some (localOptPair p fi).1 := getElem?_map_range _ _ hlt
  have hpl : ((List.range p.funcs.size).toArray.map fun fi => (localOptPair p fi).2)[fi]? =
      some (localOptPair p fi).2 := getElem?_map_range _ _ hlt
  rw [hpf, hq, hpl]
  rcases localOptPair_cases p fi hlt with ⟨h1, h2⟩ | ⟨pl, h2, hc, _⟩
  · rw [h2, h1]; exact beq_self_eq_true _
  · rw [h2]; exact checkFuncWithPlan_self_mono hc

/-- `Lir.Opt.runLocal` preserves `Lir.Program.wellFormed`. -/
theorem runLocal_wellFormed {p : Program} (hwf : p.wellFormed = true) :
    (Lir.Opt.runLocal p).wellFormed = true := by
  have hsi := sameIface_of_checkProgramWithPlan (runLocal_check p)
  apply wellFormed_of_sameIface_allFuncWf hwf hsi
  intro fi hlt
  have hltp : fi < p.funcs.size := by rw [← hsi.2.1]; exact hlt
  have hget : (Lir.Opt.runLocal p).funcs[fi]? = some (localOptPair p fi).1 := by
    simp [Lir.Opt.runLocal, hltp]
  have hpf : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
  rcases localOptPair_fst p fi hltp with h | h
  · left
    rw [hget, hpf, h]
  · right
    unfold checkFuncWf
    rw [hget]
    have hcs := func_checkShape_sameIface hsi fi (localOptPair p fi).1
    dsimp only
    rw [hcs]
    exact h

/-- **Clocked simulation for `Lir.Opt.runLocal`** (`Sem.Sim Eq id`). -/
theorem runLocal_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval (Lir.Opt.runLocal p) k args mem ctx) :=
  checkProgramWithPlan_sim (runLocal_check p) args mem ctx

/-- `runLoopVersion`'s candidate for a function of `p` is that function, or passes `checkFuncWf`'s
two checks (in `p`). -/
private theorem loopVersionPair_fst (p : Program) (i : Nat) (hlt : i < p.funcs.size) :
    (loopVersionPair p i).1 = p.funcs[i] ∨
      (((loopVersionPair p i).1.checkShape p i).toBool &&
        ((loopVersionPair p i).1.checkSsa i).toBool) = true := by
  have hpf : p.funcs[i]? = some p.funcs[i] := Array.getElem?_eq_getElem hlt
  unfold loopVersionPair
  rw [hpf]
  dsimp only
  split
  · exact .inl rfl
  · split
    · rename_i hacc
      right
      simp only [Bool.and_eq_true] at hacc ⊢
      exact ⟨hacc.1.2, hacc.2⟩
    · exact .inl rfl

/-- `Lir.Opt.runLoopVersion` preserves `Lir.Program.wellFormed`. -/
theorem runLoopVersion_wellFormed {p : Program} (hwf : p.wellFormed = true) :
    (Lir.Opt.runLoopVersion p).wellFormed = true := by
  unfold Lir.Opt.runLoopVersion
  dsimp only
  split
  · rename_i hck
    have hsi := sameIface_of_checkProgramWithPlan hck
    apply wellFormed_of_sameIface_allFuncWf hwf hsi
    intro fi hlt
    have hltp : fi < p.funcs.size := by rw [← hsi.2.1]; exact hlt
    have hget : ((((List.range p.funcs.size).toArray.map (loopVersionPair p)).map Prod.fst))[fi]? =
        some (loopVersionPair p fi).1 := by
      have hsz : (((List.range p.funcs.size).toArray.map (loopVersionPair p)).map Prod.fst).size =
          p.funcs.size := by
        simp
      rw [Array.getElem?_eq_getElem (by omega)]
      simp [Array.getElem_map]
    have hpf : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
    change ((((List.range p.funcs.size).toArray.map (loopVersionPair p)).map Prod.fst))[fi]? = p.funcs[fi]? ∨
      checkFuncWf { funcs := (((List.range p.funcs.size).toArray.map (loopVersionPair p)).map Prod.fst), main := p.main } fi = true
    rcases loopVersionPair_fst p fi hltp with h | h
    · left
      rw [hget, hpf, h]
    · right
      unfold checkFuncWf
      rw [hget]
      have hsi' : SameIface p
          { funcs := ((List.range p.funcs.size).toArray.map (loopVersionPair p)).map Prod.fst,
            main := p.main } := hsi
      have hcs := func_checkShape_sameIface hsi' fi (loopVersionPair p fi).1
      dsimp only
      rw [hcs]
      exact h
  · exact hwf

/-- **Clocked simulation for `Lir.Opt.runLoopVersion`** (`Sem.Sim Eq id`), for any producer:
the stage keeps a candidate only where `checkProgramWithPlan` accepts it. -/
theorem runLoopVersion_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.runLoopVersion p) k args mem ctx) := by
  unfold Lir.Opt.runLoopVersion
  dsimp only
  split
  · rename_i hck
    exact checkProgramWithPlan_sim hck args mem ctx
  · exact ⟨fun k _ => ⟨k, Sem.Result.Refines.refl (fun _ => rfl)⟩, fun k hk => .inl hk⟩

/-- `runStripMine`'s candidate for a function of `p` is that function, or passes `checkFuncWf`'s
two checks (in `p`). -/
private theorem stripMinePair_fst (p : Program) (i : Nat) (hlt : i < p.funcs.size) :
    (stripMinePair p i).1 = p.funcs[i] ∨
      (((stripMinePair p i).1.checkShape p i).toBool &&
        ((stripMinePair p i).1.checkSsa i).toBool) = true := by
  have hpf : p.funcs[i]? = some p.funcs[i] := Array.getElem?_eq_getElem hlt
  unfold stripMinePair
  rw [hpf]
  dsimp only
  split
  · exact .inl rfl
  · split
    · rename_i hacc
      right
      simp only [Bool.and_eq_true] at hacc ⊢
      exact ⟨hacc.1.2, hacc.2⟩
    · exact .inl rfl

/-- `Lir.Opt.runStripMine` preserves `Lir.Program.wellFormed`. -/
theorem runStripMine_wellFormed {p : Program} (hwf : p.wellFormed = true) :
    (Lir.Opt.runStripMine p).wellFormed = true := by
  unfold Lir.Opt.runStripMine
  dsimp only
  split
  · rename_i hck
    have hsi := sameIface_of_checkProgramWithPlan hck
    apply wellFormed_of_sameIface_allFuncWf hwf hsi
    intro fi hlt
    have hltp : fi < p.funcs.size := by rw [← hsi.2.1]; exact hlt
    have hget : ((((List.range p.funcs.size).toArray.map (stripMinePair p)).map Prod.fst))[fi]? =
        some (stripMinePair p fi).1 := by
      have hsz : (((List.range p.funcs.size).toArray.map (stripMinePair p)).map Prod.fst).size =
          p.funcs.size := by
        simp
      rw [Array.getElem?_eq_getElem (by omega)]
      simp [Array.getElem_map]
    have hpf : p.funcs[fi]? = some p.funcs[fi] := Array.getElem?_eq_getElem hltp
    change ((((List.range p.funcs.size).toArray.map (stripMinePair p)).map Prod.fst))[fi]? = p.funcs[fi]? ∨
      checkFuncWf { funcs := (((List.range p.funcs.size).toArray.map (stripMinePair p)).map Prod.fst), main := p.main } fi = true
    rcases stripMinePair_fst p fi hltp with h | h
    · left
      rw [hget, hpf, h]
    · right
      unfold checkFuncWf
      rw [hget]
      have hsi' : SameIface p
          { funcs := ((List.range p.funcs.size).toArray.map (stripMinePair p)).map Prod.fst,
            main := p.main } := hsi
      have hcs := func_checkShape_sameIface hsi' fi (stripMinePair p fi).1
      dsimp only
      rw [hcs]
      exact h
  · exact hwf

/-- **Clocked simulation for `Lir.Opt.runStripMine`** (`Sem.Sim Eq id`). -/
theorem runStripMine_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.runStripMine p) k args mem ctx) := by
  unfold Lir.Opt.runStripMine
  dsimp only
  split
  · rename_i hck
    exact checkProgramWithPlan_sim hck args mem ctx
  · exact ⟨fun k _ => ⟨k, Sem.Result.Refines.refl (fun _ => rfl)⟩, fun k hk => .inl hk⟩


/-- Replacing function `fi` by a `G` that `checkFuncWithPlan` accepts as function `fi` passes the
trusted validator under the singleton plan. -/
theorem checkProgramWithPlan_setFuncSelf {p : Program} {fi : FunId} {F G : Func} {pl : FuncPlan}
    {sums : Array (Option CallSummary)} (hF : p.funcs[fi]? = some F)
    (hs : checkSummaries p sums = true) (hc : checkFuncWithPlan F G pl sums (some fi) = true) :
    checkProgramWithPlan p { p with funcs := p.funcs.set! fi G }
      { funcs := (Array.replicate p.funcs.size none).set! fi (some pl), sums } = true := by
  have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
  unfold checkProgramWithPlan
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds, Array.size_replicate, and_self, true_and]
  refine ⟨hs, fun j hj => ?_⟩
  have hjlt := List.mem_range.1 hj
  by_cases hji : j = fi
  · subst hji
    rw [hF]
    simp [hlt, hc]
  · have hpj : p.funcs[j]? = some p.funcs[j] := Array.getElem?_eq_getElem hjlt
    rw [hpj]
    simp [Ne.symm hji, hjlt]

/-- Replacing function `fi` by a `G` that `checkFuncWithPlan` accepts passes the trusted validator
under the singleton plan. -/
theorem checkProgramWithPlan_setFuncSums {p : Program} {fi : FunId} {F G : Func} {pl : FuncPlan}
    {sums : Array (Option CallSummary)} (hF : p.funcs[fi]? = some F)
    (hs : checkSummaries p sums = true) (hc : checkFuncWithPlan F G pl sums = true) :
    checkProgramWithPlan p { p with funcs := p.funcs.set! fi G }
      { funcs := (Array.replicate p.funcs.size none).set! fi (some pl), sums } = true :=
  checkProgramWithPlan_setFuncSelf hF hs (checkFuncWithPlan_self_mono hc)

theorem checkProgramWithPlan_setFunc {p : Program} {fi : FunId} {F G : Func} {pl : FuncPlan}
    (hF : p.funcs[fi]? = some F) (hc : checkFuncWithPlan F G pl = true) :
    checkProgramWithPlan p { p with funcs := p.funcs.set! fi G }
      { funcs := (Array.replicate p.funcs.size none).set! fi (some pl) } = true :=
  checkProgramWithPlan_setFuncSums hF (checkSummaries_empty p) hc

private theorem runLocalAt_cases (p : Program) (fi : FunId) :
    runLocalAt p fi = p ∨
      ∃ F G pl, p.funcs[fi]? = some F ∧ checkFuncWithPlan F G pl (localSums p) = true ∧
        runLocalAt p fi = { p with funcs := p.funcs.set! fi G } ∧
        checkFuncWf { p with funcs := p.funcs.set! fi G } fi = true := by
  unfold runLocalAt runLocalAtWithSums
  cases hpfi : p.funcs[fi]? with
  | none => exact .inl rfl
  | some F =>
      dsimp only
      split
      · exact .inl rfl
      · cases hopt : optimizeFuncWithPlan F (localSums p) with
        | mk G opl =>
            cases opl with
            | none => exact .inl rfl
            | some pl =>
                dsimp only
                split
                · rename_i hwf
                  exact .inr ⟨F, G, pl, rfl, optimizeFuncWithPlan_checked hopt, rfl, hwf⟩
                · exact .inl rfl

private theorem runLocalAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (runLocalAt p fi) fi := by
  rcases runLocalAt_cases p fi with h | ⟨_, _, _, hF, hc, h, _⟩
  · rw [h]; exact SameIfaceAt.refl p fi
  · rw [h]
    exact ⟨sameIface_of_checkProgramWithPlan (checkProgramWithPlan_setFuncSums hF (checkSummaries_localSums p) hc), fun fj hne => by
      simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩

/-- `Lir.Opt.runLocalAt` preserves `Lir.Program.wellFormed`. -/
theorem runLocalAt_wellFormed {p : Program} {fi : FunId} (hwf : p.wellFormed = true) :
    (Lir.Opt.runLocalAt p fi).wellFormed = true := by
  rcases runLocalAt_cases p fi with h | ⟨_, _, _, hF, hc, h, hfw⟩
  · rw [h]; exact hwf
  · rw [h]
    exact wellFormed_of_sameIfaceAt hwf
      ⟨sameIface_of_checkProgramWithPlan (checkProgramWithPlan_setFuncSums hF (checkSummaries_localSums p) hc), fun fj hne => by
        simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩ hfw

/-- **Clocked simulation for `Lir.Opt.runLocalAt`** (`Sem.Sim Eq id`). -/
theorem runLocalAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.runLocalAt p fi) k args mem ctx) := by
  rcases runLocalAt_cases p fi with h | ⟨_, _, _, hF, hc, h, _⟩
  · rw [h]; exact Sem.Sim.refl (fun _ => rfl) _
  · rw [h]; exact checkProgramWithPlan_sim (checkProgramWithPlan_setFuncSums hF (checkSummaries_localSums p) hc) args mem ctx

private theorem runPruneAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (runPruneAt p fi) fi := by
  unfold runPruneAt
  cases hpfi : p.funcs[fi]? with
  | none => exact SameIfaceAt.refl p fi
  | some F =>
      dsimp only
      split
      · exact SameIfaceAt.refl p fi
      · split
        · exact SameIfaceAt.refl p fi
        · split
          · rename_i hcond
            rw [Bool.and_eq_true] at hcond
            exact ⟨sameIface_of_checkProgramWithPlan hcond.1, fun fj hne => by
              simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩
          · exact SameIfaceAt.refl p fi

theorem runPruneAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.runPruneAt p fi) k args mem ctx) := by
  unfold Lir.Opt.runPruneAt
  cases p.funcs[fi]? with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some F =>
      dsimp only
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · split
        · exact Sem.Sim.refl (fun _ => rfl) _
        · split
          · rename_i hcond
            rw [Bool.and_eq_true] at hcond
            exact checkProgramWithPlan_sim hcond.1 args mem ctx
          · exact Sem.Sim.refl (fun _ => rfl) _

private theorem runCompactAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (runCompactAt p fi) fi := by
  unfold runCompactAt
  cases hpfi : p.funcs[fi]? with
  | none => exact SameIfaceAt.refl p fi
  | some F =>
      dsimp only
      split
      · exact SameIfaceAt.refl p fi
      · split
        · exact SameIfaceAt.refl p fi
        · split
          · rename_i hcond
            rw [Bool.and_eq_true] at hcond
            exact ⟨sameIface_of_checkProgramWithPlan hcond.1, fun fj hne => by
              simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩
          · exact SameIfaceAt.refl p fi

theorem runCompactAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.runCompactAt p fi) k args mem ctx) := by
  unfold Lir.Opt.runCompactAt
  cases p.funcs[fi]? with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some F =>
      dsimp only
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · split
        · exact Sem.Sim.refl (fun _ => rfl) _
        · split
          · rename_i hcond
            rw [Bool.and_eq_true] at hcond
            exact checkProgramWithPlan_sim hcond.1 args mem ctx
          · exact Sem.Sim.refl (fun _ => rfl) _

/-! ## Composing structural passes (`Inline`, `Unroll`, `IfConv`) with `runLocalAt` -/

private theorem sim_clock_le {α : Type} {f g : Nat → Nat}
    {c₁ c₂ : Nat → Sem.Result α}
    (h₁ : Sem.ClockMono c₁) (hfg : ∀ k, f k ≤ g k)
    (h : Sem.Sim Eq f c₁ c₂) : Sem.Sim Eq g c₁ c₂ where
  forward := h.forward
  timeout k hk := by
    apply h.timeout k
    cases hfk : c₁ (f k) with
    | timeout => rfl
    | _ =>
        have hne : c₁ (f k) ≠ .timeout := by rw [hfk]; intro hc; cases hc
        have heq := h₁ (hfg k) hne
        rw [hk] at heq
        exact absurd heq.symm hne

private theorem sim_refl_clock {α : Type} {f : Nat → Nat} {c : Nat → Sem.Result α}
    (h : Sem.ClockMono c) (hf : ∀ k, k ≤ f k) : Sem.Sim Eq f c c :=
  sim_clock_le h hf (Sem.Sim.refl (fun _ => rfl) c)

private theorem inlineClock_ge : ∀ n k, k ≤ inlineClock n k
  | 0, _ => Nat.le_refl _
  | n + 1, k => by simp only [inlineClock]; have := inlineClock_ge n k; omega

private theorem unrollClock_ge : ∀ n k, k ≤ unrollClock n k
  | 0, _ => Nat.le_refl _
  | n + 1, k => by simp only [unrollClock]; have := unrollClock_ge n k; omega

/-! ## Single-function `SameIfaceAt` helpers for all structural sites -/

theorem inlineTailSite_sameIfaceAt {p q : Program} {fi : FunId} {blk : Label}
    (h : inlineTailSite p fi blk = some q) : SameIfaceAt p q fi := by
  unfold inlineTailSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some caller =>
      simp only [hpfi] at h
      cases hblk : caller.blocks[blk]? with
      | none => simp [hblk] at h
      | some b =>
          simp only [hblk] at h
          cases ht : b.term with
          | tail gi as =>
              simp only [ht] at h
              cases hpgi : p.funcs[gi]? with
              | none => simp [hpgi] at h
              | some callee =>
                  simp only [hpgi] at h
                  split at h
                  · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
                  · cases h
          | _ => simp [ht] at h

theorem inlineCallSite_sameIfaceAt {p q : Program} {fi : FunId} {blk pos : Nat}
    (h : inlineCallSite p fi blk pos = some q) : SameIfaceAt p q fi := by
  unfold inlineCallSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some caller =>
      simp only [hpfi] at h
      cases hblk : caller.blocks[blk]? with
      | none => simp [hblk] at h
      | some b =>
          simp only [hblk] at h
          cases hpos : b.body[pos]? with
          | some s =>
              simp only [hpos] at h
              cases s with
              | call rs gi as =>
                  cases hpgi : p.funcs[gi]? with
                  | none => simp [hpgi] at h
                  | some callee =>
                      simp only [hpgi] at h
                      split at h
                      · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
                      · cases h
              | _ => cases h
          | none => simp [hpos] at h

theorem versionOddFuncSite_sameIfaceAt {p q : Program} {fi : FunId}
    {oddParams : List VReg} (h : versionOddFuncSite p fi oddParams = some q) : SameIfaceAt p q fi := by
  unfold versionOddFuncSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      split at h
      · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
      · cases h

theorem versionOddLoopSite_sameIfaceAt {p q : Program} {fi : FunId} {hLbl : Label}
    {idxs : List Nat} {outers : List VReg}
    (h : versionOddLoopSite p fi hLbl idxs outers = some q) : SameIfaceAt p q fi := by
  unfold versionOddLoopSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      cases hcl : classifyLoopExits F hLbl with
      | none => simp [hcl] at h
      | some tup =>
          simp only [hcl] at h
          split at h
          · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
          · cases h

private theorem buildIfConvFunc_iface (F : Func) (b : Label) (armT armF : DiamondArm) (off : VReg) :
    (buildIfConvFunc F b armT armF off).conv = F.conv ∧
    (buildIfConvFunc F b armT armF off).params = F.params ∧
    (buildIfConvFunc F b armT armF off).results = F.results := by
  unfold buildIfConvFunc
  dsimp only
  cases F.blocks[b]!.term with
  | br _ _ _ _ _ _ =>
      dsimp only
      cases (armT.failRes?.orElse fun _ => armF.failRes?) <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem ifConvDiamondSiteWith_sameIfaceAt {avail : Func → Array (List VReg)} {p q : Program}
    {fi : FunId} {b : Label}
    (h : ifConvDiamondSiteWith avail p fi b = some q) : SameIfaceAt p q fi := by
  unfold ifConvDiamondSiteWith at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      cases hblk : F.blocks[b]? with
      | none => simp [hblk] at h
      | some blk =>
          simp only [hblk] at h
          cases ht : blk.term with
          | br c w a bArg eT eF =>
              simp only [ht] at h
              cases hT : extractDiamondArm F b b 5 eT.target with
              | none => simp [hT] at h
              | some armT =>
                  cases hF : extractDiamondArm F b b 5 eF.target with
                  | none => simp [hT, hF] at h
                  | some armF =>
                      simp only [hT, hF] at h
                      split at h
                      · cases h
                        obtain ⟨hc, hp, hr⟩ := buildIfConvFunc_iface F b armT armF (nextFreshVReg F)
                        exact sameIfaceAt_of_set hpfi hc hp hr
                      · cases h
          | _ => simp [ht] at h

theorem ifConvDiamondSite_sameIfaceAt {p q : Program} {fi : FunId} {b : Label}
    (h : ifConvDiamondSite p fi b = some q) : SameIfaceAt p q fi :=
  ifConvDiamondSiteWith_sameIfaceAt (avail := computeAvail) h

theorem unrollLoopSite_sameIfaceAt {p q : Program} {fi : FunId} {hLbl : Label} {U : Nat}
    (h : unrollLoopSite p fi hLbl U = some q) : SameIfaceAt p q fi := by
  unfold unrollLoopSite at h
  split at h
  · cases h
  · cases hpfi : p.funcs[fi]? with
    | none => simp [hpfi] at h
    | some F =>
        simp only [hpfi] at h
        cases hcl : classifyLoopExits F hLbl with
        | none => simp [hcl] at h
        | some tup =>
            simp only [hcl] at h
            split at h
            · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
            · cases h

theorem mergeJumpSite_sameIfaceAt {p q : Program} {fi : FunId} {a b : Label}
    (h : mergeJumpSite p fi a b = some q) : SameIfaceAt p q fi := by
  unfold mergeJumpSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      cases hmode : mergeJumpMode F a b with
      | none => simp [hmode] at h
      | some clearB =>
          simp only [hmode] at h; cases h
          have hc : (buildMergedJumpFunc F a b clearB).conv = F.conv := by
            unfold buildMergedJumpFunc; cases F.blocks[a]? <;> cases F.blocks[b]? <;> rfl
          have hp : (buildMergedJumpFunc F a b clearB).params = F.params := by
            unfold buildMergedJumpFunc; cases F.blocks[a]? <;> cases F.blocks[b]? <;> rfl
          have hr : (buildMergedJumpFunc F a b clearB).results = F.results := by
            unfold buildMergedJumpFunc; cases F.blocks[a]? <;> cases F.blocks[b]? <;> rfl
          exact sameIfaceAt_of_set hpfi hc hp hr

theorem relabelSite_sameIfaceAt {p q : Program} {fi : FunId} {perm : List Label}
    (h : relabelSite p fi perm = some q) : SameIfaceAt p q fi := by
  unfold relabelSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      split at h
      · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
      · cases h

private theorem mergeJumpFuncLoop_sameIfaceAt : ∀ (fuel : Nat) (p : Program) (fi : FunId),
    SameIfaceAt p (mergeJumpFuncLoop fuel p fi) fi
  | 0, p, fi => SameIfaceAt.refl p fi
  | fuel + 1, p, fi => by
      unfold mergeJumpFuncLoop
      split
      · exact SameIfaceAt.refl p fi
      · split
        · exact SameIfaceAt.refl p fi
        · rename_i _ a b _
          cases hm : mergeJumpSite p fi a b with
          | none => exact SameIfaceAt.refl p fi
          | some p1 =>
              exact (mergeJumpSite_sameIfaceAt hm).trans (mergeJumpFuncLoop_sameIfaceAt fuel p1 fi)

private theorem acceptFuncStep_wellFormed {p : Program} {fi : FunId} {q? : Option Program}
    (hwf : p.wellFormed = true)
    (hsi : ∀ q, q? = some q → SameIfaceAt p q fi) :
    (acceptFuncStep p fi q?).1.wellFormed = true := by
  unfold acceptFuncStep
  cases h : q? with
  | none => exact hwf
  | some q =>
      dsimp only
      split
      · rename_i hchk
        exact wellFormed_of_sameIfaceAt hwf (hsi q h) hchk
      · exact hwf

private theorem acceptFuncStep_sameIfaceAt {p : Program} {fi : FunId} {q? : Option Program}
    (hsi : ∀ q, q? = some q → SameIfaceAt p q fi) :
    SameIfaceAt p (acceptFuncStep p fi q?).1 fi := by
  unfold acceptFuncStep
  cases h : q? with
  | none => exact SameIfaceAt.refl p fi
  | some q =>
      dsimp only
      split
      · exact hsi q h
      · exact SameIfaceAt.refl p fi

private theorem acceptFuncStep_sim {p : Program} {fi : FunId} {q? : Option Program}
    {f : Nat → Nat} {args : List Word} {mem : X86.Memory} {ctx : Word}
    (hf : ∀ k, k ≤ f k)
    (hsim : ∀ q, q? = some q →
      Sem.Sim Eq f (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx)) :
    Sem.Sim Eq f (fun k => eval p k args mem ctx) (fun k => eval (acceptFuncStep p fi q?).1 k args mem ctx) := by
  unfold acceptFuncStep
  cases h : q? with
  | none => exact sim_refl_clock (eval_mono p args mem ctx) hf
  | some q =>
      dsimp only
      split
      · exact hsim q h
      · exact sim_refl_clock (eval_mono p args mem ctx) hf

theorem mergeJumpFuncLoop_sim : ∀ (fuel : Nat) (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpFuncLoop fuel p fi) k args mem ctx)
  | 0, p, _, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, p, fi, args, mem, ctx => by
      unfold mergeJumpFuncLoop
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · split
        · exact Sem.Sim.refl (fun _ => rfl) _
        · rename_i _ a b _
          cases hm : mergeJumpSite p fi a b with
          | none => exact Sem.Sim.refl (fun _ => rfl) _
          | some p1 =>
              exact sim_eq_comp (eval_mono _ args mem ctx)
                (mergeJumpSite_sim hm args mem ctx)
                (mergeJumpFuncLoop_sim fuel p1 fi args mem ctx)

theorem splitCriticalEdgesAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (splitCriticalEdgesAt p fi) fi := by
  unfold splitCriticalEdgesAt
  cases hF : p.funcs[fi]? with
  | none => exact SameIfaceAt.refl p fi
  | some F =>
      dsimp only
      have hparams : F.splitCriticalEdges.params = F.params := by
        unfold Func.splitCriticalEdges; dsimp only; split <;> rfl
      have hres : F.splitCriticalEdges.results = F.results := by
        unfold Func.splitCriticalEdges; dsimp only; split <;> rfl
      have hconv : F.splitCriticalEdges.conv = F.conv := by
        unfold Func.splitCriticalEdges; dsimp only; split <;> rfl
      exact sameIfaceAt_of_set hF hconv hparams hres

theorem splitCriticalEdgesAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (splitCriticalEdgesAt p fi) k args mem ctx) := by
  unfold splitCriticalEdgesAt
  cases hF : p.funcs[fi]? with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some F =>
      dsimp only
      have hlt : fi < p.funcs.size := (Array.getElem?_eq_some_iff.1 hF).1
      let q : Program := { p with funcs := p.funcs.set! fi F.splitCriticalEdges }
      change Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx)
      let L : Nat → Label → Label → Prop := fun g => if g = fi then Lir.splitRel F else Eq
      have hps : Lir.ProgSim p q L := {
        main := rfl
        funcs := fun {g} {Fg} hFg => by
          by_cases hgf : g = fi
          · subst hgf
            rw [hF] at hFg; cases hFg
            refine ⟨F.splitCriticalEdges, ?_, ?_⟩
            · simp only [q, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, hlt, ↓reduceIte]
            · simpa only [L, ↓reduceIte] using Lir.split_sim F
          · refine ⟨Fg, ?_, ?_⟩
            · simp only [q, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hgf), hFg]
            · simp only [L, hgf, ↓reduceIte]; exact Lir.funcSim_refl Fg
      }
      have hlock := hps.lockStep
      cases hen : Lir.State.initial p args mem ctx with
      | none =>
          have hst : ∀ k, eval p k args mem ctx = .stuck := fun k => by
            simp [eval, hen]
          exact {
            forward := fun k _ => ⟨0, by rw [hst k]; exact .stuck⟩
            timeout := fun k hk => by dsimp only [id] at hk; rw [hst k] at hk; cases hk
          }
      | some s₁ =>
          simp only [Lir.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.some.injEq] at hen
          obtain ⟨callee₁, he₁, rfl⟩ := hen
          obtain ⟨callee₂, he₂, hcr⟩ := hps.enter he₁
          have hinit₁ : Lir.State.initial p args mem ctx = some { mem, ctx, stack := [callee₁] } := by
            simp [Lir.State.initial, he₁]
          have hinit₂ : Lir.State.initial q args mem ctx = some { mem, ctx, stack := [callee₂] } := by
            simp [Lir.State.initial, hps.main, he₂]
          have hruns₁ := Lir.runs_eval hinit₁
          have hruns₂ := Lir.runs_eval hinit₂
          have hrel0 : Lir.StateRel L { mem, ctx, stack := [callee₁] } { mem, ctx, stack := [callee₂] } :=
            ⟨rfl, rfl, .cons hcr .nil⟩
          refine { forward := fun k _ => ?_, timeout := fun k hk => ?_ }
          · by_cases hst : eval p k args mem ctx = .stuck
            · exact ⟨0, by rw [hst]; exact .stuck⟩
            · have heq : eval q k args mem ctx = eval p k args mem ctx :=
                hruns₂.eq (hlock.reaches (hruns₁ k) hst hrel0)
              refine ⟨k, by rw [heq]; cases eval p k args mem ctx with
                | ok v => exact .ok rfl
                | timeout => exact .timeout
                | resource f => exact .resource f
                | trap => exact .trap
                | stuck => exact .stuck⟩
          · dsimp only [id] at hk
            have hst : eval p k args mem ctx ≠ .stuck := by rw [hk]; intro h; cases h
            have heq : eval q k args mem ctx = eval p k args mem ctx :=
              hruns₂.eq (hlock.reaches (hruns₁ k) hst hrel0)
            exact Or.inl (heq.trans hk)

theorem splitCriticalEdgesAt_withMain (p : Program) (g fi : FunId) :
    splitCriticalEdgesAt { p with main := g } fi = { splitCriticalEdgesAt p fi with main := g } := by
  unfold splitCriticalEdgesAt
  cases p.funcs[fi]? <;> rfl

private theorem mergeJumpOnlyAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (mergeJumpOnlyAt p fi) fi := by
  unfold mergeJumpOnlyAt; dsimp only
  have h0 := mergeJumpFuncLoop_sameIfaceAt mergeJumpFuel p fi
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at h0 ⊢
  split
  · exact SameIfaceAt.refl p fi
  · have h1 : SameIfaceAt p (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) fi := by
      split
      · exact h0
      · exact h0.trans (splitCriticalEdgesAt_sameIfaceAt q0 fi)
    generalize hq1 : (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) = q1 at h1 ⊢
    split
    · exact h1.trans (runPruneAt_sameIfaceAt q1 fi)
    · exact SameIfaceAt.refl p fi

theorem mergeJumpOnlyAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpOnlyAt p fi) k args mem ctx) := by
  unfold mergeJumpOnlyAt; dsimp only
  have hs0 := mergeJumpFuncLoop_sim mergeJumpFuel p fi args mem ctx
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at hs0 ⊢
  split
  · exact Sem.Sim.refl (fun _ => rfl) _
  · have hs1 : Sem.Sim Eq id (fun k => eval p k args mem ctx)
        (fun k => eval (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) k args mem ctx) := by
      split
      · exact hs0
      · exact sim_eq_comp (eval_mono _ args mem ctx) hs0 (splitCriticalEdgesAt_sim q0 fi args mem ctx)
    generalize hq1 : (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) = q1 at hs1 ⊢
    split
    · exact sim_eq_comp (eval_mono _ args mem ctx) hs1 (runPruneAt_sim q1 fi args mem ctx)
    · exact Sem.Sim.refl (fun _ => rfl) _

private theorem mergeJumpAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (mergeJumpAt p fi) fi := by
  unfold mergeJumpAt; dsimp only
  have h0 := mergeJumpFuncLoop_sameIfaceAt mergeJumpFuel p fi
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at h0 ⊢
  split
  · exact SameIfaceAt.refl p fi
  · have h1 : SameIfaceAt p (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) fi := by
      split
      · exact h0
      · exact h0.trans (splitCriticalEdgesAt_sameIfaceAt q0 fi)
    generalize hq1 : (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) = q1 at h1 ⊢
    split
    · exact (h1.trans (runLocalAt_sameIfaceAt q1 fi)).trans (mergeJumpOnlyAt_sameIfaceAt _ fi)
    · exact SameIfaceAt.refl p fi

theorem mergeJumpAt_wellFormed {p : Program} {fi : FunId} (hwf : p.wellFormed = true) :
    (mergeJumpAt p fi).wellFormed = true := by
  unfold mergeJumpAt; dsimp only
  have h0 := mergeJumpFuncLoop_sameIfaceAt mergeJumpFuel p fi
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at h0 ⊢
  split
  · exact hwf
  · have h1 : SameIfaceAt p (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) fi := by
      split
      · exact h0
      · exact h0.trans (splitCriticalEdgesAt_sameIfaceAt q0 fi)
    generalize hq1 : (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) = q1 at h1 ⊢
    split
    · rename_i hchk
      exact wellFormed_of_sameIfaceAt hwf
        ((h1.trans (runLocalAt_sameIfaceAt q1 fi)).trans (mergeJumpOnlyAt_sameIfaceAt _ fi)) hchk
    · exact hwf

theorem mergeJumpAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpAt p fi) k args mem ctx) := by
  unfold mergeJumpAt; dsimp only
  have hs0 := mergeJumpFuncLoop_sim mergeJumpFuel p fi args mem ctx
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at hs0 ⊢
  split
  · exact Sem.Sim.refl (fun _ => rfl) _
  · have hs1 : Sem.Sim Eq id (fun k => eval p k args mem ctx)
        (fun k => eval (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) k args mem ctx) := by
      split
      · exact hs0
      · exact sim_eq_comp (eval_mono _ args mem ctx) hs0 (splitCriticalEdgesAt_sim q0 fi args mem ctx)
    generalize hq1 : (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) = q1 at hs1 ⊢
    split
    · exact sim_eq_comp (eval_mono _ args mem ctx)
        (sim_eq_comp (eval_mono _ args mem ctx) hs1 (runLocalAt_sim q1 fi args mem ctx))
        (mergeJumpOnlyAt_sim _ fi args mem ctx)
    · exact Sem.Sim.refl (fun _ => rfl) _

private theorem mergeJumpOrderLoop_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (mergeJumpOrderLoop fuel doneFns order p).wellFormed = true
  | _, _, [], _, hwf => hwf
  | 0, _, _ :: _, _, hwf => hwf
  | fuel + 1, doneFns, fi :: rest, p, hwf => by
      unfold mergeJumpOrderLoop
      split
      · exact mergeJumpOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
      · cases p.funcs[fi]? with
        | none => exact mergeJumpOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
        | some F =>
            dsimp only
            split
            · exact mergeJumpOrderLoop_wellFormed fuel (doneFns.insert fi) rest (mergeJumpAt_wellFormed hwf)
            · exact mergeJumpOrderLoop_wellFormed (fuel + 1) doneFns rest hwf

theorem mergeJumpPassLoop_wellFormed (fuel : Nat) (doneFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (mergeJumpPassLoop fuel doneFns p).wellFormed = true :=
  mergeJumpOrderLoop_wellFormed fuel doneFns (hotFuncOrder p.funcs) hwf

private theorem mergeJumpOrderLoop_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpOrderLoop fuel doneFns order p) k args mem ctx)
  | _, _, [], p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | 0, _, _ :: _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, doneFns, fi :: rest, p, args, mem, ctx => by
      unfold mergeJumpOrderLoop
      split
      · exact mergeJumpOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
      · cases p.funcs[fi]? with
        | none => exact mergeJumpOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
        | some F =>
            dsimp only
            split
            · exact sim_eq_comp (eval_mono _ args mem ctx)
                (mergeJumpAt_sim p fi args mem ctx)
                (mergeJumpOrderLoop_sim fuel (doneFns.insert fi) rest (mergeJumpAt p fi) args mem ctx)
            · exact mergeJumpOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx

theorem mergeJumpPassLoop_sim (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (mergeJumpPassLoop fuel doneFns p) k args mem ctx) :=
  mergeJumpOrderLoop_sim fuel doneFns (hotFuncOrder p.funcs) p args mem ctx
private theorem slowExitAt_cases {p q : Program} {fi : FunId} (h : slowExitAt p fi = some q) :
    (∃ plan, checkProgramWithPlan p q plan = true) ∧ checkFuncWf q fi = true ∧
      ∀ fj, fj ≠ fi → q.funcs[fj]? = p.funcs[fj]? := by
  unfold slowExitAt at h
  split at h
  · cases h
  · rename_i F hF
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i G _
        split at h
        · cases h
        · split at h
          · rename_i hcond
            cases h
            rw [Bool.and_eq_true] at hcond
            exact ⟨⟨_, checkProgramWithPlan_setFunc hF hcond.2⟩, hcond.1, fun fj hne => by
              simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩
          · cases h

theorem slowExitStep_wellFormed {p : Program} {fi : FunId} (hwf : p.wellFormed = true) :
    (slowExitStep p fi).wellFormed = true := by
  unfold slowExitStep
  cases h : slowExitAt p fi with
  | none => exact hwf
  | some q =>
      dsimp only
      split
      · exact hwf
      · obtain ⟨⟨_, hc⟩, hfw, hoth⟩ := slowExitAt_cases h
        split
        · exact mergeJumpAt_wellFormed (runLocalAt_wellFormed
            (wellFormed_of_sameIfaceAt hwf ⟨sameIface_of_checkProgramWithPlan hc, hoth⟩ hfw))
        · exact hwf

theorem slowExitStep_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (slowExitStep p fi) k args mem ctx) := by
  unfold slowExitStep
  cases h : slowExitAt p fi with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some q =>
      dsimp only
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · obtain ⟨⟨_, hc⟩, _, _⟩ := slowExitAt_cases h
        split
        · exact sim_eq_comp (eval_mono _ args mem ctx) (checkProgramWithPlan_sim hc args mem ctx)
            (sim_eq_comp (eval_mono _ args mem ctx) (runLocalAt_sim q fi args mem ctx)
              (mergeJumpAt_sim (runLocalAt q fi) fi args mem ctx))
        · exact Sem.Sim.refl (fun _ => rfl) _

theorem slowExitPass_wellFormed : ∀ (fis : List FunId) {p : Program},
    p.wellFormed = true → (slowExitPass fis p).wellFormed = true
  | [], _, hwf => hwf
  | _ :: fis, _, hwf => slowExitPass_wellFormed fis (slowExitStep_wellFormed hwf)

theorem slowExitPass_sim : ∀ (fis : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (slowExitPass fis p) k args mem ctx)
  | [], _, _, _, _ => Sem.Sim.refl (fun _ => rfl) _
  | fi :: fis, p, args, mem, ctx =>
      sim_eq_comp (eval_mono _ args mem ctx) (slowExitStep_sim p fi args mem ctx)
        (slowExitPass_sim fis (slowExitStep p fi) args mem ctx)
theorem tailLoopAt_wellFormed {p : Program} {fi : FunId} (hwf : p.wellFormed = true) :
    (tailLoopAt p fi).wellFormed = true := by
  unfold tailLoopAt
  split
  · exact hwf
  · rename_i F hF
    split
    · exact hwf
    · split
      · exact hwf
      · rename_i G _
        dsimp only
        split
        · rename_i hcond
          rw [Bool.and_eq_true] at hcond
          have hcp := checkProgramWithPlan_setFuncSelf hF (checkSummaries_empty p) hcond.2
          exact mergeJumpAt_wellFormed (runLocalAt_wellFormed
            (wellFormed_of_sameIfaceAt hwf
              ⟨sameIface_of_checkProgramWithPlan hcp, fun fj hne => by
                simp [Array.set!_eq_setIfInBounds, Ne.symm hne]⟩ hcond.1))
        · exact hwf

theorem tailLoopAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (tailLoopAt p fi) k args mem ctx) := by
  unfold tailLoopAt
  split
  · exact Sem.Sim.refl (fun _ => rfl) _
  · rename_i F hF
    split
    · exact Sem.Sim.refl (fun _ => rfl) _
    · split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · rename_i G _
        dsimp only
        split
        · rename_i hcond
          rw [Bool.and_eq_true] at hcond
          have hcp := checkProgramWithPlan_setFuncSelf hF (checkSummaries_empty p) hcond.2
          exact sim_eq_comp (eval_mono _ args mem ctx) (checkProgramWithPlan_sim hcp args mem ctx)
            (sim_eq_comp (eval_mono _ args mem ctx) (runLocalAt_sim _ fi args mem ctx)
              (mergeJumpAt_sim _ fi args mem ctx))
        · exact Sem.Sim.refl (fun _ => rfl) _

theorem tailLoopPass_wellFormed : ∀ (fis : List FunId) {p : Program},
    p.wellFormed = true → (tailLoopPass fis p).wellFormed = true
  | [], _, hwf => hwf
  | _ :: fis, _, hwf => tailLoopPass_wellFormed fis (tailLoopAt_wellFormed hwf)

theorem tailLoopPass_sim : ∀ (fis : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (tailLoopPass fis p) k args mem ctx)
  | [], _, _, _, _ => Sem.Sim.refl (fun _ => rfl) _
  | fi :: fis, p, args, mem, ctx =>
      sim_eq_comp (eval_mono _ args mem ctx) (tailLoopAt_sim p fi args mem ctx)
        (tailLoopPass_sim fis (tailLoopAt p fi) args mem ctx)

theorem sinkLoadSite_sameIfaceAt {p q : Program} {fi : FunId} {b pos : Nat}
    {x : VReg} {w : Width} {ext : Ext} {addr : Addr} {t1 : Label} {inSub1 : Array Bool}
    {t2? : Option (Label × VReg)} {inSub2 : Array Bool}
    (h : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 = some q) :
    SameIfaceAt p q fi := by
  unfold sinkLoadSite at h
  cases hpfi : p.funcs[fi]? with
  | none => simp [hpfi] at h
  | some F =>
      simp only [hpfi] at h
      split at h
      · cases h; exact sameIfaceAt_of_set hpfi rfl rfl rfl
      · cases h

private theorem sinkLoadFuncLoop_sameIfaceAt : ∀ (fuel : Nat) (p : Program) (fi : FunId),
    SameIfaceAt p (sinkLoadFuncLoop fuel p fi) fi
  | 0, p, fi => SameIfaceAt.refl p fi
  | fuel + 1, p, fi => by
      unfold sinkLoadFuncLoop
      split
      · exact SameIfaceAt.refl p fi
      · split
        · exact SameIfaceAt.refl p fi
        · rename_i _ b pos x w ext addr t1 inSub1 t2? inSub2 _
          cases hs : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 with
          | none => exact SameIfaceAt.refl p fi
          | some p1 =>
              exact (sinkLoadSite_sameIfaceAt hs).trans (sinkLoadFuncLoop_sameIfaceAt fuel p1 fi)

theorem sinkLoadFuncLoop_sim : ∀ (fuel : Nat) (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (sinkLoadFuncLoop fuel p fi) k args mem ctx)
  | 0, p, _, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, p, fi, args, mem, ctx => by
      unfold sinkLoadFuncLoop
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · split
        · exact Sem.Sim.refl (fun _ => rfl) _
        · rename_i _ b pos x w ext addr t1 inSub1 t2? inSub2 _
          cases hs : sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 with
          | none => exact Sem.Sim.refl (fun _ => rfl) _
          | some p1 =>
              exact sim_eq_comp (eval_mono _ args mem ctx)
                (sinkLoadSite_sim hs args mem ctx)
                (sinkLoadFuncLoop_sim fuel p1 fi args mem ctx)

private theorem sinkLoadAt_sameIfaceAt (p : Program) (fi : FunId) :
    SameIfaceAt p (sinkLoadAt p fi) fi := by
  unfold sinkLoadAt; dsimp only
  split
  · exact SameIfaceAt.refl p fi
  · split
    · exact ((sinkLoadFuncLoop_sameIfaceAt sinkLoadFuel p fi).trans (runLocalAt_sameIfaceAt _ fi)).trans
        (mergeJumpOnlyAt_sameIfaceAt _ fi)
    · exact SameIfaceAt.refl p fi

theorem sinkLoadAt_wellFormed {p : Program} {fi : FunId} (hwf : p.wellFormed = true) :
    (sinkLoadAt p fi).wellFormed = true := by
  unfold sinkLoadAt; dsimp only
  split
  · exact hwf
  · split
    · rename_i hchk
      exact wellFormed_of_sameIfaceAt hwf
        (((sinkLoadFuncLoop_sameIfaceAt sinkLoadFuel p fi).trans (runLocalAt_sameIfaceAt _ fi)).trans
          (mergeJumpOnlyAt_sameIfaceAt _ fi)) hchk
    · exact hwf

theorem sinkLoadAt_sim (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (sinkLoadAt p fi) k args mem ctx) := by
  unfold sinkLoadAt; dsimp only
  split
  · exact Sem.Sim.refl (fun _ => rfl) _
  · split
    · exact sim_eq_comp (eval_mono _ args mem ctx)
        (sim_eq_comp (eval_mono _ args mem ctx)
          (sinkLoadFuncLoop_sim sinkLoadFuel p fi args mem ctx)
          (runLocalAt_sim _ fi args mem ctx))
        (mergeJumpOnlyAt_sim _ fi args mem ctx)
    · exact Sem.Sim.refl (fun _ => rfl) _

private theorem sinkLoadOrderLoop_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (sinkLoadOrderLoop fuel doneFns order p).wellFormed = true
  | _, _, [], _, hwf => hwf
  | 0, _, _ :: _, _, hwf => hwf
  | fuel + 1, doneFns, fi :: rest, p, hwf => by
      unfold sinkLoadOrderLoop
      split
      · exact sinkLoadOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
      · cases p.funcs[fi]? with
        | none => exact sinkLoadOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
        | some F =>
            dsimp only
            split
            · exact sinkLoadOrderLoop_wellFormed fuel (doneFns.insert fi) rest (sinkLoadAt_wellFormed hwf)
            · exact sinkLoadOrderLoop_wellFormed (fuel + 1) doneFns rest hwf

theorem sinkLoadPassLoop_wellFormed (fuel : Nat) (doneFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (sinkLoadPassLoop fuel doneFns p).wellFormed = true :=
  sinkLoadOrderLoop_wellFormed fuel doneFns (hotFuncOrder p.funcs) hwf

private theorem sinkLoadOrderLoop_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (sinkLoadOrderLoop fuel doneFns order p) k args mem ctx)
  | _, _, [], p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | 0, _, _ :: _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, doneFns, fi :: rest, p, args, mem, ctx => by
      unfold sinkLoadOrderLoop
      split
      · exact sinkLoadOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
      · cases p.funcs[fi]? with
        | none => exact sinkLoadOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
        | some F =>
            dsimp only
            split
            · exact sim_eq_comp (eval_mono _ args mem ctx)
                (sinkLoadAt_sim p fi args mem ctx)
                (sinkLoadOrderLoop_sim fuel (doneFns.insert fi) rest (sinkLoadAt p fi) args mem ctx)
            · exact sinkLoadOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx

theorem sinkLoadPassLoop_sim (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (sinkLoadPassLoop fuel doneFns p) k args mem ctx) :=
  sinkLoadOrderLoop_sim fuel doneFns (hotFuncOrder p.funcs) p args mem ctx

private theorem inlineTailOrderLoop_wellFormed (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (inlineTailOrderLoop deny fuel skipFns order p).wellFormed = true
  | 0, _, _, _, hwf => hwf
  | fuel + 1, skipFns, order, p, hwf => by
      unfold inlineTailOrderLoop
      cases nextTailHelperInOrder p deny skipFns order with
      | none => exact hwf
      | some x =>
          rcases x with ⟨fi, blk, rest⟩
          dsimp only
          split
          · exact inlineTailOrderLoop_wellFormed deny fuel skipFns (fi :: rest)
              (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                (acceptFuncStep_wellFormed hwf fun _ h => inlineTailSite_sameIfaceAt h)))
          · exact inlineTailOrderLoop_wellFormed deny fuel (skipFns.insert fi) rest hwf

private theorem inlineTailLoopWith_wellFormed (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    {p : Program} (hwf : p.wellFormed = true) :
    (inlineTailLoopWith deny fuel skipFns p).wellFormed = true :=
  inlineTailOrderLoop_wellFormed deny fuel skipFns (hotFuncOrder p.funcs) hwf

theorem inlineTailLoop_wellFormed (deny : CopyDeny) (fuel : Nat) {p : Program}
    (hwf : p.wellFormed = true) : (inlineTailLoop deny fuel p).wellFormed = true :=
  inlineTailLoopWith_wellFormed deny fuel .leaf hwf

private theorem inlineTailOrderLoop_sim (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineTailOrderLoop deny fuel skipFns order p) k args mem ctx)
  | 0, _, _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, skipFns, order, p, args, mem, ctx => by
      unfold inlineTailOrderLoop
      cases nextTailHelperInOrder p deny skipFns order with
      | none => exact sim_refl_clock (eval_mono p args mem ctx) (inlineClock_ge (fuel + 1))
      | some x =>
          rcases x with ⟨fi, blk, rest⟩
          dsimp only
          split
          · have h1 := acceptFuncStep_sim (fi := fi) (q? := inlineTailSite p fi blk)
              (f := fun k => 2 * k + 1) (fun k => by omega)
              fun _ h => inlineTailSite_sim h args mem ctx
            have h2 := runLocalAt_sim (acceptFuncStep p fi (inlineTailSite p fi blk)).1 fi args mem ctx
            have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (inlineTailSite p fi blk)).1 fi) fi args mem ctx
            have h3 := inlineTailOrderLoop_sim deny fuel skipFns (fi :: rest)
              (mergeJumpAt (runLocalAt (acceptFuncStep p fi (inlineTailSite p fi blk)).1 fi) fi) args mem ctx
            exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock, id]; exact Nat.le_refl _)
              (sim_eq_comp (eval_mono _ args mem ctx) h1
                (sim_eq_comp (eval_mono _ args mem ctx) h2
                  (sim_eq_comp (eval_mono _ args mem ctx) h2m h3)))
          · exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock]; omega)
              (inlineTailOrderLoop_sim deny fuel (skipFns.insert fi) rest p args mem ctx)

private theorem inlineTailLoopWith_sim (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineTailLoopWith deny fuel skipFns p) k args mem ctx) :=
  inlineTailOrderLoop_sim deny fuel skipFns (hotFuncOrder p.funcs) p args mem ctx

theorem inlineTailLoop_sim (deny : CopyDeny) (fuel : Nat) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineTailLoop deny fuel p) k args mem ctx) :=
  inlineTailLoopWith_sim deny fuel .leaf p args mem ctx

private theorem inlineHelpersOrderLoop_wellFormed (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (inlineHelpersOrderLoop deny fuel skipFns order p).wellFormed = true
  | 0, _, _, _, hwf => hwf
  | fuel + 1, skipFns, order, p, hwf => by
      unfold inlineHelpersOrderLoop
      cases nextHelperCallInOrder p deny skipFns order with
      | none => exact hwf
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · exact inlineHelpersOrderLoop_wellFormed deny fuel skipFns (fi :: rest)
              (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                (acceptFuncStep_wellFormed hwf fun _ h => inlineCallSite_sameIfaceAt h)))
          · exact inlineHelpersOrderLoop_wellFormed deny fuel (skipFns.insert fi) rest hwf

private theorem inlineHelpersLoopWith_wellFormed (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    {p : Program} (hwf : p.wellFormed = true) :
    (inlineHelpersLoopWith deny fuel skipFns p).wellFormed = true :=
  inlineHelpersOrderLoop_wellFormed deny fuel skipFns (hotFuncOrder p.funcs) hwf

theorem inlineHelpersLoop_wellFormed (deny : CopyDeny) (fuel : Nat) {p : Program}
    (hwf : p.wellFormed = true) : (inlineHelpersLoop deny fuel p).wellFormed = true :=
  inlineHelpersLoopWith_wellFormed deny fuel .leaf hwf

private theorem inlineHelpersOrderLoop_sim (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineHelpersOrderLoop deny fuel skipFns order p) k args mem ctx)
  | 0, _, _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, skipFns, order, p, args, mem, ctx => by
      unfold inlineHelpersOrderLoop
      cases nextHelperCallInOrder p deny skipFns order with
      | none => exact sim_refl_clock (eval_mono p args mem ctx) (inlineClock_ge (fuel + 1))
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · have h1 := acceptFuncStep_sim (fi := fi) (q? := inlineCallSite p fi blk pos)
              (f := fun k => 2 * k + 1) (fun k => by omega)
              fun _ h => inlineCallSite_sim h args mem ctx
            have h2 := runLocalAt_sim (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi args mem ctx
            have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi) fi args mem ctx
            have h3 := inlineHelpersOrderLoop_sim deny fuel skipFns (fi :: rest)
              (mergeJumpAt (runLocalAt (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi) fi) args mem ctx
            exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock, id]; exact Nat.le_refl _)
              (sim_eq_comp (eval_mono _ args mem ctx) h1
                (sim_eq_comp (eval_mono _ args mem ctx) h2
                  (sim_eq_comp (eval_mono _ args mem ctx) h2m h3)))
          · exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock]; omega)
              (inlineHelpersOrderLoop_sim deny fuel (skipFns.insert fi) rest p args mem ctx)

private theorem inlineHelpersLoopWith_sim (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineHelpersLoopWith deny fuel skipFns p) k args mem ctx) :=
  inlineHelpersOrderLoop_sim deny fuel skipFns (hotFuncOrder p.funcs) p args mem ctx

theorem inlineHelpersLoop_sim (deny : CopyDeny) (fuel : Nat) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineHelpersLoop deny fuel p) k args mem ctx) :=
  inlineHelpersLoopWith_sim deny fuel .leaf p args mem ctx

private theorem versionOddFuncOrderLoop_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (versionOddFuncOrderLoop fuel doneFns order p).wellFormed = true
  | _, _, [], _, hwf => hwf
  | 0, _, _ :: _, _, hwf => hwf
  | fuel + 1, doneFns, fi :: rest, p, hwf => by
      unfold versionOddFuncOrderLoop
      split
      · exact versionOddFuncOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
      · cases p.funcs[fi]? with
        | none => exact versionOddFuncOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
        | some F =>
            dsimp only
            cases findVersionOddFuncSiteIn p fi F with
            | none => exact versionOddFuncOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
            | some oddParams =>
                dsimp only
                split
                · split
                  · exact versionOddFuncOrderLoop_wellFormed fuel (doneFns.insert fi) rest
                      (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                        (acceptFuncStep_wellFormed hwf fun _ h => versionOddFuncSite_sameIfaceAt h)))
                  · exact versionOddFuncOrderLoop_wellFormed fuel (doneFns.insert fi) rest hwf
                · exact versionOddFuncOrderLoop_wellFormed (fuel + 1) doneFns rest hwf

theorem versionOddFuncLoop_wellFormed (fuel : Nat) (doneFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (versionOddFuncLoop fuel doneFns p).wellFormed = true :=
  versionOddFuncOrderLoop_wellFormed fuel doneFns (hotFuncOrder p.funcs) hwf

private theorem versionOddFuncOrderLoop_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (versionOddFuncOrderLoop fuel doneFns order p) k args mem ctx)
  | _, _, [], p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | 0, _, _ :: _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, doneFns, fi :: rest, p, args, mem, ctx => by
      unfold versionOddFuncOrderLoop
      split
      · exact versionOddFuncOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
      · cases p.funcs[fi]? with
        | none => exact versionOddFuncOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
        | some F =>
            dsimp only
            cases findVersionOddFuncSiteIn p fi F with
            | none => exact versionOddFuncOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
            | some oddParams =>
                dsimp only
                split
                · split
                  · have h1 := acceptFuncStep_sim (fi := fi) (q? := versionOddFuncSite p fi oddParams)
                      (f := id) (fun _ => Nat.le_refl _)
                      fun _ h => versionOddFuncSite_sim h args mem ctx
                    have h2 := runLocalAt_sim (acceptFuncStep p fi (versionOddFuncSite p fi oddParams)).1 fi args mem ctx
                    have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (versionOddFuncSite p fi oddParams)).1 fi) fi args mem ctx
                    have h3 := versionOddFuncOrderLoop_sim fuel (doneFns.insert fi) rest
                      (mergeJumpAt (runLocalAt (acceptFuncStep p fi (versionOddFuncSite p fi oddParams)).1 fi) fi) args mem ctx
                    exact sim_eq_comp (eval_mono _ args mem ctx) h1
                      (sim_eq_comp (eval_mono _ args mem ctx) h2
                        (sim_eq_comp (eval_mono _ args mem ctx) h2m h3))
                  · exact versionOddFuncOrderLoop_sim fuel (doneFns.insert fi) rest p args mem ctx
                · exact versionOddFuncOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx

theorem versionOddFuncLoop_sim (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (versionOddFuncLoop fuel doneFns p) k args mem ctx) :=
  versionOddFuncOrderLoop_sim fuel doneFns (hotFuncOrder p.funcs) p args mem ctx

private theorem versionOddOrderLoop_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (versionOddOrderLoop fuel doneFns order p).wellFormed = true
  | _, _, [], _, hwf => hwf
  | 0, _, _ :: _, _, hwf => hwf
  | fuel + 1, doneFns, fi :: rest, p, hwf => by
      unfold versionOddOrderLoop
      split
      · exact versionOddOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
      · cases p.funcs[fi]? with
        | none => exact versionOddOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact versionOddOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
            | some site =>
                dsimp only
                split
                · exact versionOddOrderLoop_wellFormed fuel (doneFns.insert fi) rest
                    (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                      (acceptFuncStep_wellFormed hwf fun _ h' => versionOddLoopSite_sameIfaceAt h')))
                · exact versionOddOrderLoop_wellFormed fuel (doneFns.insert fi) rest hwf

theorem versionOddLoop_wellFormed (fuel : Nat) (doneFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (versionOddLoop fuel doneFns p).wellFormed = true :=
  versionOddOrderLoop_wellFormed fuel doneFns (hotFuncOrder p.funcs) hwf

private theorem versionOddOrderLoop_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (versionOddOrderLoop fuel doneFns order p) k args mem ctx)
  | _, _, [], p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | 0, _, _ :: _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, doneFns, fi :: rest, p, args, mem, ctx => by
      unfold versionOddOrderLoop
      split
      · exact versionOddOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
      · cases p.funcs[fi]? with
        | none => exact versionOddOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact versionOddOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
            | some site =>
                dsimp only
                split
                · have h1 := acceptFuncStep_sim (fi := fi) (q? := versionOddLoopSite p fi site.1 site.2.1 site.2.2)
                    (f := id) (fun _ => Nat.le_refl _)
                    fun _ h' => versionOddLoopSite_sim h' args mem ctx
                  have h2 := runLocalAt_sim (acceptFuncStep p fi (versionOddLoopSite p fi site.1 site.2.1 site.2.2)).1 fi args mem ctx
                  have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (versionOddLoopSite p fi site.1 site.2.1 site.2.2)).1 fi) fi args mem ctx
                  have h3 := versionOddOrderLoop_sim fuel (doneFns.insert fi) rest
                    (mergeJumpAt (runLocalAt (acceptFuncStep p fi (versionOddLoopSite p fi site.1 site.2.1 site.2.2)).1 fi) fi) args mem ctx
                  exact sim_eq_comp (eval_mono _ args mem ctx) h1
                    (sim_eq_comp (eval_mono _ args mem ctx) h2
                      (sim_eq_comp (eval_mono _ args mem ctx) h2m h3))
                · exact versionOddOrderLoop_sim fuel (doneFns.insert fi) rest p args mem ctx

theorem versionOddLoop_sim (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (versionOddLoop fuel doneFns p) k args mem ctx) :=
  versionOddOrderLoop_sim fuel doneFns (hotFuncOrder p.funcs) p args mem ctx

private theorem ifConvFuncLoop_sameIfaceAt : ∀ (fuel : Nat) (p : Program) (fi : FunId),
    SameIfaceAt p (ifConvFuncLoop fuel p fi) fi
  | 0, p, fi => SameIfaceAt.refl p fi
  | fuel + 1, p, fi => by
      unfold ifConvFuncLoop
      split
      · exact SameIfaceAt.refl p fi
      · split
        · exact SameIfaceAt.refl p fi
        · rename_i b _
          cases h : ifConvDiamondSite p fi b with
          | none => exact SameIfaceAt.refl p fi
          | some p1 =>
              exact ((ifConvDiamondSite_sameIfaceAt h).trans (runCompactAt_sameIfaceAt p1 fi)).trans
                (ifConvFuncLoop_sameIfaceAt fuel (runCompactAt p1 fi) fi)

private theorem ifConvFuncLoop_sim : ∀ (fuel : Nat) (p : Program) (fi : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (ifConvFuncLoop fuel p fi) k args mem ctx)
  | 0, p, _, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, p, fi, args, mem, ctx => by
      unfold ifConvFuncLoop
      split
      · exact Sem.Sim.refl (fun _ => rfl) _
      · split
        · exact Sem.Sim.refl (fun _ => rfl) _
        · rename_i b _
          cases h : ifConvDiamondSite p fi b with
          | none => exact Sem.Sim.refl (fun _ => rfl) _
          | some p1 =>
              exact sim_eq_comp (eval_mono _ args mem ctx)
                (sim_eq_comp (eval_mono _ args mem ctx)
                  (ifConvDiamondSite_sim h args mem ctx)
                  (runCompactAt_sim p1 fi args mem ctx))
                (ifConvFuncLoop_sim fuel (runCompactAt p1 fi) fi args mem ctx)

private theorem ifConvDiamondStep_sameIfaceAt (p : Program) (fi : FunId) (b : Label) :
    SameIfaceAt p (ifConvDiamondStep p fi b).1 fi := by
  unfold ifConvDiamondStep
  cases h : ifConvDiamondSite p fi b with
  | none => exact SameIfaceAt.refl p fi
  | some q0 =>
      dsimp only
      have hloop := ((ifConvDiamondSite_sameIfaceAt h).trans (runCompactAt_sameIfaceAt q0 fi)).trans
        (ifConvFuncLoop_sameIfaceAt ifConvFuel (runCompactAt q0 fi) fi)
      generalize ifConvFuncLoop ifConvFuel (runCompactAt q0 fi) fi = q1 at hloop ⊢
      have hpr := hloop.trans (runPruneAt_sameIfaceAt q1 fi)
      generalize runPruneAt q1 fi = q1p at hpr ⊢
      have hm1 := hpr.trans (mergeJumpOnlyAt_sameIfaceAt q1p fi)
      generalize mergeJumpOnlyAt q1p fi = q1m at hm1 ⊢
      have hloc := hm1.trans (runLocalAt_sameIfaceAt q1m fi)
      generalize runLocalAt q1m fi = q1l at hloc ⊢
      have hm2 := hloc.trans (mergeJumpOnlyAt_sameIfaceAt q1l fi)
      generalize mergeJumpOnlyAt q1l fi = q1m2 at hm2 ⊢
      split
      · exact hm2.trans (runCompactAt_sameIfaceAt q1m2 fi)
      · exact SameIfaceAt.refl p fi

theorem ifConvDiamondStep_wellFormed {p : Program} {fi : FunId} {b : Label}
    (hwf : p.wellFormed = true) : (ifConvDiamondStep p fi b).1.wellFormed = true := by
  unfold ifConvDiamondStep
  cases h : ifConvDiamondSite p fi b with
  | none => exact hwf
  | some q0 =>
      dsimp only
      have hloop := ((ifConvDiamondSite_sameIfaceAt h).trans (runCompactAt_sameIfaceAt q0 fi)).trans
        (ifConvFuncLoop_sameIfaceAt ifConvFuel (runCompactAt q0 fi) fi)
      generalize ifConvFuncLoop ifConvFuel (runCompactAt q0 fi) fi = q1 at hloop ⊢
      have hpr := hloop.trans (runPruneAt_sameIfaceAt q1 fi)
      generalize runPruneAt q1 fi = q1p at hpr ⊢
      have hm1 := hpr.trans (mergeJumpOnlyAt_sameIfaceAt q1p fi)
      generalize mergeJumpOnlyAt q1p fi = q1m at hm1 ⊢
      have hloc := hm1.trans (runLocalAt_sameIfaceAt q1m fi)
      generalize runLocalAt q1m fi = q1l at hloc ⊢
      have hm2 := hloc.trans (mergeJumpOnlyAt_sameIfaceAt q1l fi)
      generalize mergeJumpOnlyAt q1l fi = q1m2 at hm2 ⊢
      split
      · rename_i hchk
        exact wellFormed_of_sameIfaceAt hwf (hm2.trans (runCompactAt_sameIfaceAt q1m2 fi)) hchk
      · exact hwf

theorem ifConvDiamondStep_sim (p : Program) (fi : FunId) (b : Label)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (ifConvDiamondStep p fi b).1 k args mem ctx) := by
  unfold ifConvDiamondStep
  cases h : ifConvDiamondSite p fi b with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some q0 =>
      dsimp only
      have hs1 := sim_eq_comp (eval_mono _ args mem ctx)
        (sim_eq_comp (eval_mono _ args mem ctx)
          (ifConvDiamondSite_sim h args mem ctx)
          (runCompactAt_sim q0 fi args mem ctx))
        (ifConvFuncLoop_sim ifConvFuel (runCompactAt q0 fi) fi args mem ctx)
      generalize ifConvFuncLoop ifConvFuel (runCompactAt q0 fi) fi = q1 at hs1 ⊢
      have hs2 := sim_eq_comp (eval_mono _ args mem ctx) hs1 (runPruneAt_sim q1 fi args mem ctx)
      generalize runPruneAt q1 fi = q1p at hs2 ⊢
      have hs3 := sim_eq_comp (eval_mono _ args mem ctx) hs2 (mergeJumpOnlyAt_sim q1p fi args mem ctx)
      generalize mergeJumpOnlyAt q1p fi = q1m at hs3 ⊢
      have hs4 := sim_eq_comp (eval_mono _ args mem ctx) hs3 (runLocalAt_sim q1m fi args mem ctx)
      generalize runLocalAt q1m fi = q1l at hs4 ⊢
      have hs5 := sim_eq_comp (eval_mono _ args mem ctx) hs4 (mergeJumpOnlyAt_sim q1l fi args mem ctx)
      generalize mergeJumpOnlyAt q1l fi = q1m2 at hs5 ⊢
      split
      · exact sim_eq_comp (eval_mono _ args mem ctx) hs5 (runCompactAt_sim q1m2 fi args mem ctx)
      · exact Sem.Sim.refl (fun _ => rfl) _

private theorem ifConvOrderLoop_wellFormed :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (ifConvOrderLoop fuel skipFns order p).wellFormed = true
  | 0, _, _, _, hwf => hwf
  | fuel + 1, skipFns, order, p, hwf => by
      unfold ifConvOrderLoop
      cases nextIfConvInOrder p skipFns order with
      | none => exact hwf
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          split
          · exact ifConvOrderLoop_wellFormed fuel skipFns (fi :: rest) (ifConvDiamondStep_wellFormed hwf)
          · exact ifConvOrderLoop_wellFormed fuel (skipFns.insert fi) rest hwf

theorem ifConvLoop_wellFormed (fuel : Nat) (skipFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (ifConvLoop fuel skipFns p).wellFormed = true :=
  ifConvOrderLoop_wellFormed fuel skipFns (hotFuncOrder p.funcs) hwf

private theorem ifConvOrderLoop_sim :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (ifConvOrderLoop fuel skipFns order p) k args mem ctx)
  | 0, _, _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, skipFns, order, p, args, mem, ctx => by
      unfold ifConvOrderLoop
      cases nextIfConvInOrder p skipFns order with
      | none => exact Sem.Sim.refl (fun _ => rfl) _
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          split
          · have h1 := ifConvDiamondStep_sim p fi b args mem ctx
            have h2 := ifConvOrderLoop_sim fuel skipFns (fi :: rest) (ifConvDiamondStep p fi b).1 args mem ctx
            exact sim_eq_comp (eval_mono _ args mem ctx) h1 h2
          · exact ifConvOrderLoop_sim fuel (skipFns.insert fi) rest p args mem ctx

theorem ifConvLoop_sim (fuel : Nat) (skipFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => eval p k args mem ctx)
      (fun k => eval (ifConvLoop fuel skipFns p) k args mem ctx) :=
  ifConvOrderLoop_sim fuel skipFns (hotFuncOrder p.funcs) p args mem ctx

private theorem inlineSelfOrderLoop_wellFormed :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (inlineSelfOrderLoop fuel counts skipFns order p).wellFormed = true
  | 0, _, _, _, _, hwf => hwf
  | fuel + 1, counts, skipFns, order, p, hwf => by
      unfold inlineSelfOrderLoop
      cases nextSelfCallInOrder p counts skipFns order with
      | none => exact hwf
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · exact inlineSelfOrderLoop_wellFormed fuel (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest)
              (slowExitStep_wellFormed (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                (acceptFuncStep_wellFormed hwf fun _ h => inlineCallSite_sameIfaceAt h))))
          · exact inlineSelfOrderLoop_wellFormed fuel counts (skipFns.insert fi) rest hwf

private theorem inlineSelfLoopWith_wellFormed (fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) {p : Program} (hwf : p.wellFormed = true) :
    (inlineSelfLoopWith fuel counts skipFns p).wellFormed = true :=
  inlineSelfOrderLoop_wellFormed fuel counts skipFns (hotFuncOrder p.funcs) hwf

theorem inlineSelfLoop_wellFormed (fuel : Nat) (counts : Src.NatMap Nat) {p : Program}
    (hwf : p.wellFormed = true) : (inlineSelfLoop fuel counts p).wellFormed = true :=
  inlineSelfLoopWith_wellFormed fuel counts .leaf hwf

private theorem inlineSelfOrderLoop_sim :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineSelfOrderLoop fuel counts skipFns order p) k args mem ctx)
  | 0, _, _, _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, counts, skipFns, order, p, args, mem, ctx => by
      unfold inlineSelfOrderLoop
      cases nextSelfCallInOrder p counts skipFns order with
      | none => exact sim_refl_clock (eval_mono p args mem ctx) (inlineClock_ge (fuel + 1))
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · have h1 := acceptFuncStep_sim (fi := fi) (q? := inlineCallSite p fi blk pos)
              (f := fun k => 2 * k + 1) (fun k => by omega)
              fun _ h => inlineCallSite_sim h args mem ctx
            have h2 := runLocalAt_sim (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi args mem ctx
            have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi) fi args mem ctx
            have h2s := slowExitStep_sim (mergeJumpAt (runLocalAt (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi) fi) fi args mem ctx
            have h3 := inlineSelfOrderLoop_sim fuel (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest)
              (slowExitStep (mergeJumpAt (runLocalAt (acceptFuncStep p fi (inlineCallSite p fi blk pos)).1 fi) fi) fi) args mem ctx
            exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock, id]; exact Nat.le_refl _)
              (sim_eq_comp (eval_mono _ args mem ctx) h1
                (sim_eq_comp (eval_mono _ args mem ctx) h2
                  (sim_eq_comp (eval_mono _ args mem ctx) h2m
                    (sim_eq_comp (eval_mono _ args mem ctx) h2s h3))))
          · exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [inlineClock]; omega)
              (inlineSelfOrderLoop_sim fuel counts (skipFns.insert fi) rest p args mem ctx)

private theorem inlineSelfLoopWith_sim (fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineSelfLoopWith fuel counts skipFns p) k args mem ctx) :=
  inlineSelfOrderLoop_sim fuel counts skipFns (hotFuncOrder p.funcs) p args mem ctx

theorem inlineSelfLoop_sim (fuel : Nat) (counts : Src.NatMap Nat) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (inlineClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (inlineSelfLoop fuel counts p) k args mem ctx) :=
  inlineSelfLoopWith_sim fuel counts .leaf p args mem ctx

private theorem unrollOrderLoop_wellFormed :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) {p : Program},
    p.wellFormed = true → (unrollOrderLoop fuel doneFns order p).wellFormed = true
  | _, _, [], _, hwf => hwf
  | 0, _, _ :: _, _, hwf => hwf
  | fuel + 1, doneFns, fi :: rest, p, hwf => by
      unfold unrollOrderLoop
      split
      · exact unrollOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
      · cases p.funcs[fi]? with
        | none => exact unrollOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact unrollOrderLoop_wellFormed (fuel + 1) doneFns rest hwf
            | some hU =>
                dsimp only
                split
                · split
                  · exact unrollOrderLoop_wellFormed fuel (doneFns.insert fi) rest
                      (mergeJumpAt_wellFormed (runLocalAt_wellFormed
                        (acceptFuncStep_wellFormed hwf fun _ h' => unrollLoopSite_sameIfaceAt h')))
                  · exact unrollOrderLoop_wellFormed fuel (doneFns.insert fi) rest hwf
                · exact unrollOrderLoop_wellFormed fuel (doneFns.insert fi) rest hwf

theorem unrollLoop_wellFormed (fuel : Nat) (doneFns : Src.NatSet) {p : Program}
    (hwf : p.wellFormed = true) : (unrollLoop fuel doneFns p).wellFormed = true :=
  unrollOrderLoop_wellFormed fuel doneFns (hotFuncOrder p.funcs) hwf

private theorem unrollOrderLoop_sim :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word),
    Sem.Sim Eq (unrollClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (unrollOrderLoop fuel doneFns order p) k args mem ctx)
  | fuel, _, [], p, args, mem, ctx => sim_refl_clock (eval_mono p args mem ctx) (unrollClock_ge fuel)
  | 0, _, _ :: _, p, args, mem, ctx => Sem.Sim.refl (fun _ => rfl) _
  | fuel + 1, doneFns, fi :: rest, p, args, mem, ctx => by
      unfold unrollOrderLoop
      split
      · exact unrollOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
      · cases p.funcs[fi]? with
        | none => exact unrollOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact unrollOrderLoop_sim (fuel + 1) doneFns rest p args mem ctx
            | some hU =>
                dsimp only
                split
                · rename_i hUb
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hUb
                  obtain ⟨hU1, hU4⟩ := hUb
                  split
                  · have h1 := acceptFuncStep_sim (fi := fi) (q? := unrollLoopSite p fi hU.1 hU.2)
                      (f := fun k => 4 * k + 3) (fun k => by omega)
                      fun _ h' => sim_clock_le (eval_mono p args mem ctx)
                        (fun k => by have := Nat.mul_le_mul_right k hU4; omega)
                        (unrollLoopSite_sim h' args mem ctx)
                    have h2 := runLocalAt_sim (acceptFuncStep p fi (unrollLoopSite p fi hU.1 hU.2)).1 fi args mem ctx
                    have h2m := mergeJumpAt_sim (runLocalAt (acceptFuncStep p fi (unrollLoopSite p fi hU.1 hU.2)).1 fi) fi args mem ctx
                    have h3 := unrollOrderLoop_sim fuel (doneFns.insert fi) rest
                      (mergeJumpAt (runLocalAt (acceptFuncStep p fi (unrollLoopSite p fi hU.1 hU.2)).1 fi) fi) args mem ctx
                    exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [unrollClock, id]; exact Nat.le_refl _)
                      (sim_eq_comp (eval_mono _ args mem ctx) h1
                        (sim_eq_comp (eval_mono _ args mem ctx) h2
                          (sim_eq_comp (eval_mono _ args mem ctx) h2m h3)))
                  · exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [unrollClock]; omega)
                      (unrollOrderLoop_sim fuel (doneFns.insert fi) rest p args mem ctx)
                · exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [unrollClock]; omega)
                    (unrollOrderLoop_sim fuel (doneFns.insert fi) rest p args mem ctx)

theorem unrollLoop_sim (fuel : Nat) (doneFns : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (unrollClock fuel)
      (fun k => eval p k args mem ctx)
      (fun k => eval (unrollLoop fuel doneFns p) k args mem ctx) :=
  unrollOrderLoop_sim fuel doneFns (hotFuncOrder p.funcs) p args mem ctx

/-- `Lir.Opt.loopStages` (`runLoopVersion`, then the jump coalescing) preserves `wellFormed`. -/
theorem loopStages_wellFormed {p : Program} (hwf : p.wellFormed = true) :
    (Lir.Opt.loopStages p).wellFormed = true := by
  unfold Lir.Opt.loopStages
  exact mergeJumpPassLoop_wellFormed _ _ (runLoopVersion_wellFormed hwf)

/-- **Clocked simulation for `Lir.Opt.loopStages`** (`Sem.Sim Eq id`). -/
theorem loopStages_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.loopStages p) k args mem ctx) := by
  unfold Lir.Opt.loopStages
  exact sim_eq_comp (eval_mono _ args mem ctx) (runLoopVersion_sim p args mem ctx)
    (mergeJumpPassLoop_sim _ _ _ args mem ctx)

/-- `Lir.Opt.postLoopStages` preserves `wellFormed`. -/
theorem postLoopStages_wellFormed (unchanged : Src.NatSet) {p : Program} (hwf : p.wellFormed = true) :
    (Lir.Opt.postLoopStages unchanged p).wellFormed = true := by
  unfold Lir.Opt.postLoopStages
  exact mergeJumpPassLoop_wellFormed _ _
    (runStripMine_wellFormed (unrollLoop_wellFormed _ _ (stripMine4Program_wellFormed hwf)))

/-- **Clocked simulation for `Lir.Opt.postLoopStages`** (`stripMine4Clock stripMine4Fuel ∘ unrollClock postUnrollFuel`). -/
theorem postLoopStages_sim (unchanged : Src.NatSet) (p : Program)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq (fun k => stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k))
      (fun k => eval p k args mem ctx)
      (fun k => eval (Lir.Opt.postLoopStages unchanged p) k args mem ctx) := by
  unfold Lir.Opt.postLoopStages
  exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [id]; exact Nat.le_refl _)
    (sim_eq_comp (eval_mono _ args mem ctx)
      (stripMine4Program_sim p args mem ctx)
      (sim_eq_comp (eval_mono _ args mem ctx)
        (unrollLoop_sim postUnrollFuel _ _ args mem ctx)
        (sim_eq_comp (eval_mono _ args mem ctx)
          (runStripMine_sim _ args mem ctx)
          (mergeJumpPassLoop_sim _ _ _ args mem ctx))))

/-- `Lir.Opt.run` preserves `Lir.Program.wellFormed`. -/
theorem run_wellFormed {p : Program} (hwf : p.wellFormed = true) (deny : CopyDeny := .leaf) :
    (Lir.Opt.run p deny).wellFormed = true := by
  unfold Lir.Opt.run
  exact postLoopStages_wellFormed _ (loopStages_wellFormed
    (sinkLoadPassLoop_wellFormed _ _ (unrollLoop_wellFormed _ _ (inlineSelfLoop_wellFormed _ _
    (ifConvLoop_wellFormed _ _ (versionOddLoop_wellFormed _ _ (tailLoopPass_wellFormed _
      (inlineHelpersLoop_wellFormed _ _ (inlineTailLoop_wellFormed _ _
        (versionOddFuncLoop_wellFormed _ _ (mergeJumpPassLoop_wellFormed _ _ (slowExitPass_wellFormed _ (runLocal_wellFormed hwf)))))))))))))

/-- **End-to-end clocked simulation for `Lir.Opt.run`** (with composed clock map `runClock`). -/
theorem run_sim (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word)
    (deny : CopyDeny := .leaf) :
    Sem.Sim Eq runClock (fun k => eval p k args mem ctx) (fun k => eval (Lir.Opt.run p deny) k args mem ctx) := by
  unfold Lir.Opt.run
  dsimp only
  let p1 := runLocal p
  let p1s := slowExitPass (List.range p.funcs.size) p1
  let p1m := mergeJumpPassLoop mergeJumpPassFuel .leaf p1s
  let p1v := versionOddFuncLoop versionOddFuncFuel .leaf p1m
  let p2 := inlineTailLoop deny tailInlineFuel p1v
  let p3 := inlineHelpersLoop deny helperInlineFuel p2
  let p3t := tailLoopPass (List.range p.funcs.size) p3
  let p4 := versionOddLoop versionOddFuel .leaf p3t
  let p5 := ifConvLoop ifConvFuel .leaf p4
  let p6 := inlineSelfLoop selfInlineFuel .leaf p5
  let p7 := unrollLoop unrollFuel .leaf p6
  let p8 := sinkLoadPassLoop sinkLoadPassFuel .leaf p7
  let p9 := loopStages p8

  have h1 := runLocal_sim p args mem ctx
  have h1s := slowExitPass_sim (List.range p.funcs.size) p1 args mem ctx
  have h1m := mergeJumpPassLoop_sim mergeJumpPassFuel .leaf p1s args mem ctx
  have h1v := versionOddFuncLoop_sim versionOddFuncFuel .leaf p1m args mem ctx
  have h2 := inlineTailLoop_sim deny tailInlineFuel p1v args mem ctx
  have h3 := inlineHelpersLoop_sim deny helperInlineFuel p2 args mem ctx
  have h3t := tailLoopPass_sim (List.range p.funcs.size) p3 args mem ctx
  have h4 := versionOddLoop_sim versionOddFuel .leaf p3t args mem ctx
  have h5 := ifConvLoop_sim ifConvFuel .leaf p4 args mem ctx
  have h6 := inlineSelfLoop_sim selfInlineFuel .leaf p5 args mem ctx
  have h7 := unrollLoop_sim unrollFuel .leaf p6 args mem ctx
  have h8 := sinkLoadPassLoop_sim sinkLoadPassFuel .leaf p7 args mem ctx
  have h9 := loopStages_sim p8 args mem ctx
  have h10 := postLoopStages_sim (sameFuncs p8 p9) p9 args mem ctx
  exact sim_clock_le (eval_mono p args mem ctx) (fun k => by simp only [runClock, id]; exact Nat.le_refl _)
    (sim_eq_comp (eval_mono _ args mem ctx) h1
      (sim_eq_comp (eval_mono _ args mem ctx) h1s
      (sim_eq_comp (eval_mono _ args mem ctx) h1m
        (sim_eq_comp (eval_mono _ args mem ctx) h1v
          (sim_eq_comp (eval_mono _ args mem ctx) h2
            (sim_eq_comp (eval_mono _ args mem ctx) h3
            (sim_eq_comp (eval_mono _ args mem ctx) h3t
              (sim_eq_comp (eval_mono _ args mem ctx) h4
                (sim_eq_comp (eval_mono _ args mem ctx) h5
                  (sim_eq_comp (eval_mono _ args mem ctx) h6
                    (sim_eq_comp (eval_mono _ args mem ctx) h7
                      (sim_eq_comp (eval_mono _ args mem ctx) h8
                        (sim_eq_comp (eval_mono _ args mem ctx) h9
                          h10)))))))))))))

/-- **End-to-end behaviour refinement for `Lir.Opt.run`.** -/
theorem run_refines (p : Program) (args : List Word) (mem : X86.Memory) (ctx : Word)
    (deny : CopyDeny := .leaf) :
    Sem.Behaviour.Refines Eq
      (Sem.behaviour fun k => eval p k args mem ctx)
      (Sem.behaviour fun k => eval (Lir.Opt.run p deny) k args mem ctx) :=
  (run_sim p args mem ctx deny).refines (eval_mono p args mem ctx) (eval_mono (Lir.Opt.run p deny) args mem ctx)

/-- External certificate replay preserves `wellFormed` and refines `Lir.eval`. -/
theorem validateCert_wellFormed {p cert q : Program} (h : validateCert p cert = .ok q) :
    q.wellFormed = true ∧ check p q = true := by
  unfold validateCert at h
  split at h
  · cases h
  · rename_i hck
    have hck' : check p cert = true := by simpa using hck
    cases hwf : cert.check with
    | error _ => rw [hwf] at h; cases h
    | ok u =>
        rw [hwf] at h; cases h
        exact ⟨by simp [Program.wellFormed, hwf, Except.toBool], hck'⟩

theorem validateCert_sim {p cert q : Program} (h : validateCert p cert = .ok q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) :=
  check_sim (validateCert_wellFormed h).2 args mem ctx

theorem validateCert_refines {p cert q : Program} (h : validateCert p cert = .ok q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Behaviour.Refines Eq
      (Sem.behaviour fun k => eval p k args mem ctx)
      (Sem.behaviour fun k => eval q k args mem ctx) :=
  check_refines (validateCert_wellFormed h).2 args mem ctx

/-! ## Multi-entry (`withMain`) and interface preservation for `Lir.Opt.run` -/

private theorem stripMine4Clock_ge : ∀ n k, k ≤ stripMine4Clock n k
  | 0, _ => Nat.le_refl _
  | n + 1, k => by simp only [stripMine4Clock]; have := stripMine4Clock_ge n k; omega

/-- `Lir.Opt.runClock` is everywhere at least the identity clock. -/
theorem runClock_ge (k : Nat) : k ≤ runClock k := by
  unfold runClock
  have h0 := unrollClock_ge postUnrollFuel k
  have h0s := stripMine4Clock_ge stripMine4Fuel (unrollClock postUnrollFuel k)
  have h1 := unrollClock_ge unrollFuel (stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k))
  have h2 := inlineClock_ge selfInlineFuel
    (unrollClock unrollFuel (stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k)))
  have h3 := inlineClock_ge helperInlineFuel
    (inlineClock selfInlineFuel
      (unrollClock unrollFuel (stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k))))
  have h4 := inlineClock_ge tailInlineFuel
    (inlineClock helperInlineFuel
      (inlineClock selfInlineFuel
        (unrollClock unrollFuel (stripMine4Clock stripMine4Fuel (unrollClock postUnrollFuel k)))))
  omega

private theorem runLocal_sameIface (p : Program) : SameIface p (runLocal p) :=
  sameIface_of_checkProgramWithPlan (runLocal_check p)

private theorem runLoopVersion_sameIface (p : Program) : SameIface p (runLoopVersion p) := by
  unfold runLoopVersion
  dsimp only
  split
  · rename_i hck
    exact sameIface_of_checkProgramWithPlan hck
  · exact SameIface.refl p

private theorem runStripMine_sameIface (p : Program) : SameIface p (runStripMine p) := by
  unfold runStripMine
  dsimp only
  split
  · rename_i hck
    exact sameIface_of_checkProgramWithPlan hck
  · exact SameIface.refl p

private theorem runLocalAt_sameIface (p : Program) (fi : FunId) : SameIface p (runLocalAt p fi) :=
  (runLocalAt_sameIfaceAt p fi).1

private theorem mergeJumpAt_sameIface (p : Program) (fi : FunId) : SameIface p (mergeJumpAt p fi) :=
  (mergeJumpAt_sameIfaceAt p fi).1

private theorem mergeJumpOrderLoop_sameIface :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (mergeJumpOrderLoop fuel doneFns order p)
  | _, _, [], p => SameIface.refl p
  | 0, _, _ :: _, p => SameIface.refl p
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold mergeJumpOrderLoop
      split
      · exact mergeJumpOrderLoop_sameIface (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact mergeJumpOrderLoop_sameIface (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            split
            · exact (mergeJumpAt_sameIface p fi).trans (mergeJumpOrderLoop_sameIface fuel (doneFns.insert fi) rest _)
            · exact mergeJumpOrderLoop_sameIface (fuel + 1) doneFns rest p

private theorem mergeJumpPassLoop_sameIface (fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    SameIface p (mergeJumpPassLoop fuel doneFns p) :=
  mergeJumpOrderLoop_sameIface fuel doneFns (hotFuncOrder p.funcs) p
private theorem slowExitStep_sameIface (p : Program) (fi : FunId) :
    SameIface p (slowExitStep p fi) := by
  unfold slowExitStep
  cases h : slowExitAt p fi with
  | none => exact SameIface.refl p
  | some q =>
      dsimp only
      split
      · exact SameIface.refl p
      · split
        · obtain ⟨⟨_, hc⟩, _, _⟩ := slowExitAt_cases h
          exact ((sameIface_of_checkProgramWithPlan hc).trans (runLocalAt_sameIface q fi)).trans
            (mergeJumpAt_sameIface _ fi)
        · exact SameIface.refl p

private theorem slowExitPass_sameIface : ∀ (fis : List FunId) (p : Program),
    SameIface p (slowExitPass fis p)
  | [], p => SameIface.refl p
  | fi :: fis, p =>
      (slowExitStep_sameIface p fi).trans (slowExitPass_sameIface fis (slowExitStep p fi))
private theorem tailLoopAt_sameIface (p : Program) (fi : FunId) : SameIface p (tailLoopAt p fi) := by
  unfold tailLoopAt
  split
  · exact SameIface.refl p
  · rename_i F hF
    split
    · exact SameIface.refl p
    · split
      · exact SameIface.refl p
      · rename_i G _
        dsimp only
        split
        · rename_i hcond
          rw [Bool.and_eq_true] at hcond
          have hcp := checkProgramWithPlan_setFuncSelf hF (checkSummaries_empty p) hcond.2
          exact ((sameIface_of_checkProgramWithPlan hcp).trans (runLocalAt_sameIface _ fi)).trans
            (mergeJumpAt_sameIface _ fi)
        · exact SameIface.refl p

private theorem tailLoopPass_sameIface : ∀ (fis : List FunId) (p : Program),
    SameIface p (tailLoopPass fis p)
  | [], p => SameIface.refl p
  | fi :: fis, p =>
      (tailLoopAt_sameIface p fi).trans (tailLoopPass_sameIface fis (tailLoopAt p fi))

private theorem sinkLoadAt_sameIface (p : Program) (fi : FunId) : SameIface p (sinkLoadAt p fi) :=
  (sinkLoadAt_sameIfaceAt p fi).1

private theorem loopStages_sameIface (p : Program) : SameIface p (loopStages p) := by
  unfold loopStages
  exact (runLoopVersion_sameIface p).trans (mergeJumpPassLoop_sameIface _ _ _)


private theorem sinkLoadOrderLoop_sameIface :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (sinkLoadOrderLoop fuel doneFns order p)
  | _, _, [], p => SameIface.refl p
  | 0, _, _ :: _, p => SameIface.refl p
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold sinkLoadOrderLoop
      split
      · exact sinkLoadOrderLoop_sameIface (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact sinkLoadOrderLoop_sameIface (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            split
            · exact (sinkLoadAt_sameIface p fi).trans (sinkLoadOrderLoop_sameIface fuel (doneFns.insert fi) rest _)
            · exact sinkLoadOrderLoop_sameIface (fuel + 1) doneFns rest p

private theorem sinkLoadPassLoop_sameIface (fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    SameIface p (sinkLoadPassLoop fuel doneFns p) :=
  sinkLoadOrderLoop_sameIface fuel doneFns (hotFuncOrder p.funcs) p

private theorem inlineTailOrderLoop_sameIface (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (inlineTailOrderLoop deny fuel skipFns order p)
  | 0, _, _, p => SameIface.refl p
  | fuel + 1, skipFns, order, p => by
      unfold inlineTailOrderLoop
      cases nextTailHelperInOrder p deny skipFns order with
      | none => exact SameIface.refl p
      | some x =>
          rcases x with ⟨fi, blk, rest⟩
          dsimp only
          split
          · exact (((acceptFuncStep_sameIfaceAt fun _ h => inlineTailSite_sameIfaceAt h).1.trans
              (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
              (inlineTailOrderLoop_sameIface deny fuel skipFns (fi :: rest) _)
          · exact inlineTailOrderLoop_sameIface deny fuel (skipFns.insert fi) rest p

private theorem inlineTailLoopWith_sameIface (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    SameIface p (inlineTailLoopWith deny fuel skipFns p) :=
  inlineTailOrderLoop_sameIface deny fuel skipFns (hotFuncOrder p.funcs) p

private theorem inlineTailLoop_sameIface (deny : CopyDeny) (fuel : Nat) (p : Program) :
    SameIface p (inlineTailLoop deny fuel p) :=
  inlineTailLoopWith_sameIface deny fuel .leaf p

private theorem inlineHelpersOrderLoop_sameIface (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (inlineHelpersOrderLoop deny fuel skipFns order p)
  | 0, _, _, p => SameIface.refl p
  | fuel + 1, skipFns, order, p => by
      unfold inlineHelpersOrderLoop
      cases nextHelperCallInOrder p deny skipFns order with
      | none => exact SameIface.refl p
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · exact (((acceptFuncStep_sameIfaceAt fun _ h => inlineCallSite_sameIfaceAt h).1.trans
              (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
              (inlineHelpersOrderLoop_sameIface deny fuel skipFns (fi :: rest) _)
          · exact inlineHelpersOrderLoop_sameIface deny fuel (skipFns.insert fi) rest p

private theorem inlineHelpersLoopWith_sameIface (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    SameIface p (inlineHelpersLoopWith deny fuel skipFns p) :=
  inlineHelpersOrderLoop_sameIface deny fuel skipFns (hotFuncOrder p.funcs) p

private theorem inlineHelpersLoop_sameIface (deny : CopyDeny) (fuel : Nat) (p : Program) :
    SameIface p (inlineHelpersLoop deny fuel p) :=
  inlineHelpersLoopWith_sameIface deny fuel .leaf p

private theorem versionOddFuncOrderLoop_sameIface :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (versionOddFuncOrderLoop fuel doneFns order p)
  | _, _, [], p => SameIface.refl p
  | 0, _, _ :: _, p => SameIface.refl p
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold versionOddFuncOrderLoop
      split
      · exact versionOddFuncOrderLoop_sameIface (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact versionOddFuncOrderLoop_sameIface (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findVersionOddFuncSiteIn p fi F with
            | none => exact versionOddFuncOrderLoop_sameIface (fuel + 1) doneFns rest p
            | some oddParams =>
                dsimp only
                split
                · split
                  · exact (((acceptFuncStep_sameIfaceAt fun _ h => versionOddFuncSite_sameIfaceAt h).1.trans
                      (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
                      (versionOddFuncOrderLoop_sameIface fuel (doneFns.insert fi) rest _)
                  · exact versionOddFuncOrderLoop_sameIface fuel (doneFns.insert fi) rest p
                · exact versionOddFuncOrderLoop_sameIface (fuel + 1) doneFns rest p

private theorem versionOddFuncLoop_sameIface (fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    SameIface p (versionOddFuncLoop fuel doneFns p) :=
  versionOddFuncOrderLoop_sameIface fuel doneFns (hotFuncOrder p.funcs) p

private theorem versionOddOrderLoop_sameIface :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (versionOddOrderLoop fuel doneFns order p)
  | _, _, [], p => SameIface.refl p
  | 0, _, _ :: _, p => SameIface.refl p
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold versionOddOrderLoop
      split
      · exact versionOddOrderLoop_sameIface (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact versionOddOrderLoop_sameIface (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact versionOddOrderLoop_sameIface (fuel + 1) doneFns rest p
            | some site =>
                dsimp only
                split
                · exact (((acceptFuncStep_sameIfaceAt fun _ h => versionOddLoopSite_sameIfaceAt h).1.trans
                    (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
                    (versionOddOrderLoop_sameIface fuel (doneFns.insert fi) rest _)
                · exact versionOddOrderLoop_sameIface fuel (doneFns.insert fi) rest p

private theorem versionOddLoop_sameIface (fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    SameIface p (versionOddLoop fuel doneFns p) :=
  versionOddOrderLoop_sameIface fuel doneFns (hotFuncOrder p.funcs) p

private theorem ifConvOrderLoop_sameIface :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (ifConvOrderLoop fuel skipFns order p)
  | 0, _, _, p => SameIface.refl p
  | fuel + 1, skipFns, order, p => by
      unfold ifConvOrderLoop
      cases nextIfConvInOrder p skipFns order with
      | none => exact SameIface.refl p
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          split
          · exact (ifConvDiamondStep_sameIfaceAt p fi b).1.trans (ifConvOrderLoop_sameIface fuel skipFns (fi :: rest) _)
          · exact ifConvOrderLoop_sameIface fuel (skipFns.insert fi) rest p

private theorem ifConvLoop_sameIface (fuel : Nat) (skipFns : Src.NatSet) (p : Program) :
    SameIface p (ifConvLoop fuel skipFns p) :=
  ifConvOrderLoop_sameIface fuel skipFns (hotFuncOrder p.funcs) p

private theorem inlineSelfOrderLoop_sameIface :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (inlineSelfOrderLoop fuel counts skipFns order p)
  | 0, _, _, _, p => SameIface.refl p
  | fuel + 1, counts, skipFns, order, p => by
      unfold inlineSelfOrderLoop
      cases nextSelfCallInOrder p counts skipFns order with
      | none => exact SameIface.refl p
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          split
          · exact ((((acceptFuncStep_sameIfaceAt fun _ h => inlineCallSite_sameIfaceAt h).1.trans
              (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
              (slowExitStep_sameIface _ fi)).trans
              (inlineSelfOrderLoop_sameIface fuel (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) _)
          · exact inlineSelfOrderLoop_sameIface fuel counts (skipFns.insert fi) rest p

private theorem inlineSelfLoopWith_sameIface (fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) (p : Program) :
    SameIface p (inlineSelfLoopWith fuel counts skipFns p) :=
  inlineSelfOrderLoop_sameIface fuel counts skipFns (hotFuncOrder p.funcs) p

private theorem inlineSelfLoop_sameIface (fuel : Nat) (counts : Src.NatMap Nat) (p : Program) :
    SameIface p (inlineSelfLoop fuel counts p) :=
  inlineSelfLoopWith_sameIface fuel counts .leaf p

private theorem unrollOrderLoop_sameIface :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program),
    SameIface p (unrollOrderLoop fuel doneFns order p)
  | _, _, [], p => SameIface.refl p
  | 0, _, _ :: _, p => SameIface.refl p
  | fuel + 1, doneFns, fi :: rest, p => by
      unfold unrollOrderLoop
      split
      · exact unrollOrderLoop_sameIface (fuel + 1) doneFns rest p
      · cases p.funcs[fi]? with
        | none => exact unrollOrderLoop_sameIface (fuel + 1) doneFns rest p
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact unrollOrderLoop_sameIface (fuel + 1) doneFns rest p
            | some hU =>
                dsimp only
                split
                · split
                  · exact (((acceptFuncStep_sameIfaceAt fun _ h => unrollLoopSite_sameIfaceAt h).1.trans
                      (runLocalAt_sameIface _ fi)).trans (mergeJumpAt_sameIface _ fi)).trans
                      (unrollOrderLoop_sameIface fuel (doneFns.insert fi) rest _)
                  · exact unrollOrderLoop_sameIface fuel (doneFns.insert fi) rest p
                · exact unrollOrderLoop_sameIface fuel (doneFns.insert fi) rest p

private theorem unrollLoop_sameIface (fuel : Nat) (doneFns : Src.NatSet) (p : Program) :
    SameIface p (unrollLoop fuel doneFns p) :=
  unrollOrderLoop_sameIface fuel doneFns (hotFuncOrder p.funcs) p

theorem stripMine4LoopSite_sameIface {p q : Program} {fi ph h b ivIdx step : Nat}
    (hsm : stripMine4LoopSite p fi ph h b ivIdx step = some q) : SameIface p q := by
  unfold stripMine4LoopSite at hsm
  cases hpfi : p.funcs[fi]? with
  | none => rw [hpfi] at hsm; cases hsm
  | some F =>
      rw [hpfi] at hsm; dsimp only at hsm
      cases hchk : checkStripMine4Site F ph h b ivIdx step with
      | none => rw [hchk] at hsm; cases hsm
      | some site =>
          rw [hchk] at hsm; simp only [Option.some.injEq] at hsm; subst hsm
          refine ⟨rfl, by simp [Array.set!_eq_setIfInBounds], fun g G hg => ?_⟩
          have hfi : fi < p.funcs.size := (Array.getElem?_eq_some_iff.mp hpfi).1
          by_cases hgf : fi = g
          · subst hgf
            rw [hpfi] at hg; cases hg
            refine ⟨buildStripMine4Func F site, ?_, rfl, rfl, rfl⟩
            simp [Array.set!_eq_setIfInBounds, hfi]
          · refine ⟨G, ?_, rfl, rfl, rfl⟩
            simp [Array.set!_eq_setIfInBounds, hgf, hg]

private theorem stripMine4LoopSiteChecked_sameIface (p : Program) (fi ph h b ivIdx step : Nat) :
    SameIface p (stripMine4LoopSiteChecked p fi ph h b ivIdx step).1 := by
  unfold stripMine4LoopSiteChecked
  cases hsm : stripMine4LoopSite p fi ph h b ivIdx step with
  | none => exact SameIface.refl p
  | some q =>
      dsimp only
      split
      · exact stripMine4LoopSite_sameIface hsm
      · exact SameIface.refl p

private theorem stripMine4ProgramFuel_sameIface : ∀ (fuel : Nat) (doneFns : Src.NatSet) (p : Program),
    SameIface p (stripMine4ProgramFuel fuel doneFns p)
  | 0, _, p => SameIface.refl p
  | fuel + 1, doneFns, p => by
      unfold stripMine4ProgramFuel
      dsimp only
      split
      · exact SameIface.refl p
      · rename_i fi ph h b ivIdx step _
        split
        · exact (stripMine4LoopSiteChecked_sameIface p fi ph h b ivIdx step).trans
            (stripMine4ProgramFuel_sameIface fuel (doneFns.insert fi) _)
        · exact SameIface.refl p

private theorem stripMine4Program_sameIface (p : Program) :
    SameIface p (stripMine4Program p) :=
  stripMine4ProgramFuel_sameIface stripMine4Fuel .leaf p

private theorem postLoopStages_sameIface (unchanged : Src.NatSet) (p : Program) :
    SameIface p (postLoopStages unchanged p) := by
  unfold postLoopStages
  exact (((stripMine4Program_sameIface p).trans (unrollLoop_sameIface _ _ _)).trans
    (runStripMine_sameIface _)).trans (mergeJumpPassLoop_sameIface _ _ _)

/-- `Lir.Opt.run` preserves `main`, `funcs.size`, and every function's calling
convention, parameter list, and result count. -/
theorem run_sameIface (p : Program) (deny : CopyDeny := .leaf) : SameIface p (Lir.Opt.run p deny) := by
  unfold Lir.Opt.run
  dsimp only
  exact
    ((((((((((((runLocal_sameIface p).trans (slowExitPass_sameIface _ _)).trans (mergeJumpPassLoop_sameIface _ _ _)).trans
      (versionOddFuncLoop_sameIface _ _ _)).trans
      (inlineTailLoop_sameIface _ _ _)).trans
      ((inlineHelpersLoop_sameIface _ _ _).trans (tailLoopPass_sameIface _ _))).trans (versionOddLoop_sameIface _ _ _)).trans
      (ifConvLoop_sameIface _ _ _)).trans (inlineSelfLoop_sameIface _ _ _)).trans
      (unrollLoop_sameIface _ _ _)).trans (sinkLoadPassLoop_sameIface _ _ _)).trans
      (loopStages_sameIface _)).trans
      (postLoopStages_sameIface _ _)

/-- `Lir.Opt.run` preserves every function's calling convention, parameters, and result count. -/
theorem run_func_iface (p : Program) {g : FunId} {F : Func} (hF : p.funcs[g]? = some F)
    (deny : CopyDeny := .leaf) :
    ∃ G, (Lir.Opt.run p deny).funcs[g]? = some G ∧
      G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results :=
  (run_sameIface p deny).2.2 g F hF

private theorem func_checkShape_withMain (main₁ main₂ : FunId) (funcs : Array Func)
    (fi : FunId) (f : Func) :
    f.checkShape { main := main₁, funcs } fi = f.checkShape { main := main₂, funcs } fi := by
  unfold Lir.Func.checkShape; rfl

private theorem checkFuncWf_withMain (p : Program) (g fi : FunId) :
    checkFuncWf { p with main := g } fi = checkFuncWf p fi := by
  cases p with
  | mk funcs main =>
      unfold checkFuncWf
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F => simp only [func_checkShape_withMain g main funcs]

theorem program_check_withMain {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size) :
    ({ p with main := g }).check = p.check := by
  cases p with
  | mk funcs main =>
      dsimp only at hm hg ⊢
      unfold Lir.Program.check
      simp only [hm, hg, ↓reduceIte]
      have hcs : ∀ (fi : FunId) (f : Func),
          f.checkShape { main := g, funcs } fi = f.checkShape { main := main, funcs } fi :=
        fun fi f => func_checkShape_withMain g main funcs fi f
      simp only [hcs]

theorem program_wellFormed_withMain {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size) :
    ({ p with main := g }).wellFormed = p.wellFormed := by
  unfold Lir.Program.wellFormed
  rw [program_check_withMain hm hg]

private theorem checkProgramWithPlan_withMain_eq {p q : Program} (hmain : q.main = p.main)
    (plan : ProgPlan) (g : FunId) :
    checkProgramWithPlan { p with main := g } { q with main := g } plan =
      checkProgramWithPlan p q plan := by
  unfold checkProgramWithPlan
  simp only [beq_self_eq_true, hmain, checkSummaries_withMain]

private theorem acceptFuncStep_withMain {p : Program} {g fi : FunId} {q? : Option Program} :
    acceptFuncStep { p with main := g } fi (q?.map fun q => { q with main := g }) =
      ({ (acceptFuncStep p fi q?).1 with main := g }, (acceptFuncStep p fi q?).2) := by
  unfold acceptFuncStep
  cases q? with
  | none => rfl
  | some q =>
      simp only [Option.map_some, checkFuncWf_withMain]
      split <;> rfl

private theorem localOptPair_withMain (funcs : Array Func) (main g : FunId) (i : Nat) :
    localOptPair { funcs, main := g } i = localOptPair { funcs, main } i := by
  unfold localOptPair
  simp only [func_checkShape_withMain g main funcs]

private theorem runLocal_withMain {p : Program} {g : FunId} :
    runLocal { p with main := g } = { runLocal p with main := g } := by
  cases p with
  | mk funcs main =>
      have hpair : localOptPair { funcs, main := g } = localOptPair { funcs, main } :=
        funext (localOptPair_withMain funcs main g)
      unfold runLocal
      all_goals simp only [hpair]

private theorem loopVersionPair_withMain (funcs : Array Func) (main g : FunId) (i : Nat) :
    loopVersionPair { funcs, main := g } i = loopVersionPair { funcs, main } i := by
  unfold loopVersionPair
  simp only [func_checkShape_withMain g main funcs]

private theorem runLoopVersion_withMain {p : Program} {g : FunId} :
    runLoopVersion { p with main := g } = { runLoopVersion p with main := g } := by
  cases p with
  | mk funcs main =>
      have hpair : loopVersionPair { funcs, main := g } = loopVersionPair { funcs, main } :=
        funext (loopVersionPair_withMain funcs main g)
      unfold runLoopVersion
      dsimp only
      simp only [hpair]
      let pairs : Array (Func × Option FuncPlan) :=
        (List.range funcs.size).toArray.map (loopVersionPair { funcs, main })
      have hck := checkProgramWithPlan_withMain_eq
        (p := { main := main, funcs })
        (q := { main := main, funcs := pairs.map Prod.fst })
        rfl { funcs := pairs.map Prod.snd } g
      dsimp only at hck
      change (if checkProgramWithPlan ({ funcs := funcs, main := g } : Program)
                  ({ funcs := pairs.map Prod.fst, main := g } : Program) { funcs := pairs.map Prod.snd }
              then ({ funcs := pairs.map Prod.fst, main := g } : Program)
              else ({ funcs := funcs, main := g } : Program)) =
             { (if checkProgramWithPlan ({ funcs := funcs, main := main } : Program)
                    ({ funcs := pairs.map Prod.fst, main := main } : Program) { funcs := pairs.map Prod.snd }
                then ({ funcs := pairs.map Prod.fst, main := main } : Program)
                else ({ funcs := funcs, main := main } : Program)) with main := g }
      rw [hck]
      split <;> rfl

private theorem stripMinePair_withMain (funcs : Array Func) (main g : FunId) (i : Nat) :
    stripMinePair { funcs, main := g } i = stripMinePair { funcs, main } i := by
  unfold stripMinePair
  simp only [func_checkShape_withMain g main funcs]

private theorem runStripMine_withMain {p : Program} {g : FunId} :
    runStripMine { p with main := g } = { runStripMine p with main := g } := by
  cases p with
  | mk funcs main =>
      have hpair : stripMinePair { funcs, main := g } = stripMinePair { funcs, main } :=
        funext (stripMinePair_withMain funcs main g)
      unfold runStripMine
      dsimp only
      simp only [hpair]
      let pairs : Array (Func × Option FuncPlan) :=
        (List.range funcs.size).toArray.map (stripMinePair { funcs, main })
      have hck := checkProgramWithPlan_withMain_eq
        (p := { main := main, funcs })
        (q := { main := main, funcs := pairs.map Prod.fst })
        rfl { funcs := pairs.map Prod.snd } g
      dsimp only at hck
      change (if checkProgramWithPlan ({ funcs := funcs, main := g } : Program)
                  ({ funcs := pairs.map Prod.fst, main := g } : Program) { funcs := pairs.map Prod.snd }
              then ({ funcs := pairs.map Prod.fst, main := g } : Program)
              else ({ funcs := funcs, main := g } : Program)) =
             { (if checkProgramWithPlan ({ funcs := funcs, main := main } : Program)
                    ({ funcs := pairs.map Prod.fst, main := main } : Program) { funcs := pairs.map Prod.snd }
                then ({ funcs := pairs.map Prod.fst, main := main } : Program)
                else ({ funcs := funcs, main := main } : Program)) with main := g }
      rw [hck]
      split <;> rfl

private theorem runLocalAt_withMain (p : Program) (g fi : FunId) :
    runLocalAt { p with main := g } fi = { runLocalAt p fi with main := g } := by
  unfold runLocalAt runLocalAtWithSums
  rw [localSums_withMain]
  cases p with
  | mk funcs main =>
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split
          · rfl
          · split
            · rfl
            · rename_i G _ _
              have hwf := checkFuncWf_withMain { main := main, funcs := funcs.set! fi G } g fi
              dsimp only at hwf
              rw [hwf]
              split <;> rfl

private theorem runPruneAt_withMain (p : Program) (g fi : FunId) :
    runPruneAt { p with main := g } fi = { runPruneAt p fi with main := g } := by
  cases p with
  | mk funcs main =>
      unfold runPruneAt
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split
          · rfl
          · split
            · rfl
            · have hck := checkProgramWithPlan_withMain_eq
                (p := { main := main, funcs })
                (q := { main := main, funcs := funcs.set! fi (pruneUnreachable F) })
                rfl
                { funcs := (Array.replicate funcs.size none).set! fi (some (inferFuncPlan F (pruneUnreachable F))) }
                g
              have hwf := checkFuncWf_withMain { main := main, funcs := funcs.set! fi (pruneUnreachable F) } g fi
              dsimp only at hck hwf
              rw [hck, hwf]
              split <;> rfl

private theorem runCompactAt_withMain (p : Program) (g fi : FunId) :
    runCompactAt { p with main := g } fi = { runCompactAt p fi with main := g } := by
  cases p with
  | mk funcs main =>
      unfold runCompactAt
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split
          · rfl
          · split
            · rfl
            · have hck := checkProgramWithPlan_withMain_eq
                (p := { main := main, funcs })
                (q := { main := main, funcs := funcs.set! fi (compactFuncWithPlan F).1 })
                rfl
                { funcs := (Array.replicate funcs.size none).set! fi (some (compactFuncWithPlan F).2) }
                g
              have hwf := checkFuncWf_withMain { main := main, funcs := funcs.set! fi (compactFuncWithPlan F).1 } g fi
              dsimp only at hck hwf
              rw [hck, hwf]
              split <;> rfl

theorem inlineTailSite_withMain (p : Program) (g fi : FunId) (blk : Label) :
    inlineTailSite { p with main := g } fi blk =
      (inlineTailSite p fi blk).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold inlineTailSite
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some caller =>
          dsimp only
          cases caller.blocks[blk]? with
          | none => rfl
          | some b =>
              dsimp only
              cases b.term with
              | tail gi as =>
                  dsimp only
                  cases funcs[gi]? with
                  | none => rfl
                  | some callee =>
                      dsimp only
                      split <;> rfl
              | _ => rfl

theorem inlineCallSite_withMain (p : Program) (g fi : FunId) (blk pos : Nat) :
    inlineCallSite { p with main := g } fi blk pos =
      (inlineCallSite p fi blk pos).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold inlineCallSite
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some caller =>
          dsimp only
          cases caller.blocks[blk]? with
          | none => rfl
          | some b =>
              dsimp only
              cases b.body[pos]? with
              | some s =>
                  cases s with
                  | call rs gi as =>
                      dsimp only
                      cases funcs[gi]? with
                      | none => rfl
                      | some callee =>
                          dsimp only
                          split <;> rfl
                  | _ => rfl
              | none => rfl

theorem versionOddFuncSite_withMain (p : Program) (g fi : FunId)
    (oddParams : List VReg) :
    versionOddFuncSite { p with main := g } fi oddParams =
      (versionOddFuncSite p fi oddParams).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold versionOddFuncSite
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split <;> rfl

theorem versionOddLoopSite_withMain (p : Program) (g fi : FunId) (hLbl : Label)
    (idxs : List Nat) (outers : List VReg) :
    versionOddLoopSite { p with main := g } fi hLbl idxs outers =
      (versionOddLoopSite p fi hLbl idxs outers).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold versionOddLoopSite
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          cases classifyLoopExits F hLbl with
          | none => rfl
          | some tup =>
              dsimp only
              split <;> rfl

theorem ifConvDiamondSiteWith_withMain (avail : Func → Array (List VReg)) (p : Program) (g fi : FunId)
    (b : Label) :
    ifConvDiamondSiteWith avail { p with main := g } fi b =
      (ifConvDiamondSiteWith avail p fi b).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold ifConvDiamondSiteWith
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          cases F.blocks[b]? with
          | none => rfl
          | some blk =>
              dsimp only
              cases blk.term with
              | br _ _ _ _ eT eF =>
                  dsimp only
                  cases extractDiamondArm F b b 5 eT.target with
                  | none => rfl
                  | some armT =>
                      cases extractDiamondArm F b b 5 eF.target with
                      | none => rfl
                      | some armF =>
                          dsimp only
                          split <;> rfl
              | _ => rfl

theorem ifConvDiamondSite_withMain (p : Program) (g fi : FunId) (b : Label) :
    ifConvDiamondSite { p with main := g } fi b =
      (ifConvDiamondSite p fi b).map fun q => { q with main := g } :=
  ifConvDiamondSiteWith_withMain computeAvail p g fi b

theorem unrollLoopSite_withMain (p : Program) (g fi : FunId) (hLbl : Label) (U : Nat) :
    unrollLoopSite { p with main := g } fi hLbl U =
      (unrollLoopSite p fi hLbl U).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold unrollLoopSite
      dsimp only
      split
      · rfl
      · cases funcs[fi]? with
        | none => rfl
        | some F =>
            dsimp only
            cases classifyLoopExits F hLbl with
            | none => rfl
            | some tup =>
                dsimp only
                split <;> rfl

private theorem findNextVersionOddFuncSite_withMain (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextVersionOddFuncSite doneFns { p with main := g } = findNextVersionOddFuncSite doneFns p := by
  cases p; unfold findNextVersionOddFuncSite; rfl

private theorem findNextMergeJumpFunc_withMain (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextMergeJumpFunc doneFns { p with main := g } = findNextMergeJumpFunc doneFns p := by
  cases p; unfold findNextMergeJumpFunc; rfl

private theorem findNextSinkLoadFunc_withMain (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextSinkLoadFunc doneFns { p with main := g } = findNextSinkLoadFunc doneFns p := by
  cases p; unfold findNextSinkLoadFunc; rfl

private theorem findNextTailHelperSite_withMain (p : Program) (g : FunId) (deny : CopyDeny)
    (skipFns : Src.NatSet) :
    findNextTailHelperSite { p with main := g } deny skipFns = findNextTailHelperSite p deny skipFns := by
  cases p; unfold findNextTailHelperSite findTailHelperSite; rfl

private theorem findNextHelperSite_withMain (p : Program) (g : FunId) (deny : CopyDeny)
    (skipFns : Src.NatSet) :
    findNextHelperSite { p with main := g } deny skipFns = findNextHelperSite p deny skipFns := by
  cases p; unfold findNextHelperSite findHelperCallSite; rfl

private theorem findNextSelfSite_withMain (counts : Src.NatMap Nat) (p : Program) (g : FunId)
    (skipFns : Src.NatSet) :
    findNextSelfSite counts { p with main := g } skipFns = findNextSelfSite counts p skipFns := by
  cases p; unfold findNextSelfSite findSelfCallSite; rfl

private theorem findNextVersionOddSite_withMain (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextVersionOddSite doneFns { p with main := g } = findNextVersionOddSite doneFns p := by
  cases p; unfold findNextVersionOddSite; rfl

private theorem findNextIfConvSite_withMain (skipFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextIfConvSite skipFns { p with main := g } = findNextIfConvSite skipFns p := by
  cases p; unfold findNextIfConvSite; rfl

private theorem findNextUnrollSite_withMain (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    findNextUnrollSite doneFns { p with main := g } = findNextUnrollSite doneFns p := by
  cases p; unfold findNextUnrollSite; rfl

theorem mergeJumpSite_withMain (p : Program) (g fi : FunId) (a b : Label) :
    mergeJumpSite { p with main := g } fi a b =
      (mergeJumpSite p fi a b).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold mergeJumpSite; dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          cases mergeJumpMode F a b <;> rfl

theorem relabelSite_withMain (p : Program) (g fi : FunId) (perm : List Label) :
    relabelSite { p with main := g } fi perm =
      (relabelSite p fi perm).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold relabelSite; dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split <;> rfl

private theorem mergeJumpFuncLoop_withMain : ∀ (fuel : Nat) (p : Program) (g fi : FunId),
    mergeJumpFuncLoop fuel { p with main := g } fi = { mergeJumpFuncLoop fuel p fi with main := g }
  | 0, _, _, _ => rfl
  | fuel + 1, p, g, fi => by
      unfold mergeJumpFuncLoop
      cases hpfi : p.funcs[fi]? with
      | none => simp
      | some F =>
          simp only
          cases findMergeJumpSiteDriver F with
          | none => rfl
          | some ab =>
              dsimp only
              rw [mergeJumpSite_withMain]
              cases mergeJumpSite p fi ab.1 ab.2 with
              | none => rfl
              | some p1 => exact mergeJumpFuncLoop_withMain fuel p1 g fi

private theorem mergeJumpOnlyAt_withMain (p : Program) (g fi : FunId) :
    mergeJumpOnlyAt { p with main := g } fi = { mergeJumpOnlyAt p fi with main := g } := by
  unfold mergeJumpOnlyAt; dsimp only
  rw [mergeJumpFuncLoop_withMain mergeJumpFuel p g fi]
  have hsi0 := (mergeJumpFuncLoop_sameIfaceAt mergeJumpFuel p fi).1
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at hsi0 ⊢
  have heq : (({ q0 with main := g } : Program) == { p with main := g }) = (q0 == p) := by
    cases q0 with
    | mk qf qm =>
        cases p with
        | mk pf pm =>
            have hmain : qm = pm := hsi0.1
            subst hmain
            simp [BEq.beq]
  rw [heq]
  split
  · rfl
  · dsimp only
    have hq1 : (if checkFuncWf { q0 with main := g } fi = true then { q0 with main := g }
        else splitCriticalEdgesAt { q0 with main := g } fi)
        = { (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) with main := g } := by
      rw [checkFuncWf_withMain]
      cases checkFuncWf q0 fi
      · exact splitCriticalEdgesAt_withMain q0 g fi
      · rfl
    rw [hq1, runPruneAt_withMain, checkFuncWf_withMain]
    split <;> split <;> rfl

private theorem mergeJumpAt_withMain (p : Program) (g fi : FunId) :
    mergeJumpAt { p with main := g } fi = { mergeJumpAt p fi with main := g } := by
  unfold mergeJumpAt; dsimp only
  rw [mergeJumpFuncLoop_withMain mergeJumpFuel p g fi]
  have hsi0 := (mergeJumpFuncLoop_sameIfaceAt mergeJumpFuel p fi).1
  generalize hq0 : mergeJumpFuncLoop mergeJumpFuel p fi = q0 at hsi0 ⊢
  have heq : (({ q0 with main := g } : Program) == { p with main := g }) = (q0 == p) := by
    cases q0 with
    | mk qf qm =>
        cases p with
        | mk pf pm =>
            have hmain : qm = pm := hsi0.1
            subst hmain
            simp [BEq.beq]
  rw [heq]
  split
  · rfl
  · dsimp only
    have hq1 : (if checkFuncWf { q0 with main := g } fi = true then { q0 with main := g }
        else splitCriticalEdgesAt { q0 with main := g } fi)
        = { (if checkFuncWf q0 fi = true then q0 else splitCriticalEdgesAt q0 fi) with main := g } := by
      rw [checkFuncWf_withMain]
      cases checkFuncWf q0 fi
      · exact splitCriticalEdgesAt_withMain q0 g fi
      · rfl
    rw [hq1, runLocalAt_withMain, mergeJumpOnlyAt_withMain, checkFuncWf_withMain]
    split <;> split <;> rfl

private theorem mergeJumpOrderLoop_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    mergeJumpOrderLoop fuel doneFns order { p with main := g } =
      { mergeJumpOrderLoop fuel doneFns order p with main := g }
  | _, _, [], _, _ => rfl
  | 0, _, _ :: _, _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p, g => by
      unfold mergeJumpOrderLoop
      split
      · exact mergeJumpOrderLoop_withMain (fuel + 1) doneFns rest p g
      · cases p.funcs[fi]? with
        | none => exact mergeJumpOrderLoop_withMain (fuel + 1) doneFns rest p g
        | some F =>
            dsimp only
            split
            · rw [mergeJumpAt_withMain]
              exact mergeJumpOrderLoop_withMain fuel (doneFns.insert fi) rest (mergeJumpAt p fi) g
            · exact mergeJumpOrderLoop_withMain (fuel + 1) doneFns rest p g

private theorem mergeJumpPassLoop_withMain (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    mergeJumpPassLoop fuel doneFns { p with main := g } = { mergeJumpPassLoop fuel doneFns p with main := g } :=
  mergeJumpOrderLoop_withMain fuel doneFns (hotFuncOrder p.funcs) p g
private theorem slowExitAt_withMain (p : Program) (g fi : FunId) :
    slowExitAt { p with main := g } fi = (slowExitAt p fi).map fun q => { q with main := g } := by
  cases p with
  | mk funcs main =>
      unfold slowExitAt
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split
          · rfl
          · cases slowExitFunc F with
            | none => rfl
            | some G =>
                dsimp only
                split
                · rfl
                · have hwf := checkFuncWf_withMain { main := main, funcs := funcs.set! fi G } g fi
                  dsimp only at hwf
                  rw [hwf]
                  split <;> rfl

private theorem slowExitStep_withMain (p : Program) (g fi : FunId) :
    slowExitStep { p with main := g } fi = { slowExitStep p fi with main := g } := by
  unfold slowExitStep
  rw [slowExitAt_withMain]
  cases slowExitAt p fi with
  | none => rfl
  | some q =>
      dsimp only [Option.map]
      rw [runLocalAt_withMain]
      have hsi := runLocalAt_sameIface q fi
      generalize hq1 : runLocalAt q fi = q1 at hsi ⊢
      have heq : (({ q1 with main := g } : Program) == { q with main := g }) = (q1 == q) := by
        cases q1 with
        | mk qf qm =>
            cases q with
            | mk pf pm =>
                have hmain : qm = pm := hsi.1
                subst hmain
                simp [BEq.beq]
      rw [heq]
      split
      · rfl
      · rw [mergeJumpAt_withMain]
        have e : ∀ r : Program, hotCostAt { r with main := g } fi = hotCostAt r fi := fun _ => rfl
        rw [e, e]
        by_cases hc : hotCostAt (mergeJumpAt q1 fi) fi < hotCostAt p fi <;>
          simp only [hc, ↓reduceIte]

private theorem slowExitPass_withMain : ∀ (fis : List FunId) (p : Program) (g : FunId),
    slowExitPass fis { p with main := g } = { slowExitPass fis p with main := g }
  | [], _, _ => rfl
  | fi :: fis, p, g => by
      show slowExitPass fis (slowExitStep { p with main := g } fi) = _
      rw [slowExitStep_withMain]
      exact slowExitPass_withMain fis (slowExitStep p fi) g
private theorem tailLoopAt_withMain (p : Program) (g fi : FunId) :
    tailLoopAt { p with main := g } fi = { tailLoopAt p fi with main := g } := by
  cases p with
  | mk funcs main =>
      unfold tailLoopAt
      dsimp only
      cases funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          split
          · rfl
          · cases tailLoopFunc F fi with
            | none => rfl
            | some G =>
                dsimp only
                have hwf := checkFuncWf_withMain { main := main, funcs := funcs.set! fi G } g fi
                dsimp only at hwf
                rw [hwf]
                split
                · have h1 := runLocalAt_withMain { main := main, funcs := funcs.set! fi G } g fi
                  have h2 := mergeJumpAt_withMain
                    (runLocalAt { main := main, funcs := funcs.set! fi G } fi) g fi
                  dsimp only at h1 h2
                  rw [h1, h2]
                · rfl

private theorem tailLoopPass_withMain : ∀ (fis : List FunId) (p : Program) (g : FunId),
    tailLoopPass fis { p with main := g } = { tailLoopPass fis p with main := g }
  | [], _, _ => rfl
  | fi :: fis, p, g => by
      show tailLoopPass fis (tailLoopAt { p with main := g } fi) = _
      rw [tailLoopAt_withMain]
      exact tailLoopPass_withMain fis (tailLoopAt p fi) g

private theorem sinkLoadFuncLoop_withMain : ∀ (fuel : Nat) (p : Program) (g fi : FunId),
    sinkLoadFuncLoop fuel { p with main := g } fi = { sinkLoadFuncLoop fuel p fi with main := g }
  | 0, _, _, _ => rfl
  | fuel + 1, p, g, fi => by
      unfold sinkLoadFuncLoop
      cases hpfi : p.funcs[fi]? with
      | none => simp
      | some F =>
          simp only
          cases findSinkLoadSite F with
          | none => rfl
          | some site =>
              obtain ⟨b, pos, x, w, ext, addr, t1, inSub1, t2?, inSub2⟩ := site
              dsimp only
              rw [sinkLoadSite_withMain]
              cases sinkLoadSite p fi b pos x w ext addr t1 inSub1 t2? inSub2 with
              | none => rfl
              | some p1 => exact sinkLoadFuncLoop_withMain fuel p1 g fi

private theorem sinkLoadAt_withMain (p : Program) (g fi : FunId) :
    sinkLoadAt { p with main := g } fi = { sinkLoadAt p fi with main := g } := by
  unfold sinkLoadAt; dsimp only
  rw [sinkLoadFuncLoop_withMain sinkLoadFuel p g fi]
  have hsi0 := (sinkLoadFuncLoop_sameIfaceAt sinkLoadFuel p fi).1
  have heq : (({ sinkLoadFuncLoop sinkLoadFuel p fi with main := g } : Program) == { p with main := g }) =
      (sinkLoadFuncLoop sinkLoadFuel p fi == p) := by
    cases hq0 : sinkLoadFuncLoop sinkLoadFuel p fi with
    | mk qf qm =>
        cases hp : p with
        | mk pf pm =>
            have hmain : qm = pm := by
              have := hsi0.1; rw [hq0, hp] at this; exact this
            subst hmain
            simp [BEq.beq]
  rw [heq]
  split
  · rfl
  · rw [runLocalAt_withMain, mergeJumpOnlyAt_withMain, checkFuncWf_withMain]
    split <;> rfl

private theorem sinkLoadOrderLoop_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    sinkLoadOrderLoop fuel doneFns order { p with main := g } =
      { sinkLoadOrderLoop fuel doneFns order p with main := g }
  | _, _, [], _, _ => rfl
  | 0, _, _ :: _, _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p, g => by
      unfold sinkLoadOrderLoop
      split
      · exact sinkLoadOrderLoop_withMain (fuel + 1) doneFns rest p g
      · cases p.funcs[fi]? with
        | none => exact sinkLoadOrderLoop_withMain (fuel + 1) doneFns rest p g
        | some F =>
            dsimp only
            split
            · rw [sinkLoadAt_withMain]
              exact sinkLoadOrderLoop_withMain fuel (doneFns.insert fi) rest (sinkLoadAt p fi) g
            · exact sinkLoadOrderLoop_withMain (fuel + 1) doneFns rest p g

private theorem sinkLoadPassLoop_withMain (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    sinkLoadPassLoop fuel doneFns { p with main := g } = { sinkLoadPassLoop fuel doneFns p with main := g } :=
  sinkLoadOrderLoop_withMain fuel doneFns (hotFuncOrder p.funcs) p g

private theorem ifConvFuncLoop_withMain : ∀ (fuel : Nat) (p : Program) (g fi : FunId),
    ifConvFuncLoop fuel { p with main := g } fi = { ifConvFuncLoop fuel p fi with main := g }
  | 0, _, _, _ => rfl
  | fuel + 1, p, g, fi => by
      unfold ifConvFuncLoop
      dsimp only
      cases p.funcs[fi]? with
      | none => rfl
      | some F =>
          dsimp only
          cases hsite : findIfConvDiamondSite F with
          | none => rfl
          | some b =>
              dsimp only
              rw [ifConvDiamondSite_withMain]
              cases ifConvDiamondSite p fi b with
              | none => rfl
              | some p1 =>
                  simp only [Option.map_some, runCompactAt_withMain]
                  exact ifConvFuncLoop_withMain fuel (runCompactAt p1 fi) g fi

private theorem ifConvDiamondStep_withMain (p : Program) (g fi : FunId) (b : Label) :
    ifConvDiamondStep { p with main := g } fi b =
      ({ (ifConvDiamondStep p fi b).1 with main := g }, (ifConvDiamondStep p fi b).2) := by
  unfold ifConvDiamondStep
  rw [ifConvDiamondSite_withMain]
  cases ifConvDiamondSite p fi b with
  | none => rfl
  | some q0 =>
      simp only [Option.map_some, ifConvFuncLoop_withMain, runPruneAt_withMain, mergeJumpOnlyAt_withMain, runLocalAt_withMain, runCompactAt_withMain, checkFuncWf_withMain]
      split <;> rfl

private theorem findVersionOddFuncSiteIn_withMain (p : Program) (g fi : FunId) (F : Func) :
    findVersionOddFuncSiteIn { p with main := g } fi F = findVersionOddFuncSiteIn p fi F := by
  cases p; rfl

private theorem findTailHelperSite_withMain (p : Program) (g fi : FunId) (deny : CopyDeny) :
    findTailHelperSite { p with main := g } fi deny = findTailHelperSite p fi deny := by
  cases p; unfold findTailHelperSite; rfl

private theorem findHelperCallSite_withMain (p : Program) (g fi : FunId) (deny : CopyDeny) :
    findHelperCallSite { p with main := g } fi deny = findHelperCallSite p fi deny := by
  cases p; unfold findHelperCallSite; rfl

private theorem findSelfCallSite_withMain (p : Program) (g fi : FunId) (maxB c : Nat) :
    findSelfCallSite { p with main := g } fi maxB c = findSelfCallSite p fi maxB c := by
  cases p; unfold findSelfCallSite; rfl

private theorem nextTailHelperInOrder_withMain (p : Program) (g : FunId) (deny : CopyDeny)
    (skipFns : Src.NatSet) :
    ∀ (order : List FunId),
      nextTailHelperInOrder { p with main := g } deny skipFns order =
        nextTailHelperInOrder p deny skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextTailHelperInOrder
      rw [findTailHelperSite_withMain, nextTailHelperInOrder_withMain p g deny skipFns rest]

private theorem nextHelperCallInOrder_withMain (p : Program) (g : FunId) (deny : CopyDeny)
    (skipFns : Src.NatSet) :
    ∀ (order : List FunId),
      nextHelperCallInOrder { p with main := g } deny skipFns order =
        nextHelperCallInOrder p deny skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextHelperCallInOrder
      rw [findHelperCallSite_withMain, nextHelperCallInOrder_withMain p g deny skipFns rest]

private theorem nextSelfCallInOrder_withMain (p : Program) (g : FunId) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) :
    ∀ (order : List FunId),
      nextSelfCallInOrder { p with main := g } counts skipFns order =
        nextSelfCallInOrder p counts skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextSelfCallInOrder
      rw [findSelfCallSite_withMain, nextSelfCallInOrder_withMain p g counts skipFns rest]

private theorem versionOddFuncOrderLoop_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    versionOddFuncOrderLoop fuel doneFns order { p with main := g } =
      { versionOddFuncOrderLoop fuel doneFns order p with main := g }
  | _, _, [], _, _ => rfl
  | 0, _, _ :: _, _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p, g => by
      unfold versionOddFuncOrderLoop
      split
      · exact versionOddFuncOrderLoop_withMain (fuel + 1) doneFns rest p g
      · cases p.funcs[fi]? with
        | none => exact versionOddFuncOrderLoop_withMain (fuel + 1) doneFns rest p g
        | some F =>
            dsimp only
            rw [findVersionOddFuncSiteIn_withMain]
            cases findVersionOddFuncSiteIn p fi F with
            | none => exact versionOddFuncOrderLoop_withMain (fuel + 1) doneFns rest p g
            | some oddParams =>
                dsimp only
                split
                · rw [versionOddFuncSite_withMain, acceptFuncStep_withMain]
                  dsimp only
                  split
                  · rw [runLocalAt_withMain, mergeJumpAt_withMain]
                    exact versionOddFuncOrderLoop_withMain fuel (doneFns.insert fi) rest _ g
                  · exact versionOddFuncOrderLoop_withMain fuel (doneFns.insert fi) rest p g
                · exact versionOddFuncOrderLoop_withMain (fuel + 1) doneFns rest p g

private theorem versionOddFuncLoop_withMain (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    versionOddFuncLoop fuel doneFns { p with main := g } = { versionOddFuncLoop fuel doneFns p with main := g } :=
  versionOddFuncOrderLoop_withMain fuel doneFns (hotFuncOrder p.funcs) p g

private theorem inlineTailOrderLoop_withMain (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    inlineTailOrderLoop deny fuel skipFns order { p with main := g } =
      { inlineTailOrderLoop deny fuel skipFns order p with main := g }
  | 0, _, _, _, _ => rfl
  | fuel + 1, skipFns, order, p, g => by
      unfold inlineTailOrderLoop
      rw [nextTailHelperInOrder_withMain]
      cases nextTailHelperInOrder p deny skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, rest⟩
          dsimp only
          rw [inlineTailSite_withMain, acceptFuncStep_withMain]
          dsimp only
          split
          · rw [runLocalAt_withMain, mergeJumpAt_withMain]
            exact inlineTailOrderLoop_withMain deny fuel skipFns (fi :: rest) _ g
          · exact inlineTailOrderLoop_withMain deny fuel (skipFns.insert fi) rest p g

private theorem inlineTailLoopWith_withMain (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    (p : Program) (g : FunId) :
    inlineTailLoopWith deny fuel skipFns { p with main := g } = { inlineTailLoopWith deny fuel skipFns p with main := g } :=
  inlineTailOrderLoop_withMain deny fuel skipFns (hotFuncOrder p.funcs) p g

private theorem inlineTailLoop_withMain (deny : CopyDeny) (fuel : Nat) (p : Program) (g : FunId) :
    inlineTailLoop deny fuel { p with main := g } = { inlineTailLoop deny fuel p with main := g } :=
  inlineTailLoopWith_withMain deny fuel .leaf p g

private theorem inlineHelpersOrderLoop_withMain (deny : CopyDeny) :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    inlineHelpersOrderLoop deny fuel skipFns order { p with main := g } =
      { inlineHelpersOrderLoop deny fuel skipFns order p with main := g }
  | 0, _, _, _, _ => rfl
  | fuel + 1, skipFns, order, p, g => by
      unfold inlineHelpersOrderLoop
      rw [nextHelperCallInOrder_withMain]
      cases nextHelperCallInOrder p deny skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          rw [inlineCallSite_withMain, acceptFuncStep_withMain]
          dsimp only
          split
          · rw [runLocalAt_withMain, mergeJumpAt_withMain]
            exact inlineHelpersOrderLoop_withMain deny fuel skipFns (fi :: rest) _ g
          · exact inlineHelpersOrderLoop_withMain deny fuel (skipFns.insert fi) rest p g

private theorem inlineHelpersLoopWith_withMain (deny : CopyDeny) (fuel : Nat) (skipFns : Src.NatSet)
    (p : Program) (g : FunId) :
    inlineHelpersLoopWith deny fuel skipFns { p with main := g } = { inlineHelpersLoopWith deny fuel skipFns p with main := g } :=
  inlineHelpersOrderLoop_withMain deny fuel skipFns (hotFuncOrder p.funcs) p g

private theorem inlineHelpersLoop_withMain (deny : CopyDeny) (fuel : Nat) (p : Program) (g : FunId) :
    inlineHelpersLoop deny fuel { p with main := g } = { inlineHelpersLoop deny fuel p with main := g } :=
  inlineHelpersLoopWith_withMain deny fuel .leaf p g

private theorem versionOddOrderLoop_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    versionOddOrderLoop fuel doneFns order { p with main := g } =
      { versionOddOrderLoop fuel doneFns order p with main := g }
  | _, _, [], _, _ => rfl
  | 0, _, _ :: _, _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p, g => by
      unfold versionOddOrderLoop
      split
      · exact versionOddOrderLoop_withMain (fuel + 1) doneFns rest p g
      · cases p.funcs[fi]? with
        | none => exact versionOddOrderLoop_withMain (fuel + 1) doneFns rest p g
        | some F =>
            dsimp only
            cases findVersionOddLoopSite F with
            | none => exact versionOddOrderLoop_withMain (fuel + 1) doneFns rest p g
            | some site =>
                dsimp only
                rw [versionOddLoopSite_withMain, acceptFuncStep_withMain]
                dsimp only
                split
                · rw [runLocalAt_withMain, mergeJumpAt_withMain]
                  exact versionOddOrderLoop_withMain fuel (doneFns.insert fi) rest _ g
                · exact versionOddOrderLoop_withMain fuel (doneFns.insert fi) rest p g

private theorem versionOddLoop_withMain (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    versionOddLoop fuel doneFns { p with main := g } = { versionOddLoop fuel doneFns p with main := g } :=
  versionOddOrderLoop_withMain fuel doneFns (hotFuncOrder p.funcs) p g

private theorem nextIfConvInOrder_withMain (p : Program) (g : FunId) (skipFns : Src.NatSet) :
    ∀ (order : List FunId),
      nextIfConvInOrder { p with main := g } skipFns order = nextIfConvInOrder p skipFns order
  | [] => rfl
  | fi :: rest => by
      unfold nextIfConvInOrder
      rw [nextIfConvInOrder_withMain p g skipFns rest]

private theorem ifConvOrderLoop_withMain :
    ∀ (fuel : Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    ifConvOrderLoop fuel skipFns order { p with main := g } =
      { ifConvOrderLoop fuel skipFns order p with main := g }
  | 0, _, _, _, _ => rfl
  | fuel + 1, skipFns, order, p, g => by
      unfold ifConvOrderLoop
      rw [nextIfConvInOrder_withMain]
      cases nextIfConvInOrder p skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, b, rest⟩
          dsimp only
          rw [ifConvDiamondStep_withMain]
          dsimp only
          split
          · exact ifConvOrderLoop_withMain fuel skipFns (fi :: rest) _ g
          · exact ifConvOrderLoop_withMain fuel (skipFns.insert fi) rest p g

private theorem ifConvLoop_withMain (fuel : Nat) (skipFns : Src.NatSet) (p : Program) (g : FunId) :
    ifConvLoop fuel skipFns { p with main := g } = { ifConvLoop fuel skipFns p with main := g } :=
  ifConvOrderLoop_withMain fuel skipFns (hotFuncOrder p.funcs) p g

private theorem inlineSelfOrderLoop_withMain :
    ∀ (fuel : Nat) (counts : Src.NatMap Nat) (skipFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    inlineSelfOrderLoop fuel counts skipFns order { p with main := g } =
      { inlineSelfOrderLoop fuel counts skipFns order p with main := g }
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, counts, skipFns, order, p, g => by
      unfold inlineSelfOrderLoop
      rw [nextSelfCallInOrder_withMain]
      cases nextSelfCallInOrder p counts skipFns order with
      | none => rfl
      | some x =>
          rcases x with ⟨fi, blk, pos, rest⟩
          dsimp only
          rw [inlineCallSite_withMain, acceptFuncStep_withMain]
          dsimp only
          split
          · rw [runLocalAt_withMain, mergeJumpAt_withMain, slowExitStep_withMain]
            exact inlineSelfOrderLoop_withMain fuel (counts.insert fi (counts.getD fi 0 + 1)) skipFns (fi :: rest) _ g
          · exact inlineSelfOrderLoop_withMain fuel counts (skipFns.insert fi) rest p g

private theorem inlineSelfLoopWith_withMain (fuel : Nat) (counts : Src.NatMap Nat)
    (skipFns : Src.NatSet) (p : Program) (g : FunId) :
    inlineSelfLoopWith fuel counts skipFns { p with main := g } = { inlineSelfLoopWith fuel counts skipFns p with main := g } :=
  inlineSelfOrderLoop_withMain fuel counts skipFns (hotFuncOrder p.funcs) p g

private theorem inlineSelfLoop_withMain (fuel : Nat) (counts : Src.NatMap Nat) (p : Program) (g : FunId) :
    inlineSelfLoop fuel counts { p with main := g } = { inlineSelfLoop fuel counts p with main := g } :=
  inlineSelfLoopWith_withMain fuel counts .leaf p g

private theorem unrollOrderLoop_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) (order : List FunId) (p : Program) (g : FunId),
    unrollOrderLoop fuel doneFns order { p with main := g } =
      { unrollOrderLoop fuel doneFns order p with main := g }
  | _, _, [], _, _ => rfl
  | 0, _, _ :: _, _, _ => rfl
  | fuel + 1, doneFns, fi :: rest, p, g => by
      unfold unrollOrderLoop
      split
      · exact unrollOrderLoop_withMain (fuel + 1) doneFns rest p g
      · cases p.funcs[fi]? with
        | none => exact unrollOrderLoop_withMain (fuel + 1) doneFns rest p g
        | some F =>
            dsimp only
            cases findUnrollLoopSite F with
            | none => exact unrollOrderLoop_withMain (fuel + 1) doneFns rest p g
            | some hU =>
                dsimp only
                split
                · rw [unrollLoopSite_withMain, acceptFuncStep_withMain]
                  dsimp only
                  split
                  · rw [runLocalAt_withMain, mergeJumpAt_withMain]
                    exact unrollOrderLoop_withMain fuel (doneFns.insert fi) rest _ g
                  · exact unrollOrderLoop_withMain fuel (doneFns.insert fi) rest p g
                · exact unrollOrderLoop_withMain fuel (doneFns.insert fi) rest p g

private theorem unrollLoop_withMain (fuel : Nat) (doneFns : Src.NatSet) (p : Program) (g : FunId) :
    unrollLoop fuel doneFns { p with main := g } = { unrollLoop fuel doneFns p with main := g } :=
  unrollOrderLoop_withMain fuel doneFns (hotFuncOrder p.funcs) p g

/-- The last two stages of `run` (`loopStages`: `runLoopVersion`, then the jump coalescing on the
functions it changed) commute with retargeting `main`. -/
private theorem loopStages_withMain (q : Program) (g : FunId) :
    loopStages { q with main := g } = { loopStages q with main := g } := by
  show mergeJumpPassLoop mergeJumpPassFuel (sameFuncs { q with main := g } (runLoopVersion { q with main := g }))
        (runLoopVersion { q with main := g }) =
      { mergeJumpPassLoop mergeJumpPassFuel (sameFuncs q (runLoopVersion q)) (runLoopVersion q) with main := g }
  rw [runLoopVersion_withMain]
  have hs : sameFuncs { q with main := g } { runLoopVersion q with main := g } =
      sameFuncs q (runLoopVersion q) := rfl
  rw [hs]
  exact mergeJumpPassLoop_withMain _ _ _ _

private theorem sameFuncs_withMain (p q : Program) (g : FunId) :
    sameFuncs { p with main := g } { q with main := g } = sameFuncs p q := rfl

private theorem diffFuncs_withMain (p q : Program) (g : FunId) :
    diffFuncs { p with main := g } { q with main := g } = diffFuncs p q := rfl

theorem stripMine4LoopSite_withMain (p : Program) (g fi ph h b ivIdx step : Nat) :
    stripMine4LoopSite { p with main := g } fi ph h b ivIdx step =
      (stripMine4LoopSite p fi ph h b ivIdx step).map fun q => { q with main := g } := by
  unfold stripMine4LoopSite
  dsimp only
  cases p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      cases checkStripMine4Site F ph h b ivIdx step <;> rfl

private theorem stripMine4LoopSiteChecked_withMain {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size)
    (fi ph h b ivIdx step : Nat) :
    stripMine4LoopSiteChecked { p with main := g } fi ph h b ivIdx step =
      ({ (stripMine4LoopSiteChecked p fi ph h b ivIdx step).1 with main := g },
       (stripMine4LoopSiteChecked p fi ph h b ivIdx step).2) := by
  unfold stripMine4LoopSiteChecked
  rw [stripMine4LoopSite_withMain]
  cases hsm : stripMine4LoopSite p fi ph h b ivIdx step with
  | none => rfl
  | some q =>
      have hsi := stripMine4LoopSite_sameIface hsm
      have hmq : q.main < q.funcs.size := by rw [hsi.1, hsi.2.1]; exact hm
      have hgq : g < q.funcs.size := by rw [hsi.2.1]; exact hg
      simp only [Option.map_some, program_wellFormed_withMain hm hg, program_wellFormed_withMain hmq hgq]
      split <;> rfl

private theorem stripMine4ProgramFuel_withMain :
    ∀ (fuel : Nat) (doneFns : Src.NatSet) {p : Program} {g : FunId},
      p.main < p.funcs.size → g < p.funcs.size →
      stripMine4ProgramFuel fuel doneFns { p with main := g } =
        { stripMine4ProgramFuel fuel doneFns p with main := g }
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, doneFns, p, g, hm, hg => by
      unfold stripMine4ProgramFuel
      dsimp only
      split
      · rfl
      · rename_i fi ph h b ivIdx step _
        rw [stripMine4LoopSiteChecked_withMain hm hg]
        dsimp only
        have hsi := stripMine4LoopSiteChecked_sameIface p fi ph h b ivIdx step
        split
        · exact stripMine4ProgramFuel_withMain fuel (doneFns.insert fi)
            (by rw [hsi.1, hsi.2.1]; exact hm) (by rw [hsi.2.1]; exact hg)
        · rfl

private theorem stripMine4Program_withMain {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size) :
    stripMine4Program { p with main := g } = { stripMine4Program p with main := g } :=
  stripMine4ProgramFuel_withMain stripMine4Fuel .leaf hm hg

private theorem postLoopStages_withMain (unchanged : Src.NatSet) {q : Program} {g : FunId}
    (hm : q.main < q.funcs.size) (hg : g < q.funcs.size) :
    postLoopStages unchanged { q with main := g } = { postLoopStages unchanged q with main := g } := by
  unfold postLoopStages
  dsimp only
  rw [stripMine4Program_withMain hm hg, diffFuncs_withMain, unrollLoop_withMain, runStripMine_withMain,
      sameFuncs_withMain]
  exact mergeJumpPassLoop_withMain _ _ _ _

/-- `Lir.Opt.run` commutes with retargeting `main` to any valid function index `g`. -/
theorem run_withMain {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size) (deny : CopyDeny := .leaf) :
    Lir.Opt.run { p with main := g } deny = { Lir.Opt.run p deny with main := g } := by
  unfold Lir.Opt.run
  dsimp only
  let p9 := loopStages (sinkLoadPassLoop sinkLoadPassFuel .leaf (unrollLoop unrollFuel .leaf
    (inlineSelfLoop selfInlineFuel .leaf (ifConvLoop ifConvFuel .leaf
      (versionOddLoop versionOddFuel .leaf (tailLoopPass (List.range p.funcs.size) (inlineHelpersLoop deny helperInlineFuel
        (inlineTailLoop deny tailInlineFuel (versionOddFuncLoop versionOddFuncFuel .leaf
          (mergeJumpPassLoop mergeJumpPassFuel .leaf (slowExitPass (List.range p.funcs.size) (runLocal p))))))))))))
  have hsi9 : SameIface p p9 :=
    (((((((((((runLocal_sameIface p).trans (slowExitPass_sameIface _ _)).trans (mergeJumpPassLoop_sameIface _ _ _)).trans
      (versionOddFuncLoop_sameIface _ _ _)).trans
      (inlineTailLoop_sameIface _ _ _)).trans
      ((inlineHelpersLoop_sameIface _ _ _).trans (tailLoopPass_sameIface _ _))).trans (versionOddLoop_sameIface _ _ _)).trans
      (ifConvLoop_sameIface _ _ _)).trans (inlineSelfLoop_sameIface _ _ _)).trans
      (unrollLoop_sameIface _ _ _)).trans (sinkLoadPassLoop_sameIface _ _ _)).trans
      (loopStages_sameIface _)
  have hm9 : p9.main < p9.funcs.size := by rw [hsi9.1, hsi9.2.1]; exact hm
  have hg9 : g < p9.funcs.size := by rw [hsi9.2.1]; exact hg
  rw [runLocal_withMain, slowExitPass_withMain, mergeJumpPassLoop_withMain, versionOddFuncLoop_withMain,
      inlineTailLoop_withMain, inlineHelpersLoop_withMain, tailLoopPass_withMain, versionOddLoop_withMain,
      ifConvLoop_withMain, inlineSelfLoop_withMain, unrollLoop_withMain, sinkLoadPassLoop_withMain,
      loopStages_withMain, sameFuncs_withMain, postLoopStages_withMain _ hm9 hg9]

/-- **Multi-entry clocked simulation for `Lir.Opt.run`**: holds at any valid entry
function `g` (`cx_init` or any exported root) with clock map `Lir.Opt.runClock`. -/
theorem run_sim_at {p : Program} {g : FunId}
    (hm : p.main < p.funcs.size) (hg : g < p.funcs.size)
    (args : List Word) (mem : X86.Memory) (ctx : Word) (deny : CopyDeny := .leaf) :
    Sem.Sim Eq runClock
      (fun k => eval { p with main := g } k args mem ctx)
      (fun k => eval { Lir.Opt.run p deny with main := g } k args mem ctx) := by
  rw [← run_withMain hm hg deny]
  exact run_sim { p with main := g } args mem ctx deny

end IxCC.Lir.Opt
