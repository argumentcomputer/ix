import IxCC.Lir.Proof.Opt.Seg

/-!
# Call summaries of the Lir optimiser's validator

Soundness of `checkSummaries`. When every summary of `sums` checks against the source program
`p`, the state invariant `SummaryInv` holds along every run of `p`: a frame whose caller waits on
a summarised call with odd summary arguments follows its function's summary fact plans, so it
returns odd values, and `ResultOk` hands that to the caller's post-call facts (`checkAfterCall`).

Also holds the block-splitting and register-bound lemmas shared with `Sim`.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (VReg Label FunId Width Ext Base Addr Arg Cond BinOp Ovf LimbOp
  Rhs Stmt Edge Term Block Func Program Word Env Frame State Step evalArgs bindParams execList
  enter takeEdge step env_insert_self env_insert_ne env_insert_get env_empty)

/-! ## Reconstructing block bodies from `splitByCalls` -/

/-- Reconstruct a block body from its leading segment and trailing call splits. -/
def reconBody (seg0 : List Stmt) : List CallSplit → List Stmt
  | [] => seg0
  | c :: cs => seg0 ++ (.call c.rs c.fn c.args :: reconBody c.after cs)

/-- Trailing suffix of a block starting at the next call (empty when `calls = []`). -/
def callsTail : List CallSplit → List Stmt
  | [] => []
  | c :: cs => .call c.rs c.fn c.args :: reconBody c.after cs

theorem reconBody_eq_append (seg0 : List Stmt) (calls : List CallSplit) :
    reconBody seg0 calls = seg0 ++ callsTail calls := by
  cases calls <;> simp [reconBody, callsTail]

theorem splitByCallsAux_eq :
    ∀ (acc stmts : List Stmt),
      (∀ s ∈ acc, s.isCall = false) →
      let (seg0, calls) := splitByCallsAux acc stmts
      acc.reverse ++ stmts = reconBody seg0 calls ∧
      (∀ s ∈ seg0, s.isCall = false) ∧
      (∀ c ∈ calls, ∀ s ∈ c.after, s.isCall = false)
  | acc, [], hacc => by
      simp only [splitByCallsAux, reconBody, List.append_nil]
      exact ⟨trivial, fun s hs => hacc s (by simpa using hs), fun _ h => by cases h⟩
  | acc, .call rs f as :: rest, hacc => by
      have ih := splitByCallsAux_eq [] rest (fun _ h => by cases h)
      simp only [splitByCallsAux]
      generalize hsp : splitByCallsAux [] rest = pair at ih ⊢
      obtain ⟨seg1, more⟩ := pair
      obtain ⟨heq, hnc1, hncm⟩ := ih
      simp only [List.reverse_nil, List.nil_append] at heq
      refine ⟨by simp [reconBody, heq], fun s hs => hacc s (by simpa using hs), ?_⟩
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hnc1
      · exact hncm c hc
  | acc, .assign x r :: rest, hacc => by
      have hacc' : ∀ s ∈ (Stmt.assign x r :: acc), s.isCall = false := fun s hs => by
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rfl
        · exact hacc s hs
      have ih := splitByCallsAux_eq (.assign x r :: acc) rest hacc'
      simpa [splitByCallsAux, List.reverse_cons, List.append_assoc] using ih
  | acc, .limb r1 r2 op :: rest, hacc => by
      have hacc' : ∀ s ∈ (Stmt.limb r1 r2 op :: acc), s.isCall = false := fun s hs => by
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rfl
        · exact hacc s hs
      have ih := splitByCallsAux_eq (.limb r1 r2 op :: acc) rest hacc'
      simpa [splitByCallsAux, List.reverse_cons, List.append_assoc] using ih
  | acc, .store w m a :: rest, hacc => by
      have hacc' : ∀ s ∈ (Stmt.store w m a :: acc), s.isCall = false := fun s hs => by
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · rfl
        · exact hacc s hs
      have ih := splitByCallsAux_eq (.store w m a :: acc) rest hacc'
      simpa [splitByCallsAux, List.reverse_cons, List.append_assoc] using ih

theorem splitByCalls_eq (stmts : List Stmt) :
    let (seg0, calls) := splitByCalls stmts
    stmts = reconBody seg0 calls ∧
    (∀ s ∈ seg0, s.isCall = false) ∧
    (∀ c ∈ calls, ∀ s ∈ c.after, s.isCall = false) := by
  have h := splitByCallsAux_eq [] stmts (fun _ h => by cases h)
  simpa [splitByCalls] using h

theorem execList_append {ρ ρ₁ ρ₂ : Env} {mem mem₁ mem₂ : X86.Memory} {ctx : Word} :
    ∀ {xs ys : List Stmt},
      execList ρ mem ctx xs = some (ρ₁, mem₁) →
      execList ρ₁ mem₁ ctx ys = some (ρ₂, mem₂) →
      execList ρ mem ctx (xs ++ ys) = some (ρ₂, mem₂)
  | [], _, h1, h2 => by
      simp only [execList, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1; exact h2
  | s :: xs, ys, h1, h2 => by
      simp only [execList] at h1
      split at h1
      · rename_i ρ' mem' hs
        simp only [List.cons_append, execList, hs]
        exact execList_append h1 h2
      · cases h1

theorem execList_snoc {ρ ρ₁ ρ₂ : Env} {mem mem₁ mem₂ : X86.Memory} {ctx : Word}
    {xs : List Stmt} {s : Stmt}
    (h1 : execList ρ mem ctx xs = some (ρ₁, mem₁))
    (h2 : s.exec ρ₁ mem₁ ctx = some (ρ₂, mem₂)) :
    execList ρ mem ctx (xs ++ [s]) = some (ρ₂, mem₂) :=
  execList_append h1 (by simp [execList, h2])

/-! ## Register bounds -/

theorem maxRegList_ge (acc : VReg) (xs : List VReg) : acc ≤ maxRegList acc xs := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (Nat.le_max_left acc (x + 1)) (ih _)

theorem maxRegList_mem {acc : VReg} {xs : List VReg} {x : VReg} (hx : x ∈ xs) :
    x < maxRegList acc xs := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y rest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_max_right acc (x + 1)))
          (maxRegList_ge _ rest)
      · exact ih hx

theorem funcRegBound_fold_ge (m0 : VReg) (bs : List Block) :
    m0 ≤ bs.foldl (fun acc blk =>
      let acc1 := maxRegList acc blk.params
      let acc2 := blk.body.foldl (init := acc1) fun a s => maxRegList a s.defs
      maxRegList acc2 blk.term.defs) m0 := by
  induction bs generalizing m0 with
  | nil => exact Nat.le_refl _
  | cons blk rest ih =>
      have h1 : m0 ≤ maxRegList m0 blk.params := maxRegList_ge _ _
      have h2 : maxRegList m0 blk.params ≤ blk.body.foldl (init := maxRegList m0 blk.params) fun a s => maxRegList a s.defs := by
        rw [← Array.foldl_toList]
        generalize maxRegList m0 blk.params = a0
        induction blk.body.toList generalizing a0 with
        | nil => exact Nat.le_refl _
        | cons s ss ihs => exact Nat.le_trans (maxRegList_ge _ _) (ihs _)
      have h3 := maxRegList_ge (blk.body.foldl (init := maxRegList m0 blk.params) fun a s => maxRegList a s.defs) blk.term.defs
      exact Nat.le_trans (Nat.le_trans h1 (Nat.le_trans h2 h3)) (ih _)

theorem funcRegBound_param {F : Func} {x : VReg} (hx : x ∈ F.params) :
    x < funcRegBound F := by
  unfold funcRegBound
  rw [← Array.foldl_toList]
  exact Nat.lt_of_lt_of_le (maxRegList_mem hx) (funcRegBound_fold_ge _ _)

theorem funcRegBound_block_ge {F : Func} {L : Label} {B : Block} (hB : F.blocks[L]? = some B) :
    (∀ x ∈ B.params, x < funcRegBound F) ∧
    (∀ s ∈ B.body.toList, ∀ x ∈ s.defs, x < funcRegBound F) ∧
    (∀ x ∈ B.term.defs, x < funcRegBound F) := by
  have hmem : B ∈ F.blocks.toList := by
    have ⟨hLt, hEq⟩ := Array.getElem?_eq_some_iff.mp hB
    rw [← hEq]; exact Array.getElem_mem_toList hLt
  unfold funcRegBound
  rw [← Array.foldl_toList]
  generalize maxRegList 1 F.params = m0
  generalize F.blocks.toList = blks at hmem ⊢
  induction blks generalizing m0 with
  | nil => cases hmem
  | cons blk rest ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hfold := funcRegBound_fold_ge (maxRegList (B.body.foldl (init := maxRegList m0 B.params) fun a s => maxRegList a s.defs) B.term.defs) rest
        have hbody_ge : ∀ (ss : List Stmt) (a0 : VReg), a0 ≤ ss.foldl (fun a s => maxRegList a s.defs) a0 := by
          intro ss; induction ss with
          | nil => intro a0; exact Nat.le_refl _
          | cons s rs ihr => intro a0; exact Nat.le_trans (maxRegList_ge _ _) (ihr _)
        have hbody_mem : ∀ (ss : List Stmt) (a0 : VReg) (s : Stmt), s ∈ ss →
            ∀ x ∈ s.defs, x < ss.foldl (fun a s => maxRegList a s.defs) a0 := by
          intro ss; induction ss with
          | nil => intro _ _ hs; cases hs
          | cons s0 rs ihr =>
              intro a0 s hs x hx
              simp only [List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact Nat.lt_of_lt_of_le (maxRegList_mem hx) (hbody_ge rs _)
              · exact ihr _ s hs x hx
        have hstep2 := hbody_ge B.body.toList (maxRegList m0 B.params)
        have hstep3 := maxRegList_ge (B.body.foldl (init := maxRegList m0 B.params) fun a s => maxRegList a s.defs) B.term.defs
        refine ⟨fun x hx => ?_, fun s hs x hx => ?_, fun x hx => ?_⟩
        · simp only [List.foldl_cons]
          rw [← Array.foldl_toList] at hstep3 hfold ⊢
          exact Nat.lt_of_lt_of_le (maxRegList_mem hx) (Nat.le_trans hstep2 (Nat.le_trans hstep3 hfold))
        · simp only [List.foldl_cons]
          rw [← Array.foldl_toList] at hstep3 hfold ⊢
          exact Nat.lt_of_lt_of_le (hbody_mem B.body.toList (maxRegList m0 B.params) s hs x hx)
            (Nat.le_trans hstep3 hfold)
        · exact Nat.lt_of_lt_of_le (maxRegList_mem hx) hfold
      · exact ih _ hmem

theorem bindParams_keys_lt {B : VReg} :
    ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word},
      (∀ u, B ≤ u → ρ[u]? = none) →
      (∀ p ∈ ps, p < B) →
      bindParams ρ ps vs = some ρ' →
      ∀ u, B ≤ u → ρ'[u]? = none
  | ρ, ρ', [], [], hρ, _, hbp => by
      simp only [bindParams, Option.some.injEq] at hbp; subst hbp; exact hρ
  | ρ, ρ', p :: ps, v :: vs, hρ, hps, hbp => by
      simp only [bindParams] at hbp
      have hp : p < B := hps p (by simp)
      refine bindParams_keys_lt (fun u hu => ?_) (fun q hq => hps q (by simp [hq])) hbp
      rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hp hu))]; exact hρ u hu
  | _, _, [], _ :: _, _, _, hbp | _, _, _ :: _, [], _, _, hbp => by cases hbp

theorem stmt_exec_keys_lt {B : VReg} {ρ ρ' : Env} {mem mem' : X86.Memory} {ctx : Word} {s : Stmt}
    (hρ : ∀ u, B ≤ u → ρ[u]? = none)
    (hdefs : ∀ d ∈ s.defs, d < B)
    (hx : s.exec ρ mem ctx = some (ρ', mem')) :
    ∀ u, B ≤ u → ρ'[u]? = none := by
  cases s with
  | assign x r =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨v, _, rfl, _⟩ := hx
      have hxlt : x < B := hdefs x (by simp [Stmt.defs])
      intro u hu; rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxlt hu))]; exact hρ u hu
  | limb r1 r2 op =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨⟨v1, v2⟩, _, rfl, _⟩ := hx
      have h1 : r1 < B := hdefs r1 (by simp [Stmt.defs])
      have h2 : r2 < B := hdefs r2 (by simp [Stmt.defs])
      intro u hu
      rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hu)),
          env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 hu))]
      exact hρ u hu
  | store w m a =>
      simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
      obtain ⟨va, _, vv, _, hwr⟩ := hx
      cases hw : mem.write? w va vv with
      | error _ => rw [hw] at hwr; cases hwr
      | ok m2 => rw [hw] at hwr; simp only [Option.some.injEq, Prod.mk.injEq] at hwr; obtain ⟨rfl, _⟩ := hwr; exact hρ
  | call _ _ _ => simp [Stmt.exec] at hx

theorem execList_keys_lt {B : VReg} {ctx : Word} :
    ∀ {ss : List Stmt} {ρ ρ' : Env} {mem mem' : X86.Memory},
      (∀ u, B ≤ u → ρ[u]? = none) →
      (∀ s ∈ ss, ∀ d ∈ s.defs, d < B) →
      execList ρ mem ctx ss = some (ρ', mem') →
      ∀ u, B ≤ u → ρ'[u]? = none
  | [], ρ, ρ', mem, mem', hρ, _, hx => by
      simp only [execList, Option.some.injEq, Prod.mk.injEq] at hx; obtain ⟨rfl, _⟩ := hx; exact hρ
  | s :: rest, ρ, ρ', mem, mem', hρ, hdefs, hx => by
      simp only [execList] at hx
      cases hs : s.exec ρ mem ctx with
      | none => rw [hs] at hx; cases hx
      | some p =>
          rw [hs] at hx
          have h1 := stmt_exec_keys_lt hρ (hdefs s (by simp)) hs
          exact execList_keys_lt h1 (fun s' hs' => hdefs s' (by simp [hs'])) hx

/-! ## Facts, arguments and summary checks -/

theorem checkProgramWithPlan_sums {p q : Program} {plan : ProgPlan}
    (hp : checkProgramWithPlan p q plan = true) : checkSummaries p plan.sums = true := by
  unfold checkProgramWithPlan at hp
  simp only [Bool.and_eq_true] at hp
  exact hp.1.2

theorem checkSummaries_empty (p : Program) : checkSummaries p #[] = true := rfl

/-- `checkSummaries` reads only the functions of the program. -/
theorem checkSummaries_withMain (p : Program) (g : FunId) (sums : Array (Option CallSummary)) :
    checkSummaries { p with main := g } sums = checkSummaries p sums := rfl

/-- Adding a concrete evaluated condition fact preserves `FactsHold`. -/
theorem factsHold_addFact {ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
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

theorem evalArgs_argToSymNorm {ρ₁ ρ₁₀ : Env} {ctx : Word} {snaps : MemSnaps}
    {srcEnv : Src.NatMap SymExpr}
    (hsrc : ∀ x v, ρ₁[x]? = some v → (srcLookup srcEnv x).eval ρ₁₀ ctx snaps = some v) :
    ∀ {args : List Arg} {vals : List Word},
      evalArgs ρ₁ args = some vals →
      ListRel (fun e v => e.eval ρ₁₀ ctx snaps = some v)
        (args.map fun a => (argToSym (srcLookup srcEnv) a).norm) vals
  | [], _, h => by simp only [IxCC.Lir.evalArgs_nil, Option.some.injEq] at h; subst h; exact .nil
  | a :: rest, _, h => by
      simp only [IxCC.Lir.evalArgs_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h
      exact .cons (SymExpr.norm_sound (argToSym_eval hsrc hv)) (evalArgs_argToSymNorm hsrc hvs)

theorem evalArgs_odd {ρ : Env} :
    ∀ {as : List Arg} {vals : List Word}, evalArgs ρ as = some vals →
      (∀ a ∈ as, ∀ v, a.eval ρ = some v → OddWord v) → ∀ v ∈ vals, OddWord v
  | [], _, h, _ => by
      simp only [IxCC.Lir.evalArgs_nil, Option.some.injEq] at h
      subst h
      intro v hv
      cases hv
  | a :: rest, _, h, hodd => by
      simp only [IxCC.Lir.evalArgs_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, vs, hvs, rfl⟩ := h
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hodd a (by simp) u hv
      · exact evalArgs_odd hvs (fun a' ha' => hodd a' (by simp [ha'])) u hu

theorem bindParams_nodup_get :
    ∀ {ρ ρ' : Env} {ps : List VReg} {vs : List Word}, noDupVRegs ps = true →
      bindParams ρ ps vs = some ρ' →
      ∀ {i : Nat} {x : VReg} {v : Word}, ps[i]? = some x → vs[i]? = some v → ρ'[x]? = some v
  | _, _, [], [], _, _, _, _, _, hx, _ => by simp at hx
  | _, _, p :: ps, w :: ws, hnd, hbp, i, x, v, hx, hv => by
      simp only [noDupVRegs, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      simp only [bindParams] at hbp
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hv
          subst hx
          subst hv
          have hpn : p ∉ ps := by simpa using hnd.1
          rw [bindParams_not_mem hbp p hpn, env_insert_self]
      | succ i =>
          simp only [List.getElem?_cons_succ] at hx hv
          exact bindParams_nodup_get hnd.2 hbp hx hv
  | _, _, [], _ :: _, _, hbp, _, _, _, _, _ | _, _, _ :: _, [], _, hbp, _, _, _, _, _ => by
      cases hbp

theorem BlockInv.holds_sumShape {inv : BlockInv} {ρ₁ ρ₂ : Env} {mem : X86.Memory} {ctx : Word}
    (hshape : inv.isSumShape = true) (h : inv.Holds ρ₁ ρ₂ mem ctx)
    (ρ₂' : Env) (mem' : X86.Memory) : inv.Holds ρ₁ ρ₂' mem' ctx := by
  unfold BlockInv.isSumShape at hshape
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hshape
  obtain ⟨⟨_, htgt⟩, hmem⟩ := hshape
  obtain ⟨hmf, hdef, _, hseq, hfacts, _⟩ := h
  exact ⟨hmf, hdef, (fun q hq => by rw [htgt] at hq; cases hq), hseq, hfacts,
    fun mf hmf => by rw [hmem] at hmf; cases hmf⟩

/-- The source half of `checkSeg_sound`: `srcSeg` describes the run of `seg` from a state where
the summary-shaped `inv` holds, against any target state. -/
theorem srcSeg_sound {valOff : VReg} {inv : BlockInv} {seg : List Stmt} {ρ₀ ρ₁ : Env}
    {mem₀ mem₁ : X86.Memory} {ctx : Word} (ρ₂ : Env)
    (hshape : inv.isSumShape = true) (hinv : inv.Holds ρ₀ ρ₀ mem₀ ctx)
    (hfresh : ∀ u, valOff ≤ u → ρ₀[u]? = none)
    (hx : execList ρ₀ mem₀ ctx seg = some (ρ₁, mem₁)) :
    ∃ ρs snaps, SegInv (srcSeg valOff inv seg) ρs mem₀ ρ₁ mem₁ ρ₂ mem₀ ctx snaps := by
  have h0 := segInv_ofInvWith (valOff := valOff) (fun u _ hu => hfresh u hu)
    (BlockInv.holds_sumShape hshape hinv ρ₂ mem₀)
  obtain ⟨ρs, snaps, h1⟩ := stepSrcList_sound h0 hx
  exact ⟨ρs, snaps, segInv_withValFacts h1⟩

theorem checkSumEdge_sound {F : Func} {blocks : Array (Option SumBlock)}
    {ρ₁₀ ρ ρ' : Env} {mem : X86.Memory} {ctx : Word} {snaps : MemSnaps}
    {srcEnv : Src.NatMap SymExpr} {srcDef : Src.NatSet} {facts : List PFact}
    {smem : SymMem} {memEq0 : List MemFact} {e : Edge} {tB : Block} {vals : List Word}
    (hsrc : ∀ x v, ρ[x]? = some v → (srcLookup srcEnv x).eval ρ₁₀ ctx snaps = some v)
    (hdef : ∀ x, srcDef.contains x = true → ρ[x]?.isSome = true)
    (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    (hsmem : applyWrites ρ₁₀ ctx snaps (snaps 0) smem = some mem)
    (hmemEq0 : ∀ m0 ∈ memEq0, ∃ va vv,
      m0.addr.eval ρ₁₀ ctx snaps = some va ∧ m0.val.eval ρ₁₀ ctx snaps = some vv ∧
      (snaps 0).read m0.width va = vv)
    (hchk : checkSumEdge F blocks srcEnv srcDef facts smem memEq0 e = true)
    (htB : F.blocks[e.target]? = some tB) (hev : evalArgs ρ e.args = some vals)
    (hbp : bindParams ρ tB.params vals = some ρ') :
    ∃ sb, blocks[e.target]? = some (some sb) ∧ sb.entry.Holds ρ' ρ' mem ctx := by
  unfold checkSumEdge at hchk
  rw [htB] at hchk
  cases hsb : blocks[e.target]? with
  | none => rw [hsb] at hchk; simp at hchk
  | some osb =>
      cases osb with
      | none => rw [hsb] at hchk; simp at hchk
      | some sb =>
          rw [hsb] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨_, hent⟩ := hchk
          obtain ⟨hsrc1, hdef1⟩ :=
            bindParams_src_inv hbp (evalArgs_argToSymNorm hsrc hev) hsrc hdef
          exact ⟨sb, rfl, checkEntails_sound hsrc1 hdef1
            (fun y ey hy => by simp [Src.NatMap.get?] at hy) hfacts hsmem hmemEq0 hent⟩

theorem checkSummaries_get {p : Program} {sums : Array (Option CallSummary)} {g : FunId}
    {s : CallSummary} (h : checkSummaries p sums = true) (hs : sums[g]? = some (some s)) :
    checkSummary p sums g = true := by
  unfold checkSummaries at h
  rw [List.all_eq_true] at h
  have hg := h g (List.mem_range.2 (Array.getElem?_eq_some_iff.mp hs).1)
  rw [hs] at hg
  exact hg

theorem checkSummary_spec {p : Program} {sums : Array (Option CallSummary)} {g : FunId}
    {F : Func} {s : CallSummary} (h : checkSummary p sums g = true)
    (hF : p.funcs[g]? = some F) (hs : sums[g]? = some (some s)) :
    noDupVRegs F.params = true ∧
    (∃ b0 sb0, F.blocks[0]? = some b0 ∧ s.blocks[0]? = some (some sb0) ∧
      sumEntryOk F.params s.odd sb0.entry = true) ∧
    (∀ L sb, L < F.blocks.size → s.blocks[L]? = some (some sb) →
      checkSumBlock sums F s.blocks L sb = true) := by
  unfold checkSummary at h
  rw [hF, hs] at h
  simp only [Bool.and_eq_true, List.all_eq_true, checkSumBlockAt_eq] at h
  obtain ⟨⟨⟨hnd, _⟩, h0⟩, hall⟩ := h
  refine ⟨hnd, ?_, fun L sb hL hsb => ?_⟩
  · rcases hb0 : F.blocks[0]? with _ | b0 <;> rcases hs0 : s.blocks[0]? with _ | _ | sb0 <;>
      simp only [hb0, hs0, Bool.false_eq_true] at h0
    exact ⟨b0, sb0, by first | exact hb0 | rfl, by first | exact hs0 | rfl, h0⟩
  · have hc := hall L (List.mem_range.2 hL)
    rw [hsb] at hc
    exact hc

theorem sumEntryOk_holds {params : List VReg} {odd : List Nat} {inv : BlockInv}
    {vals : List Word} {ρ : Env} {mem : X86.Memory} {ctx : Word}
    (hok : sumEntryOk params odd inv = true) (hshape : inv.isSumShape = true)
    (hnd : noDupVRegs params = true) (hbp : bindParams {} params vals = some ρ)
    (hodd : OddAt odd vals) : inv.Holds ρ ρ mem ctx := by
  unfold sumEntryOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨hseq, hdef⟩, hfacts⟩ := hok
  unfold BlockInv.isSumShape at hshape
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hshape
  obtain ⟨⟨hmf, htgt⟩, hmem⟩ := hshape
  refine ⟨hmf, fun x hx => ?_, (fun q hq => by rw [htgt] at hq; cases hq),
    (fun q hq => by rw [hseq] at hq; cases hq), fun f hf => ?_,
    fun mf hmf => by rw [hmem] at hmf; cases hmf⟩
  · obtain ⟨v, _, hv⟩ := bindParams_mem_val hbp x (by simpa using hdef x hx)
    simp [hv]
  · obtain ⟨i, hi, hfi⟩ := hfacts f hf
    cases hx : params[i]? with
    | none => simp only [hx, Bool.false_eq_true] at hfi
    | some x =>
        simp only [hx, beq_iff_eq] at hfi
        obtain ⟨v, hv, hoddv⟩ := hodd i hi
        subst hfi
        exact ⟨v, 1, bindParams_nodup_get hnd hbp hx hv, rfl, hoddv⟩

/-! ## The summary state invariant -/

/-- The frame `fr` is suspended at a call of a summarised function whose summary arguments were
odd: the summary then promises odd results. -/
def PendingOdd (p : Program) (sums : Array (Option CallSummary)) (fr : Frame) : Prop :=
  ∃ F B g as s argVals, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
    B.body[fr.pos - 1]? = some (.call fr.dsts g as) ∧ sums[g]? = some (some s) ∧
    evalArgs fr.env as = some argVals ∧ OddAt s.odd argVals

/-- The results `vals` returned to the suspended frame `fr` are odd if its pending call
promises so. -/
def ResultOk (p : Program) (sums : Array (Option CallSummary)) (fr : Frame)
    (vals : List Word) : Prop :=
  PendingOdd p sums fr → ∀ v ∈ vals, OddWord v

/-- Whether the frame above the callers `rest` must return odd results. -/
def NeedsOdd (p : Program) (sums : Array (Option CallSummary)) : List Frame → Prop
  | [] => False
  | c :: _ => PendingOdd p sums c

/-- The running frame `fr` returns `vals` with its next step. -/
def Returns (p : Program) (fr : Frame) (vals : List Word) : Prop :=
  ∃ F B as, p.funcs[fr.fn]? = some F ∧ F.blocks[fr.label]? = some B ∧
    ¬ fr.pos < B.body.size ∧ B.term = .ret as ∧ evalArgs fr.env as = some vals

/-- The running frame `fr` follows the summary of its function: it is inside the call-free
segment `done ++ rem` of its block, whose fact plan `inv` held at the segment's start
`(ρ₀, mem₀)`, and the rest of the block checks from the symbolic state after the segment. -/
structure TopSum (p : Program) (sums : Array (Option CallSummary)) (ctx : Word)
    (mem : X86.Memory) (fr : Frame) : Type where
  F : Func
  s : CallSummary
  B : Block
  hF : p.funcs[fr.fn]? = some F
  hS : sums[fr.fn]? = some (some s)
  hB : F.blocks[fr.label]? = some B
  pre : List Stmt
  done : List Stmt
  rem : List Stmt
  calls : List CallSplit
  inv : BlockInv
  invs : List BlockInv
  hBody : B.body.toList = pre ++ (done ++ rem) ++ callsTail calls
  hNoCall : ∀ x ∈ done ++ rem, x.isCall = false
  hCallsNoCall : ∀ c ∈ calls, ∀ x ∈ c.after, x.isCall = false
  hPos : fr.pos = pre.length + done.length
  ρ₀ : Env
  mem₀ : X86.Memory
  hFresh : ∀ u, funcRegBound F ≤ u → ρ₀[u]? = none
  hShape : inv.isSumShape = true
  hInv : inv.Holds ρ₀ ρ₀ mem₀ ctx
  hDone : execList ρ₀ mem₀ ctx done = some (fr.env, mem)
  hRest : checkSumCalls sums F s.blocks B.term (srcSeg (funcRegBound F) inv (done ++ rem))
    calls invs = true

/-- The suspended frame `fr` follows the summary of its function: once its callee returns
results `ResultOk` accepts, the planned post-call facts `postInv` hold and the rest of the
block checks from them. -/
structure CallerSum (p : Program) (sums : Array (Option CallSummary)) (ctx : Word)
    (fr : Frame) : Type where
  F : Func
  s : CallSummary
  B : Block
  hF : p.funcs[fr.fn]? = some F
  hS : sums[fr.fn]? = some (some s)
  hB : F.blocks[fr.label]? = some B
  pre : List Stmt
  seg : List Stmt
  calls : List CallSplit
  postInv : BlockInv
  invs : List BlockInv
  hBody : B.body.toList = pre ++ seg ++ callsTail calls
  hNoCall : ∀ x ∈ seg, x.isCall = false
  hCallsNoCall : ∀ c ∈ calls, ∀ x ∈ c.after, x.isCall = false
  hPos : fr.pos = pre.length
  hFresh : ∀ u, funcRegBound F ≤ u → fr.env[u]? = none
  hDstsLt : ∀ x ∈ fr.dsts, x < funcRegBound F
  hShape : postInv.isSumShape = true
  hResume : ∀ (mem' : X86.Memory) vals ρ', ResultOk p sums fr vals →
    bindParams fr.env fr.dsts vals = some ρ' → postInv.Holds ρ' ρ' mem' ctx
  hRest : checkSumCalls sums F s.blocks B.term (srcSeg (funcRegBound F) postInv seg)
    calls invs = true

/-- Every suspended frame whose own caller waits for odd results follows its summary. -/
def ChainOk (p : Program) (sums : Array (Option CallSummary)) (ctx : Word) : List Frame → Prop
  | [] => True
  | c :: rest => (NeedsOdd p sums rest → Nonempty (CallerSum p sums ctx c)) ∧ ChainOk p sums ctx rest

/-- The summary invariant of a source state: every frame whose caller waits for odd results
follows its function's summary. -/
def SummaryInv (p : Program) (sums : Array (Option CallSummary)) (s : State) : Prop :=
  match s.stack with
  | [] => True
  | fr :: rest =>
      (NeedsOdd p sums rest → Nonempty (TopSum p sums s.ctx s.mem fr)) ∧ ChainOk p sums s.ctx rest

theorem SummaryInv.single {p : Program} {sums : Array (Option CallSummary)} {mem : X86.Memory}
    {ctx : Word} {fr : Frame} : SummaryInv p sums { mem, ctx, stack := [fr] } := by
  simp [SummaryInv, ChainOk, NeedsOdd]

/-- An odd result promised to the frame suspended at `.call rs g as` with summary arguments
`argVals`. -/
theorem ResultOk.oddOfCall {p : Program} {sums : Array (Option CallSummary)} {fr : Frame}
    {F : Func} {B : Block} {rs : List VReg} {g : FunId} {as : List Arg}
    {argVals vals : List Word}
    (hres : ResultOk p sums { fr with pos := fr.pos + 1, dsts := rs } vals)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : fr.pos < B.body.size) (hget : B.body[fr.pos] = .call rs g as)
    (hev : evalArgs fr.env as = some argVals) :
    ∀ s, sums[g]? = some (some s) → OddAt s.odd argVals → ∀ v ∈ vals, OddWord v :=
  fun s hs hodd => hres ⟨F, B, g, as, s, argVals, hF, hB,
    by
      show B.body[fr.pos + 1 - 1]? = some (.call rs g as)
      rw [Nat.add_sub_cancel, Array.getElem?_eq_getElem hlt, hget], hs, hev, hodd⟩

theorem pendingOdd_call {p : Program} {sums : Array (Option CallSummary)} {fr : Frame}
    {F : Func} {B : Block} {rs : List VReg} {g : FunId} {as : List Arg} {vals : List Word}
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : fr.pos < B.body.size) (hget : B.body[fr.pos] = .call rs g as)
    (hev : evalArgs fr.env as = some vals)
    (hpend : PendingOdd p sums { fr with pos := fr.pos + 1, dsts := rs }) :
    ∃ s, sums[g]? = some (some s) ∧ OddAt s.odd vals := by
  obtain ⟨F', B', g', as', s, av, hF', hB', hget', hs, hev', hodd⟩ := hpend
  cases (Option.some.inj (hF'.symm.trans hF) : F' = F)
  cases (Option.some.inj (hB'.symm.trans hB) : B' = B)
  have hget'' : B.body[fr.pos + 1 - 1]? = some (.call rs g' as') := hget'
  rw [Nat.add_sub_cancel, Array.getElem?_eq_getElem hlt, hget] at hget''
  simp only [Option.some.injEq, Stmt.call.injEq] at hget''
  obtain ⟨_, rfl, rfl⟩ := hget''
  have hav : av = vals := Option.some.inj (hev'.symm.trans hev)
  subst hav
  exact ⟨s, hs, hodd⟩

/-! ## Building and stepping `TopSum` -/

theorem topSum_atBlock {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {s : CallSummary} {B : Block} {sb : SumBlock}
    (hF : p.funcs[fr.fn]? = some F) (hS : sums[fr.fn]? = some (some s))
    (hB : F.blocks[fr.label]? = some B)
    (hchk : checkSumBlock sums F s.blocks fr.label sb = true) (hpos : fr.pos = 0)
    (hFresh : ∀ u, funcRegBound F ≤ u → fr.env[u]? = none)
    (hinv : sb.entry.Holds fr.env fr.env mem ctx) :
    Nonempty (TopSum p sums ctx mem fr) := by
  unfold checkSumBlock at hchk
  rw [hB] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hshape, hrest⟩ := hchk
  have hsplit := splitByCalls_eq B.body.toList
  generalize splitByCalls B.body.toList = pr at hrest hsplit
  obtain ⟨seg0, calls⟩ := pr
  obtain ⟨hbody, hnc0, hncc⟩ := hsplit
  exact ⟨{
    F := F, s := s, B := B, hF := hF, hS := hS, hB := hB, pre := [], done := [], rem := seg0
    calls := calls, inv := sb.entry
    invs := sb.afterCalls
    hBody := by rw [hbody, reconBody_eq_append]; simp
    hNoCall := by simpa using hnc0
    hCallsNoCall := hncc
    hPos := by simp [hpos]
    ρ₀ := fr.env, mem₀ := mem, hFresh := hFresh, hShape := hshape, hInv := hinv
    hDone := rfl
    hRest := by simpa using hrest }⟩

theorem topSum_enter {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {g : FunId} {s : CallSummary} {vals : List Word} {callee : Frame}
    (hsums : checkSummaries p sums = true) (hs : sums[g]? = some (some s))
    (hodd : OddAt s.odd vals) (hent : enter p g vals = some callee) :
    Nonempty (TopSum p sums ctx mem callee) := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hent
  obtain ⟨F, hF, ρ, hbp, rfl⟩ := hent
  obtain ⟨hnd, ⟨b0, sb0, hb0, hs0, hok⟩, hall⟩ :=
    checkSummary_spec (checkSummaries_get hsums hs) hF hs
  have hblk := hall 0 sb0 (Array.getElem?_eq_some_iff.mp hb0).1 hs0
  have hshape : sb0.entry.isSumShape = true := by
    unfold checkSumBlock at hblk
    rw [hb0] at hblk
    simp only [Bool.and_eq_true] at hblk
    exact hblk.1
  exact topSum_atBlock hF hs hb0 hblk rfl
    (bindParams_keys_lt (fun _ _ => env_empty _) (fun _ hp => funcRegBound_param hp) hbp)
    (sumEntryOk_holds hok hshape hnd hbp hodd)

theorem topSum_stmt {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem mem' : X86.Memory} {fr : Frame} {F : Func} {B : Block} {st : Stmt} {ρ' : Env}
    (t : TopSum p sums ctx mem fr)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : fr.pos < B.body.size) (hget : B.body[fr.pos] = st) (hnc : st.isCall = false)
    (hex : st.exec fr.env mem ctx = some (ρ', mem')) :
    Nonempty (TopSum p sums ctx mem' { fr with pos := fr.pos + 1, env := ρ' }) := by
  obtain ⟨F', s, B', hF', hS, hB', pre, done, rem, calls, inv, invs, hBody, hNoCall,
    hCallsNoCall, hPos, ρ₀, mem₀, hFresh, hShape, hInv, hDone, hRest⟩ := t
  cases (Option.some.inj (hF'.symm.trans hF) : F' = F)
  cases (Option.some.inj (hB'.symm.trans hB) : B' = B)
  have hopt : B.body.toList[fr.pos]? = some st := by
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, hget]
  cases rem with
  | nil =>
      exfalso
      cases calls with
      | nil =>
          have hlen := congrArg List.length hBody
          simp only [Array.length_toList, List.length_append, List.length_nil, callsTail] at hlen
          omega
      | cons c cs =>
          have hc : B.body.toList[fr.pos]? = some (.call c.rs c.fn c.args) := by
            rw [hBody, List.append_nil, callsTail, hPos]
            simp [List.append_assoc]
          have hst : Stmt.call c.rs c.fn c.args = st := Option.some.inj (hc.symm.trans hopt)
          subst hst
          simp [IxCC.Lir.Stmt.isCall] at hnc
  | cons r rem' =>
      have hr : B.body.toList[fr.pos]? = some r := by
        rw [hBody, hPos]
        simp [List.append_assoc]
      have hrs : r = st := Option.some.inj (hr.symm.trans hopt)
      cases hrs
      have hconcat : (done ++ [st]) ++ rem' = done ++ st :: rem' := by simp
      exact ⟨{
        F := F, s := s, B := B, hF := hF, hS := hS, hB := hB, pre := pre
        done := done ++ [st], rem := rem', calls := calls, inv := inv, invs := invs
        hBody := by rw [hconcat]; exact hBody
        hNoCall := by rw [hconcat]; exact hNoCall
        hCallsNoCall := hCallsNoCall
        hPos := by simp [hPos, Nat.add_assoc]
        ρ₀ := ρ₀, mem₀ := mem₀, hFresh := hFresh, hShape := hShape, hInv := hInv
        hDone := execList_snoc hDone hex
        hRest := by rw [hconcat]; exact hRest }⟩

theorem TopSum.atTerm {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block}
    (t : TopSum p sums ctx mem fr)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) :
    ∃ s st ρs mem₀ snaps, sums[fr.fn]? = some (some s) ∧
      SegInv st ρs mem₀ fr.env mem fr.env mem₀ ctx snaps ∧
      checkSumTerm sums F s.blocks st B.term = true ∧
      (∀ u, funcRegBound F ≤ u → fr.env[u]? = none) := by
  obtain ⟨F', s, B', hF', hS, hB', pre, done, rem, calls, inv, invs, hBody, hNoCall,
    hCallsNoCall, hPos, ρ₀, mem₀, hFresh, hShape, hInv, hDone, hRest⟩ := t
  cases (Option.some.inj (hF'.symm.trans hF) : F' = F)
  cases (Option.some.inj (hB'.symm.trans hB) : B' = B)
  have hlen := congrArg List.length hBody
  simp only [Array.length_toList, List.length_append] at hlen
  cases rem with
  | cons r rem' => exfalso; simp only [List.length_cons] at hlen; omega
  | nil =>
      cases calls with
      | cons c cs => exfalso; simp only [callsTail, List.length_cons] at hlen; omega
      | nil =>
          cases invs with
          | cons _ _ => simp [checkSumCalls] at hRest
          | nil =>
              simp only [checkSumCalls, List.append_nil] at hRest
              obtain ⟨ρs, snaps, hseg⟩ := srcSeg_sound fr.env hShape hInv hFresh hDone
              exact ⟨s, _, ρs, mem₀, snaps, hS, hseg, hRest,
                execList_keys_lt hFresh (fun x hx => (funcRegBound_block_ge hB).2.1 x
                  (by rw [hBody]; simp [hx])) hDone⟩

theorem topSum_call {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {rs : List VReg} {g : FunId}
    {as : List Arg} {vals : List Word}
    (t : TopSum p sums ctx mem fr)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : fr.pos < B.body.size) (hget : B.body[fr.pos] = .call rs g as)
    (hev : evalArgs fr.env as = some vals) :
    Nonempty (CallerSum p sums ctx { fr with pos := fr.pos + 1, dsts := rs }) := by
  obtain ⟨F', s, B', hF', hS, hB', pre, done, rem, calls, inv, invs, hBody, hNoCall,
    hCallsNoCall, hPos, ρ₀, mem₀, hFresh, hShape, hInv, hDone, hRest⟩ := t
  cases (Option.some.inj (hF'.symm.trans hF) : F' = F)
  cases (Option.some.inj (hB'.symm.trans hB) : B' = B)
  have hopt : B.body.toList[fr.pos]? = some (.call rs g as) := by
    rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt, hget]
  cases rem with
  | cons r rem' =>
      exfalso
      have hr : B.body.toList[fr.pos]? = some r := by
        rw [hBody, hPos]
        simp [List.append_assoc]
      have hrc : r = .call rs g as := Option.some.inj (hr.symm.trans hopt)
      have hnc := hNoCall r (by simp)
      rw [hrc] at hnc
      simp [IxCC.Lir.Stmt.isCall] at hnc
  | nil =>
      cases calls with
      | nil =>
          exfalso
          have hlen := congrArg List.length hBody
          simp only [Array.length_toList, List.length_append, List.length_nil, callsTail] at hlen
          omega
      | cons c cs =>
          have hc : B.body.toList[fr.pos]? = some (.call c.rs c.fn c.args) := by
            rw [hBody, List.append_nil, callsTail, hPos]
            simp [List.append_assoc]
          have hcc : Stmt.call c.rs c.fn c.args = .call rs g as := Option.some.inj (hc.symm.trans hopt)
          simp only [Stmt.call.injEq] at hcc
          obtain ⟨rfl, rfl, rfl⟩ := hcc
          cases invs with
          | nil => simp [checkSumCalls] at hRest
          | cons postInv restInvs =>
              simp only [checkSumCalls, List.append_nil, Bool.and_eq_true] at hRest
              obtain ⟨⟨hshape', hafter⟩, hnext⟩ := hRest
              obtain ⟨ρs, snaps, hseg⟩ := srcSeg_sound fr.env hShape hInv hFresh hDone
              have hb := hBody
              rw [List.append_nil, callsTail, reconBody_eq_append] at hb
              exact ⟨{
                F := F, s := s, B := B, hF := hF, hS := hS, hB := hB
                pre := pre ++ done ++ [.call c.rs c.fn c.args], seg := c.after, calls := cs
                postInv := postInv, invs := restInvs
                hBody := by simpa [List.append_assoc] using hb
                hNoCall := hCallsNoCall c (by simp)
                hCallsNoCall := fun c' hc' => hCallsNoCall c' (by simp [hc'])
                hPos := by simp [hPos, Nat.add_assoc]
                hFresh := execList_keys_lt hFresh (fun x hx => (funcRegBound_block_ge hB).2.1 x
                  (by rw [hBody]; simp [hx])) hDone
                hDstsLt := fun x hx => (funcRegBound_block_ge hB).2.1 (.call c.rs c.fn c.args)
                  (by rw [hBody, callsTail]; simp) x (by simpa [Stmt.defs] using hx)
                hShape := hshape'
                hResume := fun mem' vals' ρ' hres hbp =>
                  checkAfterCall_sound hseg hafter hev
                    (ResultOk.oddOfCall hres hF hB hlt hget hev) hbp hbp
                hRest := hnext }⟩

theorem CallerSum.resume {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {c : Frame} {vals : List Word} {ρ : Env} (mem : X86.Memory)
    (cs : CallerSum p sums ctx c) (hres : ResultOk p sums c vals)
    (hbp : bindParams c.env c.dsts vals = some ρ) :
    Nonempty (TopSum p sums ctx mem { c with env := ρ, dsts := [] }) :=
  ⟨{ F := cs.F, s := cs.s, B := cs.B, hF := cs.hF, hS := cs.hS, hB := cs.hB
     pre := cs.pre, done := [], rem := cs.seg, calls := cs.calls, inv := cs.postInv
     invs := cs.invs
     hBody := by simpa using cs.hBody
     hNoCall := by simpa using cs.hNoCall
     hCallsNoCall := cs.hCallsNoCall
     hPos := by simpa using cs.hPos
     ρ₀ := ρ, mem₀ := mem
     hFresh := bindParams_keys_lt cs.hFresh cs.hDstsLt hbp
     hShape := cs.hShape
     hInv := cs.hResume mem vals ρ hres hbp
     hDone := rfl
     hRest := by simpa using cs.hRest }⟩

/-! ## Terminators -/

theorem topSum_edge {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {s : CallSummary}
    {ρ₁₀ ρ ρ' : Env} {snaps : MemSnaps}
    {srcEnv : Src.NatMap SymExpr} {srcDef : Src.NatSet} {facts : List PFact}
    {smem : SymMem} {memEq0 : List MemFact} {e : Edge} {tB : Block} {vals : List Word}
    (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hS : sums[fr.fn]? = some (some s))
    (hsrc : ∀ x v, ρ[x]? = some v → (srcLookup srcEnv x).eval ρ₁₀ ctx snaps = some v)
    (hdef : ∀ x, srcDef.contains x = true → ρ[x]?.isSome = true)
    (hfacts : FactsHold ρ₁₀ ctx snaps facts)
    (hsmem : applyWrites ρ₁₀ ctx snaps (snaps 0) smem = some mem)
    (hmemEq0 : ∀ m0 ∈ memEq0, ∃ va vv,
      m0.addr.eval ρ₁₀ ctx snaps = some va ∧ m0.val.eval ρ₁₀ ctx snaps = some vv ∧
      (snaps 0).read m0.width va = vv)
    (hFresh : ∀ u, funcRegBound F ≤ u → ρ[u]? = none)
    (hchk : checkSumEdge F s.blocks srcEnv srcDef facts smem memEq0 e = true)
    (htB : F.blocks[e.target]? = some tB) (hev : evalArgs ρ e.args = some vals)
    (hbp : bindParams ρ tB.params vals = some ρ') :
    Nonempty (TopSum p sums ctx mem { fr with label := e.target, pos := 0, env := ρ' }) := by
  obtain ⟨sb, hsb, hinv⟩ := checkSumEdge_sound hsrc hdef hfacts hsmem hmemEq0 hchk htB hev hbp
  obtain ⟨_, _, hall⟩ := checkSummary_spec (checkSummaries_get hsums hS) hF hS
  exact topSum_atBlock hF hS htB (hall _ sb (Array.getElem?_eq_some_iff.mp htB).1 hsb) rfl
    (bindParams_keys_lt hFresh (funcRegBound_block_ge htB).1 hbp) hinv

theorem topSum_segEdge {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {s : CallSummary} {st : SegState}
    {ρs ρ ρ' ρ₂ : Env} {mem₀ mem₂ : X86.Memory} {snaps : MemSnaps} {facts : List PFact}
    {e : Edge} {tB : Block} {vals : List Word}
    (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hS : sums[fr.fn]? = some (some s))
    (hseg : SegInv st ρs mem₀ ρ mem ρ₂ mem₂ ctx snaps)
    (hFresh : ∀ u, funcRegBound F ≤ u → ρ[u]? = none)
    (hchk : checkSumEdge F s.blocks st.srcEnv st.srcDef facts st.smem1 st.memEq0 e = true)
    (hfacts : FactsHold ρs ctx snaps facts)
    (htB : F.blocks[e.target]? = some tB) (hev : evalArgs ρ e.args = some vals)
    (hbp : bindParams ρ tB.params vals = some ρ') :
    Nonempty (TopSum p sums ctx mem { fr with label := e.target, pos := 0, env := ρ' }) :=
  topSum_edge hsums hF hS hseg.srcEnvEval hseg.srcDefOk hfacts
    (by rw [hseg.snaps0]; exact hseg.smem1Ok)
    (fun m hm => by rw [hseg.snaps0]; exact hseg.memEq0Ok m hm) hFresh hchk htB hev hbp

theorem topSum_jump {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {e : Edge} {tB : Block}
    {vals : List Word} {ρ' : Env}
    (t : TopSum p sums ctx mem fr) (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) (hterm : B.term = .jump e)
    (htB : F.blocks[e.target]? = some tB) (hev : evalArgs fr.env e.args = some vals)
    (hbp : bindParams fr.env tB.params vals = some ρ') :
    Nonempty (TopSum p sums ctx mem { fr with label := e.target, pos := 0, env := ρ' }) := by
  obtain ⟨s, st, ρs, mem₀, snaps, hS, hseg, hchk, hFresh⟩ := t.atTerm hF hB hlt
  rw [hterm] at hchk
  simp only [checkSumTerm] at hchk
  exact topSum_segEdge hsums hF hS hseg hFresh hchk hseg.factsHold htB hev hbp

theorem topSum_br {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {c : Cond} {w : Width}
    {a b : Arg} {tE fE e : Edge} {va vb : Word} {tB : Block} {vals : List Word} {ρ' : Env}
    (t : TopSum p sums ctx mem fr) (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) (hterm : B.term = .br c w a b tE fE)
    (ha : a.eval fr.env = some va) (hb : b.eval fr.env = some vb)
    (he : e = if c.holds w va vb then tE else fE)
    (htB : F.blocks[e.target]? = some tB) (hev : evalArgs fr.env e.args = some vals)
    (hbp : bindParams fr.env tB.params vals = some ρ') :
    Nonempty (TopSum p sums ctx mem { fr with label := e.target, pos := 0, env := ρ' }) := by
  obtain ⟨s, st, ρs, mem₀, snaps, hS, hseg, hchk, hFresh⟩ := t.atTerm hF hB hlt
  rw [hterm] at hchk
  have hea := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval ha)
  have heb := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hb)
  cases hcf : condFromFactsEx st.facts c w (argToSym (srcLookup st.srcEnv) a).norm
      (argToSym (srcLookup st.srcEnv) b).norm with
  | some r =>
      have hr := condFromFactsEx_sound hseg.factsHold hcf hea heb
      rw [hr] at he
      cases r with
      | true =>
          simp only [↓reduceIte] at he
          subst he
          simp only [checkSumTerm, hcf] at hchk
          exact topSum_segEdge hsums hF hS hseg hFresh hchk hseg.factsHold htB hev hbp
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          subst he
          simp only [checkSumTerm, hcf] at hchk
          exact topSum_segEdge hsums hF hS hseg hFresh hchk hseg.factsHold htB hev hbp
  | none =>
      simp only [checkSumTerm, hcf, Bool.and_eq_true] at hchk
      cases hc : c.holds w va vb with
      | true =>
          rw [hc] at he
          simp only [↓reduceIte] at he
          subst he
          exact topSum_segEdge hsums hF hS hseg hFresh hchk.1
            (factsHold_addFact hseg.factsHold hea heb hc) htB hev hbp
      | false =>
          rw [hc] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          subst he
          exact topSum_segEdge hsums hF hS hseg hFresh hchk.2
            (factsHold_addFact hseg.factsHold hea heb hc) htB hev hbp

theorem topSum_brOvf {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {o : Ovf} {x : VReg}
    {a b : Arg} {ok ovf e : Edge} {va vb : Word} {tB : Block} {vals : List Word} {ρ' : Env}
    (t : TopSum p sums ctx mem fr) (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) (hterm : B.term = .brOvf o x a b ok ovf)
    (ha : a.eval fr.env = some va) (hb : b.eval fr.env = some vb)
    (he : e = if (o.eval va vb).2 then ovf else ok)
    (htB : F.blocks[e.target]? = some tB)
    (hev : evalArgs (fr.env.insert x (o.eval va vb).1) e.args = some vals)
    (hbp : bindParams (fr.env.insert x (o.eval va vb).1) tB.params vals = some ρ') :
    Nonempty (TopSum p sums ctx mem { fr with label := e.target, pos := 0, env := ρ' }) := by
  obtain ⟨s, st, ρs, mem₀, snaps, hS, hseg, hchk, hFresh⟩ := t.atTerm hF hB hlt
  rw [hterm] at hchk
  have hea := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval ha)
  have heb := SymExpr.norm_sound (argToSym_eval hseg.srcEnvEval hb)
  have hres := ovfToSym_eval (o := o) hea heb
  have hFresh' : ∀ u, funcRegBound F ≤ u → (fr.env.insert x (o.eval va vb).1)[u]? = none := by
    intro u hu
    have hxlt : x < funcRegBound F :=
      (funcRegBound_block_ge hB).2.2 x (by simp [hterm, Term.defs])
    rw [env_insert_ne _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hxlt hu))]
    exact hFresh u hu
  have hsrc' : ∀ y v, (fr.env.insert x (o.eval va vb).1)[y]? = some v →
      (srcLookup (st.srcEnv.insert x (ovfToSym o
        (argToSym (srcLookup st.srcEnv) a).norm
        (argToSym (srcLookup st.srcEnv) b).norm)) y).eval ρs ctx snaps = some v := by
    intro y v hy
    rw [env_insert_get] at hy
    unfold srcLookup Src.NatMap.getD
    rw [Src.NatMap.get?_insert]
    by_cases hyx : y = x
    · subst hyx
      simp only [↓reduceIte, Option.some.injEq] at hy
      subst hy
      simp only [↓reduceIte, Option.getD_some]
      exact hres
    · have hxy : x ≠ y := Ne.symm hyx
      simp only [hxy, ↓reduceIte] at hy
      simp only [hyx, ↓reduceIte]
      exact hseg.srcEnvEval y v hy
  have hdef' : ∀ y, (st.srcDef.insert x).contains y = true →
      (fr.env.insert x (o.eval va vb).1)[y]?.isSome = true := by
    intro y hy
    rw [natSet_contains_insert, Bool.or_eq_true, beq_iff_eq] at hy
    rw [env_insert_get]
    rcases hy with rfl | hy
    · simp
    · split
      · rfl
      · exact hseg.srcDefOk y hy
  have hsmem : applyWrites ρs ctx snaps (snaps 0) st.smem1 = some mem := by
    rw [hseg.snaps0]
    exact hseg.smem1Ok
  have hmemEq0 : ∀ m0 ∈ st.memEq0, ∃ va vv,
      m0.addr.eval ρs ctx snaps = some va ∧ m0.val.eval ρs ctx snaps = some vv ∧
      (snaps 0).read m0.width va = vv :=
    fun m hm => by rw [hseg.snaps0]; exact hseg.memEq0Ok m hm
  cases hof : ovfFromFacts st.facts o (argToSym (srcLookup st.srcEnv) a).norm
      (argToSym (srcLookup st.srcEnv) b).norm with
  | some r =>
      have hr := ovfFromFacts_sound hseg.factsHold hof hea heb
      rw [hr] at he
      cases r with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          subst he
          simp only [checkSumTerm, hof] at hchk
          exact topSum_edge hsums hF hS hsrc' hdef' hseg.factsHold hsmem hmemEq0 hFresh' hchk
            htB hev hbp
      | true =>
          simp only [↓reduceIte] at he
          subst he
          simp only [checkSumTerm, hof] at hchk
          exact topSum_edge hsums hF hS hsrc' hdef' hseg.factsHold hsmem hmemEq0 hFresh' hchk
            htB hev hbp
  | none =>
      simp only [checkSumTerm, hof, Bool.and_eq_true] at hchk
      cases hc : (o.eval va vb).2 with
      | false =>
          rw [hc] at he
          simp only [Bool.false_eq_true, ↓reduceIte] at he
          subst he
          exact topSum_edge hsums hF hS hsrc' hdef' hseg.factsHold hsmem hmemEq0 hFresh' hchk.1
            htB hev hbp
      | true =>
          rw [hc] at he
          simp only [↓reduceIte] at he
          subst he
          exact topSum_edge hsums hF hS hsrc' hdef' hseg.factsHold hsmem hmemEq0 hFresh' hchk.2
            htB hev hbp

theorem topSum_retOdd {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {as : List Arg} {vals : List Word}
    (t : TopSum p sums ctx mem fr)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) (hterm : B.term = .ret as)
    (hev : evalArgs fr.env as = some vals) : ∀ v ∈ vals, OddWord v := by
  obtain ⟨s, st, ρs, mem₀, snaps, _, hseg, hchk, _⟩ := t.atTerm hF hB hlt
  rw [hterm] at hchk
  simp only [checkSumTerm, List.all_eq_true] at hchk
  exact evalArgs_odd hev fun a ha v hv => argOddIn_sound hseg (hchk a ha) hv

theorem topSum_tail {p : Program} {sums : Array (Option CallSummary)} {ctx : Word}
    {mem : X86.Memory} {fr : Frame} {F : Func} {B : Block} {g : FunId} {as : List Arg}
    {vals : List Word} {callee : Frame}
    (t : TopSum p sums ctx mem fr) (hsums : checkSummaries p sums = true)
    (hF : p.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hlt : ¬ fr.pos < B.body.size) (hterm : B.term = .tail g as)
    (hev : evalArgs fr.env as = some vals) (hent : enter p g vals = some callee) :
    Nonempty (TopSum p sums ctx mem callee) := by
  obtain ⟨s, st, ρs, mem₀, snaps, _, hseg, hchk, _⟩ := t.atTerm hF hB hlt
  rw [hterm] at hchk
  simp only [checkSumTerm] at hchk
  obtain ⟨s', hs', hodd⟩ := summaryArgsOdd_sound hseg hchk hev
  exact topSum_enter hsums hs' hodd hent

/-! ## Preservation -/

theorem takeEdge_next {F : Func} {s s' : State} {fr : Frame} {rest : List Frame} {ρ : Env}
    {e : Edge} {b : Bool} (h : takeEdge F s fr rest ρ e = .next s' b) :
    ∃ tB vals ρ', evalArgs ρ e.args = some vals ∧ F.blocks[e.target]? = some tB ∧
      bindParams ρ tB.params vals = some ρ' ∧
      s' = { s with stack := { fr with label := e.target, pos := 0, env := ρ' } :: rest } := by
  unfold takeEdge at h
  cases hev : evalArgs ρ e.args with
  | none => rw [hev] at h; cases h
  | some vals =>
      cases hblk : F.blocks[e.target]? with
      | none => rw [hev, hblk] at h; cases h
      | some tB =>
          rw [hev, hblk] at h
          dsimp only at h
          cases hbp : bindParams ρ tB.params vals with
          | none => rw [hbp] at h; cases h
          | some ρ' =>
              rw [hbp] at h
              simp only [Step.next.injEq] at h
              exact ⟨tB, vals, ρ', rfl, rfl, hbp, h.1.symm⟩

/-- `SummaryInv` holds along every step of `p` when the summaries `sums` check against `p`. -/
theorem SummaryInv.preserved {p : Program} {sums : Array (Option CallSummary)} {s s' : State}
    {b : Bool} (hsums : checkSummaries p sums = true) (h : SummaryInv p sums s)
    (hstep : step p s = .next s' b) : SummaryInv p sums s' := by
  obtain ⟨mem, ctx, stack⟩ := s
  cases stack with
  | nil => simp [IxCC.Lir.step] at hstep
  | cons fr rest =>
  simp only [SummaryInv] at h
  obtain ⟨htop, hchain⟩ := h
  unfold IxCC.Lir.step at hstep
  dsimp only at hstep
  cases hF : p.funcs[fr.fn]? with
  | none => rw [hF] at hstep; cases hstep
  | some F =>
  rw [hF] at hstep
  dsimp only at hstep
  cases hB : F.blocks[fr.label]? with
  | none => rw [hB] at hstep; cases hstep
  | some B =>
  rw [hB] at hstep
  dsimp only at hstep
  by_cases hlt : fr.pos < B.body.size
  · simp only [hlt, ↓reduceDIte] at hstep
    cases hst : B.body[fr.pos] with
    | call rs g as =>
        rw [hst] at hstep
        dsimp only at hstep
        cases hev : evalArgs fr.env as with
        | none => rw [hev] at hstep; cases hstep
        | some vals =>
            rw [hev] at hstep
            simp only [Option.bind_eq_bind, Option.bind_some] at hstep
            cases hent : enter p g vals with
            | none => rw [hent] at hstep; cases hstep
            | some callee =>
                rw [hent] at hstep
                simp only [Step.next.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                simp only [SummaryInv, ChainOk]
                refine ⟨fun hpend => ?_, fun hneed => ?_, hchain⟩
                · obtain ⟨s, hs, hodd⟩ := pendingOdd_call hF hB hlt hst hev hpend
                  exact topSum_enter hsums hs hodd hent
                · obtain ⟨t⟩ := htop hneed
                  exact topSum_call t hF hB hlt hst hev
    | assign _ _ | limb _ _ _ | store _ _ _ =>
        rw [hst] at hstep
        dsimp only at hstep
        rw [← hst] at hstep
        cases hex : (B.body[fr.pos]).exec fr.env mem ctx with
        | none => rw [hex] at hstep; cases hstep
        | some res =>
            obtain ⟨ρ', mem'⟩ := res
            rw [hex] at hstep
            simp only [Step.next.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            simp only [SummaryInv]
            refine ⟨fun hneed => ?_, hchain⟩
            obtain ⟨t⟩ := htop hneed
            exact topSum_stmt t hF hB hlt rfl (by rw [hst]; rfl) hex
  · simp only [hlt, ↓reduceDIte] at hstep
    cases ht : B.term with
    | jump e =>
        rw [ht] at hstep
        dsimp only at hstep
        obtain ⟨tB, vals, ρ', hev, htB, hbp, rfl⟩ := takeEdge_next hstep
        simp only [SummaryInv]
        refine ⟨fun hneed => ?_, hchain⟩
        obtain ⟨t⟩ := htop hneed
        exact topSum_jump t hsums hF hB hlt ht htB hev hbp
    | br c w a b' tE fE =>
        rw [ht] at hstep
        dsimp only at hstep
        cases ha : a.eval fr.env with
        | none => rw [ha] at hstep; cases hstep
        | some va =>
            cases hb : b'.eval fr.env with
            | none => rw [ha, hb] at hstep; cases hstep
            | some vb =>
                rw [ha, hb] at hstep
                dsimp only at hstep
                obtain ⟨tB, vals, ρ', hev, htB, hbp, rfl⟩ := takeEdge_next hstep
                simp only [SummaryInv]
                refine ⟨fun hneed => ?_, hchain⟩
                obtain ⟨t⟩ := htop hneed
                exact topSum_br t hsums hF hB hlt ht ha hb rfl htB hev hbp
    | brOvf o x a b' ok ovf =>
        rw [ht] at hstep
        dsimp only at hstep
        cases ha : a.eval fr.env with
        | none => rw [ha] at hstep; cases hstep
        | some va =>
            cases hb : b'.eval fr.env with
            | none => rw [ha, hb] at hstep; cases hstep
            | some vb =>
                rw [ha, hb] at hstep
                dsimp only at hstep
                obtain ⟨tB, vals, ρ', hev, htB, hbp, rfl⟩ := takeEdge_next hstep
                simp only [SummaryInv]
                refine ⟨fun hneed => ?_, hchain⟩
                obtain ⟨t⟩ := htop hneed
                exact topSum_brOvf t hsums hF hB hlt ht ha hb rfl htB hev hbp
    | ret as =>
        rw [ht] at hstep
        dsimp only at hstep
        cases hev : evalArgs fr.env as with
        | none => rw [hev] at hstep; cases hstep
        | some vals =>
            rw [hev] at hstep
            dsimp only at hstep
            cases rest with
            | nil => cases hstep
            | cons c rest' =>
                dsimp only at hstep
                cases hbp : bindParams c.env c.dsts vals with
                | none => rw [hbp] at hstep; cases hstep
                | some ρ =>
                    rw [hbp] at hstep
                    simp only [Step.next.injEq] at hstep
                    obtain ⟨rfl, rfl⟩ := hstep
                    simp only [ChainOk] at hchain
                    obtain ⟨hcal, hchain'⟩ := hchain
                    simp only [SummaryInv]
                    refine ⟨fun hneed => ?_, hchain'⟩
                    obtain ⟨cs⟩ := hcal hneed
                    exact cs.resume mem (fun hpend => by
                      obtain ⟨t⟩ := htop hpend
                      exact topSum_retOdd t hF hB hlt ht hev) hbp
    | tail g as =>
        rw [ht] at hstep
        dsimp only at hstep
        cases hev : evalArgs fr.env as with
        | none => rw [hev] at hstep; cases hstep
        | some vals =>
            rw [hev] at hstep
            simp only [Option.bind_eq_bind, Option.bind_some] at hstep
            cases hent : enter p g vals with
            | none => rw [hent] at hstep; cases hstep
            | some callee =>
                rw [hent] at hstep
                simp only [Step.next.injEq] at hstep
                obtain ⟨rfl, rfl⟩ := hstep
                simp only [SummaryInv]
                refine ⟨fun hneed => ?_, hchain⟩
                obtain ⟨t⟩ := htop hneed
                exact topSum_tail t hsums hF hB hlt ht hev hent
    | fail _ => rw [ht] at hstep; cases hstep
    | trap => rw [ht] at hstep; cases hstep

/-- A frame returning to a caller waiting for odd results returns odd values. -/
theorem SummaryInv.retOk {p : Program} {sums : Array (Option CallSummary)} {s : State}
    (h : SummaryInv p sums s) {fr c : Frame} {rest : List Frame} {vals : List Word}
    (hs : s.stack = fr :: c :: rest) (hr : Returns p fr vals) : ResultOk p sums c vals := by
  simp only [SummaryInv, hs] at h
  obtain ⟨F, B, as, hF, hB, hlt, hterm, hev⟩ := hr
  intro hpend
  obtain ⟨t⟩ := h.1 hpend
  exact topSum_retOdd t hF hB hlt hterm hev

end IxCC.Lir.Opt
