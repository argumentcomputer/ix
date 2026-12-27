import IxCC.Rt.Proof.SwitchSim

/-!
# Terminators

What each Cfg terminator's lowering leaves in the Lir function at the
position where its code starts: `jump` an edge (`term_jump`), `ret` and
`tcall` their Lir terminators or a `fail natOverflow` (an operand literal
without a word), `trap` a trap, and the fused `switch` on a comparison's
`Bool` a `br` on the comparison (`fused_sim`).
-/

set_option autoImplicit false

namespace IxCC.Rt.Proof

open IxCC.Lir (Word)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Fused switches -/

theorem boolEdge_some (alts : List (Key.CtorKey × Cfg.Edge)) (d : Option Cfg.Edge) (k : Key.CtorKey) :
    boolEdge alts d (some k) = match Cfg.selectEdge k alts none with
      | some e => some e
      | none => d := by
  induction alts with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k', e⟩ := p
    simp only [boolEdge, List.find?_cons, Cfg.selectEdge] at ih ⊢
    by_cases hk : k' = k
    · subst hk; simp
    · have : (some k == some k') = false := by simpa using Ne.symm hk
      simp only [this, hk, ↓reduceIte]
      exact ih

/-- **A fused switch takes the edge Cfg's `switch` selects on the
comparison's `Bool`.** -/
theorem fused_sim {T : Tables} {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {src : Nat} {c : Lir.Cond} {la lb : Lir.Arg} {alts : List (Key.CtorKey × Cfg.Edge)} {d : Option Cfg.Edge}
    {st st' stF : St} (hrun : (fusedSwitch f T src c la lb alts d).run st = .ok ((), st')) (hl : Labels st)
    (ho : Open st) (hg : Grows st' stF) (hC : Ext C stF) {mem : X86.Memory} {ctx : Word}
    {rest : List Lir.Frame} {ρl : Lir.Env} {wa wb : Word} (ha : la.eval ρl = some wa) (hb : lb.eval ρl = some wb)
    {key : Key.CtorKey}
    (hkey : (if c.holds .w64 wa wb then T.known.boolTrue else T.known.boolFalse) = some key)
    {e : Cfg.Edge} (hsel : Cfg.selectEdge key alts d = some e) :
    ∃ pe le, EdgeOk C f T e pe ∧ e.back = decide (e.target ≤ src) ∧ resolveEdge f off starts pe = .ok le ∧
      ReachesEdge lp fn F mem ctx rest (off + st.cur) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        le ρl := by
  unfold fusedSwitch at hrun
  obtain ⟨te, st₁, h₁, h₂⟩ := run_bind hrun
  obtain ⟨fe, st₂, h₃, h₄⟩ := run_bind h₂
  obtain ⟨hg₁, hl₁, hc₁, ha₁, -, -, ho₁, hte⟩ := dflt_run h₁ hl
  obtain ⟨hg₂, hl₂, hc₂, ha₂, -, -, ho₂, hfe⟩ := dflt_run h₃ hl₁
  obtain ⟨t, rfl, hbr, hjt, hjf⟩ := fusedClose_run h₄
  have ho₂' := ho₂ (ho₁ ho)
  have hgF : Grows (closeSt st₂ t) stF := hg
  have hg₂F : Grows st₂ stF := (grows_close ho₂' t).trans hg
  have hcur : st₂.cur = st.cur := hc₂.trans hc₁
  have hacc : st₂.acc = st.acc := ha₂.trans ha₁
  rw [← hcur, ← hacc]
  have hsel' : boolEdge alts d (some key) = some e := by
    rw [boolEdge_some]; rw [selectEdge_dflt] at hsel
    cases h : Cfg.selectEdge key alts none <;> simp only [h] at hsel ⊢ <;> exact hsel
  have hte' := hte (hg₂.trans hg₂F) hC
  have hfe' := hfe hg₂F hC
  cases hcw : c.holds .w64 wa wb with
  | true =>
    simp only [hcw, ↓reduceIte] at hkey
    rw [hkey, hsel'] at hte'
    rcases hte' with ⟨h, -⟩ | ⟨e', pt, he', rfl, hok, hback⟩
    · cases h
    · cases he'
      cases hfe'' : fe with
      | some pf =>
        have := hbr pt pf rfl hfe''
        subst this
        obtain ⟨lt, lf, hlt, hlf, hr⟩ := closed_br (mem := mem) (ctx := ctx) (rest := rest) hF hH hgF hC ha hb
        rw [hcw] at hr
        exact ⟨pt, lt, hok, hback, hlt, hr⟩
      | none =>
        have := hjt pt rfl hfe''
        subst this
        obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH hgF hC ρl
        exact ⟨pt, le, hok, hback, hle, hr⟩
  | false =>
    simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hkey
    rw [hkey, hsel'] at hfe'
    rcases hfe' with ⟨h, -⟩ | ⟨e', pf, he', rfl, hok, hback⟩
    · cases h
    · cases he'
      cases hte'' : te with
      | some pt =>
        have := hbr pt pf hte'' rfl
        subst this
        obtain ⟨lt, lf, hlt, hlf, hr⟩ := closed_br (mem := mem) (ctx := ctx) (rest := rest) hF hH hgF hC ha hb
        rw [hcw] at hr
        exact ⟨pf, lf, hok, hback, hlf, hr⟩
      | none =>
        have := hjf pf hte'' rfl
        subst this
        obtain ⟨le, hle, hr⟩ := closed_jump (mem := mem) (ctx := ctx) (rest := rest) hF hH hgF hC ρl
        exact ⟨pf, le, hok, hback, hle, hr⟩

end IxCC.Rt.Proof
