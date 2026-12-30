import IxCCGrounding.WordAccel
import IxCCGrounding.WordTernary
import IxCCGrounding.WordFits
import IxCCGrounding.Hyps

/-!
# F6w's meaning from the checked word facts (`IxCCGrounding.WordFire`, step W)

**The word clause** (`WordFacts`, decided by the check's conjunct `word`): every word entry
`c ↦ word w op thm` of `S` is a stored head (no level parameters, a binder for every argument), the
`Eq` basis is stored, and at the operation's width and at its result's (`WidthFacts`) the program's
tower pins have keys whose bridge and tower are stored as the word case reads them, the tower's
constructors in `S` without level parameters; and the entry's theorem states `wordStmtK` (or, at
`ofNat`, the operation is the bridge's own; `WordStmt`), or, at a ternary operation (a carry
component, IxMP stage W-b), `wordStmtK3` (`WordStmt3`, `IxCCGrounding.WordTernary`).

**`wordFires_of_facts`**: under the clause, F6w's meaning (`WordFires`) holds. F6w forces the
arguments and reads each as a word (`asWord?`) or, at `ofNat`, a literal; the sets they are related
to are the bridge's towers of those numbers (`tower_canon`) or the literal's set; the operation's set
applied to them is the bridge's tower of `WordOp.eval`'s word, or the literal of its `Nat`
(`wordAccel_of_eqns`); and F6w's result, the tower `mkWord?` builds or the literal, is related to it
(`relV_mkWord`). Laws: `proj_law`, `defn_value`, `cval_params`, `nat_accel`, `graded`, and `Model.mem`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width WordOp WordResult)

universe w

/-- **A width's facts**: the program's tower pins with the keys `tk`, the bridge and the tower stored
as the word case reads them, and the tower's constructors in `S` without level parameters. -/
structure WidthFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (w : Width) (tk : TowKeys) : Prop where
  pins : TowPins p κ w tk
  bridge : ∃ kB kR kS, BridgeStored env tk w.bits w.size kB kR kS
  tower : ∃ ta, TowerStored env tk ta
  inS : ∀ c, (p.wordCtor? w = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
    S c ∧ lpsOf c = []

/-- **One word entry's facts**: the head stored, the `Eq` basis, the width's and the result width's
facts, and the statement (`WordStmt`, `WordStmt3`, `WordStmtClz`, or `WordStmtDivWide`). -/
def WordEntryFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (c : CId) (w : Width) (op : WordOp) (thm : CId) : Prop :=
  (∃ ci : ConstantInfo .anon, env.find? (κ c) = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    op.srcArity w ≤ kPis ci.toConstantVal.type) ∧
  EqBasis env ∧
  ∃ tk tk', WidthFacts p env κ lpsOf S w tk ∧ WidthFacts p env κ lpsOf S (op.resultWidth w) tk' ∧
    (WordStmt env (κ c) (κ thm) w op tk tk' ∨ WordStmt3 env (κ c) (κ thm) w op tk tk' ∨
     WordStmtClz env (κ c) (κ thm) w op tk tk' ∨ WordStmtDivWide env (κ c) (κ thm) w op tk tk')

/-- Every word entry of `S` has its facts (without forbidding array/limb entries). -/
def WordFactsOnly (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop :=
  ∀ c w op thm, S c → p.table.resolveOf c = some (.word w op thm) →
    WordEntryFacts p env κ lpsOf S c w op thm

/-- **The word clause** (step W): every word entry of `S` has its facts, and no array or limb
entry is present in `S`. -/
def WordFacts (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop :=
  WordFactsOnly p env κ lpsOf S ∧ NoArray p S ∧ NoLimb p S

/-- What F6w returns a value on: `ofNat` on a literal, a unary operation on a word, a binary one on
two words, a ternary one (a limb component, IxMP stage W-b) on three words where `eval3` has a
result. -/
theorem wordValue_ok {p : Program} {w : Width} {op : WordOp} {vs : List Value} {v : Value}
    (h : p.wordValue w op vs = .ok v) :
    (∃ a x, vs = [a] ∧ op.arity = 1 ∧
      (op = .ofNat ∧ a = .lit x ∨ op ≠ .ofNat ∧ p.asWord? w a = some x) ∧
      p.wordResult (op.eval w x 0) = .ok v) ∨
    (∃ a b x y, vs = [a, b] ∧ op.arity = 2 ∧ p.asWord? w a = some x ∧ p.asWord? w b = some y ∧
      p.wordResult (op.eval w x y) = .ok v) ∨
    (∃ a b c x y z r, vs = [a, b, c] ∧ op.arity = 3 ∧ p.asWord? w a = some x ∧
      p.asWord? w b = some y ∧ p.asWord? w c = some z ∧ op.eval3 w x y z = some r ∧
      p.wordResult r = .ok v) := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [Program.wordValue] at h
  · left
    unfold Program.wordValue at h
    by_cases h1 : op.arity = 1
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i x hx
        refine ⟨a, x, rfl, h1, ?_, h⟩
        by_cases hO : op = .ofNat
        · subst hO
          left
          cases a <;> simp at hx
          exact ⟨rfl, by rw [hx]⟩
        · right
          refine ⟨hO, ?_⟩
          split at hx
          · exact absurd rfl hO
          · exact absurd rfl hO
          · exact hx
      · cases h
    · simp [h1] at h
  · right; left
    unfold Program.wordValue at h
    by_cases h2 : op.arity = 2
    · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i x y hx hy
        exact ⟨a, b, x, y, rfl, h2, hx, hy, h⟩
      · cases h
    · simp [h2] at h
  · right; right
    unfold Program.wordValue at h
    by_cases h3 : op.arity = 3
    · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i x y z hx hy hz
        split at h
        · rename_i r hr
          exact ⟨a, b, c, x, y, z, r, rfl, h3, hx, hy, hz, hr, h⟩
        · cases h
      · cases h
    · simp [h3] at h
  · simp [Program.wordValue] at h

/-- The binary formulas cover no ternary operation (a limb component, IxMP stage W-b), so a
ternary word entry has no `WordStmt`; its statement is `WordStmt3`'s. -/
theorem spec_arity_three {w : Width} {op : WordOp} (h : op.arity = 3) : spec w op = none := by
  cases op <;> simp_all [WordOp.arity, spec]

section Fire

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {strict : Bool} {M : Model V env} {p : Program}
  {κ : CId → KKey} {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop}

/-- The 4th proof argument of a `divWideQ`/`divWideR` entry is forced to `pt` by `M.graded`. -/
theorem divWideWord_pf_pt (hgr : GradedLaw M.cval env) {kc : KKey} (hD : DivWideWordPfTy env kc)
    {ci : ConstantInfo .anon} (hf : env.find? kc = some ci)
    {φ : LevelParam → Nat} {ρ σ : BVarIdx → V} {R : KExpr} {Xhi Xlo Xd Xh : V}
    (hFits : Fits M.cval env φ ρ ci.toConstantVal.type [Xhi, Xlo, Xd, Xh] σ R) : Xh = pt := by
  obtain ⟨ci', A1, A2, A3, C, m1, m2, m3, m4, kP, ls, args, hf', htC, -,
    ciP, bs, hfP, hlP, htP, hbl, hbn⟩ := hD
  rw [hf] at hf'; cases hf'
  have hg := (hgr _ (find_mem hf) φ ρ).1
  rw [htC] at hg hFits
  cases hFits with
  | cons hA1 h1 h2 =>
    cases h2 with
    | cons hA2 h2' h3 =>
      cases h3 with
      | cons hA3 h3' h4 =>
        cases h4 with
        | cons hA4 h4' _ =>
          have hg1 := (gradedBy_forallE hg).2 _ hA1 _ h1
          have hg2 := (gradedBy_forallE hg1).2 _ hA2 _ h2'
          have hg3 := (gradedBy_forallE hg2).2 _ hA3 _ h3'
          have hg4 := (gradedBy_forallE hg3).1
          obtain ⟨H, Xs, hH, hXs, rfl⟩ := (den_mkAppN args).mp hA4
          have hsp := spineMem_of_graded M args hg4 hH hXs
          have hc : Denotes M.cval env φ (push Xd (push Xlo (push Xhi ρ))) (.const kP ls)
              (M.cval kP (Level.substFn φ ciP.toConstantVal.levelParams ls)) :=
            Denotes.const hfP hlP
          obtain rfl := Denotes_functional hH hc
          obtain ⟨T, hT, hm⟩ := mem_key M hfP (Level.substFn φ ciP.toConstantVal.levelParams ls)
            (fun _ => empty)
          rw [htP] at hT
          have hlX : Xs.length = bs.length := (denotesList_length hXs).trans hbl.symm
          obtain ⟨-, Rr, hRr, hmem⟩ := fits_of_spineMem M bs (.sort .zero) hT hm hsp hlX
            (fun bm hbm => never_regime (hbn bm hbm))
          rw [den_sort.mp hRr] at hmem
          simp only [Level.eval] at hmem
          rw [univ_zero] at hmem
          exact eq_pt_of_mem_univZero hmem h4'

/-- **F6w's meaning from `WordFactsOnly` (admitting array/limb entries alongside words).** -/
theorem wordFires_of_factsOnly (hL : LawsCore M) (hPL : ProjLaw M.cval env)
    (hgr : GradedLaw M.cval env) (hN : NatBasis env) (hWF : WordFactsOnly p env κ lpsOf S) :
    WordFiresS strict M p κ lpsOf S Ok := by
  intro c w op thm hS hr
  obtain ⟨hhead, hE, tk, tk', hw, hw', hst⟩ := hWF c w op thm hS hr
  refine ⟨hhead, ?_⟩
  intro φ ci ρ σ R As vs v hfCi hFits hAsLen hrel hwv
  obtain ⟨ci0, hfc, hlc, -⟩ := hhead
  rw [hfCi] at hfc; cases hfc
  have hkc : KeyStored env (κ c) := ⟨ci, hfCi, hlc⟩
  obtain ⟨kB, kR, kS, hB⟩ := hw.bridge
  obtain ⟨ta, hT⟩ := hw.tower
  have hresStd : ∀ x y, WordStmt env (κ c) (κ thm) w op tk tk' →
      (op = .ofNat ∨ x < w.size) → y < w.size →
      p.wordResult (op.eval w x y) = .ok v →
      RelVS strict M p κ lpsOf S Ok v ((wordArgs M tk w op φ x y).foldl app (M.cval (κ c) φ)) := by
    intro x y hst1 hx hy hwr
    obtain ⟨hword, hnat⟩ :=
      wordAccel_of_eqns M hL.nat_accel hN hE hw.bridge hw'.bridge hkc hst1 φ hx hy
    cases hev : op.eval w x y with
    | word w' n =>
      rw [hev] at hwr
      simp only [Program.wordResult] at hwr
      cases hmk : p.mkWord? w' n with
      | none => rw [hmk] at hwr; simp [IxCC.Sem.Result.ofOption] at hwr
      | some v' =>
        rw [hmk] at hwr
        simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hwr
        subst hwr
        have hw'eq := eval_word_width hev
        subst hw'eq
        have hn := WordOp.eval_word_lt w op x y hx hy _ _ hev
        rw [hword _ n hev]
        obtain ⟨kB', kR', kS', hB'⟩ := hw'.bridge
        obtain ⟨ta', hT'⟩ := hw'.tower
        exact relV_mkWord hL.nat_accel hN hgr hB' hT' hw'.pins hw'.inS hn hmk φ
    | nat n =>
      rw [hev] at hwr
      simp only [Program.wordResult, IxCC.Sem.Result.ok.injEq] at hwr
      subst hwr
      rw [hnat n hev]
      exact relV_lit_intro hN φ n
    | dec b => rw [hev] at hwr; simp [Program.wordResult] at hwr
  rcases wordValue_ok hwv with ⟨a, x, rfl, h1, hax, hwr⟩ | ⟨a, b, x, y, rfl, h2, hx, hy, hwr⟩ |
    ⟨a, b, c', x, y, z, r, rfl, h3, hx, hy, hz, hev3, hwr⟩
  · have hndw : (w == .w64 && op.isDivWide) = false := by
      cases op <;> simp_all [WordOp.arity, Src.WordOp.isDivWide]
    simp only [hndw, Bool.false_eq_true, ↓reduceIte] at hrel
    cases hrel with
    | cons hXa hnil =>
      cases hnil
      rcases hax with ⟨rfl, rfl⟩ | ⟨hO, hx⟩
      · have hst1 : WordStmt env (κ c) (κ thm) w .ofNat tk tk' := by
          rcases hst with h | h | h | h
          · exact h
          · exact absurd h.1 (by simp [WordOp.arity])
          · exact absurd h.2.1 (by decide)
          · rcases h.2.1 with h | h <;> exact absurd h (by decide)
        have hXa' := relV_lit_eq hL hN φ hXa
        subst hXa'
        have h := hresStd x 0 hst1 (.inl rfl) (Width.size_pos w) hwr
        have hargs : wordArgs M tk w .ofNat φ x 0 = [litSet M φ x] := by simp [wordArgs]
        rw [hargs] at h
        exact h
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hx
        have hXa' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXa hx φ
        subst hXa'
        rcases hst with hst1 | hst3 | hstClz | hstDW
        · have h := hresStd x 0 hst1 (.inr hxs) (Width.size_pos w) hwr
          have h2 : ¬ op.arity = 2 := by rw [h1]; decide
          have hargs : wordArgs M tk w op φ x 0 = [towV M tk w.bits w.size φ x] := by
            simp [wordArgs, hO, h2]
          rw [hargs] at h
          exact h
        · exact absurd (hst3.1.symm.trans h1) (by decide)
        · obtain ⟨rfl, rfl, rfl, hops, hB, kCond, kLog2, kCT, kCF, kLogThm, hC, hLog, cv, pf, m1, hfT, htT⟩ := hstClz
          have hstClz' : WordStmtClz env (κ c) (κ thm) .w64 .clz64 tk' tk' :=
            ⟨rfl, rfl, rfl, hops, hB, kCond, kLog2, kCT, kCF, kLogThm, hC, hLog, cv, pf, m1, hfT, htT⟩
          have hlt : (if x == 0 then 64 else 63 - Nat.log2 x) < Width.size .w64 :=
            WordOp.eval_word_lt .w64 .clz64 x 0 (.inr hxs) (Width.size_pos .w64) .w64 _ rfl
          simp only [WordOp.eval, Program.wordResult] at hwr
          cases hmk : p.mkWord? .w64 (if x == 0 then 64 else 63 - Nat.log2 x) with
          | none => rw [hmk] at hwr; simp [IxCC.Sem.Result.ofOption] at hwr
          | some v' =>
            rw [hmk] at hwr
            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hwr
            subst hwr
            simp only [List.foldl_cons, List.foldl_nil]
            rw [wordAccelClz_of_eqns M hL.nat_accel hN hE hw.bridge hkc hstClz' φ hxs (n := if x == 0 then 64 else 63 - Nat.log2 x) rfl]
            obtain ⟨kB', kR', kS', hB'⟩ := hw'.bridge
            obtain ⟨ta', hT'⟩ := hw'.tower
            exact relV_mkWord hL.nat_accel hN hgr hB' hT' hw'.pins hw'.inS hlt hmk φ
        · rcases hstDW.2.1 with rfl | rfl <;> exact absurd h1 (by decide)
  · have hndw : (w == .w64 && op.isDivWide) = false := by
      cases op <;> simp_all [WordOp.arity, Src.WordOp.isDivWide]
    simp only [hndw, Bool.false_eq_true, ↓reduceIte] at hrel
    cases hrel with
    | cons hXa hrest =>
      cases hrest with
      | cons hXb hnil =>
        cases hnil
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hx
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hy
        have hXa' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXa hx φ
        have hXb' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXb hy φ
        subst hXa' hXb'
        have hst1 : WordStmt env (κ c) (κ thm) w op tk tk' := by
          rcases hst with h | h | h | h
          · exact h
          · exact absurd (h.1.symm.trans h2) (by decide)
          · have := h.2.1; subst this; exact absurd h2 (by decide)
          · rcases h.2.1 with rfl | rfl <;> exact absurd h2 (by decide)
        have hne : op ≠ .ofNat := by rintro rfl; simp [WordOp.arity] at h2
        have h := hresStd x y hst1 (.inr hxs) hys hwr
        have hargs : wordArgs M tk w op φ x y =
            [towV M tk w.bits w.size φ x, towV M tk w.bits w.size φ y] := by
          simp [wordArgs, hne, h2]
        rw [hargs] at h
        exact h
  · -- ternary operation: either a carry component (`WordStmt3`) or 64-bit `divWideQ`/`divWideR` (`WordStmtDivWide`)
    have hw3 := hw'
    rw [resultWidth_of_arity3 h3] at hw3
    by_cases hdw : (w == .w64 && op.isDivWide) = true
    · have hstDW : WordStmtDivWide env (κ c) (κ thm) w op tk tk' := by
        rcases hst with (⟨hof, -, -⟩ | ⟨-, f, hf, -⟩) | hs3 | hclz | hdwS
        · subst hof; simp [WordOp.arity] at h3
        · rw [spec_arity_three h3] at hf; cases hf
        · simp only [Bool.and_eq_true, beq_iff_eq] at hdw
          have hne : op = .divWideQ ∨ op = .divWideR := by
            cases op <;> simp [Src.WordOp.isDivWide] at hdw ⊢
          obtain ⟨-, f, hf, -⟩ := hs3
          rcases hne with rfl | rfl <;> simp [spec3] at hf
        · simp only [Bool.and_eq_true, beq_iff_eq] at hdw
          cases op <;> simp [Src.WordOp.isDivWide] at hdw; all_goals exact absurd hclz.2.1 (by decide)
        · exact hdwS
      obtain ⟨hw64, hopDW, htkDW, hopsDW, hpfTy, cvDW, pfDW, m1DW, m2DW, m3DW, m4DW, hfDW, htDW⟩ := hstDW
      subst hw64
      have hstDW' : WordStmtDivWide env (κ c) (κ thm) .w64 op tk tk' :=
        ⟨rfl, hopDW, htkDW, hopsDW, hpfTy, cvDW, pfDW, m1DW, m2DW, m3DW, m4DW, hfDW, htDW⟩
      have hlen4 : As.length = 4 := by
        rw [hAsLen]; rcases hopDW with rfl | rfl <;> rfl
      simp only [hdw, ↓reduceIte] at hrel
      rcases As with _ | ⟨Xhi, _ | ⟨Xlo, _ | ⟨Xd, _ | ⟨Xh, _ | _⟩⟩⟩⟩ <;> simp at hlen4
      cases hrel with
        | cons hXa hrest => cases hrest with
          | cons hXb hrest => cases hrest with
            | cons hXc hnil =>
              cases hnil
              have hXh : Xh = pt := divWideWord_pf_pt hgr hpfTy hfCi hFits
              subst hXh
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hx
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hy
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hzs⟩ := asWord?_some hz
              have hXa' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXa hx φ
              have hXb' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXb hy φ
              have hXc' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXc hz φ
              subst hXa' hXb' hXc'
              obtain ⟨n, rfl⟩ : ∃ n, r = .word .w64 n := by
                rcases hopDW with rfl | rfl <;> simp only [WordOp.eval3] at hev3 <;>
                  split at hev3 <;> simp at hev3 <;> exact ⟨_, hev3.symm⟩
              have hn := WordOp.eval3_word_lt .w64 op x y z hxs hys hzs .w64 n hev3
              simp only [Program.wordResult] at hwr
              cases hmk : p.mkWord? .w64 n with
              | none => rw [hmk] at hwr; simp [IxCC.Sem.Result.ofOption] at hwr
              | some v' =>
                rw [hmk] at hwr
                simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hwr
                subst hwr
                subst htkDW
                rw [wordAccelDivWide_of_eqns M hL.nat_accel hN hE hw.bridge hkc hstDW' φ hxs hys hzs hev3]
                obtain ⟨kB', kR', kS', hB'⟩ := hw3.bridge
                obtain ⟨ta', hT'⟩ := hw3.tower
                exact relV_mkWord hL.nat_accel hN hgr hB' hT' hw3.pins hw3.inS hn hmk φ

    · have hs3 : WordStmt3 env (κ c) (κ thm) w op tk tk' := by
        rcases hst with (⟨hof, -, -⟩ | ⟨-, f, hf, -⟩) | hs3 | hclz | hdwS
        · subst hof; simp [WordOp.arity] at h3
        · rw [spec_arity_three h3] at hf; cases hf
        · exact hs3
        · have := hclz.2.1; subst this; exact absurd h3 (by decide)
        · rcases hdwS with ⟨rfl, hop, -⟩
          rcases hop with rfl | rfl <;> simp [Src.WordOp.isDivWide] at hdw
      have hdwF : (w == .w64 && op.isDivWide) = false := Bool.eq_false_iff.mpr hdw
      simp only [hdwF, Bool.false_eq_true, ↓reduceIte] at hrel
      cases hrel with
      | cons hXa hrest =>
        cases hrest with
        | cons hXb hrest =>
          cases hrest with
          | cons hXc hnil =>
            cases hnil
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hxs⟩ := asWord?_some hx
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hys⟩ := asWord?_some hy
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hzs⟩ := asWord?_some hz
            have hXa' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXa hx φ
            have hXb' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXb hy φ
            have hXc' := tower_canon hL hPL hgr hN hB hT hw.pins rfl hXc hz φ
            subst hXa' hXb' hXc'
            obtain ⟨n, rfl⟩ := eval3_word_of_stmt3 hs3 hxs hys hzs hev3
            have hn := WordOp.eval3_word_lt w op x y z hxs hys hzs w n hev3
            simp only [Program.wordResult] at hwr
            cases hmk : p.mkWord? w n with
            | none => rw [hmk] at hwr; simp [IxCC.Sem.Result.ofOption] at hwr
            | some v' =>
              rw [hmk] at hwr
              simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.ok.injEq] at hwr
              subst hwr
              simp only [List.foldl_cons, List.foldl_nil]
              rw [wordAccel3_of_eqns M hL.nat_accel hN hE hw.bridge hw'.bridge hkc hs3 φ hxs hys hzs
                hev3]
              obtain ⟨kB', kR', kS', hB'⟩ := hw3.bridge
              obtain ⟨ta', hT'⟩ := hw3.tower
              exact relV_mkWord hL.nat_accel hN hgr hB' hT' hw3.pins hw3.inS hn hmk φ

/-- **F6w's meaning from the word clause.** -/
theorem wordFires_of_facts (hL : LawsCore M) (hPL : ProjLaw M.cval env)
    (hgr : GradedLaw M.cval env) (hN : NatBasis env) (hWF : WordFacts p env κ lpsOf S) :
    WordFiresS strict M p κ lpsOf S Ok :=
  wordFires_of_factsOnly hL hPL hgr hN hWF.1

end Fire

end IxCC.Grounding
