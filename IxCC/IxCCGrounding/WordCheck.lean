import IxCCGrounding.WordFire
import IxCCGrounding.Check
import IxCC.Src.Pinned

/-!
# The word check (`IxCCGrounding.WordCheck`, step W)

**`wordB`** decides the word clause `WordFacts` on a closure `Sl`, fail-closed: an entry whose
operation has no formula (a decision), whose keys the program does not pin, or whose stored shapes
differ in any way from those the word case reads is refused. Per width (computed once for each of the
four): the keys of the program's pins (`towKeys?`), the bridge theorem of the width's `ofNat` entry and
`Nat.le`'s two constructors (`bridgeKeys?`), the bridge stored with exactly `bridgeK`'s statement over
the role key of `Nat.mod` (`bridgeB`), the tower's stored shapes (`towerB`, at the keys `towAux?` reads
off the constructors' stored types and a search of the reading for `BitVec.toFin`), and the tower's
constructors in `Sl` without level parameters. Per entry: the head stored without level parameters
with a binder for every argument, the `Eq` basis, both widths' facts, and the theorem's stored
statement exactly `wordStmtK` (at `ofNat`, the operation the bridge's own). Every comparison of a
stored term is `decide` of an equality with a term built over keys; binder data are read off the
stored term (`piMetas`) and compared with it as part of that equality. **`wordFacts_of_check`**: the
decision is sound.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels Width WordOp WordResult)

-- `bm0`..`wordB` live in production `IxCC.Ground.WordCheck` (transitively imported via `WordFire`).

/-! ## Soundness -/

section Sound

variable {env : KEnv}

theorem keyStored_of {k : KKey} (h : keyStoredB env k = true) : KeyStored env k := by
  unfold keyStoredB at h
  split at h
  · rename_i ci hf
    exact ⟨ci, hf, of_decide_eq_true h⟩
  · cases h

theorem natLe_of {kLe kR kS : KKey} (h : natLeB env kLe kR kS = true) : NatLeBasis env kLe kR kS := by
  simp only [natLeB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · split at h1
    · rename_i cv caps hf
      obtain ⟨hl, ht⟩ := of_decide_eq_true h1
      exact ⟨cv, caps, _, _, hf, hl, ht⟩
    · cases h1
  · split at h2
    · rename_i cv hf
      exact ⟨cv, _, hf, of_decide_eq_true h2⟩
    · cases h2
  · split at h3
    · rename_i cv hf
      exact ⟨cv, _, _, _, hf, of_decide_eq_true h3⟩
    · cases h3

theorem bridge_of {tk : TowKeys} {W S : Nat} {kThm kR kS : KKey}
    (h : bridgeB env tk W S kThm kR kS = true) : BridgeStored env tk W S kThm kR kS := by
  simp only [bridgeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, natLe_of h2, fun k hk => keyStored_of (List.all_eq_true.mp h3 k hk),
    of_decide_eq_true h4⟩
  split at h1
  · rename_i cv pf hf
    exact ⟨cv, pf, _, _, hf, of_decide_eq_true h1⟩
  · cases h1

theorem fam_of {k : KKey} (h : famB env k = true) :
    ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon) (u : Level) (m : BinderMeta),
      env.find? k = some (.indInfo cv caps) ∧ cv.levelParams = [] ∧
      cv.type = .forallE natK (.sort u) m ∧ m.pw = .never ∧ cv.type.hasLevelParam = false := by
  unfold famB at h
  split at h
  · rename_i cv caps hf
    split at h
    · rename_i A u m ht
      obtain ⟨hl, rfl, hm, hlp⟩ := of_decide_eq_true h
      exact ⟨cv, caps, u, m, hf, hl, ht, hm, hlp⟩
    · cases h
  · cases h
  · cases h

theorem projEntry_of {e : ProjEntry .anon} {kC : KKey} {np nf : Nat}
    (h : projEntryB e kC np nf = true) :
    e.ctor = kC ∧ e.numParams = np ∧ e.numFields = nf ∧ e.off ≤ 1 ∧
      ∀ ψ, Level.eval ψ e.structSort ≠ 0 := by
  simp only [projEntryB, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, b, c, ho⟩ := of_decide_eq_true h1
  refine ⟨a, b, c, ho, fun ψ => ?_⟩
  split at h2
  · rename_i l hl
    rw [hl]
    simp [Level.eval]
  · cases h2

theorem closedTy_of {T : KExpr} (h : closedTyB T = true) :
    bvarsLt 0 T = true ∧ T.hasLevelParam = false ∧ T.allLevelParamsDefined [] = true := by
  simp only [closedTyB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem lt4_of {T : KExpr} (h : lt4B T = true) :
    ∃ bs : List (KExpr × BinderMeta), T = piTele bs (.sort .zero) ∧ bs.length = 4 ∧
      ∀ bm ∈ bs, bm.2.pw = .never := by
  unfold lt4B at h
  split at h
  · rename_i A1 A2 A3 A4 m4 m3 m2 m1
    obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true h
    refine ⟨[(A1, m1), (A2, m2), (A3, m3), (A4, m4)], rfl, rfl, ?_⟩
    intro bm hbm
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbm
    rcases hbm with rfl | rfl | rfl | rfl <;> assumption
  · cases h

theorem tower_of {tk : TowKeys} {ta : TowAux} (h : towerB env tk ta = true) :
    TowerStored env tk ta := by
  simp only [towerB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hbv, hfin⟩, hpb⟩, hpf⟩, hu⟩, hb⟩, hf⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fam_of hbv
  · split at hpb
    · rename_i e he
      obtain ⟨a, b, c, ho, d⟩ := projEntry_of hpb
      exact ⟨e, he, a, b, c, ho, d⟩
    · cases hpb
  · exact fam_of hfin
  · split at hpf
    · rename_i e0 e1 he0 he1
      simp only [Bool.and_eq_true] at hpf
      obtain ⟨⟨h0, h1⟩, hoff⟩ := hpf
      obtain ⟨a0, b0, c0, ho0, d0⟩ := projEntry_of h0
      obtain ⟨a1, b1, c1, _, d1⟩ := projEntry_of h1
      refine ⟨e0.off, ho0, fun i hi => ?_⟩
      rcases i with _ | _ | i
      · exact ⟨e0, he0, a0, b0, c0, rfl, d0⟩
      · exact ⟨e1, he1, a1, b1, c1, (of_decide_eq_true hoff).symm, d1⟩
      · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hi))).elim
    · cases hpf
  · split at hu
    · rename_i cv hfu
      split at hu
      · rename_i kbv N8 C m hty
        simp only [Bool.and_eq_true] at hu
        obtain ⟨h1, h2⟩ := hu
        obtain ⟨hl, -, ht, hm⟩ := of_decide_eq_true h1
        obtain ⟨c1, c2, c3⟩ := closedTy_of h2
        exact ⟨cv, N8, m, hfu, hl, ht, hm, c1, c2, c3⟩
      · cases hu
    · cases hu
  · split at hb
    · rename_i cv hfb
      split at hb
      · rename_i A k0 Pe C m2 m1 hty
        simp only [Bool.and_eq_true] at hb
        obtain ⟨⟨h1, h2⟩, h3⟩ := hb
        obtain ⟨hl, ht, hm1, hm2⟩ := of_decide_eq_true h1
        obtain ⟨c1, c2, c3⟩ := closedTy_of h2
        split at h3
        · rename_i cvF val hint hff
          obtain ⟨hv, hlF, htF⟩ := of_decide_eq_true h3
          rw [hv] at hff
          exact ⟨cv, Pe, m1, m2, hfb, hl, ht, hm1, hm2, c1, c2, c3, cvF, hint, _, _, _, _, hff, hlF,
            htF⟩
        · cases h3
      · cases hb
    · cases hb
  · split at hf
    · rename_i cv hff
      split at hf
      · rename_i A1 A2 k0 ls a1 a2 C m3 m2 m1 hty
        simp only [Bool.and_eq_true] at hf
        obtain ⟨⟨h1, h2⟩, h3⟩ := hf
        obtain ⟨hl, ht, hm1, hm2, hm3⟩ := of_decide_eq_true h1
        obtain ⟨c1, c2, c3⟩ := closedTy_of h2
        split at h3
        · rename_i ci hfl
          simp only [Bool.and_eq_true] at h3
          obtain ⟨h4, h5⟩ := h3
          obtain ⟨bs, hbs, hbl, hbn⟩ := lt4_of h5
          exact ⟨cv, ls, a1, a2, m1, m2, m3, hff, hl, ht, hm1, hm2, hm3, c1, c2, c3, ci, bs, hfl,
            of_decide_eq_true h4, hbs, hbl, hbn⟩
        · cases h3
      · cases hf
    · cases hf

end Sound

section SoundProgram

variable {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId}

theorem towPins_of {w : Width} {tk : TowKeys} (h : towKeys? p κ w = some tk) : TowPins p κ w tk := by
  simp only [towKeys?, Option.bind_eq_bind, Option.pure_def] at h
  cases h1 : pinnedId p (p.known.pins.wordTypes.lookup w) <;> rw [h1] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases h2 : wordOpId p w .ofNat <;> rw [h2] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases h3 : p.wordCtor? w <;> rw [h3] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases h4 : p.known.bitVecOfFin <;> rw [h4] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases h5 : p.known.finMk <;> rw [h5] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases h6 : pinnedId p p.known.pins.natLe <;> rw [h6] at h <;>
    simp only [Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  subst h
  exact ⟨⟨_, h3, rfl⟩, ⟨_, h4, rfl⟩, ⟨_, h5, rfl⟩⟩

theorem towIn_of {w : Width} (h : towInSB p lpsOf Sl w = true) :
    ∀ c, (p.wordCtor? w = some c ∨ p.known.bitVecOfFin = some c ∨ p.known.finMk = some c) →
      c ∈ Sl ∧ lpsOf c = [] := by
  intro c hc
  have hall := List.all_eq_true.mp h
  have key : ∀ o, o = some c → o ∈ [p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk] →
      c ∈ Sl ∧ lpsOf c = [] := by
    intro o ho hm
    have := hall o hm
    subst ho
    exact of_decide_eq_true this
  rcases hc with hc | hc | hc
  · exact key _ hc (by simp)
  · exact key _ hc (by simp)
  · exact key _ hc (by simp)

theorem width_of {w : Width} {tk : TowKeys} (h : widthB p env κ lpsOf Sl w = true)
    (hk : towKeys? p κ w = some tk) : WidthFacts p env κ lpsOf (· ∈ Sl) w tk := by
  unfold widthB at h
  rw [hk] at h
  split at h
  · rename_i tk0 kB kR kS heq1 heq2
    cases heq1
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨towPins_of hk, ⟨kB, kR, kS, bridge_of h1⟩, ?_, towIn_of h3⟩
    split at h2
    · rename_i ta _
      exact ⟨ta, tower_of h2⟩
    · cases h2
  · cases h

theorem head_of {k : KKey} {w : Width} {op : WordOp} (h : headB env k w op = true) :
    ∃ ci : ConstantInfo .anon, env.find? k = some ci ∧ ci.toConstantVal.levelParams = [] ∧
      op.srcArity w ≤ kPis ci.toConstantVal.type := by
  unfold headB at h
  split at h
  · rename_i ci hf
    obtain ⟨a, b⟩ := of_decide_eq_true h
    exact ⟨ci, hf, a, b⟩
  · cases h

theorem stmt_of {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (h : wordStmtB env kc kThm w op tk tk' = true) : WordStmt env kc kThm w op tk tk' := by
  unfold wordStmtB at h
  by_cases hO : op = .ofNat
  · rw [ite_eq_left hO] at h
    obtain ⟨a, b⟩ := of_decide_eq_true h
    exact .inl ⟨hO, a, b⟩
  · rw [ite_eq_right hO] at h
    split at h
    · rename_i f hf
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine .inr ⟨hO, f, hf, fun o ho => keyStored_of (List.all_eq_true.mp h1 o ho), ?_⟩
      split at h2
      · rename_i cv pf hft
        exact ⟨cv, pf, _, _, hft, of_decide_eq_true h2⟩
      · cases h2
    · cases h

theorem stmt3_of {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (h : wordStmt3B env kc kThm w op tk tk' = true) : WordStmt3 env kc kThm w op tk tk' := by
  unfold wordStmt3B at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h3, h⟩ := h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨of_decide_eq_true h3, f, hf, fun o ho => keyStored_of (List.all_eq_true.mp h1 o ho), ?_⟩
    split at h2
    · rename_i cv pf hft
      exact ⟨cv, pf, _, _, _, hft, of_decide_eq_true h2⟩
    · cases h2
  · cases h

theorem wordClzBool_of (h : wordClzBoolB env = true) : WordBoolBasis env := by
  simp only [wordClzBoolB, Bool.and_eq_true] at h
  obtain ⟨⟨hB, hF⟩, hT⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · split at hB
    · rename_i cv caps hf
      obtain ⟨hl, ht⟩ := of_decide_eq_true hB
      exact ⟨cv, caps, hf, hl, ht⟩
    · cases hB
  · split at hF
    · rename_i cv hf
      obtain ⟨hl, ht⟩ := of_decide_eq_true hF
      exact ⟨cv, hf, hl, ht⟩
    · cases hF
  · split at hT
    · rename_i cv hf
      obtain ⟨hl, ht⟩ := of_decide_eq_true hT
      exact ⟨cv, hf, hl, ht⟩
    · cases hT

theorem wordLog2Stored_of {kCond kLog2 kLogThm : KKey}
    (h : wordLog2StoredB env kCond kLog2 kLogThm = true) :
    WordLog2Stored env kCond kLog2 kLogThm := by
  simp only [wordLog2StoredB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hble⟩, hdiv⟩, hthm⟩ := h
  refine ⟨?_, keyStored_of hble, keyStored_of hdiv, ?_⟩
  · split at hk
    · rename_i ci hf
      obtain ⟨hl, ht⟩ := of_decide_eq_true hk
      exact ⟨ci, _, hf, hl, ht⟩
    · cases hk
  · split at hthm
    · rename_i cv pf hf
      exact ⟨cv, pf, _, hf, of_decide_eq_true hthm⟩
    · cases hthm

theorem stmtClz_of {Sl : List CId} {κ : CId → KKey} {kc kThm : KKey} {w : Width} {op : WordOp}
    {tk tk' : TowKeys} (h : wordStmtClzB env Sl κ kc kThm w op tk tk' = true) :
    WordStmtClz env kc kThm w op tk tk' := by
  unfold wordStmtClzB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hhead, hops⟩, hrest⟩ := h
  obtain ⟨hw, hop, htk⟩ := of_decide_eq_true hhead
  split at hrest
  · rename_i kCond kLog2 cv pf _ hfT
    obtain ⟨hstmt, hrest1⟩ := Bool.and_eq_true_iff.mp hrest
    obtain ⟨hrest2, hLog⟩ := Bool.and_eq_true_iff.mp hrest1
    obtain ⟨hrest3, hCF⟩ := Bool.and_eq_true_iff.mp hrest2
    obtain ⟨hrest4, hCT⟩ := Bool.and_eq_true_iff.mp hrest3
    obtain ⟨hB, hkC⟩ := Bool.and_eq_true_iff.mp hrest4
    obtain ⟨cT, _, hCT'⟩ := List.any_eq_true.mp hCT
    obtain ⟨cF, _, hCF'⟩ := List.any_eq_true.mp hCF
    obtain ⟨cL, _, hLog'⟩ := List.any_eq_true.mp hLog
    have hCondStored : WordCondNatStored env kCond (κ cT) (κ cF) := by
      refine ⟨?_, ?_, ?_⟩
      · split at hkC
        · rename_i ci hf
          exact ⟨ci, hf, of_decide_eq_true hkC⟩
        · cases hkC
      · split at hCT'
        · rename_i cvT pfT hfCT
          exact ⟨cvT, pfT, _, _, hfCT, of_decide_eq_true hCT'⟩
        · simp at hCT'
      · split at hCF'
        · rename_i cvF pfF hfCF
          exact ⟨cvF, pfF, _, _, hfCF, of_decide_eq_true hCF'⟩
        · simp at hCF'
    exact ⟨hw, hop, htk, fun o ho => keyStored_of (List.all_eq_true.mp hops o ho),
      wordClzBool_of hB, kCond, kLog2, κ cT, κ cF, κ cL, hCondStored, wordLog2Stored_of hLog',
      cv, pf, _, hfT, of_decide_eq_true hstmt⟩
  · cases hrest

theorem pfHeadOk_of {kP : KKey} {ls : List Level} {nArgs : Nat}
    (h : pfHeadOkB env kP ls nArgs = true) : PfHeadOk env kP ls nArgs := by
  unfold pfHeadOkB at h
  split at h
  · rename_i ciP hfP
    split at h
    · split at h
      · rename_i A1 A2 m2 m1 ht
        obtain ⟨hl, hm1, hm2⟩ := of_decide_eq_true h
        refine ⟨ciP, [(A1, m1), (A2, m2)], hfP, hl, ht, rfl, ?_⟩
        intro bm hbm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbm
        rcases hbm with rfl | rfl <;> assumption
      · cases h
    · split at h
      · rename_i A1 A2 A3 A4 m4 m3 m2 m1 ht
        obtain ⟨hl, hm1, hm2, hm3, hm4⟩ := of_decide_eq_true h
        refine ⟨ciP, [(A1, m1), (A2, m2), (A3, m3), (A4, m4)], hfP, hl, ht, rfl, ?_⟩
        intro bm hbm
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hbm
        rcases hbm with rfl | rfl | rfl | rfl <;> assumption
      · cases h
    · cases h
  · cases h

theorem divWideWordPfTy_of {kc : KKey} (h : divWideWordPfTyB env kc = true) :
    DivWideWordPfTy env kc := by
  unfold divWideWordPfTyB at h
  split at h
  · rename_i ci hf
    split at h
    · rename_i A1 A2 A3 dom C m4 m3 m2 m1 ht
      split at h
      · rename_i kP ls a1 a2
        exact ⟨ci, A1, A2, A3, C, m1, m2, m3, m4, kP, ls, [a1, a2], hf, ht, .inl rfl, pfHeadOk_of h⟩
      · rename_i kP ls a1 a2 a3 a4
        exact ⟨ci, A1, A2, A3, C, m1, m2, m3, m4, kP, ls, [a1, a2, a3, a4], hf, ht, .inr rfl, pfHeadOk_of h⟩
      · cases h
    · cases h
  · cases h

theorem stmtDivWide_of {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (h : wordStmtDivWideB env kc kThm w op tk tk' = true) :
    WordStmtDivWide env kc kThm w op tk tk' := by
  unfold wordStmtDivWideB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hhead, hops⟩, hpf⟩, hthm⟩ := h
  obtain ⟨hw, hop, htk⟩ := of_decide_eq_true hhead
  refine ⟨hw, hop, htk, fun o ho => keyStored_of (List.all_eq_true.mp hops o ho),
    divWideWordPfTy_of hpf, ?_⟩
  split at hthm
  · rename_i cv pf hfT
    exact ⟨cv, pf, _, _, _, _, hfT, of_decide_eq_true hthm⟩
  · cases hthm

/-- An entry's statement decided (`wordStmtB`, `wordStmt3B`, `wordStmtClzB`, or `wordStmtDivWideB`). -/
theorem stmts_of {Sl : List CId} {κ : CId → KKey} {kc kThm : KKey} {w : Width} {op : WordOp}
    {tk tk' : TowKeys}
    (h : (wordStmtB env kc kThm w op tk tk' || wordStmt3B env kc kThm w op tk tk' ||
      wordStmtClzB env Sl κ kc kThm w op tk tk' || wordStmtDivWideB env kc kThm w op tk tk') = true) :
    WordStmt env kc kThm w op tk tk' ∨ WordStmt3 env kc kThm w op tk tk' ∨
    WordStmtClz env kc kThm w op tk tk' ∨ WordStmtDivWide env kc kThm w op tk tk' := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact .inl (stmt_of h)
      · exact .inr (.inl (stmt3_of h))
    · exact .inr (.inr (.inl (stmtClz_of h)))
  · exact .inr (.inr (.inr (stmtDivWide_of h)))

theorem widthTable_lookup (w : Width) :
    (widthTable p env κ lpsOf Sl).lookup w = some (widthB p env κ lpsOf Sl w) := by
  cases w <;> rfl

/-- **`wordBOnly` is sound**: it establishes `WordFactsOnly`. -/
theorem wordFactsOnly_of_check (h : wordBOnly p env κ lpsOf Sl = true) :
    WordFactsOnly p env κ lpsOf (· ∈ Sl) := by
  intro c w op thm hc hr
  unfold wordBOnly at h
  have h1 := List.all_eq_true.mp h c hc
  simp only [hr] at h1
  unfold wordEntryB at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨hh, hE⟩, hw⟩, hw'⟩, hs⟩ := h1
  have hwok : ∀ w, (fun w => ((widthTable p env κ lpsOf Sl).lookup w).getD false) w = true →
      widthB p env κ lpsOf Sl w = true := by
    intro w hw
    simpa [widthTable_lookup] using hw
  split at hs
  · rename_i tk tk' hk hk'
    exact ⟨head_of hh, eqBasis_of_check hE, tk, tk', width_of (hwok _ hw) hk,
      width_of (hwok _ hw') hk', stmts_of hs⟩
  · cases hs

/-- **The word check is sound**: it establishes the word clause (`WordFactsOnly ∧ NoArray ∧ NoLimb`). -/
theorem wordFacts_of_check (h : wordB p env κ lpsOf Sl = true) :
    WordFacts p env κ lpsOf (· ∈ Sl) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c w op thm hc hr
    unfold wordB at h
    have h1 := List.all_eq_true.mp h c hc
    simp only [hr] at h1
    unfold wordEntryB at h1
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨hh, hE⟩, hw⟩, hw'⟩, hs⟩ := h1
    have hwok : ∀ w, (fun w => ((widthTable p env κ lpsOf Sl).lookup w).getD false) w = true →
        widthB p env κ lpsOf Sl w = true := by
      intro w hw
      simpa [widthTable_lookup] using hw
    split at hs
    · rename_i tk tk' hk hk'
      exact ⟨head_of hh, eqBasis_of_check hE, tk, tk', width_of (hwok _ hw) hk,
        width_of (hwok _ hw') hk', stmts_of hs⟩
    · cases hs
  · intro c op thm hc hr
    unfold wordB at h
    have h1 := List.all_eq_true.mp h c hc
    simp [hr] at h1
  · intro c op thm hc hr
    unfold wordB at h
    have h1 := List.all_eq_true.mp h c hc
    simp [hr] at h1

end SoundProgram

end IxCC.Grounding
