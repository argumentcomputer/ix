import IxCCCorrect.GroundExt
import IxCC.Ground.ExtRes

/-!
# Soundness of the data-result grounding gate (`IxCCCorrect.GroundExtRes`)

`pairResFactsB`, `listResFactsB` and `extResCanonB` decide the result canonicalization facts
`ExtResCanon` that `groundCheckExt_sound` takes as a hypothesis, so the gate
`groundCheckExtRes` grounds a data root with no hypothesis beyond the kernel model and
SrcEval's run (`groundCheckExtRes_sound`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

universe w

theorem pairResFacts_of_check {env : KEnv} {ps : PairSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} (h : pairResFactsB env ps κ lpsOf = true) :
    PairResFacts env ⟨ps.ind, ps.mkCtor⟩ κ lpsOf := by
  unfold pairResFactsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hI, hM⟩, hP⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · split at hI
    next cvI capsI hf => exact ⟨cvI, capsI, hf⟩
    next => cases hI
  · split at hM
    next cvM hf =>
      split at hM
      next u v hl => exact ⟨cvM, u, v, hf, hl, of_decide_eq_true hM⟩
      next => cases hM
    next => cases hM
  · split at hP
    next e0 hf0 =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, projSortPos, bne_iff_ne,
        levelEval_eq, levelSubstFn_eq, ne_eq] at hP
      obtain ⟨⟨⟨⟨⟨⟨hc, hnp⟩, hnf⟩, hoff⟩, hs⟩, hb⟩, -⟩ := hP
      exact ⟨e0, hf0, hc, hnp, hnf, hoff, hs, hb⟩
    next => cases hP
  · split at hP
    next e0 hf0 =>
      simp only [Bool.and_eq_true] at hP
      obtain ⟨-, h1⟩ := hP
      split at h1
      next e1 hf1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, projSortPos, bne_iff_ne,
          levelEval_eq, levelSubstFn_eq, ne_eq] at h1
        obtain ⟨⟨⟨⟨⟨hc, hnp⟩, hnf⟩, hoff⟩, hs⟩, hb⟩ := h1
        exact ⟨e1, hf1, hc, hnp, hnf, ⟨e0, hf0, hoff⟩, hs, hb⟩
      next => cases h1
    next => cases hP

theorem listResFacts_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {lc : ListCanonKeys}
    (h : listResFactsB p env sch.list κ lpsOf lc = true) :
    ListResFacts p env sch.toGrounding κ lpsOf := by
  unfold listResFactsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hL⟩, hC⟩, hkI⟩, hkN⟩, hkC⟩, hpN⟩, hpC⟩, hnil⟩, hcons⟩ := h
  refine
    { eqBasis := eqBasis_of_check hE
      listBasis := listBasis_of_check hL
      canon := ⟨lc, listCanon_of_check hC⟩
      kInd := hkI
      kNil := hkN
      kCons := hkC
      pNil := hpN
      pCons := hpC
      nilPin := ?_
      consPin := ?_ }
  · intro c hc
    rw [hpN] at hc
    cases hc
    refine ⟨hkN, ?_⟩
    split at hnil
    next ci hf => exact ⟨ci, hf, of_decide_eq_true hnil⟩
    next => cases hnil
  · intro c hc
    rw [hpC] at hc
    cases hc
    refine ⟨hkC, ?_⟩
    split at hcons
    next ci hf => exact ⟨ci, hf, of_decide_eq_true hcons⟩
    next => cases hcons

theorem wordCanonFacts_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId} {w : IxCC.Src.Width}
    (h : wordResFactsB p env sch κ lpsOf Sl w = true) :
    WordCanonFacts p env sch.toGrounding κ lpsOf (· ∈ Sl) w := by
  unfold wordResFactsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hE, hW⟩, hk⟩ := h
  split at hk
  next tk htk =>
    obtain ⟨hpins, ⟨kB, kR, kS, hbr⟩, ⟨ta, htow⟩, hin⟩ := width_of hW htk
    exact ⟨eqBasis_of_check hE, ⟨tk, ta, kB, kR, kS, hbr, htow, hpins, of_decide_eq_true hk⟩,
      hin⟩
  next => cases hk

theorem byteArrayResFacts_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {aux : ArrayAuxKeys}
    (h : byteArrayResFactsB p env sch κ lpsOf Sl aux = true) :
    ByteArrayResFacts p env sch.toGrounding κ lpsOf (· ∈ Sl) := by
  unfold byteArrayResFactsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hW, hL⟩, hB⟩, hC⟩, hP⟩, hAi⟩, hAm⟩, hpA⟩ := h
  exact ⟨wordCanonFacts_of_check hW, listResFacts_of_check hL,
    ⟨aux.ak, aux.lc, arrayBasis_of_check hB, listCanon_of_check hC, arrayPinsOk_of_check hP,
      hAi, hAm⟩, hpA⟩

theorem arrayResFacts_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP}
    {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {aux : ArrayAuxKeys}
    (h : arrayResFactsB p env sch κ lpsOf Sl aux = true) :
    ArrayResFacts p env sch.toGrounding κ lpsOf (· ∈ Sl) := by
  unfold arrayResFactsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hL, hB⟩, hC⟩, hP⟩, hAi⟩, hAm⟩, hpA⟩ := h
  exact ⟨listResFacts_of_check hL,
    ⟨aux.ak, aux.lc, arrayBasis_of_check hB, listCanon_of_check hC, arrayPinsOk_of_check hP,
      hAi, hAm⟩, hpA⟩

theorem extResCanon_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {Sl : List CId} {aux? : Option ArrayAuxKeys} :
    ∀ {t : FoTyExtP}, extResCanonB p env sch κ lpsOf Sl aux? t = true →
      ExtResCanon p env sch.toGrounding κ lpsOf (· ∈ Sl) t.toGrounding
  | .nat, _ => trivial
  | .enum _, _ => trivial
  | .word _, h => wordCanonFacts_of_check h
  | .option _, h => by simp [extResCanonB] at h
  | .byteArray, h => by
    simp only [extResCanonB] at h
    split at h
    next aux => exact byteArrayResFacts_of_check h
    next => cases h
  | .array t, h => by
    simp only [extResCanonB, Bool.and_eq_true] at h
    obtain ⟨ha, ht⟩ := h
    refine ⟨?_, extResCanon_of_check ht⟩
    split at ha
    next aux => exact arrayResFacts_of_check ha
    next => cases ha
  | .pair a b, h => by
    simp only [extResCanonB, Bool.and_eq_true] at h
    obtain ⟨⟨hp, ha⟩, hb⟩ := h
    exact ⟨pairResFacts_of_check hp, extResCanon_of_check ha, extResCanon_of_check hb⟩
  | .list t, h => by
    simp only [extResCanonB, Bool.and_eq_true] at h
    obtain ⟨hl, ht⟩ := h
    refine ⟨?_, extResCanon_of_check ht⟩
    split at hl
    next lc => exact listResFacts_of_check hl
    next => cases hl

theorem extArgsSlotsOk_nat {sch : ExtSchema} {κ : CId → KKey} :
    ∀ (n : Nat) (xs : List Value), xs.length = n →
      ExtArgsSlotsOk sch κ ((List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding) xs
  | 0, [], _ => trivial
  | n + 1, _ :: xs, h => ⟨by simp [FoTyExtP.toGrounding, ExtValSlotsOk],
      extArgsSlotsOk_nat n xs (by simpa using h)⟩

theorem foArgsExtPB_length {p : Program} {sch : ExtSchemaP} {κ : CId → KKey} :
    ∀ {ts : List FoTyExtP} {xs : List Value} {es : List KExpr},
      foArgsExtPB p sch κ ts xs es = true → xs.length = ts.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [foArgsExtPB, Bool.and_eq_true] at h
    simp [foArgsExtPB_length h.2]
  | [], _ :: _, _, h => by simp [foArgsExtPB] at h
  | [], [], _ :: _, h => by simp [foArgsExtPB] at h
  | _ :: _, [], _, h => by simp [foArgsExtPB] at h
  | _ :: _, _ :: _, [], h => by simp [foArgsExtPB] at h

/-- **The root applied to literals denotes**, in every model of the environment, under the root
facts on the selected environment: the root's constant is stored at no level parameters, and when
there are arguments the `Nat` basis is stored (an argument type is `Nat`). -/
theorem rootApp_denotes {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {p : Program}
    {sch : ExtSchema} {κ : CId → KKey} {ann : Src.Relevance.Ann} {Sl : List CId} {root : CId}
    {args : List FoTyExt} {res : FoTyExt}
    (hR : RootFactsExt p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root args res)
    (M : Model V env) (ns : List Nat) (hnat : ns ≠ [] → FoTyExt.nat ∈ args)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
      (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨ci, hfr, hlr, -⟩ := hR.stored
  rw [← hden]
  cases ns with
  | nil => exact ⟨_, (den_const0 hfr hlr).mpr rfl⟩
  | cons m ms =>
    have hN : NatBasis (selEnv p env κ Sl) := (hR.argTypes _ (hnat (List.cons_ne_nil _ _))).1
    have hF0 := natFacts M' hN φ
    rw [← hc]
    exact ⟨_, (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl,
      denotesList_lits M' hF0 ρ (m :: ms), rfl⟩⟩

/-- **The data-result grounding gate is sound** (`groundCheckExtRes`): when it accepts root 0
of `src` at `n` `Nat` parameters, at the result type `res` it returns, then in every kernel model
of the admitted environment, SrcEval's result on `Nat` inputs, read as a kernel term `eo` at
`res` (the result reading `foValExtRPB`), denotes what the kernel application of the root to the
inputs denotes. No hypothesis on the environment remains: the result canonicalization facts are
decided. -/
theorem groundCheckExtRes_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann} {n : Nat}
    {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtRes k src ann n target = .ok sig) :
    sig.1 = List.replicate n .nat ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      src.roots.head? = some (target, root) ∧
      extSchemaOf? src (resTermOf src root) = some sch ∧
      keyOf k.acc target = some (κ root) ∧
      (∀ (M : Model V k.acc.env) (ns : List Nat), ns.length = n →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X, Denotes M.cval k.acc.env φ ρ
          (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X) ∧
      ∀ (M : Model V k.acc.env) {fuel : Nat} {xs : List Value} {es : List KExpr} {v : Value}
        {eo : KExpr},
        foArgsExtPB src sch κ sig.1 xs es = true →
        IxCC.Src.run src fuel root xs = .ok v →
        foValExtRPB src sch κ sig.2 v eo = true →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
          Denotes M.cval k.acc.env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
          Denotes M.cval k.acc.env φ ρ eo X := by
  unfold groundCheckExtRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    next res sch hres hsch =>
      split at h
      next hcanon =>
        have h := mapError_eq_ok h
        unfold groundCheckExt at h
        rw [hr] at h
        dsimp only at h
        split at h
        · split at h
          · rename_i _ hok
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtProdB_sound hok
            subst h7
            rw [rootCheckExtPB_eq] at h1
            refine ⟨rfl, sch, keyMap k.rd, root, rfl, hsch, by rw [keyOf_eq]; exact h8,
              fun M ns hns φ ρ => rootApp_denotes (rootFactsExt_of_check h1) M ns (fun hne => by
                subst hns; cases ns with
                | nil => exact absurd rfl hne
                | cons _ _ => simp [List.replicate_succ, FoTyExtP.toGrounding]) φ ρ, ?_⟩
            intro M fuel xs es v eo hA hrun hO φ ρ X hX
            have hPS := extArgsSlotsOk_nat (sch := sch.toGrounding) (κ := keyMap k.rd) n xs
              (by rw [foArgsExtPB_length hA, List.length_replicate])
            rw [foArgsExtPB_eq] at hA
            have hArgC : ∀ t ∈ (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding,
                ExtArgCtorOk src (selEnv src k.acc.env (keyMap k.rd) (closureOfExt src root []))
                  sch.toGrounding (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd))
                  (· ∈ closureOfExt src root [])
                  (fun c ls => Ok src ann c ls ∧
                    (c, ls) ∈ (instWalk src [root] instFuel).getD []) t := by
              intro t ht
              simp only [List.map_replicate, List.mem_replicate] at ht
              rw [ht.2]
              trivial
            exact rootSoundExtR_of_check (M := M) h2 h3 h4 h5 h6 h1 hArgC
              (extResCanon_of_check hcanon) hA hPS hrun (foValExtR_of_RPB hO) φ ρ X hX
          · cases h
        · cases h
      next => cases h
    next => cases h
    next => cases h

/-- The argument-side reading of a value implies the result-side one: `foValExtRPB` reads a word
through `Program.asWord?`, which accepts the exact tower `foValExtPB` requires, and agrees with
`foValExtPB` on every other constructor. -/
theorem foValExtRPB_of_foValExtPB {p : Program} {sch : ExtSchemaP} {κ : CId → KKey} :
    ∀ {t : FoTyExtP} {v : Value} {e : KExpr},
      foValExtPB p sch κ t v e = true → foValExtRPB p sch κ t v e = true := by
  intro t v e h
  fun_induction foValExtPB p sch κ t v e <;>
    (simp_all [foValExtRPB, Program.asWord?]; try omega)


end IxCC.Correct
