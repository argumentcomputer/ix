import IxCC.Cfg.Rc.Proof.PtrEqReflect
import IxCC.Rt.Rc.Array.Proof.UnifiedRelease
import IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers
import IxCC.Rt.Rc.Proof.Readback.Fuel
import IxCC.Lir.Proof.Relabel
import IxCC.Own.Plain.Proof.Owned.Reach
import IxCC.Own.Plain.Proof.Owned.Takes
import IxCC.Rt.Proof.Heap
import IxCC.Rt.Proof.Chunk
import IxCC.Rt.Proof.Rel
import IxCC.Rt.Proof.Prune
import IxCC.Rt.Proof.StepFrame
import IxCC.Rt.Proof.SwitchLink
import IxCC.Lir.Proof.Split
import IxCC.Cfg.Rc.Proof.Physical.Bridge.RawWords
import IxCC.X86.Width

/-! # Soundness of Certified x86-64 `ptrEq` Entry Prologue (`IxCC.Cfg.Rc.Proof.PtrEq`)

Mode-independent (`{nc : Bool}`) verification primitives bridging
`IxCC.Cfg.Rc.Proof.PtrEqReflect` to both the plain-RC (`Array/Sound`) and counted-cells
(`CellsWholeCode` / `CellsSound`) x86-64 lowering proofs:

1. **Plan & eligibility inversion** (`lookupEntry_buildPlan_spec`): recovers the certified
   candidate `cand ∈ discoverPtrEqCandsCtorBounded F effL.cert`, exact `trueInfo` row in
   `F.ctorInfo?`, `dataWordInj`, and `ownedTaggedIdx` characterization.
2. **`Lir.FuncSim` preservation** (`instrumentFuncAtBase_funcSim`, `instrumentAtBase_funcSim`):
   proves `PtrEq` entry instrumentation commutes cleanly with `prune` and `splitCriticalEdges`
   via a `+2` shifted label relation.
3. **Word injectivity on `.data d`** (`fir_eq_of_word_eq`): combines live arena address
   uniqueness (`UnifiedAllocatorReady.slot_unique_by_address`) on even words with
   `dataWordInj` + `ctor0Word` injectivity on odd words to deduce exact `Fir.Val` equality
   (and `FirValKeyEq`) from machine-word equality `w_a = w_b`.
4. **Arena depth bound & clock scaling** (`ctorDepth_le_region`, `ptrClockScale_gt_budget`):
   bounds `ctorDepth v₁ ≤ 1 + regionBytes / 8` from `Readback.liveBefore` capacity and
   `Own.Rc.HeapOk`, proving `ptrSlopeOf * ctorDepth v₁ + ptrSlackOf < ptrClockScale`.
5. **Block `0` guard & Block `1` release loop** (`ptrEq_enter_branch_ne`,
   `ptrEq_enter_branch_eq`, `ptrEq_decStmts_run`, `refsIn_ownedTagged_eq`): executes Block `0`'s
   `cmp + br` at cost `0` and Block `1`'s `l.decWrapper` calls via `decArr_release_unified_tags_kept`,
   preserving `UnifiedAllocatorReady`, `HeapOk`, `ReachablePreserved`, `PrivPreserved`,
   `ArrKindsPreserved`, and live-cell backwards existence, reaching `RetAt ... (Rt.ctor0Word e.trueTag)`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.PtrEq

open IxCC.Fir (Var FunId Arg Code CtorInfo)
open IxCC.Key (CtorKey)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (FunShapes ShapeCert ValOk ValsOk arrEnc)
open IxCC.Cfg.Rc.Native (Layout decrementWrapper)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady ArrKindsPreserved decArrEnv)
open IxCC.Own (RVal Heap Body Cell OMode)
open IxCC.Own.Rc (Balance HeapOk refsIn dropAll)

/-! ## Section 1: Plan & Eligibility Inversion -/

theorem ctorNullaryTag?_spec {F : Fir.Program} {k : CtorKey} {tag : Nat}
    (h : ctorNullaryTag? F k = some tag) :
    k ≠ .arr ∧ F.known.natZero ≠ some k ∧ F.known.natSucc ≠ some k ∧
    ∃ ci : Fir.CtorInfo,
      F.ctorInfo? k = some ci ∧ ci.key = k ∧ ci.arity = 0 ∧ ci.fieldless = true ∧
      ci.tag = tag ∧ ci.tag ≤ Rt.maxTag := by
  unfold ctorNullaryTag? at h
  split at h
  · cases h
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
    cases hci : F.ctorInfo? k with
    | none => simp [hci] at h
    | some ci =>
      simp only [hci] at h
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
        simp only [Option.some.injEq] at h
        have hkey : ci.key = k := by
          unfold Fir.Program.ctorInfo? Fir.CtorInfo.ofKey at hci
          cases hf : F.ctors.find? (·.key == k) with
          | none => simp [hf] at hci
          | some e =>
            simp only [hf, Option.map_some, Option.some.injEq] at hci
            subst hci
            rfl
        exact ⟨hnot.1.1, hnot.1.2, hnot.2, ci, rfl, hkey, hok.1.1, hok.1.2, h, hok.2⟩
      · cases h

theorem nullaryTagsInjective_spec {F : Fir.Program} :
    ∀ {ks : List CtorKey}, nullaryTagsInjective F ks = true →
      ∀ {k₁ k₂ : CtorKey}, k₁ ∈ ks → k₂ ∈ ks →
        ∃ t₁ t₂, ctorNullaryTag? F k₁ = some t₁ ∧ ctorNullaryTag? F k₂ = some t₂ ∧
          (t₁ = t₂ → k₁ = k₂)
  | [], _, _, _, h1, _ => by cases h1
  | k :: rest, h, k₁, k₂, h1, h2 => by
    unfold nullaryTagsInjective at h
    cases hk : ctorNullaryTag? F k with
    | none => simp [hk] at h
    | some t =>
      simp only [hk, Bool.and_eq_true] at h
      obtain ⟨hall, hrest⟩ := h
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact ⟨t, t, hk, hk, fun _ => rfl⟩
      · have hcheck := List.all_eq_true.mp hall k₂ h2'
        simp only [Bool.or_eq_true, beq_iff_eq] at hcheck
        rcases hcheck with rfl | hne
        · exact ⟨t, t, hk, hk, fun _ => rfl⟩
        · cases hk2 : ctorNullaryTag? F k₂ with
          | none => simp [hk2] at hne
          | some t₂ =>
            simp only [hk2, bne_iff_ne] at hne
            exact ⟨t, t₂, hk, rfl, fun heq => absurd heq.symm hne⟩
      · have hcheck := List.all_eq_true.mp hall k₁ h1'
        simp only [Bool.or_eq_true, beq_iff_eq] at hcheck
        rcases hcheck with rfl | hne
        · exact ⟨t, t, hk, hk, fun _ => rfl⟩
        · cases hk1 : ctorNullaryTag? F k₁ with
          | none => simp [hk1] at hne
          | some t₁ =>
            simp only [hk1, bne_iff_ne] at hne
            exact ⟨t₁, t, rfl, hk, fun heq => absurd heq hne⟩
      · exact nullaryTagsInjective_spec hrest h1' h2'

theorem dataWordInj_spec {F : Fir.Program} {cert : ShapeCert} {d : Nat}
    (h : dataWordInj F cert d = true) :
    ∃ D, cert.data? d = some D ∧
      (∀ p ∈ D.ctors, p.1 ≠ .arr ∧ F.known.natZero ≠ some p.1 ∧ F.known.natSucc ≠ some p.1) ∧
      ∀ k₁ k₂, (k₁, []) ∈ D.ctors → (k₂, []) ∈ D.ctors →
        ∃ t₁ t₂, ctorNullaryTag? F k₁ = some t₁ ∧ ctorNullaryTag? F k₂ = some t₂ ∧
          (t₁ = t₂ → k₁ = k₂) := by
  unfold dataWordInj at h
  cases hd : cert.data? d with
  | none => simp [hd] at h
  | some D =>
    simp only [hd, Bool.and_eq_true] at h
    obtain ⟨⟨_, hnoRes⟩, hinj⟩ := h
    refine ⟨D, rfl, ?_, ?_⟩
    · intro p hp
      have hp' := List.all_eq_true.mp hnoRes p hp
      simp only [Bool.and_eq_true, bne_iff_ne] at hp'
      exact ⟨hp'.1.1, hp'.1.2, hp'.2⟩
    · intro k₁ k₂ h1 h2
      have hm1 : k₁ ∈ D.ctors.filterMap (fun (k, fl) => if fl.isEmpty then some k else none) :=
        List.mem_filterMap.mpr ⟨(k₁, []), h1, by simp⟩
      have hm2 : k₂ ∈ D.ctors.filterMap (fun (k, fl) => if fl.isEmpty then some k else none) :=
        List.mem_filterMap.mpr ⟨(k₂, []), h2, by simp⟩
      exact nullaryTagsInjective_spec hinj hm1 hm2

theorem buildEntry?_spec {F : Fir.Program} {effL : Raw.ArrLayout} {borrows : Own.Plain.BorrowSigs}
    {isLib retWord : FunId → Bool} {cand : PtrEqCand} {e : PtrEqEntry}
    (h : buildEntry? F effL borrows isLib retWord cand = some e) :
    e.fid = cand.fid ∧ e.prefixLen = cand.prefixLen ∧ e.trueCtor = cand.trueCtor ∧
    cand.fid < F.size ∧ isLib cand.fid = false ∧ retWord cand.fid = false ∧
    F.exports.contains cand.fid = false ∧
    ∃ fd pa pb σa retInd retKs trueInfo,
      F.fun? cand.fid = some fd ∧
      fd.params.length = cand.prefixLen + 2 ∧
      (fd.params.map Prod.fst).drop cand.prefixLen = [pa, pb] ∧
      effL.varWidth cand.fid pa = none ∧
      effL.varWidth cand.fid pb = none ∧
      effL.retWidth cand.fid = none ∧
      (effL.cert.fn cand.fid).var pa = σa ∧
      ((∃ d, σa = .data d ∧ (effL.cert.fn cand.fid).var pb = .data d ∧
          dataWordInj F effL.cert d = true) ∨
        entryCaseWordInj F fd pa pb = true) ∧
      (effL.cert.fn cand.fid).ret = .enum retInd ∧
      cand.natMeasure = false ∧
      effL.cert.enum? retInd = some retKs ∧
      cand.trueCtor ∈ retKs ∧
      ctorNullaryTag? F cand.trueCtor = some e.trueTag ∧
      F.ctorInfo? cand.trueCtor = some trueInfo ∧
      cand.trueCtor ≠ .arr ∧
      F.known.natZero ≠ some cand.trueCtor ∧
      F.known.natSucc ≠ some cand.trueCtor ∧
      trueInfo.key = cand.trueCtor ∧
      trueInfo.arity = 0 ∧
      trueInfo.fieldless = true ∧
      trueInfo.tag = e.trueTag ∧
      trueInfo.tag ≤ Rt.maxTag ∧
      (e.ownedTaggedIdx = ((fd.params.map Prod.fst).zipIdx).filterMap fun (pv, idx) =>
        if (borrows.getD cand.fid []).getD idx false then none
        else if (effL.varWidth cand.fid pv).isSome then none
        else if isGuaranteedImmShape F effL.cert ((effL.cert.fn cand.fid).var pv) then none
        else some idx) ∧
      e.hasSelfTail = codeHasSelfTail cand.fid fd.body := by
  unfold buildEntry? at h
  by_cases hfidLt : cand.fid < F.size
  · simp only [hfidLt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hmeasF : cand.natMeasure with
    | true => simp [hmeasF] at h
    | false =>
      simp only [hmeasF, Bool.false_eq_true, ↓reduceIte] at h
      cases hlibF : isLib cand.fid with
      | true => simp [hlibF] at h
      | false =>
        simp only [hlibF, Bool.false_eq_true, ↓reduceIte] at h
        cases hrwF : retWord cand.fid with
        | true => simp [hrwF] at h
        | false =>
          simp only [hrwF, Bool.false_eq_true, ↓reduceIte] at h
          cases hexpF : F.exports.contains cand.fid with
          | true => simp only [hexpF, ↓reduceIte] at h; cases h
          | false =>
            simp only [hexpF, Bool.false_eq_true, ↓reduceIte] at h
            cases hfun : F.fun? cand.fid with
            | none => simp [hfun] at h
            | some fd =>
              simp only [hfun] at h
              by_cases hlen : fd.params.length = cand.prefixLen + 2
              · simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
                cases hdrop : (fd.params.map Prod.fst).drop cand.prefixLen with
                | nil => simp [hdrop] at h
                | cons pa r1 =>
                  cases r1 with
                  | nil => simp [hdrop] at h
                  | cons pb r2 =>
                    cases r2 with
                    | cons _ _ => simp [hdrop] at h
                    | nil =>
                      simp only [hdrop] at h
                      cases hwa : effL.varWidth cand.fid pa with
                      | some _ => simp [hwa] at h
                      | none =>
                        cases hwb : effL.varWidth cand.fid pb with
                        | some _ => simp [hwa, hwb] at h
                        | none =>
                          cases hwr : effL.retWidth cand.fid with
                          | some _ => simp [hwa, hwb, hwr] at h
                          | none =>
                            simp only [hwa, hwb, hwr, bne_self_eq_false, Bool.or_self,
                              Bool.false_eq_true, ↓reduceIte] at h
                            cases hret : (effL.cert.fn cand.fid).ret with
                            | «enum» retInd =>
                              simp only [hret] at h
                              let wordInjOk : Bool :=
                                match (effL.cert.fn cand.fid).var pa, (effL.cert.fn cand.fid).var pb with
                                | .data da, .data db =>
                                  (da == db && dataWordInj F effL.cert da) || entryCaseWordInj F fd pa pb
                                | _, _ => entryCaseWordInj F fd pa pb
                              have hwordInjT : wordInjOk = true := by
                                cases hwok : wordInjOk with
                                | true => rfl
                                | false =>
                                  change (if !wordInjOk then none else _) = some e at h
                                  simp [hwok] at h
                              change (if !wordInjOk then none else _) = some e at h
                              simp only [hwordInjT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                              have hwordInj :
                                  (∃ d, (effL.cert.fn cand.fid).var pa = .data d ∧
                                    (effL.cert.fn cand.fid).var pb = .data d ∧
                                    dataWordInj F effL.cert d = true) ∨
                                  entryCaseWordInj F fd pa pb = true := by
                                dsimp only [wordInjOk] at hwordInjT
                                cases hva : (effL.cert.fn cand.fid).var pa with
                                | data da =>
                                  cases hvb : (effL.cert.fn cand.fid).var pb with
                                  | data db =>
                                    simp only [hva, hvb, Bool.or_eq_true, Bool.and_eq_true,
                                      beq_iff_eq] at hwordInjT
                                    rcases hwordInjT with ⟨rfl, hinj⟩ | hent
                                    · exact .inl ⟨da, rfl, rfl, hinj⟩
                                    · exact .inr hent
                                  | any | irr | nat | natLt _ | word _ | «enum» _ | «fn» _ _ | inter _ _ | arr _ _ =>
                                    simp only [hva, hvb] at hwordInjT; exact .inr hwordInjT
                                | any | irr | nat | natLt _ | word _ | «enum» _ | «fn» _ _ | inter _ _ | arr _ _ =>
                                  simp only [hva] at hwordInjT; exact .inr hwordInjT
                              cases henum : effL.cert.enum? retInd with
                              | none => simp [henum] at h
                              | some retKs =>
                                simp only [henum] at h
                                cases hc : retKs.contains cand.trueCtor with
                                | false => simp only [hc, Bool.not_false, ↓reduceIte] at h; cases h
                                | true =>
                                  have hmemKs : cand.trueCtor ∈ retKs := List.contains_iff_mem.mp hc
                                  simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                  cases htag : ctorNullaryTag? F cand.trueCtor with
                                  | none => simp [htag] at h
                                  | some tag =>
                                    simp only [htag, Option.some.injEq] at h
                                    subst h
                                    obtain ⟨hneArr, hnz, hns, trueInfo, hci, hkey, har, hfl, htg, hle⟩ :=
                                      ctorNullaryTag?_spec htag
                                    exact ⟨rfl, rfl, rfl, hfidLt, rfl, rfl, rfl,
                                      fd, pa, pb, (effL.cert.fn cand.fid).var pa, retInd, retKs, trueInfo,
                                      rfl, hlen, hdrop, hwa, hwb, rfl, rfl, hwordInj, rfl, rfl,
                                      henum, hmemKs, rfl, hci, hneArr, hnz, hns, hkey, har, hfl,
                                      htg, hle, rfl, rfl⟩
                            | any | irr | nat | natLt _ | word _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
                              simp [hret] at h
              · have hneB : (fd.params.length != cand.prefixLen + 2) = true := bne_iff_ne.mpr hlen
                simp [hneB] at h
  · simp [hfidLt] at h

theorem lookupEntry_buildPlan_spec {F : Fir.Program} {effL : Raw.ArrLayout}
    {borrows : Own.Plain.BorrowSigs} {isLib retWord : FunId → Bool} {f : FunId} {e : PtrEqEntry}
    (h : lookupEntry (buildPlan F effL borrows isLib retWord) f = some e) :
    let cands := discoverPtrEqCandsCtorBounded F effL.cert
    cands ≠ [] ∧ programCtorsTableOk F = true ∧ e.fid = f ∧
    ∃ cand ∈ cands, buildEntry? F effL borrows isLib retWord cand = some e := by
  unfold lookupEntry buildPlan at h
  dsimp only at h
  let cands := discoverPtrEqCandsCtorBounded F effL.cert
  split at h
  · simp at h
  · rename_i hneEmpty
    split at h
    · simp at h
    · rename_i hctors
      have hne : cands ≠ [] := by
        intro heq
        have : (discoverPtrEqCandsCtorBounded F effL.cert).isEmpty = true := by
          change cands.isEmpty = true; rw [heq]; rfl
        exact hneEmpty this
      have hctorsT : programCtorsTableOk F = true := by
        cases hc : programCtorsTableOk F with
        | true => rfl
        | false => exact absurd (by simp [hc]) hctors
      have hmem := List.mem_of_find?_eq_some h
      have hfid := List.find?_some h
      simp only [beq_iff_eq] at hfid
      obtain ⟨cand, hcmem, hbe⟩ := List.mem_filterMap.mp hmem
      exact ⟨hne, hctorsT, hfid, cand, hcmem, hbe⟩

/-! ## Section 2: `freshBase_gt_param` & `Lir.FuncSim` under `instrumentFuncAtBase` -/

private theorem maxList_ge_acc (xs : List Lir.VReg) (acc : Nat) :
    acc ≤ Inline.maxList xs acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))

private theorem maxList_ge_mem {xs : List Lir.VReg} {p : Lir.VReg} (hp : p ∈ xs) (acc : Nat) :
    p ≤ Inline.maxList xs acc := by
  induction xs generalizing acc with
  | nil => cases hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right acc p) (maxList_ge_acc xs (max acc p))
    · exact ih htl (max acc x)

private theorem argMax_ge (a : Lir.Arg) (acc : Nat) : acc ≤ Inline.argMax a acc := by
  cases a with
  | v x => exact Nat.le_max_left _ _
  | imm _ => exact Nat.le_refl _

private theorem argsMax_ge (as : List Lir.Arg) (acc : Nat) : acc ≤ Inline.argsMax as acc := by
  induction as generalizing acc with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.le_trans (argMax_ge a acc) (ih _)

private theorem addrMax_ge (m : Lir.Addr) (acc : Nat) : acc ≤ Inline.addrMax m acc := by
  unfold Inline.addrMax
  have h1 : acc ≤ match m.base with | some (.v x) => max acc x | _ => acc := by
    cases m.base with
    | none => exact Nat.le_refl _
    | some b => cases b with | v x => exact Nat.le_max_left _ _ | _ => exact Nat.le_refl _
  have h2 : ∀ a, a ≤ match m.index with | some (x, _) => max a x | none => a := by
    intro a; cases m.index with | none => exact Nat.le_refl _ | some p => exact Nat.le_max_left _ _
  exact Nat.le_trans h1 (h2 _)

private theorem rhsMax_ge (r : Lir.Rhs) (acc : Nat) : acc ≤ Inline.rhsMax r acc := by
  cases r with
  | arg a => exact argMax_ge a acc
  | bin _ _ a b => exact Nat.le_trans (argMax_ge a acc) (argMax_ge b _)
  | load _ _ m => exact addrMax_ge m acc
  | addr m => exact addrMax_ge m acc
  | select _ _ a b t f =>
    exact Nat.le_trans (argMax_ge a acc)
      (Nat.le_trans (argMax_ge b _) (Nat.le_trans (argMax_ge t _) (argMax_ge f _)))
  | test _ _ a b => exact Nat.le_trans (argMax_ge a acc) (argMax_ge b _)
  | bsr64 a => exact argMax_ge a acc

private theorem limbOpMax_ge (op : Lir.LimbOp) (acc : Nat) : acc ≤ Inline.limbOpMax op acc := by
  cases op with
  | mulWide64 a b => exact Nat.le_trans (argMax_ge a acc) (argMax_ge b _)
  | divWide64 hi lo d =>
    exact Nat.le_trans (argMax_ge hi acc) (Nat.le_trans (argMax_ge lo _) (argMax_ge d _))
  | addCarry64 a b c | subBorrow64 a b c =>
    exact Nat.le_trans (argMax_ge a acc) (Nat.le_trans (argMax_ge b _) (argMax_ge c _))
  | mulAddCarry64 a b x c =>
    exact Nat.le_trans (argMax_ge a acc)
      (Nat.le_trans (argMax_ge b _) (Nat.le_trans (argMax_ge x _) (argMax_ge c _)))

private theorem stmtMax_ge (s : Lir.Stmt) (acc : Nat) : acc ≤ Inline.stmtMax s acc := by
  cases s with
  | assign x r => exact Nat.le_trans (Nat.le_max_left acc x) (rhsMax_ge r _)
  | limb r1 r2 op =>
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left acc r1) (Nat.le_max_left _ r2))
      (limbOpMax_ge op _)
  | store _ m a => exact Nat.le_trans (addrMax_ge m acc) (argMax_ge a _)
  | call rs _ as => exact Nat.le_trans (maxList_ge_acc rs acc) (argsMax_ge as _)

private theorem termMax_ge (t : Lir.Term) (acc : Nat) : acc ≤ Inline.termMax t acc := by
  cases t with
  | jump e => exact argsMax_ge e.args acc
  | br _ _ a b t f =>
    exact Nat.le_trans (argMax_ge a acc)
      (Nat.le_trans (argMax_ge b _) (Nat.le_trans (argsMax_ge t.args _) (argsMax_ge f.args _)))
  | brOvf _ x a b ok ovf =>
    exact Nat.le_trans (Nat.le_max_left acc x)
      (Nat.le_trans (argMax_ge a _)
        (Nat.le_trans (argMax_ge b _) (Nat.le_trans (argsMax_ge ok.args _) (argsMax_ge ovf.args _))))
  | ret as | tail _ as => exact argsMax_ge as acc
  | fail _ | trap => exact Nat.le_refl _

private theorem blockMax_ge (b : Lir.Block) (acc : Nat) : acc ≤ Inline.blockMax b acc := by
  unfold Inline.blockMax
  have h1 : acc ≤ Inline.maxList b.params acc := maxList_ge_acc b.params acc
  have hfold : ∀ (ss : List Lir.Stmt) (a : Nat), a ≤ ss.foldl (fun m s => Inline.stmtMax s m) a := by
    intro ss
    induction ss with
    | nil => intro a; exact Nat.le_refl _
    | cons s ss ih => intro a; exact Nat.le_trans (stmtMax_ge s a) (ih _)
  exact Nat.le_trans h1 (Nat.le_trans (hfold b.body.toList _) (termMax_ge b.term _))

/-- Every parameter of `fn` is strictly below `Inline.freshBase fn`. -/
theorem freshBase_gt_param (fn : Lir.Func) {p : Lir.VReg} (hp : p ∈ fn.params) :
    p < Inline.freshBase fn := by
  have h1 : p ≤ Inline.maxList fn.params 0 := maxList_ge_mem hp 0
  have hfold : ∀ (bs : List Lir.Block) (a : Nat), a ≤ bs.foldl (fun m b => Inline.blockMax b m) a := by
    intro bs
    induction bs with
    | nil => intro a; exact Nat.le_refl _
    | cons b bs ih => intro a; exact Nat.le_trans (blockMax_ge b a) (ih _)
  have h2 : Inline.maxList fn.params 0 ≤ Inline.maxVReg fn :=
    hfold fn.blocks.toList (Inline.maxList fn.params 0)
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) (Nat.lt_succ_self _)

/-- Unpack `isLoopEntry fn = true` into the exact Block `0` entry jump and Block `1` arity. -/
theorem isLoopEntry_spec {fn : Lir.Func} (h : isLoopEntry fn = true) :
    fn.blocks[0]? = some { term := .jump ⟨1, fn.params.map .v⟩ } ∧
    ∃ b1, fn.blocks[1]? = some b1 ∧ b1.params.length = fn.params.length := by
  unfold isLoopEntry at h
  cases h0 : fn.blocks[0]? with
  | none => simp [h0] at h
  | some b0 =>
    cases h1 : fn.blocks[1]? with
    | none => simp [h0, h1] at h
    | some b1 =>
      simp only [h0, h1, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hp, hb⟩, hcold⟩, hlen⟩, hterm⟩ := h
      cases b0 with | mk params body term cold =>
      simp only at hp hb hcold hterm
      have hp' : params = [] := List.isEmpty_iff.mp hp
      have hb' : body = #[] := by
        have := Array.isEmpty_iff.mp hb
        exact this
      subst hp' hb' hcold
      cases term with
      | jump ed =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hterm
        cases ed with | mk tgt args =>
        simp only at hterm
        obtain ⟨rfl, rfl⟩ := hterm
        exact ⟨rfl, b1, rfl, hlen⟩
      | br _ _ _ _ _ _ | brOvf _ _ _ _ _ _ | ret _ | tail _ _ | fail _ | trap =>
        simp at hterm

/-- Construct `isLoopEntry fn = true` from the Block `0` entry jump and Block `1` arity. -/
theorem isLoopEntry_of {fn : Lir.Func} {b1 : Lir.Block}
    (h0 : fn.blocks[0]? = some { term := .jump ⟨1, fn.params.map .v⟩ })
    (h1 : fn.blocks[1]? = some b1) (hlen : b1.params.length = fn.params.length) :
    isLoopEntry fn = true := by
  simp [isLoopEntry, h0, h1, hlen]

/-- Label relation shifted by `+2`, fixing the prepended guard block `0` and fast-path block `1`. -/
def shiftRel (L : Lir.Label → Lir.Label → Prop) (a b : Lir.Label) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (∃ a' b', a = a' + 2 ∧ b = b' + 2 ∧ L a' b')

/-- Label relation for the loop-header guard layout, fixing entry stub `0`, loop-header guard `1`,
and fast-path block `2`, while shifting original blocks `≥ 1` by `+2`. -/
def shiftLoopRel (L : Lir.Label → Lir.Label → Prop) (a b : Lir.Label) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨
  (∃ a' b', 1 ≤ a' ∧ 1 ≤ b' ∧ a = a' + 2 ∧ b = b' + 2 ∧ L a' b')

/-- Label relation for `instrumentFuncAtBase l e baseReg F` when simulating `F → G` via `L`. -/
def instrumentRel (e : PtrEqEntry) (F : Lir.Func) (L : Lir.Label → Lir.Label → Prop) :
    Lir.Label → Lir.Label → Prop :=
  if F.blocks.isEmpty then L
  else match F.params.drop e.prefixLen with
    | [_, _] => if isLoopGuard e F then shiftLoopRel L else shiftRel L
    | _ => L

/-- Label relation for `instrumentAtBase l plan baseReg f F` when simulating `F → G` via `L`. -/
def instrumentAtRel (plan : List PtrEqEntry) (f : FunId) (F : Lir.Func)
    (L : Lir.Label → Lir.Label → Prop) : Lir.Label → Lir.Label → Prop :=
  match lookupEntry plan f with
  | some e => instrumentRel e F L
  | none => L

theorem instrumentFuncAtBase_blocks_getElem? (l : Layout) (e : PtrEqEntry)
    (baseReg : Lir.VReg) (fn : Lir.Func) {pa pb : Lir.VReg}
    (hne : fn.blocks.isEmpty = false) (hdrop : fn.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : isLoopGuard e fn = false) :
    (instrumentFuncAtBase l e baseReg fn).blocks[0]? =
      some { params := [], body := #[], term := .br .eq .w64 (.v pa) (.v pb) ⟨1, []⟩ ⟨2, []⟩, cold := false } ∧
    (instrumentFuncAtBase l e baseReg fn).blocks[1]? =
      some { params := [],
             body := (decStmts l.decWrapper baseReg fn.params e.ownedTaggedIdx).toArray,
             term := .ret [.imm (Rt.ctor0Word e.trueTag)],
             cold := true } ∧
    ∀ k, (instrumentFuncAtBase l e baseReg fn).blocks[k + 2]? =
      (fn.blocks[k]?).map shiftBlock := by
  simp only [instrumentFuncAtBase, hne, Bool.false_eq_true, ↓reduceIte, hdrop, hnoLoop]
  refine ⟨rfl, rfl, fun k => ?_⟩
  simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_map, Array.getElem?_toList]

theorem instrumentFuncAtBase_blocks_getElem?_loop (l : Layout) (e : PtrEqEntry)
    (baseReg : Lir.VReg) (fn : Lir.Func) {pa pb : Lir.VReg}
    (hloop : isLoopGuard e fn = true) (hdrop : fn.params.drop e.prefixLen = [pa, pb]) :
    let n := fn.params.length
    let gparams := (List.range n).map (baseReg + ·)
    (instrumentFuncAtBase l e baseReg fn).blocks[0]? =
      some { term := .jump ⟨1, fn.params.map .v⟩ } ∧
    (instrumentFuncAtBase l e baseReg fn).blocks[1]? =
      some { params := gparams, body := #[],
             term := .br .eq .w64 (.v (baseReg + e.prefixLen)) (.v (baseReg + e.prefixLen + 1))
               ⟨2, []⟩ ⟨3, gparams.map .v⟩,
             cold := false } ∧
    (instrumentFuncAtBase l e baseReg fn).blocks[2]? =
      some { params := [],
             body := (decStmts l.decWrapper (baseReg + n) gparams e.ownedTaggedIdx).toArray,
             term := .ret [.imm (Rt.ctor0Word e.trueTag)],
             cold := true } ∧
    ∀ k, 1 ≤ k → (instrumentFuncAtBase l e baseReg fn).blocks[k + 2]? =
      (fn.blocks[k]?).map shiftLoopBlock := by
  have hle : isLoopEntry fn = true := (Bool.and_eq_true _ _ |>.mp hloop).2
  obtain ⟨h0, b1, h1, _⟩ := isLoopEntry_spec hle
  have hne : fn.blocks.isEmpty = false := by
    have hlt : 0 < fn.blocks.size := (Array.getElem?_eq_some_iff.mp h0).1
    simp only [Array.isEmpty, decide_eq_false_iff_not]; omega
  cases hbl : fn.blocks.toList with
  | nil =>
    have : fn.blocks[0]? = none := by rw [← Array.getElem?_toList, hbl]; rfl
    rw [this] at h0; cases h0
  | cons b0 rest =>
    have hb0Eq : b0 = { term := .jump ⟨1, fn.params.map .v⟩ } := by
      rw [← Array.getElem?_toList, hbl] at h0
      exact Option.some.inj h0
    subst hb0Eq
    simp only [instrumentFuncAtBase, hne, Bool.false_eq_true, ↓reduceIte, hdrop, hloop, hbl]
    refine ⟨rfl, rfl, rfl, fun k hk => ?_⟩
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_map]
      rw [← Array.getElem?_toList, hbl]
      rfl

theorem instrumentFuncAtBase_blocks_ne_empty (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    (fn : Lir.Func) (hne : fn.blocks.isEmpty = false) :
    (instrumentFuncAtBase l e baseReg fn).blocks.isEmpty = false := by
  unfold instrumentFuncAtBase
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · cases hbl : fn.blocks.toList with
      | nil => exact hne
      | cons _ _ => rfl
    · rfl
  · exact hne

private theorem edgeSim_shift {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    {l : Layout} {e : PtrEqEntry} {baseReg : Lir.VReg} {pa pb : Lir.VReg}
    (hFne : F.blocks.isEmpty = false) (hGne : G.blocks.isEmpty = false)
    (hFdrop : F.params.drop e.prefixLen = [pa, pb])
    (hGdrop : G.params.drop e.prefixLen = [pa, pb])
    (hFnoLoop : isLoopGuard e F = false) (hGnoLoop : isLoopGuard e G = false)
    {a b : Lir.Label} {ed ed' : Lir.Edge}
    (he : Lir.EdgeSim F G L a b ed ed') :
    Lir.EdgeSim (instrumentFuncAtBase l e baseReg F) (instrumentFuncAtBase l e baseReg G)
      (shiftRel L) (a + 2) (b + 2)
      (Inline.relabelEdge (· + 2) ed) (Inline.relabelEdge (· + 2) ed') := by
  have ⟨_, _, hFk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg F hFne hFdrop hFnoLoop
  have ⟨_, _, hGk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg G hGne hGdrop hGnoLoop
  intro TB hTB
  simp only [Inline.relabelEdge] at hTB ⊢
  rw [hFk ed.target] at hTB
  cases hFB : F.blocks[ed.target]? with
  | none => simp [hFB] at hTB
  | some TB0 =>
    rcases he hFB with ⟨hargs, hL, hdec⟩ | ⟨hargs, hlt, ed'', c, hGb, hargs2, hL2, hdec2⟩
    · refine .inl ⟨hargs, .inr (.inr ⟨ed.target, ed'.target, rfl, rfl, hL⟩), ?_⟩
      simpa [Nat.add_le_add_iff_right] using hdec
    · refine .inr ⟨hargs, Nat.add_lt_add_right hlt 2, Inline.relabelEdge (· + 2) ed'', c, ?_, hargs2,
        .inr (.inr ⟨ed.target, ed''.target, rfl, rfl, hL2⟩), ?_⟩
      · rw [hGk ed'.target, hGb]
        rfl
      · simpa [Inline.relabelEdge, Nat.add_le_add_iff_right] using hdec2

private theorem edgeSim_shiftLoop {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    {l : Layout} {e : PtrEqEntry} {baseReg : Lir.VReg} {pa pb : Lir.VReg}
    (hFloop : isLoopGuard e F = true) (hGloop : isLoopGuard e G = true)
    (hFdrop : F.params.drop e.prefixLen = [pa, pb])
    (hGdrop : G.params.drop e.prefixLen = [pa, pb])
    (hL01 : ∀ x y, L x y → (x = 0 ↔ y = 0) ∧ (x = 1 ↔ y = 1))
    {a b : Lir.Label} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) {ed ed' : Lir.Edge}
    (he : Lir.EdgeSim F G L a b ed ed') :
    Lir.EdgeSim (instrumentFuncAtBase l e baseReg F) (instrumentFuncAtBase l e baseReg G)
      (shiftLoopRel L) (a + 2) (b + 2)
      (Inline.relabelEdge shiftLoopTarget ed) (Inline.relabelEdge shiftLoopTarget ed') := by
  have ⟨_, _, _, hFk⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg F hFloop hFdrop
  have ⟨_, _, _, hGk⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg G hGloop hGdrop
  obtain ⟨hF0, bF1, hF1, _⟩ := isLoopEntry_spec (Bool.and_eq_true _ _ |>.mp hFloop).2
  have hshiftRel : ∀ (x y : Nat), L x y → shiftLoopRel L (shiftLoopTarget x) (shiftLoopTarget y) := by
    intro x y hLxy
    have ⟨h0, h1⟩ := hL01 x y hLxy
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := h0.mp hx0
      subst hx0 hy0; exact .inl ⟨rfl, rfl⟩
    · by_cases hx1 : x = 1
      · have hy1 : y = 1 := h1.mp hx1
        subst hx1 hy1; exact .inr (.inl ⟨rfl, rfl⟩)
      · have hy0 : y ≠ 0 := fun h => hx0 (h0.mpr h)
        have hy1 : y ≠ 1 := fun h => hx1 (h1.mpr h)
        have hxgt : ¬ (x ≤ 1) := by omega
        have hygt : ¬ (y ≤ 1) := by omega
        have hx1' : (1 : Nat) ≤ x := by omega
        have hy1' : (1 : Nat) ≤ y := by omega
        simp only [shiftLoopTarget, hxgt, hygt, ↓reduceIte]
        exact .inr (.inr (.inr ⟨x, y, hx1', hy1', rfl, rfl, hLxy⟩))
  have hshiftDec : ∀ {x y s t : Nat}, L x y → 1 ≤ s → 1 ≤ t →
      decide (y ≤ t) = decide (x ≤ s) →
      decide (shiftLoopTarget y ≤ t + 2) = decide (shiftLoopTarget x ≤ s + 2) := by
    intro x y s t hLxy hs ht hdec
    have ⟨h0, h1⟩ := hL01 x y hLxy
    by_cases hx0 : x = 0
    · have hy0 : y = 0 := h0.mp hx0
      subst hx0 hy0; simp [shiftLoopTarget]
    · by_cases hx1 : x = 1
      · have hy1 : y = 1 := h1.mp hx1
        subst hx1 hy1
        have h1t : (1 : Nat) ≤ t + 2 := by omega
        have h1s : (1 : Nat) ≤ s + 2 := by omega
        simp only [shiftLoopTarget, Nat.le_refl, ↓reduceIte]
        rw [decide_eq_true h1t, decide_eq_true h1s]
      · have hy0 : y ≠ 0 := fun h => hx0 (h0.mpr h)
        have hy1 : y ≠ 1 := fun h => hx1 (h1.mpr h)
        have hxgt : ¬ (x ≤ 1) := by omega
        have hygt : ¬ (y ≤ 1) := by omega
        simp only [shiftLoopTarget, hxgt, hygt, ↓reduceIte]
        simpa [Nat.add_le_add_iff_right] using hdec
  intro TB hTB
  simp only [Inline.relabelEdge] at hTB ⊢
  have hFBex : ∃ TB0, F.blocks[ed.target]? = some TB0 := by
    by_cases ht0 : ed.target = 0
    · rw [ht0]; exact ⟨_, hF0⟩
    · by_cases ht1 : ed.target = 1
      · rw [ht1]; exact ⟨_, hF1⟩
      · have hne0 : (ed.target : Nat) ≠ 0 := ht0
        have hne1 : (ed.target : Nat) ≠ 1 := ht1
        have htgt : ¬ (ed.target ≤ 1) := by
          intro hle
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
          · exact hne0 h
          · exact hne1 h
        have hsh : shiftLoopTarget ed.target = ed.target + 2 := by
          simp only [shiftLoopTarget, htgt, ↓reduceIte]
        have ht1' : 1 ≤ ed.target := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne0)
        rw [hsh, hFk ed.target ht1'] at hTB
        cases hFB : F.blocks[ed.target]? with
        | none => simp [hFB] at hTB
        | some TB0 => exact ⟨TB0, rfl⟩
  obtain ⟨TB0, hFB⟩ := hFBex
  rcases he hFB with ⟨hargs, hL, hdec⟩ | ⟨hargs, hlt, ed'', c, hGb, hargs2, hL2, hdec2⟩
  · exact .inl ⟨hargs, hshiftRel _ _ hL, hshiftDec hL ha1 hb1 hdec⟩
  · have hed'Ge2 : 2 ≤ ed'.target := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hb1 hlt)
    have hed'Gt : ¬ (ed'.target ≤ 1) := Nat.not_le_of_gt hed'Ge2
    have hed'Ge1 : 1 ≤ ed'.target := Nat.le_trans (by decide : 1 ≤ 2) hed'Ge2
    have hsh' : shiftLoopTarget ed'.target = ed'.target + 2 := by
      simp only [shiftLoopTarget, hed'Gt, ↓reduceIte]
    have hlt2 : b + 2 < ed'.target + 2 := Nat.add_lt_add_right hlt 2
    refine .inr ⟨hargs, by rw [hsh']; exact hlt2, Inline.relabelEdge shiftLoopTarget ed'', c, ?_,
      hargs2, hshiftRel _ _ hL2, ?_⟩
    · rw [hsh', hGk ed'.target hed'Ge1, hGb]
      rfl
    · have hres := hshiftDec hL2 ha1 hed'Ge1 hdec2
      simp only [Inline.relabelEdge, hsh']
      exact hres

/-- `instrumentFuncAtBase` preserves `Lir.FuncSim` under `instrumentRel e F L` (covering both
`prune` and `splitCriticalEdges`, for both entry-guarded and loop-guarded functions). -/
theorem instrumentFuncAtBase_funcSim (l : Layout) (e : PtrEqEntry) (baseReg : Lir.VReg)
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    (hsim : Lir.FuncSim F G L)
    (hFne : F.blocks.isEmpty = false) (hGne : G.blocks.isEmpty = false)
    (hloop : e.hasSelfTail = true →
      isLoopEntry F = true ∧ isLoopEntry G = true ∧
      L 1 1 ∧ ∀ a b, L a b → (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1)) :
    Lir.FuncSim (instrumentFuncAtBase l e baseReg F) (instrumentFuncAtBase l e baseReg G)
      (instrumentRel e F L) := by
  unfold instrumentRel
  simp only [hFne, Bool.false_eq_true, ↓reduceIte]
  cases hdrop : F.params.drop e.prefixLen with
  | nil =>
    have hGdrop : G.params.drop e.prefixLen = [] := by rw [hsim.params, hdrop]
    simp only [instrumentFuncAtBase, hFne, hGne, Bool.false_eq_true, ↓reduceIte, hdrop, hGdrop]
    exact hsim
  | cons pa r1 =>
    cases r1 with
    | nil =>
      have hGdrop : G.params.drop e.prefixLen = [pa] := by rw [hsim.params, hdrop]
      simp only [instrumentFuncAtBase, hFne, hGne, Bool.false_eq_true, ↓reduceIte, hdrop, hGdrop]
      exact hsim
    | cons pb r2 =>
      cases r2 with
      | cons pc r3 =>
        have hGdrop : G.params.drop e.prefixLen = pa :: pb :: pc :: r3 := by rw [hsim.params, hdrop]
        simp only [instrumentFuncAtBase, hFne, hGne, Bool.false_eq_true, ↓reduceIte, hdrop, hGdrop]
        exact hsim
      | nil =>
        have hGdrop : G.params.drop e.prefixLen = [pa, pb] := by rw [hsim.params, hdrop]
        cases hst : e.hasSelfTail with
        | false =>
          have hFnoLoop : isLoopGuard e F = false := by simp [isLoopGuard, hst]
          have hGnoLoop : isLoopGuard e G = false := by simp [isLoopGuard, hst]
          simp only [hFnoLoop, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hF0, hF1, hFk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg F hFne hdrop hFnoLoop
          obtain ⟨hG0, hG1, hGk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg G hGne hGdrop hGnoLoop
          refine ⟨by simp [hsim.params], .inl ⟨rfl, rfl⟩, ?_⟩
          intro a b B hrel hFB
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl, hLab⟩
          · rw [hF0] at hFB; cases hFB
            refine ⟨_, false, hG0, ⟨1, []⟩, ⟨2, []⟩, rfl, ?_, ?_⟩
            · intro TB _
              exact .inl ⟨rfl, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
            · intro TB _
              exact .inl ⟨rfl, .inr (.inr ⟨0, 0, rfl, rfl, hsim.entry⟩), rfl⟩
          · rw [hF1] at hFB; cases hFB
            refine ⟨_, true, ?_, rfl⟩
            rw [hG1, hsim.params]
          · rw [hFk a'] at hFB
            cases hFa : F.blocks[a']? with
            | none => simp [hFa] at hFB
            | some B0 =>
              simp only [hFa, Option.map_some, Option.some.injEq] at hFB
              subst hFB
              obtain ⟨t', c, hGb, htsim⟩ := hsim.block hLab hFa
              refine ⟨Inline.relabelTerm (· + 2) t', c, ?_, ?_⟩
              · rw [hGk b', hGb]
                rfl
              · change Lir.TermSim (instrumentFuncAtBase l e baseReg F)
                  (instrumentFuncAtBase l e baseReg G) (shiftRel L) (a' + 2) (b' + 2)
                  (Inline.relabelTerm (· + 2) B0.term) (Inline.relabelTerm (· + 2) t')
                cases ht : B0.term with
                | jump ed =>
                  rw [ht] at htsim
                  obtain ⟨ed', rfl, hed⟩ := htsim
                  exact ⟨Inline.relabelEdge (· + 2) ed', rfl,
                    edgeSim_shift hFne hGne hdrop hGdrop hFnoLoop hGnoLoop hed⟩
                | br cc w x y ed1 ed2 =>
                  rw [ht] at htsim
                  obtain ⟨t1, f1, rfl, he1, he2⟩ := htsim
                  exact ⟨Inline.relabelEdge (· + 2) t1, Inline.relabelEdge (· + 2) f1, rfl,
                    edgeSim_shift hFne hGne hdrop hGdrop hFnoLoop hGnoLoop he1,
                    edgeSim_shift hFne hGne hdrop hGdrop hFnoLoop hGnoLoop he2⟩
                | brOvf op r x y ed1 ed2 =>
                  rw [ht] at htsim
                  obtain ⟨ok1, ovf1, rfl, he1, he2⟩ := htsim
                  exact ⟨Inline.relabelEdge (· + 2) ok1, Inline.relabelEdge (· + 2) ovf1, rfl,
                    edgeSim_shift hFne hGne hdrop hGdrop hFnoLoop hGnoLoop he1,
                    edgeSim_shift hFne hGne hdrop hGdrop hFnoLoop hGnoLoop he2⟩
                | ret as => rw [ht] at htsim; subst htsim; rfl
                | tail g as => rw [ht] at htsim; subst htsim; rfl
                | fail err => rw [ht] at htsim; subst htsim; rfl
                | trap => rw [ht] at htsim; subst htsim; rfl
        | true =>
          obtain ⟨hFle, hGle, hL11, hL01⟩ := hloop hst
          have hFloop : isLoopGuard e F = true := by simp [isLoopGuard, hst, hFle]
          have hGloop : isLoopGuard e G = true := by simp [isLoopGuard, hst, hGle]
          simp only [hFloop, ↓reduceIte]
          obtain ⟨hF0, hF1, hF2, hFk⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg F hFloop hdrop
          obtain ⟨hG0, hG1, hG2, hGk⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg G hGloop hGdrop
          refine ⟨by simp [hsim.params], .inl ⟨rfl, rfl⟩, ?_⟩
          intro a b B hrel hFB
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a', b', ha1, hb1, rfl, rfl, hLab⟩
          · rw [hF0] at hFB; cases hFB
            refine ⟨_, false, hG0, ⟨1, G.params.map .v⟩, rfl, ?_⟩
            intro TB _
            exact .inl ⟨by rw [hsim.params], .inr (.inl ⟨rfl, rfl⟩), rfl⟩
          · rw [hF1] at hFB; cases hFB
            refine ⟨_, false, ?_, ⟨2, []⟩, ⟨3, ((List.range G.params.length).map (baseReg + ·)).map .v⟩,
              rfl, ?_, ?_⟩
            · rw [hG1, hsim.params]
            · intro TB _
              exact .inl ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩)), rfl⟩
            · intro TB _
              exact .inl ⟨by rw [hsim.params],
                .inr (.inr (.inr ⟨1, 1, Nat.le_refl _, Nat.le_refl _, rfl, rfl, hL11⟩)), rfl⟩
          · rw [hF2] at hFB; cases hFB
            refine ⟨_, true, ?_, rfl⟩
            rw [hG2, hsim.params]
          · rw [hFk a' ha1] at hFB
            cases hFa : F.blocks[a']? with
            | none => simp [hFa] at hFB
            | some B0 =>
              simp only [hFa, Option.map_some, Option.some.injEq] at hFB
              subst hFB
              obtain ⟨t', c, hGb, htsim⟩ := hsim.block hLab hFa
              refine ⟨Inline.relabelTerm shiftLoopTarget t', c, ?_, ?_⟩
              · rw [hGk b' hb1, hGb]
                rfl
              · change Lir.TermSim (instrumentFuncAtBase l e baseReg F)
                  (instrumentFuncAtBase l e baseReg G) (shiftLoopRel L) (a' + 2) (b' + 2)
                  (Inline.relabelTerm shiftLoopTarget B0.term) (Inline.relabelTerm shiftLoopTarget t')
                cases ht : B0.term with
                | jump ed =>
                  rw [ht] at htsim
                  obtain ⟨ed', rfl, hed⟩ := htsim
                  exact ⟨Inline.relabelEdge shiftLoopTarget ed', rfl,
                    edgeSim_shiftLoop hFloop hGloop hdrop hGdrop hL01 ha1 hb1 hed⟩
                | br cc w x y ed1 ed2 =>
                  rw [ht] at htsim
                  obtain ⟨t1, f1, rfl, he1, he2⟩ := htsim
                  exact ⟨Inline.relabelEdge shiftLoopTarget t1, Inline.relabelEdge shiftLoopTarget f1, rfl,
                    edgeSim_shiftLoop hFloop hGloop hdrop hGdrop hL01 ha1 hb1 he1,
                    edgeSim_shiftLoop hFloop hGloop hdrop hGdrop hL01 ha1 hb1 he2⟩
                | brOvf op r x y ed1 ed2 =>
                  rw [ht] at htsim
                  obtain ⟨ok1, ovf1, rfl, he1, he2⟩ := htsim
                  exact ⟨Inline.relabelEdge shiftLoopTarget ok1, Inline.relabelEdge shiftLoopTarget ovf1, rfl,
                    edgeSim_shiftLoop hFloop hGloop hdrop hGdrop hL01 ha1 hb1 he1,
                    edgeSim_shiftLoop hFloop hGloop hdrop hGdrop hL01 ha1 hb1 he2⟩
                | ret as => rw [ht] at htsim; subst htsim; rfl
                | tail g as => rw [ht] at htsim; subst htsim; rfl
                | fail err => rw [ht] at htsim; subst htsim; rfl
                | trap => rw [ht] at htsim; subst htsim; rfl

theorem instrumentAtBase_funcSim (l : Layout) (plan : List PtrEqEntry) (baseReg : Lir.VReg)
    (f : FunId) {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    (hsim : Lir.FuncSim F G L)
    (hFne : F.blocks.isEmpty = false) (hGne : G.blocks.isEmpty = false)
    (hloop : ∀ e, lookupEntry plan f = some e → e.hasSelfTail = true →
      isLoopEntry F = true ∧ isLoopEntry G = true ∧
      L 1 1 ∧ ∀ a b, L a b → (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1)) :
    Lir.FuncSim (instrumentAtBase l plan baseReg f F) (instrumentAtBase l plan baseReg f G)
      (instrumentAtRel plan f F L) := by
  unfold instrumentAtBase instrumentAtRel
  cases he : lookupEntry plan f with
  | none => exact hsim
  | some e => exact instrumentFuncAtBase_funcSim l e baseReg hsim hFne hGne (hloop e he)

/-- Pruning preserves `isLoopEntry` and fixes labels `0` and `1` in `Rt.Proof.Kept`. -/
theorem prune_isLoopEntry_and_kept {F : Lir.Func} {raw : List Lir.Block} {seen : Src.NatSet}
    (hF : F.blocks = raw.toArray) (hc : Rt.Lower.reachClosed raw seen = true)
    (h0 : seen.contains 0 = true) (hloop : isLoopEntry F = true) :
    isLoopEntry { F with blocks := (Rt.Lower.pruneWith seen raw).toArray } = true ∧
    Rt.Proof.Kept raw seen 1 1 ∧
    ∀ a b, Rt.Proof.Kept raw seen a b → (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1) := by
  obtain ⟨hF0, b1, hF1, hb1Len⟩ := isLoopEntry_spec hloop
  rw [hF, List.getElem?_toArray] at hF0 hF1
  cases raw with
  | nil => simp at hF0
  | cons r0 rest =>
    cases rest with
    | nil => simp at hF1
    | cons r1 tail =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hF0
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hF1
      subst r0 r1
      have h1 : seen.contains 1 = true := by
        unfold Rt.Lower.reachClosed at hc
        rw [List.all_eq_true] at hc
        have hmem0 : (({ term := .jump ⟨1, F.params.map .v⟩ } : Lir.Block), 0) ∈
            (({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail).zipIdx 0) := by
          simp [List.zipIdx_cons]
        have hstep := hc _ hmem0
        simp only [h0, Bool.not_true, Bool.false_or, List.all_eq_true] at hstep
        exact hstep 1 (by simp [Lir.Term.succs, Lir.Term.edges])
      have hkept : Rt.Proof.keptOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen =
          ({ term := .jump ⟨1, F.params.map .v⟩ }, 0) :: (b1, 1) ::
            ((tail.zipIdx 2).filter fun p => seen.contains p.2) := by
        simp [Rt.Proof.keptOf, List.zipIdx_cons, h0, h1]
      have hK00 : Rt.Proof.Kept ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen 0 0 :=
        ⟨_, by rw [hkept]; rfl⟩
      have hK11 : Rt.Proof.Kept ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen 1 1 :=
        ⟨_, by rw [hkept]; rfl⟩
      have h01 : ∀ a b, Rt.Proof.Kept ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen a b →
          (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1) := by
        intro a b hKab
        have hle0 := Rt.Proof.kept_le_iff hK00 hKab
        have hge0 := Rt.Proof.kept_le_iff hKab hK00
        have hle1 := Rt.Proof.kept_le_iff hK11 hKab
        have hge1 := Rt.Proof.kept_le_iff hKab hK11
        constructor
        · constructor
          · intro h; subst h; exact Nat.le_zero.mp (hle0.mpr (Nat.le_refl 0))
          · intro h; subst h; exact Nat.le_zero.mp (hle0.mp (Nat.le_refl 0))
        · constructor
          · intro h; subst h
            exact Nat.le_antisymm (hle1.mpr (Nat.le_refl 1)) (hge1.mpr (Nat.le_refl 1))
          · intro h; subst h
            exact Nat.le_antisymm (hle1.mp (Nat.le_refl 1)) (hge1.mp (Nat.le_refl 1))
      have hrank1 : (Rt.Proof.rankOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen).get? 1 = some 1 :=
        Rt.Proof.rank_get hK11
      have hpr0 : (Rt.Lower.pruneWith seen ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail))[0]? =
          some { term := .jump ⟨1, F.params.map .v⟩ } := by
        unfold Rt.Lower.pruneWith
        dsimp only
        change ((Rt.Proof.keptOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen).map fun (p : Lir.Block × Nat) =>
          { p.1 with term := p.1.term.setEdges (p.1.term.edges.map fun (e : Lir.Edge) =>
            { e with target := (Rt.Proof.rankOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen).getD e.target 0 }) })[0]? = _
        rw [List.getElem?_map, hkept]
        simp [Lir.Term.edges, Lir.Term.setEdges, Src.NatMap.getD, hrank1]
      have hpr1 : ∃ b1',
          (Rt.Lower.pruneWith seen ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail))[1]? = some b1' ∧
          b1'.params = b1.params := by
        unfold Rt.Lower.pruneWith
        dsimp only
        change ∃ b1', ((Rt.Proof.keptOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen).map fun (p : Lir.Block × Nat) =>
          { p.1 with term := p.1.term.setEdges (p.1.term.edges.map fun (e : Lir.Edge) =>
            { e with target := (Rt.Proof.rankOf ({ term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail) seen).getD e.target 0 }) })[1]? = some b1' ∧ _
        rw [List.getElem?_map, hkept]
        exact ⟨_, rfl, rfl⟩
      obtain ⟨b1', hpr1', hb1'p⟩ := hpr1
      refine ⟨isLoopEntry_of (b1 := b1') (by simpa using hpr0) (by simpa using hpr1') (by simpa [hb1'p] using hb1Len),
        hK11, h01⟩

/-- Critical-edge splitting preserves `isLoopEntry` and fixes labels `0` and `1` in `Lir.splitRel`. -/
theorem split_isLoopEntry_and_rel {F : Lir.Func} (hloop : isLoopEntry F = true) :
    isLoopEntry F.splitCriticalEdges = true ∧
    Lir.splitRel F 1 1 ∧
    ∀ a b, Lir.splitRel F a b → (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1) := by
  obtain ⟨hF0, b1, hF1, hb1Len⟩ := isLoopEntry_spec hloop
  have hlt1 : 1 < F.blocks.size := (Array.getElem?_eq_some_iff.mp hF1).1
  have hlt0 : 0 < F.blocks.size := by omega
  have hcrit0 : ∀ e, Lir.critOf F { term := .jump ⟨1, F.params.map .v⟩ } e = false := by
    intro e; simp [Lir.critOf, Lir.Term.edges]
  have hsp0 : Lir.splitsOf (Lir.critOf F) { term := .jump ⟨1, F.params.map .v⟩ } = 0 := by
    simp [Lir.splitsOf, Lir.Term.edges, hcrit0]
  have hblCons : ∃ tail, F.blocks.toList = { term := .jump ⟨1, F.params.map .v⟩ } :: b1 :: tail := by
    cases hbl : F.blocks.toList with
    | nil =>
      have : F.blocks[0]? = none := by rw [← Array.getElem?_toList, hbl]; rfl
      rw [this] at hF0; cases hF0
    | cons x rest =>
      cases rest with
      | nil =>
        have : F.blocks[1]? = none := by rw [← Array.getElem?_toList, hbl]; rfl
        rw [this] at hF1; cases hF1
      | cons y tail =>
        rw [← Array.getElem?_toList, hbl] at hF0 hF1
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hF0
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hF1
        subst hF0 hF1
        exact ⟨tail, rfl⟩
  obtain ⟨tail, hbl⟩ := hblCons
  let ss := F.blocks.toList.map (Lir.splitsOf (Lir.critOf F))
  have hssHead : ss = 0 :: Lir.splitsOf (Lir.critOf F) b1 :: tail.map (Lir.splitsOf (Lir.critOf F)) := by
    simp [ss, hbl, hsp0]
  have hnl0 : Lir.newLabel ss 0 = 0 := by simp [Lir.newLabel]
  have hnl1 : Lir.newLabel ss 1 = 1 := by simp [Lir.newLabel, hssHead]
  have hnl01 : ∀ a, (Lir.newLabel ss a = 0 ↔ a = 0) ∧ (Lir.newLabel ss a = 1 ↔ a = 1) := by
    intro a
    constructor
    · constructor
      · intro h; have := (Lir.newLabel_le_iff ss (i := a) (j := 0)).mp (by rw [h, hnl0]; exact Nat.le_refl _); omega
      · intro h; subst h; exact hnl0
    · constructor
      · intro h
        have hle := (Lir.newLabel_le_iff ss (i := a) (j := 1)).mp (by rw [h, hnl1]; exact Nat.le_refl _)
        have hge := (Lir.newLabel_le_iff ss (i := 1) (j := a)).mp (by rw [h, hnl1]; exact Nat.le_refl _)
        omega
      · intro h; subst h; exact hnl1
  unfold Lir.Func.splitCriticalEdges Lir.splitRel
  dsimp only
  split
  · rename_i hall
    have hall' : ((F.blocks.toList.map (Lir.splitsOf (Lir.critOf F))).all fun x => x == 0) = true := hall
    rw [ite_eq_left hall']
    exact ⟨hloop, rfl, fun a b h => by subst h; exact ⟨Iff.rfl, Iff.rfl⟩⟩
  · rename_i hall
    have hall' : ¬ ((F.blocks.toList.map (Lir.splitsOf (Lir.critOf F))).all fun x => x == 0) = true := hall
    rw [ite_eq_right hall']
    have hM11 : Lir.Moved F (Lir.critOf F) 1 1 := ⟨hlt1, hnl1.symm⟩
    have hM01 : ∀ a b, Lir.Moved F (Lir.critOf F) a b → (a = 0 ↔ b = 0) ∧ (a = 1 ↔ b = 1) := by
      intro a b ⟨_, hEq⟩
      rw [hEq]
      exact ⟨(hnl01 a).1.symm, (hnl01 a).2.symm⟩
    let rel : Lir.Label → Lir.Label := fun l =>
      if l < F.blocks.toList.length then (Lir.Func.newLabels ss 0 0)[l]?.getD l else l + ss.sum
    have hrel1 : rel 1 = 1 := by
      simp only [rel, Array.length_toList, hlt1, ↓reduceIte]
      rw [Lir.newLabels_get ss 0 0 1 (by simp [ss, hlt1])]
      simp [hssHead]
    have hblLen : 1 < F.blocks.toList.length := by simpa using hlt1
    have hblLen0 : 0 < F.blocks.toList.length := by omega
    obtain ⟨hem0, _⟩ := Lir.emit_spec F.blocks.toList (Lir.critOf F) rel F.blocks.toList 0 0 0 hblLen0
    obtain ⟨hem1, _⟩ := Lir.emit_spec F.blocks.toList (Lir.critOf F) rel F.blocks.toList 0 0 1 hblLen
    have hfb0 : F.blocks.toList[0] = { term := .jump ⟨1, F.params.map .v⟩ } := by
      have := List.getElem?_eq_getElem hblLen0
      rw [Array.getElem?_toList, hF0] at this; exact Option.some.inj this.symm
    have hfb1 : F.blocks.toList[1] = b1 := by
      have := List.getElem?_eq_getElem hblLen
      rw [Array.getElem?_toList, hF1] at this; exact Option.some.inj this.symm
    have he0 : (Lir.Func.splitCriticalEdges.emit F.blocks.toList (Lir.critOf F) rel F.blocks.toList
        (Lir.Func.newLabels ss 0 0))[0]? = some { term := .jump ⟨1, F.params.map .v⟩ } := by
      simpa [ss, hfb0, Lir.Term.edges, Lir.Func.splitEdges, hcrit0, Lir.Term.setEdges, hrel1] using hem0
    have he1 : ∃ b1',
        (Lir.Func.splitCriticalEdges.emit F.blocks.toList (Lir.critOf F) rel F.blocks.toList
          (Lir.Func.newLabels ss 0 0))[1]? = some b1' ∧ b1'.params = b1.params := by
      have hidx : 1 + (ss.take 1).sum = 1 := by simp [hssHead]
      rw [show (1 : Nat) = 1 + (ss.take 1).sum from hidx.symm]
      refine ⟨_, hem1, ?_⟩
      simp [hfb1]
    obtain ⟨b1', he1', hb1'p⟩ := he1
    have hisLoop : isLoopEntry { F with
        blocks := (Lir.Func.splitCriticalEdges.emit F.blocks.toList (Lir.critOf F) rel F.blocks.toList
          (Lir.Func.newLabels ss 0 0)).toArray } = true :=
      isLoopEntry_of (b1 := b1') (by simpa using he0) (by simpa using he1') (by simpa [hb1'p] using hb1Len)
    exact ⟨hisLoop, hM11, hM01⟩

/-! ## Section 3: Live Heap & Word Injectivity (`fir_eq_of_word_eq`) -/

/-- Live heap address injectivity under `UnifiedAllocatorReady` (both `nc = false` and `nc = true`). -/
theorem unified_live_loc_inj {nc : Bool} {H : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {l₁ l₂ r₁ r₂ : Nat} {m₁ m₂ : OMode} {b₁ b₂ : Body} {w : Lir.Word}
    (hc₁ : H.cell? l₁ = some (.live r₁ m₁ b₁))
    (hc₂ : H.cell? l₂ = some (.live r₂ m₂ b₂))
    (ha₁ : addresses l₁ = some w) (ha₂ : addresses l₂ = some w) :
    l₁ = l₂ := by
  obtain ⟨rfl, s₁, hs₁, hk₁⟩ := ready.idle.placed l₁ r₁ m₁ b₁ hc₁
  obtain ⟨_, _, _, ha₁', _⟩ := ready.idle.slot_live s₁ hs₁ l₁ hk₁
  obtain ⟨rfl, s₂, hs₂, hk₂⟩ := ready.idle.placed l₂ r₂ m₂ b₂ hc₂
  obtain ⟨_, _, _, ha₂', _⟩ := ready.idle.slot_live s₂ hs₂ l₂ hk₂
  have haddrEq : s₁.address = s₂.address := by
    have e1 : w = s₁.address := Option.some.inj (ha₁.symm.trans ha₁')
    have e2 : w = s₂.address := Option.some.inj (ha₂.symm.trans ha₂')
    exact e1.symm.trans e2
  have hsEq := ready.idle.slot_unique_by_address hs₁ hs₂ haddrEq
  subst hsEq
  rw [hk₁] at hk₂
  cases hk₂
  rfl

/-- Every live cell address under `UnifiedAllocatorReady` is even (8-byte aligned). -/
theorem unified_live_address_even {nc : Bool} {H : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {l r : Nat} {m : OMode} {b : Body} {w : Lir.Word}
    (hc : H.cell? l = some (.live r m b)) (ha : addresses l = some w) :
    w.toNat % 2 = 0 := by
  obtain ⟨_, s, hs, hk⟩ := ready.idle.placed l r m b hc
  obtain ⟨_, _, _, ha', _⟩ := ready.idle.slot_live s hs l hk
  have e : w = s.address := Option.some.inj (ha.symm.trans ha')
  subst e
  have halign := (ready.idle.slot_valid s hs).2.2.1
  omega

/-- `Rt.ctor0Word` is injective on valid constructor tags (`≤ Rt.maxTag`). -/
theorem ctor0Word_inj {t₁ t₂ : Nat} (h₁ : t₁ ≤ Rt.maxTag) (h₂ : t₂ ≤ Rt.maxTag)
    (heq : Rt.ctor0Word t₁ = Rt.ctor0Word t₂) : t₁ = t₂ := by
  have hlt1 : t₁ < Rt.natLimit := by unfold Rt.maxTag Rt.natLimit at *; omega
  have hlt2 : t₂ < Rt.natLimit := by unfold Rt.maxTag Rt.natLimit at *; omega
  have hn := congrArg UInt64.toNat heq
  rw [Rt.ctor0Word_toNat hlt1, Rt.ctor0Word_toNat hlt2] at hn
  omega

private theorem valsOk_length_eq {cert : ShapeCert} :
    ∀ {σs : List Shape} {vs : List Fir.Val}, ValsOk cert arrEnc σs vs → vs.length = σs.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [valsOk_length_eq rest]

/-- **Core x86-64 Word-Equality Injectivity Theorem**: on a `dataWordInj`-certified heap-ADT
shape `.data d`, equal machine words `w_a = w_b` under `UnifiedAllocatorReady` force literal
equality `lv₁ = lv₂` (hence `FirValKeyEq lv₁ lv₂`). -/
theorem fir_eq_of_word_eq {nc : Bool} {F : Fir.Program} {cert : ShapeCert} {d : Nat}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {rv₁ rv₂ : RVal} {lv₁ lv₂ : Fir.Val} {w : Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hinj : dataWordInj F cert d = true)
    (hden₁ : Own.Proof.Den H rv₁ lv₁) (hden₂ : Own.Proof.Den H rv₂ lv₂)
    (hval₁ : ValOk cert arrEnc (.data d) lv₁) (hval₂ : ValOk cert arrEnc (.data d) lv₂)
    (hctor₁ : ∀ c, rv₁ = .ctor0 c → c.key ≠ .arr → F.ctorInfo? c.key = some c ∧ c.tag ≤ Rt.maxTag)
    (hctor₂ : ∀ c, rv₂ = .ctor0 c → c.key ≠ .arr → F.ctorInfo? c.key = some c ∧ c.tag ≤ Rt.maxTag)
    (hw₁ : valueWord addresses rv₁ = some w) (hw₂ : valueWord addresses rv₂ = some w) :
    lv₁ = lv₂ := by
  obtain ⟨D, hD, hnoRes, hnullInj⟩ := dataWordInj_spec hinj
  cases hval₁ with | data hD1 hc1 hfs1 =>
  cases hval₂ with | data hD2 hc2 hfs2 =>
  rw [hD, Option.some.injEq] at hD1 hD2
  subst hD1 hD2
  cases rv₁ with
  | lit _ => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₁
  | erased => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₁
  | loc l₁ =>
    obtain ⟨r₁, m₁, b₁, hcell₁, _⟩ := Own.Proof.den_locN hden₁
    simp only [valueWord] at hw₁
    have heven := unified_live_address_even ready hcell₁ hw₁
    cases rv₂ with
    | lit _ => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₂
    | erased => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₂
    | ctor0 c₂ =>
      simp only [valueWord] at hw₂
      split at hw₂
      · simp only [Option.some.injEq] at hw₂; subst hw₂
        have hodd := Rt.Proof.ctor0Word_odd c₂.tag
        omega
      · cases hw₂
    | loc l₂ =>
      obtain ⟨r₂, m₂, b₂, hcell₂, _⟩ := Own.Proof.den_locN hden₂
      simp only [valueWord] at hw₂
      have hlEq := unified_live_loc_inj ready hcell₁ hcell₂ hw₁ hw₂
      subst hlEq
      exact Option.some.inj (hden₁.symm.trans hden₂)
  | ctor0 c₁ =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
      Fir.Val.ctor.injEq] at hden₁
    obtain ⟨rfl, rfl⟩ := hden₁
    have hfl1 : _ = [] := List.eq_nil_of_length_eq_zero (valsOk_length_eq hfs1).symm
    rw [hfl1] at hc1
    simp only [valueWord] at hw₁
    split at hw₁
    · simp only [Option.some.injEq] at hw₁
      have hodd := Rt.Proof.ctor0Word_odd c₁.tag
      cases rv₂ with
      | lit _ => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₂
      | erased => simp [Own.Proof.Den, Own.Heap.value?, Own.toFir] at hden₂
      | loc l₂ =>
        obtain ⟨r₂, m₂, b₂, hcell₂, _⟩ := Own.Proof.den_locN hden₂
        simp only [valueWord] at hw₂
        have heven := unified_live_address_even ready hcell₂ hw₂
        rw [← hw₁] at heven; omega
      | ctor0 c₂ =>
        simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq,
          Fir.Val.ctor.injEq] at hden₂
        obtain ⟨rfl, rfl⟩ := hden₂
        have hfl2 : _ = [] := List.eq_nil_of_length_eq_zero (valsOk_length_eq hfs2).symm
        rw [hfl2] at hc2
        simp only [valueWord] at hw₂
        split at hw₂
        · simp only [Option.some.injEq] at hw₂
          have hne1 := (hnoRes _ hc1).1
          have hne2 := (hnoRes _ hc2).1
          obtain ⟨hci1, ht1⟩ := hctor₁ c₁ rfl hne1
          obtain ⟨hci2, ht2⟩ := hctor₂ c₂ rfl hne2
          have htagEq : c₁.tag = c₂.tag := ctor0Word_inj ht1 ht2 (hw₁.trans hw₂.symm)
          obtain ⟨t₁, t₂, hnt1, hnt2, htagInj⟩ := hnullInj c₁.key c₂.key hc1 hc2
          obtain ⟨_, _, _, ci1', hci1', _, _, _, ht1', _⟩ := ctorNullaryTag?_spec hnt1
          obtain ⟨_, _, _, ci2', hci2', _, _, _, ht2', _⟩ := ctorNullaryTag?_spec hnt2
          rw [hci1, Option.some.injEq] at hci1'; subst hci1'
          rw [hci2, Option.some.injEq] at hci2'; subst hci2'
          have hkeyEq : c₁.key = c₂.key := htagInj (ht1'.symm.trans (htagEq.trans ht2'))
          rw [hkeyEq, hci2, Option.some.injEq] at hci1
          subst hci1
          rfl
        · cases hw₂
    · cases hw₁

/-- Any non-`.loc` `RVal` encoded by `valueWord` produces an odd machine word. -/
theorem valueWord_nonLoc_odd {addresses : AddressMap} {rv : RVal} {w : Lir.Word}
    (hnonLoc : ∀ l, rv ≠ .loc l) (hw : valueWord addresses rv = some w) :
    w.toNat % 2 = 1 := by
  cases rv with
  | loc l => exact absurd rfl (hnonLoc l)
  | lit l =>
    cases l with
    | nat n =>
      simp only [valueWord] at hw
      exact Rt.Proof.natWord_odd hw
    | str _ => simp [valueWord] at hw
  | ctor0 c =>
    simp only [valueWord] at hw
    split at hw
    · simp only [Option.some.injEq] at hw; subst hw
      exact Rt.Proof.ctor0Word_odd c.tag
    · cases hw
  | erased =>
    simp only [valueWord, Option.some.injEq] at hw; subst hw; decide

private theorem bindAll_get?_of_nodup :
    ∀ {ρ : Fir.Env} {ps : List Var} {vs : List Fir.Val},
      ps.Nodup → ps.length = vs.length →
      ∀ {i : Nat} {p : Var} {v : Fir.Val},
        ps[i]? = some p → vs[i]? = some v → (Fir.bindAll ρ ps vs).get? p = some v
  | _, [], [], _, _, _, _, _, hp, _ => by simp at hp
  | _, _ :: _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | _, [], _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen
  | ρ, p0 :: ps, v0 :: vs, hnd, hlen, i, p, v, hp, hv => by
    simp only [Fir.bindAll]
    obtain ⟨hnm, hndRest⟩ := List.nodup_cons.mp hnd
    have hlenRest : ps.length = vs.length := by simpa using hlen
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
      subst hp hv
      have hpres : ∀ {r : Fir.Env} {xs : List Var} {ys : List Fir.Val},
          p0 ∉ xs → (Fir.bindAll r xs ys).get? p0 = r.get? p0 := by
        intro r xs
        induction xs generalizing r with
        | nil => intro ys _; cases ys <;> rfl
        | cons x xs' ihx =>
          intro ys hnm'
          cases ys with
          | nil => rfl
          | cons y ys' =>
            simp only [Fir.bindAll]
            have hne : x ≠ p0 := fun h => hnm' (by rw [h]; exact List.mem_cons_self)
            rw [ihx (fun h => hnm' (List.mem_cons_of_mem _ h))]
            rw [Src.NatMap.get?_insert]
            simp [hne.symm]
      rw [hpres hnm]
      exact Src.NatMap.get?_insert_self _ _ _
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hp hv
      exact bindAll_get?_of_nodup hndRest hlenRest hp hv

private theorem evalAlts_none_stuck {F : Fir.Program} {clock : Nat} {ρ : Fir.Env}
    {J : List Fir.JEntry} {alts : List Fir.Alt} {k : CtorKey}
    (h : findAlt alts none k = none) :
    Fir.evalAlts F clock ρ J k alts none = .stuck := by
  induction alts with
  | nil => simp [Fir.evalAlts]
  | cons a rest ih =>
    rcases a with ⟨k', b⟩
    simp only [findAlt] at h
    simp only [Fir.evalAlts]
    by_cases hk : k' = k
    · simp [hk] at h
    · simp only [hk, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

private theorem findAlt_none_mem {alts : List Fir.Alt} {k : CtorKey} {arm : Code}
    (h : findAlt alts none k = some arm) :
    ∃ a ∈ alts, a.key = k ∧ a.body = arm := by
  induction alts with
  | nil => simp [findAlt] at h
  | cons a rest ih =>
    rcases a with ⟨k', b⟩
    simp only [findAlt] at h
    by_cases hk : k' = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      exact ⟨⟨k', b⟩, List.mem_cons_self, hk, h⟩
    · simp only [beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨a', hm, hk', hb'⟩ := ih h
      exact ⟨a', List.mem_cons_of_mem _ hm, hk', hb'⟩

private theorem evalAlts_some_eq {F : Fir.Program} {clock : Nat} {ρ : Fir.Env}
    {J : List Fir.JEntry} {alts : List Fir.Alt} {d : Option Code} {k : CtorKey} {arm : Code}
    (h : findAlt alts d k = some arm) :
    Fir.evalAlts F clock ρ J k alts d = Fir.eval F clock ρ J arm := by
  induction alts with
  | nil => simp only [findAlt] at h; rw [h]; simp [Fir.evalAlts]
  | cons a rest ih =>
    rcases a with ⟨k', b⟩
    simp only [findAlt] at h
    simp only [Fir.evalAlts]
    by_cases hk : k' = k
    · simp only [hk, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      rw [h]
    · simp only [hk, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

private theorem nonLoc_asCtor_validNonNat {nc : Bool} {F : Fir.Program} {H : Heap nc}
    {rv : RVal} {lv : Fir.Val} {k : CtorKey} {fs : List Fir.Val}
    (hnonLoc : ∀ l, rv ≠ .loc l)
    (hden : Own.Proof.Den H rv lv)
    (hctor : ∀ c, rv = .ctor0 c → c.key ≠ .arr →
      F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag)
    (hasc : lv.asCtor F.known = some (k, fs))
    (hvalid : ctorKeyValidNonNat F k = true) :
    ∃ c, rv = .ctor0 c ∧ lv = .ctor c [] ∧ c.key = k ∧ fs = [] ∧
      F.ctorInfo? k = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag := by
  simp only [ctorKeyValidNonNat, Bool.and_eq_true, bne_iff_ne] at hvalid
  obtain ⟨⟨⟨hneArr, hnzNe⟩, hnsNe⟩, _⟩ := hvalid
  cases rv with
  | loc l => exact absurd rfl (hnonLoc l)
  | erased =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden
    subst hden; simp [Fir.Val.asCtor] at hasc
  | lit l =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden
    subst hden
    cases l with
    | str _ => simp [Fir.Val.asCtor] at hasc
    | nat n =>
      cases n with
      | zero =>
        simp only [Fir.Val.asCtor] at hasc
        cases hnz : F.known.natZero with
        | none => simp [hnz] at hasc
        | some kz =>
          simp only [hnz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasc
          exact absurd (hasc.1 ▸ hnz) hnzNe
      | succ m =>
        simp only [Fir.Val.asCtor] at hasc
        cases hns : F.known.natSucc with
        | none => simp [hns] at hasc
        | some ks =>
          simp only [hns, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hasc
          exact absurd (hasc.1 ▸ hns) hnsNe
  | ctor0 c =>
    simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden
    subst hden
    simp only [Fir.Val.asCtor, Option.some.injEq, Prod.mk.injEq] at hasc
    obtain ⟨rfl, rfl⟩ := hasc
    obtain ⟨hci, hfl, htag⟩ := hctor c rfl hneArr
    exact ⟨c, rfl, rfl, rfl, rfl, hci, hfl, htag⟩

/-- Recover parameter-list `Nodup` from `checkReflEqProgramCtorBounded`. -/
theorem checkReflEqProgramCtorBounded_paramsNodup {F : Fir.Program} {cert : ShapeCert}
    {cands : List PtrEqCand} {cand : PtrEqCand} {fd : Fir.Fun}
    (hcheck : checkReflEqProgramCtorBounded F cert cands = true)
    (hmem : cand ∈ cands) (hfun : F.fun? cand.fid = some fd) :
    (fd.params.map Prod.fst).Nodup := by
  unfold checkReflEqProgramCtorBounded checkReflFunCtorBounded at hcheck
  have hall := List.all_eq_true.mp hcheck cand hmem
  cases hcf : checkReflFunAux false F cert cands cand with
  | none => simp [hcf] at hall
  | some _ =>
    unfold checkReflFunAux at hcf
    simp only [hfun] at hcf
    split at hcf
    · rename_i hhdr
      simp only [Bool.and_eq_true] at hhdr
      exact nodupNat_iff.mp hhdr.1.1.2
    · cases hcf

/-- **Shape-Independent Entry Word-Equality Soundness Theorem (`entryCaseWordInj`)**:
when `entryCaseWordInj F fd pa pb = true`, equal machine words `w_a = w_b` under
`UnifiedAllocatorReady` force either literal equality `lv₁ = lv₂` or `Fir.evalCall` getting
immediately `.stuck` (on any non-zero clock `clock + 1`). -/
theorem fir_eq_or_stuck_of_entryCaseWordInj {nc : Bool} {F : Fir.Program} {fid prefixLen clock : Nat}
    {fd : Fir.Fun} {pa pb : Var}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {logical : List Fir.Val} {rv₁ rv₂ : RVal} {lv₁ lv₂ : Fir.Val} {w : Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hfun : F.fun? fid = some fd)
    (hlen : fd.params.length = prefixLen + 2)
    (hdrop : (fd.params.map Prod.fst).drop prefixLen = [pa, pb])
    (hnodup : (fd.params.map Prod.fst).Nodup)
    (hentry : entryCaseWordInj F fd pa pb = true)
    (hlogLen : logical.length = fd.params.length)
    (hlva : logical[prefixLen]? = some lv₁)
    (hlvb : logical[prefixLen + 1]? = some lv₂)
    (hden₁ : Own.Proof.Den H rv₁ lv₁) (hden₂ : Own.Proof.Den H rv₂ lv₂)
    (hctor₁ : ∀ c, rv₁ = .ctor0 c → c.key ≠ .arr →
      F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag)
    (hctor₂ : ∀ c, rv₂ = .ctor0 c → c.key ≠ .arr →
      F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag)
    (hw₁ : valueWord addresses rv₁ = some w) (hw₂ : valueWord addresses rv₂ = some w) :
    lv₁ = lv₂ ∨ Fir.evalCall F (clock + 1) fid logical = .stuck := by
  by_cases hloc1 : ∃ l₁, rv₁ = .loc l₁
  · obtain ⟨l₁, rfl⟩ := hloc1
    obtain ⟨r₁, m₁, b₁, hcell₁, _⟩ := Own.Proof.den_locN hden₁
    simp only [valueWord] at hw₁
    have heven := unified_live_address_even ready hcell₁ hw₁
    by_cases hloc2 : ∃ l₂, rv₂ = .loc l₂
    · obtain ⟨l₂, rfl⟩ := hloc2
      obtain ⟨r₂, m₂, b₂, hcell₂, _⟩ := Own.Proof.den_locN hden₂
      simp only [valueWord] at hw₂
      have hlEq := unified_live_loc_inj ready hcell₁ hcell₂ hw₁ hw₂
      subst hlEq
      exact .inl (Option.some.inj (hden₁.symm.trans hden₂))
    · have hodd := valueWord_nonLoc_odd (fun l h => hloc2 ⟨l, h⟩) hw₂
      omega
  · have hnon1 : ∀ l, rv₁ ≠ .loc l := fun l h => hloc1 ⟨l, h⟩
    have hodd1 := valueWord_nonLoc_odd hnon1 hw₁
    by_cases hloc2 : ∃ l₂, rv₂ = .loc l₂
    · obtain ⟨l₂, rfl⟩ := hloc2
      obtain ⟨r₂, m₂, b₂, hcell₂, _⟩ := Own.Proof.den_locN hden₂
      simp only [valueWord] at hw₂
      have heven := unified_live_address_even ready hcell₂ hw₂
      omega
    · have hnon2 : ∀ l, rv₂ ≠ .loc l := fun l h => hloc2 ⟨l, h⟩
      let pvars := fd.params.map Prod.fst
      let ρ0 : Fir.Env := Fir.bindAll .leaf pvars logical
      have hpvarsLen : pvars.length = prefixLen + 2 := by simp [pvars, hlen]
      have hlenPL : pvars.length = logical.length := by rw [hpvarsLen, hlogLen, hlen]
      have hpaIdx : pvars[prefixLen]? = some pa := by
        have h := @List.getElem?_drop Var pvars prefixLen 0
        rw [Nat.add_zero, hdrop] at h; exact h.symm
      have hpbIdx : pvars[prefixLen + 1]? = some pb := by
        have h := @List.getElem?_drop Var pvars prefixLen 1
        rw [hdrop] at h; exact h.symm
      have hga : ρ0.get? pa = some lv₁ := bindAll_get?_of_nodup hnodup hlenPL hpaIdx hlva
      have hgb : ρ0.get? pb = some lv₂ := bindAll_get?_of_nodup hnodup hlenPL hpbIdx hlvb
      have hevalCallEq : Fir.evalCall F (clock + 1) fid logical = Fir.eval F clock ρ0 [] fd.body := by
        rw [Fir.evalCall_of F (clock + 1) hfun]
        simp only [Fir.callFun, hlogLen, ↓reduceIte, Sem.later]
        rfl
      unfold entryCaseWordInj at hentry
      cases hbody : fd.body with
      | jmp _ _ | ret _ | tcall _ _ | trap | jp _ _ _ _ _ => simp [hbody] at hentry
      | bind z rhs k =>
        cases rhs with
        | arg _ | ctor _ _ | prim _ _ | call _ _ => simp [hbody] at hentry
        | proj x ck i =>
          simp only [hbody, Bool.and_eq_true, beq_iff_eq] at hentry
          obtain ⟨⟨rfl, hvalid⟩, hnotFl⟩ := hentry
          cases hci : F.ctorInfo? ck with
          | none => simp [hci] at hnotFl
          | some ci =>
            simp only [hci, Bool.not_eq_true'] at hnotFl
            right
            rw [hevalCallEq, hbody, Fir.eval_bind_proj, Fir.evalRhs_proj, hga]
            simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.projVal]
            cases has1 : lv₁.asCtor F.known with
            | none => rfl
            | some p1 =>
              rcases p1 with ⟨ck', fs₁⟩
              by_cases hckEq : ck' = ck
              · subst hckEq
                obtain ⟨c₁, _, _, _, _, hci₁, hfl₁, _⟩ :=
                  nonLoc_asCtor_validNonNat hnon1 hden₁ hctor₁ has1 hvalid
                rw [hci, Option.some.injEq] at hci₁; subst hci₁
                rw [hnotFl] at hfl₁; cases hfl₁
              · simp [hckEq, Sem.Result.bind]
      | case x alts d =>
        cases d with
        | some _ => simp [hbody] at hentry
        | none =>
          simp only [hbody] at hentry
          split at hentry
          · cases hentry
          · rename_i hneEmpty
            simp only [Bool.or_eq_true, bne_iff_ne, not_or] at hneEmpty
            have hxEq : x = pa := Classical.byContradiction hneEmpty.1
            subst hxEq
            simp only [Bool.and_eq_true] at hentry
            obtain ⟨⟨⟨hallValid, _⟩, _⟩, hnullArms⟩ := hentry
            let ks := alts.map (·.key)
            let nullKs := ks.filter fun k =>
              match F.ctorInfo? k with | some ci => ci.fieldless | none => false
            cases has1 : lv₁.asCtor F.known with
            | none =>
              right
              rw [hevalCallEq, hbody, Fir.eval_case, hga]
              simp [Sem.Result.ofOption, has1]
            | some p1 =>
              rcases p1 with ⟨k₁, fs₁⟩
              cases hfa1 : findAlt alts none k₁ with
              | none =>
                right
                rw [hevalCallEq, hbody, Fir.eval_case, hga]
                simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                exact evalAlts_none_stuck hfa1
              | some arm₁ =>
                obtain ⟨alt₁, halt₁Mem, hk₁Eq, harm₁Eq⟩ := findAlt_none_mem hfa1
                have hk₁Ks : k₁ ∈ ks := hk₁Eq ▸ List.mem_map_of_mem halt₁Mem
                have hvalid₁ : ctorKeyValidNonNat F k₁ = true := List.all_eq_true.mp hallValid k₁ hk₁Ks
                obtain ⟨c₁, hrv₁Eq, hlv₁Eq, hc₁Key, _, hci₁, hfl₁, htag₁⟩ :=
                  nonLoc_asCtor_validNonNat hnon1 hden₁ hctor₁ has1 hvalid₁
                have hk₁Null : k₁ ∈ nullKs := by
                  refine List.mem_filter.mpr ⟨hk₁Ks, ?_⟩
                  simp [hci₁, hfl₁]
                have harmOk := List.all_eq_true.mp hnullArms alt₁ halt₁Mem
                simp only [hk₁Eq, hci₁, hfl₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  harm₁Eq] at harmOk
                cases harm₁ : arm₁ with
                | jmp _ _ | ret _ | tcall _ _ | trap | jp _ _ _ _ _ | bind _ _ _ =>
                  simp [harm₁] at harmOk
                | case y alts2 d2 =>
                  cases d2 with
                  | some _ => simp [harm₁] at harmOk
                  | none =>
                    simp only [harm₁, Bool.and_eq_true, beq_iff_eq] at harmOk
                    obtain ⟨⟨rfl, _⟩, hallValid2, hnullInjBoth⟩ := harmOk
                    let ks2 := alts2.map (·.key)
                    let nullKs2 := ks2.filter fun k =>
                      match F.ctorInfo? k with | some ci2 => ci2.fieldless | none => false
                    cases has2 : lv₂.asCtor F.known with
                    | none =>
                      right
                      rw [hevalCallEq, hbody, Fir.eval_case, hga]
                      simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                      rw [evalAlts_some_eq hfa1, harm₁, Fir.eval_case, hgb]
                      simp [Sem.Result.ofOption, has2]
                    | some p2 =>
                      rcases p2 with ⟨k₂, fs₂⟩
                      cases hfa2 : findAlt alts2 none k₂ with
                      | none =>
                        right
                        rw [hevalCallEq, hbody, Fir.eval_case, hga]
                        simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has1]
                        rw [evalAlts_some_eq hfa1, harm₁, Fir.eval_case, hgb]
                        simp only [Sem.Result.ofOption, Sem.Result.bind_ok, has2]
                        exact evalAlts_none_stuck hfa2
                      | some arm₂ =>
                        obtain ⟨alt₂, halt₂Mem, hk₂Eq, _⟩ := findAlt_none_mem hfa2
                        have hk₂Ks2 : k₂ ∈ ks2 := hk₂Eq ▸ List.mem_map_of_mem halt₂Mem
                        have hvalid₂ : ctorKeyValidNonNat F k₂ = true :=
                          List.all_eq_true.mp hallValid2 k₂ hk₂Ks2
                        obtain ⟨c₂, hrv₂Eq, hlv₂Eq, hc₂Key, _, hci₂, hfl₂, htag₂⟩ :=
                          nonLoc_asCtor_validNonNat hnon2 hden₂ hctor₂ has2 hvalid₂
                        have hk₂Null2 : k₂ ∈ nullKs2 := by
                          refine List.mem_filter.mpr ⟨hk₂Ks2, ?_⟩
                          simp [hci₂, hfl₂]
                        subst hrv₁Eq hrv₂Eq
                        simp only [valueWord] at hw₁ hw₂
                        split at hw₁
                        · simp only [Option.some.injEq] at hw₁
                          split at hw₂
                          · simp only [Option.some.injEq] at hw₂
                            have htagEq : c₁.tag = c₂.tag := ctor0Word_inj htag₁ htag₂ (hw₁.trans hw₂.symm)
                            obtain ⟨t₁, t₂, hnt₁, hnt₂, htagInj⟩ :=
                              nullaryTagsInjective_spec hnullInjBoth
                                (List.mem_append_left nullKs2 hk₁Null)
                                (List.mem_append_right nullKs hk₂Null2)
                            obtain ⟨_, _, _, ci₁', hci₁', _, _, _, ht₁', _⟩ := ctorNullaryTag?_spec hnt₁
                            obtain ⟨_, _, _, ci₂', hci₂', _, _, _, ht₂', _⟩ := ctorNullaryTag?_spec hnt₂
                            rw [hci₁, Option.some.injEq] at hci₁'; subst hci₁'
                            rw [hci₂, Option.some.injEq] at hci₂'; subst hci₂'
                            have hkEq : k₁ = k₂ := htagInj (ht₁'.symm.trans (htagEq.trans ht₂'))
                            rw [hkEq, hci₂, Option.some.injEq] at hci₁
                            subst hci₁
                            exact .inl (hlv₁Eq.trans hlv₂Eq.symm)
                          · cases hw₂
                        · cases hw₁

/-- Any value whose certified shape passes `isGuaranteedImmShape F cert` cannot be a heap `.loc`. -/
theorem isGuaranteedImmShape_no_loc {nc : Bool} {F : Fir.Program} {cert : ShapeCert}
    {H : Heap nc} {σ : Shape} {rv : RVal} {lv : Fir.Val}
    (himm : isGuaranteedImmShape F cert σ = true)
    (hden : Own.Proof.Den H rv lv) (hval : ValOk cert arrEnc σ lv)
    (hheap : ∀ l r m b, H.cell? l = some (.live r m b) →
      (F.ctorInfo? b.ctor.key = some b.ctor ∧ b.ctor.fieldless = false) ∨
      (b.ctor = Fir.arrInfo b.fields.length ∧ 0 < b.fields.length) ∨
      (∃ n, b = Own.natBody n)) :
    ∀ l, rv ≠ .loc l := by
  intro l hrv
  subst hrv
  cases σ with
  | irr =>
    cases hval
    obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
    rcases hcase with ⟨_, _, hEq⟩ | ⟨_, _, hEq, _⟩ <;> cases hEq
  | «enum» ind =>
    simp only [isGuaranteedImmShape] at himm
    cases he : cert.enum? ind with
    | none => simp [he] at himm
    | some ks =>
      simp only [he] at himm
      cases hval with | @«enum» _ _ c he' hmem =>
      rw [he, Option.some.injEq] at he'; subst he'
      have hisSome := List.all_eq_true.mp himm c.key hmem
      cases htag : ctorNullaryTag? F c.key with
      | none => simp [htag] at hisSome
      | some tag =>
        obtain ⟨hneArr, _, _, ci0, hci0, _, _, hfl0, _, _⟩ := ctorNullaryTag?_spec htag
        obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
        rcases hcase with ⟨_, _, hEq⟩ | ⟨_, fields, hEq, hto⟩
        · cases hEq
        · cases hEq
          rcases hheap l r m b hc with ⟨hcb, hflFalse⟩ | ⟨harr, _⟩ | ⟨n, hnat⟩
          · rw [hci0, Option.some.injEq] at hcb
            subst hcb
            rw [hfl0] at hflFalse; cases hflFalse
          · rw [harr] at hneArr
            exact absurd rfl hneArr
          · rw [hnat] at hneArr
            exact absurd rfl hneArr
  | any | nat | natLt _ | word _ | data _ | «fn» _ _ | inter _ _ | arr _ _ =>
    simp [isGuaranteedImmShape] at himm

/-- Every FIR value denoted by a compatible `Own.RVal` in a compatible heap satisfies `FirValCtorsOk`. -/
theorem firValCtorsOk_of_toFir {nc : Bool} {F : Fir.Program} {H : Heap nc}
    (hheap : ∀ l r m b, H.cell? l = some (.live r m b) →
      ((b.ctor.key = .arr ∨ F.ctorInfo? b.ctor.key = some b.ctor) ∧
       ∀ u ∈ b.fields, ∀ c, u = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c)) :
    ∀ fuel {rv : RVal} {lv : Fir.Val},
      (∀ c, rv = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c) →
      Own.toFir H fuel rv = some lv → FirValCtorsOk F lv := by
  intro fuel
  induction fuel with
  | zero =>
    intro rv lv hrv hto
    cases rv with
    | lit l => simp only [Own.toFir, Option.some.injEq] at hto; subst hto; exact .lit l
    | erased => simp only [Own.toFir, Option.some.injEq] at hto; subst hto; exact .erased
    | ctor0 c =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst hto
      exact .ctor (hrv c rfl) (fun _ h => by cases h)
    | loc _ => simp [Own.toFir] at hto
  | succ fuel ih =>
    intro rv lv hrv hto
    cases rv with
    | lit l => simp only [Own.toFir, Option.some.injEq] at hto; subst hto; exact .lit l
    | erased => simp only [Own.toFir, Option.some.injEq] at hto; subst hto; exact .erased
    | ctor0 c =>
      simp only [Own.toFir, Option.some.injEq] at hto; subst hto
      exact .ctor (hrv c rfl) (fun _ h => by cases h)
    | loc l =>
      rw [Own.toFir_succ_loc] at hto
      cases hc : H.cell? l with
      | none => simp [hc] at hto
      | some cell =>
        simp only [hc] at hto
        cases cell with
        | dead => cases hto
        | live r m b =>
          cases hnat : Own.natCellAt nc m b with
          | some n =>
            simp only [hnat, Option.some.injEq] at hto; subst hto; exact .lit _
          | none =>
            simp only [hnat] at hto
            cases hfs : Own.toFirList H fuel b.fields with
            | none => simp [hfs] at hto
            | some fs =>
              simp only [hfs, Option.map_some, Option.some.injEq] at hto; subst hto
              obtain ⟨hbCtor, hbFields⟩ := hheap l r m b hc
              refine .ctor hbCtor (fun f hf => ?_)
              have aux : ∀ {us : List RVal} {vs : List Fir.Val},
                  (∀ u ∈ us, ∀ c, u = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c) →
                  Own.toFirList H fuel us = some vs → ∀ v ∈ vs, FirValCtorsOk F v := by
                intro us
                induction us with
                | nil =>
                  intro vs _ htl v hv
                  simp only [Own.toFirList, Option.some.injEq] at htl; subst htl; cases hv
                | cons u us ihu =>
                  intro vs hus htl v hv
                  simp only [Own.toFirList] at htl
                  cases hu : Own.toFir H fuel u with
                  | none => simp [hu] at htl
                  | some vu =>
                    cases hus' : Own.toFirList H fuel us with
                    | none => simp [hu, hus'] at htl
                    | some vus =>
                      simp only [hu, hus', Option.some.injEq] at htl; subst htl
                      rcases List.mem_cons.mp hv with rfl | hmem
                      · exact ih (hus u List.mem_cons_self) hu
                      · exact ihu (fun y hy => hus y (List.mem_cons_of_mem u hy)) hus' v hmem
              exact aux hbFields hfs f hf

theorem firValCtorsOk_of_den {nc : Bool} {F : Fir.Program} {H : Heap nc}
    {rv : RVal} {lv : Fir.Val}
    (hheap : ∀ l r m b, H.cell? l = some (.live r m b) →
      ((b.ctor.key = .arr ∨ F.ctorInfo? b.ctor.key = some b.ctor) ∧
       ∀ u ∈ b.fields, ∀ c, u = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c))
    (hrv : ∀ c, rv = .ctor0 c → c.key = .arr ∨ F.ctorInfo? c.key = some c)
    (hden : Own.Proof.Den H rv lv) :
    FirValCtorsOk F lv :=
  firValCtorsOk_of_toFir hheap (H.size + 1) hrv hden

/-! ## Section 4: Linear Arena Depth Bound & Clock Scaling -/

/-- Total byte footprint of all live slots in `slots` whose heap location is `< bound`. -/
private def liveBytesBefore (slots : List Slot) (bound : Nat) : Nat :=
  ((slots.filter fun s => match s.kind with | .live l => l < bound | _ => false).map
    fun s => Rt.Rc.classBytes s.cls).sum

private theorem liveBytesBefore_mono (slots : List Slot) {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    liveBytesBefore slots b₁ ≤ liveBytesBefore slots b₂ := by
  unfold liveBytesBefore
  induction slots with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
    simp only [List.filter_cons]
    cases hk : s.kind with
    | free | pending _ _ _ | reserved => exact ih
    | live l =>
      dsimp only
      by_cases h1 : decide (l < b₁) = true
      · have h2 : decide (l < b₂) = true := decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h1) hle)
        simp only [h1, h2, ↓reduceIte, List.map_cons, List.sum_cons]
        omega
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : decide (l < b₂) = true
        · simp only [h2, ↓reduceIte, List.map_cons, List.sum_cons]; omega
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem liveBytesBefore_step {slots : List Slot} {s : Slot} {l : Nat}
    (hmem : s ∈ slots) (hkind : s.kind = .live l) :
    liveBytesBefore slots l + Rt.Rc.classBytes s.cls ≤ liveBytesBefore slots (l + 1) := by
  unfold liveBytesBefore
  induction slots with
  | nil => cases hmem
  | cons hd rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [List.filter_cons, hkind, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
        ↓reduceIte, Nat.lt_succ_self, decide_true, List.map_cons, List.sum_cons]
      have hmono := liveBytesBefore_mono rest (by omega : l ≤ l + 1)
      unfold liveBytesBefore at hmono
      omega
    · have hih := ih hrest
      simp only [List.filter_cons]
      cases hkh : hd.kind with
      | free | pending _ _ _ | reserved => exact hih
      | live l' =>
        dsimp only
        by_cases h1 : decide (l' < l) = true
        · have h2 : decide (l' < l + 1) = true :=
            decide_eq_true (Nat.lt_succ_of_lt (of_decide_eq_true h1))
          simp only [h1, h2, ↓reduceIte, List.map_cons, List.sum_cons]; omega
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : decide (l' < l + 1) = true
          · simp only [h2, ↓reduceIte, List.map_cons, List.sum_cons]; omega
          · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hih

private theorem liveBytesBefore_le_total (slots : List Slot) (bound : Nat) :
    liveBytesBefore slots bound ≤ (slots.map fun s => Rt.Rc.classBytes s.cls).sum := by
  unfold liveBytesBefore
  induction slots with
  | nil => exact Nat.le_refl 0
  | cons s rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hcond : (match s.kind with | .live l => decide (l < bound) | _ => false) with
    | true => simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem slots_total_bytes_le_region {nc : Bool} {H : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {regionBytes : Nat}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (region : limit.toNat - base.toNat ≤ regionBytes) :
    (slots.map fun s => Rt.Rc.classBytes s.cls).sum ≤ regionBytes := by
  let slotBytes (s : Slot) : List Nat :=
    (List.range (Rt.Rc.classBytes s.cls)).map fun j => (s.address.toNat - base.toNat) + j
  have hlenFlat : ∀ (ss : List Slot),
      (ss.flatMap slotBytes).length = (ss.map fun s => Rt.Rc.classBytes s.cls).sum := by
    intro ss
    induction ss with
    | nil => rfl
    | cons s rest ih =>
      simp [List.flatMap_cons, List.length_append, slotBytes, ih]
  have hslotBound : ∀ s ∈ slots, base.toNat ≤ s.address.toNat ∧
      s.address.toNat + Rt.Rc.classBytes s.cls ≤ limit.toNat := by
    intro s hs
    have hv := ready.idle.slot_valid s hs
    have hb := ready.idle.bounds
    exact ⟨hv.2.2.2.2.1, by omega⟩
  have hnodupFlat : (slots.flatMap slotBytes).Nodup := by
    have haux : ∀ (ss : List Slot),
        (∀ (i j : Nat) (si sj : Slot), ss[i]? = some si → ss[j]? = some sj → i ≠ j →
          si.address.toNat + Rt.Rc.classBytes si.cls ≤ sj.address.toNat ∨
          sj.address.toNat + Rt.Rc.classBytes sj.cls ≤ si.address.toNat) →
        (∀ s ∈ ss, base.toNat ≤ s.address.toNat) →
        (ss.flatMap slotBytes).Nodup := by
      intro ss
      induction ss with
      | nil => intro _ _; exact List.nodup_nil
      | cons s rest ih =>
        intro hdisj hlo
        simp only [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
        · exact List.pairwise_map.mpr
            (List.Pairwise.imp (fun hne heq => hne (by omega)) List.nodup_range)
        · apply ih
          · intro i j si sj hi hj hne
            exact hdisj (i + 1) (j + 1) si sj hi hj (by omega)
          · intro s' hs'; exact hlo s' (List.mem_cons_of_mem _ hs')
        · intro x hx1 y hy2
          intro hxy; subst hxy
          obtain ⟨j1, hj1, hx1Eq⟩ := List.mem_map.mp hx1
          have hj1Lt : j1 < Rt.Rc.classBytes s.cls := List.mem_range.mp hj1
          obtain ⟨s2, hs2Mem, hy2In⟩ := List.mem_flatMap.mp hy2
          obtain ⟨j2, hj2, hy2Eq⟩ := List.mem_map.mp hy2In
          have hj2Lt : j2 < Rt.Rc.classBytes s2.cls := List.mem_range.mp hj2
          obtain ⟨idx, hidxLt, rfl⟩ := List.mem_iff_getElem.mp hs2Mem
          have hdis := hdisj 0 (idx + 1) s rest[idx] rfl (List.getElem?_eq_getElem hidxLt) (by omega)
          have hlo1 := hlo s List.mem_cons_self
          have hlo2 := hlo rest[idx] (List.mem_cons_of_mem _ (List.getElem_mem hidxLt))
          omega
    exact haux slots
      (fun i j si sj hi hj hne => ready.idle.slot_disjoint i j si sj hi hj hne)
      (fun s hs => (hslotBound s hs).1)
  have hsub : slots.flatMap slotBytes ⊆ List.range (limit.toNat - base.toNat) := by
    intro x hx
    obtain ⟨s, hsMem, hxIn⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hxIn
    have hjLt : j < Rt.Rc.classBytes s.cls := List.mem_range.mp hj
    obtain ⟨hlo, hhi⟩ := hslotBound s hsMem
    exact List.mem_range.mpr (by omega)
  have hle := hnodupFlat.length_le_of_subset hsub
  rw [hlenFlat, List.length_range] at hle
  omega

private theorem unifiedLiveCell_weight_le_classBytes {nc : Bool} {addresses : AddressMap}
    {mem : X86.Memory} {addr : Lir.Word} {refs cls : Nat} {body : Body}
    (hcell : Rt.Rc.Array.UnifiedLiveCell (nc := nc) addresses mem addr refs cls body) :
    (if body.ctor.key == .arr then body.fields.length else 0) + 1 ≤ Rt.Rc.classBytes cls := by
  cases hcell with
  | ctor hkey hcls hc =>
    have hne : (body.ctor.key == .arr) = false := beq_eq_false_iff_ne.mpr hkey
    have h16 : 16 ≤ Rt.Rc.classBytes cls := hcls ▸ hc.bytes.1
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    omega
  | arr hctor _ k _ cap xs hc hwords =>
    have hlen : body.fields.length = xs.length := hwords.length_eq
    have hszLe : xs.length ≤ cap := hc.shell.size_le
    have hpay : Rt.Rc.Array.arrayPayloadOffset + k.bytes * cap ≤ Rt.Rc.classBytes cls :=
      hc.shell.payload_le
    have hkPos : 0 < k.bytes := k.bytes_pos
    have hmul : cap ≤ k.bytes * cap := Nat.le_mul_of_pos_left cap hkPos
    have hpay24 : Rt.Rc.Array.arrayPayloadOffset = 24 := rfl
    simp only [hctor]
    split <;> omega
  | nat n hbody _ _ hc _ =>
    have h24 : 24 ≤ Rt.Rc.classBytes cls := hc.cell.shell.classBytes_ge_24
    have hlen : body.fields.length = 1 := by simp [hbody, Own.natBody]
    split <;> omega

private theorem ctorDepthList_le_of_mem {fs : List Fir.Val} {B : Nat}
    (h : ∀ f ∈ fs, ctorDepth f ≤ B) : ctorDepthList fs ≤ B := by
  induction fs with
  | nil => exact Nat.zero_le _
  | cons f fs ih =>
    simp only [ctorDepthList]
    exact Nat.max_le.mpr ⟨h f List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem f hx))⟩

private theorem ctorDepth_le_liveBytesBefore {nc : Bool} {H : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (ordered : HeapOk H) :
    ∀ bound {rv : RVal} {lv : Fir.Val},
      Own.Proof.Den H rv lv →
      (∀ l, rv = .loc l → l < bound) →
      ctorDepth lv ≤ liveBytesBefore slots bound + 1 := by
  intro bound
  induction bound with
  | zero =>
    intro rv lv hden hbd
    cases rv with
    | loc l => have := hbd l rfl; omega
    | lit _ => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth]
    | erased => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth]
    | ctor0 _ => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth, ctorDepthList]
  | succ b ih =>
    intro rv lv hden hbd
    cases rv with
    | lit _ => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth]
    | erased => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth]
    | ctor0 _ => simp only [Own.Proof.Den, Own.Heap.value?, Own.toFir, Option.some.injEq] at hden; subst hden; simp [ctorDepth, ctorDepthList]
    | loc l =>
      have hlLt : l < b + 1 := hbd l rfl
      by_cases hltB : l < b
      · have hprev := ih hden (fun l' hl' => by cases hl'; exact hltB)
        have hmono := liveBytesBefore_mono slots (by omega : b ≤ b + 1)
        omega
      · have hlEq : l = b := by omega
        subst hlEq
        obtain ⟨r, m, body, hc, ⟨n, _, rfl⟩ | ⟨_, fields, rfl, hto⟩⟩ := Own.Proof.den_locN hden
        · simp [ctorDepth]
        · have hshape := (ordered l r m body hc).2.2
          have hdenFs := Own.Plain.Values.dens_of_toFirList (by omega : H.size ≤ H.size + 1) hto
          obtain ⟨_, s, hsMem, hsKind, _, hcell⟩ := ready.idle.live_slot hc
          have hweight := unifiedLiveCell_weight_le_classBytes hcell
          have hstep := liveBytesBefore_step hsMem hsKind
          have hEach : ∀ f ∈ fields, ctorDepth f ≤ liveBytesBefore slots l + 1 := by
            intro f hf
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
            have hlen := hdenFs.length
            have hiR : i < body.fields.length := hlen.symm ▸ hi
            have hdenI : Own.Proof.Den H body.fields[i] fields[i] := by
              have aux : ∀ {us : List RVal} {vs : List Fir.Val} {j : Nat},
                  Sem.Forall2 (Own.Proof.Den H) us vs →
                  ∀ (hu : j < us.length) (hv : j < vs.length), Own.Proof.Den H us[j] vs[j] := by
                intro us vs j hfa
                induction hfa generalizing j with
                | nil => intro hu; simp at hu
                | cons hd _ ihf =>
                  intro hu hv
                  cases j with
                  | zero => exact hd
                  | succ j => exact ihf (Nat.lt_of_succ_lt_succ hu) (Nat.lt_of_succ_lt_succ hv)
              exact aux hdenFs hiR hi
            apply ih hdenI
            intro child hch
            have hmemB : RVal.loc child ∈ body.fields := hch ▸ List.getElem_mem hiR
            exact hshape.2.2 child hmemB
          have hlistLe := ctorDepthList_le_of_mem hEach
          have hlenEq : fields.length = body.fields.length := hdenFs.length.symm
          simp only [ctorDepth, hlenEq]
          omega

/-- Every live value in an ordered unified arena of size `regionBytes` has
`ctorDepth lv ≤ 1 + regionBytes`. -/
theorem ctorDepth_le_region {nc : Bool} {H : Heap nc} {addresses : AddressMap}
    {mem : X86.Memory} {external : Nat → Nat} {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word} {regionBytes : Nat}
    {rv : RVal} {lv : Fir.Val}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (ordered : HeapOk H) (region : limit.toNat - base.toNat ≤ regionBytes)
    (hden : Own.Proof.Den H rv lv) :
    ctorDepth lv ≤ 1 + regionBytes := by
  have hbd := ctorDepth_le_liveBytesBefore ready ordered H.size hden (fun l hrv => by
    subst hrv
    obtain ⟨r, m, b, hc, _⟩ := Own.Proof.den_locN hden
    exact Own.Proof.cell?_some hc)
  have hle1 := liveBytesBefore_le_total slots H.size
  have hle2 := slots_total_bytes_le_region ready region
  omega

/-- The linear FIR reflexivity clock budget is strictly below `ptrClockScale F cert regionBytes`
whenever `discoverPtrEqCandsCtorBounded F cert` is non-empty and `ctorDepth lv ≤ 1 + regionBytes`. -/
theorem ptrClockScale_gt_budget {F : Fir.Program} {cert : ShapeCert} {regionBytes : Nat}
    {lv : Fir.Val}
    (hne : discoverPtrEqCandsCtorBounded F cert ≠ [])
    (hdep : ctorDepth lv ≤ 1 + regionBytes) :
    ptrSlopeOf F cert (discoverPtrEqCandsCtorBounded F cert) * ctorDepth lv +
      ptrSlackOf F cert (discoverPtrEqCandsCtorBounded F cert) <
      ptrClockScale F cert regionBytes := by
  unfold ptrClockScale
  dsimp only
  have hneB : (discoverPtrEqCandsCtorBounded F cert).isEmpty = false := by
    cases h : discoverPtrEqCandsCtorBounded F cert with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp only [hneB, Bool.false_eq_true, ↓reduceIte]
  have hmul : ptrSlopeOf F cert (discoverPtrEqCandsCtorBounded F cert) * ctorDepth lv ≤
      ptrSlopeOf F cert (discoverPtrEqCandsCtorBounded F cert) * (1 + regionBytes) :=
    Nat.mul_le_mul_left _ hdep
  omega

/-- Arithmetic helper for charging steps under `clock / S` scaling (`S ≥ 1`). -/
theorem div_scale_succ_le (c S : Nat) (hS : 1 ≤ S) :
    (c + 1) / S ≤ c / S + 1 := by
  have h1 : c + 1 ≤ c + S := by omega
  have h2 := Nat.div_le_div_right (c := S) h1
  rwa [Nat.add_div_right c (by omega : 0 < S)] at h2

theorem div_scale_eq_zero {c S : Nat} (h : c < S) : c / S = 0 :=
  Nat.div_eq_of_lt h

theorem mul_scale_div (S k : Nat) (hS : 1 ≤ S) : (S * k) / S = k :=
  Nat.mul_div_right k (by omega : 0 < S)

/-! ## Section 5: Block `0` Guard & Block `1` Release Loop Execution -/

/-- Execute Block `0` of a `PtrEq`-instrumented function when `w_a ≠ w_b`: takes the false
branch at cost `0` to Block `2` with the same environment. -/
theorem ptrEq_guard_branch_ne {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {baseReg : Lir.VReg} {f : FunId} {orig : Lir.Func} {pa pb : Lir.VReg}
    {env : Lir.Env} {w_a w_b : Lir.Word} {mem : X86.Memory} {ctx : Lir.Word}
    {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some (instrumentFuncAtBase l e baseReg orig))
    (hne : orig.blocks.isEmpty = false)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : isLoopGuard e orig = false)
    (hpa : env[pa]? = some w_a) (hpb : env[pb]? = some w_b) (hneq : w_a ≠ w_b)
    {b0 : Lir.Block} (hb0 : orig.blocks[0]? = some b0) (hb0p : b0.params = []) :
    Sem.Star (Lir.semStep lp)
      { mem, ctx, stack := { fn := f, label := 0, pos := 0, env } :: callers } 0
      { mem, ctx, stack := { fn := f, label := 2, pos := 0, env } :: callers } := by
  obtain ⟨h0, _, hk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  have h2 : (instrumentFuncAtBase l e baseReg orig).blocks[2]? = some (shiftBlock b0) := by
    rw [hk 0, hb0]; rfl
  have hcond : Lir.Cond.holds .eq .w64 w_a w_b = false := by
    simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]
    exact hneq
  have hstep : Lir.step lp { mem, ctx, stack := { fn := f, label := 0, pos := 0, env } :: callers } =
      .next { mem, ctx, stack := { fn := f, label := 2, pos := 0, env } :: callers } false := by
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := callers)
      (fn := f) (L := 0) (pos := 0) (ρ := env) (c := .eq) (w := .w64)
      (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨2, []⟩)
      (va := w_a) (vb := w_b) (vals := []) (ρ' := env)
      hfn h0 rfl rfl (by simp [Lir.Arg.eval, hpa]) (by simp [Lir.Arg.eval, hpb])
      (by simp [hcond])
      (by simp [Lir.evalArgs])
      h2
      (by simp [shiftBlock, hb0p, Lir.bindParams])
    simpa [Lir.atState] using hbr
  exact Lir.star_of_step hstep

/-- Execute Block `0` of a `PtrEq`-instrumented function when `w_a = w_b`: takes the true
branch at cost `0` to Block `1` with the same environment. -/
theorem ptrEq_guard_branch_eq {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {baseReg : Lir.VReg} {f : FunId} {orig : Lir.Func} {pa pb : Lir.VReg}
    {env : Lir.Env} {w : Lir.Word} {mem : X86.Memory} {ctx : Lir.Word}
    {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some (instrumentFuncAtBase l e baseReg orig))
    (hne : orig.blocks.isEmpty = false)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : isLoopGuard e orig = false)
    (hpa : env[pa]? = some w) (hpb : env[pb]? = some w) :
    Sem.Star (Lir.semStep lp)
      { mem, ctx, stack := { fn := f, label := 0, pos := 0, env } :: callers } 0
      { mem, ctx, stack := { fn := f, label := 1, pos := 0, env } :: callers } := by
  obtain ⟨h0, h1, _⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  have hcond : Lir.Cond.holds .eq .w64 w w = true := by
    simp [Lir.Cond.holds]
  have hstep : Lir.step lp { mem, ctx, stack := { fn := f, label := 0, pos := 0, env } :: callers } =
      .next { mem, ctx, stack := { fn := f, label := 1, pos := 0, env } :: callers } false := by
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := callers)
      (fn := f) (L := 0) (pos := 0) (ρ := env) (c := .eq) (w := .w64)
      (a := .v pa) (b := .v pb) (t := ⟨1, []⟩) (f := ⟨2, []⟩) (e := ⟨1, []⟩)
      (va := w) (vb := w) (vals := []) (ρ' := env)
      hfn h0 rfl rfl (by simp [Lir.Arg.eval, hpa]) (by simp [Lir.Arg.eval, hpb])
      (by simp [hcond])
      (by simp [Lir.evalArgs])
      h1
      (by simp [Lir.bindParams])
    simpa [Lir.atState] using hbr
  exact Lir.star_of_step hstep

/-- Execute Block `1` of a loop-guarded `PtrEq`-instrumented function when `w_a = w_b`: takes the
true branch at cost `0` to Block `2` with the same environment. -/
theorem ptrEq_loop_guard_branch_eq {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {baseReg : Lir.VReg} {f : FunId} {orig : Lir.Func} {pa pb : Lir.VReg}
    {env : Lir.Env} {w : Lir.Word} {mem : X86.Memory} {ctx : Lir.Word}
    {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some (instrumentFuncAtBase l e baseReg orig))
    (hloop : isLoopGuard e orig = true)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hga : env[baseReg + e.prefixLen]? = some w)
    (hgb : env[baseReg + e.prefixLen + 1]? = some w) :
    Sem.Star (Lir.semStep lp)
      { mem, ctx, stack := { fn := f, label := 1, pos := 0, env } :: callers } 0
      { mem, ctx, stack := { fn := f, label := 2, pos := 0, env } :: callers } := by
  obtain ⟨_, h1, h2, _⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  have hcond : Lir.Cond.holds .eq .w64 w w = true := by simp [Lir.Cond.holds]
  let gparams := (List.range orig.params.length).map (baseReg + ·)
  have hstep : Lir.step lp { mem, ctx, stack := { fn := f, label := 1, pos := 0, env } :: callers } =
      .next { mem, ctx, stack := { fn := f, label := 2, pos := 0, env } :: callers } false := by
    have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := callers)
      (fn := f) (L := 1) (pos := 0) (ρ := env) (c := .eq) (w := .w64)
      (a := .v (baseReg + e.prefixLen)) (b := .v (baseReg + e.prefixLen + 1))
      (t := ⟨2, []⟩) (f := ⟨3, gparams.map .v⟩) (e := ⟨2, []⟩)
      (va := w) (vb := w) (vals := []) (ρ' := env)
      hfn h1 rfl rfl (by simp [Lir.Arg.eval, hga]) (by simp [Lir.Arg.eval, hgb])
      (by simp [hcond])
      (by simp [Lir.evalArgs])
      h2
      (by simp [Lir.bindParams])
    simpa [Lir.atState] using hbr
  exact Lir.star_of_step hstep

private theorem decWrapper_returns_local {lp : Lir.Program} {g p : Nat}
    (hwrap : lp.funcs[g]? = some (decrementWrapper p))
    (hproc : lp.funcs[p]? = some Rt.Rc.Gen.decArr)
    {word context : Lir.Word} {mem mem' : X86.Memory} {charges : Nat}
    (hret : Rt.Rc.Array.Returns0 lp p (decArrEnv word) mem context charges mem') :
    Rt.Rc.Array.Returns1 lp g (({} : Lir.Env).insert 0 word) mem context (charges + 0 + 1) 1 mem' := by
  have hargs : Lir.evalArgs (({} : Lir.Env).insert 0 word) [.v 0] = some [word] := by
    simp [Lir.evalArgs, Lir.Arg.eval]
  have hbind : Lir.bindParams {} Rt.Rc.Gen.decArr.params [word] = some (decArrEnv word) := by
    simp [Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
  refine Rt.Rc.Array.returns1_of_star
    (blk := { body := #[.call [] p [.v 0]], term := .ret [.imm 1] })
    (lbl := 0) (a := .imm 1) (env' := ({} : Lir.Env).insert 0 word) hwrap rfl rfl rfl (fun rest => ?_)
  exact Rt.Rc.Array.star_call0 (c' := 0) hwrap rfl (by simp [decrementWrapper]) rfl
    hargs hproc hbind hret (.refl _)

private theorem dropAll_append_one {nc : Bool} {H H₁ H₂ : Heap nc} {v : RVal} {vs : List RVal}
    (h1 : dropAll H [v] = some H₁) (h2 : dropAll H₁ vs = some H₂) :
    dropAll H (v :: vs) = some H₂ := by
  -- Use `dropAll` unfolding step-by-step via `releaseOne`
  have aux : ∀ (H : Heap nc) (xs ys : List RVal) {H₁ H₂ : Heap nc},
      dropAll H xs = some H₁ → dropAll H₁ ys = some H₂ → dropAll H (xs ++ ys) = some H₂ := by
    intro H xs
    induction H, xs using Own.Rc.dropAll.induct with
    | case1 H =>
      intro ys H₁ H₂ h1 h2
      simp only [Own.Rc.dropAll, Option.some.injEq] at h1; subst h1
      exact h2
    | case2 H x xs hnone =>
      intro ys H₁ H₂ h1 _
      rw [Own.Rc.dropAll, hnone] at h1; cases h1
    | case3 H x xs H' next hstep ih =>
      intro ys H₁ H₂ h1 h2
      rw [Own.Rc.dropAll, hstep] at h1
      have hstep' : Own.Rc.releaseOne H x (xs ++ ys) = some (H', next ++ ys) := by
        cases x with
        | lit _ | ctor0 _ | erased =>
          simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep ⊢
          obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rfl, rfl⟩
        | loc l =>
          unfold Own.Rc.releaseOne at hstep ⊢
          cases hc : H.cell? l with
          | none => simp [hc] at hstep
          | some cell =>
            simp only [hc] at hstep ⊢
            cases cell with
            | dead => cases hstep
            | live rc m b =>
              cases m with
              | static =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep ⊢
                obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rfl, rfl⟩
              | dyn =>
                cases rc with
                | zero => cases hstep
                | succ rc' =>
                  cases rc' with
                  | zero =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep ⊢
                    obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rfl, (List.append_assoc _ _ _).symm⟩
                  | succ _ =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hstep ⊢
                    obtain ⟨rfl, rfl⟩ := hstep; exact ⟨rfl, rfl⟩
      simp only [List.cons_append]
      rw [Own.Rc.dropAll, hstep']
      exact ih ys h1 h2
  exact aux H [v] vs h1 h2

/-- Live-cell backwards preservation across `dropAll`. -/
theorem live_back_of_dropAll {nc : Bool} :
    ∀ (H : Heap nc) (pending : List RVal) {H' : Heap nc},
      dropAll H pending = some H' →
      ∀ l rc m b, H'.cell? l = some (.live rc m b) → ∃ rc0, H.cell? l = some (.live rc0 m b) := by
  intro H pending
  induction H, pending using Own.Rc.dropAll.induct with
  | case1 H =>
    intro H' hd l rc m b hc
    simp only [Own.Rc.dropAll, Option.some.injEq] at hd; subst hd
    exact ⟨rc, hc⟩
  | case2 H v ps hnone =>
    intro H' hd; rw [Own.Rc.dropAll, hnone] at hd; cases hd
  | case3 H v ps H₁ ps₁ hstep ih =>
    intro H' hd l rc m b hc
    rw [Own.Rc.dropAll, hstep] at hd
    obtain ⟨rc₁, hc₁⟩ := ih hd l rc m b hc
    cases v with
    | lit _ | ctor0 _ | erased =>
      simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
      obtain ⟨rfl, _⟩ := hstep; exact ⟨rc₁, hc₁⟩
    | loc loc0 =>
      unfold Own.Rc.releaseOne at hstep
      cases hcl : H.cell? loc0 with
      | none => simp [hcl] at hstep
      | some cell =>
        simp only [hcl] at hstep
        cases cell with
        | dead => cases hstep
        | live r0 m0 b0 =>
          cases m0 with
          | static =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, _⟩ := hstep; exact ⟨rc₁, hc₁⟩
          | dyn =>
            have hlt : loc0 < H.size := Own.Proof.cell?_some hcl
            cases r0 with
            | zero => cases hstep
            | succ r0' =>
              cases r0' with
              | zero =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, _⟩ := hstep
                rw [Own.Rc.setCell_cell H loc0 .dead hlt l] at hc₁
                by_cases he : loc0 = l
                · rw [ite_eq_left he] at hc₁; cases hc₁
                · rw [ite_eq_right he] at hc₁; exact ⟨rc₁, hc₁⟩
              | succ r0'' =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                obtain ⟨rfl, _⟩ := hstep
                rw [Own.Rc.setCell_cell H loc0 (.live (r0'' + 1) .dyn b0) hlt l] at hc₁
                by_cases he : loc0 = l
                · subst he
                  rw [ite_eq_left rfl, Option.some.injEq, Cell.live.injEq] at hc₁
                  obtain ⟨_, rfl, rfl⟩ := hc₁
                  exact ⟨r0'' + 2, hcl⟩
                · rw [ite_eq_right he] at hc₁; exact ⟨rc₁, hc₁⟩

private theorem dropAll_size_local {nc : Bool} :
    ∀ (H : Heap nc) (pending : List RVal) {H' : Heap nc},
      dropAll H pending = some H' → H'.size = H.size := by
  intro H pending
  induction H, pending using Own.Rc.dropAll.induct with
  | case1 H =>
    intro H' hd; simp only [Own.Rc.dropAll, Option.some.injEq] at hd; subst hd; rfl
  | case2 H v ps hnone =>
    intro H' hd; rw [Own.Rc.dropAll, hnone] at hd; cases hd
  | case3 H v ps H₁ ps₁ hstep ih =>
    intro H' hd
    rw [Own.Rc.dropAll, hstep] at hd
    have hsz1 : H₁.size = H.size := by
      cases v with
      | lit _ | ctor0 _ | erased =>
        simp only [Own.Rc.releaseOne, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, _⟩ := hstep; rfl
      | loc l =>
        unfold Own.Rc.releaseOne at hstep
        cases hc : H.cell? l with
        | none => simp [hc] at hstep
        | some cell =>
          simp only [hc] at hstep
          cases cell with
          | dead => cases hstep
          | live rc m b =>
            cases m with
            | static =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep
              obtain ⟨rfl, _⟩ := hstep; rfl
            | dyn =>
              cases rc with
              | zero => cases hstep
              | succ rc' =>
                cases rc' with
                | zero =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep; exact Own.Rc.setCell_size _ _ _
                | succ _ =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at hstep
                  obtain ⟨rfl, _⟩ := hstep; exact Own.Rc.setCell_size _ _ _
    exact (ih hd).trans hsz1

/-- Execute a sequence of `l.decWrapper` calls starting at position `pos` of a block, releasing
each corresponding value in `dropped` and keeping all heap/memory/uniqueness/isolation invariants. -/
theorem ptrEq_decLoop_run {nc : Bool} {lp : Lir.Program} {l : Layout}
    {f : FunId} {fn : Lir.Func} {lbl : Lir.Label} {blk : Lir.Block}
    (hfn : lp.funcs[f]? = some fn)
    (hblk : fn.blocks[lbl]? = some blk)
    (hwrap : lp.funcs[l.decWrapper]? = some (decrementWrapper l.decProc))
    (hproc : lp.funcs[l.decProc]? = some Rt.Rc.Gen.decArr)
    {baseReg : Lir.VReg} {priv : Nat → Prop}
    {addresses : AddressMap} {context base bump limit : Lir.Word} :
    ∀ {items : List (Lir.VReg × RVal × Lir.Word)} {pos k0 : Nat}
      {H : Heap nc} {mem : X86.Memory} {ext : Nat → Nat}
      {slots : List Slot} {lists : Nat → List Lir.Word} {env : Lir.Env}
      (callers : List Lir.Frame),
      (∀ i (hi : i < items.length),
        let p := (items[i]'hi).1
        blk.body[pos + i]? = some (.call [baseReg + (k0 + i)] l.decWrapper [.v p])) →
      (∀ item ∈ items, item.1 < baseReg ∧ env[item.1]? = some item.2.2 ∧
        valueWord addresses item.2.1 = some item.2.2) →
      (∀ item ∈ items, ∀ loc, priv loc → item.2.1 ≠ .loc loc) →
      UnifiedAllocatorReady H addresses mem
        (fun loc => ext loc + refsIn loc (items.map fun it => it.2.1))
        context base bump limit slots lists →
      HeapOk H →
      Own.Plain.IsoClosed H priv →
      ∃ H' mem' slots' lists' cost env',
        dropAll H (items.map fun it => it.2.1) = some H' ∧
        H'.size = H.size ∧
        UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' ∧
        HeapOk H' ∧
        Own.Plain.ReachablePreserved H H' ext ∧
        Own.Plain.PrivPreserved H H' priv ∧
        ArrKindsPreserved H H' addresses addresses mem mem' ∧
        (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
          ∃ rc0, H.cell? loc = some (.live rc0 m b)) ∧
        Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := { fn := f, label := lbl, pos, env } :: callers } cost
          { mem := mem', ctx := context,
            stack := { fn := f, label := lbl, pos := pos + items.length, env := env' } :: callers }
  | [], pos, _, H, mem, ext, slots, lists, env, callers, _, _, _, ready, hok, _ => by
    refine ⟨H, mem, slots, lists, 0, env, by simp [Own.Rc.dropAll], rfl,
      ready.congr_external (funext fun loc => by simp [refsIn]), hok,
      Own.Plain.ReachablePreserved.refl H ext, Own.Plain.PrivPreserved.refl,
      ArrKindsPreserved.refl H addresses mem, fun _ rc _ _ hc => ⟨rc, hc⟩, ?_⟩
    simpa using Sem.Star.refl (step := Lir.semStep lp)
      { mem, ctx := context, stack := { fn := f, label := lbl, pos, env } :: callers }
  | (p, v, w) :: rest, pos, k0, H, mem, ext, slots, lists, env, callers,
      hstmts, hitems, hpriv, ready, hok, hiso => by
    have hst0 : blk.body[pos]? = some (.call [baseReg + k0] l.decWrapper [.v p]) := by
      have h0 := hstmts 0 (Nat.zero_lt_succ _)
      dsimp only [List.getElem_cons_zero] at h0
      simpa using h0
    have hposLt : pos < blk.body.size := (Array.getElem?_eq_some_iff.mp hst0).1
    have hst0' : blk.body[pos] = .call [baseReg + k0] l.decWrapper [.v p] := by
      have := Array.getElem?_eq_getElem hposLt
      rw [hst0] at this; exact Option.some.inj this.symm
    obtain ⟨hpLt, hpEnv, hvw⟩ := hitems (p, v, w) List.mem_cons_self
    have hsplitExt : (fun loc => ext loc + refsIn loc (v :: rest.map fun it => it.2.1)) =
        (fun loc => (ext loc + refsIn loc (rest.map fun it => it.2.1)) + refsIn loc [v]) := by
      funext loc
      have h1 : refsIn loc (v :: rest.map fun it => it.2.1) =
          refsIn loc [v] + refsIn loc (rest.map fun it => it.2.1) := by
        cases v <;> simp [refsIn] <;> omega
      omega
    have hbal0 : Balance H (fun loc => ext loc + refsIn loc (rest.map fun it => it.2.1)) [v] := by
      have hb := ready.idle.balance
      simp only [Rt.Rc.Array.unifiedCursorTokens, List.map_cons, Option.toList_none,
        List.map_nil, List.flatten_nil, List.append_nil] at hb
      rw [hsplitExt] at hb
      exact Own.Rc.balance_unhold hb
    obtain ⟨H₁, mem₁, slots₁, lists₁, charges, -, hdrop1, ready₁, _, htag₁, hret0⟩ :=
      Rt.Rc.Array.decArr_release_unified_tags_kept hproc (ready.congr_external hsplitExt) hvw
    have hok₁ : HeapOk H₁ := by
      obtain ⟨H₁', hdrop1', _, hok1'⟩ := Own.Rc.dropAll_heapOk H [v] hbal0 hok
      rw [hdrop1, Option.some.injEq] at hdrop1'; subst hdrop1'; exact hok1'
    have hsz₁ : H₁.size = H.size := dropAll_size_local H [v] hdrop1
    have hreach₁ : Own.Plain.ReachablePreserved H H₁ ext := by
      have hr := Own.Plain.ReachablePreserved.dropAll H [v] hbal0 hdrop1
      refine ⟨hr.1, fun loc rc m b hre hc => hr.2 loc rc m b (Own.Plain.ReachableFrom.mono_ext (fun k => Nat.le_add_right _ _) hre) hc⟩
    obtain ⟨hpriv₁, hiso₁⟩ := Own.Plain.PrivPreserved.dropAll_closed H [v] hiso
      (fun u hu loc hpl => by
        simp only [List.mem_singleton] at hu
        rw [hu]
        exact hpriv (p, v, w) List.mem_cons_self loc hpl) hdrop1
    have hak₁ : ArrKindsPreserved H H₁ addresses addresses mem mem₁ :=
      Rt.Rc.Array.TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag₁
    have hback₁ := live_back_of_dropAll H [v] hdrop1
    have ha1 : Lir.evalArgs env [.v p] = some [w] := by
      simp [Lir.evalArgs, Lir.Arg.eval, hpEnv]
    have hb1 : Lir.bindParams {} (decrementWrapper l.decProc).params [w] =
        some (({} : Lir.Env).insert 0 w) := by
      simp [decrementWrapper, Lir.bindParams]
    have hstep1 : Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := f, label := lbl, pos, env } :: callers }
        ((charges + 0 + 1) + 0 + 1)
        { mem := mem₁, ctx := context,
          stack := { fn := f, label := lbl, pos := pos + 1, env := env.insert (baseReg + k0) 1 } :: callers } :=
      Rt.Rc.Array.star_call1 (c := charges + 0 + 1) (c' := 0)
        hfn hblk hposLt hst0' ha1 hwrap hb1 (decWrapper_returns_local hwrap hproc hret0) (.refl _)
    have hstmts' : ∀ i (hi : i < rest.length),
        let p' := (rest[i]'hi).1
        blk.body[(pos + 1) + i]? = some (.call [baseReg + ((k0 + 1) + i)] l.decWrapper [.v p']) := by
      intro i hi
      have h := hstmts (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    have hitems' : ∀ item ∈ rest,
        item.1 < baseReg ∧ (env.insert (baseReg + k0) 1)[item.1]? = some item.2.2 ∧
        valueWord addresses item.2.1 = some item.2.2 := by
      intro item hm
      obtain ⟨hlt, henv, hvw'⟩ := hitems item (List.mem_cons_of_mem _ hm)
      have hne : (baseReg + k0 == item.1) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
      exact ⟨hlt, by simp [Std.HashMap.getElem?_insert, hne, henv], hvw'⟩
    have hprivRest : ∀ item ∈ rest, ∀ loc, priv loc → item.2.1 ≠ .loc loc :=
      fun item hm => hpriv item (List.mem_cons_of_mem _ hm)
    obtain ⟨H₂, mem₂, slots₂, lists₂, cost₂, env₂, hdrop₂, hsz₂, ready₂, hok₂, hreach₂, hpriv₂,
        hak₂, hback₂, hstar₂⟩ :=
      ptrEq_decLoop_run hfn hblk hwrap hproc (pos := pos + 1) (k0 := k0 + 1)
        callers hstmts' hitems' hprivRest ready₁ hok₁ hiso₁
    refine ⟨H₂, mem₂, slots₂, lists₂, ((charges + 0 + 1) + 0 + 1) + cost₂, env₂,
      dropAll_append_one hdrop1 hdrop₂, hsz₂.trans hsz₁, ready₂, hok₂,
      hreach₁.trans hreach₂, hpriv₁.trans hpriv₂,
      fun loc rc m b k hlt hc hk => ?_,
      fun loc rc m b hc => by
        obtain ⟨rc₁, hc₁⟩ := hback₂ loc rc m b hc
        exact hback₁ loc rc₁ m b hc₁, ?_⟩
    · obtain ⟨rc₁, hc₁⟩ := hback₂ loc rc m b hc
      exact hak₂ loc rc m b k (by omega) hc (hak₁ loc rc₁ m b k hlt hc₁ hk)
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep1.trans hstar₂

/-- Helper: every owned value whose index is NOT in `e.ownedTaggedIdx` is non-`.loc`, so the
`refsIn` multiset of `selectOwnedVals bs values` equals that of the `e.ownedTaggedIdx` slice. -/
theorem refsIn_filterIdx_eq {pvars : List Var} {bs : List Bool} {values : List RVal}
    {keep : Var → Nat → Bool}
    (hlen : pvars.length = values.length)
    (hskip : ∀ idx pv v, pvars[idx]? = some pv → values[idx]? = some v →
      bs.getD idx false = false → keep pv idx = false → ∀ loc, v ≠ .loc loc) :
    let idxs := (pvars.zipIdx).filterMap fun (pv, idx) =>
      if bs.getD idx false then none
      else if keep pv idx then some idx
      else none
    let keptVals := idxs.filterMap fun idx => values[idx]?
    ∀ loc, refsIn loc (Own.Plain.selectOwnedVals bs values) = refsIn loc keptVals := by
  have aux : ∀ (k : Nat) (ps : List Var) (vs : List RVal),
      ps.length = vs.length →
      (∀ i pv v, ps[i]? = some pv → vs[i]? = some v →
        bs.getD (k + i) false = false → keep pv (k + i) = false → ∀ loc, v ≠ .loc loc) →
      ∀ loc, refsIn loc (Own.Plain.selectOwnedVals (bs.drop k) vs) =
        refsIn loc (((ps.zipIdx k).filterMap fun (pv, idx) =>
          if bs.getD idx false then none
          else if keep pv idx then some idx
          else none).filterMap fun idx => vs[idx - k]?) := by
    intro k ps
    induction ps generalizing k with
    | nil =>
      intro vs hlen' _ loc
      cases vs with
      | nil => simp [Own.Plain.selectOwnedVals, refsIn]
      | cons _ _ => simp at hlen'
    | cons pv ps ih =>
      intro vs hlen' hsk loc
      cases vs with
      | nil => simp at hlen'
      | cons v vs =>
        have hlenRest : ps.length = vs.length := by simpa using hlen'
        have hdrop : (bs.drop k).headD false = bs.getD k false := by
          cases hbk : bs.drop k with
          | nil =>
            have hle : bs.length ≤ k := List.drop_eq_nil_iff.mp hbk
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl
          | cons b rest =>
            have hget : bs[k]? = some b := by
              have := @List.getElem?_drop Bool bs k 0
              rw [Nat.add_zero, hbk] at this
              exact this.symm
            rw [List.getD_eq_getElem?_getD, hget]; rfl
        have htail : (bs.drop k).tail = bs.drop (k + 1) := by
          have auxTail : ∀ (xs : List Bool) (n : Nat), (xs.drop n).tail = xs.drop (n + 1) := by
            intro xs
            induction xs with
            | nil => intro n; simp
            | cons b xs' ihx =>
              intro n
              cases n with
              | zero => simp
              | succ n' => simp [ihx n']
          exact auxTail bs k
        have hskRest : ∀ i pv' v', ps[i]? = some pv' → vs[i]? = some v' →
            bs.getD (k + 1 + i) false = false → keep pv' (k + 1 + i) = false →
            ∀ loc, v' ≠ .loc loc := by
          intro i pv' v' hp hv hb hk
          exact hsk (i + 1) pv' v' hp hv (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)
        have hih := ih (k + 1) vs hlenRest hskRest loc
        have hshift : ∀ (l : List Nat),
            (∀ idx ∈ l, k + 1 ≤ idx) →
            l.filterMap (fun idx => (v :: vs)[idx - k]?) =
            l.filterMap (fun idx => vs[idx - (k + 1)]?) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons idx rest ihr =>
            have hge := hl idx List.mem_cons_self
            have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
            simp only [List.filterMap_cons, hsub, List.getElem?_cons_succ]
            rw [ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        have hgeRest : ∀ idx ∈ ((ps.zipIdx (k + 1)).filterMap fun (pv, idx) =>
            if bs.getD idx false then none else if keep pv idx then some idx else none),
            k + 1 ≤ idx := by
          intro idx hm
          obtain ⟨⟨pv', idx'⟩, hmz, hsome⟩ := List.mem_filterMap.mp hm
          have hidxEq : idx' = idx := by
            dsimp only at hsome
            rw [List.getD_eq_getElem?_getD] at hsome
            cases hb : bs[idx']?.getD false with
            | true => simp [hb] at hsome
            | false =>
              cases hk : keep pv' idx' with
              | false => simp [hb, hk] at hsome
              | true => simp only [hb, hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; exact hsome
          subst hidxEq
          obtain ⟨j, hj, hpair⟩ := List.mem_iff_getElem.mp hmz
          simp only [List.getElem_zipIdx, Prod.mk.injEq] at hpair
          omega
        have hselect : Own.Plain.selectOwnedVals (bs.drop k) (v :: vs) =
            if bs.getD k false then Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs
            else v :: Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs := by
          cases hbd : bs.drop k with
          | nil =>
            have hbF : bs.getD k false = false := by
              rw [← hdrop, hbd]; rfl
            have hdrop1 : bs.drop (k + 1) = [] := by
              rw [← htail, hbd]; rfl
            rw [hbF, hdrop1]
            simp [Own.Plain.selectOwnedVals]
          | cons b rest =>
            have hbEq : b = bs.getD k false := by rw [← hdrop, hbd]; rfl
            have hrestEq : rest = bs.drop (k + 1) := by rw [← htail, hbd]; rfl
            subst hbEq hrestEq
            cases hbk : bs.getD k false <;> simp [Own.Plain.selectOwnedVals]
        rw [hselect]
        simp only [List.zipIdx_cons, List.filterMap_cons]
        cases hbk : bs.getD k false with
        | true =>
          simp only [↓reduceIte, hshift _ hgeRest]
          exact hih
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases hk0 : keep pv k with
          | true =>
            simp only [↓reduceIte, List.filterMap_cons, Nat.sub_self, List.getElem?_cons_zero]
            rw [hshift _ hgeRest]
            have hr1 : refsIn loc (v :: Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs) =
                refsIn loc [v] + refsIn loc (Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs) := by
              cases v <;> simp [refsIn] <;> omega
            have hr2 : refsIn loc (v :: ((ps.zipIdx (k + 1)).filterMap fun (pv, idx) =>
                if bs.getD idx false then none else if keep pv idx then some idx else none).filterMap
                (fun idx => vs[idx - (k + 1)]?)) =
                refsIn loc [v] + refsIn loc (((ps.zipIdx (k + 1)).filterMap fun (pv, idx) =>
                if bs.getD idx false then none else if keep pv idx then some idx else none).filterMap
                (fun idx => vs[idx - (k + 1)]?)) := by
              cases v <;> simp [refsIn] <;> omega
            rw [hr1, hr2, hih]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hshift _ hgeRest]
            have hnoloc := hsk 0 pv v rfl rfl (by simpa using hbk) (by simpa using hk0) loc
            have hv0 : refsIn loc (v :: Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs) =
                refsIn loc (Own.Plain.selectOwnedVals (bs.drop (k + 1)) vs) := by
              cases v with
              | loc l' =>
                simp only [refsIn]
                have hne : l' ≠ loc := fun h => hnoloc (by rw [h])
                simp [hne]
              | lit _ | ctor0 _ | erased => simp [refsIn]
            rw [hv0]
            exact hih
  simpa using aux 0 pvars values hlen (by simpa using hskip)

/-! ## Section 6: Lifting `Rt.Proof.Holds` Across `instrumentFuncAtBase` -/

theorem natMap_get?_map {α β : Type} (g : α → β) :
    ∀ (m : Src.NatMap α) (k : Nat), (m.map g).get? k = (m.get? k).map g
  | .leaf, _ => rfl
  | .node v z o, k => by
    simp only [Src.NatMap.map, Src.NatMap.get?_node_eq]
    by_cases h0 : (k == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases he : (k % 2 == 0) = true
      · simp only [he, ↓reduceIte]; exact natMap_get?_map g z (k / 2)
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact natMap_get?_map g o (k / 2)

private theorem resolveTgt_shift {f off : Nat} {starts : Src.NatMap Nat} {t : Rt.Lower.Tgt} {l : Nat}
    (h : Rt.Lower.resolveTgt f off starts t = .ok l) :
    Rt.Lower.resolveTgt f (off + 2) (starts.map (· + 2)) t = .ok (l + 2) := by
  cases t with
  | loc j =>
    simp only [Rt.Lower.resolveTgt, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h
    exact Nat.add_right_comm off 2 j
  | blk b =>
    simp only [Rt.Lower.resolveTgt] at h ⊢
    rw [natMap_get?_map]
    cases hs : starts.get? b with
    | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    | some v =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl

private theorem resolveEdge_shift {f off : Nat} {starts : Src.NatMap Nat} {ed : Rt.Lower.PEdge}
    {led : Lir.Edge} (h : Rt.Lower.resolveEdge f off starts ed = .ok led) :
    Rt.Lower.resolveEdge f (off + 2) (starts.map (· + 2)) ed = .ok (Inline.relabelEdge (· + 2) led) := by
  unfold Rt.Lower.resolveEdge at h ⊢
  cases ht : Rt.Lower.resolveTgt f off starts ed.tgt with
  | error e => simp [ht, bind, Except.bind] at h
  | ok l =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [resolveTgt_shift ht]
    rfl

private theorem resolveTerm_shift {f off : Nat} {starts : Src.NatMap Nat} {tm : Rt.Lower.PTerm}
    {ltm : Lir.Term} (h : Rt.Lower.resolveTerm f off starts tm = .ok ltm) :
    Rt.Lower.resolveTerm f (off + 2) (starts.map (· + 2)) tm = .ok (Inline.relabelTerm (· + 2) ltm) := by
  cases tm with
  | jump e =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases he : Rt.Lower.resolveEdge f off starts e with
    | error err => simp [he] at h
    | ok le =>
      simp only [he, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [resolveEdge_shift he]; rfl
  | br c a b t e =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases ht : Rt.Lower.resolveEdge f off starts t with
    | error err => simp [ht] at h
    | ok lt =>
      simp only [ht] at h
      cases he : Rt.Lower.resolveEdge f off starts e with
      | error err => simp [he] at h
      | ok le =>
        simp only [he, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [resolveEdge_shift ht, resolveEdge_shift he]; rfl
  | brOvf o x a b ok ovf =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases hok : Rt.Lower.resolveEdge f off starts ok with
    | error err => simp [hok] at h
    | ok lok =>
      simp only [hok] at h
      cases hov : Rt.Lower.resolveEdge f off starts ovf with
      | error err => simp [hov] at h
      | ok lov =>
        simp only [hov, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [resolveEdge_shift hok, resolveEdge_shift hov]; rfl
  | ret a =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | tail g as =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | fail r =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | trap =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl

private theorem resolveBlock_shift {f off : Nat} {starts : Src.NatMap Nat} {b : Rt.Lower.PBlock}
    {lb : Lir.Block} (h : Rt.Lower.resolveBlock f off starts b = .ok lb) :
    Rt.Lower.resolveBlock f (off + 2) (starts.map (· + 2)) b = .ok (shiftBlock lb) := by
  unfold Rt.Lower.resolveBlock at h ⊢
  cases ht : Rt.Lower.resolveTerm f off starts b.term with
  | error e => simp [ht, bind, Except.bind] at h
  | ok lt =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [resolveTerm_shift ht]
    rfl

/-- `Rt.Proof.Holds` lifts directly across entry-guarded `instrumentFuncAtBase` by shifting `off`
and `starts` by `+2`. -/
theorem holds_instrumentFuncAtBase {l : Layout} {e : PtrEqEntry} {baseReg : Lir.VReg}
    {f : FunId} {orig : Lir.Func} {off : Nat} {starts : Src.NatMap Nat} {C : List Rt.Lower.PBlock}
    {pa pb : Lir.VReg}
    (hne : orig.blocks.isEmpty = false) (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : isLoopGuard e orig = false)
    (hH : Rt.Proof.Holds f orig off starts C) :
    Rt.Proof.Holds f (instrumentFuncAtBase l e baseReg orig) (off + 2) (starts.map (· + 2)) C := by
  obtain ⟨_, _, hk⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  intro j b hj
  obtain ⟨lb, hres, hblk⟩ := hH hj
  refine ⟨shiftBlock lb, resolveBlock_shift hres, ?_⟩
  rw [show off + 2 + j = (off + j) + 2 by omega, hk (off + j), hblk]
  rfl

private theorem resolveTgt_shiftLoop {f off : Nat} {starts : Src.NatMap Nat} {t : Rt.Lower.Tgt} {l : Nat}
    (h : Rt.Lower.resolveTgt f off starts t = .ok l)
    (hoff : 1 ≤ off) (hno0 : off = 1 → t.noLoc0 = true) :
    Rt.Lower.resolveTgt f (off + 2) (starts.map shiftLoopTarget) t = .ok (shiftLoopTarget l) := by
  cases t with
  | loc j =>
    simp only [Rt.Lower.resolveTgt, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h
    have hge2 : 2 ≤ off + j := by
      by_cases h1 : off = 1
      · have hj := hno0 h1
        cases j with
        | zero => simp [Rt.Lower.Tgt.noLoc0] at hj
        | succ _ => omega
      · omega
    simp only [shiftLoopTarget, show ¬ (off + j ≤ 1) by omega, ↓reduceIte]
    exact Nat.add_right_comm off 2 j
  | blk b =>
    simp only [Rt.Lower.resolveTgt] at h ⊢
    rw [natMap_get?_map]
    cases hs : starts.get? b with
    | none => simp [hs, throw, throwThe, MonadExceptOf.throw] at h
    | some v =>
      simp only [hs, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rfl

private theorem resolveEdge_shiftLoop {f off : Nat} {starts : Src.NatMap Nat} {ed : Rt.Lower.PEdge}
    {led : Lir.Edge} (h : Rt.Lower.resolveEdge f off starts ed = .ok led)
    (hoff : 1 ≤ off) (hno0 : off = 1 → ed.tgt.noLoc0 = true) :
    Rt.Lower.resolveEdge f (off + 2) (starts.map shiftLoopTarget) ed =
      .ok (Inline.relabelEdge shiftLoopTarget led) := by
  unfold Rt.Lower.resolveEdge at h ⊢
  cases ht : Rt.Lower.resolveTgt f off starts ed.tgt with
  | error e => simp [ht, bind, Except.bind] at h
  | ok l =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [resolveTgt_shiftLoop ht hoff hno0]
    rfl

private theorem resolveTerm_shiftLoop {f off : Nat} {starts : Src.NatMap Nat} {tm : Rt.Lower.PTerm}
    {ltm : Lir.Term} (h : Rt.Lower.resolveTerm f off starts tm = .ok ltm)
    (hoff : 1 ≤ off) (hno0 : off = 1 → tm.noLoc0 = true) :
    Rt.Lower.resolveTerm f (off + 2) (starts.map shiftLoopTarget) tm =
      .ok (Inline.relabelTerm shiftLoopTarget ltm) := by
  cases tm with
  | jump e =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases he : Rt.Lower.resolveEdge f off starts e with
    | error err => simp [he] at h
    | ok le =>
      simp only [he, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [resolveEdge_shiftLoop he hoff (fun h1 => hno0 h1)]; rfl
  | br c a b t e =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases ht : Rt.Lower.resolveEdge f off starts t with
    | error err => simp [ht] at h
    | ok lt =>
      simp only [ht] at h
      cases he : Rt.Lower.resolveEdge f off starts e with
      | error err => simp [he] at h
      | ok le =>
        simp only [he, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [resolveEdge_shiftLoop ht hoff (fun h1 => (Bool.and_eq_true _ _ |>.mp (hno0 h1)).1),
          resolveEdge_shiftLoop he hoff (fun h1 => (Bool.and_eq_true _ _ |>.mp (hno0 h1)).2)]; rfl
  | brOvf o x a b ok ovf =>
    simp only [Rt.Lower.resolveTerm, bind, Except.bind] at h ⊢
    cases hok : Rt.Lower.resolveEdge f off starts ok with
    | error err => simp [hok] at h
    | ok lok =>
      simp only [hok] at h
      cases hov : Rt.Lower.resolveEdge f off starts ovf with
      | error err => simp [hov] at h
      | ok lov =>
        simp only [hov, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [resolveEdge_shiftLoop hok hoff (fun h1 => (Bool.and_eq_true _ _ |>.mp (hno0 h1)).1),
          resolveEdge_shiftLoop hov hoff (fun h1 => (Bool.and_eq_true _ _ |>.mp (hno0 h1)).2)]; rfl
  | ret a =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | tail g as =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | fail r =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl
  | trap =>
    simp only [Rt.Lower.resolveTerm, pure, Except.pure, Except.ok.injEq] at h ⊢
    subst h; rfl

private theorem resolveBlock_shiftLoop {f off : Nat} {starts : Src.NatMap Nat} {b : Rt.Lower.PBlock}
    {lb : Lir.Block} (h : Rt.Lower.resolveBlock f off starts b = .ok lb)
    (hoff : 1 ≤ off) (hno0 : off = 1 → b.term.noLoc0 = true) :
    Rt.Lower.resolveBlock f (off + 2) (starts.map shiftLoopTarget) b = .ok (shiftLoopBlock lb) := by
  unfold Rt.Lower.resolveBlock at h ⊢
  cases ht : Rt.Lower.resolveTerm f off starts b.term with
  | error e => simp [ht, bind, Except.bind] at h
  | ok lt =>
    simp only [ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [resolveTerm_shiftLoop ht hoff hno0]
    rfl

/-- `Rt.Proof.Holds` lifts across loop-guarded `instrumentFuncAtBase` by shifting chunk start `off`
by `+2` and mapping `starts` via `shiftLoopTarget` (preserving `.blk 0 ↦ 1`!). -/
theorem holds_instrumentFuncAtBase_loop {l : Layout} {e : PtrEqEntry} {baseReg : Lir.VReg}
    {f : FunId} {orig : Lir.Func} {off : Nat} {starts : Src.NatMap Nat} {C : List Rt.Lower.PBlock}
    {pa pb : Lir.VReg}
    (hloop : isLoopGuard e orig = true) (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hH : Rt.Proof.Holds f orig off starts C)
    (hoff : 1 ≤ off) (hno0 : off = 1 → ∀ pb ∈ C, pb.term.noLoc0 = true) :
    Rt.Proof.Holds f (instrumentFuncAtBase l e baseReg orig) (off + 2)
      (starts.map shiftLoopTarget) C := by
  obtain ⟨_, _, _, hk⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  intro j b hj
  obtain ⟨lb, hres, hblk⟩ := hH hj
  refine ⟨shiftLoopBlock lb,
    resolveBlock_shiftLoop hres hoff (fun h1 => hno0 h1 b (List.mem_of_getElem? hj)), ?_⟩
  rw [show off + 2 + j = (off + j) + 2 by omega, hk (off + j) (by omega), hblk]
  rfl

/-! ## Section 7: Combined Entry Fast-Path & Reflexive Call Outcome Lemmas -/

theorem bindParams_getElem?_of_nodup :
    ∀ {ρ ρ' : Lir.Env} {ps : List Lir.VReg} {ws : List Lir.Word},
      ps.Nodup → Lir.bindParams ρ ps ws = some ρ' →
      ∀ {i : Nat} {p : Lir.VReg} {w : Lir.Word},
        ps[i]? = some p → ws[i]? = some w → ρ'[p]? = some w
  | ρ, ρ', [], [], _, _, i, _, _, hp, _ => by simp at hp
  | ρ, ρ', _ :: _, [], _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | ρ, ρ', [], _ :: _, _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | ρ, ρ', p0 :: ps, w0 :: ws, hnd, hb, i, p, w, hp, hw => by
    simp only [Lir.bindParams] at hb
    obtain ⟨hnotMem, hndRest⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hw
      subst hp hw
      have hpres : ∀ {r r' : Lir.Env} {xs : List Lir.VReg} {ys : List Lir.Word},
          p0 ∉ xs → Lir.bindParams r xs ys = some r' → r'[p0]? = r[p0]? := by
        intro r r' xs
        induction xs generalizing r r' with
        | nil =>
          intro ys _ hbp
          cases ys with
          | nil => simp only [Lir.bindParams, Option.some.injEq] at hbp; subst hbp; rfl
          | cons _ _ => simp [Lir.bindParams] at hbp
        | cons x xs' ihx =>
          intro ys hnm hbp
          cases ys with
          | nil => simp [Lir.bindParams] at hbp
          | cons y ys' =>
            simp only [Lir.bindParams] at hbp
            have hne : x ≠ p0 := fun h => hnm (by rw [h]; exact List.mem_cons_self)
            have hnm' : p0 ∉ xs' := fun h => hnm (List.mem_cons_of_mem _ h)
            rw [ihx hnm' hbp]
            simp [Std.HashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hne]
      rw [hpres hnotMem hb]
      simp
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hp hw
      exact bindParams_getElem?_of_nodup hndRest hb hp hw

theorem drop_eq_pair_getElem? {α : Type} {xs : List α} {k : Nat} (hlen : xs.length = k + 2) :
    ∃ a b, xs.drop k = [a, b] ∧ xs[k]? = some a ∧ xs[k + 1]? = some b := by
  have hk0 : k < xs.length := by omega
  have hk1 : k + 1 < xs.length := by omega
  refine ⟨xs[k], xs[k + 1], ?_, List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hk1⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    have hlt : i < 2 := by simpa using hi2
    cases i with
    | zero => simp [List.getElem_drop]
    | succ i' =>
      cases i' with
      | zero => simp [List.getElem_drop]
      | succ _ => omega

theorem take_append_pair {α : Type} {xs : List α} {k : Nat} {a b : α}
    (hlen : xs.length = k + 2) (ha : xs[k]? = some a) (hb : xs[k + 1]? = some b) :
    xs.take k ++ [a, b] = xs := by
  obtain ⟨a', b', hdrop, ha', hb'⟩ := drop_eq_pair_getElem? hlen
  have haEq : a' = a := Option.some.inj (ha'.symm.trans ha)
  have hbEq : b' = b := Option.some.inj (hb'.symm.trans hb)
  subst haEq hbEq
  rw [← hdrop, List.take_append_drop]

/-- Combined reflexive FIR outcome lemma: for any clock `clock`, a certified reflexive call on
identical values either returns `.ok (.ctor trueInfo [])`, returns `.timeout` with
`clock < ptrClockScale F cert regionBytes` (so `clock / ptrClockScale = 0`), or is `.stuck`. -/
theorem evalCall_refl_or_timeout {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {cand : PtrEqCand} {fd : Fir.Fun} {trueInfo : Fir.CtorInfo}
    {logical : List Fir.Val} {v₁ v₂ : Fir.Val} {regionBytes clock : Nat}
    (hchk : Fir.Shape.Checked F cert)
    (hcand : cand ∈ discoverPtrEqCandsCtorBounded F cert)
    (hnoMeas : cand.natMeasure = false)
    (hctors : programCtorsTableOk F = true)
    (_hfun : F.fun? cand.fid = some fd)
    (hlen : fd.params.length = cand.prefixLen + 2)
    (hci : F.ctorInfo? cand.trueCtor = some trueInfo)
    (hneArr : cand.trueCtor ≠ .arr)
    (hlogLen : logical.length = fd.params.length)
    (hvalsOk : Fir.Shape.ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params logical)
    (hvalsCtors : ∀ v ∈ logical, FirValCtorsOk F v)
    (hv1 : logical[cand.prefixLen]? = some v₁)
    (hv2 : logical[cand.prefixLen + 1]? = some v₂)
    (hveq : v₁ = v₂)
    (hdepth : ctorDepth v₁ ≤ 1 + regionBytes) :
    Fir.evalCall F clock cand.fid logical = .ok (.ctor trueInfo []) ∨
    (Fir.evalCall F clock cand.fid logical = .timeout ∧
      clock < ptrClockScale F cert regionBytes) ∨
    Fir.evalCall F clock cand.fid logical = .stuck := by
  subst hveq
  have hcheck := discoverPtrEqCandsCtorBounded_sound F cert
  have hlogEq : logical.take cand.prefixLen ++ [v₁, v₁] = logical :=
    take_append_pair (hlogLen.trans hlen) hv1 hv2
  have hprefLen : (logical.take cand.prefixLen).length = cand.prefixLen := by
    rw [List.length_take]; omega
  obtain ⟨k, hkLe, hcallK⟩ := evalCall_refl_exact hchk hctors hcheck hcand hnoMeas hci hneArr hprefLen
    (hlogEq.symm ▸ hvalsOk) (hlogEq.symm ▸ hvalsCtors) (FirValKeyEq.refl v₁)
  rw [hlogEq] at hcallK
  have hltScale : k < ptrClockScale F cert regionBytes :=
    Nat.lt_of_le_of_lt hkLe (ptrClockScale_gt_budget (fun h => by rw [h] at hcand; cases hcand) hdepth)
  rcases hcallK with hokK | hstK
  · cases hres : Fir.evalCall F clock cand.fid logical with
    | timeout =>
      by_cases hlt : clock < ptrClockScale F cert regionBytes
      · exact .inr (.inl ⟨rfl, hlt⟩)
      · exfalso
        have hge : k ≤ clock := by omega
        have hok := FirFacts.evalCall_mono F hokK hge
        rw [hres] at hok; cases hok
    | ok _ | trap | resource _ | stuck =>
      have h1 := Fir.evalCall_agrees F (Nat.le_max_left clock k) cand.fid logical
        (by rw [hres]; intro h; cases h)
      have h2 := FirFacts.evalCall_mono F hokK (Nat.le_max_right clock k)
      rw [h2] at h1
      exact .inl (hres.symm.trans h1.symm)
  · cases hres : Fir.evalCall F clock cand.fid logical with
    | timeout =>
      by_cases hlt : clock < ptrClockScale F cert regionBytes
      · exact .inr (.inl ⟨rfl, hlt⟩)
      · exfalso
        have hge : k ≤ clock := by omega
        have hst := FirFacts.evalCall_stuck_mono F hstK hge
        rw [hres] at hst; cases hst
    | ok _ | trap | resource _ | stuck =>
      have h1 := Fir.evalCall_agrees F (Nat.le_max_left clock k) cand.fid logical
        (by rw [hres]; intro h; cases h)
      have h2 := FirFacts.evalCall_stuck_mono F hstK (Nat.le_max_right clock k)
      rw [h2] at h1
      exact .inr (.inr (hres.symm.trans h1.symm))

/-- Combined word-equality FIR outcome lemma covering BOTH `.data d` (`dataWordInj`) AND
shape-independent `entryCaseWordInj`. -/
theorem evalCall_refl_or_timeout_of_wordInj {nc : Bool} {F : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {cand : PtrEqCand} {fd : Fir.Fun} {pa pb : Var} {trueInfo : Fir.CtorInfo}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {logical : List Fir.Val} {rv₁ rv₂ : RVal} {v₁ v₂ : Fir.Val} {w : Lir.Word}
    {regionBytes clock : Nat}
    (ready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hchk : Fir.Shape.Checked F cert)
    (hcand : cand ∈ discoverPtrEqCandsCtorBounded F cert)
    (hnoMeas : cand.natMeasure = false)
    (hctors : programCtorsTableOk F = true)
    (hfun : F.fun? cand.fid = some fd)
    (hlen : fd.params.length = cand.prefixLen + 2)
    (hdrop : (fd.params.map Prod.fst).drop cand.prefixLen = [pa, pb])
    (hci : F.ctorInfo? cand.trueCtor = some trueInfo)
    (hneArr : cand.trueCtor ≠ .arr)
    (hlogLen : logical.length = fd.params.length)
    (hvalsOk : Fir.Shape.ValsOk cert Fir.Shape.arrEnc (cert.fn cand.fid).params logical)
    (hvalsCtors : ∀ v ∈ logical, FirValCtorsOk F v)
    (hv1 : logical[cand.prefixLen]? = some v₁)
    (hv2 : logical[cand.prefixLen + 1]? = some v₂)
    (hden₁ : Own.Proof.Den H rv₁ v₁) (hden₂ : Own.Proof.Den H rv₂ v₂)
    (hctor₁ : ∀ c, rv₁ = .ctor0 c → c.key ≠ .arr →
      F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag)
    (hctor₂ : ∀ c, rv₂ = .ctor0 c → c.key ≠ .arr →
      F.ctorInfo? c.key = some c ∧ c.fieldless = true ∧ c.tag ≤ Rt.maxTag)
    (hw₁ : valueWord addresses rv₁ = some w) (hw₂ : valueWord addresses rv₂ = some w)
    (hwordInj :
      (∃ d, ValOk cert arrEnc (.data d) v₁ ∧ ValOk cert arrEnc (.data d) v₂ ∧
        dataWordInj F cert d = true) ∨
      entryCaseWordInj F fd pa pb = true)
    (hdepth : ctorDepth v₁ ≤ 1 + regionBytes) :
    Fir.evalCall F clock cand.fid logical = .ok (.ctor trueInfo []) ∨
    (Fir.evalCall F clock cand.fid logical = .timeout ∧
      clock < ptrClockScale F cert regionBytes) ∨
    Fir.evalCall F clock cand.fid logical = .stuck := by
  rcases hwordInj with ⟨d, hval₁, hval₂, hinj⟩ | hentry
  · have hveq : v₁ = v₂ :=
      fir_eq_of_word_eq ready hinj hden₁ hden₂ hval₁ hval₂
        (fun c hc hne => ⟨(hctor₁ c hc hne).1, (hctor₁ c hc hne).2.2⟩)
        (fun c hc hne => ⟨(hctor₂ c hc hne).1, (hctor₂ c hc hne).2.2⟩)
        hw₁ hw₂
    exact evalCall_refl_or_timeout hchk hcand hnoMeas hctors hfun hlen hci hneArr hlogLen
      hvalsOk hvalsCtors hv1 hv2 hveq hdepth
  · cases clock with
    | zero =>
      refine .inr (.inl ⟨?_, Nat.lt_of_lt_of_le (Nat.zero_lt_one) (ptrClockScale_pos F cert regionBytes)⟩)
      rw [Fir.evalCall_of F 0 hfun]
      simp only [Fir.callFun, hlogLen, ↓reduceIte, Sem.later]
    | succ clock' =>
      have hnd := checkReflEqProgramCtorBounded_paramsNodup
        (discoverPtrEqCandsCtorBounded_sound F cert) hcand hfun
      rcases fir_eq_or_stuck_of_entryCaseWordInj (clock := clock') ready hfun hlen hdrop hnd hentry
          hlogLen hv1 hv2 hden₁ hden₂ hctor₁ hctor₂ hw₁ hw₂ with hveq | hst
      · exact evalCall_refl_or_timeout hchk hcand hnoMeas hctors hfun hlen hci hneArr hlogLen
          hvalsOk hvalsCtors hv1 hv2 hveq hdepth
      · exact .inr (.inr hst)

/-- Shared release-and-return fast-path execution starting at fast block `lbl` holding `decStmts`
over register list `ps` with dummy destination base `decBase`. -/
private theorem ptrEq_decBlock_star {nc : Bool} {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {decBase : Lir.VReg} {f : FunId} {fn : Lir.Func} {lbl : Lir.Label}
    {ps : List Lir.VReg} {values : List RVal} {words : List Lir.Word}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {ext : Nat → Nat} {priv : Nat → Prop} {ownedVals : List RVal}
    {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {prior env : Lir.Env} {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some fn)
    (hblk : fn.blocks[lbl]? = some
      { params := []
        body := (decStmts l.decWrapper decBase ps e.ownedTaggedIdx).toArray
        term := .ret [.imm (Rt.ctor0Word e.trueTag)]
        cold := true })
    (hwrap : lp.funcs[l.decWrapper]? = some (decrementWrapper l.decProc))
    (hproc : lp.funcs[l.decProc]? = some Rt.Rc.Gen.decArr)
    (hnodup : ps.Nodup)
    (hbase : ∀ p ∈ ps, p < decBase)
    (hlenV : values.length = ps.length)
    (hlenW : words.length = ps.length)
    (hidxBound : ∀ idx ∈ e.ownedTaggedIdx, idx < ps.length)
    (hbind : Lir.bindParams prior ps words = some env)
    (htagged : ∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
      values[idx]? = some v → words[idx]? = some u → valueWord addresses v = some u)
    (hrefs : ∀ loc, refsIn loc ownedVals = refsIn loc (e.ownedTaggedIdx.filterMap fun idx => values[idx]?))
    (hpriv : ∀ v ∈ values, ∀ loc, priv loc → v ≠ .loc loc)
    (ready : UnifiedAllocatorReady H addresses mem
      (fun loc => ext loc + refsIn loc ownedVals) context base bump limit slots lists)
    (hok : HeapOk H)
    (hiso : Own.Plain.IsoClosed H priv) :
    ∃ H' mem' slots' lists' cost retFrame,
      dropAll H (e.ownedTaggedIdx.filterMap fun idx => values[idx]?) = some H' ∧
      H'.size = H.size ∧
      UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' ∧
      HeapOk H' ∧
      Own.Plain.ReachablePreserved H H' ext ∧
      Own.Plain.PrivPreserved H H' priv ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
        ∃ rc0, H.cell? loc = some (.live rc0 m b)) ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := f, label := lbl, pos := 0, env } :: callers } cost
        { mem := mem', ctx := context, stack := retFrame :: callers } ∧
      Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag) := by
  let items : List (Lir.VReg × RVal × Lir.Word) :=
    e.ownedTaggedIdx.filterMap fun idx =>
      match ps[idx]?, values[idx]?, words[idx]? with
      | some p, some v, some u => some (p, v, u)
      | _, _, _ => none
  have hvalsEq : (e.ownedTaggedIdx.filterMap fun idx => values[idx]?) =
      items.map (fun it => it.2.1) := by
    have aux : ∀ (idxs : List Nat), (∀ idx ∈ idxs, idx < ps.length) →
        (idxs.filterMap fun idx => values[idx]?) =
        (idxs.filterMap fun idx =>
          match ps[idx]?, values[idx]?, words[idx]? with
          | some p, some v, some u => some (p, v, u)
          | _, _, _ => none).map (fun it => it.2.1) := by
      intro idxs
      induction idxs with
      | nil => intro _; rfl
      | cons idx rest ih =>
        intro hbd
        have hlt := hbd idx List.mem_cons_self
        have hp := List.getElem?_eq_getElem hlt
        have hv := List.getElem?_eq_getElem (by omega : idx < values.length)
        have hw := List.getElem?_eq_getElem (by omega : idx < words.length)
        simp only [List.filterMap_cons, hp, hv, hw, List.map_cons]
        exact congrArg (values[idx] :: ·) (ih fun x hx => hbd x (List.mem_cons_of_mem _ hx))
    exact aux e.ownedTaggedIdx hidxBound
  let blkF : Lir.Block :=
    { body := (decStmts l.decWrapper decBase ps e.ownedTaggedIdx).toArray
      term := .ret [.imm (Rt.ctor0Word e.trueTag)]
      cold := true }
  have hdecStmtsEq : decStmts l.decWrapper decBase ps e.ownedTaggedIdx =
      items.zipIdx.map fun (it, k) => Lir.Stmt.call [decBase + k] l.decWrapper [.v it.1] := by
    have aux : ∀ (idxs : List Nat) (k0 : Nat), (∀ idx ∈ idxs, idx < ps.length) →
        ((idxs.zipIdx k0).filterMap fun (idx, k) =>
          (ps[idx]?).map fun p => Lir.Stmt.call [decBase + k] l.decWrapper [.v p]) =
        ((idxs.filterMap fun idx =>
          match ps[idx]?, values[idx]?, words[idx]? with
          | some p, some v, some u => some (p, v, u)
          | _, _, _ => none).zipIdx k0).map fun (it, k) =>
          Lir.Stmt.call [decBase + k] l.decWrapper [.v it.1] := by
      intro idxs
      induction idxs with
      | nil => intro _ _; rfl
      | cons idx rest ih =>
        intro k0 hbd
        have hlt := hbd idx List.mem_cons_self
        have hp := List.getElem?_eq_getElem hlt
        have hv := List.getElem?_eq_getElem (by omega : idx < values.length)
        have hw := List.getElem?_eq_getElem (by omega : idx < words.length)
        simp only [List.zipIdx_cons, List.filterMap_cons, hp, hv, hw, Option.map_some, List.map_cons]
        exact congrArg (_ :: ·) (ih (k0 + 1) fun x hx => hbd x (List.mem_cons_of_mem _ hx))
    exact aux e.ownedTaggedIdx 0 hidxBound
  have hstmts : ∀ i (hi : i < items.length),
      let p := (items[i]'hi).1
      blkF.body[0 + i]? = some (.call [decBase + (0 + i)] l.decWrapper [.v p]) := by
    intro i hi
    simp only [blkF, hdecStmtsEq, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_zipIdx, List.getElem?_eq_getElem hi]
    rfl
  have hitems : ∀ item ∈ items, item.1 < decBase ∧ env[item.1]? = some item.2.2 ∧
      valueWord addresses item.2.1 = some item.2.2 := by
    intro item hm
    obtain ⟨idx, hidxM, hmatch⟩ := List.mem_filterMap.mp hm
    have hlt := hidxBound idx hidxM
    have hp := List.getElem?_eq_getElem hlt
    have hv := List.getElem?_eq_getElem (by omega : idx < values.length)
    have hw := List.getElem?_eq_getElem (by omega : idx < words.length)
    simp only [hp, hv, hw, Option.some.injEq] at hmatch
    subst hmatch
    exact ⟨hbase _ (List.getElem_mem hlt),
      bindParams_getElem?_of_nodup hnodup hbind hp hw,
      htagged idx hidxM _ _ hv hw⟩
  have hprivItems : ∀ item ∈ items, ∀ loc, priv loc → item.2.1 ≠ .loc loc := by
    intro item hm loc hpl
    obtain ⟨idx, hidxM, hmatch⟩ := List.mem_filterMap.mp hm
    have hlt := hidxBound idx hidxM
    have hp := List.getElem?_eq_getElem hlt
    have hv := List.getElem?_eq_getElem (by omega : idx < values.length)
    have hw := List.getElem?_eq_getElem (by omega : idx < words.length)
    simp only [hp, hv, hw, Option.some.injEq] at hmatch
    subst hmatch
    exact hpriv _ (List.getElem_mem (by omega : idx < values.length)) loc hpl
  have hreadyItems : UnifiedAllocatorReady H addresses mem
      (fun loc => ext loc + refsIn loc (items.map fun it => it.2.1))
      context base bump limit slots lists :=
    ready.congr_external (funext fun loc => by rw [hrefs loc, hvalsEq])
  obtain ⟨H', mem', slots', lists', cost, env', hdropAll, hsz, ready', hok', hreach',
      hpriv', hak', hback', hloop⟩ :=
    ptrEq_decLoop_run (pos := 0) (k0 := 0) hfn hblk hwrap hproc callers
      hstmts hitems hprivItems hreadyItems hok hiso
  have hposEq : 0 + items.length = blkF.body.size := by
    simp [blkF, hdecStmtsEq]
  refine ⟨H', mem', slots', lists', cost,
    { fn := f, label := lbl, pos := 0 + items.length, env := env' },
    by rw [hvalsEq]; exact hdropAll, hsz, ready', hok', hreach', hpriv', hak', hback', hloop, ?_⟩
  exact ⟨rfl, fn, blkF, .imm (Rt.ctor0Word e.trueTag), hfn, hblk, hposEq, rfl, rfl⟩

/-- Execute the loop-header Block `1 → 2 → decStmts → ret` fast path of a loop-guarded
`PtrEq`-instrumented function when `words[e.prefixLen]? = some w` and
`words[e.prefixLen + 1]? = some w` (used by BOTH function entry and self-tail-call backedges!). -/
theorem ptrEq_loopFastPath_star {nc : Bool} {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {baseReg : Lir.VReg} {f : FunId} {orig : Lir.Func}
    {values : List RVal} {words : List Lir.Word} {w : Lir.Word}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {ext : Nat → Nat} {priv : Nat → Prop} {ownedVals : List RVal}
    {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {prior env1 : Lir.Env} {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some (instrumentFuncAtBase l e baseReg orig))
    (hwrap : lp.funcs[l.decWrapper]? = some (decrementWrapper l.decProc))
    (hproc : lp.funcs[l.decProc]? = some Rt.Rc.Gen.decArr)
    (hloop : isLoopGuard e orig = true)
    (hlenP : orig.params.length = e.prefixLen + 2)
    (hlenV : values.length = orig.params.length)
    (hlenW : words.length = orig.params.length)
    (hidxBound : ∀ idx ∈ e.ownedTaggedIdx, idx < orig.params.length)
    (hbind : Lir.bindParams prior ((List.range orig.params.length).map (baseReg + ·)) words = some env1)
    (hwa : words[e.prefixLen]? = some w)
    (hwb : words[e.prefixLen + 1]? = some w)
    (htagged : ∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
      values[idx]? = some v → words[idx]? = some u → valueWord addresses v = some u)
    (hrefs : ∀ loc, refsIn loc ownedVals = refsIn loc (e.ownedTaggedIdx.filterMap fun idx => values[idx]?))
    (hpriv : ∀ v ∈ values, ∀ loc, priv loc → v ≠ .loc loc)
    (ready : UnifiedAllocatorReady H addresses mem
      (fun loc => ext loc + refsIn loc ownedVals) context base bump limit slots lists)
    (hok : HeapOk H)
    (hiso : Own.Plain.IsoClosed H priv) :
    ∃ H' mem' slots' lists' cost retFrame,
      dropAll H (e.ownedTaggedIdx.filterMap fun idx => values[idx]?) = some H' ∧
      H'.size = H.size ∧
      UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' ∧
      HeapOk H' ∧
      Own.Plain.ReachablePreserved H H' ext ∧
      Own.Plain.PrivPreserved H H' priv ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
        ∃ rc0, H.cell? loc = some (.live rc0 m b)) ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := { fn := f, label := 1, pos := 0, env := env1 } :: callers } cost
        { mem := mem', ctx := context, stack := retFrame :: callers } ∧
      Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag) := by
  obtain ⟨pa, pb, hdrop, _, _⟩ := drop_eq_pair_getElem? hlenP
  obtain ⟨_, _, h2, _⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  let gparams := (List.range orig.params.length).map (baseReg + ·)
  have hgpLen : gparams.length = orig.params.length := by simp [gparams]
  have hgpNd : gparams.Nodup :=
    List.Pairwise.map _ (fun a b h heq => h (by simp at heq; omega)) List.nodup_range
  have hgpBound : ∀ p ∈ gparams, p < baseReg + orig.params.length := by
    intro p hp
    simp only [gparams, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact Nat.add_lt_add_left hk baseReg
  have hgaGp : gparams[e.prefixLen]? = some (baseReg + e.prefixLen) := by
    simp [gparams, show e.prefixLen < orig.params.length by omega]
  have hgbGp : gparams[e.prefixLen + 1]? = some (baseReg + e.prefixLen + 1) := by
    simp [gparams, show e.prefixLen + 1 < orig.params.length by omega, Nat.add_assoc]
  have hgaEnv : env1[baseReg + e.prefixLen]? = some w :=
    bindParams_getElem?_of_nodup hgpNd hbind hgaGp hwa
  have hgbEnv : env1[baseReg + e.prefixLen + 1]? = some w :=
    bindParams_getElem?_of_nodup hgpNd hbind hgbGp hwb
  have hbr := ptrEq_loop_guard_branch_eq hfn hloop hdrop hgaEnv hgbEnv
    (mem := mem) (ctx := context) (callers := callers)
  obtain ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
      hpriv', hak', hback', hdec, hret⟩ :=
    ptrEq_decBlock_star (lbl := 2) (decBase := baseReg + orig.params.length) (ps := gparams)
      hfn h2 hwrap hproc hgpNd hgpBound (by rw [hgpLen]; exact hlenV)
      (by rw [hgpLen]; exact hlenW) (fun idx hi => by rw [hgpLen]; exact hidxBound idx hi)
      hbind htagged hrefs hpriv ready hok hiso
  exact ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
    hpriv', hak', hback', by simpa using hbr.trans hdec, hret⟩

/-- Execute the entire entry fast path of a `PtrEq`-instrumented function (either Block `0 → 1`
entry guard or Block `0 → 1 → 2` loop-header guard) when `words[e.prefixLen]? = some w` and
`words[e.prefixLen + 1]? = some w`, landing at a returning frame `retFrame` satisfying
`Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag)`. -/
theorem ptrEq_fastPath_star {nc : Bool} {lp : Lir.Program} {l : Layout} {e : PtrEqEntry}
    {baseReg : Lir.VReg} {f : FunId} {orig : Lir.Func}
    {values : List RVal} {words : List Lir.Word} {w : Lir.Word}
    {H : Heap nc} {addresses : AddressMap} {mem : X86.Memory}
    {ext : Nat → Nat} {priv : Nat → Prop} {ownedVals : List RVal}
    {context base bump limit : Lir.Word}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    {callee : Lir.Frame} {callers : List Lir.Frame}
    (hfn : lp.funcs[f]? = some (instrumentFuncAtBase l e baseReg orig))
    (hwrap : lp.funcs[l.decWrapper]? = some (decrementWrapper l.decProc))
    (hproc : lp.funcs[l.decProc]? = some Rt.Rc.Gen.decArr)
    (hne : orig.blocks.isEmpty = false)
    (hlenP : orig.params.length = e.prefixLen + 2)
    (hnodup : orig.params.Nodup)
    (hbase : ∀ p ∈ orig.params, p < baseReg)
    (hlenV : values.length = orig.params.length)
    (hlenW : words.length = orig.params.length)
    (hidxBound : ∀ idx ∈ e.ownedTaggedIdx, idx < orig.params.length)
    (henter : Lir.enter lp f words = some callee)
    (hwa : words[e.prefixLen]? = some w)
    (hwb : words[e.prefixLen + 1]? = some w)
    (htagged : ∀ idx ∈ e.ownedTaggedIdx, ∀ v u,
      values[idx]? = some v → words[idx]? = some u → valueWord addresses v = some u)
    (hrefs : ∀ loc, refsIn loc ownedVals = refsIn loc (e.ownedTaggedIdx.filterMap fun idx => values[idx]?))
    (hpriv : ∀ v ∈ values, ∀ loc, priv loc → v ≠ .loc loc)
    (ready : UnifiedAllocatorReady H addresses mem
      (fun loc => ext loc + refsIn loc ownedVals) context base bump limit slots lists)
    (hok : HeapOk H)
    (hiso : Own.Plain.IsoClosed H priv) :
    ∃ H' mem' slots' lists' cost retFrame,
      dropAll H (e.ownedTaggedIdx.filterMap fun idx => values[idx]?) = some H' ∧
      H'.size = H.size ∧
      UnifiedAllocatorReady H' addresses mem' ext context base bump limit slots' lists' ∧
      HeapOk H' ∧
      Own.Plain.ReachablePreserved H H' ext ∧
      Own.Plain.PrivPreserved H H' priv ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      (∀ loc rc m b, H'.cell? loc = some (.live rc m b) →
        ∃ rc0, H.cell? loc = some (.live rc0 m b)) ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context, stack := callee :: callers } cost
        { mem := mem', ctx := context, stack := retFrame :: callers } ∧
      Rt.Proof.RetAt lp retFrame (Rt.ctor0Word e.trueTag) := by
  obtain ⟨pa, pb, hdrop, hpaP, hpbP⟩ := drop_eq_pair_getElem? hlenP
  simp only [Lir.enter, hfn, bind, Option.bind, instrumentFuncAtBase_params] at henter
  cases hbind : Lir.bindParams {} orig.params words with
  | none => simp [hbind] at henter
  | some env =>
    simp only [hbind, Option.some.injEq] at henter
    subst callee
    cases hloop : isLoopGuard e orig with
    | false =>
      obtain ⟨_, h1, _⟩ := instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hloop
      have hpaEnv : env[pa]? = some w := bindParams_getElem?_of_nodup hnodup hbind hpaP hwa
      have hpbEnv : env[pb]? = some w := bindParams_getElem?_of_nodup hnodup hbind hpbP hwb
      have hbr := ptrEq_guard_branch_eq hfn hne hdrop hloop hpaEnv hpbEnv
        (mem := mem) (ctx := context) (callers := callers)
      obtain ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
          hpriv', hak', hback', hdec, hret⟩ :=
        ptrEq_decBlock_star (lbl := 1) (decBase := baseReg) (ps := orig.params)
          hfn h1 hwrap hproc hnodup hbase hlenV hlenW hidxBound hbind htagged hrefs hpriv
          ready hok hiso
      exact ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
        hpriv', hak', hback', by simpa using hbr.trans hdec, hret⟩
    | true =>
      obtain ⟨h0, h1, _, _⟩ := instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
      let gparams := (List.range orig.params.length).map (baseReg + ·)
      obtain ⟨env1, hbind1⟩ := Rt.Proof.bindParams_some env (ps := gparams) (ws := words)
        (by simp [gparams, hlenW])
      have hjmp : Sem.Star (Lir.semStep lp)
          { mem, ctx := context, stack := { fn := f, label := 0, pos := 0, env } :: callers } 0
          { mem, ctx := context, stack := { fn := f, label := 1, pos := 0, env := env1 } :: callers } := by
        have hstep := Lir.jump_at (p := lp) (mem := mem) (ctx := context) (rest := callers)
          (fn := f) (L := 0) (pos := 0) (ρ := env)
          (e := ⟨1, orig.params.map .v⟩) (vals := words) (ρ' := env1)
          hfn h0 rfl rfl (Rt.Proof.evalArgs_bindParams hnodup hbind) h1 hbind1
        have hfwd : decide (1 ≤ 0) = false := rfl
        rw [hfwd] at hstep
        exact Lir.star_of_step (by simpa [Lir.atState] using hstep)
      obtain ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
          hpriv', hak', hback', hfast, hret⟩ :=
        ptrEq_loopFastPath_star hfn hwrap hproc hloop hlenP hlenV hlenW hidxBound hbind1
          hwa hwb htagged hrefs hpriv ready hok hiso
      exact ⟨H', mem', slots', lists', cost, retFrame, hdropAll, hsz, ready', hok', hreach',
        hpriv', hak', hback', by simpa using hjmp.trans hfast, hret⟩

end IxCC.Cfg.Rc.PtrEq
