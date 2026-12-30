import IxCC.Cfg.Rc.Proof.Array.CellsRcUniqResult
import IxCC.Cfg.Rc.Proof.Array.CellsRcReuse
import IxCC.Cfg.Rc.Proof.Array.ReuseSteps

/-! # `reset` in the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

In the consumed program a `reset s x ctor fields uniq` is the call
`.bind slot (.fir (.call g [.var x, .lit (.nat mask)]))` of the reset wrapper `g` of `ctor`
(`ArrayNative.consume`), whose operand and slot registers are tagged. The call step is
`cells_reset_step`; the model's step is `Own.Plain.reset_step`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)
open IxCC.Cfg.Rc.NatCells.PackedLits (NewBodies)

/-! ## The marker and its consumed form -/

/-- The consumed form of a `reset` marker, in either mode: the call of the reset wrapper of the
`ci`-th constructor on tagged operand and slot registers. -/
theorem cellsConsume_reset {P : Program} {l : Layout} {L : Raw.ArrLayout}
    {f slotReg x ci mask : Nat} {uniq natCells : Bool} {out : Cfg.Instr}
    {uniqSets : ArrayUniq.ProgramUniqSets}
    (hc : ArrayNative.consume P l L f (resetMarker P.base.size slotReg x ci mask uniq) uniqSets
      true natCells = .ok out) :
    ∃ c, l.ctors[ci]? = some c ∧ c.key ≠ .arr ∧ c.tag ≤ Rt.maxTag ∧ c.arity ≤ Rt.maxFields ∧
      L.varWidth f slotReg = none ∧ L.varWidth f x = none ∧
      (natCells = true → ((L.cert.fn f).var slotReg).le (.natLt (2 ^ 63)) = false) ∧
      out = .bind slotReg (.fir (.call (if uniq then ArrayNative.arrResetUWrapper l ci
        else ArrayNative.arrResetWrapper l ci) [.var x, .lit (.nat mask)])) := by
  have hnotRes : reserved P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = false :=
    by simp [resetMarker, reserved]
  have hru : isReuseOp P.base.size (resetMarker P.base.size slotReg x ci mask uniq) = true :=
    isReuseOp_resetMarker ..
  have hdecR : decodeReset P.base.size (resetMarker P.base.size slotReg x ci mask uniq) =
      some (slotReg, x, ci, mask, uniq) := by
    cases uniq <;> simp [resetMarker, decodeReset]
  have hdecU : decodeReuse P.base.size (resetMarker P.base.size slotReg x ci mask uniq) =
      none := by
    simp [resetMarker, decodeReuse]
  simp only [ArrayNative.consume, hnotRes, hru, hdecR, hdecU, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure] at hc
  cases hci : l.ctors[ci]? with
  | none => simp [hci, throw, throwThe, MonadExceptOf.throw] at hc
  | some c =>
    simp only [hci] at hc
    by_cases harr : (c.key == .arr) = true
    · simp [harr, throw, throwThe, MonadExceptOf.throw] at hc
    · simp only [harr, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases htag : c.tag > Rt.maxTag
      · simp [htag, throw, throwThe, MonadExceptOf.throw] at hc
      · simp only [htag, ↓reduceIte] at hc
        by_cases har : c.arity > Rt.maxFields
        · simp [har, throw, throwThe, MonadExceptOf.throw] at hc
        · simp only [har, ↓reduceIte] at hc
          by_cases hraw : ((L.varWidth f slotReg).isSome || (L.varWidth f x).isSome) = true
          · simp [hraw, throw, throwThe, MonadExceptOf.throw] at hc
          · simp only [hraw, Bool.false_eq_true, ↓reduceIte] at hc
            simp only [Bool.or_eq_true, not_or] at hraw
            have hw1 : L.varWidth f slotReg = none := by
              cases hw : L.varWidth f slotReg with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.1
            have hw2 : L.varWidth f x = none := by
              cases hw : L.varWidth f x with
              | none => rfl
              | some _ => exact absurd (by simp [hw]) hraw.2
            cases natCells with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
              exact ⟨c, rfl, by simpa using harr, by omega, by omega, hw1, hw2,
                (fun h => by cases h), hc.symm⟩
            | true =>
              simp only [↓reduceIte] at hc
              cases h63 : ((L.cert.fn f).var slotReg).le (.natLt (2 ^ 63)) with
              | true => simp [h63, throw, throwThe, MonadExceptOf.throw] at hc
              | false =>
                simp only [h63, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hc
                exact ⟨c, rfl, by simpa using harr, by omega, by omega, hw1, hw2,
                  (fun _ => rfl), hc.symm⟩

/-- A constructor-reuse runtime wrapper's call takes and returns tagged words. -/
theorem cellsTablesOf_reuse_abi (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g : Nat}
    (hge : ArrayNative.arrReuseBase (layoutOf P) ≤ g) :
    (∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths g 0, w = none) ∧
    (cellsTablesOf F P pairs slow).retWidth g = none := by
  have hgeSrc : P.base.size ≤ g := by
    simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init, Layout.incProc,
      layoutOf] at hge
    omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hgeSrc,
    cellsTablesOf_retWidth_ge F P pairs slow hgeSrc, (arrRawTablesOf_reuse_abi F P pairs hge).1,
    (arrRawTablesOf_reuse_abi F P pairs hge).2]
  exact ⟨(fun _ h => nomatch h), rfl⟩

/-! ## The model's `reset` -/

theorem reset_ofOption_map_ok {nc : Bool} {o : Option (Own.Heap nc)} {a v : Own.RVal}
    {H' : Own.Heap nc}
    (h : Sem.Result.ofOption (o.map (a, ·)) = .ok (v, H')) : o = some H' ∧ v = a := by
  cases o <;> simp_all [Sem.Result.ofOption]

/-- Every live cell after a `reset` was live before with the same body, or is the reset shell. -/
theorem evalResetMask_new {ρ : Own.Env} {H H' : Own.Heap true} {x : Fir.Var}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal}
    (he : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    NewBodies H H' (Eq (Own.Plain.resetShell ctor)) := by
  unfold Own.Plain.evalResetMask at he
  split at he
  · cases he
  split at he
  · cases he
  · split at he
    · split at he
      · next hr =>
        exact (NewBodies.reuseCell rfl hr).trans
          (NewBodies.of_kept (Own.Plain.dropAll_kept _ _ (reset_ofOption_map_ok he).1))
      · cases he
    · split at he
      · cases he
      · dsimp only at he
        split at he
        · next hi =>
          exact (NewBodies.of_kept (Own.Plain.incList_kept hi)).trans
            (NewBodies.of_kept (Own.Plain.dropAll_kept _ _ (reset_ofOption_map_ok he).1))
        · cases he
    · cases he
  · split at he
    · cases he
    · simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨_, rfl⟩ := he
      exact NewBodies.refl _ _

/-- A `reset`'s slot value is bounded by the heap it leaves. -/
theorem evalResetMask_bounded {ρ : Own.Env} {H H' : Own.Heap true} {x : Fir.Var}
    {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal}
    (he : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    Own.Plain.Bounded H'.size sv := by
  unfold Own.Plain.evalResetMask at he
  split at he
  · cases he
  split at he
  · cases he
  · split at he
    · next hc =>
      split at he
      · next hr =>
        obtain ⟨hd, rfl⟩ := reset_ofOption_map_ok he
        obtain ⟨rfl, rfl⟩ := Own.Rc.reuseCell_of_some hc hr
        show H.size < H'.size
        rw [dropAll_size _ _ hd, Own.Rc.reusedHeap_size]
        omega
      · cases he
    · split at he
      · cases he
      · dsimp only at he
        split at he
        · obtain ⟨_, rfl⟩ := reset_ofOption_map_ok he
          trivial
        · cases he
    · cases he
  · split at he
    · cases he
    · simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      trivial

/-! ## The frame at a `reset` -/

/-- The frame at a `reset`: its rest starts with the marker of the slot register
`slotBase + s`, which lies below `funcFirst`, and binding the slot register to any value lays the
frame out for the code that follows, with the slot recorded. -/
theorem cells_reset_continuation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {nc : Bool}
    (checked : checkScopedProgramN nc F bodies P borrows uniqs = true)
    {fr : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {s : Nat} {x : Fir.Var}
    {ctor : Fir.CtorInfo} {fields : List (Option Fir.Var)} {uniq : Bool} {k : Own.Plain.Code}
    {rslots : Src.NatMap Own.RVal}
    (stateRel : At F P fr ρ saved (.reset s x ctor fields uniq k) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? fr.fn = some sourceFunction) :
    ∃ slotBase rest, fr.rest = resetMarker P.base.size (slotBase + s) x
        (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq :: rest ∧
      slotBase + s < funcFirst bodies fr.fn sourceFunction ∧
      ∀ v, At F P { fr with rest, env := fr.env.insert (slotBase + s) v } ρ saved k
        (rslots.insert s v) := by
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, layout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := stateRel
  simp only [reuseCtorsOk, Bool.and_eq_true, decide_eq_true_eq] at rc
  refine ⟨slotBase, _, cursor, ?_, fun v => ?_⟩
  · obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head layout
    have hfb := checked_source_boundsN checked range sourceLookup lookup
    have heach := (functionBounds_block hfb blockLookup).2.1
    have hmem : resetMarker P.base.size (slotBase + s) x (heapCtorIndex F.ctors ctor.key)
        (Own.Plain.fieldsMask fields) uniq ∈ acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.reset s x ctor fields uniq k) F.ctors slotBase) := by
      simp [resetMarker, skeleton, Cfg.Proof.spine]
    have hbd := List.all_eq_true.mp heach _ hmem
    have hnr : reserved P.base.size (resetMarker P.base.size (slotBase + s) x
        (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq) = false := by
      simp [resetMarker, reserved]
    have hir : isReuseOp P.base.size (resetMarker P.base.size (slotBase + s) x
        (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq) = true := by
      simp [resetMarker, isReuseOp]
    have hdr : decodeReset P.base.size (resetMarker P.base.size (slotBase + s) x
        (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq) =
        some (slotBase + s, x, heapCtorIndex F.ctors ctor.key, Own.Plain.fieldsMask fields,
          uniq) := by
      cases uniq <;> simp [resetMarker, decodeReset]
    have hdu : decodeReuse P.base.size (resetMarker P.base.size (slotBase + s) x
        (heapCtorIndex F.ctors ctor.key) (Own.Plain.fieldsMask fields) uniq) = none := by
      simp [resetMarker, decodeReuse]
    simp only [instrBound, hnr, hir, hdr, hdu, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hbd
    exact hbd.1
  · refine ⟨fd, scope, params, _ :: acc, nextB, first, lo, slotBase,
      lookup, range, layout, rfl, ?_, below, loSlot, slotSub.insert_slot s v,
      scopedNames, vb, rc.2, ?_⟩
    · intro y u hy
      have hlt := below y u hy
      have hlo := loSlot.1
      rw [Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)]
      exact sub y u hy
    · apply joins.agree
      intro y hy; have hlo := loSlot.1; exact Src.NatMap.get?_insert_ne _ _ (by omega : y ≠ slotBase + s)

/-- The cell of a `reset`'s operand holds a body of the reset constructor: the context records
the constructor's key for the operand, the key is not a natural's, and the heap is compatible
with the tables. -/
theorem reset_cell_ctor {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {H : Own.Heap true} {ctor : Fir.CtorInfo} (hctors : P.base.ctors = F.ctors)
    (hct : Fir.CtorInfo.ofKey F.ctors ctor.key = some ctor) (hneArr : ctor.key ≠ .arr)
    (hnz : F.known.natZero ≠ some ctor.key) (hns : F.known.natSucc ≠ some ctor.key)
    (compatible : ArrHeapCtorOk (arrTablesOf P pairs) H) {vx : Own.RVal}
    {flds : List Own.RVal} (hac : Own.RVal.asCtor F.known H vx = some (ctor.key, flds)) :
    ∀ l rc m b, vx = .loc l → H.cell? l = some (.live rc m b) → b.ctor = ctor := by
  intro l rc m b hvx hcl
  subst hvx
  have hbkey : b.ctor.key = ctor.key := by
    simp only [Own.RVal.asCtor, hcl] at hac
    cases hnc : Own.natCell? m b with
    | some n =>
      rw [hnc] at hac
      cases n with
      | zero =>
        cases hz : F.known.natZero with
        | none => simp [Own.natPeel, hz] at hac
        | some z =>
          simp only [Own.natPeel, hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hac
          exact absurd (by rw [hz, hac.1]) hnz
      | succ n =>
        cases hz : F.known.natSucc with
        | none => simp [Own.natPeel, hz] at hac
        | some z =>
          simp only [Own.natPeel, hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hac
          exact absurd (by rw [hz, hac.1]) hns
    | none =>
      rw [hnc] at hac
      simp only [Option.some.injEq, Prod.mk.injEq] at hac
      exact hac.1
  rcases compatible l rc m b hcl with ⟨⟨hcok, _⟩ | ⟨hbc, _⟩ | ⟨nb, hnatB, _⟩, _⟩
  · have htable := hcok.table
    rw [arrTablesOf_ctors, hctors, hbkey] at htable
    exact Option.some.inj (htable.symm.trans hct)
  · exact absurd (by rw [← hbkey, hbc]; rfl) hneArr
  · exact absurd (by rw [← hbkey, hnatB]; rfl) hneArr

/-! ## The heap after a `reset` -/

theorem heapOk_dropAll_of_some {nc : Bool} (H : Own.Heap nc) (pending : List Own.RVal)
    {H' : Own.Heap nc} (hh : Own.Rc.HeapOk H) (hd : Own.Rc.dropAll H pending = some H') :
    Own.Rc.HeapOk H' := by
  match pending with
  | [] =>
    rw [Own.Rc.dropAll] at hd; simp only [Option.some.injEq] at hd
    rw [← hd]; exact hh
  | v :: ps =>
    rw [Own.Rc.dropAll] at hd
    cases hr : Own.Rc.releaseOne H v ps with
    | none => rw [hr] at hd; cases hd
    | some p =>
      rw [hr] at hd
      exact heapOk_dropAll_of_some p.1 p.2 (Own.Rc.releaseOne_heapOk hh hr) hd
termination_by (Own.Rc.mass H, pending.length)
decreasing_by exact Own.Rc.releaseOne_decreases hr

/-- A `reset` keeps the heap's shape and compatibility, its slot value is never a field-less
constructor, and a live cell it names holds a body of the reset constructor. -/
theorem evalResetMask_heap {nc : Bool} {tables : RTables} {ρ : Own.Env} {H H' : Own.Heap nc}
    {x : Fir.Var} {ctor : Fir.CtorInfo} {mask : Nat} {uniq : Bool} {sv : Own.RVal}
    (hok : Own.Rc.HeapOk H) (hcok : ArrHeapCtorOk tables H) (hpos : 0 < ctor.arity)
    (hshell : ArrBodyCtorOk tables (Own.Plain.resetShell ctor))
    (he : Own.Plain.evalResetMask ρ H x ctor mask uniq = .ok (sv, H')) :
    Own.Rc.HeapOk H' ∧ ArrHeapCtorOk tables H' ∧ ArrValueCtorOk tables sv ∧
      ∀ l rc m b, sv = .loc l → H'.cell? l = some (.live rc m b) → b.ctor = ctor := by
  unfold Own.Plain.evalResetMask at he
  split at he
  · cases he
  split at he
  · cases he
  · split at he
    · next b hc =>
      split at he
      · next sv₁ H₁ hr =>
        obtain ⟨hd, rfl⟩ := reset_ofOption_map_ok he
        have hcok₁ : ArrHeapCtorOk tables H₁ := hcok.reuseCell hshell hr
        obtain ⟨rfl, rfl⟩ := Own.Rc.reuseCell_of_some hc hr
        have hlt := Own.Proof.cell?_some hc
        have hbody : Own.Rc.BodyOk H.size (Own.Plain.resetShell ctor) :=
          ⟨by simp [Own.Plain.resetShell], hpos, fun _ hm => by simp [Own.Plain.resetShell] at hm⟩
        refine ⟨heapOk_dropAll_of_some _ _ (heapOk_reuseCell hok hlt hbody) hd,
          hcok₁.dropAll _ _ hd, trivial, ?_⟩
        intro l' rc m b' hEq hcl
        cases hEq
        obtain ⟨r0, hcl0⟩ := (LiveBack.of_dropAll _ _ hd).2 H.size rc m b'
          (by rw [Own.Rc.reusedHeap_size]; omega) hcl
        rw [Own.Rc.reusedHeap_new] at hcl0
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hcl0
        rw [← hcl0.2.2]; rfl
      · cases he
    · split at he
      · cases he
      · dsimp only at he
        split at he
        · next H₁ hi =>
          obtain ⟨hd, rfl⟩ := reset_ofOption_map_ok he
          exact ⟨heapOk_dropAll_of_some _ _ (heapOk_incList hok hi) hd,
            (hcok.incList hi).dropAll _ _ hd, trivial, fun _ _ _ _ h => by cases h⟩
        · cases he
    · cases he
  · split at he
    · cases he
    · simp only [Sem.Result.ok.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hok, hcok, trivial, fun _ _ _ _ h => by cases h⟩

/-! ## Reuse slots -/

/-- Binding a reuse slot to a value that names no array cell keeps every slot's cell a
constructor cell. -/
theorem SlotsNonArr.insert_slot {nc : Bool} {functions : Own.Plain.Signatures}
    {H H' : Own.Heap nc} {external : Nat → Nat} {live : List Fir.Var} {Γ Γ' : Ctx}
    {ρf : Fir.Env} {ρo : Own.Env} {owned : List Own.RVal} {lex : Own.Plain.Joins}
    {Δ : JCtx} {Jf : List Fir.JEntry} {Jo : List Own.Plain.JEntry}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {ctors : List Lam.CtorInfo} {K : Lam.Known} {priv : Nat → Prop}
    {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (h : SlotsNonArr H Γ rslots)
    (st : Own.Plain.OwnedState functions H external live Γ ρf ρo owned lex Δ Jf Jo
      borrows uniqs retUniq ctors K priv rslots slotVals jUniqs strictCtor0 duns retDun jDuns)
    (hlb : LiveBack H H') {s : Nat} {sv : Own.RVal}
    (hr : ∀ t, t ≠ s → Γ'.rset.contains t = true → Γ.rset.contains t = true)
    (hnew : ∀ l r m b, sv = .loc l → H'.cell? l = some (.live r m b) → b.ctor.key ≠ .arr) :
    SlotsNonArr H' Γ' (rslots.insert s sv) := by
  intro t l r m b ht hrs hcl
  by_cases hts : t = s
  · subst hts
    rw [Src.NatMap.get?_insert_self] at hrs
    cases hrs
    exact hnew l r m b rfl hcl
  · rw [Src.NatMap.get?_insert_ne _ _ hts] at hrs
    exact h.of_liveBack_owned st hlb (fun _ h => h) t l r m b (hr t hts ht) hrs hcl

/-! ## The wrappers' calls -/

/-- No packed element read's wrapper has an id from `arrReuseBase` on. -/
theorem isPackedGet_of_reuseBase_le (l : Layout) {g : Nat}
    (hg : ArrayNative.arrReuseBase l ≤ g) : WordDefs.isPackedGet l g = false := by
  cases h : WordDefs.isPackedGet l g with
  | false => rfl
  | true =>
    simp only [WordDefs.isPackedGet, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at h
    simp only [ArrayNative.arrStaticOpId, Rt.Rc.Array.packedOpIndex, Option.map_some,
      Option.some.injEq, ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
      ArrayNative.packedKindIndex] at h
    simp only [ArrayNative.arrReuseBase] at hg
    omega

/-- **The destination of a constructor-reuse wrapper's call is not word-defined**: a member is
bound by a call only of a consumed function in `W.rets` or of a packed element read's wrapper. -/
theorem cells_reuseCall_notWord {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (facts : CellsFunFacts F bodies P pairs slow) {f : Nat} {fd : Cfg.Fun}
    (hf : f < P.base.size) (lookup : (consumed P pairs).fun? f = some fd)
    {b : Cfg.Block} (hb : b ∈ fd.blocks) {dst g : Nat} {args : List Fir.Arg}
    (hg : ArrayNative.arrReuseBase (layoutOf P) ≤ g)
    (hi : Cfg.Instr.bind dst (.fir (.call g args)) ∈ b.body) :
    (cellsW F P).mem f dst = false := by
  cases hm : (cellsW F P).mem f dst with
  | false => rfl
  | true =>
    exfalso
    have hF := facts.funOk f fd hf lookup
    rcases NatCells.WordLits.wordRhs_call (hF.bind b hb dst _ hi hm) with hr | hp
    · have hs := (NatCells.WordLits.checkWordDefs_sound adm.wordDefs.1).rets _ hr
      have hge : P.base.size ≤ g := by
        simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init, Layout.incProc,
          layoutOf] at hg
        omega
      rw [cellsConsumed_fun_none adm.consuming hge] at hs
      cases hs
    · rw [isPackedGet_of_reuseBase_le _ hg] at hp
      cases hp


/-! ## The result -/

section RcReset
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`reset s x ctor fields uniq; k`** at `Heap true` (the analogue of `arr_physical_reset`).
The marker is the call of the reset wrapper (`cells_reset_step`); the model's step is
`Own.Plain.reset_step`. -/
theorem cells_reset_result (facts : CellsFunFacts F bodies P pairs slow) :
    ResetResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro s x ctor fields uniq adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨hallow, Γ', hreset, typed⟩ := Own.Plain.checkCode_reset_full before.typed
  obtain ⟨hct, hnz, hns, cls, hvc, hsfree, hco, hfl, hnimm, huq, Γ₁, Γ₂, ht, hprom, hΓ'eq⟩ :=
    arr_reset_inv hreset
  obtain ⟨hpos, h61, hmaxF, htag, hnsc, hnobj, hfk, _, _, hclsLay, _, _⟩ := validReuseCtor_full hvc
  obtain ⟨sv, H', owned', slotVals', hev, state, hreach, hpriv⟩ :=
    Own.Plain.reset_step before.owned hreset hallow
  obtain ⟨vx, _, owned₁, hvx, _, _, _, hrefsX, hweaker₁⟩ :=
    Own.Plain.take_sem before.owned.takeInv ht
  obtain ⟨slotBase, tail, head, slotReal, continuation⟩ :=
    cells_reset_continuation adm.scopedProgram before.layout sourceLookup
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have frameLookup : source.env.get? x = some vx := sub x vx hvx
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hlt : source.fn < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]
    exact checkScopedProgramN_dense adm.scopedProgram sourceLookup
  have hctors : P.base.ctors = F.ctors :=
    generate_ctors (checkScopedProgramN_generate adm.scopedProgram)
  have hneArr : ctor.key ≠ .arr := arr_ctor_ne_arrN adm.scopedProgram
    (by simpa using adm.noArrCtor) hct
  have hnotfl : ctor.fieldless = false := evalResetMask_fieldless hev
  obtain ⟨row, hrow, htagRow, harityRow⟩ := layout_ctor_at_indexN adm.scopedProgram hct hpos
  -- the consumed marker
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  obtain ⟨c, hci, -, -, -, hwSlot, hwX, hnot63, rfl⟩ := cellsConsume_reset hout
  rw [hrow] at hci
  cases hci
  have tagged : (cellsTablesOf F P pairs slow).varWidth source.fn x = none := by
    rw [cellsTablesOf_varWidth]; exact hwX
  have slotTagged : (cellsTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = none := by
    rw [cellsTablesOf_varWidth]; exact hwSlot
  have hge : ArrayNative.arrReuseBase (layoutOf P) ≤ (if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)) := by
    cases uniq <;> simp only [↓reduceIte, Bool.false_eq_true,
      ArrayNative.arrResetUWrapper, ArrayNative.arrResetWrapper, Lir.FunId] <;> omega
  have hfn : lp.funcs[(if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))]? =
      some (if uniq
        then mkResetUWrapper (layoutOf P).decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)
          cls
        else mkResetWrapper (ArrayNative.arrIsUniqueProc (layoutOf P)) (layoutOf P).incProc
          (layoutOf P).decProc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag) cls) := by
    have hcls' : (Rt.Rc.CellLayout.ofFields row.arity row.tag).cls? = some cls := by
      rw [harityRow, htagRow]; exact hclsLay
    have h1 := prog.reuse.resetWrap _ row cls hrow hcls'
    have h2 := prog.reuse.resetUWrap _ row cls hrow hcls'
    rw [harityRow, htagRow] at h1 h2
    cases uniq
    · exact h1
    · exact h2
  have hmask : Own.Plain.fieldsMask fields < 2 ^ 61 :=
    Nat.lt_of_lt_of_le (fieldsMask_lt fields) (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨blk, hblk, hinstr⟩ := CellsCursor.instr_mem (R := cellsTablesOf F P pairs slow)
    (source := { source with rest := .bind (slotBase + s) (.fir (.call (if uniq
      then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
      else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))
        [.var x, .lit (.nat (Own.Plain.fieldsMask fields))])) :: rest' })
    before.frame.lookup cursor rfl
  have notWord := cells_reuseCall_notWord adm facts hlt before.frame.lookup hblk hge hinstr
  -- the operand's cell
  have havailX : Γ.avail x = true := by
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, m, hm, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hm]
  obtain ⟨vx', _, hvx', hac⟩ := before.owned.ctorOfOk x ctor.key havailX hco
  have hvxEq : vx' = vx := Option.some.inj (hvx'.symm.trans hvx)
  subst hvxEq
  have hctor := reset_cell_ctor hctors hct hneArr hnz hns heap.arr.compatible hac
  have hconsX : ∀ j, refsIn j [vx'] ≤ Own.Rc.holdRoots external (roots ++ slotVals) j := by
    intro j; have h1 := hrefsX j
    simp only [Own.Rc.holdRoots, refsIn_append, refsIn] at h1 ⊢; omega
  have hready : UnifiedAllocatorReady H addresses memory
      (fun j => (Own.Rc.holdRoots external (roots ++ slotVals) j - refsIn j [vx']) +
        refsIn j [vx']) context base bump limit slots lists :=
    heap.arr.ready.congr_external (funext fun j => by have := hconsX j; omega)
  have hev' := evalResetMask_sub sub hev
  have hnoElide : Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) source.fn
      (if uniq then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
       else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))
      [.var x, .lit (.nat (Own.Plain.fieldsMask fields))] = false :=
    isElidedRcCall_cellsTablesOf_ge_reuse hge
  rcases cells_reset_step (R := cellsTablesOf F P pairs slow)
      (source := { source with rest := .bind (slotBase + s) (.fir (.call (if uniq
        then ArrayNative.arrResetUWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key)
        else ArrayNative.arrResetWrapper (layoutOf P) (heapCtorIndex F.ctors ctor.key))
          [.var x, .lit (.nat (Own.Plain.fieldsMask fields))])) :: rest' })
      before.frame.lookup cursor rfl hnoElide
      (cellsTablesOf_reuse_abi F P pairs slow hge).1 (cellsTablesOf_reuse_abi F P pairs slow hge).2
      tagged slotTagged hfn prog.reuse.isUniqueProc prog.reuse.incProc prog.reuse.decProc
      hneArr hvc hmask (facts.defs source.fn function hlt before.frame.lookup) notWord
      (fun h => by
        simp only [cellsTablesOf_eq, NatCells.cellTables, ArrayNative.arrOpWrapperId,
          Option.some.injEq] at h
        have : ArrayNative.arrReuseBase (layoutOf P) ≤ ArrayNative.arrBase (layoutOf P) + 15 + 2 :=
          h ▸ hge
        simp only [ArrayNative.arrReuseBase] at this; omega)
      frameLookup hctor hev' before.frame.bounded hready heap.arr.ordered
      (before.frame.env.withRest _) slotReal before.running callers
      with
    ⟨addresses', mem', slots', lists', cost, after, hd, hlb, ready', hkeep, kinds, star, cur,
      rel⟩ | failed
  · have hshell : ArrBodyCtorOk (arrTablesOf P pairs) (Own.Plain.resetShell ctor) :=
      ⟨.inl ⟨arr_ctorOk_of_validReuseN (pairs := pairs) adm.scopedProgram hct hnz hns hvc,
        hnotfl⟩, fun u hu => by
          simp only [Own.Plain.resetShell, List.mem_replicate] at hu
          rw [hu.2]; trivial⟩
    obtain ⟨hHok', hcok', hsvCtor, hshellAt⟩ :=
      evalResetMask_heap heap.arr.ordered heap.arr.compatible hpos hshell hev
    have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals')) [] := by
      intro l'; have := state.counts l'
      simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
    have hextEq : (fun j => (holdRoots external (roots ++ slotVals) j - refsIn j [vx']) +
        refsIn j (sv :: resetKept H vx' (Own.Plain.fieldsMask fields))) =
        holdRoots external (owned' ++ slotVals') :=
      arr_balance_ext_eq (by simpa [unifiedCursorTokens] using ready'.idle.balance) hbalOwned
    have heap' : CellsHeapState P pairs H' addresses' mem' external (owned' ++ slotVals')
        context base bump limit regionBytes slots' lists' :=
      ⟨⟨ready'.congr_external hextEq, hHok', hcok', heap.arr.extent⟩,
        PackedLitsAt.of_newBodies heap.packed heap.arr.ready (evalResetMask_new hev) kinds
          (fun _ _ _ _ _ _ harr _ _ hq => by
            subst hq; exact absurd (congrArg Fir.CtorInfo.key harr) hneArr)⟩
    have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert (slotBase + s) sv) :=
      arr_envBounded_insert (before.frame.bounded.mono hlb.1) (evalResetMask_bounded hev)
    have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
        (by rw [head, ht]) hout (fun _ _ h => by cases h)
    have frame' : CellsFrameState F P pairs slow lp addresses' H'
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cur⟩
        env := rel.withRest tail
        below63 := before.frame.below63.insert (fun hb => by
          have hle := cells_below63_le hb
          rw [hnot63 rfl] at hle
          cases hle)
        bounded := hbound'
        compatible := before.frame.compatible.bind (slotBase + s) hsvCtor
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    -- the context after the reset
    obtain ⟨hproj2, hrset2, himm2, hep2, hav2, hbrw2, hu2⟩ :=
      arr_promoteResetFields_props (fun z hz => Bool.eq_false_iff.mpr (fun hc => by
          have h1 := ProjNotIn.erase_sub hc; rw [before.projNotIn z hz] at h1; cases h1))
        (before.uok.take ht) hprom
    have huok' : ArrayUniq.UOk Γ' (uniqVars.erase x) := by
      rw [hΓ'eq]; exact hu2
    have hpnu' : ProjNotIn Γ' (uniqVars.erase x) := by
      rw [hΓ'eq]
      exact before.projNotIn.of_sub (hproj2.trans hweaker₁.projOf)
        (fun _ hz => ProjNotIn.erase_sub hz)
    have havailSub : ∀ z, Γ'.avail z = true → Γ.avail z = true := fun z hz => by
      rw [hΓ'eq] at hz
      have he2 : ∀ y e, Γ₂.brw.get? y = some e → e ≤ Γ₂.epoch := fun y e hy => by
        rw [hep2, hweaker₁.epoch]
        exact before.owned.epochs y e (by rw [← hweaker₁.brw]; exact hbrw2 y e hy)
      have hz2 := arr_ctx_release_avail_sub he2 hz
      rcases hav2 z hz2 with h0 | h1
      · exact h0
      · exact hweaker₁.avail h1
    have hrsetSub : ∀ t, t ≠ s → Γ'.rset.contains t = true → Γ.rset.contains t = true :=
      fun t hts ht' => by
        rw [hΓ'eq] at ht'
        simp only [hrset2, hweaker₁.rset, Src.NatMap.contains, Src.NatMap.get?_insert,
          ite_eq_right hts] at ht'
        exact ht'
    have shape' : CellsShapeState F (cellsL F P) H' addresses' mem' source.fn Γ' sourceEnv
        ownedEnv sourceJoins ownedJoins k :=
      CellsShapeState.keep before.shape rfl heap.arr.ready heap.arr.ordered kinds hlb hbnd
        havailSub (fun z u ha hz => by
          obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
          have : v' = u := Option.some.inj (hv'.symm.trans hz); subst this
          exact ⟨w', hdw⟩)
    have activation : CellsActivation F P pairs slow lp H' addresses' mem' external live Γ' Δ
        sourceEnv ownedEnv owned' lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after
        borrows uniqs retUniq priv (rslots.insert s sv) slotVals' jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true) (uniqVars.erase x)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        retDun jDuns :=
      { owned := state
        typed := typed
        layout := continuation sv
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hd
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := huok'
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk
        joinsDecsOk := before.joinsDecsOk
        projNotIn := hpnu'
        slotsNonArr := SlotsNonArr.insert_slot before.slotsNonArr before.owned hlb hrsetSub
          (fun l r m b h hc => by rw [hshellAt l r m b h hc]; exact hneArr)
        user := before.user }
    exact CellsResultAt.prefix star hreach hpriv ⟨hlb.1, hkeep⟩ hlb kinds
      (Nat.le_add_right _ _)
      (next H' addresses' external retUniq priv (rslots.insert s sv) slotVals' jUniqs retDun
        jDuns (uniqVars.erase x) live Γ' Δ sourceEnv ownedEnv owned' lex ownedJoins
        sourceFunction function
        { source with rest := tail, env := source.env.insert (slotBase + s) sv } after mem'
        context base bump limit regionBytes slots' lists' callers sourceLookup activation heap')
  · exact CellsResultAt.of_failsHeap failed

end RcReset

end IxCC.Cfg.Rc.Proof.Array.Cells
