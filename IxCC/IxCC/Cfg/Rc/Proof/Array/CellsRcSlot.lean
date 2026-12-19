import IxCC.Cfg.Rc.Proof.Array.CellsRcResult

/-! # The release of a reuse slot in the cells induction (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`cells_dropSlot_result`: a `dropSlot s` is a `dec` marker on the slot's register, which is the
release wrapper's call or, for a static drop, the call of `freeLeaf` (`cells_release_step`). A
reset slot holds an erased value or the only reference to a cell whose fields are erased, so it is
never a literal and never in a raw register.

The marker's dummy register lies at or above `funcFirst`; that the cells layout gives it no raw
width is the named premise `dummyTagged`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower IxCC.Rt.Proof
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Slot roots -/

theorem rcEnvRoots_perm {ρ : Own.Env} :
    ∀ {xs ys : List Nat} {vs₁ : List RVal}, xs.Perm ys →
      Own.Plain.EnvRoots ρ xs vs₁ →
      ∃ vs₂, Own.Plain.EnvRoots ρ ys vs₂ ∧ Own.Plain.SameRefs vs₁ vs₂
  | [], [], vs₁, .nil, h1 => by
    rw [Own.Plain.EnvRoots.nil_inv h1]
    exact ⟨[], Own.Plain.EnvRoots.nil ρ, Own.Plain.SameRefs.refl []⟩
  | a :: xs, _ :: ys, vs₁, .cons _ hp, h1 => by
    obtain ⟨v, vs₁', ha, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨vs₂', hr2, hs⟩ := rcEnvRoots_perm hp hr1
    exact ⟨v :: vs₂', Own.Plain.EnvRoots.cons ha hr2, fun l => by
      have := hs l; simp only [refsIn]; omega⟩
  | b :: a :: xs, _ :: _ :: _, vs₁, .swap _ _ _, h1 => by
    obtain ⟨vb, rest₁, hb, hr1, rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp h1
    obtain ⟨va, tail₁, ha, hr1', rfl⟩ := Own.Plain.EnvRoots.cons_iff.mp hr1
    exact ⟨va :: vb :: tail₁, Own.Plain.EnvRoots.cons ha (Own.Plain.EnvRoots.cons hb hr1'),
      fun l => by simp only [refsIn]; omega⟩
  | _, _, _, .trans hp1 hp2, h1 => by
    obtain ⟨vm, hm, hs1⟩ := rcEnvRoots_perm hp1 h1
    obtain ⟨v2, h2, hs2⟩ := rcEnvRoots_perm hp2 hm
    exact ⟨v2, h2, fun l => (hs1 l).trans (hs2 l)⟩

/-- Erasing a reuse slot takes its value out of the slot roots. -/
theorem rcSlotVals_erase_sameRefs {Γ Γ' : Ctx} {rslots : Src.NatMap RVal}
    {slotVals slotVals' : List RVal} {s : Nat} {sv : RVal}
    (hs1 : ∃ keys, Own.Plain.Ctx.SlotKeys Γ keys ∧ Own.Plain.EnvRoots rslots keys slotVals)
    (hs2 : ∃ keys', Own.Plain.Ctx.SlotKeys Γ' keys' ∧
      Own.Plain.EnvRoots (rslots.erase s) keys' slotVals')
    (hsv : rslots.get? s = some sv) (hscont : Γ.rset.contains s = true)
    (hrset : Γ'.rset = Γ.rset.erase s) :
    Own.Plain.SameRefs slotVals (sv :: slotVals') := by
  obtain ⟨skeys, hsk, hsroots⟩ := hs1
  obtain ⟨skeys', hsk', hsroots'⟩ := hs2
  obtain ⟨hsmem, hsk₁⟩ := hsk.erase hscont (Γ' := Γ') hrset
  obtain ⟨slotVals₁, hsroots₁_old, hssame⟩ := Own.Plain.EnvRoots.erase hsv hsroots hsmem
  have hsroots₁ : Own.Plain.EnvRoots (rslots.erase s) (skeys.erase s) slotVals₁ :=
    hsroots₁_old.congr (fun s' hs' => by
      have hne : s' ≠ s := (hsk.nodup.mem_erase_iff.mp hs').1
      simp [Src.NatMap.get?_erase, hne])
  have hperm : (skeys.erase s).Perm skeys' :=
    (List.perm_ext_iff_of_nodup hsk₁.nodup hsk'.nodup).mpr (fun s' => by
      rw [hsk₁.mem s', hsk'.mem s'])
  obtain ⟨slotVals₂, hsroots₂, hsr⟩ := rcEnvRoots_perm hperm hsroots₁
  have heq : slotVals₂ = slotVals' := Option.some.inj (hsroots₂.symm.trans hsroots')
  subst heq
  intro l; have h1 := hssame l; have h2 := hsr l; simp only [refsIn] at h1 ⊢; omega

/-! ## The slot's marker -/

/-- The release marker of a `dropSlot s` at the head of the frame's rest: its dummy `first` with
`funcFirst ≤ first`, the slot's register `slotBase + s` holding the slot's value, and the layout
of the continuation with the slot erased. -/
theorem cells_dropSlot_marker {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (checked : checkScopedProgramN true F bodies P borrows uniqs = true)
    {source : Cfg.Frame} {ρ : Own.Env} {saved : List Own.Plain.JEntry} {s : Nat}
    {code : Own.Plain.Code} {rslots : Src.NatMap Own.RVal}
    (layout : At F P source ρ saved (.dropSlot s code) rslots)
    {sourceFunction : Fir.Fun} (sourceLookup : F.fun? source.fn = some sourceFunction)
    {addresses : AddressMap} {D : Nat → Prop} {target : Lir.Env}
    (words : FusedWords addresses D (funcFirst bodies source.fn sourceFunction) source.env target) :
    ∃ first slotBase tail, source.rest = marker P.base.size first (.dec (slotBase + s)) :: tail ∧
      At F P { source with rest := tail } ρ saved code (rslots.erase s) ∧
      (∀ sv, rslots.get? s = some sv → source.env.get? (slotBase + s) = some sv) ∧
      sourceFunction.vars ≤ slotBase ∧
      funcFirst bodies source.fn sourceFunction ≤ first ∧
      (∀ dummy, first ≤ dummy → source.env.get? dummy = none) := by
  obtain ⟨fd, scope, params, acc, nextB, first, lo, slotBase, lookup, range, codeLayout, cursor,
    sub, below, loSlot, slotSub, scopedNames, vb, rc, joins⟩ := layout
  have head : source.rest = marker P.base.size first (.dec (slotBase + s)) ::
      Cfg.Proof.spine (skeleton P.base.size (first + 1) code F.ctors slotBase) := by
    simpa only [skeleton, Cfg.Proof.spine, markerRhs_eq] using cursor
  obtain ⟨_, blockLookup⟩ := Cfg.Proof.impl_head codeLayout
  have member : marker P.base.size first (.dec (slotBase + s)) ∈
      (acc.reverse ++ Cfg.Proof.spine
        (skeleton P.base.size first (.dropSlot s code) F.ctors slotBase)) := by
    simp [skeleton, Cfg.Proof.spine, markerRhs_eq]
  have markerBound := (checked_marker_boundsN checked range sourceLookup lookup blockLookup
    member (reserved_marker P.base.size first (.dec (slotBase + s)))
    (decode_marker P.base.size first (.dec (slotBase + s)))).1
  exact ⟨first, slotBase, _, head,
    ⟨fd, scope, params, marker P.base.size first (.dec (slotBase + s)) :: acc, nextB, first + 1,
      lo, slotBase, lookup, range, impl_after_dropSlot codeLayout, rfl, sub, below, loSlot,
      slotSub.erase s, scopedNames, vb, rc, joins⟩,
    fun sv h => slotSub s sv h, loSlot.2.1 sourceFunction sourceLookup, markerBound,
    fun dummy bound => words.reserved_absent (Nat.le_trans markerBound bound)⟩

section RcDropSlot
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat}

/-- **`dropSlot s; k`** at `Heap true` (the analogue of `arr_physical_dropSlot`). The slot's value
is erased or a unique cell with erased fields (`OwnedState.rsetOk`), so the release is the
wrapper's call or the free of a leaf, never on a raw register. Outside premise: `dummyTagged`. -/
theorem cells_dropSlot_result (dummyTagged : ∀ (f : Nat) (sfd : Fir.Fun) (d : Nat),
      F.fun? f = some sfd → funcFirst bodies f sfd ≤ d → (cellsL F P).varWidth f d = none) :
    DropSlotResultSpec F bodies P borrows uniqs ll slow main pairs functions lp clock := by
  intro s adm prog sourceJoins k next
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  obtain ⟨Γ', hdrop, typed⟩ := Own.Plain.checkCode_dropSlot before.typed
  have hdropInv : Γ.rset.contains s = true ∧ Γ'.rset = Γ.rset.erase s ∧
      (∀ z, Γ'.avail z = true → Γ.avail z = true) ∧ ArrayUniq.UOk Γ' uniqVars ∧
      ProjNotIn Γ' uniqVars := by
    unfold Own.Plain.Ctx.dropSlot at hdrop
    cases hc : Γ.rset.contains s with
    | false =>
      simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hdrop
    | true =>
      simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdrop
      subst hdrop
      exact ⟨rfl, rfl, fun z hz => rcCtx_release_avail_sub before.owned.pre.epochs hz, before.uok,
        before.projNotIn⟩
  obtain ⟨hscont, hΓ'rset, hΓ'avail, huok', hpnu'⟩ := hdropInv
  obtain ⟨sv, H', slotVals', hsv, hev, state, hreach, hpriv⟩ :=
    Own.Plain.dropSlot_step before.owned hdrop
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have words0 : FusedWords addresses (fun _ => True) (funcFirst bodies source.fn sourceFunction)
      source.env target.env :=
    { dom := before.frame.env.words.dom, word := fun _ hD => (hD trivial).elim }
  obtain ⟨first, slotBase, tail, head, after, slotSub, hslotGe, hfirst, absent⟩ :=
    cells_dropSlot_marker adm.scopedProgram before.layout sourceLookup words0
  have frameLookup : source.env.get? (slotBase + s) = some sv := slotSub sv hsv
  have hdropH : Own.Rc.dropAll H [sv] = some H' := by
    unfold Own.Plain.evalDropVal at hev
    cases hd : Own.Rc.dropAll H [sv] with
    | none => simp [hd, Sem.Result.ofOption] at hev
    | some H₂ => simp only [hd, Sem.Result.ofOption, Sem.Result.ok.injEq] at hev; subst hev; rfl
  have hsize : H'.size = H.size := dropAll_size H [sv] hdropH
  have hsrSlots :=
    rcSlotVals_erase_sameRefs before.owned.slotRoots state.slotRoots hsv hscont hΓ'rset
  have hsrAll : Own.Plain.SameRefs (roots ++ slotVals) (sv :: (roots ++ slotVals')) := by
    intro l; have h1 := hsrSlots l; simp only [refsIn_append, refsIn] at h1 ⊢; omega
  have hreadySplit : UnifiedAllocatorReady H addresses memory
      (fun l => holdRoots external (roots ++ slotVals') l + refsIn l [sv])
      context base bump limit slots lists := by
    refine heap.arr.ready.congr_external ?_
    funext l; have h1 := hsrAll l; simp only [holdRoots, refsIn] at h1 ⊢; omega
  have hdummy : (cellsTablesOf F P pairs slow).varWidth source.fn first = none := by
    rw [cellsTablesOf_varWidth]; exact dummyTagged _ _ _ sourceLookup hfirst
  obtain ⟨cls, u, hget⟩ : ∃ cls u, Γ.rset.get? s = some (cls, u) := by
    cases h : Γ.rset.get? s with
    | none => simp [Src.NatMap.contains, h] at hscont
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨sv', hsv', hcases⟩ := before.owned.rsetOk s cls u hget
  have hsvEq : sv' = sv := Option.some.inj (hsv'.symm.trans hsv)
  rw [hsvEq] at hcases
  have notLit : ∀ kk, sv ≠ .lit kk := by
    intro kk hl
    rw [hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨_, _, hbad, _⟩ <;> cases hbad
  have hleaf : ∀ l, sv = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
      ∀ kk, refsIn kk body.fields = 0 := by
    intro l hl
    rw [hl] at hcases
    rcases hcases with ⟨hbad, _⟩ | ⟨l', b, hll, hcb, _, hfields, _, _, _⟩
    · cases hbad
    · cases hll
      exact ⟨b, hcb, fun kk => by
        rw [hfields]; exact Own.Plain.refsIn_replicate_erased _ kk⟩
  obtain ⟨rest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨out, rest', hout, hrest', rfl⟩ := rcMapM_cons_ok hmap
  rcases or_assoc.mpr (cellsConsume_dec hout) with hcounted | ⟨hw, -⟩
  · have nf : tail = [] → ∀ block, function.blocks[source.blk]? = some block →
        fusable (cellsTablesOf F P pairs slow).base (useCounts function) block = none := by
      intro ht
      rcases hcounted with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
          (by rw [head, ht]) hout (fun _ _ h => by cases h)
      · exact CellsConsumedCursor.last_notFusable before.frame.lookup before.frame.cursor
          (by rw [head, ht]) hout (fun _ _ h => by cases h)
    obtain ⟨H₂, mem', slots', lists', cost, afterF, hrun, hdrop2, ready', kinds,
      hlb, trace, cursor', env'⟩ :=
      cells_release_step (source := { source with rest := out :: rest' }) prog
        before.frame.lookup cursor rfl hcounted hdummy frameLookup
        (fun hb => before.frame.below63 (slotBase + s) sv hb frameLookup) (fun _ => hleaf)
        (absent first (Nat.le_refl _)) hreadySplit
        (before.frame.env.withRest _) before.running callers
    rw [hdropH] at hdrop2; cases hdrop2
    have hbalSplit : Balance H (holdRoots external (roots ++ slotVals')) [sv] :=
      balance_hold.mp (hsrAll.balance before.owned.counts)
    have hdropOk : Own.Rc.HeapOk H' := by
      obtain ⟨H₃, hda₃, _, hok₃⟩ := dropAll_heapOk H [sv] hbalSplit heap.arr.ordered
      rw [hdropH] at hda₃; cases hda₃; exact hok₃
    have heap' : CellsHeapState P pairs H' addresses mem' external (roots ++ slotVals') context
        base bump limit regionBytes slots' lists' :=
      CellsHeapState.of_heap heap ready' kinds hdropOk
        (heap.arr.compatible.dropAll H [sv] hdropH) (ArrBodiesBack.of_liveBack hlb hsize)
    have hden : ∀ z v, Γ'.avail z = true → ownedEnv.get? z = some v →
        ∃ w, Own.Proof.Den H' v w := fun z v ha hz => by
      obtain ⟨v', w', hv', _, hdw⟩ := state.den z ha
      have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
      exact ⟨w', hdw⟩
    have shape' := CellsShapeState.keep (code' := k) (Γ' := Γ') before.shape rfl heap.arr.ready
      heap.arr.ordered kinds hlb hbnd hΓ'avail hden
    have frame' : CellsFrameState F P pairs slow lp addresses H'
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        (arrUniqSetsOf F bodies borrows uniqs true) :=
      { lookup := before.frame.lookup
        cursor := ⟨rest', hrest', cursor'⟩
        env := env'.withRest tail
        below63 := before.frame.below63
        bounded := by rw [hsize]; exact before.frame.bounded
        compatible := before.frame.compatible
        fused := fun block hb init c a a' hf hr => by
          rw [nf hr block hb] at hf; cases hf
        tested := fun block hb init c a a' hf _ _ hr => by
          rw [nf hr block hb] at hf; cases hf }
    have activation : CellsActivation F P pairs slow lp H' addresses mem' external live Γ' Δ
        sourceEnv ownedEnv roots lex sourceJoins ownedJoins k
        (funcFirst bodies source.fn sourceFunction) function { source with rest := tail } afterF
        borrows uniqs retUniq priv (rslots.erase s) slotVals' jUniqs
        (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns :=
      { owned := state
        typed := typed
        layout := after
        frame := frame'
        shape := shape'
        scope := before.scope
        running := hrun
        noToList := before.noToList
        joinsNoToList := before.joinsNoToList
        uok := huok'
        uniqSetsOk := before.uniqSetsOk
        joinsUniqOk := before.joinsUniqOk
        uniqDecsOk := before.uniqDecsOk.dropSlot
        joinsDecsOk := before.joinsDecsOk
        projNotIn := hpnu'
        slotsNonArr := before.slotsNonArr.of_erase before.owned hlb (fun s' hne hs' => by
          rw [hΓ'rset, Src.NatMap.contains, Src.NatMap.get?_erase, ite_eq_right hne] at hs'
          exact hs')
        user := before.user }
    exact CellsResultAt.prefix trace hreach hpriv ⟨by omega, fun _ _ => rfl⟩ hlb kinds
      (Nat.le_add_right _ _)
      (next H' addresses external retUniq priv (rslots.erase s) slotVals' jUniqs retDun jDuns
        uniqVars live Γ' Δ sourceEnv ownedEnv roots lex ownedJoins sourceFunction function
        { source with rest := tail } afterF mem' context base bump limit regionBytes slots' lists'
        callers sourceLookup activation heap')
  · -- the slot's register is never raw or imm-shaped
    rcases hw with hw | himm
    · obtain ⟨sw, hsw⟩ := Option.isSome_iff_exists.mp hw
      have hraw : (cellsTablesOf F P pairs slow).varWidth source.fn (slotBase + s) = some sw := by
        rw [cellsTablesOf_varWidth]; exact hsw
      obtain ⟨_, _, hrv⟩ := before.frame.env.raws.word frameLookup hraw
      obtain ⟨nv, hnv, _, _⟩ := RawW.RawValW.lit hrv
      exact absurd hnv (notLit _)
    · have hany : (((cellsL F P).cert.fn source.fn).var (slotBase + s)) = .any := by
        rw [cellsL_cert]
        exact (arrLayoutOk_parts adm.arrLayoutOk).shapeVarsOk sourceLookup (by omega)
      rw [hany] at himm
      cases himm

end RcDropSlot

end IxCC.Cfg.Rc.Proof.Array.Cells
