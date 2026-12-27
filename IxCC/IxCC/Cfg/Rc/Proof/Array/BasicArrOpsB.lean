import IxCC.Cfg.Rc.Proof.Array.BasicArrOpsA
import IxCC.Rt.Rc.Array.Proof.UnifiedOps

/-! # Certified RC Array Primitive Step & Preservation (`IxCC.Cfg.Rc.Proof.Array.BasicArrOpsB`) -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array

variable {nc : Bool}

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Own IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

section ArrPrimStep
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {config : Rt.Config} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
  {main clock : Nat} {sourceJoins : List Fir.JEntry} {borrows : Own.Plain.BorrowSigs}
  {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {duns : Own.Plain.DunSigs}

theorem arr_prim_resValRepOkN {F : Fir.Program} {L : Raw.ArrLayout} {natCells : Bool}
    {H H' : Own.Heap nc}
    {addresses addrs' : AddressMap} {mem mem' : X86.Memory} {external : Nat → Nat}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    {f x : Nat} {Γ : Ctx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {op : Src.ArrOp} {args : List Fir.Arg} {k : Own.Plain.Code}
    {vs : List Own.RVal} {ws : List Fir.Val} {res : Own.RVal} {logical : Fir.Val}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : Own.Rc.HeapOk H)
    (hparts : ArrLayoutOkParts F L)
    (hshape : ArrPrimShape F L H addresses mem f Γ sourceEnv ownedEnv
      (.bind x (.prim (.arr op) args) k))
    (havail : ∀ y, Fir.Arg.var y ∈ args → Γ.avail y = true)
    (hvs : Own.evalArgs ownedEnv args = some vs)
    (hws : Fir.evalArgs sourceEnv args = some ws)
    (hds : Sem.Forall2 (Own.Proof.Den H) vs ws)
    (hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v)
    (hnoArrCtor : !F.ctors.any (·.key == .arr) = true)
    (heval : Own.Plain.evalArr H op vs (Fir.listCtors F.ctors F.known) = .ok (res, H'))
    (hdenRes : Own.Proof.Den H' res logical)
    (hvalOk : Fir.Shape.ValOk L.cert Fir.Shape.arrEnc
      ((L.cert.fn f).var x) logical)
    (hak : ArrKindsPreserved H H' addresses addrs' mem mem')
    (hlb : LiveBack H H')
    (hresKind : ArrResKindOk op (ArrayNative.arrOpKind L f x op args natCells) addrs' mem' res)
    (hofl : nc = true → op ≠ .ofLimbs) :
    ValRepOk L.cert (arrRepModel H' addrs' mem') ((L.cert.fn f).var x) res := by
  obtain ⟨fsA, href, hcodeOk⟩ := hshape.codeOk
  obtain ⟨hrhsOk, _⟩ := codeOk_bind_arr_inv hcodeOk
  have hdstArrBase : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      ((L.cert.fn f).var x) = .any ∨
        ∃ e n, ((L.cert.fn f).var x) = .arr e n := fun h1 h2 h3 h4 => by
    rcases rhsOk_arr_dst_shape h1 h2 h3 h4 hrhsOk with hAny | ⟨e, n, hArr⟩
    · exact .inl ((href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny)
    · exact .inr ⟨e, n, (href.var_arr_iff x e n).mp hArr⟩
  have hflows := hshape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := hshape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  let cert := L.cert
  let fs := cert.fn f
  let tbl := Fir.ShapeInfer.allBoxedTable cert
  let dst := fs.var x
  let rep0 := arrRepModel H addresses mem
  let rep1 := arrRepModel H' addrs' mem'
  have hlen : vs.length = args.length := Own.evalArgs_length ownedEnv hvs
  have hArgOkLe : ∀ {fs' : Fir.Shape.FunShapes} {a : Fir.Arg} {σ : Shape.Shape}, Fir.Shape.ArgOk fs' a σ →
      (Fir.Shape.argShape fs' a).le σ = true := by
    intro fs' a σ ha
    cases ha with
    | var h | nat h | erased h => exact h
    | str => rfl
  have hCtorFieldsWf : ∀ {d : Nat} {D : Shape.DataDecl Key.CtorKey} {k : Key.CtorKey}
      {fl : List Shape.Shape}, cert.data? d = some D → (k, fl) ∈ D.ctors →
      Fir.Shape.ctorFields D k = some fl := by
    intro d D k fl hD hm
    unfold Fir.Shape.ctorFields
    cases hf : D.ctors.find? (·.1 == k) with
    | none => exfalso; have := List.find?_eq_none.mp hf (k, fl) hm; simp at this
    | some pr =>
      have hmPr := List.mem_of_find?_eq_some hf
      have hkPr : pr.1 = k := beq_iff_eq.mp (List.find?_some (p := fun (z : Key.CtorKey × List Shape.Shape) => z.1 == k) hf)
      have hEq := hparts.checked.wf d D hD k pr.2 fl (hkPr ▸ hmPr) hm
      simp [hEq]
  have hargRep0 : ∀ i a v, args[i]? = some a → vs[i]? = some v →
      ValRepOk cert rep0 (Fir.Shape.argShape fs a) v := fun i a v ha hv =>
    arrPrimShape_arg_valRepOk hshape (arr_evalArgs_nth hvs hws hds ha hv).1
      (fun y hy => by subst hy; exact havail y (List.mem_of_getElem? ha))
  -- Helper: preserve a `ValRepOk` element from `H` into `H'` once it denotes in `H'`
  have hpresElem : ∀ {σ : Shape.Shape} {u : Own.RVal},
      ValRepOk cert rep0 σ u → Own.Plain.Bounded H.size u → (∃ w, Own.Proof.Den H' u w) →
      ValRepOk cert rep1 σ u := fun h0 hb0 hd1 =>
    ValRepOk_preserve hready hHok hak hlb.2 h0 hd1 hb0
  have hpresBox : ∀ {u : Own.RVal},
      AllBoxed rep0 u → Own.Plain.Bounded H.size u → (∃ w, Own.Proof.Den H' u w) →
      AllBoxed rep1 u := fun h0 hb0 hd1 =>
    AllBoxed_preserve hready hHok hak hlb.2 hd1 hb0 h0
  -- Helper: `Bounded H.size` for any element inside an array argument `v ∈ vs`
  have hElemBnd : ∀ {a : Own.RVal} {xs : List Own.RVal},
      Own.Plain.Bounded H.size a → a.asArr H = some xs → ∀ u ∈ xs, Own.Plain.Bounded H.size u := by
    intro a xs hba has u hu
    cases a with
    | lit _ | erased => simp [rval_asArr_lit, rval_asArr_erased] at has
    | ctor0 _ =>
      rw [rval_asArr_ctor0] at has; split at has <;> cases has; cases hu
    | loc ℓ =>
      rw [Own.RVal.asArr_loc] at has
      cases hc : H.cell? ℓ with
      | none => simp [hc] at has
      | some cell =>
        cases cell with
        | dead => simp [hc] at has
        | live rc m bd =>
          simp only [hc] at has; split at has
          · simp only [Option.some.injEq] at has; subst has
            cases u with
            | lit _ | ctor0 _ | erased => trivial
            | loc ch =>
              have hlt := Own.Proof.cell?_some hc
              have := (hHok ℓ rc m bd hc).2.2.2.2 ch hu
              show ch < H.size; omega
          · cases has
  -- Helper: extract live array cell body of `res` when `placeArr H op vs us = .ok (res, H')`
  have hplaceArr : ∀ {us : List Own.RVal},
      Own.Plain.placeArr H op vs us = .ok (res, H') →
      (res = .ctor0 (Fir.arrInfo 0) ∧ us = []) ∨
      (∃ l r m bd, res = .loc l ∧ us ≠ [] ∧ H'.cell? l = some (.live r m bd) ∧
        bd.ctor = Fir.arrInfo bd.fields.length ∧ bd.fields = us ∧
        (∀ u ∈ us, ∃ w, Own.Proof.Den H' u w)) := by
    intro us hp
    cases us with
    | nil =>
      simp only [Own.Plain.placeArr] at hp
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
      | none => simp [hd, Sem.Result.ofOption] at hp
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
        exact .inl ⟨hp.1.symm, rfl⟩
    | cons u0 us' =>
      have hlocCell : ∀ {l : Nat} {Hmid : Own.Heap nc} {dropVs : List Own.RVal},
          res = .loc l →
          Hmid.cell? l = some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) →
          Own.Rc.dropAll Hmid dropVs = some H' →
          ∃ r m bd, H'.cell? l = some (.live r m bd) ∧
            bd.ctor = Fir.arrInfo bd.fields.length ∧ bd.fields = u0 :: us' ∧
            (∀ u ∈ u0 :: us', ∃ w, Own.Proof.Den H' u w) := by
        intro l Hmid dropVs hresLoc hcellMid hdrop
        subst hresLoc
        obtain ⟨r, m, bd, ws', hc', htl⟩ := den_loc_fields hdenRes
        have hltMid : l < Hmid.size := Own.Proof.cell?_some hcellMid
        obtain ⟨r0, hc0⟩ := (LiveBack.of_dropAll Hmid dropVs hdrop).2 l r m bd hltMid hc'
        rw [hcellMid] at hc0; cases hc0
        have hmemDen : ∀ {as : List Own.RVal} {bs : List Fir.Val},
            Sem.Forall2 (Own.Proof.Den H') as bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H' u w := by
          intro as bs h
          induction h with
          | nil => intro _ hm; cases hm
          | cons hd _ ih =>
            intro u hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨_, hd⟩
            · exact ih u hm'
        exact ⟨r, .dyn, Own.Plain.arrBody (u0 :: us'), hc', rfl, rfl,
          hmemDen (Own.Proof.dens_of_toFirList (Nat.le_succ _) htl)⟩
      simp only [Own.Plain.placeArr] at hp
      cases hin : Own.Plain.inPlace H op vs with
      | some p =>
        simp only [hin, Own.Plain.placeInPlace] at hp
        cases hre : Own.Rc.reuseCell H p.1 (Own.Plain.arrBody (u0 :: us')) with
        | none => simp [hre] at hp
        | some q =>
          simp only [hre] at hp
          cases hd : Own.Rc.dropAll q.2 p.2 with
          | none => simp [hd, Sem.Result.ofOption] at hp
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            unfold Own.Rc.reuseCell at hre
            split at hre
            · cases hre
              have hcellMid : ((Own.Rc.setCell H p.1 .dead).alloc .rc (Own.Plain.arrBody (u0 :: us'))).2.cell?
                  (Own.Rc.setCell H p.1 .dead).size =
                  some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) := by
                simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc (Own.Rc.setCell H p.1 .dead) _
              obtain ⟨r, m, bd, hc', hct, hbf, hdenU⟩ := hlocCell rfl hcellMid hd
              exact .inr ⟨_, r, m, bd, rfl, List.cons_ne_nil _ _, hc', hct, hbf, hdenU⟩
            · cases hre
      | none =>
        simp only [hin, Own.Plain.placeCopy] at hp
        cases hi : Own.Plain.incList H (u0 :: us') with
        | none => simp [hi] at hp
        | some H₁ =>
          simp only [hi] at hp
          cases hd : Own.Rc.dropAll (H₁.alloc .rc (Own.Plain.arrBody (u0 :: us'))).2
              (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) with
          | none => simp [hd, Sem.Result.ofOption] at hp
          | some H₂ =>
            simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            have hcellMid : (H₁.alloc .rc (Own.Plain.arrBody (u0 :: us'))).2.cell? H₁.size =
                some (.live 1 .dyn (Own.Plain.arrBody (u0 :: us'))) := by
              simpa [Own.AllocPol.mode] using Own.Proof.alloc_cell .rc H₁ _
            obtain ⟨r, m, bd, hc', hct, hbf, hdenU⟩ := hlocCell rfl hcellMid hd
            exact .inr ⟨_, r, m, bd, rfl, List.cons_ne_nil _ _, hc', hct, hbf, hdenU⟩
  -- Helper: finish an array-returning op once `placeArr H op vs us = .ok (res, H')` and we know
  -- how every `u ∈ us` satisfies `ValRepOk cert rep1 e u` (if `dst = .arr e len`) or `AllBoxed rep1 u` (if `dst = .any`)!
  have hfinishArr : ∀ {us : List Own.RVal},
      Own.Plain.placeArr H op vs us = .ok (res, H') →
      (∀ l, res = .loc l → LiveArrKind addrs' mem' l (Raw.ArrLayout.shapeArrKind dst)) →
      (∀ e len, dst = .arr e len → ∀ u ∈ us, (∃ w, Own.Proof.Den H' u w) → ValRepOk cert rep1 e u) →
      (dst = .any → ∀ u ∈ us, (∃ w, Own.Proof.Den H' u w) → AllBoxed rep1 u) →
      (dst = .any ∨ ∃ e len, dst = .arr e len) →
      ValRepOk cert rep1 dst res := by
    intro us hp hkind helem hbox hdstShape
    rcases hplaceArr hp with ⟨rfl, rfl⟩ | ⟨l, r, m, bd, rfl, _, hc', hct, hbf, hdenU⟩
    · rcases hdstShape with hAny | ⟨e, len, hArr⟩
      · rw [hAny]
        exact .any (.arr (k := none) (xs := []) (by simp [rep1, arrRepModel])
          (fun _ h => by cases h) (fun _ h => nomatch h))
      · rw [hArr]
        exact .arr (k := none) (xs := []) (by simp [rep1, arrRepModel])
          (fun _ h => by cases h) (fun _ h => nomatch h)
    · have hkL := hkind l rfl
      have hcs := cellShapeElemKind_of_liveArrKind hkL
      have hasArr : rep1.asArr (.loc l) = some (some (cellShapeElemKind addrs' mem' l), bd.fields) := by
        simp [rep1, arrRepModel, hc', hct]
      rcases hdstShape with hAny | ⟨e, len, hArr⟩
      · rw [hAny] at hcs ⊢
        have hboxK : cellShapeElemKind addrs' mem' l = .boxed := by
          simpa [Raw.ArrLayout.shapeArrKind, rtElemKindToShape] using hcs
        exact .any (.arr hasArr (fun k' h => by cases h; exact hboxK)
          fun u hu => hbox hAny u (hbf ▸ hu) (hdenU u (hbf ▸ hu)))
      · rw [hArr] at hcs ⊢
        have heK : cellShapeElemKind addrs' mem' l = e.elemKind := by
          simpa [Raw.ArrLayout.shapeArrKind, rtElemKindToShape_inv] using hcs
        exact .arr hasArr (fun k' h => by cases h; exact heK)
          fun u hu => helem e len hArr u (hbf ▸ hu) (hdenU u (hbf ▸ hu))
  -- Helper: extract `ValRepOk cert rep0 e u` or `AllBoxed rep0 u` for elements of an input array `a`
  have hInArrElems : ∀ {a : Own.RVal} {xs : List Own.RVal} {σ : Shape.Shape},
      a.asArr H = some xs → ValRepOk cert rep0 σ a →
      (∀ e len, σ = .arr e len → ∀ u ∈ xs, ValRepOk cert rep0 e u) ∧
      (AllBoxed rep0 a → ∀ u ∈ xs, AllBoxed rep0 u) := by
    intro a xs σ hasA hrepA
    cases a with
    | lit _ | erased => simp [rval_asArr_lit, rval_asArr_erased] at hasA
    | ctor0 c =>
      rw [rval_asArr_ctor0] at hasA
      split at hasA
      · cases hasA; exact ⟨(fun _ _ _ _ hu => nomatch hu), (fun _ _ hu => nomatch hu)⟩
      · cases hasA
    | loc l =>
      rw [Own.RVal.asArr_loc] at hasA
      cases hc : H.cell? l with
      | none => simp [hc] at hasA
      | some cell =>
        cases cell with
        | dead => simp [hc] at hasA
        | live r m bd =>
          simp only [hc] at hasA; split at hasA
          · rename_i hkey
            simp only [Option.some.injEq] at hasA; subst hasA
            obtain ⟨_, slot, _, _, _, hlc⟩ := hready.idle.live_slot hc
            cases hlc with
            | ctor hne _ _ => exact absurd hkey.1 hne
            | nat n hb _ _ hlc hnc =>
              subst hb hnc
              have hge := hlc.ge
              simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hkey
            | arr hctorEq _ _ _ _ _ _ _ =>
              have hA' : rep0.asArr (.loc l) = some (some (cellShapeElemKind addresses mem l), bd.fields) := by
                simp [rep0, arrRepModel, hc, hctorEq]
              refine ⟨fun e len hσ u hu => ?_, fun hbox u hu => ?_⟩
              · subst hσ
                cases hrepA with
                | arr hA _ hElems => rw [hA'] at hA; cases hA; exact hElems u hu
              · cases hbox with
                | arr hA _ hElems => rw [hA'] at hA; cases hA; exact hElems u hu
                | ctor hNoA _ _ => rw [hA'] at hNoA; cases hNoA
                | atom hNoA _ => rw [hA'] at hNoA; cases hNoA
          · cases hasA
  -- Helper: shape of `dst` from `RhsOk` for any array-producing op (`op ≠ .size, .get, .toList, .ofLimbs`)
  have hdstArrShape : op ≠ .size → op ≠ .get → op ≠ .toList → op ≠ .ofLimbs →
      dst = .any ∨ ∃ e len, dst = .arr e len := hdstArrBase
  -- Now dispatch cleanly on all 12 `Src.ArrOp`s (the representation primitives have no wrapper)!
  cases op with
  | toLimbs =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some n =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, show (NatRep.limbsOf n).map (fun k => Own.PVal.val (.lit (.nat k))) =
        ((NatRep.limbsOf n).map (fun k => Own.RVal.lit (.nat k))).map .val by simp,
        pvals_map_val] at heval
      have hfl := hflows.1; dsimp only at hfl
      have hlimbRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .toLimbs) [a0] →
          ∀ e len, τ = .arr e len → ShapeLeRep (.natLt (2 ^ 64)) e := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr _ harr =>
          cases hEq
          cases harr with
          | toLimbs => intro e len hEq2; cases hEq2; exact ShapeLeRep.refl _
          | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact ShapeLeRep.to_any _
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e len hEq2; subst hEq2
          cases σ' with
          | arr e0 len0 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            exact ShapeLeRep.trans (ih hEq e0 len0 rfl) (ShapeLeRep.of_le hle.1)
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e len hdst u hu _
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        exact flowOkRep_sound_rep hparts.allBoxedOk
          (hlimbRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst)) hfl (.natLt (.atom rfl rfl))
      · intro _ u hu _
        obtain ⟨k, _, rfl⟩ := List.mem_map.1 hu
        exact .atom rfl rfl
  | ofLimbs =>
    obtain rfl : nc = false := by
      cases nc with
      | false => rfl
      | true => exact absurd rfl (hofl rfl)
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some xs =>
      cases hl : Src.ArrOp.limbVals (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat xs with
      | none => simp [Src.ArrOp.eval, ha, hl] at heval
      | some ls =>
        simp only [Src.ArrOp.eval, ha, hl] at heval
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .ofLimbs).args [v0]) with
        | none => simp [hd, Own.pmodel, Sem.Result.ofOption] at heval
        | some H₁ =>
          simp only [hd, Option.map_some, Own.Plain.placeVal, Sem.Result.ofOption] at heval
          obtain ⟨rfl, -⟩ := heval
          have hfl := hflows.1; dsimp only at hfl
          have hnatRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ →
              r = .prim (.arr .ofLimbs) [a0] → ShapeLeRep .nat τ := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact ShapeLeRep.to_any _
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; exact ShapeLeRep.to_any _
            | arr _ harr =>
              cases hEq
              cases harr with
              | ofLimbs => exact ShapeLeRep.refl _
              | arrAny _ _ _ h4 => exact absurd rfl h4
              | any => exact ShapeLeRep.to_any _
            | @weaken _ σ' _ _ hle ih => exact ShapeLeRep.trans (ih hEq) (ShapeLeRep.of_le hle)
            | _ => cases hEq
          have hle0 := hnatRule hrhsOk rfl
          have hnot : ∀ k, fsA.var x ≠ .natLt k := fun k h => by
            rw [h] at hle0; simp [ShapeLeRep] at hle0
          rw [href.var_eq_of_not_natLt x hnot] at hle0
          exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl (.nat (.atom rfl rfl))
  | empty =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some _ =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, Own.Plain.pvals] at heval
      exact hfinishArr heval
        (fun l hl => by
          rcases hplaceArr heval with ⟨h0, _⟩ | ⟨_, _, _, _, _, hne, _⟩
          · rw [h0] at hl; cases hl
          · exact absurd rfl hne)
        (fun _ _ _ _ hm => nomatch hm)
        (fun _ _ hm => nomatch hm) (hdstArrShape (by decide) (by decide) (by decide) (by decide))
  | size =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel] at heval
      cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .size).args [v0]) with
      | none => simp [hd, Sem.Result.ofOption] at heval
      | some H₁ =>
        simp only [hd, Option.map_some, Sem.Result.ofOption,
          Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        have hlogNat : logical = .lit (.nat ps.length) :=
          (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hdenRes : Fir.Val.lit (.nat ps.length) = logical).symm
        subst hlogNat
        exact valRepOk_of_lit_valOk hvalOk
  | get =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hi : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hi] at heval
      | some idx =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, ha, hi] at heval
        cases hget : (fs0.map Own.PVal.val)[idx]? with
        | none => simp [hget] at heval
        | some pv =>
          simp only [hget] at heval
          cases hget0 : fs0[idx]? with
          | none => simp [List.getElem?_map, hget0] at hget
          | some u =>
            simp only [List.getElem?_map, hget0, Option.map_some, Option.some.injEq] at hget; subst hget
            cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .get).args [v0, v1]) with
            | none => simp [hd, Sem.Result.ofOption] at heval
            | some H₁ =>
              simp only [hd, Option.map_some, Sem.Result.ofOption,
                Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              have huMem : u ∈ fs0 := List.mem_of_getElem? hget0
              have huBnd : Own.Plain.Bounded H.size u := hElemBnd (hbnd v0 (by simp)) hfs0 u huMem
              have hr0 := hargRep0 0 a0 v0 rfl rfl
              have hfl0 := hflows.1; dsimp only at hfl0
              -- Extract `e.le dst` from `hrhsOk` when `argShape fs a0 = .arr e _` (or `dst = .any` otherwise)
              have hgetRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .get) [a0, a1] →
                  τ = .any ∨ ∃ e len, Fir.Shape.argShape fsA a0 = .arr e len ∧ ShapeLeRep e τ := by
                intro r τ hr hEq
                induction hr with
                | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact .inl rfl
                | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
                | primAny => cases hEq; exact .inl rfl
                | arr hargsOk harr =>
                  cases hEq
                  cases harr with
                  | get =>
                    cases hargsOk with
                    | cons haOk _ =>
                      cases haOk with
                      | nat h | erased h => simp [Shape.Shape.le] at h
                      | @var y _ h =>
                        cases hsha : fsA.var y with
                        | arr e0 len0 =>
                          rw [hsha] at h
                          simp only [Shape.Shape.le, Bool.and_eq_true] at h
                          exact .inr ⟨e0, len0, by simp [Fir.Shape.argShape, hsha], ShapeLeRep.of_le h.1⟩
                        | _ => rw [hsha] at h; simp [Shape.Shape.le] at h
                  | arrAny _ hne _ => exact absurd rfl hne
                  | any => exact .inl rfl
                | @weaken _ _ τ' _ hle ih =>
                  rcases ih hEq with rfl | ⟨e0, len0, hsha, hle0⟩
                  · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                  · exact .inr ⟨e0, len0, hsha, ShapeLeRep.trans hle0 (ShapeLeRep.of_le hle)⟩
                | _ => cases hEq
              cases hs0 : Fir.Shape.argShape fs a0 with
              | arr e len =>
                rw [hs0] at hr0 hfl0
                have huRep0 := (hInArrElems hfs0 hr0).1 e len rfl u huMem
                have huRep1 := hpresElem huRep0 huBnd ⟨logical, hdenRes⟩
                have hle : ShapeLeRep e dst := by
                  rcases hgetRule hrhsOk rfl with hAny | ⟨e0, len0, hsha, hle0⟩
                  · have hAny0 : dst = .any :=
                      (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                    rw [hAny0]; exact ShapeLeRep.to_any e
                  · have hsha0 := (href.argShape_arr_iff a0 e0 len0).mp hsha
                    rw [hs0] at hsha0; cases hsha0
                    exact ShapeLeRep.trans hle0 (ShapeLeRep.of_le (href.var_le x))
                exact flowOkRep_sound_rep hparts.allBoxedOk hle hfl0 huRep1
              | _ =>
                rw [hs0] at hr0 hfl0
                simp only [Bool.and_eq_true] at hfl0
                have hbox0 := (hInArrElems hfs0 hr0).2 (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl0.1) u huMem
                have hbox1 := hpresBox hbox0 huBnd ⟨logical, hdenRes⟩
                rcases hgetRule hrhsOk rfl with hAny | ⟨e0, len0, hsha, _⟩
                · have hAny0 : ((L.cert.fn f).var x) = .any :=
                    (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
                  rw [hAny0]; exact .any hbox1
                · have hsha0 := (href.argShape_arr_iff a0 e0 len0).mp hsha
                  rw [hs0] at hsha0; cases hsha0
  | replicate =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v0) with
    | none => simp [Src.ArrOp.eval, hn] at heval
    | some n =>
      simp only [Src.ArrOp.eval, hn] at heval
      simp only [Own.pmodel, show List.replicate n (Own.PVal.val v1) =
        (List.replicate n v1).map .val by simp, pvals_map_val] at heval
      have hr1 := hargRep0 1 a1 v1 rfl rfl
      have hb1 : Own.Plain.Bounded H.size v1 := hbnd v1 (by simp)
      have hfl := hflows.1; dsimp only at hfl
      have hrepRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .replicate) [a0, a1] →
          ∀ e len, τ = .arr e len → ShapeLeRep (Fir.Shape.argShape fsA a1) e := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | replicate hle =>
            intro e len hEq2; cases hEq2
            cases hargsOk with
            | cons _ hrest =>
              cases hrest with
              | cons ha1 _ =>
                cases ha1 with
                | var h | nat h | erased h => exact ShapeLeRep.trans (ShapeLeRep.of_le h) (ShapeLeRep.of_le hle)
                | str => exact ShapeLeRep.of_le hle
          | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact ShapeLeRep.to_any _
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e len hEq2; subst hEq2
          cases σ' with
          | arr e0 len0 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            exact ShapeLeRep.trans (ih hEq e0 len0 rfl) (ShapeLeRep.of_le hle.1)
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e len hdst u hu hdenU
        have rflU : u = v1 := List.eq_of_mem_replicate hu; subst rflU
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        exact href.flowOkRep_sound_rep hparts.allBoxedOk
          (hrepRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst)) hfl (hpresElem hr1 hb1 hdenU)
      · intro hdst u hu hdenU
        have rflU : u = v1 := List.eq_of_mem_replicate hu; subst rflU
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl; simp only [Bool.and_eq_true] at hfl
        exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.2 rfl (hpresElem hr1 hb1 hdenU)
  | set =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hi : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hi] at heval
      | some idx =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, ha, hi] at heval
        by_cases hlt : idx < (fs0.map Own.PVal.val).length
        · simp only [hlt, ↓reduceIte, Own.pmodel, show (fs0.map Own.PVal.val).set idx (.val v2) =
            (fs0.set idx v2).map .val by simp [List.map_set], pvals_map_val] at heval
          have hr0 := hargRep0 0 a0 v0 rfl rfl
          have hr2 := hargRep0 2 a2 v2 rfl rfl
          have hb0 := hbnd v0 (by simp)
          have hb2 := hbnd v2 (by simp)
          have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
          have hsetRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .set) [a0, a1, a2] →
              ∀ e' len', τ = .arr e' len' →
                e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                  ShapeLeRep e0 e' ∧ ShapeLeRep (Fir.Shape.argShape fsA a2) e') := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; intro _ _ h; cases h
            | arr hargsOk harr =>
              cases hEq
              cases harr with
              | set hleV =>
                intro e' len' hEq2; cases hEq2
                cases hargsOk with
                | cons ha0 h1 =>
                  cases h1 with
                  | cons _ h2 =>
                    cases h2 with
                    | cons ha2 _ =>
                      have h0 := hArgOkLe ha0
                      have h2' := hArgOkLe ha2
                      cases hsa : Fir.Shape.argShape fsA a0 with
                      | arr e0 len0 =>
                        rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                        exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.trans (ShapeLeRep.of_le h2') (ShapeLeRep.of_le hleV)⟩
                      | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
              | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
              | any => intro _ _ h; cases h
            | @weaken _ σ' _ _ hle ih =>
              intro e' len' hEq2; subst hEq2
              cases σ' with
              | arr e1 len1 =>
                simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1, h2⟩
                · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
              | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          refine hfinishArr heval
            (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
            ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
          · intro e' len' hdst u hu hdenU
            have huCase : u ∈ fs0 ∨ u = v2 := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              by_cases hji : j = idx
              · subst hji; right; simp [List.getElem_set_self]
              · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
            rcases hsetRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, hsaA, hle0, hle2⟩
            · -- `e' = .any`: flow from `sa` and `a2` to `.any` gives `AllBoxed`!
              dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hflSa : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs a0) (.arr .any len') = true := hfl.1.2
              have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hflSa (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              rcases huCase with hu0 | rfl
              · exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
              · cases hs0 : Fir.Shape.argShape fs a0 with
                | arr e0 _ =>
                  rw [hs0] at hfl hflSa
                  simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hflSa
                  exact valRepOk_flow2 hparts.allBoxedOk (ShapeLeRep.to_any _) hfl.1.1 hflSa.2 (hpresElem hr2 hb2 hdenU)
                | _ =>
                  rw [hs0] at hfl
                  exact .any (valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr2 hb2 hdenU))
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfl
              rcases huCase with hu0 | rfl
              · have huRep1 := hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
                exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2.2 huRep1
              · exact href.valRepOk_flow2 hparts.allBoxedOk hle2 hfl.1.1 hfl.1.2.2 (hpresElem hr2 hb2 hdenU)
          · intro hdst u hu hdenU
            have huCase : u ∈ fs0 ∨ u = v2 := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
              by_cases hji : j = idx
              · subst hji; right; simp [List.getElem_set_self]
              · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem _
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.2 rfl hr0
            rcases huCase with hu0 | rfl
            · exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
            · cases hs0 : Fir.Shape.argShape fs a0 with
              | arr e0 _ =>
                rw [hs0] at hfl
                have hboxE0 : Fir.ShapeInfer.shapeAllBoxed tbl e0 = true := by
                  have h1 := hfl.1.2
                  simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h1
                  exact h1.1.2
                exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 hboxE0 (hpresElem hr2 hb2 hdenU)
              | _ =>
                rw [hs0] at hfl
                exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr2 hb2 hdenU)
        · simp only [hlt, ↓reduceIte] at heval; cases heval
  | push =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel, show fs0.map Own.PVal.val ++ [Own.PVal.val v1] =
        (fs0 ++ [v1]).map .val by simp, pvals_map_val] at heval
      have hr0 := hargRep0 0 a0 v0 rfl rfl
      have hr1 := hargRep0 1 a1 v1 rfl rfl
      have hb0 := hbnd v0 (by simp)
      have hb1 := hbnd v1 (by simp)
      have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
      have hpushRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .push) [a0, a1] →
          ∀ e' len', τ = .arr e' len' →
            e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
              ShapeLeRep e0 e' ∧ ShapeLeRep (Fir.Shape.argShape fsA a1) e') := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | push hleV =>
            intro e' len' hEq2; cases hEq2
            cases hargsOk with
            | cons ha0 h1 =>
              cases h1 with
              | cons ha1 _ =>
                have h0 := hArgOkLe ha0
                have h1' := hArgOkLe ha1
                cases hsa : Fir.Shape.argShape fsA a0 with
                | arr e0 len0 =>
                  rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                  exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.trans (ShapeLeRep.of_le h1') (ShapeLeRep.of_le hleV)⟩
                | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
          | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e' len' hEq2; subst hEq2
          cases σ' with
          | arr e1 len1 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1, h2⟩
            · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
            · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e' len' hdst u hu hdenU
        have huCase : u ∈ fs0 ∨ u = v1 := by simpa using hu
        rcases hpushRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
          rfl | ⟨e0, len0, hsaA, hle0, hle1⟩
        · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hflSa : Fir.ShapeInfer.flowOkRep tbl (Fir.Shape.argShape fs a0) (.arr .any len') = true := hfl.1.2
          have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hflSa (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
          rcases huCase with hu0 | rfl
          · exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
          · cases hs0 : Fir.Shape.argShape fs a0 with
            | arr e0 _ =>
              rw [hs0] at hfl hflSa
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hflSa
              exact valRepOk_flow2 hparts.allBoxedOk (ShapeLeRep.to_any _) hfl.1.1 hflSa.2 (hpresElem hr1 hb1 hdenU)
            | _ =>
              rw [hs0] at hfl
              exact .any (valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr1 hb1 hdenU))
        · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
          dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
          simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true, beq_iff_eq] at hfl
          rcases huCase with hu0 | rfl
          · have huRep1 := hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
            exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2.2 huRep1
          · exact href.valRepOk_flow2 hparts.allBoxedOk hle1 hfl.1.1 hfl.1.2.2 (hpresElem hr1 hb1 hdenU)
      · intro hdst u hu hdenU
        have huCase : u ∈ fs0 ∨ u = v1 := by simpa using hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        have hboxA : AllBoxed rep0 v0 := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.2 rfl hr0
        rcases huCase with hu0 | rfl
        · exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
        · cases hs0 : Fir.Shape.argShape fs a0 with
          | arr e0 _ =>
            rw [hs0] at hfl
            have hboxE0 : Fir.ShapeInfer.shapeAllBoxed tbl e0 = true := by
              have h1 := hfl.1.2
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Fir.ShapeInfer.shapeAllBoxed, Bool.and_eq_true] at h1
              exact h1.1.2
            exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 hboxE0 (hpresElem hr1 hb1 hdenU)
          | _ =>
            rw [hs0] at hfl
            exact valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1 rfl (hpresElem hr1 hb1 hdenU)
  | pop =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
      simp only [Src.ArrOp.eval, ha] at heval
      simp only [Own.pmodel, show (fs0.map Own.PVal.val).dropLast =
        fs0.dropLast.map .val by simp [List.map_dropLast], pvals_map_val] at heval
      have hr0 := hargRep0 0 a0 v0 rfl rfl
      have hb0 := hbnd v0 (by simp)
      have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
      have hpopRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .pop) [a0] →
          ∀ e' len', τ = .arr e' len' →
            e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧ ShapeLeRep e0 e') := by
        intro r τ hr hEq
        induction hr with
        | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
        | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
        | primAny => cases hEq; intro _ _ h; cases h
        | arr hargsOk harr =>
          cases hEq
          cases harr with
          | pop =>
            intro e' len' hEq2; cases hEq2
            cases hargsOk with
            | cons ha0 _ =>
              have h0 := hArgOkLe ha0
              cases hsa : Fir.Shape.argShape fsA a0 with
              | arr e0 len0 =>
                rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1⟩
              | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
          | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
          | any => intro _ _ h; cases h
        | @weaken _ σ' _ _ hle ih =>
          intro e' len' hEq2; subst hEq2
          cases σ' with
          | arr e1 len1 =>
            simp only [Shape.Shape.le, Bool.and_eq_true] at hle
            rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1⟩
            · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
            · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
          | _ => simp [Shape.Shape.le] at hle
        | _ => cases hEq
      refine hfinishArr heval
        (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
        ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
      · intro e' len' hdst u hu hdenU
        have hu0 : u ∈ fs0 := List.dropLast_subset fs0 hu
        rcases hpopRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
          rfl | ⟨e0, len0, hsaA, hle0⟩
        · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
          exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
        · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
          dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
          simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
          exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2
            (hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
      · intro hdst u hu hdenU
        have hu0 : u ∈ fs0 := List.dropLast_subset fs0 hu
        dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
        have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 rfl hr0
        exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
  | extract =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some ps =>
      cases hs : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hs] at heval
      | some s0 =>
        cases ht : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v2) with
        | none => simp [Src.ArrOp.eval, ha, hs, ht] at heval
        | some t0 =>
          obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
          have hexMap : Src.ArraySpec.extractList (fs0.map Own.PVal.val) s0 t0 =
              (Src.ArraySpec.extractList fs0 s0 t0).map .val := by
            simp [Src.ArraySpec.extractList, List.map_drop, List.map_take]
          simp only [Src.ArrOp.eval, ha, hs, ht] at heval
          simp only [Own.pmodel, hexMap, pvals_map_val] at heval
          have hr0 := hargRep0 0 a0 v0 rfl rfl
          have hb0 := hbnd v0 (by simp)
          have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
          have hexRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .extract) [a0, a1, a2] →
              ∀ e' len', τ = .arr e' len' →
                e' = .any ∨ (∃ e0 len0, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧ ShapeLeRep e0 e') := by
            intro r τ hr hEq
            induction hr with
            | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
            | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
            | primAny => cases hEq; intro _ _ h; cases h
            | arr hargsOk harr =>
              cases hEq
              cases harr with
              | extract =>
                intro e' len' hEq2; cases hEq2
                cases hargsOk with
                | cons ha0 _ =>
                  have h0 := hArgOkLe ha0
                  cases hsa : Fir.Shape.argShape fsA a0 with
                  | arr e0 len0 =>
                    rw [hsa] at h0; simp only [Shape.Shape.le, Bool.and_eq_true] at h0
                    exact .inr ⟨e0, len0, rfl, ShapeLeRep.of_le h0.1⟩
                  | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
              | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
              | any => intro _ _ h; cases h
            | @weaken _ σ' _ _ hle ih =>
              intro e' len' hEq2; subst hEq2
              cases σ' with
              | arr e1 len1 =>
                simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                rcases ih hEq e1 len1 rfl with rfl | ⟨e0, len0, hsa, h1⟩
                · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · exact .inr ⟨e0, len0, hsa, ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
              | _ => simp [Shape.Shape.le] at hle
            | _ => cases hEq
          refine hfinishArr heval
            (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
            ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
          · intro e' len' hdst u hu hdenU
            have hu0 : u ∈ fs0 := Fir.Proof.Shape.mem_extractList hu
            rcases hexRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, hsaA, hle0⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              exact .any (hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.2
                (hpresElem ((hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU)
          · intro hdst u hu hdenU
            have hu0 : u ∈ fs0 := Fir.Proof.Shape.mem_extractList hu
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1 rfl hr0
            exact hpresBox ((hInArrElems hfs0 hr0).2 hboxA u hu0) (hElemBnd hb0 hfs0 u hu0) hdenU
  | append =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some psa =>
      cases hb : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hb] at heval
      | some psb =>
        obtain ⟨fsa, hfsa, rfl⟩ := pmodel_asArr_some ha
        obtain ⟨fsb, hfsb, rfl⟩ := pmodel_asArr_some hb
        simp only [Src.ArrOp.eval, ha, hb] at heval
        simp only [Own.pmodel, show fsa.map Own.PVal.val ++ fsb.map Own.PVal.val =
          (fsa ++ fsb).map .val by simp, pvals_map_val] at heval
        have hr0 := hargRep0 0 a0 v0 rfl rfl
        have hr1 := hargRep0 1 a1 v1 rfl rfl
        have hb0 := hbnd v0 (by simp)
        have hb1 := hbnd v1 (by simp)
        have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
        have happRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .append) [a0, a1] →
            ∀ e' len', τ = .arr e' len' →
              e' = .any ∨ (∃ e0 len0 e1 len1, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                Fir.Shape.argShape fsA a1 = .arr e1 len1 ∧ ShapeLeRep e0 e' ∧ ShapeLeRep e1 e') := by
          intro r τ hr hEq
          induction hr with
          | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
          | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
          | primAny => cases hEq; intro _ _ h; cases h
          | arr hargsOk harr =>
            cases hEq
            cases harr with
            | append =>
              intro e' len' hEq2; cases hEq2
              cases hargsOk with
              | cons ha0 h1 =>
                cases h1 with
                | cons ha1 _ =>
                  have h0 := hArgOkLe ha0
                  have h1' := hArgOkLe ha1
                  cases hsa : Fir.Shape.argShape fsA a0 with
                  | arr e0 len0 =>
                    cases hsb : Fir.Shape.argShape fsA a1 with
                    | arr e1 len1 =>
                      rw [hsa] at h0; rw [hsb] at h1'
                      simp only [Shape.Shape.le, Bool.and_eq_true] at h0 h1'
                      exact .inr ⟨e0, len0, e1, len1, rfl, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.of_le h1'.1⟩
                    | _ => rw [hsb] at h1'; simp [Shape.Shape.le] at h1'
                  | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
            | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
            | any => intro _ _ h; cases h
          | @weaken _ σ' _ _ hle ih =>
            intro e' len' hEq2; subst hEq2
            cases σ' with
            | arr em lenm =>
              simp only [Shape.Shape.le, Bool.and_eq_true] at hle
              rcases ih hEq em lenm rfl with rfl | ⟨e0, len0, e1, len1, hsa, hsb, h0, h1⟩
              · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · exact .inr ⟨e0, len0, e1, len1, hsa, hsb, ShapeLeRep.trans h0 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h1 (ShapeLeRep.of_le hle.1)⟩
            | _ => simp [Shape.Shape.le] at hle
          | _ => cases hEq
        refine hfinishArr heval
          (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
          ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
        · intro e' len' hdst u hu hdenU
          rcases List.mem_append.mp hu with hua | hub
          · rcases happRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨e0, len0, _, _, hsaA, _, hle0, _⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
              exact .any (hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU)
            · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.1.1.2
                (hpresElem ((hInArrElems hfsa hr0).1 e0 len0 hsa u hua) (hElemBnd hb0 hfsa u hua) hdenU)
          · rcases happRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
              rfl | ⟨_, _, e1, len1, _, hsbA, _, hle1⟩
            · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
              have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr1
              exact .any (hpresBox ((hInArrElems hfsb hr1).2 hboxB u hub) (hElemBnd hb1 hfsb u hub) hdenU)
            · have hsb := (href.argShape_arr_iff a1 e1 len1).mp hsbA
              dsimp only [dst, fs, cert] at hdst; rw [hsb, hdst] at hfl
              simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
              exact flowOkRep_sound_rep hparts.allBoxedOk hle1 hfl.1.1.2.2
                (hpresElem ((hInArrElems hfsb hr1).1 e1 len1 hsb u hub) (hElemBnd hb1 hfsb u hub) hdenU)
        · intro hdst u hu hdenU
          dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          rcases List.mem_append.mp hu with hua | hub
          · have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 rfl hr0
            exact hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU
          · have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 rfl hr1
            exact hpresBox ((hInArrElems hfsb hr1).2 hboxB u hub) (hElemBnd hb1 hfsb u hub) hdenU
  | copySlice =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
      simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases ha : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v0) with
    | none => simp [Src.ArrOp.eval, ha] at heval
    | some psa =>
      cases hs : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v1) with
      | none => simp [Src.ArrOp.eval, ha, hs] at heval
      | some s0 =>
        cases hb : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asArr (.val v2) with
        | none => simp [Src.ArrOp.eval, ha, hs, hb] at heval
        | some psb =>
          cases ht : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v3) with
          | none => simp [Src.ArrOp.eval, ha, hs, hb, ht] at heval
          | some t0 =>
            cases hn : (Own.pmodel H (Fir.listCtors F.ctors F.known)).asNat (.val v4) with
            | none => simp [Src.ArrOp.eval, ha, hs, hb, ht, hn] at heval
            | some n0 =>
              obtain ⟨fsa, hfsa, rfl⟩ := pmodel_asArr_some ha
              obtain ⟨fsb, hfsb, rfl⟩ := pmodel_asArr_some hb
              have hcsMap : Src.ArraySpec.copySliceList (fsa.map Own.PVal.val) s0 (fsb.map Own.PVal.val) t0 n0 =
                  (Src.ArraySpec.copySliceList fsa s0 fsb t0 n0).map .val := by
                simp [Src.ArraySpec.copySliceList, Src.ArraySpec.extractList,
                  List.map_drop, List.map_take, List.map_append]
              simp only [Src.ArrOp.eval, ha, hs, hb, ht, hn] at heval
              simp only [Own.pmodel, hcsMap, pvals_map_val] at heval
              have hr0 := hargRep0 0 a0 v0 rfl rfl
              have hr2 := hargRep0 2 a2 v2 rfl rfl
              have hb0 := hbnd v0 (by simp)
              have hb2 := hbnd v2 (by simp)
              have hfl := hflows.1; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
              have hcsRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .copySlice) [a0, a1, a2, a3, a4] →
                  ∀ e' len', τ = .arr e' len' →
                    e' = .any ∨ (∃ e0 len0 e2 len2, Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                      Fir.Shape.argShape fsA a2 = .arr e2 len2 ∧ ShapeLeRep e0 e' ∧ ShapeLeRep e2 e') := by
                intro r τ hr hEq
                induction hr with
                | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
                | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
                | primAny => cases hEq; intro _ _ h; cases h
                | arr hargsOk harr =>
                  cases hEq
                  cases harr with
                  | copySlice =>
                    intro e' len' hEq2; cases hEq2
                    cases hargsOk with
                    | cons ha0 h1 =>
                      cases h1 with
                      | cons _ h2 =>
                        cases h2 with
                        | cons ha2 _ =>
                          have h0 := hArgOkLe ha0
                          have h2' := hArgOkLe ha2
                          cases hsa : Fir.Shape.argShape fsA a0 with
                          | arr e0 len0 =>
                            cases hsb : Fir.Shape.argShape fsA a2 with
                            | arr e2 len2 =>
                              rw [hsa] at h0; rw [hsb] at h2'
                              simp only [Shape.Shape.le, Bool.and_eq_true] at h0 h2'
                              exact .inr ⟨e0, len0, e2, len2, rfl, rfl, ShapeLeRep.of_le h0.1, ShapeLeRep.of_le h2'.1⟩
                            | _ => rw [hsb] at h2'; simp [Shape.Shape.le] at h2'
                          | _ => rw [hsa] at h0; simp [Shape.Shape.le] at h0
                  | arrAny _ _ _ => intro e' len' hEq2; cases hEq2; exact .inl rfl
                  | any => intro _ _ h; cases h
                | @weaken _ σ' _ _ hle ih =>
                  intro e' len' hEq2; subst hEq2
                  cases σ' with
                  | arr em lenm =>
                    simp only [Shape.Shape.le, Bool.and_eq_true] at hle
                    rcases ih hEq em lenm rfl with rfl | ⟨e0, len0, e2, len2, hsa, hsb, h0, h2⟩
                    · cases e' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                    · exact .inr ⟨e0, len0, e2, len2, hsa, hsb, ShapeLeRep.trans h0 (ShapeLeRep.of_le hle.1), ShapeLeRep.trans h2 (ShapeLeRep.of_le hle.1)⟩
                  | _ => simp [Shape.Shape.le] at hle
                | _ => cases hEq
              refine hfinishArr heval
                (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
                ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
              · intro e' len' hdst u hu hdenU
                rcases Fir.Proof.Shape.mem_copySliceList hu with hua | hub
                · rcases hcsRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
                    rfl | ⟨e0, len0, _, _, hsaA, _, hle0, _⟩
                  · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                    have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr0
                    exact .any (hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU)
                  · have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
                    dsimp only [dst, fs, cert] at hdst; rw [hsa, hdst] at hfl
                    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
                    exact flowOkRep_sound_rep hparts.allBoxedOk hle0 hfl.1.1.1.2
                      (hpresElem ((hInArrElems hfsa hr0).1 e0 len0 hsa u hua) (hElemBnd hb0 hfsa u hua) hdenU)
                · rcases hcsRule hrhsOk rfl e' len' ((href.var_arr_iff x e' len').mpr hdst) with
                    rfl | ⟨_, _, e2, len2, _, hsbA, _, hle2⟩
                  · dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                    have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 (by simp [Fir.ShapeInfer.shapeAllBoxed, Shape.Shape.elemKind]) hr2
                    exact .any (hpresBox ((hInArrElems hfsb hr2).2 hboxB u hub) (hElemBnd hb2 hfsb u hub) hdenU)
                  · have hsb := (href.argShape_arr_iff a2 e2 len2).mp hsbA
                    dsimp only [dst, fs, cert] at hdst; rw [hsb, hdst] at hfl
                    simp only [Fir.ShapeInfer.flowOkRep, Fir.ShapeInfer.flowOkRepArr, Bool.and_eq_true] at hfl
                    exact flowOkRep_sound_rep hparts.allBoxedOk hle2 hfl.1.1.2.2
                      (hpresElem ((hInArrElems hfsb hr2).1 e2 len2 hsb u hub) (hElemBnd hb2 hfsb u hub) hdenU)
              · intro hdst u hu hdenU
                dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
                rcases Fir.Proof.Shape.mem_copySliceList hu with hua | hub
                · have hboxA := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.1 rfl hr0
                  exact hpresBox ((hInArrElems hfsa hr0).2 hboxA u hua) (hElemBnd hb0 hfsa u hua) hdenU
                · have hboxB := valRepOk_allBoxed_of_flow hparts.allBoxedOk hfl.1.1.2 rfl hr2
                  exact hpresBox ((hInArrElems hfsb hr2).2 hboxB u hub) (hElemBnd hb2 hfsb u hub) hdenU
  | ofList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hlc : Fir.listCtors F.ctors F.known with
    | none => simp [Src.ArrOp.eval, Own.pmodel, hlc] at heval
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      simp only [Src.ArrOp.eval, Own.pmodel, hlc, Own.PVal.asList] at heval
      cases hal : v0.asList nilC consC H with
      | none => simp [hal] at heval
      | some fs0 =>
        simp only [hal, Option.map_some, pvals_map_val] at heval
        have hconsNeArr : consC.key ≠ .arr := by
          intro hEq
          have hof := (Fir.listCtors_spec hlc).2.2.2.2.2
          unfold Fir.CtorInfo.ofKey at hof
          cases hf : F.ctors.find? (·.key == consC.key) with
          | none => simp [hf] at hof
          | some c' =>
            have hmem := List.mem_of_find?_eq_some hf
            have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == consC.key) hf
            rw [hEq] at hbeq
            have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
            simp [hany] at hnoArrCtor
        have hListElemBnd : ∀ (fuel : Nat) (vL : Own.RVal) (xs : List Own.RVal),
            Own.RVal.asListAux nilC consC H fuel vL = some xs →
            ∀ u ∈ xs, Own.Plain.Bounded H.size u := by
          intro fuel
          induction fuel with
          | zero =>
            intro vL xs haux u hu
            cases vL with
            | ctor0 _ => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hu
            | lit _ | loc _ | erased => simp [Own.RVal.asListAux] at haux
          | succ fuel ih =>
            intro vL xs haux u hu
            cases vL with
            | lit _ | erased => simp [Own.RVal.asListAux] at haux
            | ctor0 _ => simp only [Own.RVal.asListAux] at haux; split at haux <;> cases haux; cases hu
            | loc ℓ =>
              simp only [Own.RVal.asListAux] at haux
              cases hcl : H.cell? ℓ with
              | none => simp [hcl] at haux
              | some cell =>
                cases cell with
                | dead => simp [hcl] at haux
                | live rc m bd =>
                  simp only [hcl] at haux; split at haux
                  · cases haux; cases hu
                  · split at haux
                    · rcases hbf : bd.fields with _ | ⟨hd, _ | ⟨tl, _ | ⟨_, _⟩⟩⟩
                      all_goals try (rw [hbf] at haux; simp at haux)
                      obtain ⟨rest, htl, rfl⟩ := haux
                      rcases List.mem_cons.mp hu with rfl | hu'
                      · cases u with
                        | lit _ | ctor0 _ | erased => trivial
                        | loc ch =>
                          have hlt := Own.Proof.cell?_some hcl
                          have := (hHok ℓ rc m bd hcl).2.2.2.2 ch (by simp [hbf])
                          show ch < H.size; omega
                      · exact ih tl rest htl u hu'
                    · cases haux
        have hr0 := hargRep0 0 a0 v0 rfl rfl
        have hfl := hflows.1; dsimp only at hfl
        have hofRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .ofList) [a0] →
            ∀ e len, τ = .arr e len →
              e = .any ∨ (∃ d e', Fir.Shape.argShape fsA a0 = .data d ∧
                Fir.Shape.listDataElem? F cert d = some e' ∧ ShapeLeRep e' e) := by
          intro r τ hr hEq
          induction hr with
          | prim _ hprim => cases hEq; cases hprim with | natAny _ => intro _ _ h; cases h
          | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
          | primAny => cases hEq; intro _ _ h; cases h
          | arr _ harr =>
            cases hEq
            cases harr with
            | arrAny _ _ _ => intro e len hEq2; cases hEq2; exact .inl rfl
            | any => intro _ _ h; cases h
          | @arrOfList _ d0 D0 nilC0 consC0 e0 ha0 hlc' hD' hnilM hconsM =>
            cases hEq
            intro e len hEq2; cases hEq2
            have hleA := hArgOkLe ha0
            cases hsa : Fir.Shape.argShape fsA a0 with
            | data d' =>
              rw [hsa] at hleA
              have hdEq : d' = d0 := by simpa [Shape.Shape.le] using hleA
              subst hdEq
              rw [hlc] at hlc'; cases hlc'
              have hnilF := hCtorFieldsWf hD' hnilM
              have hconsF := hCtorFieldsWf hD' hconsM
              have hlde : Fir.Shape.listDataElem? F cert d' = some e0 := by
                simp [Fir.Shape.listDataElem?, hlc, hD', hnilF, hconsF]
              exact .inr ⟨d', e0, rfl, hlde, ShapeLeRep.refl e0⟩
            | _ => rw [hsa] at hleA; simp [Shape.Shape.le] at hleA
          | @weaken _ σ' _ _ hle ih =>
            intro e len hEq2; subst hEq2
            cases σ' with
            | arr em lenm =>
              simp only [Shape.Shape.le, Bool.and_eq_true] at hle
              rcases ih hEq em lenm rfl with rfl | ⟨d, e', hsa, hlde, hle'⟩
              · cases e <;> simp [Shape.Shape.le] at hle; exact .inl rfl
              · exact .inr ⟨d, e', hsa, hlde, ShapeLeRep.trans hle' (ShapeLeRep.of_le hle.1)⟩
            | _ => simp [Shape.Shape.le] at hle
          | _ => cases hEq
        refine hfinishArr heval
          (fun l hl => by subst hl; simpa [ArrResKindOk, ArrayNative.arrOpKind, Raw.ArrLayout.arrKind, dst, fs, cert] using hresKind)
          ?_ ?_ (hdstArrShape (by decide) (by decide) (by decide) (by decide))
        · intro e len hdst u hu hdenU
          have huBnd := hListElemBnd (H.size + 1) v0 fs0 hal u hu
          rcases hofRule hrhsOk rfl e len ((href.var_arr_iff x e len).mpr hdst) with
            rfl | ⟨d, e', hsaA, hlde, hle'⟩
          · -- `e = .any`: `v0` is `AllBoxed` (or typed list whose elements flow to `.any`)!
            dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
            cases hsa : Fir.Shape.argShape fs a0 with
            | data d =>
              rw [hsa] at hr0 hfl; dsimp only at hfl
              cases hlde : Fir.Shape.listDataElem? F L.cert d with
              | none =>
                rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
                have hboxL := valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.2
                exact .any (hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU)
              | some e' =>
                rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
                obtain ⟨nilC', consC', D, hlc', hD, _, hconsM⟩ := listDataElem?_parts hlde
                rw [hlc] at hlc'; cases hlc'
                have hu0 := list_elems_valRepOk hparts.checked.wf hD hconsM hconsNeArr (H.size + 1) v0 fs0 hal hr0 u hu
                exact flowOkRep_sound_rep hparts.allBoxedOk (ShapeLeRep.to_any e') hfl.2 (hpresElem hu0 huBnd hdenU)
            | _ =>
              rw [hsa] at hr0 hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
              have hboxL := valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.2
              exact .any (hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU)
          · have hsa := (href.argShape_data_iff a0 d).mp hsaA
            dsimp only [dst, fs, cert] at hdst hlde; rw [hsa, hdst] at hfl; dsimp only at hfl
            rw [hlde] at hfl; dsimp only at hfl; simp only [Bool.and_eq_true] at hfl
            rw [hsa] at hr0
            obtain ⟨nilC', consC', D, hlc', hD, _, hconsM⟩ := listDataElem?_parts hlde
            rw [hlc] at hlc'; cases hlc'
            have hu0 := list_elems_valRepOk hparts.checked.wf hD hconsM hconsNeArr (H.size + 1) v0 fs0 hal hr0 u hu
            exact flowOkRep_sound_rep hparts.allBoxedOk hle' hfl.2 (hpresElem hu0 huBnd hdenU)
        · intro hdst u hu hdenU
          have huBnd := hListElemBnd (H.size + 1) v0 fs0 hal u hu
          dsimp only [dst, fs, cert] at hdst; rw [hdst] at hfl
          have hboxL : AllBoxed rep0 v0 := by
            cases hsa : Fir.Shape.argShape fs a0 <;> rw [hsa] at hr0 hfl <;>
              dsimp only at hfl <;> simp only [Bool.and_eq_true] at hfl <;>
              exact valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.1
          exact hpresBox (list_elems_allBoxed hconsNeArr (H.size + 1) v0 fs0 hal hboxL u hu) huBnd hdenU
  | toList =>
    rcases args with _ | ⟨a0, _ | ⟨_, _⟩⟩ <;> simp [Raw.arrPrimConsistent] at harrC
    rcases vs with _ | ⟨v0, _ | ⟨_, _⟩⟩ <;> simp at hlen
    unfold Own.Plain.evalArr at heval; dsimp only [List.map] at heval
    cases hlc : Fir.listCtors F.ctors F.known with
    | none =>
      simp only [Src.ArrOp.eval, hlc] at heval
      cases ha : (Own.pmodel H none).asArr (.val v0) with
      | none => simp [ha] at heval
      | some ps =>
        simp only [ha] at heval
        simp only [Own.pmodel] at heval
        cases hd : Own.Rc.dropAll H (Own.Plain.consumedVals (Own.Plain.arrSig .toList).args [v0]) with
        | none => simp [hd, Sem.Result.ofOption] at heval
        | some H₁ =>
          simp only [hd, Option.map_some, Sem.Result.ofOption,
            Own.Plain.placeVal, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          have hlogE : logical = .erased :=
            (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hdenRes : Fir.Val.erased = logical).symm
          subst hlogE
          have hvalErased : ∀ {σ}, Fir.Shape.ValOk L.cert Fir.Shape.arrEnc σ .erased →
              ValRepOk L.cert (arrRepModel H₁ addrs' mem') σ .erased := by
            intro σ hok
            induction σ with
            | any => exact .any (.atom (by simp [arrRepModel]) (by simp [arrRepModel]))
            | irr => exact .irr (.atom (by simp [arrRepModel]) (by simp [arrRepModel]))
            | inter a b iha ihb => cases hok with | inter ha hb => exact .inter (iha ha) (ihb hb)
            | arr _ _ => cases hok with | arr hA _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at hA
            | _ => cases hok
          exact hvalErased hvalOk
    | some nc =>
      obtain ⟨nilC, consC⟩ := nc
      cases ha : (Own.pmodel H (some (nilC, consC))).asArr (.val v0) with
      | none => simp [Src.ArrOp.eval, hlc, ha] at heval
      | some ps =>
        obtain ⟨fs0, hfs0, rfl⟩ := pmodel_asArr_some ha
        simp only [Src.ArrOp.eval, hlc, ha] at heval
        simp only [Own.pmodel, pvals_map_val] at heval
        cases halloc : Own.Plain.allocList nilC consC H fs0 with
        | none => simp [halloc] at heval
        | some pr =>
          simp only [halloc] at heval
          cases hdrop : Own.Rc.dropAll pr.2 (Own.Plain.consumedVals (Own.Plain.arrSig .toList).args [v0]) with
          | none => simp [hdrop, Sem.Result.ofOption] at heval
          | some H₂ =>
            simp only [hdrop, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            -- `toList` does not consume `v0` (`arrSig .toList = read`), so `H₂ = pr.2`!
            have hdropEq : H₂ = pr.2 := by simpa [Own.Plain.consumedVals, Own.Plain.arrSig, Own.Rc.dropAll] using hdrop.symm
            subst hdropEq
            have hnilNeArr : nilC.key ≠ .arr := by
              intro hEq
              have hof := (Fir.listCtors_spec hlc).2.2.2.2.1
              unfold Fir.CtorInfo.ofKey at hof
              cases hf : F.ctors.find? (·.key == nilC.key) with
              | none => simp [hf] at hof
              | some c' =>
                have hmem := List.mem_of_find?_eq_some hf
                have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == nilC.key) hf
                rw [hEq] at hbeq
                have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
                simp [hany] at hnoArrCtor
            have hconsNeArr : consC.key ≠ .arr := by
              intro hEq
              have hof := (Fir.listCtors_spec hlc).2.2.2.2.2
              unfold Fir.CtorInfo.ofKey at hof
              cases hf : F.ctors.find? (·.key == consC.key) with
              | none => simp [hf] at hof
              | some c' =>
                have hmem := List.mem_of_find?_eq_some hf
                have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == consC.key) hf
                rw [hEq] at hbeq
                have hany : F.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
                simp [hany] at hnoArrCtor
            have hnilNe0 : nilC ≠ Fir.arrInfo 0 := fun h => hnilNeArr (by rw [h]; rfl)
            have hnoArrNil : rep1.asArr (.ctor0 nilC) = none := by simp [rep1, arrRepModel, hnilNe0]
            have hctorNil : rep1.asCtor (.ctor0 nilC) = some (nilC.key, []) := by simp [rep1, arrRepModel, hnilNe0]
            have hliveFwd : ∀ l' r0 m b, l' < H.size → H.cell? l' = some (.live r0 m b) →
                ∃ r', pr.2.cell? l' = some (.live r' m b) :=
              (allocListStep_cells_intact halloc).2
            have hr0 := hargRep0 0 a0 v0 rfl rfl
            have hb0 := hbnd v0 (by simp)
            have hfl := hflows.1; dsimp only at hfl
            have htlRule : ∀ {r τ}, Fir.Shape.RhsOk F cert fsA r τ → r = .prim (.arr .toList) [a0] →
                τ = .any ∨ ∃ d e0 len0 e', τ = .data d ∧ Fir.Shape.argShape fsA a0 = .arr e0 len0 ∧
                  Fir.Shape.listDataElem? F cert d = some e' ∧ ShapeLeRep e0 e' := by
              intro r τ hr hEq
              induction hr with
              | prim _ hprim => cases hEq; cases hprim with | natAny _ => exact .inl rfl
              | primBool hb _ _ _ _ _ => cases hEq; simp [Fir.Shape.isBoolPrim] at hb
              | primAny => cases hEq; exact .inl rfl
              | arr _ harr =>
                cases hEq
                cases harr with
                | arrAny _ _ hne => exact absurd rfl hne
                | any => exact .inl rfl
              | @arrToList _ d0 D0 nilC0 consC0 e' n' ha0 hlc' hD' hnilM hconsM =>
                cases hEq
                have hleA := hArgOkLe ha0
                cases hsa : Fir.Shape.argShape fsA a0 with
                | arr e0 len0 =>
                  rw [hsa] at hleA; simp only [Shape.Shape.le, Bool.and_eq_true] at hleA
                  rw [hlc] at hlc'; cases hlc'
                  have hnilF := hCtorFieldsWf hD' hnilM
                  have hconsF := hCtorFieldsWf hD' hconsM
                  have hlde : Fir.Shape.listDataElem? F cert d0 = some e' := by
                    simp [Fir.Shape.listDataElem?, hlc, hD', hnilF, hconsF]
                  exact .inr ⟨d0, e0, len0, e', rfl, rfl, hlde, ShapeLeRep.of_le hleA.1⟩
                | _ => rw [hsa] at hleA; simp [Shape.Shape.le] at hleA
              | @weaken _ _ τ' _ hle ih =>
                rcases ih hEq with rfl | ⟨d, e0, len0, e', rfl, hsa, hlde, hle'⟩
                · cases τ' <;> simp [Shape.Shape.le] at hle; exact .inl rfl
                · cases τ' with
                  | any => exact .inl rfl
                  | data d' =>
                    have : d = d' := by simpa [Shape.Shape.le] using hle
                    subst this; exact .inr ⟨d, e0, len0, e', rfl, hsa, hlde, hle'⟩
                  | _ => simp [Shape.Shape.le] at hle
              | _ => cases hEq
            rcases htlRule hrhsOk rfl with hAny | ⟨d, e0, len0, e', hDataA, hsaA, hlde, hle'⟩
            · have hAny0 : ((L.cert.fn f).var x) = .any :=
                (href.var_eq_of_not_natLt x (fun _ h => by rw [hAny] at h; cases h)).symm.trans hAny
              rw [hAny0] at hfl ⊢
              have hboxU : ∀ u ∈ fs0.reverse, AllBoxed rep1 u := fun u hu => by
                have hu0 : u ∈ fs0 := List.mem_reverse.mp hu
                have huBnd := hElemBnd hb0 hfs0 u hu0
                cases hs0 : Fir.Shape.argShape fs a0 with
                | arr e _ =>
                  rw [hs0] at hr0 hfl; simp only [Bool.and_eq_true] at hfl
                  exact AllBoxed_preserve_live hready hHok hak hliveFwd hlb.2 huBnd
                    (valRepOk_allBoxed hparts.allBoxedOk ((hInArrElems hfs0 hr0).1 e _ rfl u hu0) hfl.1)
                | _ =>
                  rw [hs0] at hr0 hfl; simp only [Bool.and_eq_true] at hfl
                  exact AllBoxed_preserve_live hready hHok hak hliveFwd hlb.2 huBnd
                    ((hInArrElems hfs0 hr0).2 (valRepOk_allBoxed hparts.allBoxedOk hr0 hfl.1) u hu0)
              exact .any (allocListStep_allBoxed hconsNeArr halloc
                (.ctor hnoArrNil hctorNil (fun _ hm => nomatch hm)) hboxU)
            · have hData : ((L.cert.fn f).var x) = .data d :=
                (href.var_eq_of_not_natLt x (fun _ h => by rw [hDataA] at h; cases h)).symm.trans hDataA
              have hsa := (href.argShape_arr_iff a0 e0 len0).mp hsaA
              rw [hData, hsa] at hfl; dsimp only at hfl; dsimp only [cert] at hlde; rw [hlde] at hfl
              rw [hData]
              obtain ⟨nilC', consC', D, hlc', hD, hnilM, hconsM⟩ := listDataElem?_parts hlde
              rw [hlc] at hlc'; cases hlc'
              have huRep : ∀ u ∈ fs0.reverse, ValRepOk cert rep1 e' u := fun u hu => by
                have hu0 : u ∈ fs0 := List.mem_reverse.mp hu
                have huBnd := hElemBnd hb0 hfs0 u hu0
                have h0 := (hInArrElems hfs0 hr0).1 e0 len0 hsa u hu0
                have h1 := ValRepOk_preserve_live hready hHok hak hliveFwd hlb.2 h0 huBnd
                exact flowOkRep_sound_rep hparts.allBoxedOk hle' hfl h1
              exact allocListStep_valRepOk_data hD hconsM hconsNeArr halloc
                (.data hD hnilM hnoArrNil hctorNil .nil) huRep

/-- **`.bind x (.prim (.arr op) args) k`** for all 12/12 `Src.ArrOp`s at static `ElemKind` on the
certified RC array route (via `CursorRaw.step_call_nat64` + `Own.Plain.arr_step` + `arr_wrapper_spec`
/ `arr_wrapSetUniq_spec`). -/
theorem arr_prim_result
    (admission : ArrCodeAdmission F bodies P config pairs functions borrows uniqs ll)
    {x : Fir.Var} (op : Src.ArrOp) (args : List Fir.Arg) {k : Own.Plain.Code}
    (next : ArrPhysicalCode F P config pairs main clock sourceJoins k borrows bodies uniqs ll (duns := duns)) :
    ArrPhysicalCode F P config pairs main clock sourceJoins (.bind x (.prim (.arr op) args) k)
      borrows bodies uniqs ll (duns := duns) := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ sourceEnv ownedEnv
    roots lex ownedJoins sourceFunction function source target memory context base bump limit
    regionBytes slots lists callers sourceLookup before heap
  show ArrResultAt _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins (.bind x (.prim (.arr op) args) (Own.Plain.eraseCode k)))
    F.ctors retUniq priv _ _ _ _ _
  rw [Fir.eval_bind_prim]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim (.arr op) args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  have hkTL : F.hasToList = false → (Own.Plain.eraseCode k).hasToList = false :=
    fun hno => (code_hasToList_bind (before.noToList hno)).2
  have htables := generate_tables (checkProgram_parts (checkScopedProgram_parts admission.scopedProgram).1).2
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  let lc := Fir.listCtors F.ctors F.known
  have hlcEq : Fir.listCtors P.base.ctors P.base.known = lc := by rw [hctorsEq, hknownEq]
  have hlcMatch : ListCtorsMatch ll lc := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', hmat', _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact hmat' nilC consC rfl
  have hlcCtorOk : ∀ nilC consC, lc = some (nilC, consC) →
      (CtorOk (arrTablesOf P pairs) nilC ∧ nilC.fieldless = true) ∧
      (CtorOk (arrTablesOf P pairs) consC ∧ consC.fieldless = false) := by
    intro nilC consC hEq
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq, hEq]; rfl
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', _, hnilOk, hconsOk⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq, hEq] at hlc'; cases hlc'
    exact ⟨hnilOk, hconsOk⟩
  have htoListPin : op = .toList → lc.isSome = true := by
    intro hopEq; subst hopEq
    have hhasTL : F.hasToList = true := by
      cases htl : F.hasToList with
      | true => rfl
      | false =>
        exact absurd rfl (rhs_isToListPrim_ne (code_hasToList_bind (before.noToList htl)).1)
    have hm : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := admission.listMatch
      simp only [hhasTL, Bool.not_true, Bool.false_and, Bool.false_or] at hlm
      exact hlm
    obtain ⟨nilC, consC, hlc', _, _, _⟩ := listLayoutMatches_spec (pairs := pairs) admission.listLayoutOk hm
    rw [hlcEq] at hlc'; simp [hlc']
  obtain ⟨Γ', hbind, typed⟩ := Own.Plain.checkCode_bindStep before.typed
  change Own.Plain.primStep Γ (Own.Plain.primSig F.ctors (.arr op) args.length) x args = .ok Γ' at hbind
  obtain ⟨Γ₁, hneed, htake, _, _⟩ := Own.Plain.primStep_ok hbind
  have havail := Own.Plain.Ctx.needArgs_avail hneed
  obtain ⟨vs, ws, hvs, hws, hds⟩ := Own.Plain.needArgs_sem before.owned.den havail
  obtain ⟨owned₁, _, hs₁, _⟩ := Own.Plain.takeConsumed_vals before.owned.takeInv hvs htake
  -- Consume & lower the array primitive call to its static-kind wrapper `callee`
  let kKind : ElemKind := ArrayNative.arrOpKind (arrLayoutOf F) source.fn x op args
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  obtain ⟨actual, rest, hcons, hrem, pos⟩ := before.frame.cursor.next head
  obtain ⟨callee, hcid, hsup, harity, hshapeEq⟩ := arrConsume_prim_arr hcons
  subst hshapeEq
  have hliveArgs := arrConsumed_call_live before.frame.cursor head hcons before.frame.lookup
  have hframeArgs : Own.evalArgs source.env args = some vs :=
    Cfg.Proof.evalArgs_sub before.lexical.1 hvs
  have hreal : x < funcFirst bodies source.fn sourceFunction :=
    checked_binding_real admission.scopedProgram before.layout sourceLookup
      (by simp [Own.immRhs, reserved]) (by simp [Own.immRhs, isReuseOp])
  obtain ⟨_, _, _, _, _, _, _, _, _, range, _⟩ := before.layout
  have supply := arrChecked_sup_of_lookup admission.scopedProgram admission.consuming range
    sourceLookup before.frame.lookup
  let lp := arrSourceStage P (arrPtrEqSource config F P borrows pairs) main ll
  have hlen := arr_source_stage_len P (arrPtrEqSource config F P borrows pairs)
  have hwrapOk := arrRaw_wrapperOk hlen main ll
  have hc0 : ∀ v ∈ vs, ∀ c, v = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0 := by
    intro v hv c hvc hck
    have hok := before.frame.compatible.args hliveArgs hframeArgs v hv
    rw [hvc] at hok
    rcases hok with ⟨hof, _⟩ | hEq
    · exfalso
      have htab := hof.table
      rw [arrTablesOf_ctors] at htab
      unfold Fir.CtorInfo.ofKey at htab
      rw [hck] at htab
      cases hf : P.base.ctors.find? (·.key == .arr) with
      | none => simp [hf] at htab
      | some c' =>
        have hany : P.base.ctors.any (·.key == .arr) = true :=
          List.any_eq_true.mpr ⟨c', List.mem_of_find?_eq_some hf,
            List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == .arr) hf⟩
        have hna := admission.noArrCtor
        simp [hany] at hna
    · exact hEq
  have hconsBound : ∀ k', refsIn k' (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) ≤
      holdRoots external (roots ++ slotVals) k' := fun k' => by
    have := hs₁ k'
    rw [show (Own.Plain.primSig F.ctors (.arr op) args.length).args = (Own.Plain.arrSig op).args from rfl] at this
    simp only [holdRoots, refsIn_append] at this ⊢; omega
  have hdup : ∀ v ∈ vs, CanDup H v := by
    intro v hv
    have hmemDen : ∀ {as : List RVal} {bs : List Fir.Val},
        Sem.Forall2 (Own.Proof.Den H) as bs → ∀ u ∈ as, ∃ w, Own.Proof.Den H u w := by
      intro as bs h
      induction h with
      | nil => intro _ hu; cases hu
      | cons hd _ ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ⟨_, hd⟩
        · exact ih u hu'
    obtain ⟨w, hden⟩ := hmemDen hds v hv
    exact canDup_of_den_unified heap.ready hden
  have hbnd : ∀ v ∈ vs, Own.Plain.Bounded H.size v :=
    arr_evalArgs_bounded before.frame.bounded hframeArgs
  have hparts := admission.arrLayoutParts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := hco0.of_nonCase (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  obtain ⟨hrhsOk, hkOk⟩ := codeOk_bind_arr_inv hcodeOk
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Fir.ShapeInfer.rhsFlowsData,
    Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have habi :
      (arrRawTablesOf F P pairs).paramWidths callee 0 = arrExpectedParamWidths kKind op ∧
      (arrRawTablesOf F P pairs).retWidth callee =
        (arrOpRetWidth kKind op).map ArrayNative.x86ToSrcWidth := by
    by_cases hu : op == .set && (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x
    · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
      subst hcid
      have hopS : op = .set := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      subst hopS
      exact arrSetUniq_abi_expected F P pairs kKind
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
      by_cases hp : op == .push && ArrayNative.staticPush (arrLayoutOf F)
          (arrUniqSetsOf F bodies borrows uniqs) source.fn x args
      · simp only [hp, ↓reduceIte] at hcid
        have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
        have hsp : ArrayNative.staticPush (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs)
            source.fn x args = true := by
          simp only [Bool.and_eq_true] at hp; exact hp.2
        subst hopP
        obtain ⟨_, _, pw, _, _, hkEq⟩ := ArrayNative.staticPush_packed hsp
        rw [hkEq] at hcid
        simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
        subst hcid
        rw [show kKind = ElemKind.packed pw from hkEq]
        exact arrPushUniq_abi_expected F P pairs pw
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
        exact arrOp_abi_expected F P pairs hcid
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers) before.running
  -- Unified wrapper spec covering both static `@unique` `setUniqId` and general `arrStaticOpId`
  have hdispatchSpec : ∀ {argWords : List Lir.Word},
      ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords →
      ArrInputsKindOk H lc addresses memory kKind op vs →
      ∃ wObj,
        lp.funcs[callee]? = some wObj ∧
        (∀ {res H'}, Own.Plain.evalArr H op vs lc = .ok (res, H') →
          ∃ entryEnv, Lir.bindParams {} wObj.params argWords = some entryEnv ∧
            ArrCallOutcomeK lp callee entryEnv kKind op H H' res addresses memory
              (arrNextExternal (holdRoots external (roots ++ slotVals)) op vs res)
              context base bump limit slots vs) ∧
        (Own.Plain.evalArr H op vs lc = .trap →
          ∃ entryEnv, Lir.bindParams {} wObj.params argWords = some entryEnv ∧
            ArrTrapOutcome lp callee entryEnv memory context) := by
    intro argWords hrelArgs hkIn
    by_cases hu : op == .set && (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x
    · simp only [hu, ↓reduceIte, Option.some.injEq] at hcid
      have hopS : op = .set := by simp only [Bool.and_eq_true, beq_iff_eq] at hu; exact hu.1
      have hisU : (arrUniqSetsOf F bodies borrows uniqs).isUniqSet source.fn x = true := by
        simp only [Bool.and_eq_true] at hu; exact hu.2
      subst hopS; subst hcid
      have hfnU : lp.funcs[ArrayUniq.setUniqId (layoutOf P) kKind]? =
          some (ArrayUniq.wrapSetUniqFunc (ArrayNative.staticFns (layoutOf P)).boxed.ops.dec kKind) :=
        arrRaw_wrapSetUniq hlen main kKind ll
      have huniqA : ∀ a rest l, vs = a :: rest → a = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) := by
        intro a rest l hvsEq haEq
        cases args with
        | nil => simp [Own.evalArgs] at hvs; subst hvs; cases hvsEq
        | cons aArg restArgs =>
          cases ha0 : Own.evalArg ownedEnv aArg with
          | none => simp [Own.evalArgs, ha0] at hvs
          | some v0 =>
            cases hvr : Own.evalArgs ownedEnv restArgs with
            | none => simp [Own.evalArgs, ha0, hvr] at hvs
            | some vsr =>
              simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
              rw [← hvs, List.cons.injEq] at hvsEq
              obtain ⟨rfl, rfl⟩ := hvsEq
              cases aArg with
              | lit _ | erased => simp [Own.evalArg] at ha0; rw [← ha0] at haEq; cases haEq
              | var arr =>
                have hgetT : ((arrUniqSetsOf F bodies borrows uniqs).getD source.fn .leaf).get? x = some true := by
                  simpa [ArrayUniq.ProgramUniqSets.isUniqSet, Option.getD] using
                    (by cases hg : ((arrUniqSetsOf F bodies borrows uniqs).getD source.fn .leaf).get? x with
                        | none => simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU
                        | some b => cases b <;> simp [ArrayUniq.ProgramUniqSets.isUniqSet, hg] at hisU ⊢)
                have hcont := before.uniqSetsOk.1 arr restArgs rfl hgetT
                rcases before.uok arr hcont with himm | huniq
                · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                  have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                  subst this; exact absurd rfl (himmV l)
                · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                  have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                  subst this
                  obtain ⟨b, hcb, _, _, _⟩ := hvu
                  exact ⟨b, hcb⟩
      exact arr_wrapSetUniq_spec hwrapOk hfnU heap.ready heap.ordered hc0 hconsBound hdup hbnd
        hrelArgs (by cases vs <;> exact hkIn) huniqA
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hcid
      by_cases hp : op == .push && ArrayNative.staticPush (arrLayoutOf F)
          (arrUniqSetsOf F bodies borrows uniqs) source.fn x args
      · -- Lane D, D3: the count-free push, on a variable the classification proves unique.
        simp only [hp, ↓reduceIte] at hcid
        have hopP : op = .push := by simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
        have hsp : ArrayNative.staticPush (arrLayoutOf F) (arrUniqSetsOf F bodies borrows uniqs)
            source.fn x args = true := by
          simp only [Bool.and_eq_true] at hp; exact hp.2
        subst hopP
        obtain ⟨arr, restArgs, pw, hargsEq, hisD, hkEq⟩ := ArrayNative.staticPush_packed hsp
        rw [hkEq] at hcid
        simp only [ArrayNative.pushUniqId, Option.some.injEq] at hcid
        subst hcid
        subst hargsEq
        rw [show kKind = ElemKind.packed pw from hkEq] at hrelArgs hkIn ⊢
        have huniqA : ∀ a rest l, vs = a :: rest → a = .loc l →
            ∃ b, H.cell? l = some (.live 1 .dyn b) := by
          intro a rest l hvsEq haEq
          cases ha0 : Own.evalArg ownedEnv (.var arr) with
          | none => simp [Own.evalArgs, ha0] at hvs
          | some v0 =>
            cases hvr : Own.evalArgs ownedEnv restArgs with
            | none => simp [Own.evalArgs, ha0, hvr] at hvs
            | some vsr =>
              simp only [Own.evalArgs, ha0, hvr, Option.some.injEq] at hvs
              rw [← hvs, List.cons.injEq] at hvsEq
              obtain ⟨rfl, rfl⟩ := hvsEq
              have hgetT := DropUniq.isUniqDec_get? hisD
              rcases DropUniq.UniqDecsOkSome.classifiedPush before.uniqDecsOk before.uok hgetT with
                himm | huniq
              · obtain ⟨v', hv', himmV⟩ := before.owned.immOk arr himm
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this; exact absurd rfl (himmV l)
              · obtain ⟨_, v', hv', hvu⟩ := before.owned.uniqOk arr huniq
                have : v' = .loc l := Option.some.inj (hv'.symm.trans (ha0.trans (congrArg some haEq)))
                subst this
                obtain ⟨b, hcb, _, _, _⟩ := hvu
                exact ⟨b, hcb⟩
        cases pw <;>
          exact arr_wrapPushUniq_spec hwrapOk (arrRaw_opsPushUniq hlen main _ ll)
            (arrRaw_wrapPushUniq hlen main _ ll) heap.ready heap.ordered hc0 hconsBound
            hrelArgs (by cases vs <;> exact hkIn) huniqA
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcid
        obtain ⟨wFn, wObj, hwid, hfnW, hokSpec, htrapSpec⟩ :=
          arr_wrapper_spec hwrapOk admission.listLayoutOk hlcMatch hsup htoListPin
            heap.ready heap.ordered hc0 hconsBound hdup hbnd hrelArgs hkIn
        have hfnIdEq : wFn = callee := Option.some.inj (hwid.symm.trans hcid)
        subst hfnIdEq
        exact ⟨wObj, hfnW, hokSpec, htrapSpec⟩
  -- Step the source & owned semantics via `Own.Plain.arr_step`
  rcases Own.Plain.arr_step before.owned fresh hbind with
    hstuck | ⟨hfirTrap, hownTrap⟩ | ⟨logical, res, H', owned', hfirOk, hownOk, st', hreach, hpriv⟩
  · rw [hstuck]; trivial
  · -- Out-of-bounds trap (`get` or `set`)
    rw [hfirTrap]; simp only [Sem.Result.bind]
    have hevalTrap : Own.Plain.evalArr H op vs lc = .trap := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownTrap
    -- Fit-args precondition for `CursorRaw.step_call_nat64` and `ArrInputsKindOk`
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; exact admission.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inl hevalTrap)
    have hfitArgs := arr_prim_fitArgs (P := P) (pairs := pairs) before.shape.envOk harrC.1
      hvs hws hds habi.1 hneStuck
    have hkIn := arr_prim_inputsKindOkN (natCells := false) heap.ready heap.ordered hparts
      before.shape.toPrim havail
      hvs hws hds hneStuck (by intro h; cases h)
    rcases CursorRaw.step_call_nat64
        (source := { source with rest := .bind x (.fir (.call callee args)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply
        rfl hreal hframeArgs hfitArgs memory context callers with
      ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, _, _⟩ | failure
    · have hlenVs : vs.length = (arrOpParamWidths kKind op).length := by
        have hlv := Own.evalArgs_length source.env hframeArgs
        cases kKind <;> cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
      have hrelArgs : ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords := by
        have habi1 := habi.1
        cases hkk : kKind with
        | boxed =>
          rw [hkk] at habi1; simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
          exact arrArgsRel_of_slotsRelW_nil (by cases op <;> simp [arrOpParamWidths])
            (by simpa [hkk] using hlenVs) hslots
        | packed pw =>
          rw [hkk] at habi1
          cases op with
          | empty | size | toLimbs | ofLimbs =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_nil (by simp [arrOpParamWidths])
              (by simpa [hkk] using hlenVs) hslots
          | _ =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_mapped (by simpa [hkk] using hlenVs) hslots
      obtain ⟨wObj, hfnW, _, htrapSpec⟩ := hdispatchSpec hrelArgs hkIn
      obtain ⟨entryEnv, hbindE, htrapOut⟩ := htrapSpec hevalTrap
      have henter : Lir.enter lp callee argWords =
          some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, hfnW, hbindE]
      have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem := memory, ctx := context,
              stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      obtain ⟨cTrap, hreachTrap⟩ :=
        htrapOut ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
      obtain ⟨costTrap, finalS, hstarTrap, hstepTrap⟩ := arr_reaches_trap_star (hreachTrap 0)
      exact .inl ⟨0 + 1 + costTrap, finalS,
        by rw [hinit]; exact (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))).trans hstarTrap,
        hstepTrap⟩
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)
  · -- Successful array operation
    rw [hfirOk, Sem.Result.bind_ok]
    have hevalOk : Own.Plain.evalArr H op vs lc = .ok (res, H') := by
      simpa [lc, Own.Plain.evalRhs_arr, hvs, Sem.Result.ofOption, Sem.Result.bind_ok] using hownOk
    have hnoArrF : !F.ctors.any (·.key == .arr) = true := by
      rw [← hctorsEq]; exact admission.noArrCtor
    have hneStuck := evalArr_nonStuck_opEval (.inr ⟨(res, H'), hevalOk⟩)
    have hfitArgs := arr_prim_fitArgs (P := P) (pairs := pairs) before.shape.envOk harrC.1
      hvs hws hds habi.1 hneStuck
    have hkIn := arr_prim_inputsKindOkN (natCells := false) heap.ready heap.ordered hparts
      before.shape.toPrim havail
      hvs hws hds hneStuck (by intro h; cases h)
    rcases CursorRaw.step_call_nat64
        (source := { source with rest := .bind x (.fir (.call callee args)) :: rest })
        before.frame.lookup pos before.frame.words before.frame.raws supply
        rfl hreal hframeArgs hfitArgs memory context callers with
      ⟨lbl, ppos, dst, las, argWords, ρl₁, fnObj, blk, hppos, hpreStar, hfnObj, hblk, hstmt,
        hevalArgs, hslots, hkeep1, hresume⟩ | failure
    · have hlenVs : vs.length = (arrOpParamWidths kKind op).length := by
        have hlv := Own.evalArgs_length source.env hframeArgs
        cases kKind <;> cases op <;> simp [arrOpParamWidths, Src.ArrOp.arity] at harity ⊢ <;> omega
      have hrelArgs : ArrArgsRel addresses (arrOpParamWidths kKind op) vs argWords := by
        have habi1 := habi.1
        cases hkk : kKind with
        | boxed =>
          rw [hkk] at habi1; simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
          exact arrArgsRel_of_slotsRelW_nil (by cases op <;> simp [arrOpParamWidths])
            (by simpa [hkk] using hlenVs) hslots
        | packed pw =>
          rw [hkk] at habi1
          cases op with
          | empty | size | toLimbs | ofLimbs =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_nil (by simp [arrOpParamWidths])
              (by simpa [hkk] using hlenVs) hslots
          | _ =>
            simp only [arrExpectedParamWidths] at habi1; rw [habi1] at hslots
            exact arrArgsRel_of_slotsRelW_mapped (by simpa [hkk] using hlenVs) hslots
      obtain ⟨wObj, hfnW, hokSpec, _⟩ := hdispatchSpec hrelArgs hkIn
      obtain ⟨entryEnv, hbindE, hout⟩ := hokSpec hevalOk
      have henter : Lir.enter lp callee argWords =
          some { fn := callee, label := 0, pos := 0, env := entryEnv } := by
        simp [Lir.enter, hfnW, hbindE]
      have hcall1 : Lir.step lp (Lir.atState memory context target.fn lbl ppos ρl₁ callers) =
          .next
            { mem := memory, ctx := context,
              stack := { fn := callee, label := 0, pos := 0, env := entryEnv } ::
                { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers }
            true :=
        Lir.step_call (mem := memory) (ctx := context) (rest := callers)
          hfnObj hblk hppos hstmt hevalArgs henter
      rcases hout with ⟨resW, mem', bump', addrs', slots', lists', charges,
          hret1, hready', -, hresRel, holdAddr, hak, hresKindOk, _, _⟩ | ⟨_, -, hresFail⟩
      · have hretStar := hret1 { fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] }
          callers dst rfl
        have hbalOwned : Balance H' (holdRoots external (owned' ++ slotVals)) [] := by
          intro l'; have := st'.counts l'; simp only [holdRoots, refsIn, Nat.add_zero] at this ⊢; omega
        have hextEq : arrNextExternal (holdRoots external (roots ++ slotVals)) op vs res =
            holdRoots external (owned' ++ slotVals) :=
          arr_balance_ext_eq (by simpa [unifiedCursorTokens] using hready'.idle.balance) hbalOwned
        have hready'' := hready'.congr_external hextEq
        have hvsOk : ∀ v ∈ vs, ArrValueCtorOk (arrTablesOf P pairs) v :=
          before.frame.compatible.args hliveArgs hframeArgs
        obtain ⟨hheapOkCtor', hresOkCtor⟩ := heap.compatible.evalArr hlcCtorOk hvsOk hevalOk
        obtain ⟨hHok', hgrow, hresBnd⟩ :=
          Own.Plain.evalArr_shape (fun _ _ h => (Fir.listCtors_spec h).2.1) heap.ordered hbnd hevalOk
        have hhist : HeapHistory H.size addresses H'.size addrs' := ⟨hgrow, holdAddr⟩
        have hlb : LiveBack H H' := LiveBack.of_evalArr hevalOk
        have hvalOkFs : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (fs.var x) logical :=
          Fir.Proof.Shape.rhsSound hparts.checked.wf henvFs hrhsOk hfirOk
        have hvalOk : Fir.Shape.ValOk (arrLayoutOf F).cert Fir.Shape.arrEnc
            (((arrLayoutOf F).cert.fn source.fn).var x) logical :=
          Fir.Proof.Shape.leSound Fir.Shape.arrEnc (arrLayoutOf F).cert _ _ _ (href.var_le x) hvalOkFs
        have hdenRes : Own.Proof.Den H' res logical := by
          obtain ⟨v', w', hv', hw', hd⟩ := st'.den x (primStep_avail_self hbind)
          have : v' = res := Option.some.inj (hv'.symm.trans (Src.NatMap.get?_insert_self ..))
          have : w' = logical := Option.some.inj (hw'.symm.trans (Src.NatMap.get?_insert_self ..))
          subst_vars; exact hd
        have hfitRes := arrShape_wantFit_var hparts sourceLookup hdenRes hvalOk
        have hslotRet : SlotValW addrs' ((arrRawTablesOf F P pairs).retWidth callee) res resW := by
          rw [habi.2]; exact slotValW_of_arrResRel hresRel
        have hW1 : FusedWords addrs'
            (OmitW ((arrLayoutOf F).varWidth source.fn) (Rt.Proof.Fused (arrTablesOf P pairs) function))
            (funcFirst bodies source.fn sourceFunction) source.env ρl₁ :=
          hhist.words (before.frame.words.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy))
            before.frame.bounded
        have hR1 : RawWordsW ((arrLayoutOf F).varWidth source.fn) source.env ρl₁ :=
          before.frame.raws.agree fun hy _ => hkeep1 _ (before.frame.words.dom hy)
        rcases hresume (addresses' := addrs') (mem' := mem') (callers' := callers)
            hslotRet hfitRes hW1 hR1 with
          ⟨after, afterRun, hpostStar, hcurAfter, hWafter, hRafter⟩ | hfailPost
        · have hbound' : Own.Plain.EnvBounded H'.size (source.env.insert x res) := by
            intro y v hy
            by_cases hyx : y = x
            · subst hyx; rw [Src.NatMap.get?_insert_self] at hy; cases hy; exact hresBnd
            · rw [Src.NatMap.get?_insert_ne _ _ hyx] at hy
              exact (before.frame.bounded y v hy).mono hgrow
          have hframe' : ArrFrameState F P pairs lp addrs' H'.size
              (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x res } after
              (arrUniqSetsOf F bodies borrows uniqs) :=
            ⟨before.frame.lookup, ⟨rest, hrem, hcurAfter⟩, hWafter, hRafter, hbound',
              before.frame.compatible.bind x hresOkCtor⟩
          have hfused' := arrConsumed_call_done before.frame.lookup before.frame.cursor head hcons
            (source.env.insert x res)
          have hresRep : ValRepOk (arrLayoutOf F).cert (arrRepModel H' addrs' mem')
              (((arrLayoutOf F).cert.fn source.fn).var x) res :=
            arr_prim_resValRepOkN heap.ready heap.ordered hparts before.shape.toPrim havail
              hvs hws hds hbnd hnoArrF hevalOk hdenRes hvalOk hak hlb hresKindOk
              (by intro h; cases h)
          have hshape' : ArrShapeState F H' addrs' mem' source.fn Γ'
              (sourceEnv.insert x logical) (ownedEnv.insert x res) sourceJoins ownedJoins k :=
            arrShape_bind_update before.shape heap.ready heap.ordered hak hlb before.lexical.2.2.2.1
              ⟨fs, href, .inl hkOk, Fir.Proof.Shape.envOk_insert henvFs hvalOkFs⟩
              hvalOk hresRep (primStep_avail_sub before.owned.pre.epochs hbind) (fun z v hne ha hz => by
                obtain ⟨v', w', hv', _, hdw⟩ := st'.den z ha
                rw [Src.NatMap.get?_insert_ne _ _ hne] at hv'
                have : v' = v := Option.some.inj (hv'.symm.trans hz); subst this
                exact ⟨w', hdw⟩)
          have heap' : ArrHeapState P pairs H' addrs' mem' external (owned' ++ slotVals)
              context base bump' limit regionBytes slots' lists' :=
            ⟨hready'', hHok', hheapOkCtor', heap.extent⟩
          have huok' : ArrayUniq.UOk Γ'
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors) :=
            before.uok.bindStep (borrows := borrows) hbind (fun y hu hi => (before.owned.uniqOk y hu).1 hi)
          have activation : ArrActivation F P pairs lp H' addrs' mem' external (live ++ [x]) Γ' Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex sourceJoins ownedJoins
              k (funcFirst bodies source.fn sourceFunction) function
              { source with rest := tail, env := source.env.insert x res } after
              borrows uniqs retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs)
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors)
              (!Own.Plain.mapHasEnsureUnique bodies) duns retDun jDuns :=
            ⟨st', typed, continuation res, hframe', hshape', bodyScope, afterRun, hfused',
              hkTL, before.joinsNoToList, huok', before.uniqSetsOk.2, before.joinsUniqOk, before.uniqDecsOk.bind, before.joinsDecsOk,
              before.projNotIn.of_primStep (projOf_none_of_fresh before.owned fresh).1 hbind,
              before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
                rw [rset_primStep hbind] at hs; exact hs)⟩
          have htrace : Sem.Star (Lir.semStep lp)
              { mem := memory, ctx := context, stack := target :: callers } (0 + (1 + charges) + 0)
              { mem := mem', ctx := context, stack := after :: callers } := by
            rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) afterRun]
            have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
            exact (hpreStar.trans hmid).trans hpostStar
          exact ArrResultAt.prefix htrace hreach hpriv hhist hlb ⟨mem', rfl, hak⟩ (by omega)
            (next H' addrs' external retUniq priv rslots slotVals jUniqs retDun jDuns
              (ArrayUniq.stepUniqBind uniqVars x (.prim (.arr op) args) uniqs F.ctors)
              (live ++ [x]) Γ' Δ
              (sourceEnv.insert x logical) (ownedEnv.insert x res) owned' lex ownedJoins
              sourceFunction function { source with rest := tail, env := source.env.insert x res }
              after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
              activation heap')
        · refine ArrResultAt.of_fails ?_
          rw [hinit]
          have hmid := (Sem.Star.single (Lir.semStep_next.mpr hcall1)).trans hretStar
          exact fails_prefix (hpreStar.trans hmid) hfailPost
      · obtain ⟨cFail, hfail⟩ :=
          hresFail ({ fn := target.fn, label := lbl, pos := ppos + 1, env := ρl₁, dsts := [dst] } :: callers)
        exact ArrResultAt.of_fails (by
          rw [hinit]
          exact reaches_resource_fails
            (Sem.Reaches.star (hpreStar.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) (hfail 0)))
    · exact ArrResultAt.of_fails (by rw [hinit]; exact failure)


end ArrPrimStep

end IxCC.Cfg.Rc.Proof.Array
