import IxCC.Cfg.Rc.Proof.Array.CellsCmpFacts
import IxCC.Cfg.Rc.Proof.Array.CellsInstrSpecs
import IxCC.Cfg.Rc.Proof.Array.CellsResultAt
import IxCC.Cfg.Rc.Proof.Array.CellsShapeStep
import IxCC.Cfg.Rc.Proof.Array.CellsFunFacts
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsRowHelpers
import IxCC.Cfg.Rc.Proof.Array.CellsCanDup
import IxCC.Cfg.Rc.Proof.Array.CellsPrimModel
import IxCC.Cfg.Rc.Proof.Array.CellsBindContinue

/-!
# The counted-cells natural primitive

The binding `x := op args` of a natural primitive on the counted-cells route: the unique set
across the checker's step, the constructor compatibility of the result, the Boolean words of a
lowered comparison, the result's representation, and the step at one activation (`cells_prim_at`).
-/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Rt.Lower
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-- A natural's leaf body from `natCellMin` on is constructor-compatible with the array
route's tables. -/
theorem arrBodyCtorOk_natBody (P : Program) (pairs : List (Nat × Cfg.Fun)) {m : Nat}
    (hm : Own.natCellMin ≤ m) : ArrBodyCtorOk (arrTablesOf P pairs) (Own.natBody m) :=
  ⟨.inr (.inr ⟨m, rfl, hm⟩), fun v hv => by
    simp only [Own.natBody, List.mem_singleton] at hv
    subst hv
    trivial⟩


/-- A natural primitive with a `Bool` result is a comparison. -/
theorem compareOf_of_sem_bool {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true)
    {ns : List Nat} {b : Bool} (h : op.sem ns = some (.bool b)) : (compareOf op).isSome = true := by
  cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] <;>
    rcases ns with _ | ⟨p, _ | ⟨q, _ | ⟨_, _⟩⟩⟩ <;>
    simp [Lam.Prim.sem, Lam.Prim.sem.srcOp, Src.PrimOp.eval2] at h

/-- **The result of a natural primitive is constructor-compatible**, given the tables' Boolean
words when the primitive is a comparison. -/
theorem arrValueCtorOk_of_evalPrim_nat {T : Rt.Lower.Tables} (hT : BoolsOk T)
    {H H' : Own.Heap true} {op : Lam.Prim} (hop : Rt.NatCells.isNatPrim op = true)
    (hb : (compareOf op).isSome = true → ∃ t e, T.bools = some (t, e)) {vs : List Own.RVal}
    {v : Own.RVal} (h : Own.Plain.evalPrim (ownTables T) H op vs = .ok (v, H')) :
    ArrValueCtorOk T v := by
  cases hns : Own.Plain.natArgsIn H vs with
  | none => simp only [Own.Plain.evalPrim, hns] at h; cases h
  | some ns =>
    cases hsem : op.sem ns with
    | none => simp only [Own.Plain.evalPrim, hns, hsem] at h; cases h
    | some r =>
      cases r with
      | bool b => exact arrValueCtorOk_of_evalPrim hT (hb (compareOf_of_sem_bool hop hsem)) h
      | nat n =>
        simp only [Own.Plain.evalPrim, hns, hsem] at h
        split at h
        · cases h; trivial
        · unfold Own.Plain.placeNat at h
          split at h
          · cases h; trivial
          · have hv : v = .loc H.size := (congrArg Prod.fst (Sem.Result.ok.inj h)).symm
            rw [hv]
            trivial

/-- **The Boolean words at a comparison the cursor lowers**: a comparison whose result register is
not a fused block end is lowered by `instrRaw`, whose run needs the tables' Boolean words. -/
theorem CellsCursor.prim_bools {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x : Nat} {op : Lam.Prim} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op as)) :: tail)
    (hop : Rt.NatCells.isNatPrim op = true) {T : Own.Tables} {H H' : Own.Heap true}
    {v : Own.RVal} (heval : Own.Plain.evalRhs T source.env H (.prim op as) = .ok (v, H'))
    (hlive : ¬ Rt.Proof.Fused R.base fd x)
    (hc : (compareOf op).isSome = true) : ∃ t e : Lir.Word, R.base.bools = some (t, e) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  obtain ⟨vs, ns, res, hvs, hns, hsem, -⟩ := evalRhs_natPrim_args hop heval
  have hne := ne_erased_of_natArgs hvs hns
  obtain ⟨b₁, next, lowered, -⟩ := restCells_cons_tested lowering (fun init c a a' hf => by
    by_cases htl : tail = []
    · subst htl
      obtain ⟨y, op', alts, d, equal, -, -, hterm⟩ := fused_last hf body
      simp only [Cfg.Instr.bind.injEq] at equal
      obtain ⟨rfl, -⟩ := equal
      exact absurd ⟨source.blk, block, init, c, a, a', alts, d, blockLookup, hf, hterm⟩ hlive
    · exact .inr htl)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
  obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
  have hlen := natArgs_length hvs hns
  match as, hlen, hvs, hne, lowered with
  | [a, b], _, hvs, hne, lowered => exact instrRaw_compare_bools hc hvs hne lowered



/-- A value of the left list of a `Forall2` is related to some value of the right list. -/
theorem forall2_mem_left {α β : Type} {r : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Sem.Forall2 r as bs → ∀ a ∈ as, ∃ b, r a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hab hrest, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact forall2_mem_left hrest a ha

/-- **The two outcomes of a natural primitive**: an immediate in the same heap, or a fresh leaf
cell of a natural from `natCellMin` on. -/
theorem evalPrim_cases {T : Own.Tables} {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal} (h : Own.Plain.evalPrim T H op vs = .ok (v, H')) :
    (H' = H ∧ ∀ l, v ≠ .loc l) ∨
      ∃ n, Own.natCellMin ≤ n ∧ H' = (H.alloc .rc (Own.natBody n)).2 ∧ v = .loc H.size := by
  cases hns : Own.Plain.natArgsIn H vs with
  | none => simp only [Own.Plain.evalPrim, hns] at h; cases h
  | some ns =>
    cases hsem : op.sem ns with
    | none => simp only [Own.Plain.evalPrim, hns, hsem] at h; cases h
    | some r =>
      cases r with
      | bool b =>
        simp only [Own.Plain.evalPrim, hns, hsem] at h
        split at h
        · rename_i c _
          cases hc : Own.ctor0Of T c with
          | none => simp [hc, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at h
          | some u =>
            simp only [hc, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind_ok,
              Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine .inl ⟨rfl, fun l hl => ?_⟩
            subst hl
            unfold Own.ctor0Of at hc
            split at hc
            · split at hc <;> cases hc
            · cases hc
        · cases h
      | nat n =>
        simp only [Own.Plain.evalPrim, hns, hsem] at h
        split at h
        · cases h; exact .inl ⟨rfl, fun _ h => by cases h⟩
        · unfold Own.Plain.placeNat at h
          split at h
          · cases h; exact .inl ⟨rfl, fun _ h => by cases h⟩
          · rename_i hlt
            refine .inr ⟨n, Nat.le_of_not_lt hlt, ?_, ?_⟩
            · exact (congrArg Prod.snd (Sem.Result.ok.inj h)).symm
            · exact (congrArg Prod.fst (Sem.Result.ok.inj h)).symm

/-- **The representation of a natural's leaf cell** at any shape its natural has. -/
theorem valRepOk_of_natCell {cert : Fir.Shape.ShapeCert} {H : Own.Heap true}
    {addresses : AddressMap} {mem : X86.Memory} {σ : Shape.Shape} {l refs : Nat}
    {m : Own.OMode} {n : Nat} (hc : H.cell? l = some (.live refs m (Own.natBody n)))
    (h : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ (.lit (.nat n))) :
    RawW.ValRepOk cert (arrRepModel H addresses mem) σ (.loc l) := by
  have hne : Own.natInfo ≠ Fir.arrInfo 1 := by simp [Fir.arrInfo, Own.natInfo]
  have hbox : RawW.AllBoxed (arrRepModel H addresses mem) (.loc l) := by
    refine .ctor (c := Own.natInfo.key) (fs := [.lit (.nat n)]) ?_ ?_ ?_
    · simp [arrRepModel, hc, Own.natBody, hne]
    · simp [arrRepModel, hc, Own.natBody, hne]
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact .atom rfl rfl
  induction σ with
  | any => exact .any hbox
  | irr => cases h
  | nat => exact .nat hbox
  | natLt _ => exact .natLt hbox
  | word _ => exact .word hbox
  | enum _ => cases h
  | data _ => cases h
  | fn _ _ => cases h
  | arr _ _ => cases h with | arr ha _ _ => simp [Fir.Shape.arrEnc, Fir.Val.asArr] at ha
  | inter _ _ iha ihb => cases h with | inter ha hb => exact .inter (iha ha) (ihb hb)

/-- `FusedDoneCells` of a frame whose rest is empty only when another frame's is. -/
theorem FusedDoneCells.of_rest_imp {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {block : Cfg.Block} {H : Own.Heap true} {source : Cfg.Frame} {rest : List Cfg.Instr}
    (h : FusedDoneCells R fd block H { source with rest := rest })
    (hr : source.rest = [] → rest = []) : FusedDoneCells R fd block H source :=
  fun init c a a' hf he => h init c a a' hf (hr he)

/-- `TestedWord` of a frame whose rest is empty only when another frame's is. -/
theorem TestedWord.of_rest_imp {R : Rt.NatCells.CellTables} {fd : Cfg.Fun}
    {block : Cfg.Block} {addresses : AddressMap} {source : Cfg.Frame}
    {target : Lir.Env} {rest : List Cfg.Instr}
    (h : TestedWord R fd block addresses { source with rest := rest } target)
    (hr : source.rest = [] → rest = []) : TestedWord R fd block addresses source target :=
  fun init c a a' hf ht he hrest => h init c a a' hf ht he (hr hrest)


/-- A constructor-only result of a natural primitive names a constructor of the tables. -/
theorem evalPrim_ctor0 {T : Own.Tables} {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {c : Fir.CtorInfo}
    (h : Own.Plain.evalPrim T H op vs = .ok (.ctor0 c, H')) :
    ∃ k, Fir.CtorInfo.ofKey T.ctors k = some c := by
  cases hns : Own.Plain.natArgsIn H vs with
  | none => simp only [Own.Plain.evalPrim, hns] at h; cases h
  | some ns =>
    cases hsem : op.sem ns with
    | none => simp only [Own.Plain.evalPrim, hns, hsem] at h; cases h
    | some r =>
      cases r with
      | bool b =>
        simp only [Own.Plain.evalPrim, hns, hsem] at h
        split at h
        · rename_i k _
          refine ⟨k, ?_⟩
          cases hc : Own.ctor0Of T k with
          | none => simp [hc, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at h
          | some u =>
            simp only [hc, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind_ok,
              Sem.Result.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            unfold Own.ctor0Of at hc
            split at hc
            · rename_i info hinfo
              split at hc
              · cases hc; exact hinfo
              · cases hc
            · cases hc
        · cases h
      | nat n =>
        simp only [Own.Plain.evalPrim, hns, hsem] at h
        split at h
        · cases h
        · unfold Own.Plain.placeNat at h
          split at h <;> cases h

/-- A constructor of a program without array-keyed constructors is not the array key. -/
theorem ofKey_ne_arr {P : Program} (hna : (!P.base.ctors.any (·.key == .arr)) = true)
    {k : Key.CtorKey} {ci : Fir.CtorInfo} (hof : Fir.CtorInfo.ofKey P.base.ctors k = some ci) :
    ci.key ≠ .arr := by
  intro hkeyArr
  unfold Fir.CtorInfo.ofKey at hof
  cases hf : P.base.ctors.find? (·.key == k) with
  | none => simp [hf] at hof
  | some c' =>
    simp only [hf, Option.map_some, Option.some.injEq] at hof
    have hkEq : ci.key = k := by rw [← hof]
    have hmem := List.mem_of_find?_eq_some hf
    have hbeq := List.find?_some (p := fun (z : Lam.CtorInfo) => z.key == k) hf
    rw [← hkEq, hkeyArr] at hbeq
    have hany : P.base.ctors.any (·.key == .arr) = true := List.any_eq_true.mpr ⟨c', hmem, hbeq⟩
    simp [hany] at hna

/-- **The representation of a natural primitive's result** at any shape its value has. -/
theorem prim_valRepOk {P : Program} (hna : (!P.base.ctors.any (·.key == .arr)) = true)
    {H H' : Own.Heap true} {addresses : AddressMap} {mem : X86.Memory} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal} {logical : Fir.Val} {cert : Fir.Shape.ShapeCert}
    {σ : Shape.Shape} (hep : Own.Plain.evalPrim P.base.tables H op vs = .ok (v, H'))
    (hden : Own.Proof.Den H' v logical) (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ logical) :
    RawW.ValRepOk cert (arrRepModel H' addresses mem) σ v := by
  rcases evalPrim_cases hep with ⟨-, hnl⟩ | ⟨n, hn, rfl, rfl⟩
  · cases v with
    | lit l =>
      have : logical = .lit l :=
        (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hden :
          Fir.Val.lit l = logical).symm
      subst this
      exact valRepOk_of_lit_valOk hval
    | erased =>
      have : logical = .erased :=
        (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hden :
          Fir.Val.erased = logical).symm
      subst this
      exact valRepOk_of_erased_valOk hval
    | ctor0 c =>
      have : logical = .ctor c [] :=
        (by simpa [Own.Proof.Den, Own.Heap.value?, Own.toFir] using hden :
          Fir.Val.ctor c [] = logical).symm
      subst this
      obtain ⟨k, hk⟩ := evalPrim_ctor0 hep
      exact valRepOk_of_nonArr_ctor0_valOk (ofKey_ne_arr hna hk) hval
    | loc l => exact absurd rfl (hnl l)
  · obtain ⟨r, m, b, hc, hcase⟩ := Own.Proof.den_locN hden
    rw [Own.Proof.alloc_cell] at hc
    cases hc
    rcases hcase with ⟨n', hn', rfl⟩ | ⟨hnone, -⟩
    · have : n' = n := by
        simp [Own.natCell?, Own.natBody, hn] at hn'
        exact hn'.symm
      subst this
      exact valRepOk_of_natCell (Own.Proof.alloc_cell .rc H (Own.natBody n')) hval
    · simp [Own.natCell?, Own.natBody, hn] at hnone


/-- The increment wrapper of the cells tables. -/
theorem cellsTablesOf_inc (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).slow.inc = some (layoutOf P).incWrapper := by
  rw [cellsTablesOf_slow]
  rfl

/-- The packed `w64` `ensureUnique` wrapper of the cells tables. -/
theorem cellsTablesOf_unique (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).slow.unique =
      some (ArrayUniq.ensureUniqId (layoutOf P) (.packed .w64)) := by
  rw [cellsTablesOf_slow]
  rfl

section At
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func} {lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}

/-- **`x := op args; k` at one activation** for a natural primitive, through
`CellsCursor.step_prim`, given the step's three open premises: every natural's leaf body is
admitted (`hnat`), every location of the frame's environment is live (`hlocs`), and the slow step
keeps the addresses of the cells below the heap's size (`hretained`). -/
theorem cells_prim_at (facts : CellsFunFacts F bodies P pairs slow)
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (prog : CellsProgramOk F P pairs slow lp (ArrBodyCtorOk (arrTablesOf P pairs)))
    {x : Fir.Var} {op : Lam.Prim} {args : List Fir.Arg}
    (hword : ∀ w wop, op ≠ .word w wop) (harr : ∀ aop, op ≠ .arr aop) {k : Own.Plain.Code}
    (next : CellsPhysicalCode F P pairs slow lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame}
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : CellsActivation F P pairs slow lp H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x (.prim op args) k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists)
    (hnat : ∀ m, ArrBodyCtorOk (arrTablesOf P pairs) (Own.natBody m))
    (hlocs : ∀ y l, source.env.get? y = some (.loc l) →
      ∃ rc m b, H.cell? l = some (.live rc m b))
    (hretained : ∀ {H' : Own.Heap true} {addresses' : AddressMap} {mem' : X86.Memory}
      {ext' : Nat → Nat} {bump' : Lir.Word} {slots' : List Slot} {lists' : Nat → List Lir.Word},
      SlowStep (ArrBodyCtorOk (arrTablesOf P pairs)) H addresses memory H' addresses' mem' ext'
        context base bump' limit regionBytes slots' lists' →
      ∀ l, l < H.size → addresses' l = addresses l) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode (.bind x (.prim op args) k)))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  have notArr : op.isArr = false := by
    cases op <;> first | rfl | exact absurd rfl (harr _)
  have hop : Rt.NatCells.isNatPrim op = true := by
    cases op <;> first | rfl | exact absurd rfl (harr _) | exact absurd rfl (hword _ _)
  rw [show Own.Plain.eraseCode (.bind x (.prim op args) k) =
      .bind x (.prim op args) (Own.Plain.eraseCode k) from rfl, Fir.eval_bind_prim]
  rcases Own.Plain.fir_rhs_pure F sourceEnv (.prim op args)
      (by simpa [Fir.Rhs.isArrPrim] using notArr) with stuck | ⟨logical, evaluation⟩
  · rw [stuck]; trivial
  rw [evaluation, Sem.Result.bind_ok]
  have scope : x ∉ live ∧ Own.Plain.rhsIn (Own.Plain.signatures F) live (.prim op args) = true ∧
      Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
        (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true := by
    simpa [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, and_assoc] using before.scope
  obtain ⟨fresh, _, bodyScope⟩ := scope
  obtain ⟨Γ', v, H', owned', typed, hc, state, reach, hpriv, refs, havail, heval, hden, vs, ws,
    hvsSrc, hds⟩ := cells_prim_model adm before fresh notArr evaluation
  obtain ⟨tail, head, continuation⟩ := before.layout.bind_continuation
  simp only [Own.immRhs] at head
  -- the program and the function
  have lookup := before.frame.lookup
  have hrange : source.fn < P.base.size := cells_fun_range adm.scopedProgram sourceLookup
  have hfun := facts.funOk source.fn function hrange lookup
  have hdefs := facts.defs source.fn function hrange lookup
  have himmT := facts.immT source.fn function lookup
  have supply := facts.supply source.fn sourceFunction function sourceLookup lookup
  have real : x < funcFirst bodies source.fn sourceFunction :=
    cells_binding_lt adm.scopedProgram sourceLookup before.layout trivial
  obtain ⟨t, halloc, hfa⟩ := prog.leaf
  obtain ⟨p, hwrap, hp⟩ := prog.incWrap _ (cellsTablesOf_inc F P pairs slow)
  obtain ⟨tS, wrapId, ll', hok, huq⟩ := prog.uniqWrap _ (cellsTablesOf_unique F P pairs slow)
  have hT : BoolsOk (cellsTablesOf F P pairs slow).base := by
    rw [cellsTablesOf_base]; exact arrTablesOf_boolsOk P pairs
  -- the consumed code at the cursor
  obtain ⟨crest, hmap, cursor⟩ := before.frame.cursor
  rw [head] at hmap
  obtain ⟨rest', hrest', hcrest⟩ := mapM_cons_ok
    (g := fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
      (arrUniqSetsOf F bodies borrows uniqs true) true true)
    (cellsConsume_prim P (layoutOf P) (cellsL F P) source.fn x harr args
      (arrUniqSetsOf F bodies borrows uniqs true)) hmap
  subst hcrest
  obtain ⟨block, pre, blockLookup, hbody⟩ :=
    CellsCursor.body_at (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
      lookup cursor
  have hb : block ∈ function.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.fir (.prim op args)) ∈ block.body := by
    rw [← hbody]; simp
  have hentry := (adm.entrySites source.fn function lookup
    (by rw [cellsTablesOf_slow]; exact adm.libraryOk.1.sharing _ before.user)).1
    block hb x op args hi hop
  have hlastR : tail = [] → rest' = [] := by
    intro htail
    subst htail
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hrest'
    exact hrest'.symm
  -- shapes and the step's premises
  have hparts := arrLayoutOk_parts adm.arrLayoutOk
  have hwf : (cellsL F P).cert.WF := by rw [cellsL_cert]; exact hparts.checked.wf
  obtain ⟨hnextCode, hvalOk⟩ := cellsShape_prim_bind before.shape hwf evaluation
  have hopd := before.operand_opd havail
  have htag64 := cells_htag64_tagged
    (facts.boxOk source.fn function sourceFunction hrange lookup sourceLookup block hb _ hi) hop
    adm.funsInv sourceLookup hopd
  have hb64 := cells_hb64 (pairs := pairs) (slow := slow)
    (fun y _ => adm.regBoundOk source.fn y) hopd
  have hdup : ∀ vs', Own.evalArgs source.env args = some vs' → ∀ u ∈ vs', Own.Rc.CanDup H u := by
    intro vs' hvs' u hu
    rw [hvsSrc] at hvs'
    cases hvs'
    obtain ⟨w, hw⟩ := forall2_mem_left hds u hu
    exact canDup_of_den_cells heap.arr.ready hw
  have balance : Own.Rc.Balance H external (roots ++ slotVals) :=
    (Own.Rc.balance_hold (active := []) (held := roots ++ slotVals)).mpr
      (balance_of_ready heap.arr.ready)
  have inv := heap.slowHeap balance
  have hinit := arr_state_eq (mem := memory) (context := context) (callers := callers)
    before.running
  have hep : Own.Plain.evalPrim (ownTables (cellsTablesOf F P pairs slow).base) H op vs =
      .ok (v, H') := by
    have h := heval
    rw [Own.Plain.evalRhs_prim_true _ _ _ notArr, hvsSrc] at h
    exact h
  rcases CellsCursor.step_prim (R := cellsTablesOf F P pairs slow) (W := cellsW F P)
      (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
      lookup cursor hfun (before.frame.env.withRest _) supply hdefs himmT rfl hop real prog.gcd
      hT prog.entries hentry (cellsTablesOf_inc F P pairs slow)
      (cellsTablesOf_unique F P pairs slow)
      hwrap hp hok huq hnat hfa halloc heval hdup hlocs htag64
      (cells_hcmpx hop heval hden hvalOk) hb64 (cells_hkeeps (pairs := pairs) (slow := slow))
      hden hvalOk inv callers with
    ⟨mem', addresses', bump', slots', lists', after, c, hdsts, trace, hcur, hss, henv, -,
      hft⟩ | failed
  · have hlb : LiveBack H H' := by
      rcases evalPrim_cases hep with ⟨hH, -⟩ | ⟨n, -, hH, -⟩
      · rw [hH]; exact LiveBack.refl H
      · rw [hH]; exact LiveBack.of_alloc H .rc _
    have hbnd' : Own.Plain.Bounded H'.size v := by
      rcases evalPrim_cases hep with ⟨-, hnl⟩ | ⟨n, -, hH, hv⟩
      · cases v with
        | loc l => exact absurd rfl (hnl l)
        | lit _ | ctor0 _ | erased => trivial
      · subst hH hv
        show H.size < (H.alloc .rc (Own.natBody n)).2.size
        rw [Own.Proof.alloc_size]
        omega
    have hcompat : ¬ Rt.Proof.Fused (cellsTablesOf F P pairs slow).base function x →
        ArrValueCtorOk (arrTablesOf P pairs) v := fun hlive => by
      have hep' : Own.Plain.evalPrim (ownTables (arrTablesOf P pairs)) H op vs = .ok (v, H') := by
        rw [← cellsTablesOf_base F P pairs slow]; exact hep
      exact arrValueCtorOk_of_evalPrim_nat (arrTablesOf_boolsOk P pairs) hop
        (fun hc' => by
          rw [← cellsTablesOf_base F P pairs slow]
          exact CellsCursor.prim_bools
            (source := { source with rest := .bind x (.fir (.prim op args)) :: rest' })
            lookup cursor rfl hop heval hlive hc') hep'
    have hepP : Own.Plain.evalPrim P.base.tables H op vs = .ok (v, H') := by
      have h := hep
      rw [cellsTablesOf_base, arrTablesOf_ownTables] at h
      exact h
    have hrepOk : RawW.ValRepOk (cellsL F P).cert (arrRepModel H' addresses' mem')
        (((cellsL F P).cert.fn source.fn).var x) v :=
      prim_valRepOk adm.noArrCtor hepP hden hvalOk
    have hbindStep : Own.Plain.bindStep Γ x (.prim op args) borrows uniqs F.ctors true =
        .ok Γ' := by
      show Own.Plain.primStep Γ (Own.Plain.primSig F.ctors op args.length true) x args = .ok Γ'
      rw [Own.Plain.primSig_of_not_arr _ notArr]
      exact hc
    have inv' := hss.inv
    rw [← holdRoots_bind (slotVals := slotVals) refs] at inv'
    exact cells_bind_continue (r := .prim op args) next sourceLookup before continuation
      bodyScope hnextCode state
      typed (uok_prim_true harr hc before.uok)
      (before.projNotIn.of_bindStep (r := .prim op args) (nc := true)
        (projOf_none_of_fresh before.owned fresh).1 hbindStep)
      (before.slotsNonArr.of_liveBack_owned before.owned hlb (fun s hs => by
        rw [rset_bindStep (r := .prim op args) (nc := true) hbindStep] at hs; exact hs))
      (primStep_lamSig_avail_sub hc) heap.arr.ready heap.arr.ordered
      (CellsHeapState.of_slowHeap inv').1 hbnd' hcompat hvalOk hrepOk reach hpriv
      ⟨hlb.1, hretained hss⟩ hlb hss.kinds
      (by rw [hinit, arr_state_eq (mem := mem') (context := context) (callers := callers) hdsts]
          exact trace)
      hdsts ⟨rest', hrest', hcur⟩ (henv.withRest tail)
      (fun block' hblock' => FusedDoneCells.of_rest_imp (hft block' hblock').1 hlastR)
      (fun block' hblock' => TestedWord.of_rest_imp (hft block' hblock').2 hlastR)
  · exact CellsResultAt.of_failsHeap (by rw [hinit]; exact failed)

end At

end IxCC.Cfg.Rc.Proof.Array.Cells
