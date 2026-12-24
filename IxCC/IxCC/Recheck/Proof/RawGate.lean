import IxCC.Recheck.DefAsserts
import IxCC.Cfg.Rc.Proof.Array.Activation
import IxCC.Cfg.Rc.Proof.Array.CellsAdmission

/-! # The raw-program gate: what it proves about the program the lowering inlined

* `lowerNative_rawLower` / `lowerNative_rawLowerCells`: the raw program `DefAsserts.rawLower` /
  `DefAsserts.rawLowerCells` recomputes is the program `ArrayInline.lowerNative` finished
  (`ArrayNative.rawProgram l funcs main ll`).
* `allowProcs_rawProgram`: every id an annotation admits names, in that raw program, the
  procedure `Cfg.Rc.RawGate.allowProcs` pairs it with.
* `run_frames_reach`: along `Lir.step` on any program, every frame of every state reached from
  activations of `Reach raw f` runs a function of `Reach raw f`.
* `checkRaw_frames`: under the gate, every executed frame runs a source function or an admitted
  procedure; `noRc_frames`, `noAlloc_frames`, `cells_noRc_frames`, `cells_noAlloc_frames`, and
  `checkRaw_noSlowUnique` name the procedures (including counted-cells slow edges, leaf-cell
  allocations, and limb wrappers) that are never entered. -/

set_option autoImplicit false

namespace IxCC.Recheck.RawGate

open IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.RawGate
open IxCC.Recheck.DefAsserts
open IxCC.Rt.Rc.Array

/-! ## The raw program is the program the lowering inlined -/

/-- The raw program `rawLower` recomputes from the lowering's inputs and roots is the program
`ArrayInline.lowerNative` finished (`ArrayInline.finishProgram`: fast paths inlined, release
specialised) and split. -/
theorem lowerNative_rawLower {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {lowered : Rt.Lowered}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll = .ok lowered) :
    ∃ funcs main, funcs.length = (layoutOf P).sourceCount ∧
      rawLower F bodies P borrows uniqs ll lowered.roots =
        .ok (ArrayNative.rawProgram (layoutOf P) funcs main ll) ∧
      lowered.program = (ArrayInline.finishProgram (layoutOf P)
        (ArrayNative.rawProgram (layoutOf P) funcs main ll)).splitCriticalEdges := by
  obtain ⟨main, pairs, funcs, -, -, -, -, -, -, -, hmain, -, -, hca, hfn, hlen, hprog, -, -, -,
    hroots, -⟩ := arrayInline_lowerNative_parts h
  refine ⟨PtrEq.instrumentFuncs (layoutOf P) (arrPtrEqPlan F borrows) funcs, main,
    by rw [PtrEq.instrumentFuncs_length]; exact hlen, ?_, hprog⟩
  rw [hroots]
  rw [arrLayoutOf_eq] at hca
  simp only [arrRawTablesOf, arrLayoutOf_eq, layoutOf, consumed] at hfn
  unfold rawLower
  simp only [hmain, hca, hfn, bind, Except.bind, pure, Except.pure, Except.mapError, layoutOf,
    arrPtrEqPlan, arrLayoutOf_eq]

/-- The raw program `rawLowerCells` recomputes from the lowering's inputs and slow table is the
program `ArrayInline.lowerNative … (natCells := true) slow` finished (`ArrayInline.finishProgram`),
split, and wrapped with `NatCells.wrapRoots`. -/
theorem lowerNative_rawLowerCells {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Rt.Lowered}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ funcs main pairs rs,
      funcs.length = (layoutOf P).sourceCount ∧
      rawLowerCells F bodies P borrows uniqs ll slow =
        .ok (ArrayNative.rawProgram (layoutOf P) funcs main ll) ∧
      lowered.program = NatCells.wrapRoots (layoutOf P) (consumed P pairs) rs
        ((ArrayInline.finishProgram (layoutOf P)
          (ArrayNative.rawProgram (layoutOf P) funcs main ll)).splitCriticalEdges) := by
  obtain ⟨main, pairs, funcs, rs, adm, -, hprog, -⟩ := Cells.cells_lowerNative_parts h
  refine ⟨Cells.cellsInstFuncs F P borrows slow funcs, main, pairs, rs,
    by rw [Cells.cellsInstFuncs_length]; exact adm.lowered.2, ?_, hprog⟩
  have hmain := adm.exportsHead
  have hca := adm.consuming
  have hfn := adm.lowering
  simp only [Cells.cellsL, Cells.cellsW, Cells.cellsArrL, layoutOf, consumed] at hca hfn
  unfold rawLowerCells
  simp only [hmain, hca, hfn, bind, Except.bind, pure, Except.pure, layoutOf,
    Cells.cellsInstFuncs, Cells.cellsPtrEqPlan, Cells.cellsL, Cells.cellsW, Cells.cellsArrL]

/-! ## Each admitted id names its procedure in the raw program -/

private theorem getElem?_append_of_len {α : Type} {xs ys : List α} {n : Nat} (hn : xs.length = n)
    (i : Nat) : (xs ++ ys)[n + i]? = ys[i]? := by
  subst hn
  rw [List.getElem?_append_right (by omega)]
  simp

theorem rawProgram_size {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
    (main : Nat) (ll : ListLayout) :
    (ArrayNative.rawProgram l funcs main ll).funcs.size =
      ArrayNative.arrReuseBase l + 1 + 4 * l.ctors.length := by
  simp only [ArrayNative.rawProgram, List.size_toArray, List.length_append, hlen,
    arrWrappers_length, arrProcedures_length, arrProcs_length, ArrayNative.arrReuseProcs_length,
    List.length_cons, List.length_nil, ArrayNative.arrReuseBase, ArrayNative.arrBase, Layout.init,
    Layout.incProc]
  omega

section
variable {l : Layout} {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount)
  (main : Nat) (ll : ListLayout)
include hlen

private theorem toRaw {t : Nat} {fn : Lir.Func}
    (ht : t < ArrayNative.arrReuseBase l + 1 + 4 * l.ctors.length)
    (h : (rawPublicArrProgram l funcs main ll).funcs[t]? = some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[t]? = some fn := by
  have hs := rawProgram_size hlen main ll
  simp only [rawPublicArrProgram, Array.getElem?_push] at h
  have hne : ¬ t = (ArrayNative.rawProgram l funcs main ll).funcs.size := by omega
  simp only [hne, ↓reduceIte] at h
  exact h

private theorem raw_arr {t k : Nat} (ht : t = ArrayNative.arrBase l + k) (hk : k < 128)
    {fn : Lir.Func} (hfn : (ArrayNative.arrayProcs l ll)[k]? = some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[t]? = some fn := by
  subst ht
  refine toRaw hlen main ll (by unfold ArrayNative.arrReuseBase; omega) ?_
  rw [arrRaw_arrayProc hlen main k (by omega) ll]
  exact hfn

omit hlen in
private theorem arrayProcs_eq :
    ArrayNative.arrayProcs l ll =
      arrBaseProcs (ArrayNative.opsFns l) (ArrayNative.arrBase l + 13) ll ++
      (arrWrapperFuncs (ArrayNative.wrapperFns l) ll ++
      (arrPackedProcs (ArrayNative.staticFns l) ll ++
      (ArrayUniq.arrUniqProcs l.decProc (ArrayNative.staticFns l) ++
      ([Rt.Rc.Gen.freeLeaf] ++ (ArrayNative.arrPushUniqProcs l ++
        [wrapToLimbs ((ArrayNative.staticFns l).forKind (.packed .w64)),
          wrapOfLimbs ((ArrayNative.staticFns l).forKind (.packed .w64))]))))) := by
  simp only [ArrayNative.arrayProcs, List.append_assoc]

private theorem raw_packed {j : Nat} (hj : j < 80) {fn : Lir.Func}
    (hfn : (arrPackedProcs (ArrayNative.staticFns l) ll)[j]? = some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.arrBase l + 27 + j]? = some fn := by
  refine raw_arr hlen main ll (k := 27 + j) (by omega) (by omega) ?_
  rw [arrayProcs_eq, show 27 + j = 15 + (12 + j) by omega,
    getElem?_append_of_len (arrBaseProcs_length _ _ ll),
    getElem?_append_of_len (arrWrapperFuncs_length' _),
    List.getElem?_append_left (by rw [arrPackedProcs_length']; exact hj)]
  exact hfn

private theorem raw_uniq {i : Nat} (hi : i < 10) {fn : Lir.Func}
    (hfn : (ArrayUniq.arrUniqProcs l.decProc (ArrayNative.staticFns l))[i]? = some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.arrBase l + 107 + i]? = some fn := by
  refine raw_arr hlen main ll (k := 107 + i) (by omega) (by omega) ?_
  rw [arrayProcs_eq, show 107 + i = 15 + (12 + (80 + i)) by omega,
    getElem?_append_of_len (arrBaseProcs_length _ _ ll),
    getElem?_append_of_len (arrWrapperFuncs_length' _),
    getElem?_append_of_len (arrPackedProcs_length' _),
    List.getElem?_append_left (by rw [ArrayUniq.arrUniqProcs_length]; exact hi)]
  exact hfn

private theorem raw_toLimbs :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.toLimbsId l]? =
      some (wrapToLimbs (packedWrappers l .w64)) := by
  refine raw_arr hlen main ll (k := 126) rfl (by decide) ?_
  rw [arrayProcs_eq, show 126 = 15 + (12 + (80 + (10 + (1 + (8 + 0))))) by decide,
    getElem?_append_of_len (arrBaseProcs_length _ _ ll),
    getElem?_append_of_len (arrWrapperFuncs_length' _),
    getElem?_append_of_len (arrPackedProcs_length' _),
    getElem?_append_of_len (ArrayUniq.arrUniqProcs_length _ _),
    getElem?_append_of_len (n := 1) rfl,
    getElem?_append_of_len (n := 8) rfl]
  rfl

private theorem raw_ofLimbs :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.ofLimbsId l]? =
      some (wrapOfLimbs (packedWrappers l .w64)) := by
  refine raw_arr hlen main ll (k := 127) rfl (by decide) ?_
  rw [arrayProcs_eq, show 127 = 15 + (12 + (80 + (10 + (1 + (8 + 1))))) by decide,
    getElem?_append_of_len (arrBaseProcs_length _ _ ll),
    getElem?_append_of_len (arrWrapperFuncs_length' _),
    getElem?_append_of_len (arrPackedProcs_length' _),
    getElem?_append_of_len (ArrayUniq.arrUniqProcs_length _ _),
    getElem?_append_of_len (n := 1) rfl,
    getElem?_append_of_len (n := 8) rfl]
  rfl

private theorem raw_packedOps (pw : X86.Width) {j : Nat} (hj : j < 10) {fn : Lir.Func}
    (hfn : (arrPackedProcs (ArrayNative.staticFns l) ll)[10 * ArrayNative.packedKindIndex pw + j]? =
      some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.arrPackedOpsBase l pw + j]? =
      some fn := by
  have hk : 10 * ArrayNative.packedKindIndex pw + j < 80 := by
    cases pw <;> simp only [ArrayNative.packedKindIndex] <;> omega
  rw [show ArrayNative.arrPackedOpsBase l pw + j =
      ArrayNative.arrBase l + 27 + (10 * ArrayNative.packedKindIndex pw + j) by
    unfold ArrayNative.arrPackedOpsBase; omega]
  exact raw_packed hlen main ll hk hfn

private theorem raw_packedWrap (pw : X86.Width) {j : Nat} (hj : j < 10) {fn : Lir.Func}
    (hfn :
      (arrPackedProcs (ArrayNative.staticFns l) ll)[40 + 10 * ArrayNative.packedKindIndex pw + j]?
        = some fn) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayNative.arrPackedWrapperId l pw j]? =
      some fn := by
  have hk : 40 + 10 * ArrayNative.packedKindIndex pw + j < 80 := by
    cases pw <;> simp only [ArrayNative.packedKindIndex] <;> omega
  rw [show ArrayNative.arrPackedWrapperId l pw j =
      ArrayNative.arrBase l + 27 + (40 + 10 * ArrayNative.packedKindIndex pw + j) by
    unfold ArrayNative.arrPackedWrapperId ArrayNative.arrPackedWrapperBase; omega]
  exact raw_packed hlen main ll hk hfn

private theorem raw_setUniq (k : ElemKind) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayUniq.setUniqId l k]? =
      some (ArrayUniq.wrapSetUniqFunc l.decProc k) := by
  have hk := ArrayUniq.elemKindIndex_lt k
  rw [show ArrayUniq.setUniqId l k = ArrayNative.arrBase l + 107 + ArrayUniq.elemKindIndex k by
    simp only [ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayNative.arrBase, Layout.init,
      Layout.incProc] <;> omega]
  exact raw_uniq hlen main ll (by omega) (ArrayUniq.arrUniqProcs_getElem?_setUniq _ _ k)

private theorem raw_ensureUniq (k : ElemKind) :
    (ArrayNative.rawProgram l funcs main ll).funcs[ArrayUniq.ensureUniqId l k]? =
      some (ArrayUniq.wrapEnsureUniqFunc (ArrayNative.staticFns l) k) := by
  have hk := ArrayUniq.elemKindIndex_lt k
  have h1 : ArrayUniq.ensureUniqId l k =
      ArrayNative.arrBase l + 107 + (5 + ArrayUniq.elemKindIndex k) := by
    rw [show ArrayUniq.ensureUniqId l k = l.init + 115 + ArrayUniq.elemKindIndex k from rfl,
      show ArrayNative.arrBase l = l.init + 3 from rfl]
    generalize l.init = a
    generalize ArrayUniq.elemKindIndex k = b
    show a + 115 + b = a + 3 + 107 + (5 + b)
    omega
  rw [h1]
  exact raw_uniq hlen main ll (i := 5 + ArrayUniq.elemKindIndex k) (by omega)
    (ArrayUniq.arrUniqProcs_getElem?_ensureUniq _ _ k)

omit hlen in
private theorem bound_ctor {i : Nat} {c : Lam.CtorInfo} (hc : l.ctors[i]? = some c) :
    i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1

theorem pureProcs_rawProgram :
    ∀ p ∈ pureProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [pureProcs, packedWidths, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨pw, -, (rfl | rfl | rfl | rfl)⟩
  · exact toRaw hlen main ll (by simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega)
      (arrRaw_natPow hlen main ll)
  · exact toRaw hlen main ll (by simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega)
      (arrRaw_natGcd hlen main ll)
  · exact raw_arr hlen main ll (k := 0) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 1) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 3) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 5) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 6) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 15) (by unfold ArrayNative.arrOpWrapperId; omega)
      (by decide) rfl
  · exact raw_arr hlen main ll (k := 17) (by unfold ArrayNative.arrOpWrapperId; omega)
      (by decide) rfl
  · exact raw_arr hlen main ll (k := 18) (by unfold ArrayNative.arrOpWrapperId; omega)
      (by decide) rfl
  · exact raw_packedOps hlen main ll pw (j := 1) (by decide) (by cases pw <;> rfl)
  · exact raw_packedOps hlen main ll pw (j := 2) (by decide) (by cases pw <;> rfl)
  · exact raw_packedWrap hlen main ll pw (j := 1) (by decide) (by cases pw <;> rfl)
  · exact raw_setUniq hlen main ll (.packed pw)

theorem allocProcs_rawProgram :
    ∀ p ∈ allocProcs l ll, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [allocProcs, packedWidths, List.mem_append, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hp
  rcases hp with (⟨⟨c, i⟩, hci, (rfl | rfl)⟩ | (rfl | rfl | rfl | rfl)) |
    ⟨pw, -, (rfl | rfl | rfl | rfl)⟩
  · have hc : l.ctors[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
    exact toRaw hlen main ll
      (by have := bound_ctor hc; simp only [Layout.allocWrapper, ArrayNative.arrReuseBase,
        ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
      (arrRaw_alloc_wrapper hlen main i hc ll)
  · have hc : l.ctors[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
    exact toRaw hlen main ll
      (by have := bound_ctor hc; simp only [Layout.allocProc, ArrayNative.arrReuseBase,
        ArrayNative.arrBase, Layout.init, Layout.incProc]; omega)
      (arrRaw_alloc_proc hlen main i hc ll)
  · exact raw_arr hlen main ll (k := 2) rfl (by decide) rfl
  · exact raw_arr hlen main ll (k := 13) rfl (by decide) rfl
  · exact raw_toLimbs hlen main ll
  · exact raw_ofLimbs hlen main ll
  · exact raw_packedOps hlen main ll pw (j := 0) (by decide) (by cases pw <;> rfl)
  · exact raw_packedOps hlen main ll pw (j := 6) (by decide) (by cases pw <;> rfl)
  · exact raw_packedWrap hlen main ll pw (j := 0) (by decide) (by cases pw <;> rfl)
  · exact raw_packedWrap hlen main ll pw (j := 6) (by decide) (by cases pw <;> rfl)

theorem pushUniqProcs_rawProgram :
    ∀ p ∈ pushUniqProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [pushUniqProcs, packedWidths, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false] at hp
  have hk : ∀ pw : X86.Width, ArrayNative.packedKindIndex pw < 4 := by
    intro pw; cases pw <;> decide
  rcases hp with ⟨pw, -, (rfl | rfl)⟩
  · exact toRaw hlen main ll
      (by have := hk pw; simp only [ArrayNative.opsPushUniqId, ArrayNative.arrReuseBase]; omega)
      (arrRaw_opsPushUniq hlen main pw ll)
  · exact toRaw hlen main ll
      (by have := hk pw; simp only [ArrayNative.pushUniqWrapId, ArrayNative.arrReuseBase]; omega)
      (arrRaw_wrapPushUniq hlen main pw ll)

theorem freeProcs_rawProgram :
    ∀ p ∈ freeProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [freeProcs, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  exact toRaw hlen main ll (by simp only [ArrayNative.freeLeafId, ArrayNative.arrReuseBase]; omega)
    (arrRaw_freeLeaf hlen main ll)

theorem countProcs_rawProgram :
    ∀ p ∈ countProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [countProcs, cellCountProcs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  have hb : ∀ t, t ≤ l.init → t < ArrayNative.arrReuseBase l + 1 + 4 * l.ctors.length := by
    intro t ht; simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega
  rcases hp with (rfl | rfl | rfl | rfl) | rfl
  · exact toRaw hlen main ll
      (hb _ (by simp only [Layout.incWrapper, Layout.init, Layout.incProc]; omega))
      (arrRaw_inc_wrapper hlen main ll)
  · exact toRaw hlen main ll
      (hb _ (by simp only [Layout.decWrapper, Layout.init, Layout.incProc]; omega))
      (arrRaw_dec_wrapper hlen main ll)
  · exact toRaw hlen main ll (hb _ (by simp only [Layout.init, Layout.incProc]; omega))
      (arrRaw_inc_proc hlen main ll)
  · exact toRaw hlen main ll
      (hb _ (by simp only [Layout.decProc, Layout.init, Layout.incProc]; omega))
      (arrRaw_dec_proc hlen main ll)
  · exact raw_arr hlen main ll (k := 4) rfl (by decide) rfl

theorem staticReuseProcs_rawProgram :
    ∀ p ∈ staticReuseProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [staticReuseProcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨⟨c, i⟩, hci, (rfl | rfl)⟩
  · have hc : l.ctors[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
    exact toRaw hlen main ll
      (by have := bound_ctor hc; simp only [ArrayNative.arrResetUWrapper]; omega)
      (arrRaw_resetUWrapper hlen main i hc ll)
  · have hc : l.ctors[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hci
    exact toRaw hlen main ll
      (by have := bound_ctor hc; simp only [ArrayNative.arrReuseUWrapper]; omega)
      (arrRaw_reuseUWrapper hlen main i hc ll)

theorem staticReleaseProcs_rawProgram :
    ∀ p ∈ staticReleaseProcs l,
      (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [staticReleaseProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | hp
  · exact countProcs_rawProgram hlen main ll _ (by simp [countProcs, cellCountProcs])
  · exact countProcs_rawProgram hlen main ll _ (by simp [countProcs, cellCountProcs])
  · exact staticReuseProcs_rawProgram hlen main ll _ hp

theorem packedBlock_rawProgram :
    ∀ p ∈ packedBlock l ll, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [packedBlock, List.mem_map] at hp
  obtain ⟨⟨fn, j⟩, hmem, rfl⟩ := hp
  have hj : (arrPackedProcs (ArrayNative.staticFns l) ll)[j]? = some fn :=
    List.mem_zipIdx_iff_getElem?.mp hmem
  have hlt : j < 80 := by
    have := (List.getElem?_eq_some_iff.mp hj).1
    rwa [arrPackedProcs_length'] at this
  exact raw_packed hlen main ll hlt hj

theorem packedUniqProcs_rawProgram :
    ∀ p ∈ packedUniqProcs l, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  simp only [packedUniqProcs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨pw, -, (rfl | rfl)⟩
  · exact raw_setUniq hlen main ll (.packed pw)
  · exact raw_ensureUniq hlen main ll (.packed pw)

/-- **The admitted ids are not a parameter**: every id annotation `a` admits names, in the raw
program, the procedure `Cfg.Rc.RawGate.allowProcs` pairs it with. -/
theorem allowProcs_rawProgram (a : Annot) :
    ∀ p ∈ allowProcs l ll a, (ArrayNative.rawProgram l funcs main ll).funcs[p.1]? = some p.2 := by
  intro p hp
  cases a with
  | noAlloc => exact pureProcs_rawProgram hlen main ll p hp
  | noRc =>
    simp only [allowProcs, List.mem_append] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact pureProcs_rawProgram hlen main ll p hp
    · exact allocProcs_rawProgram hlen main ll p hp
    · exact pushUniqProcs_rawProgram hlen main ll p hp
    · exact freeProcs_rawProgram hlen main ll p hp
  | inPlace =>
    simp only [allowProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((((hp | hp) | hp) | rfl) | hp)
    · exact pureProcs_rawProgram hlen main ll p hp
    · exact countProcs_rawProgram hlen main ll p hp
    · exact staticReuseProcs_rawProgram hlen main ll p hp
    · exact raw_setUniq hlen main ll .boxed
    · exact freeProcs_rawProgram hlen main ll p hp
  | unboxed =>
    simp only [allowProcs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (((((rfl | rfl | rfl | rfl | rfl | rfl) | hp) | hp) | hp) | hp) | hp
    · exact toRaw hlen main ll (by simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega)
        (arrRaw_natPow hlen main ll)
    · exact toRaw hlen main ll (by simp only [ArrayNative.arrReuseBase, ArrayNative.arrBase]; omega)
        (arrRaw_natGcd hlen main ll)
    · exact raw_arr hlen main ll (k := 0) rfl (by decide) rfl
    · exact raw_arr hlen main ll (k := 1) rfl (by decide) rfl
    · exact raw_arr hlen main ll (k := 5) rfl (by decide) rfl
    · exact raw_arr hlen main ll (k := 17) (by unfold ArrayNative.arrOpWrapperId; omega)
        (by decide) rfl
    · exact packedBlock_rawProgram hlen main ll p hp
    · exact packedUniqProcs_rawProgram hlen main ll p hp
    · exact pushUniqProcs_rawProgram hlen main ll p hp
    · exact countProcs_rawProgram hlen main ll p
        (by simp only [countProcs, List.mem_append]; exact Or.inl hp)
    · exact freeProcs_rawProgram hlen main ll p hp

/-- Every id the semantic `@[no_rc]` route admits names its procedure in the raw program. -/
theorem allowStaticRelease_rawProgram :
    ∀ t ∈ allowStaticRelease l ll, ∃ p ∈ allowProcs l ll .noRc ++ staticReleaseProcs l,
      p.1 = t ∧ (ArrayNative.rawProgram l funcs main ll).funcs[t]? = some p.2 := by
  intro t ht
  simp only [allowStaticRelease, allow, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact ⟨p, List.mem_append_left _ hp, rfl, allowProcs_rawProgram hlen main ll .noRc p hp⟩
  · exact ⟨p, List.mem_append_right _ hp, rfl, staticReleaseProcs_rawProgram hlen main ll p hp⟩

end

/-! ## Execution provenance over `Lir.step` -/

/-- `s` reaches `t` in zero or more `Lir.step`s of `p`. -/
inductive Steps (p : Lir.Program) : Lir.State → Lir.State → Prop where
  | refl (s : Lir.State) : Steps p s s
  | next {s s' t : Lir.State} (c : Bool) : Lir.step p s = .next s' c → Steps p s' t → Steps p s t

theorem enter_fn {p : Lir.Program} {g : Lir.FunId} {vals : List Lir.Word} {c : Lir.Frame}
    (h : Lir.enter p g vals = some c) : c.fn = g := by
  unfold Lir.enter at h
  cases hf : p.funcs[g]? with
  | none => simp [hf] at h
  | some fn =>
    cases hb : Lir.bindParams {} fn.params vals with
    | none => simp [hf, hb] at h
    | some ρ =>
      simp only [hf, hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      rfl

theorem enter_bind_fn {p : Lir.Program} {g : Lir.FunId} {ρ : Lir.Env} {as : List Lir.Arg}
    {c : Lir.Frame} (h : (Lir.evalArgs ρ as >>= Lir.enter p g) = some c) : c.fn = g := by
  cases hv : Lir.evalArgs ρ as with
  | none => simp [hv] at h
  | some vals =>
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    exact enter_fn h

theorem takeEdge_stack {f : Lir.Func} {s : Lir.State} {fr : Lir.Frame} {rest : List Lir.Frame}
    {ρ : Lir.Env} {e : Lir.Edge} {s' : Lir.State} {c : Bool}
    (h : Lir.takeEdge f s fr rest ρ e = .next s' c) :
    ∃ fr' : Lir.Frame, fr'.fn = fr.fn ∧ s'.stack = fr' :: rest := by
  unfold Lir.takeEdge at h
  split at h
  · split at h
    · simp only [Lir.Step.next.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨_, ?_, rfl⟩
      rfl
    · cases h
  · cases h

theorem mem_nonTailCallees {fn : Lir.Func} {l : Lir.Label} {b : Lir.Block} {i : Nat}
    {hi : i < b.body.size} {rs : List Lir.VReg} {g : Lir.FunId} {as : List Lir.Arg}
    (hb : fn.blocks[l]? = some b) (hs : b.body[i] = .call rs g as) : g ∈ nonTailCallees fn := by
  unfold nonTailCallees
  refine List.mem_flatMap.mpr ⟨b, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb), ?_⟩
  unfold blockNonTailCallees
  refine List.mem_filterMap.mpr ⟨.call rs g as, ?_, rfl⟩
  rw [← hs]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)

theorem mem_tailCallees {fn : Lir.Func} {l : Lir.Label} {b : Lir.Block} {g : Lir.FunId}
    {as : List Lir.Arg} (hb : fn.blocks[l]? = some b) (ht : b.term = .tail g as) :
    g ∈ tailCallees fn := by
  unfold tailCallees
  refine List.mem_filterMap.mpr ⟨b, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb), ?_⟩
  simp [blockTailCallee, ht]

/-- One `Lir.step` keeps every frame of the stack inside `Reach p f`: a call or tail call enters
a direct callee of the running function, and every other step keeps or pops frames. -/
theorem step_frames {p : Lir.Program} {f : Lir.FunId} {s s' : Lir.State} {c : Bool}
    (hs : ∀ fr ∈ s.stack, Reach p f fr.fn) (h : Lir.step p s = .next s' c) :
    ∀ fr ∈ s'.stack, Reach p f fr.fn := by
  rcases s with ⟨mem, ctx, stack⟩
  rcases stack with _ | ⟨fr, rest⟩
  · simp [Lir.step] at h
  have hfr : Reach p f fr.fn := hs fr (List.mem_cons_self ..)
  have hrest : ∀ x ∈ rest, Reach p f x.fn := fun x hx => hs x (List.mem_cons_of_mem _ hx)
  simp only [Lir.step] at h
  cases hf : p.funcs[fr.fn]? with
  | none => simp [hf] at h
  | some fn =>
  cases hb : fn.blocks[fr.label]? with
  | none => simp [hf, hb] at h
  | some b =>
  simp only [hf, hb] at h
  by_cases hp : fr.pos < b.body.size
  · simp only [hp, ↓reduceDIte] at h
    split at h
    · rename_i rs g as hstmt
      split at h
      · rename_i callee he
        simp only [Lir.Step.next.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · rw [enter_bind_fn he]
          exact Reach.step hfr (Or.inl ⟨fn, hf, mem_nonTailCallees hb hstmt⟩)
        · exact hfr
        · exact hrest x hx
      · cases h
    · split at h
      · simp only [Lir.Step.next.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hfr
        · exact hrest x hx
      · cases h
  · simp only [hp, ↓reduceDIte] at h
    have hedge : ∀ {ρ : Lir.Env} {e : Lir.Edge},
        Lir.takeEdge fn { mem, ctx, stack := fr :: rest } fr rest ρ e = .next s' c →
        ∀ x ∈ s'.stack, Reach p f x.fn := by
      intro ρ e he x hx
      obtain ⟨fr', hfn, hst⟩ := takeEdge_stack he
      rw [hst, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [hfn]; exact hfr
      · exact hrest x hx
    split at h
    · exact hedge h
    · split at h
      · exact hedge h
      · cases h
    · split at h
      · exact hedge h
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · simp only [Lir.Step.next.injEq] at h
            obtain ⟨rfl, -⟩ := h
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · dsimp only
              exact hrest _ (List.mem_cons_self ..)
            · exact hrest x (List.mem_cons_of_mem _ hx)
          · cases h
    · rename_i g as ht
      split at h
      · rename_i callee he
        simp only [Lir.Step.next.injEq] at h
        obtain ⟨rfl, -⟩ := h
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · rw [enter_bind_fn he]
          exact Reach.step hfr (Or.inr ⟨fn, hf, mem_tailCallees hb ht⟩)
        · exact hrest x hx
      · cases h
    · cases h
    · cases h

/-- **Execution provenance**: from a state whose frames all run functions of `Reach p f` (in
particular a fresh activation of `f`), every frame of every state `Lir.step` reaches runs a
function of `Reach p f`. -/
theorem run_frames_reach {p : Lir.Program} {f : Lir.FunId} {s t : Lir.State}
    (hs : ∀ fr ∈ s.stack, Reach p f fr.fn) (h : Steps p s t) :
    ∀ fr ∈ t.stack, Reach p f fr.fn := by
  induction h with
  | refl => exact hs
  | next c hstep _ ih => exact ih (step_frames hs hstep)

theorem enter_frames {p : Lir.Program} {f : Lir.FunId} {vals : List Lir.Word} {fr : Lir.Frame}
    (h : Lir.enter p f vals = some fr) (mem : X86.Memory) (ctx : Lir.Word) :
    ∀ x ∈ ({ mem, ctx, stack := [fr] } : Lir.State).stack, Reach p f x.fn := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  rw [enter_fn h]
  exact Reach.refl

/-- Under the raw gate, every frame of an execution that starts inside `Reach raw f` runs a
source function or a procedure the annotation admits, and every admitted procedure is the one
`Cfg.Rc.RawGate.allowProcs` names. -/
theorem checkRaw_frames {l : Layout} {ll : ListLayout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) {main : Nat} {a : Annot} {f : Lir.FunId}
    (hg : checkRaw l ll (ArrayNative.rawProgram l funcs main ll) a f = .ok ())
    {s t : Lir.State} (hs : ∀ fr ∈ s.stack, Reach (ArrayNative.rawProgram l funcs main ll) f fr.fn)
    (h : Steps (ArrayNative.rawProgram l funcs main ll) s t) :
    ∀ fr ∈ t.stack, fr.fn < l.sourceCount ∨
      ∃ p ∈ allowProcs l ll a, p.1 = fr.fn ∧
        (ArrayNative.rawProgram l funcs main ll).funcs[fr.fn]? = some p.2 := by
  intro fr hfr
  obtain ⟨-, -, hin, -⟩ := checkRaw_sound hg fr.fn (run_frames_reach hs h fr hfr)
  rcases hin with hlt | hin
  · exact Or.inl hlt
  · right
    simp only [allow, List.mem_map] at hin
    obtain ⟨p, hp, hpe⟩ := hin
    exact ⟨p, hp, hpe, hpe ▸ allowProcs_rawProgram hlen main ll a p hp⟩

/-! ## The procedures an annotated function never enters -/

/-- The runtime procedures that change a reference count: the cell increment and decrement
wrappers and procedures and the array element increments. -/
def countIds (l : Layout) : List Lir.FunId :=
  [l.incWrapper, l.decWrapper, l.incProc, l.decProc, ArrayNative.arrBase l + 4]

/-- The runtime procedures that test a cell for uniqueness: `isUnique` and the copy-on-write
wrappers of every element kind. -/
def uniqTestIds (l : Layout) : List Lir.FunId :=
  ArrayNative.arrIsUniqueProc l ::
    [ElemKind.boxed, .packed .w8, .packed .w32, .packed .w64, .packed .w16].map
      (ArrayUniq.ensureUniqId l)

/-- The reset and reuse wrappers of constructor `i`, dynamic and static. -/
def resetReuseIds (l : Layout) (i : Nat) : List Lir.FunId :=
  [ ArrayNative.arrResetWrapper l i, ArrayNative.arrResetUWrapper l i,
    ArrayNative.arrReuseWrapper l i, ArrayNative.arrReuseUWrapper l i ]

/-- The array and `Nat`-limb runtime procedures that allocate or free a cell. -/
def arrAllocIds (l : Layout) : List Lir.FunId :=
  [ArrayNative.arrBase l + 2, ArrayNative.arrBase l + 13, ArrayNative.freeLeafId l,
   ArrayNative.toLimbsId l, ArrayNative.ofLimbsId l] ++
    packedWidths.flatMap fun pw =>
      [ ArrayNative.arrPackedOpsBase l pw, ArrayNative.arrPackedOpsBase l pw + 6,
        ArrayNative.arrPackedWrapperId l pw 0, ArrayNative.arrPackedWrapperId l pw 6,
        ArrayNative.opsPushUniqId l pw, ArrayNative.pushUniqWrapId l pw ]

private theorem mem_allocProcs {l : Layout} {ll : ListLayout} {x : Lir.FunId}
    (hx : x ∈ (allocProcs l ll).map (·.1)) :
    (∃ i < l.ctors.length, x = l.allocWrapper i ∨ x = l.allocProc i) ∨ x ∈ arrAllocIds l := by
  simp only [allocProcs, List.map_append, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (⟨p, ⟨⟨c, i⟩, hci, hp⟩, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, ⟨pw, hpw, hp⟩, rfl⟩
  · have hi := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hci)).1
    left
    rcases hp with rfl | rfl
    · exact ⟨i, hi, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inr rfl⟩
  · right
    rcases hp with rfl | rfl | rfl | rfl <;> simp [arrAllocIds]
  · right
    simp only [arrAllocIds, List.mem_append, List.mem_flatMap]
    right
    refine ⟨pw, hpw, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl <;> simp

private theorem mem_allow_noRc {l : Layout} {ll : ListLayout} {x : Lir.FunId}
    (hx : x ∈ allow l ll .noRc) :
    x ∈ allow l ll .noAlloc ∨
      (∃ i < l.ctors.length, x = l.allocWrapper i ∨ x = l.allocProc i) ∨ x ∈ arrAllocIds l := by
  simp only [allow, allowProcs, List.map_append, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · exact Or.inl hx
  · exact Or.inr (mem_allocProcs hx)
  · right; right
    simp only [pushUniqProcs, packedWidths, List.map_flatMap, List.mem_flatMap, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨pw, hpw, hx⟩ := hx
    simp only [arrAllocIds, List.mem_append, List.mem_flatMap]
    right
    refine ⟨pw, by simpa [packedWidths] using hpw, ?_⟩
    rcases hx with rfl | rfl <;> simp
  · right; right
    simp only [freeProcs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    subst hx
    simp [arrAllocIds]

private theorem notMem_forbidden_of_noAlloc {l : Layout} {ll : ListLayout} {x : Lir.FunId}
    (hx : x < l.sourceCount ∨ x ∈ allow l ll .noAlloc) :
    x ∉ countIds l ∧ x ∉ uniqTestIds l ∧ x ∉ arrAllocIds l ∧
      ∀ i < l.ctors.length,
        x ≠ l.allocWrapper i ∧ x ≠ l.allocProc i ∧ x ∉ resetReuseIds l i := by
  refine ⟨?_, ?_, ?_, fun i hi => ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [allow, allowProcs, pureProcs, countIds, uniqTestIds, resetReuseIds, arrAllocIds,
      packedWidths, List.map_append, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, ne_eq, Layout.incWrapper, Layout.decWrapper, Layout.allocWrapper,
      Layout.allocProc, Layout.decProc, Layout.init, Layout.incProc, ArrayNative.arrBase,
      ArrayNative.arrReuseBase, ArrayNative.arrIsUniqueProc, ArrayNative.arrResetWrapper,
      ArrayNative.arrResetUWrapper, ArrayNative.arrReuseWrapper, ArrayNative.arrReuseUWrapper,
      ArrayNative.freeLeafId, ArrayNative.toLimbsId, ArrayNative.ofLimbsId,
      ArrayNative.arrOpWrapperId, ArrayNative.arrPackedOpsBase,
      ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
      ArrayNative.opsPushUniqId, ArrayNative.pushUniqWrapId, ArrayNative.packedKindIndex,
      ArrayUniq.setUniqId, ArrayUniq.setUniqBase, ArrayUniq.ensureUniqId,
      ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex] at hx ⊢
    delta Lir.FunId at *
    omega

private theorem notMem_forbidden_of_noRc {l : Layout} {ll : ListLayout} {x : Lir.FunId}
    (hx : x < l.sourceCount ∨ x ∈ allow l ll .noRc) :
    x ∉ countIds l ∧ x ∉ uniqTestIds l ∧ ∀ i < l.ctors.length, x ∉ resetReuseIds l i := by
  have hpure : x < l.sourceCount ∨ x ∈ allow l ll .noAlloc →
      x ∉ countIds l ∧ x ∉ uniqTestIds l ∧ ∀ i < l.ctors.length, x ∉ resetReuseIds l i := by
    intro h
    obtain ⟨h1, h2, -, h3⟩ := notMem_forbidden_of_noAlloc h
    exact ⟨h1, h2, fun i hi => (h3 i hi).2.2⟩
  rcases hx with hx | hx
  · exact hpure (Or.inl hx)
  rcases mem_allow_noRc hx with hx | ⟨i, hi, hx⟩ | hx
  · exact hpure (Or.inr hx)
  all_goals
    refine ⟨?_, ?_, fun j hj => ?_⟩
    all_goals
      simp only [countIds, uniqTestIds, resetReuseIds, arrAllocIds, packedWidths,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Layout.incWrapper,
        Layout.decWrapper, Layout.allocWrapper, Layout.allocProc, Layout.decProc, Layout.init,
        Layout.incProc, ArrayNative.arrBase, ArrayNative.arrReuseBase,
        ArrayNative.arrIsUniqueProc, ArrayNative.arrResetWrapper, ArrayNative.arrResetUWrapper,
        ArrayNative.arrReuseWrapper, ArrayNative.arrReuseUWrapper, ArrayNative.freeLeafId,
        ArrayNative.toLimbsId, ArrayNative.ofLimbsId, ArrayNative.arrPackedOpsBase,
        ArrayNative.arrPackedWrapperId, ArrayNative.arrPackedWrapperBase,
        ArrayNative.opsPushUniqId, ArrayNative.pushUniqWrapId, ArrayNative.packedKindIndex,
        ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex] at hx ⊢
      delta Lir.FunId at *
      omega

/-- **`@[no_alloc]` on the raw program**: under the raw gate, no execution that starts inside
`Reach raw f` enters a procedure that changes a reference count, tests uniqueness, resets or
reuses a cell, or allocates or frees one; every runtime frame runs a pure procedure of
`Cfg.Rc.RawGate.pureProcs`. -/
theorem noAlloc_frames {l : Layout} {ll : ListLayout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) {main : Nat} {f : Lir.FunId}
    (hg : checkRaw l ll (ArrayNative.rawProgram l funcs main ll) .noAlloc f = .ok ())
    {s t : Lir.State} (hs : ∀ fr ∈ s.stack, Reach (ArrayNative.rawProgram l funcs main ll) f fr.fn)
    (h : Steps (ArrayNative.rawProgram l funcs main ll) s t) :
    ∀ fr ∈ t.stack,
      (fr.fn < l.sourceCount ∨ ∃ p ∈ pureProcs l, p.1 = fr.fn ∧
        (ArrayNative.rawProgram l funcs main ll).funcs[fr.fn]? = some p.2) ∧
      fr.fn ∉ countIds l ∧ fr.fn ∉ uniqTestIds l ∧ fr.fn ∉ arrAllocIds l ∧
      ∀ i < l.ctors.length,
        fr.fn ≠ l.allocWrapper i ∧ fr.fn ≠ l.allocProc i ∧ fr.fn ∉ resetReuseIds l i := by
  intro fr hfr
  have hb := checkRaw_frames hlen hg hs h fr hfr
  refine ⟨hb, notMem_forbidden_of_noAlloc (ll := ll) ?_⟩
  rcases hb with hb | ⟨p, hp, hpe, -⟩
  · exact Or.inl hb
  · exact Or.inr (List.mem_map.mpr ⟨p, hp, hpe⟩)

/-- **`@[no_rc]` on the raw program**: under the raw gate, no execution that starts inside
`Reach raw f` enters a procedure that changes a reference count, tests uniqueness, or resets or
reuses a cell; every runtime frame runs a pure, allocation-only or static-drop procedure of
`Cfg.Rc.RawGate.allowProcs l ll .noRc`. -/
theorem noRc_frames {l : Layout} {ll : ListLayout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) {main : Nat} {f : Lir.FunId}
    (hg : checkRaw l ll (ArrayNative.rawProgram l funcs main ll) .noRc f = .ok ())
    {s t : Lir.State} (hs : ∀ fr ∈ s.stack, Reach (ArrayNative.rawProgram l funcs main ll) f fr.fn)
    (h : Steps (ArrayNative.rawProgram l funcs main ll) s t) :
    ∀ fr ∈ t.stack,
      (fr.fn < l.sourceCount ∨ ∃ p ∈ allowProcs l ll .noRc, p.1 = fr.fn ∧
        (ArrayNative.rawProgram l funcs main ll).funcs[fr.fn]? = some p.2) ∧
      fr.fn ∉ countIds l ∧ fr.fn ∉ uniqTestIds l ∧
      ∀ i < l.ctors.length, fr.fn ∉ resetReuseIds l i := by
  intro fr hfr
  have hb := checkRaw_frames hlen hg hs h fr hfr
  refine ⟨hb, notMem_forbidden_of_noRc (ll := ll) ?_⟩
  rcases hb with hb | ⟨p, hp, hpe, -⟩
  · exact Or.inl hb
  · exact Or.inr (List.mem_map.mpr ⟨p, hp, hpe⟩)

/-! ## Counted-cells slow edges and leaf-cell allocations -/

/-- The slow-edge uniqueness wrapper (`ArrayUniq.ensureUniqId l (.packed .w64)`) is not admitted
by `@[no_alloc]`, `@[no_rc]`, or `@[in_place]`. -/
theorem notMem_slowUnique_allow (l : Layout) (ll : ListLayout) {a : Annot}
    (ha : a ≠ .unboxed) :
    ArrayUniq.ensureUniqId l (.packed .w64) ∉ allow l ll a := by
  intro hmem
  cases a with
  | noAlloc =>
    obtain ⟨-, huniq, -, -⟩ := notMem_forbidden_of_noAlloc (Or.inr hmem)
    exact huniq (by simp [uniqTestIds])
  | noRc =>
    obtain ⟨-, huniq, -⟩ := notMem_forbidden_of_noRc (Or.inr hmem)
    exact huniq (by simp [uniqTestIds])
  | inPlace =>
    simp only [allow, allowProcs, List.map_append, List.mem_append] at hmem
    rcases hmem with ((((hmem | hmem) | hmem) | hmem) | hmem)
    · obtain ⟨-, huniq, -, -⟩ := notMem_forbidden_of_noAlloc (ll := ll) (Or.inr hmem)
      exact huniq (by simp [uniqTestIds])
    · simp only [countProcs, cellCountProcs, List.map_append, List.map_cons, List.map_nil,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        ArrayNative.arrBase, Layout.incWrapper, Layout.decWrapper, Layout.decProc,
        Layout.init, Layout.incProc] at hmem
      delta Lir.FunId at *
      omega
    · simp only [staticReuseProcs, List.mem_map, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      obtain ⟨p, ⟨⟨c, i⟩, _, rfl | rfl⟩, heq⟩ := hmem
      · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
          ArrayNative.arrResetUWrapper, ArrayNative.arrReuseBase, ArrayNative.arrBase,
          Layout.init, Layout.incProc] at heq
        delta Lir.FunId at *
        omega
      · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
          ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseBase, ArrayNative.arrBase,
          Layout.init, Layout.incProc] at heq
        delta Lir.FunId at *
        omega
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        ArrayUniq.setUniqId, ArrayUniq.setUniqBase, Layout.init, Layout.incProc] at hmem
      delta Lir.FunId at *
      omega
    · simp only [freeProcs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        ArrayNative.freeLeafId, ArrayNative.arrBase, Layout.init, Layout.incProc] at hmem
      delta Lir.FunId at *
      omega
  | unboxed => exact absurd rfl ha

/-- The slow-edge uniqueness wrapper (`ArrayUniq.ensureUniqId l (.packed .w64)`) is not admitted
by the semantic `@[no_rc]` route either. -/
theorem notMem_slowUnique_allowStaticRelease (l : Layout) (ll : ListLayout) :
    ArrayUniq.ensureUniqId l (.packed .w64) ∉ allowStaticRelease l ll := by
  intro hmem
  simp only [allowStaticRelease, List.mem_append] at hmem
  rcases hmem with hmem | hmem
  · exact notMem_slowUnique_allow l ll (by decide) hmem
  · simp only [staticReleaseProcs, staticReuseProcs, List.map_append, List.map_cons,
      List.map_nil, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with (hmem | hmem) | ⟨p, ⟨⟨c, i⟩, _, rfl | rfl⟩, heq⟩
    · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        Layout.decWrapper, Layout.init, Layout.incProc] at hmem
      delta Lir.FunId at *
      omega
    · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        Layout.decProc, Layout.init, Layout.incProc] at hmem
      delta Lir.FunId at *
      omega
    · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        ArrayNative.arrResetUWrapper, ArrayNative.arrReuseBase, ArrayNative.arrBase,
        Layout.init, Layout.incProc] at heq
      delta Lir.FunId at *
      omega
    · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
        ArrayNative.arrReuseUWrapper, ArrayNative.arrReuseBase, ArrayNative.arrBase,
        Layout.init, Layout.incProc] at heq
      delta Lir.FunId at *
      omega

/-- **No counted-cells slow edge under `@[no_alloc]`, `@[no_rc]`, or `@[in_place]`**: under
`checkRaw`, no function reachable from `f` in `raw` calls the slow-edge uniqueness wrapper
`ArrayUniq.ensureUniqId l (.packed .w64)` (which every counted-cells slow block calls). -/
theorem checkRaw_noSlowUnique {l : Layout} {ll : ListLayout} {raw : Lir.Program}
    {a : Annot} (ha : a ≠ .unboxed) {f : Lir.FunId}
    (hg : checkRaw l ll raw a f = .ok ()) :
    ∀ g, Reach raw f g → ∀ fn, raw.funcs[g]? = some fn →
      ArrayUniq.ensureUniqId l (.packed .w64) ∉ callees fn := by
  intro g hrg fn hfn hcal
  obtain ⟨fn', hfn', -, hcs⟩ := checkRaw_sound hg g hrg
  rw [hfn] at hfn'
  cases hfn'
  rcases hcs _ hcal with hlt | hmem
  · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
      Layout.init, Layout.incProc] at hlt
    delta Lir.FunId at *
    omega
  · exact notMem_slowUnique_allow l ll ha hmem

/-- **No counted-cells slow edge on the semantic `@[no_rc]` route**: under `checkRawWith` over
`allowStaticRelease`, no function reachable from `f` in `raw` calls the slow-edge uniqueness
wrapper `ArrayUniq.ensureUniqId l (.packed .w64)`. -/
theorem checkRawWith_staticRelease_noSlowUnique {label : String} {l : Layout} {ll : ListLayout}
    {raw : Lir.Program} {f : Lir.FunId}
    (hg : checkRawWith label l (allowStaticRelease l ll) raw f = .ok ()) :
    ∀ g, Reach raw f g → ∀ fn, raw.funcs[g]? = some fn →
      ArrayUniq.ensureUniqId l (.packed .w64) ∉ callees fn := by
  intro g hrg fn hfn hcal
  obtain ⟨fn', hfn', -, hcs⟩ := checkRawWith_sound hg g hrg
  rw [hfn] at hfn'
  cases hfn'
  rcases hcs _ hcal with hlt | hmem
  · simp only [ArrayUniq.ensureUniqId, ArrayUniq.ensureUniqBase, ArrayUniq.elemKindIndex,
      Layout.init, Layout.incProc] at hlt
    delta Lir.FunId at *
    omega
  · exact notMem_slowUnique_allowStaticRelease l ll hmem

/-- **`@[no_alloc]` on a counted-cells raw program**: for any accepted cells lowering
(`ArrayInline.lowerNative … true slow = .ok lowered`), when `checkRaw … .noAlloc f` accepts its
raw program `raw` (`rawLowerCells`), every frame reached from `f` in `raw` runs a source function
or a pure procedure of `pureProcs`, and never enters `l.incWrapper`, the slow-edge uniqueness
wrapper `ArrayUniq.ensureUniqId l (.packed .w64)`, the counted leaf-cell allocator
`(ArrayNative.packedOpsFns l .w64).alloc`, `wrapToLimbs`/`wrapOfLimbs`, or any other count,
uniqueness-test, reset/reuse, or allocation/free procedure. -/
theorem cells_noAlloc_frames {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Rt.Lowered} {raw : Lir.Program} {f : Lir.FunId}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hraw : rawLowerCells F bodies P borrows uniqs ll slow = .ok raw)
    (hg : checkRaw (layoutOf P) ll raw .noAlloc f = .ok ())
    {s t : Lir.State} (hs : ∀ fr ∈ s.stack, Reach raw f fr.fn) (hsteps : Steps raw s t) :
    let l := layoutOf P
    ∀ fr ∈ t.stack,
      (fr.fn < l.sourceCount ∨
        ∃ p ∈ pureProcs l, p.1 = fr.fn ∧ raw.funcs[fr.fn]? = some p.2) ∧
      fr.fn ≠ l.incWrapper ∧
      fr.fn ≠ ArrayUniq.ensureUniqId l (.packed .w64) ∧
      fr.fn ≠ (ArrayNative.packedOpsFns l .w64).alloc ∧
      fr.fn ≠ ArrayNative.toLimbsId l ∧
      fr.fn ≠ ArrayNative.ofLimbsId l ∧
      fr.fn ∉ countIds l ∧ fr.fn ∉ uniqTestIds l ∧ fr.fn ∉ arrAllocIds l := by
  obtain ⟨funcs, main, -, -, hlen, hraw', -⟩ := lowerNative_rawLowerCells h
  rw [hraw'] at hraw
  cases hraw
  dsimp only
  intro fr hfr
  obtain ⟨hb, hc, hu, ha, -⟩ := noAlloc_frames hlen hg hs hsteps fr hfr
  refine ⟨hb, fun heq => hc (heq ▸ by simp [countIds]),
    fun heq => hu (heq ▸ by simp [uniqTestIds]),
    fun heq => ha (heq ▸ by simp [arrAllocIds, packedWidths, ArrayNative.packedOpsFns]),
    fun heq => ha (heq ▸ by simp [arrAllocIds]),
    fun heq => ha (heq ▸ by simp [arrAllocIds]), hc, hu, ha⟩

/-- **`@[no_rc]` on a counted-cells raw program**: for any accepted cells lowering
(`ArrayInline.lowerNative … true slow = .ok lowered`), when `checkRaw … .noRc f` accepts its raw
program `raw` (`rawLowerCells`), every frame reached from `f` in `raw` runs a source function or
a procedure of `allowProcs l ll .noRc` (which includes `wrapToLimbs`, `wrapOfLimbs`, and the
packed 64-bit leaf-cell allocator), and never enters `l.incWrapper`, the slow-edge uniqueness
wrapper `ArrayUniq.ensureUniqId l (.packed .w64)`, or any count, uniqueness-test, or reset/reuse
procedure. -/
theorem cells_noRc_frames {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Rt.Lowered} {raw : Lir.Program} {f : Lir.FunId}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok lowered)
    (hraw : rawLowerCells F bodies P borrows uniqs ll slow = .ok raw)
    (hg : checkRaw (layoutOf P) ll raw .noRc f = .ok ())
    {s t : Lir.State} (hs : ∀ fr ∈ s.stack, Reach raw f fr.fn) (hsteps : Steps raw s t) :
    let l := layoutOf P
    ∀ fr ∈ t.stack,
      (fr.fn < l.sourceCount ∨
        ∃ p ∈ allowProcs l ll .noRc, p.1 = fr.fn ∧ raw.funcs[fr.fn]? = some p.2) ∧
      fr.fn ≠ l.incWrapper ∧
      fr.fn ≠ ArrayUniq.ensureUniqId l (.packed .w64) ∧
      fr.fn ∉ countIds l ∧ fr.fn ∉ uniqTestIds l ∧
      ∀ i < l.ctors.length, fr.fn ∉ resetReuseIds l i := by
  obtain ⟨funcs, main, -, -, hlen, hraw', -⟩ := lowerNative_rawLowerCells h
  rw [hraw'] at hraw
  cases hraw
  dsimp only
  intro fr hfr
  obtain ⟨hb, hc, hu, hr⟩ := noRc_frames hlen hg hs hsteps fr hfr
  refine ⟨hb, fun heq => hc (heq ▸ by simp [countIds]),
    fun heq => hu (heq ▸ by simp [uniqTestIds]), hc, hu, hr⟩

end IxCC.Recheck.RawGate
