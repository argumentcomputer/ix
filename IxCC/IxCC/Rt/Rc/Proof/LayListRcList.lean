import IxCC.Rt.Rc.Proof.LayListRcBase

/-! # Plain-RC `layList` Array-Free (`hasArrPrim = false`) Bridge (`IxCC.Rt.Rc.Proof.LayListRcList`) -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Proof

open IxCC.Lir
open IxCC.X86 (Memory Driver)
open IxCC.X86.Exe.Bytes (consHeader byteWord nilWord writeCells layList
  writeCells_nil writeCells_cons writeCells_snoc writeCells_addr writeCells_head
  writeCells_outside write_bytes_perm write_bytes_congr)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64
  firByteList)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes dynamicHeader)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind FreeChain freeHeadAddress
  bumpAddress limitAddress bumpAddress_eq limitAddress_eq)
open IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Recheck.RcReplay
open IxCC.Sem (Result Sim ClockMono)

/-! ## Section 4: Array-free (`hasArrPrim = false`) bridge (`bytesListEntry_sim_fir`) -/

/-- Inductive dynamic-RC `Own.Heap` and head `Own.RVal` representing `bs : List UInt8`:
cell `i < bs.length` lives at location `i` (corresponding to address `base + 24 * i`),
holding `cons(bs[bs.length - 1 - i], if i = 0 then nil else loc (i - 1))` with `refs = 1`. -/
def listHeap (nilInfo consInfo : Fir.CtorInfo) : List UInt8 → Own.Heap × Own.RVal
  | [] => ({}, .ctor0 nilInfo)
  | b :: bs =>
    let (H, tail) := listHeap nilInfo consInfo bs
    let (v, H') := H.alloc .rc ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    (H', v)

private theorem listHeap_spec (nilInfo consInfo : Fir.CtorInfo) (hConsAr : consInfo.arity = 2) :
    ∀ bs : List UInt8,
      let (H, v) := listHeap nilInfo consInfo bs
      H.size = bs.length ∧
      v = (if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1)) ∧
      (∀ l, H.cell? l = if h : l < bs.length then
        some (.live 1 .dyn ⟨consInfo,
          [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
           if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none) ∧
      Own.Rc.HeapOk H ∧
      Own.Proof.Den H v (firByteList nilInfo consInfo bs) ∧
      (∀ l, Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0)
  | [] => by
    refine ⟨rfl, rfl, fun l => by simp [Own.Heap.cell?], Own.Rc.heapOk_empty,
      Own.Proof.den_ctor0 {} nilInfo,
      fun l => by simp [Own.Rc.edgeCount, Own.Rc.total]⟩
  | b :: bs => by
    obtain ⟨hsz, hv, hcell, hok, hden, hedge⟩ := listHeap_spec nilInfo consInfo hConsAr bs
    simp only [listHeap]
    let H := (listHeap nilInfo consInfo bs).1
    let tail := (listHeap nilInfo consInfo bs).2
    let body : Own.Body := ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    have hAllocSz : (H.alloc .rc body).2.size = H.size + 1 := Own.Proof.alloc_size .rc H body
    have hAllocFst : (H.alloc .rc body).1 = .loc H.size := Own.Proof.alloc_fst .rc H body
    have hAllocCell : ∀ l, (H.alloc .rc body).2.cell? l =
        if l = H.size then some (.live 1 .dyn body) else H.cell? l := by
      intro l
      by_cases hlt : l < H.size
      · have hne : l ≠ H.size := by omega
        rw [ite_eq_right (fun h => absurd h hne)]
        unfold Own.Heap.alloc Own.Heap.cell?
        exact (Array.getElem?_push_lt hlt).trans (Array.getElem?_eq_getElem hlt).symm
      · by_cases heq : l = H.size
        · subst heq; simp only [↓reduceIte]; exact Own.Proof.alloc_cell .rc H body
        · rw [ite_eq_right (fun h => absurd h heq)]
          have hnone1 : (H.alloc .rc body).2.cell? l = none := alloc_cell_none (by omega)
          have hnone2 : H.cell? l = none := Array.getElem?_eq_none (by unfold Own.Heap.size at hlt; omega)
          exact hnone1.trans hnone2.symm
    have hCellNew : ∀ l, (H.alloc .rc body).2.cell? l =
        if h : l < (b :: bs).length then
          some (.live 1 .dyn ⟨consInfo,
            [.lit (.nat ((b :: bs)[(b :: bs).length - 1 - l]'(by omega)).toNat),
             if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none := by
      intro l
      rw [hAllocCell l, hsz]
      by_cases heq : l = bs.length
      · subst heq
        simp only [List.length_cons, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel,
          Nat.sub_self, List.getElem_cons_zero]
        congr 1
        simp only [body, Own.Cell.live.injEq, Own.Body.mk.injEq, List.cons.injEq, true_and, and_true]
        change tail = _
        have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
        rw [hv']
      · rw [ite_eq_right (fun h => absurd h heq)]
        have hc' : H.cell? l = if h : l < bs.length then _ else none := hcell l
        rw [hc']
        by_cases hlt : l < bs.length
        · have hlt' : l < (b :: bs).length := by simp; omega
          rw [dite_eq_left hlt, dite_eq_left hlt']
          have hidx : (b :: bs)[(b :: bs).length - 1 - l]'(by omega) = bs[bs.length - 1 - l]'(by omega) := by
            have he : (b :: bs).length - 1 - l = (bs.length - 1 - l) + 1 := by simp; omega
            simp only [he, List.getElem_cons_succ]
          rw [hidx]
        · have hlt' : ¬ (l < (b :: bs).length) := by simp; omega
          rw [dite_eq_right hlt, dite_eq_right hlt']
    have hOkNew : Own.Rc.HeapOk (H.alloc .rc body).2 := by
      intro l rc m bd hc
      rw [hAllocCell l] at hc
      by_cases heq : l = H.size
      · rw [ite_eq_left heq] at hc
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, Nat.zero_lt_one, by simp [body, hConsAr], by simp [body, hConsAr], fun child hmem => ?_⟩
        simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · have hv0 : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
          rw [hv0] at h2
          split at h2
          · cases h2
          · cases h2; rw [heq, hsz]; omega
      · rw [ite_eq_right (fun h => absurd h heq)] at hc
        exact hok l rc m bd hc
    have hDenNew : Own.Proof.Den (H.alloc .rc body).2 (H.alloc .rc body).1
        (firByteList nilInfo consInfo (b :: bs)) :=
      Own.Proof.den_alloc .rc H consInfo (.cons (Own.Proof.den_lit H (.nat b.toNat)) (.cons hden .nil))
    have hEdgeNew : ∀ l, Own.Rc.edgeCount (H.alloc .rc body).2 l = if l + 1 < (b :: bs).length then 1 else 0 := by
      intro l
      have hStepEdge : Own.Rc.edgeCount (H.alloc .rc body).2 l =
          Own.Rc.edgeCount H l + Own.Rc.refsIn l body.fields := by
        show Own.Rc.total (Own.Rc.fieldRefs l) (H.cells.push (.live 1 .dyn body)).toList =
          Own.Rc.total (Own.Rc.fieldRefs l) H.cells.toList + Own.Rc.refsIn l body.fields
        rw [Array.toList_push, Own.Rc.total_append]
        simp [Own.Rc.total, Own.Rc.fieldRefs]
      rw [hStepEdge]
      have hedge' : Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0 := hedge l
      have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
      rw [hedge']
      have hlitNe : Own.RVal.lit (.nat b.toNat) ≠ .loc l := fun h => by cases h
      have hrefsBody : Own.Rc.refsIn l body.fields =
          if bs.length ≠ 0 ∧ l = bs.length - 1 then 1 else 0 := by
        simp only [body, Own.Rc.refsIn, hv', hlitNe, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        by_cases h0 : bs.length = 0
        · simp [h0]
        · by_cases hl : l = bs.length - 1
          · subst hl; simp [h0]
          · have hne : Own.RVal.loc (bs.length - 1) ≠ .loc l := fun h => hl (Own.RVal.loc.inj h).symm
            simp [h0, hl, hne]
      rw [hrefsBody, List.length_cons]
      by_cases h0 : bs.length = 0
      · simp [h0]
      · by_cases hl : l = bs.length - 1
        · subst hl
          have h1 : ¬ (bs.length - 1 + 1 < bs.length) := by omega
          have h2 : bs.length - 1 + 1 < bs.length + 1 := by omega
          simp [h0, h1, h2]
        · have hiff : (l + 1 < bs.length) ↔ (l + 1 < bs.length + 1) := by omega
          simp [hiff, hl]
    exact ⟨by rw [hAllocSz, hsz]; rfl, by rw [hAllocFst, hsz]; simp, hCellNew, hOkNew, hDenNew, hEdgeNew⟩

/-- Stamping loop of `bytesListEntry`: walks `revCells base bs.length` from `w`, writing
`dynamicHeader 2 3 1 1` to `[c + 0]` of every cell `c ∈ revCells base bs.length`, preserving
all bytes outside `⋃_{i < bs.length} [base + 24*i, base + 24*i + 8)`, and returning to
block 3 in `bs.length` charges. -/
theorem stampList_star {p : Program} {entryFn rootFn : FunId} {sym : String}
    (hEntry : p.funcs[entryFn]? = some (bytesListEntry sym rootFn))
    {base : Word} (hAlign : base.toNat % 8 = 0) {ctx w0 : Word} :
    ∀ (bs : List UInt8) (cur : Word) (m : Memory) (e : Env),
      base.toNat + 24 * bs.length < 2 ^ 63 →
      (∀ i < bs.length, ∀ j < 24,
        m.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
        m.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true) →
      ListAt m cur (bs.map byteWord) (revCells base bs.length) →
      e[0]? = some w0 → e[1]? = some cur →
      ∃ m' e',
        MemFrame m m' (fun x => ∃ i < bs.length, base.toNat + 24 * i ≤ x ∧ x < base.toNat + 24 * i + 8) ∧
        (∀ i < bs.length, WordAt m' (base + UInt64.ofNat (24 * i)) (dynamicHeader 2 3 1 1)) ∧
        e'[0]? = some w0 ∧
        Sem.Star (semStep p)
          (State.mk m ctx [{ fn := entryFn, label := 1, pos := 0, env := e }])
          bs.length
          (State.mk m' ctx [{ fn := entryFn, label := 3, pos := 0, env := e' }])
  | [], cur, m, e, _, _, hlist, h0, h1 => by
    cases hlist with
    | nil hwOdd =>
      refine ⟨m, e, MemFrame.refl _ _, fun _ hi => absurd hi (Nat.not_lt_zero _), h0, ?_⟩
      refine .free ?_ (.refl _)
      simp [semStep, Lir.step, hEntry, bytesListEntry, Arg.eval, h1, hwOdd, takeEdge, evalArgs, bindParams, Step.toSem]
  | b :: bs, cur, m, e, hfit, hacc, hlist, h0, h1 => by
    simp only [List.length_cons] at hfit
    simp only [List.map_cons, List.length_cons, revCells] at hlist
    cases hlist with
    | cons hwEven hcellFit hHead hTail hRest =>
      rename_i next
      let cell := base + UInt64.ofNat (24 * bs.length)
      have hcellNat : cell.toNat = base.toNat + 24 * bs.length :=
        addr_toNat (by omega)
      have haccCell : ∀ j < 24, m.readable (cell + UInt64.ofNat j) = true ∧
          m.writable (cell + UInt64.ofNat j) = true :=
        hacc bs.length (by simp)
      have hWr : m.write? .w64 cell (dynamicHeader 2 3 1 1) =
          .ok (m.write .w64 cell (dynamicHeader 2 3 1 1)) :=
        write?_ok fun j hj => (haccCell j (by simp [X86.Width.bytes] at hj; omega)).2
      let m1 := m.write .w64 cell (dynamicHeader 2 3 1 1)
      have hFrame1 : MemFrame m m1 (fun x => cell.toNat ≤ x ∧ x < cell.toNat + 8) :=
        (MemFrame.write m .w64 cell (dynamicHeader 2 3 1 1) (by simp [X86.Width.bytes]; omega)).mono
          fun x hx => by simpa [Span, X86.Width.bytes] using hx
      have h16 : (cell + 16).toNat = cell.toNat + 16 := addr_toNat (i := 16) (by omega)
      have hTail1 : WordAt m1 (cell + 16) next :=
        hFrame1.wordAt hTail (by rw [h16]; omega) fun x h1' h2' ⟨lo, hi⟩ => by rw [h16] at h1'; omega
      have hHdr1 : WordAt m1 cell (dynamicHeader 2 3 1 1) :=
        wordAt_write64 fun j hj => (haccCell j (by omega)).1
      have hRest1 : ListAt m1 next (bs.map byteWord) (revCells base bs.length) := by
        refine hFrame1.listAt hRest fun c hc x hx1 hx2 ⟨hlo, _⟩ => ?_
        obtain ⟨i, hi, rfl⟩ := revCells_mem hc
        have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i :=
          addr_toNat (by omega)
        omega
      have hacc' : ∀ i < bs.length, ∀ j < 24,
          m1.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
          m1.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true := by
        intro i hi j hj
        rw [hFrame1.readable, hFrame1.writable]
        exact hacc i (by simp; omega) j hj
      let e1 := (e.insert 2 next).insert 1 next
      obtain ⟨m2, e2, hFrame2, hHdrs2, h0', hStar2⟩ :=
        stampList_star hEntry hAlign (ctx := ctx) (w0 := w0) bs next m1 e1
          (by omega) hacc' hRest1
          (by simp only [e1, Std.HashMap.getElem?_insert, show ((1 : VReg) == 0) = false from rfl,
                show ((2 : VReg) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact h0)
          (by simp [e1])
      have hFrameAll : MemFrame m m2
          (fun x => ∃ i < bs.length + 1, base.toNat + 24 * i ≤ x ∧ x < base.toNat + 24 * i + 8) :=
        (hFrame1.mono fun x ⟨lo, hi⟩ => ⟨bs.length, Nat.lt_succ_self _, by omega, by omega⟩).trans
          (hFrame2.mono fun x ⟨i, hi, lo, hi2⟩ => ⟨i, Nat.lt_succ_of_lt hi, lo, hi2⟩)
      have hHdrsAll : ∀ i < bs.length + 1, WordAt m2 (base + UInt64.ofNat (24 * i)) (dynamicHeader 2 3 1 1) := by
        intro i hi
        by_cases heq : i = bs.length
        · subst heq
          refine hFrame2.wordAt hHdr1 (by rw [hcellNat]; omega) fun x hx1 hx2 ⟨j, hj, lo, hi2⟩ => ?_
          rw [hcellNat] at hx1 hx2; omega
        · exact hHdrs2 i (by omega)
      have hBlk1 : (bytesListEntry sym rootFn).blocks[1]? =
          some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
      have hBlk2 : (bytesListEntry sym rootFn).blocks[2]? =
          some { body := #[.store .w64 { base := some (.v 1), disp := 0 } (.imm (dynamicHeader 2 3 1 1)),
                           .assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })],
                 term := .jump { target := 1, args := [.v 2] } } := rfl
      have hBrFalse : semStep p (State.mk m ctx [{ fn := entryFn, label := 1, pos := 0, env := e }]) =
          .next (State.mk m ctx [{ fn := entryFn, label := 2, pos := 0, env := e }]) false := by
        unfold semStep Lir.step
        simp only [hEntry, hBlk1, Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, Arg.eval, h1, hwEven,
          Bool.false_eq_true, ↓reduceIte, takeEdge, evalArgs, List.mapM_nil, Option.pure_def,
          hBlk2, bindParams, Step.toSem]
        rfl
      have hStoreStep : semStep p (State.mk m ctx [{ fn := entryFn, label := 2, pos := 0, env := e }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 1, env := e }]) false := by
        have hAddr0 : ({ base := some (.v 1), disp := 0 } : Addr).eval e ctx = some cell := by
          simp only [Addr.eval, h1, dispWord]
          exact congrArg some (by simp [cell])
        have hExec0 : Stmt.exec e m ctx (.store .w64 { base := some (.v 1), disp := 0 } (.imm (dynamicHeader 2 3 1 1))) =
            some (e, m1) := by
          simp [Stmt.exec, hAddr0, Arg.eval, hWr, m1]
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [hExec0, Step.toSem]
      have hLoadStep : semStep p (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 1, env := e }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 2, env := e.insert 2 next }]) false := by
        have hAddr16 : ({ base := some (.v 1), disp := 16 } : Addr).eval e ctx = some (cell + 16) := by
          have hd16 : dispWord 16 = 16 := rfl
          simp only [Addr.eval, h1, hd16]
          exact congrArg some (by simp [cell])
        have hLd : loadWord m1 .w64 .zero (cell + 16) = some next := wordAt_load64 hTail1
        have hExec1 : Stmt.exec e m1 ctx (.assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })) =
            some (e.insert 2 next, m1) := by
          simp [Stmt.exec, Rhs.eval, hAddr16, hLd]
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [hExec1, Step.toSem]
      have hBackStep : semStep p (State.mk m1 ctx [{ fn := entryFn, label := 2, pos := 2, env := e.insert 2 next }]) =
          .next (State.mk m1 ctx [{ fn := entryFn, label := 1, pos := 0, env := e1 }]) true := by
        have hArgs : evalArgs (e.insert 2 next) [.v 2] = some [next] := by simp [evalArgs, Arg.eval]
        have hBind1 : bindParams (e.insert 2 next) [1] [next] = some e1 := rfl
        unfold semStep Lir.step
        simp only [hEntry, hBlk2]
        simp [takeEdge, hArgs, hBlk1, hBind1, Step.toSem]
      exact ⟨m2, e2, hFrameAll, hHdrsAll, h0',
        .free hBrFalse (.free hStoreStep (.free hLoadStep (.charge hBackStep hStar2)))⟩

/-- **Plain-RC array-free (`hasArrPrim = false`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `bytesListEntry` in `wrapBytesProgram f`
re-stamps all `List.cons` headers to `dynamicHeader 2 3 1 1` and simulates `Fir.run f.fir`
on `[firByteList nilInfo consInfo bs]` viewed through `f.tys 0`. -/
theorem bytesListEntry_sim_fir {cfg : Recheck.Config} {P : Src.Program} {cert : Cert} {ll : ListLayout}
    {f : Front} (accepted : runFrontUnified cfg P cert ll = .ok f)
    (hnoArr : f.fir.hasArrPrim = false)
    {prog' : Program} {entryFn : FunId}
    (hwrap : wrapBytesProgram f = some (prog', entryFn))
    {rootFn : FunId} {sym : String}
    (hr0 : f.lowered.roots[0]? = some (rootFn, sym))
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    {nilInfo consInfo : Fir.CtorInfo}
    (hNilKey : Fir.CtorInfo.ofKey f.cfg.base.ctors nilInfo.key = some nilInfo)
    (hNilNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) nilInfo.key = false)
    (hNilTag : nilInfo.tag = 0) (hNilArity : nilInfo.arity = 0) (hNilFl : nilInfo.fieldless = true)
    (hConsKey : Fir.CtorInfo.ofKey f.cfg.base.ctors consInfo.key = some consInfo)
    (hConsNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) consInfo.key = false)
    (hConsTag : consInfo.tag = 1) (hConsArity : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    (hConsNobj : consInfo.nobj = 2) (hConsNsc : consInfo.nscalar = 0)
    (hConsShared : consInfo.fieldKinds = List.replicate 2 .shared)
    (hNilNotArr : nilInfo.key ≠ .arr) (hConsNotArr : consInfo.key ≠ .arr)
    {D : Driver} (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    {mem0 : Memory} {base limit : Word} {regionBytes : Nat}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    let entry : Rt.Entry := { fn := rootFn, params := 1, ty := f.tys 0 }
    ∃ clockMap : Nat → Nat,
      Sem.Sim (fun logical out => ViewedArrFirRel f 0 logical (entry.observe (regionBytes / 8) out.1 out.2))
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteList nilInfo consInfo bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1 entry
  obtain ⟨_, _, _, _, _, generated, checked, _, _⟩ := runFrontUnified_spec accepted
  obtain ⟨rootFn', sym', rf, hr0', _, _, hrf, hrfParams, _, _, _, hEntryFunc, _, hRoot', _⟩ :=
    wrapBytesProgram_spec hwrap
  rw [hr0] at hr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hr0'
  obtain ⟨rfl, rfl⟩ := hr0'
  simp only [hnoArr, Bool.false_eq_true, ↓reduceIte] at hEntryFunc
  have hExported : rootFn ∈ f.cfg.base.exports := by
    rw [Cfg.Rc.generate_exports generated, ← loaded_root_shape_unified accepted]
    exact List.mem_map.mpr ⟨(rootFn, sym), List.mem_of_getElem? hr0, rfl⟩
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, hwEq, hlist1, hfields1, hready1, _, _, _⟩ :=
    layList_rc_init hreg hctxLo hready0 hlay
  let bump' := base + UInt64.ofNat (24 * bs.length)
  have hcb0 := hready0.context_before
  have hcf0 := hready0.idle.context_fit
  have hbl0 := hready0.idle.partition.bounds
  have hbAl0 := hready0.bump_aligned
  have hfit63 : base.toNat + 24 * bs.length < 2 ^ 63 := by omega
  have haccCells : ∀ i < bs.length, ∀ j < 24,
      mem1.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
      mem1.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true := by
    intro i hi j hj
    have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have hcj : (base + UInt64.ofNat (24 * i) + UInt64.ofNat j).toNat = base.toNat + 24 * i + j := by
      rw [addr_toNat (by rw [hci]; omega), hci]
    exact hready0.arena_access _ (by rw [hcj]; omega) (by rw [hcj]; omega)
  -- Run `bytesListEntry` from block 0 through stamping loop and tail call to `rootFn`
  let pE := { prog' with main := entryFn }
  have hInitEntry : State.initial pE [w] mem1 D.ctx =
      some (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
    simp [pE, State.initial, enter, hEntryFunc, bytesListEntry, bindParams]
  have hJump0 : semStep pE (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
      .next (State.mk mem1 D.ctx [{ fn := entryFn, label := 1, pos := 0, env := (({} : Env).insert 0 w).insert 1 w }]) false := by
    have hBlk0 : (bytesListEntry sym rootFn).blocks[0]? = some { term := .jump { target := 1, args := [.v 0] } } := rfl
    have hBlk1 : (bytesListEntry sym rootFn).blocks[1]? =
        some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
    have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by simp [evalArgs, Arg.eval]
    unfold semStep Lir.step
    simp only [pE, hEntryFunc, hBlk0]
    simp [takeEdge, hArgs, hBlk1, bindParams, Step.toSem]
  obtain ⟨mem2, e3, hFrameStamp, hHdrs2, h0e3, hStarLoop⟩ :=
    stampList_star (p := pE) hEntryFunc hbAl0 (ctx := D.ctx) (w0 := w) bs w mem1 ((({} : Env).insert 0 w).insert 1 w)
      hfit63 haccCells hlist1
      (by simp only [Std.HashMap.getElem?_insert, show ((1 : VReg) == 0) = false from rfl,
            show ((0 : VReg) == 0) = true from rfl, Bool.false_eq_true, ↓reduceIte])
      (by simp)
  obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
    cases hps : rf.params with
    | nil => simp [hps] at hrfParams
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hps] at hrfParams
  have hBindRoot : bindParams {} ({ rf with conv := .internal } : Func).params [w] =
      some (({} : Env).insert p0 w) := by
    simp [hp0, bindParams]
  have hTail := star_tail1 (p := pE) (fn := entryFn) (lbl := 3)
    (f := bytesListEntry sym rootFn) (gFunc := { rf with conv := .internal })
    (blk := { term := .tail rootFn [.v 0] })
    (g := rootFn) (arg := .v 0) (val := w) (env := e3)
    (calleeEnv := ({} : Env).insert p0 w) (mem := mem2) (ctx := D.ctx)
    hEntryFunc rfl rfl (by simp [Arg.eval, h0e3]) hRoot' hBindRoot
  have hInitRoot : State.initial { prog' with main := rootFn } [w] mem2 D.ctx =
      some { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } := by
    simp [State.initial, enter, hRoot', hBindRoot]
  have hStarFull : Sem.Star (semStep pE)
      { mem := mem1, ctx := D.ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
      (bs.length + 1)
      { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } :=
    .free hJump0 (hStarLoop.trans hTail)
  have hEntryToRootSim := sim_of_star_to_initial hInitEntry hInitRoot hStarFull
  -- Build `HeapState` over `listHeap nilInfo consInfo bs`
  let H := (listHeap nilInfo consInfo bs).1
  let v := (listHeap nilInfo consInfo bs).2
  obtain ⟨hHsz, hvForm, hHcell, hHeapOk, hDenV, hEdge⟩ := listHeap_spec nilInfo consInfo hConsArity bs
  let addresses : AddressMap := fun l => if l < bs.length then some (base + UInt64.ofNat (24 * l)) else none
  let slots : List Slot := (List.range bs.length).map fun i => ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩
  let ext : Nat → Nat := if (f.own.borrows.getD rootFn []).headD false
    then fun l => Own.Rc.refsIn l [v] else fun _ => 0
  obtain ⟨hHoldEq, hBrwT, hBrwF⟩ := single_arg_ownership (f.own.borrows.getD rootFn []) v
  have hList2 : ListAt mem2 w (bs.map byteWord) (revCells base bs.length) := by
    refine hFrameStamp.listAt hlist1 fun c hc x hx1 hx2 ⟨j, hj, lo, hi⟩ => ?_
    obtain ⟨i, hi', rfl⟩ := revCells_mem hc
    have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    omega
  have hFrameArena : MemFrame mem1 mem2 (fun x => base.toNat ≤ x ∧ x < bump'.toNat) :=
    hFrameStamp.mono fun x ⟨i, hi, lo, hi2⟩ => ⟨by omega, by change x < (base + UInt64.ofNat (24 * bs.length)).toNat; rw [hbumpNat]; omega⟩
  have hBumpWord2 : WordAt mem2 (bumpAddress D.ctx) bump' := by
    have h24 : (bumpAddress D.ctx).toNat = D.ctx.toNat - 40 := by
      rw [bumpAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.bump_word (by rw [h24]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hLimWord2 : WordAt mem2 (limitAddress D.ctx) limit := by
    have h32 : (limitAddress D.ctx).toNat = D.ctx.toNat - 32 := by
      rw [limitAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.limit_word (by rw [h32]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hFreeHeads2 : ∀ cls, 1 ≤ cls → cls ≤ maxClass →
      WordAt mem2 (freeHeadAddress D.ctx (UInt64.ofNat cls)) 0 := by
    intro cls hc1 hc2
    have hhn := Gen.freeHead_toNat hcf0 hc2
    exact hFrameArena.wordAt (hready1.idle.free_heads cls hc1 hc2) (by omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0 hc2; omega
  have hConsLayout : Gen.layoutOf consInfo = ⟨2, 0, 1⟩ := by
    simp [Gen.layoutOf, hConsNobj, hConsNsc, hConsTag]
  have hConsClass : Gen.classOf consInfo = 3 := by
    simp [Gen.classOf, hConsLayout]; rfl
  have hConsBytes : Gen.cellBytesOf consInfo = 24 := by
    simp [Gen.cellBytesOf, hConsClass]; rfl
  have hvForm' : v = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hvForm
  have hRefsV : ∀ l, Own.Rc.refsIn l [v] = if 0 < bs.length ∧ l = bs.length - 1 then 1 else 0 := by
    intro l
    rw [hvForm']
    cases hbl : bs.length with
    | zero => simp [Own.Rc.refsIn]
    | succ k =>
      by_cases hlk : l = k
      · subst hlk; simp [Own.Rc.refsIn]
      · have hne : Own.RVal.loc k ≠ .loc l := fun h => hlk (Own.RVal.loc.inj h).symm
        simp [Own.Rc.refsIn, hlk, hne]
  have hBal : Own.Rc.Balance H ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) := by
    intro l
    have hh := congrFun hHoldEq l
    simp only [Own.Rc.holdRoots] at hh
    rw [hh, hEdge l, hRefsV l, Own.Rc.dynCount, hHcell l]
    by_cases hlt : l < bs.length
    · simp only [hlt, ↓reduceDIte]
      by_cases hlast : l = bs.length - 1
      · subst hlast; split <;> simp_all <;> omega
      · split <;> simp_all <;> omega
    · simp only [hlt, ↓reduceDIte]
      split <;> simp_all <;> omega
  have hFields2 : ∀ i (hi : i < bs.length),
      let c := base + UInt64.ofNat (24 * i)
      WordAt mem2 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
      WordAt mem2 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1))) := by
    intro i hi
    obtain ⟨hH1, hT1⟩ := hfields1 i hi
    have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have h8i : (base + UInt64.ofNat (24 * i) + 8).toNat = base.toNat + 24 * i + 8 :=
      (addr_toNat (i := 8) (by rw [hcn]; omega)).trans (by rw [hcn])
    have h16i : (base + UInt64.ofNat (24 * i) + 16).toNat = base.toNat + 24 * i + 16 :=
      (addr_toNat (i := 16) (by rw [hcn]; omega)).trans (by rw [hcn])
    refine ⟨hFrameStamp.wordAt hH1 (by rw [h8i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h8i] at h1 h2; omega,
      hFrameStamp.wordAt hT1 (by rw [h16i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h16i] at h1 h2; omega⟩
  have hLive : Gen.HeapLive H addresses mem2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro l refs mode body hc
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, base + UInt64.ofNat (24 * l), by simp [addresses, hlt], ?_⟩
        have hcn : (base + UInt64.ofNat (24 * l)).toNat = base.toNat + 24 * l := addr_toNat (by omega)
        have hreads := Gen.dynamicHeader_reads (by decide) (by decide) (by decide) (hHdrs2 l hlt)
        obtain ⟨hHeadW, hTailW⟩ := hFields2 l hlt
        refine
          { positive := Nat.zero_lt_one
            bounded := by unfold maxCount; omega
            layout := by rw [hConsLayout]; rfl
            arity := by simp [hConsNobj, hConsNsc]
            shared := by rw [hConsNobj]; exact hConsShared
            nonzero := by
              intro h0
              have := congrArg UInt64.toNat h0
              simp only [UInt64.toNat_zero] at this
              unfold maxClass at hcb0
              omega
            aligned := by rw [hcn]; omega
            fit := by rw [hConsBytes, hcn]; omega
            readable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.readable]; exact (haccCells l hlt j hj).1
            writable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.writable]; exact (haccCells l hlt j hj).2
            header := by rw [hConsNobj, hConsClass, hConsTag]; exact hreads.1
            count := by simpa using hreads.2
            fields := fun j val hj => by
              match j with
              | 0 =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                have hblt : (bs[bs.length - 1 - l]'(by omega)).toNat < Rt.natLimit := by
                  have := (bs[bs.length - 1 - l]'(by omega)).toNat_lt; unfold Rt.natLimit; omega
                refine ⟨byteWord (bs[bs.length - 1 - l]'(by omega)), ?_, by simpa using hHeadW⟩
                simp [Gen.fieldWord, hConsNobj, valueWord, Rt.natWord, hblt, byteWord]
              | 1 =>
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                refine ⟨if l = 0 then nilWord else base + UInt64.ofNat (24 * (l - 1)), ?_, by simpa using hTailW⟩
                by_cases hl0 : l = 0
                · subst hl0
                  simp [Gen.fieldWord, hConsNobj, valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord]
                · simp [Gen.fieldWord, hConsNobj, valueWord, addresses, hl0, show l - 1 < bs.length by omega]
              | _ + 2 => simp at hj }
      · cases hc
    · intro l refs body child hc hmem
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, _, rfl⟩ := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · split at h2
          · cases h2
          · rename_i hl0
            cases h2
            have hprev := hHcell (l - 1)
            simp only [show l - 1 < bs.length by omega, ↓reduceDIte] at hprev
            exact ⟨1, _, hprev⟩
      · cases hc
    · intro l1 l2 _ _ b1 b2 a1 a2 hc1 hc2 ha1 ha2 hne
      rw [hHcell l1] at hc1; rw [hHcell l2] at hc2
      split at hc1
      · rename_i h1
        split at hc2
        · rename_i h2
          simp only [Option.some.injEq, Own.Cell.live.injEq] at hc1 hc2
          obtain ⟨_, _, rfl⟩ := hc1; obtain ⟨_, _, rfl⟩ := hc2
          simp only [addresses, h1, h2, ↓reduceIte, Option.some.injEq] at ha1 ha2
          subst ha1; subst ha2
          have h1n : (base + UInt64.ofNat (24 * l1)).toNat = base.toNat + 24 * l1 := addr_toNat (by omega)
          have h2n : (base + UInt64.ofNat (24 * l2)).toNat = base.toNat + 24 * l2 := addr_toNat (by omega)
          rw [hConsBytes, h1n, h2n]
          omega
        · cases hc2
      · cases hc1
  have hSlotMem : ∀ s, s ∈ slots ↔ ∃ i < bs.length, s = ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩ := by
    intro s; simp [slots, eq_comm]
  have hbn : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
  have hcw3 : classWords 3 = 3 := rfl
  have hReady2 : Gen.AllocatorReady maxClass H addresses mem2
      (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]))
      D.ctx base bump' limit slots (fun _ => []) := by
    refine
      { idle :=
          { balance := hBal
            live := hLive
            partition :=
              { bounds := ⟨by rw [hbn]; omega, hbumpLe, hbl0.2.2⟩
                valid := fun s hs => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  dsimp only
                  refine ⟨by omega, by unfold maxClass; omega, by rw [hci]; omega,
                    by rw [hci]; omega, by rw [hci, hcw3, hbn]; omega, by rw [hcw3]; omega, by rw [hcw3]; omega⟩
                bounded := fun s hs => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; dsimp only; unfold maxClass; omega
                disjoint := fun i j si sj hi hj hij => by
                  simp only [slots, List.getElem?_map, Option.map_eq_some_iff] at hi hj
                  obtain ⟨a, ha, rfl⟩ := hi
                  obtain ⟨b, hb, rfl⟩ := hj
                  have hlti : i < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at ha; cases ha
                  have hltj : j < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
                  rw [List.getElem?_range hlti] at ha; cases ha
                  rw [List.getElem?_range hltj] at hb; cases hb
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  have hcj : (base + UInt64.ofNat (24 * j)).toNat = base.toNat + 24 * j := addr_toNat (by omega)
                  dsimp only
                  rw [hci, hcj, hcw3]; omega
                accounted := fun n h1 h2 => by
                  let i := (n - base.toNat) / 24
                  have hi : i < bs.length := by rw [hbn] at h2; omega
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  refine ⟨⟨base + UInt64.ofNat (24 * i), 3, .live i⟩, (hSlotMem _).mpr ⟨i, hi, rfl⟩,
                    by dsimp only; rw [hci]; omega, by dsimp only; rw [hci, hcw3]; omega⟩
                live := fun s hs l hk => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  cases hk
                  have hcl := hHcell l
                  simp only [hi, ↓reduceDIte] at hcl
                  exact ⟨1, _, hcl, by simp [addresses, hi], by dsimp only; exact hConsClass.symm⟩
                placed := fun l refs body hc => by
                  rw [hHcell l] at hc
                  split at hc
                  · rename_i hlt
                    exact ⟨⟨base + UInt64.ofNat (24 * l), 3, .live l⟩, (hSlotMem _).mpr ⟨l, hlt, rfl⟩, rfl⟩
                  · cases hc
                pending := fun s hs _ _ _ hk => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; cases hk }
            cursors := trivial
            cursor_distinct := List.nodup_nil
            cursor_nonzero := by intro _ h; cases h
            cursor_layout := by intro _ h; cases h
            cursor_access := by intro _ h; cases h
            cursor_class := by intro _ h; cases h
            cursor_scan := by intro _ h; cases h
            cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
            pending_exact := fun s hs _ _ _ => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
            free_exact := fun s hs => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · intro h; cases h
            free_distinct := fun _ => List.nodup_nil
            free_placed := by intro _ _ h; cases h
            free_chains := fun _ => trivial
            free_heads := hFreeHeads2
            head_writable := fun cls hc1 hc2 j hj => by
              rw [hFrameArena.writable]; exact hready1.idle.head_writable cls hc1 hc2 j hj
            head_fit := hready1.idle.head_fit
            context_fit := hcf0
            head_disjoint := fun c hc1 hc2 s hs => by
              obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
              have hhn := Gen.freeHead_toNat hcf0 hc2
              have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
              dsimp only
              left; unfold maxClass at hc2 hcb0; omega }
        context_lower := hready0.context_lower
        context_before := hcb0
        bump_aligned := hbumpAl
        bump_word := hBumpWord2
        limit_word := hLimWord2
        bump_writable := fun j hj => by rw [hFrameArena.writable]; exact hready1.bump_writable j hj
        arena_access := fun a ha1 ha2 => by
          rw [hFrameArena.readable, hFrameArena.writable]
          exact hready0.arena_access a ha1 ha2 }
  have hBrw : ∀ u ∈ Own.Plain.selectBorrowedVals (f.own.borrows.getD rootFn []) [v],
      Own.Plain.ReachableFrom H ext u := by
    intro u hu
    cases hhd : (f.own.borrows.getD rootFn []).headD false with
    | true =>
      rw [(hBrwT hhd).2.1] at hu
      simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']
      split
      · exact .imm (by simp [Own.Plain.ImmVal])
      · rename_i hne0
        exact .root (by
          show 0 < (if (f.own.borrows.getD rootFn []).headD false = true
            then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1)
          rw [hhd]; simp only [↓reduceIte, hRefsV (bs.length - 1)]
          have : 0 < bs.length := by omega
          simp [this])
    | false => rw [(hBrwF hhd).2.1] at hu; cases hu
  have hNilOfKey : ∀ info, Fir.CtorInfo.ofKey f.fir.ctors nilInfo.key = some info → info.arity = 0 := by
    intro info hofKey
    rw [← Cfg.Rc.generate_ctors generated] at hofKey
    have hEqInfo : info = nilInfo := Option.some.inj (hofKey.symm.trans hNilKey)
    subst hEqInfo; exact hNilArity
  have hUniqV : (f.own.borrows.getD rootFn []).headD false = false →
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) v := by
    intro hhd
    rw [hvForm']
    split
    · intro _ info hofKey
      exact hNilOfKey info hofKey
    · rename_i hne0
      have hlt : bs.length - 1 < bs.length := by omega
      have hcl := hHcell (bs.length - 1)
      simp only [hlt, ↓reduceDIte] at hcl
      refine ⟨_, hcl, ?_, ?_, ?_⟩
      · show (if (f.own.borrows.getD rootFn []).headD false = true
          then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1) = 0
        rw [hhd]; rfl
      · rw [hEdge (bs.length - 1)]; simp [show ¬ (bs.length - 1 + 1 < bs.length) by omega]
      · have hownV := (hBrwF hhd).1
        rw [hvForm'] at hownV
        simp only [hne0, ↓reduceIte] at hownV
        rw [hownV]; simp [Own.Rc.refsIn]
  have hUniq : ∀ u ∈ Own.Plain.selectUniqueVals (f.own.borrows.getD rootFn [])
      (f.own.uniqs.getD rootFn ([], false)).1 [v],
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v]) u := by
    intro u hu
    cases hhd : (f.own.borrows.getD rootFn []).headD false with
    | true => rw [(hBrwT hhd).2.2] at hu; cases hu
    | false =>
      have hueq : u = v := (hBrwF hhd).2.2 _ u hu
      subst hueq
      exact hUniqV hhd
  have hRepV : valueWord addresses v = some w := by
    rw [hvForm', hwEq]
    split
    · simp only [valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord, beq_self_eq_true]
      rfl
    · rename_i hne0
      have hlt : bs.length - 1 < bs.length := by omega
      simp only [valueWord, addresses, hlt, ↓reduceIte]
  have hExportedFir : rootFn ∈ f.fir.exports := Cfg.Rc.generate_exports generated ▸ hExported
  have hNilNe : nilInfo ≠ Fir.arrInfo 0 := fun h => hNilNotArr (by rw [h]; rfl)
  have hConsNe : consInfo ≠ Fir.arrInfo 2 := fun h => hConsNotArr (by rw [h]; rfl)
  obtain ⟨original, harrPub, _⟩ := runFrontUnified_original accepted
  obtain ⟨_, pairs, _, admission, _⟩ := ArrCodeAdmission.of_public harrPub
  have hNilCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) nilInfo :=
    ⟨hNilKey, hNilNotNat, by rw [hNilTag]; decide⟩
  have hConsCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) consInfo :=
    ⟨hConsKey, hConsNotNat, by rw [hConsTag]; decide⟩
  have hArrCtorOk : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
    intro l refs mode body hc
    rw [hHcell l] at hc
    split at hc
    · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      refine ⟨.inl ⟨hConsCtorOk, hConsFl⟩, fun u hu => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · trivial
      · split
        · exact .inl ⟨hNilCtorOk, hNilFl⟩
        · trivial
    · cases hc
  have hNoArr : ∀ l rc m b, H.cell? l = some (.live rc m b) → b.ctor.key ≠ .arr := by
    intro l rc m b hc
    rw [hHcell l] at hc
    split at hc
    · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact hConsNotArr
    · cases hc
  have hArrHeap : ArrHeapState f.cfg pairs H addresses mem2 ext
      (Own.Plain.selectOwnedVals (f.own.borrows.getD rootFn []) [v])
      D.ctx base bump' limit regionBytes slots (fun _ => []) :=
    ⟨hReady2.toUnified hNoArr, hHeapOk, hArrCtorOk, hextent⟩
  have hNilBox : RawW.AllBoxed (arrRepModel H addresses mem2) (.ctor0 nilInfo) :=
    .ctor (c := nilInfo.key) (fs := []) (by simp [arrRepModel, hNilNe])
      (by simp [arrRepModel, hNilNe]) (by simp)
  have hcellAt : ∀ l (hl : l < bs.length), H.cell? l = some (.live 1 .dyn ⟨consInfo,
      [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
       if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩) := by
    intro l hl; rw [hHcell l]; simp only [hl, ↓reduceDIte]
  have hLocBox : ∀ l, l < bs.length → RawW.AllBoxed (arrRepModel H addresses mem2) (.loc l) := by
    intro l
    induction l with
    | zero =>
      intro hl
      refine .ctor (c := consInfo.key)
        (fs := [.lit (.nat (bs[bs.length - 1 - 0]'(by omega)).toNat),
          if 0 = 0 then .ctor0 nilInfo else .loc (0 - 1)]) ?_ ?_ ?_
      · simp only [arrRepModel]; rw [hcellAt 0 hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · simp only [arrRepModel]; rw [hcellAt 0 hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · intro x hx
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom rfl rfl
        · exact hNilBox
    | succ k ih =>
      intro hl
      refine .ctor (c := consInfo.key)
        (fs := [.lit (.nat (bs[bs.length - 1 - (k + 1)]'(by omega)).toNat),
          if k + 1 = 0 then .ctor0 nilInfo else .loc (k + 1 - 1)]) ?_ ?_ ?_
      · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · intro x hx
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom rfl rfl
        · exact ih (by omega)
  have hAllBox : ∀ u ∈ [v], RawW.AllBoxed (arrRepModel H addresses mem2) u := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    rw [hvForm']; split
    · exact hNilBox
    · exact hLocBox _ (by omega)
  have hArrValOk : ∀ u ∈ [v], ArrValueCtorOk (arrTablesOf f.cfg pairs) u := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    rw [hvForm']; split
    · exact .inl ⟨hNilCtorOk, hNilFl⟩
    · trivial
  have hEntrySim := runFrontUnified_sim_export accepted harrPub hExportedFir <|
    arr_public_entry_eval_sim admission harrPub hExportedFir sourceLookup
    (.cons hDenV .nil) hBal hBrw hUniq (.cons hRepV .nil) hArrValOk hAllBox
    (by simp [hparam1]) hArrHeap
  have hProgSim := eval_transfer_sim (wrapBytesProgram_eval_transfer hwrap rootFn · [w] mem2 D.ctx) hEntrySim
  have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hEntryToRootSim
  exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => by
    obtain ⟨ret, rfl⟩ := hret
    exact arrReturned_view ret entry rfl⟩

end IxCC.Rt.Rc.Proof
