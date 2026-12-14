import IxCC.Cfg.Rc.Proof.Array.CellsInstrRawDst
import IxCC.Cfg.Rc.Proof.Array.CellsLit

/-! # A `Nat` primitive on literals (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.instrRaw` does not run `x := op as` when every operand is a natural literal and the
meaning is a natural `m` (`Rt.NatCells.litFold`). The model binds `Own.Plain.placeNat H m`. Into a
tagged `x` the lowering places `m` itself (`Rt.NatCells.foldCells`): the immediate below `2^63`,
from `2^63` on a fresh counted leaf cell of the canonical limbs of `m` and one reference, owned by
`x` (`countedLit_spec`, the model's fresh location). Into a raw `x` of width `w` it assigns the
raw word (`Rt.NatCells.foldRaw`); the result bound of the raw destination excludes its
`natOverflow` arm. Neither takes a slow edge. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes maxClass)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The model -/

theorem evalArgs_litNats {ρ : Own.Env} : ∀ {as : List Fir.Arg} {ns : List Nat},
    Rt.NatCells.litNats as = some ns →
    Own.evalArgs ρ as = some (ns.map fun n => .lit (.nat n))
  | [], ns, h => by
    simp only [Rt.NatCells.litNats, Option.some.injEq] at h
    subst h
    rfl
  | .lit (.nat n) :: as, ns, h => by
    cases hl : Rt.NatCells.litNats as with
    | none => simp [Rt.NatCells.litNats, hl] at h
    | some ms =>
      simp only [Rt.NatCells.litNats, hl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [Own.evalArgs, Own.evalArg, evalArgs_litNats hl]
  | .lit (.str _) :: _, _, h => by simp [Rt.NatCells.litNats] at h
  | .var _ :: _, _, h => by simp [Rt.NatCells.litNats] at h
  | .erased :: _, _, h => by simp [Rt.NatCells.litNats] at h

theorem natArgsIn_lits {H : Own.Heap true} : ∀ ns : List Nat,
    Own.Plain.natArgsIn H (ns.map fun n => .lit (.nat n)) = some ns
  | [] => rfl
  | n :: ns => by simp [Own.Plain.natArgsIn, Own.RVal.natIn, natArgsIn_lits ns]

theorem isNatPrim_of_litFold {op : Lam.Prim} {as : List Fir.Arg} {m : Nat}
    (h : Rt.NatCells.litFold op as = some m) : Rt.NatCells.isNatPrim op = true := by
  cases hp : Rt.NatCells.isNatPrim op
  · simp [Rt.NatCells.litFold, hp] at h
  · rfl

theorem litFold_sem {op : Lam.Prim} {as : List Fir.Arg} {m : Nat}
    (h : Rt.NatCells.litFold op as = some m) :
    ∃ ns, Rt.NatCells.litNats as = some ns ∧ op.sem ns = some (.nat m) := by
  have hop := isNatPrim_of_litFold h
  simp only [Rt.NatCells.litFold, hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i ns hl
    split at h
    · cases h
    · split at h
      · rename_i m' hs
        cases h
        exact ⟨ns, hl, hs⟩
      · cases h

/-- **The model's binding of a folded primitive**: the placement of the folded natural. -/
theorem evalRhs_litFold {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {op : Lam.Prim}
    {as : List Fir.Arg} {v : Own.RVal} {m : Nat} (hcmp : compareOf op = none)
    (hfold : Rt.NatCells.litFold op as = some m)
    (h : Own.Plain.evalRhs T ρ H (.prim op as) = .ok (v, H')) :
    Own.Plain.placeNat H m = (v, H') ∧
      ∃ vs, Own.evalArgs ρ as = some vs ∧ Own.Plain.evalPrim T H op vs = .ok (v, H') := by
  have hop := isNatPrim_of_litFold hfold
  obtain ⟨ns, hl, hs⟩ := litFold_sem hfold
  obtain ⟨vs, ns', res, hvs, hns, -, hep⟩ := evalRhs_natPrim_args hop h
  have hv := evalArgs_litNats (ρ := ρ) hl
  rw [hv, Option.some.injEq] at hvs
  subst hvs
  rw [natArgsIn_lits, Option.some.injEq] at hns
  subst hns
  exact ⟨evalPrim_nat hep (natArgsIn_lits ns) hs (scalarImm_of_compareOf_none hop hcmp), _, hv,
    hep⟩

/-! ## The runs of the lowering -/

theorem foldCells_small {alloc? : Option Nat} {x : VReg} {m : Nat} {w : Word}
    (hw : natWord m = some w) {st st' : St} {b : Bool}
    (h : (Rt.NatCells.foldCells alloc? x m).run st = .ok (b, st')) :
    st' = { st with acc := .assign x (.arg (.imm w)) :: st.acc } := by
  simp only [Rt.NatCells.foldCells, hw] at h
  obtain ⟨_, s1, h1, h2⟩ := run_bind h
  rw [assign_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  exact h2.2.symm

theorem foldCells_big {alloc : Nat} {x : VReg} {m : Nat} (hw : natWord m = none) {st st' : St}
    {b : Bool} (h : (Rt.NatCells.foldCells (some alloc) x m).run st = .ok (b, st')) :
    st' = { st with acc := (Rt.NatCells.countedLitStmts alloc x m).reverse ++ st.acc } := by
  simp only [Rt.NatCells.foldCells, hw] at h
  obtain ⟨_, s1, h1, h2⟩ := run_bind h
  rw [forM_emit_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, rfl⟩ := h1
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  exact h2.2.symm

theorem foldRaw_ok {w : Src.Width} {x : VReg} {m : Nat} {st st' : St}
    (h : (Rt.NatCells.foldRaw w x m).run st = .ok (true, st')) :
    m < w.size ∧ st' = { st with acc := .assign x (.arg (.imm (UInt64.ofNat m))) :: st.acc } := by
  unfold Rt.NatCells.foldRaw at h
  split at h
  · rename_i hm
    obtain ⟨_, s1, h1, h2⟩ := run_bind h
    rw [assign_run] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
    exact ⟨hm, h2.2.symm⟩
  · obtain ⟨_, s1, -, h2⟩ := run_bind h
    simp [StateT.run, pure, StateT.pure, Except.pure] at h2

/-- One assignment in the open block. -/
theorem assign_open_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C) {st : St} {x : VReg} {w : Word}
    (hC : Ext C { st with acc := .assign x (.arg (.imm w)) :: st.acc }) (ho : Open st)
    (mem : Memory) (ρl : Lir.Env) (rest : List Lir.Frame) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
      (Lir.atState mem ctx fn (off + st.cur) (st.acc.length + 1) (ρl.insert x w) rest) := by
  obtain ⟨lb, post, hlb, -, hbody⟩ := holds_open hH [.assign x (.arg (.imm w))] st.fresh hC ho
  have h := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest) (ρ := ρl)
    (ss := [.assign x (.arg (.imm w))]) (pre := st.acc.reverse) (post := post) hF hlb hbody
    (by simp [Lir.Stmt.isCall]) (ρ' := ρl.insert x w) (mem' := mem) rfl
  simpa using h

/-! ## A counted leaf cell of a natural's canonical limbs -/

/-- **A fresh counted leaf cell of `n`** (`Rt.NatCells.countedLitStmts t.alloc x n` emitted in the
open block, `n` from `2^63` on): from a `SlowHeap` state the statements reach their end with the
address `u` of a fresh `.packed .w64` cell of the canonical limbs of `n` and one reference in `x`,
which is the model's placement of `n` (`Own.Plain.placeNat`: a fresh location holding
`Own.natBody n`, owned by `x`, one more external reference), with every live cell's address and
array kind and every static cell kept; or, when the allocator has no room or the limb count is
past every capacity, the run reaches the heap stop. This is `leafCounted_spec` for any number of
limbs. -/
theorem countedLit_spec {lp : Lir.Program} {t : Ops.Fns} (hf : FnsOk lp t (.packed .w64))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    {f : Fir.FunId} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
    {C : List PBlock} {st : St} {x : VReg} {n : Nat} {ctx : Word} {ρl : Lir.Env}
    {rest : List Lir.Frame} {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word} {S : StaticSet}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    (hC : Ext C { st with acc := (Rt.NatCells.countedLitStmts t.alloc x n).reverse ++ st.acc })
    (ho : Open st) (hn : 2 ^ 63 ≤ n)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S) :
    (∃ c u mem' bump' slots' lists',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st.cur)
          ((Rt.NatCells.countedLitStmts t.alloc x n).reverse ++ st.acc).length
          (ρl.insert x u) rest) ∧
      SlowStep ok H addresses mem S (H.alloc .rc (Own.natBody n)).2
        (placeAddr addresses H.size u) mem' (fun k => ext k + Own.Rc.refsIn k [.loc H.size])
        ctx base bump' limit regionBytes slots' lists' S) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  obtain ⟨lb, post, hlb, -, hbody⟩ :=
    holds_open hH (Rt.NatCells.countedLitStmts t.alloc x n) st.fresh hC ho
  have ready := inv.ready
  have halloc : ArrayAllocator mem ctx base bump limit lists := ready.toArrayAllocator
  by_cases hlen : (Rt.NatCells.limbImms n n).length < 2 ^ 64
  · have hls := limbImms_self n
    have hlenL : (litLimbs n).length < 2 ^ 64 := by
      rw [hls, List.length_map] at hlen; exact hlen
    have hss : Rt.NatCells.countedLitStmts t.alloc x n =
        .call [x] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)] ::
          (limbStores x ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))]) := by
      simp only [Rt.NatCells.countedLitStmts, hlen, ↓reduceIte]
      rw [hls]
      simp [Rt.NatCells.leafCountedStmts, limbStores]
    rw [hss] at hbody ⊢
    obtain ⟨hpos, hst⟩ := body_at (i := st.acc.length) (pre := st.acc.reverse)
      (s := .call [x] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)])
      (post := (limbStores x ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))]) ++ post)
      (by rw [hbody]; simp) (by simp)
    have hargs : Lir.evalArgs ρl [.imm (UInt64.ofNat (litLimbs n).length)] =
        some [UInt64.ofNat (litLimbs n).length] := rfl
    have hbind : Lir.bindParams {} (Ops.alloc t (.packed .w64)).params
        [UInt64.ofNat (litLimbs n).length] = some (allocEnv (litLimbs n).length) := rfl
    by_cases hroom : (litLimbs n).length ≤ (ElemKind.packed .w64).maxCap ∧
        AllocRoom bump limit lists (.packed .w64) (litLimbs n).length
    · obtain ⟨u, mem1, bump1, lists1, hret, hd⟩ :=
        alloc_returns hf.alloc hf.classFor hf.classWords halloc hroom.1 hroom.2
      obtain ⟨hlo, hhi, hcapc⟩ := allocClass_spec (.packed .w64) hroom.1
      have hs0 := hd.cell.shell
      have hρc : (ρl.insert x u)[x]? = some u := Lir.env_insert_self _ _ _
      obtain ⟨m2, hx2, hs2, he2, hfr2⟩ := limbStores_exec hρc ctx (litLimbs n) [] mem1 hs0
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simpa using hcapc)
      have hx2' : Lir.execList (ρl.insert x u) mem1 ctx
          (limbStores x ((litLimbs n).map .imm) 0) = some (ρl.insert x u, m2) := hx2
      have he2' : Elems m2 u (.packed .w64) (litLimbs n) := by simpa using he2
      have hfit := hs2.fit
      have h24 := hs2.classBytes_ge_24
      have h8 := hs2.off8
      have hm2 : Lir.Addr.eval (ρl.insert x u) ctx
          { base := some (.v x), disp := (Rt.Rc.Array.arraySizeOffset : Int) } =
          some (u + UInt64.ofNat 8) := by
        simp [Lir.Addr.eval, dispWord_sizeOffset]
      have hwr3 : m2.write? .w64 (u + UInt64.ofNat 8) (UInt64.ofNat (litLimbs n).length) =
          .ok (m2.write .w64 (u + UInt64.ofNat 8) (UInt64.ofNat (litLimbs n).length)) :=
        hs2.write_ok (off := 8) (w := .w64) (by simp [X86.Width.bytes]; omega) _
      let m3 := m2.write .w64 (u + 8) (UInt64.ofNat (litLimbs n).length)
      have hcell3 : ArrCell m3 u 1 (allocClass (.packed .w64) (litLimbs n).length)
          ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (litLimbs n).length))
          (.packed .w64) (litLimbs n) :=
        arrCell_of_sizeStore hs2 he2' hcapc (elemsFit_w64 _)
      have hleaf : BigNat.NatLeafCell m3 u 1 (allocClass (.packed .w64) (litLimbs n).length)
          ((ElemKind.packed .w64).capOfClass (allocClass (.packed .w64) (litLimbs n).length))
          (litLimbs n) n :=
        ⟨hcell3, litLimbs_wf n, litLimbs_val n, by unfold Own.natCellMin; omega⟩
      have hexec : Lir.execList (ρl.insert x u) mem1 ctx
          (limbStores x ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))]) =
          some (ρl.insert x u, m3) := by
        rw [execList_append, hx2']
        simp only [Option.bind_some]
        simp only [Lir.execList, Lir.Stmt.exec, hm2, Lir.Arg.eval, Option.bind_eq_bind,
          Option.bind_some, hwr3]
        rfl
      have hnc : ∀ s ∈ limbStores x ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))],
          s.isCall = false := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact limbStores_noCall _ _ _ s hs
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl
          rfl
      have hstarTail := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
        (pre := st.acc.reverse ++ [.call [x] t.alloc
          [.imm (UInt64.ofNat (litLimbs n).length)]]) (post := post) hF hlb
        (by rw [hbody]; simp) hnc hexec
      have hp1 : (st.acc.reverse ++ [Lir.Stmt.call [x] t.alloc
          [.imm (UInt64.ofNat (litLimbs n).length)]]).length = st.acc.length + 1 := by simp
      rw [hp1] at hstarTail
      have hstar := star_call1 hF hlb hpos hst hargs hf.alloc hbind hret hstarTail
      have hposEq : st.acc.length + 1 + (limbStores x ((litLimbs n).map .imm) 0 ++
            [Lir.Stmt.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))]).length =
          ((Lir.Stmt.call [x] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)] ::
            (limbStores x ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v x), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length))])).reverse ++ st.acc).length := by
        simp only [List.length_append, List.length_reverse, List.length_cons]
        omega
      rw [hposEq] at hstar
      have hfr3 : MemFrame m2 m3 (CellBytes u (allocClass (.packed .w64) (litLimbs n).length)) :=
        (MemFrame.write m2 .w64 (u + 8) (UInt64.ofNat (litLimbs n).length)
          (by rw [h8]; simp [X86.Width.bytes]; omega)).mono fun y hy => by
            unfold Span at hy; rw [h8] at hy; simp [X86.Width.bytes] at hy; unfold CellBytes
            omega
      have hfr13 : MemFrame mem1 m3
          (CellBytes u (allocClass (.packed .w64) (litLimbs n).length)) := hfr2.trans hfr3
      have hfr : MemFrame mem m3 (fun y => AllocBytes ctx lists y ∨
          CellBytes u (allocClass (.packed .w64) (litLimbs n).length) y) :=
        hd.frame.trans (hfr13.mono fun y hy => .inr hy)
      have halloc3 : ArrayAllocator m3 ctx base bump1 limit lists1 :=
        hd.alloc.frame hfr13 fun y hy => hd.allocated.not_allocBytes hd.alloc y hy.1 hy.2
      have hbal0 : Own.Rc.Balance H ext (Own.natBody n).fields := fun k => by
        simpa [Own.natBody, Own.Rc.refsIn] using inv.balance k
      have hbal1 := Own.Rc.balance_alloc hbal0
      obtain ⟨slots1, hkept, hready1⟩ := ready.install_fresh_cell_kept inv.ordered hd.step
        (by unfold minArrayClass at hlo; omega) hhi halloc3 (.nat _ rfl _ _ hleaf rfl) hfr
        (fun child hmem => by simp [Own.natBody] at hmem) (fun k => hbal1 k)
      have hk2 : ArrKindsPreserved H (H.alloc .rc (Own.natBody n)).2 addresses
          (placeAddr addresses H.size u) mem m3 :=
        ready.allocStep_arrKindsPreserved hd.step hfr fun l' r m b' hl hc' =>
          ⟨r, m, b', by rwa [(Own.Proof.Ext.alloc .rc H _).2 l' hl] at hc'⟩
      have hpc := placeNat_cells (placeNat_big H hn)
      refine .inl ⟨_, u, m3, bump1, slots1, lists1, hstar, ?_⟩
      exact
        { inv :=
            { ready := hready1
              ordered := Own.Rc.heapOk_alloc inv.ordered ⟨rfl, Nat.zero_lt_one, fun k hk => by
                simp [Own.natBody] at hk⟩
              balance := balance_of_ready hready1
              bodies := fun ℓ rc m b hc => by
                by_cases hl : ℓ < H.size
                · rw [hpc.2.1 ℓ hl] at hc
                  exact inv.bodies ℓ rc m b hc
                · rw [hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)]
                  exact hnat _
              extent := inv.extent
              statics := StaticNatCells.of_alloc ready.idle halloc inv.statics inv.home hd.step hfr
              home := inv.home.mono hkept
              packed := inv.packed.transfer inv.ready hk2 fun ℓ rc m b hc harr => by
                by_cases hl : ℓ < H.size
                · rw [hpc.2.1 ℓ hl] at hc
                  exact ⟨rc, m, hc⟩
                · have hb := hpc.2.2 ℓ rc m b hc (Nat.le_of_not_lt hl)
                  subst hb
                  simp [Own.natBody, Own.natInfo, Fir.arrInfo] at harr }
          addrs := fun k rc m b hk => by
            have hlt := Own.Proof.cell?_some hk
            simp [placeAddr, Nat.ne_of_lt hlt]
          kinds := hk2
          statics := fun _ _ h => h }
    · right
      have hno : (ElemKind.packed .w64).maxCap < (litLimbs n).length ∨
          ((litLimbs n).length ≤ (ElemKind.packed .w64).maxCap ∧
            lists (allocClass (.packed .w64) (litLimbs n).length) = [] ∧
            limit.toNat < bump.toNat +
              classBytes (allocClass (.packed .w64) (litLimbs n).length)) := by
        by_cases hcap : (litLimbs n).length ≤ (ElemKind.packed .w64).maxCap
        · refine .inr ⟨hcap, ?_, ?_⟩
          · exact Classical.byContradiction fun h => hroom ⟨hcap, .inl h⟩
          · exact Nat.lt_of_not_le fun h => hroom ⟨hcap, .inr h⟩
        · exact .inl (Nat.lt_of_not_le hcap)
      refine ⟨2 + 1, fun clock => ?_⟩
      have hr := alloc_refuses hf.alloc hf.classFor hf.classWords halloc hlenL hno
        ({ fn, label := off + st.cur, pos := st.acc.length + 1, env := ρl, dsts := [x] } ::
          rest) clock
      have := reaches_call (context := ctx) hF hlb hpos hst hargs hf.alloc hbind hr
      rwa [Nat.add_assoc] at this
  · have hss : Rt.NatCells.countedLitStmts t.alloc x n =
        [.call [x] t.alloc [.imm (UInt64.ofNat (2 ^ 64 - 1))]] := by
      simp only [Rt.NatCells.countedLitStmts, hlen, ↓reduceIte]
    rw [hss] at hbody
    obtain ⟨hpos, hst⟩ := body_at (i := st.acc.length) (pre := st.acc.reverse) (post := post)
      (s := .call [x] t.alloc [.imm (UInt64.ofNat (2 ^ 64 - 1))])
      (by rw [hbody]; simp) (by simp)
    right
    refine ⟨2 + 1, fun clock => ?_⟩
    have hr := alloc_refuses hf.alloc hf.classFor hf.classWords halloc (n := 2 ^ 64 - 1)
      (by omega) (.inl (by have := ElemKind.maxCap_lt (.packed .w64); omega))
      ({ fn, label := off + st.cur, pos := st.acc.length + 1, env := ρl, dsts := [x] } ::
        rest) clock
    have := reaches_call (context := ctx) hF hlb hpos hst
      (show Lir.evalArgs ρl [.imm (UInt64.ofNat (2 ^ 64 - 1))] = some [UInt64.ofNat (2 ^ 64 - 1)]
        from rfl) hf.alloc
      (show Lir.bindParams {} (Ops.alloc t (.packed .w64)).params [UInt64.ofNat (2 ^ 64 - 1)] =
        some (allocEnv (2 ^ 64 - 1)) from rfl) hr
    rwa [Nat.add_assoc] at this


/-! ## The instruction -/

/-- `instrRaw` of a folded primitive into a tagged `x`. -/
theorem instrRaw_foldTagged_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} {m : Nat} (hcmp : compareOf op = none)
    (hxw : R.varWidth f x = none) (hfold : Rt.NatCells.litFold op as = some m) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as))) =
      Rt.NatCells.foldCells R.leafAlloc x m := by
  have hop := isNatPrim_of_litFold hfold
  have h64 : R.rawNat64 f x op as = false := by
    simp [Rt.NatCells.CellTables.rawNat64, hxw]
  cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] at hcmp <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hxw, h64, hfold, Bool.false_eq_true, ↓reduceIte]

/-- `instrRaw` of a folded primitive into a raw `x` not lowered on raw words. -/
theorem instrRaw_foldRaw_eq {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} {m : Nat} {w : Src.Width} (hcmp : compareOf op = none)
    (hxw : R.varWidth f x = some w) (h64 : R.rawNat64 f x op as = false)
    (hfold : Rt.NatCells.litFold op as = some m) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as))) = Rt.NatCells.foldRaw w x m := by
  have hop := isNatPrim_of_litFold hfold
  cases op <;> simp [Rt.NatCells.isNatPrim] at hop <;> simp [compareOf] at hcmp <;>
    simp only [Rt.NatCells.instrRaw, compareOf, hxw, h64, hfold, Bool.false_eq_true, ↓reduceIte]

/-- **A folded primitive into a tagged register** (`x := op as` with `litFold op as = some m`,
the `.packed .w64` allocator of `t` as `R.leafAlloc`): the run reaches the end of the
instruction's code with a `SlowStep` from `H` to the model's heap (`placeNat H m`: unchanged below
`2^63`, else a fresh counted leaf cell), the register relation with `x` bound, every register
below `st.fresh` other than `x` kept, and the cell word of the value in `x`; or it stops with
`.heap`. No slow edge is taken. -/
theorem instrRaw_foldTagged_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hcmp : compareOf op = none) (hxw : R.varWidth f x = none) {m : Nat}
    (hfold : Rt.NatCells.litFold op as = some m) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh) (hx : x < bound)
    {t : Ops.Fns} (hf : FnsOk lp t (.packed .w64)) (halloc : R.leafAlloc = some t.alloc)
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m))
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' S' ∧
      (∀ rs, CellsEnvRel R W fd addresses' S' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      ∃ w, ρl'[x]? = some w ∧ CellWord addresses' S' v w) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  subst hfn
  rw [instrRaw_foldTagged_eq hcmp hxw hfold] at hrun
  obtain ⟨hpl, vs, hvs, hep⟩ := evalRhs_litFold hcmp hfold heval
  have hop := isNatPrim_of_litFold hfold
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) (fr.env.insert x v) :=
    immVarsOf_bind (T := ownTables R.base) (H := H) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨vs, H', hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have hkeep : ∀ u, ∀ y, y < st.fresh → y ≠ x → (ρl.insert x u)[y]? = ρl[y]? :=
    fun _ _ _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)
  cases hw : natWord m with
  | some w =>
    rw [placeNat_small H (natWord_lt hw)] at hpl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
    obtain rfl := foldCells_small hw hrun
    have hstar := assign_open_star (ctx := ctx) hF hH hC ho mem ρl rest
    have hext : (fun k => ext k + Own.Rc.refsIn k [.lit (.nat m)]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    have hvw : valueWord addresses (.lit (.nat m)) = some w := by simp [valueWord, hw]
    exact .inl ⟨mem, addresses, bump, slots, lists, S, ρl.insert x w, 0, hstar,
      hext ▸ SlowStep.refl inv,
      fun rs => rel.insert hx hxw (Lir.env_insert_self _ _ _) (.inl hvw)
        (fun y hy hyx => hkeep w y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
        (fun _ _ h => h) himm' hwl rs,
      hkeep w, w, Lir.env_insert_self _ _ _, .inl hvw⟩
  | none =>
    have hm : 2 ^ 63 ≤ m := by
      refine Nat.le_of_not_lt fun hlt => ?_
      rw [natWord_of_lt hlt] at hw
      cases hw
    rw [halloc] at hrun
    obtain rfl := foldCells_big hw hrun
    rw [placeNat_big H hm] at hpl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
    rcases countedLit_spec (ρl := ρl) (rest := rest) hf hnat hF hH hC ho hm inv with
      ⟨c, u, mem', bump', slots', lists', hstar, hss⟩ | hheap
    · have hvw : valueWord (placeAddr addresses H.size u) (.loc H.size) = some u :=
        placeAddr_new _ _ _
      have haddr : ∀ y l, fr.env.get? y = some (.loc l) →
          placeAddr addresses H.size u l = addresses l := fun y l hy =>
        let ⟨rc, m', b', hc⟩ := hlocs y l hy
        hss.addrs l rc m' b' hc
      exact .inl ⟨mem', _, bump', slots', lists', S, ρl.insert x u, c, hstar, hss,
        fun rs => rel.insert hx hxw (Lir.env_insert_self _ _ _) (.inl hvw)
          (fun y hy hyx => hkeep u y (Nat.lt_of_lt_of_le hy hsup) hyx) haddr hss.statics himm'
          hwl rs,
        hkeep u, u, Lir.env_insert_self _ _ _, .inl hvw⟩
    · exact .inr hheap

/-- **A folded primitive into a raw register** not lowered on raw words: with the model's natural
below the width's bound and below `2^63` (`hfit`), the run assigns its raw word to `x`, the heap
and memory unchanged, the register relation with `x` bound, and every register below `st.fresh`
other than `x` kept. -/
theorem instrRaw_foldRaw_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hcmp : compareOf op = none) {w : Src.Width} (hxw : R.varWidth f x = some w)
    (h64 : R.rawNat64 f x op as = false) {m : Nat}
    (hfold : Rt.NatCells.litFold op as = some m) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh) (hx : x < bound)
    {ok : Own.Body → Prop}
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hfit : ∀ k, v.natIn H' = some k → k < w.size ∧ k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    ∃ ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem S H' addresses mem (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump limit regionBytes slots lists S ∧
      (∀ rs, CellsEnvRel R W fd addresses S bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) := by
  subst hfn
  rw [instrRaw_foldRaw_eq hcmp hxw h64 hfold] at hrun
  obtain ⟨hmw, rfl⟩ := foldRaw_ok hrun
  obtain ⟨hpl, vs, hvs, hep⟩ := evalRhs_litFold hcmp hfold heval
  obtain ⟨-, hm63⟩ := hfit m (by have h := placeNat_natIn H m; rw [hpl] at h; exact h)
  rw [placeNat_small H hm63] at hpl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
  have hop := isNatPrim_of_litFold hfold
  have hstar := assign_open_star (ctx := ctx) hF hH hC ho mem ρl rest
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd)
      (fr.env.insert x (.lit (.nat m))) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hb hi
      (fun _ => ⟨vs, _, hvs, hep⟩)
  have hwl : W.mem fr.fn x = true → NatCells.WordLits.IsWord (.lit (.nat m)) := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have hext : (fun k => ext k + Own.Rc.refsIn k [.lit (.nat m)]) = ext :=
    funext fun k => by simp [Own.Rc.refsIn]
  have hkeep : ∀ y, y < st.fresh → y ≠ x →
      (ρl.insert x (UInt64.ofNat m))[y]? = ρl[y]? :=
    fun _ _ hyx => Lir.env_insert_ne _ _ (Ne.symm hyx)
  exact ⟨ρl.insert x (UInt64.ofNat m), 0, hstar, hext ▸ SlowStep.refl inv,
    fun rs => rel.insertRawDst (v := .lit (.nat m)) hx hxw (Lir.env_insert_self _ _ _)
      ⟨hmw, rfl⟩ (fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx) (fun _ _ _ => rfl)
      (fun _ _ h => h) himm' hwl rs,
    hkeep⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
