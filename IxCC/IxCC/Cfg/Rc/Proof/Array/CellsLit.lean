import IxCC.Cfg.Rc.Proof.Array.CellsLitLimbs
import IxCC.Cfg.Rc.Proof.Array.CellsUniq
import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel

/-! # A big `Nat` literal in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.natLitCells` places a literal `n` from `2^63` on in a static leaf cell built where
it is used: a fresh register `c`, the allocator called for the limb count, the canonical limbs
and the size stored, and the count word set to the immortal count (`markStatic`). The cell is
not a location of the owned heap: its slot becomes `.reserved`, the model heap, its address map
and its external counts are unchanged, and the static set gains the cell
(`S.insert a n`). When the allocator has no room, or the limb count is past every capacity, the
run reaches the heap stop (`natLitCells_spec`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap Slot storeCount storeCount_frame)
open IxCC.Rt.Rc.Array
open IxCC.Rt.Rc (classBytes maxClass)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The run of the lowering -/

theorem forM_emit_run :
    ∀ (ss : List Lir.Stmt) (st : St),
      (ss.forM emit).run st = .ok ((), { st with acc := ss.reverse ++ st.acc })
  | [], _ => rfl
  | s :: ss, st => by
    have hstep : ((s :: ss).forM emit).run st = (ss.forM emit).run { st with acc := s :: st.acc } :=
      rfl
    rw [hstep, forM_emit_run ss]
    simp

/-- The run of `natLitCells` from `2^63` on: a fresh register and the statements of its cell. -/
theorem natLitCells_run {alloc : Fir.FunId} {n : Nat} (hn : 2 ^ 63 ≤ n) {st st' : St}
    {la : Lir.Arg} (h : (Rt.NatCells.natLitCells (some alloc) n).run st = .ok (some la, st')) :
    la = .v st.fresh ∧
      st' = { st with
        fresh := st.fresh + 1
        acc := (Rt.NatCells.bigLitStmts alloc st.fresh n).reverse ++ st.acc } := by
  have hw : natWord n = none := by
    cases h' : natWord n with
    | none => rfl
    | some w => exact absurd (natWord_lt h') (by omega)
  simp only [Rt.NatCells.natLitCells, hw] at h
  obtain ⟨c, s1, h1, h2⟩ := run_bind h
  rw [freshReg_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨⟨⟩, s2, h3, h4⟩ := run_bind h2
  rw [forM_emit_run] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨-, rfl⟩ := h3
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
    Option.some.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  exact ⟨rfl, rfl⟩

/-- The statement at an index of a block body given as a list. -/
theorem body_at {B : Lir.Block} {pre post : List Lir.Stmt} {s : Lir.Stmt} {i : Nat}
    (h : B.body.toList = pre ++ s :: post) (hi : i = pre.length) :
    ∃ hpos : i < B.body.size, B.body[i]'hpos = s := by
  subst hi
  have h1 : B.body.toList[pre.length]? = some s := by rw [h]; simp
  rw [Array.getElem?_toList] at h1
  exact Array.getElem?_eq_some_iff.mp h1

/-- A run that reaches the heap stop is a `FailsHeap` run. -/
private theorem failsHeap_of_reaches {lp : Lir.Program} :
    ∀ {s : Lir.State} {k : Nat} {r : Sem.Result (List Word × Memory)},
      Sem.Reaches (Lir.semStep lp) s k r → r = .resource .heap → FailsHeap lp s := by
  intro s k r h
  induction h with
  | @final s _ _ hf =>
    intro hr
    subst hr
    generalize hst : Lir.semStep lp s = x at hf
    cases hf
    exact ⟨0, s, .refl _, hst⟩
  | free hs _ ih =>
    intro hr
    obtain ⟨c, s', h1, h2⟩ := ih hr
    exact ⟨c, s', .free hs h1, h2⟩
  | charge hs _ ih =>
    intro hr
    obtain ⟨c, s', h1, h2⟩ := ih hr
    exact ⟨c + 1, s', .charge hs h1, h2⟩
  | timeout _ => intro hr; cases hr

/-! ## The word of a static literal -/

/-- The address of a literal's static cell is its word over the static set with the cell. -/
theorem cellWord_static_insert {addresses : AddressMap} {S : StaticSet} {a : Word} {n : Nat}
    (hn : 2 ^ 63 ≤ n) : CellWord addresses (S.insert a n) (.lit (.nat n)) a :=
  .inr ⟨n, rfl, by unfold Own.natCellMin; exact hn, .inl ⟨rfl, rfl⟩⟩

/-! ## The literal -/

/-- **A big `Nat` literal** (`Rt.NatCells.natLitCells` with the `.packed .w64` allocator of `t`)
from a `SlowHeap` state: either the code runs to its end with the address `a` of a static leaf
cell of `n` in the fresh register, every older register kept, and a `SlowStep` that keeps the
model heap, its address map and its external counts and adds `a ↦ n` to the static set; or the
run reaches the heap stop. -/
theorem natLitCells_spec {lp : Lir.Program} {t : Ops.Fns} (hf : FnsOk lp t (.packed .w64))
    {ok : Own.Body → Prop} :
    ∀ {f : Fir.FunId} {fn : Nat} {F : Lir.Func} {off : Nat} {starts : NatMap Nat}
      {C : List PBlock} {st st' : St} {n : Nat} {la : Lir.Arg} {ctx : Word} {ρl : Lir.Env}
      {rest : List Lir.Frame} {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
      {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
      {lists : Nat → List Word} {S : StaticSet},
      lp.funcs[fn]? = some F → Holds f F off starts C →
      (Rt.NatCells.natLitCells (some t.alloc) n).run st = .ok (some la, st') →
      Ext C st' → Labels st → Open st → 2 ^ 63 ≤ n →
      SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S →
      (∃ c ρl' mem' bump' slots' lists' a,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
          (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
        (∀ y, y < st.fresh → ρl'[y]? = ρl[y]?) ∧ la.eval ρl' = some a ∧ ArgReads st'.fresh la ∧
        SlowStep ok H addresses mem S H addresses mem' ext ctx base bump' limit regionBytes slots'
          lists' (S.insert a n)) ∨
      FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  intro f fn F off starts C st st' n la ctx ρl rest H addresses mem ext base bump limit
    regionBytes slots lists S hF hH hrun hC _hl ho hn inv
  obtain ⟨rfl, rfl⟩ := natLitCells_run hn hrun
  obtain ⟨lb, post, hlb, -, hbody⟩ :=
    holds_open hH (Rt.NatCells.bigLitStmts t.alloc st.fresh n) (st.fresh + 1) hC ho
  have ready := inv.ready
  have halloc : ArrayAllocator mem ctx base bump limit lists := ready.toArrayAllocator
  by_cases hlen : (Rt.NatCells.limbImms n n).length < 2 ^ 64
  · have hls := limbImms_self n
    have hlenL : (litLimbs n).length < 2 ^ 64 := by
      rw [hls, List.length_map] at hlen; exact hlen
    have hss : Rt.NatCells.bigLitStmts t.alloc st.fresh n =
        .call [st.fresh] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)] ::
          (limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh]) := by
      simp only [Rt.NatCells.bigLitStmts, hlen, ↓reduceIte]
      rw [hls, leafStmts_eq, List.length_map]
    rw [hss] at hbody ⊢
    obtain ⟨hpos, hst⟩ := body_at (i := st.acc.length) (pre := st.acc.reverse)
      (s := .call [st.fresh] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)])
      (post := (limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh]) ++ post)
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
      have hρc : (ρl.insert st.fresh u)[st.fresh]? = some u := Lir.env_insert_self _ _ _
      obtain ⟨m2, hx2, hs2, he2, hfr2⟩ := limbStores_exec hρc ctx (litLimbs n) [] mem1 hs0
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (by simpa using hcapc)
      have hx2' : Lir.execList (ρl.insert st.fresh u) mem1 ctx
          (limbStores st.fresh ((litLimbs n).map .imm) 0) =
          some (ρl.insert st.fresh u, m2) := hx2
      have he2' : Elems m2 u (.packed .w64) (litLimbs n) := by simpa using he2
      have hfit := hs2.fit
      have h24 := hs2.classBytes_ge_24
      have h8 := hs2.off8
      have hm2 : Lir.Addr.eval (ρl.insert st.fresh u) ctx
          { base := some (.v st.fresh), disp := (Rt.Rc.Array.arraySizeOffset : Int) } =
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
      have hd4 : Lir.dispWord 4 = 4 := IxCC.Rt.Rc.Array.dispWord_ofNat 4
      have hm4 : Lir.Addr.eval (ρl.insert st.fresh u) ctx
          { base := some (.v st.fresh), disp := 4 } = some (u + 4) := by
        simp [Lir.Addr.eval, hd4]
      let m4 := storeCount m3 u (UInt64.ofNat Rt.immortalRc)
      have hwr4 : m3.write? .w32 (u + 4) 0x80000000 = .ok m4 :=
        hcell3.shell.write_ok (off := 4) (w := .w32) (by simp [X86.Width.bytes]; omega) _
      have hstatic : StaticNatCell m4 u (litLimbs n) n := staticCell_of_mark hcell3 hn
      have hexec : Lir.execList (ρl.insert st.fresh u) mem1 ctx
          (limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh]) =
          some (ρl.insert st.fresh u, m4) := by
        rw [execList_append, hx2']
        simp only [Option.bind_some]
        simp only [Lir.execList, Lir.Stmt.exec, Rt.NatCells.markStatic, hm2, hm4, Lir.Arg.eval,
          Option.bind_eq_bind, Option.bind_some, hwr3]
        rw [show m2.write .w64 (u + UInt64.ofNat 8) (UInt64.ofNat (litLimbs n).length) = m3
          from rfl, hwr4]
      have hnc : ∀ s ∈ limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh],
          s.isCall = false := by
        intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact limbStores_noCall _ _ _ s hs
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> rfl
      have hstarTail := Lir.stmts_at (p := lp) (ctx := ctx) (rest := rest)
        (pre := st.acc.reverse ++ [.call [st.fresh] t.alloc
          [.imm (UInt64.ofNat (litLimbs n).length)]]) (post := post) hF hlb
        (by rw [hbody]; simp) hnc hexec
      have hp1 : (st.acc.reverse ++ [Lir.Stmt.call [st.fresh] t.alloc
          [.imm (UInt64.ofNat (litLimbs n).length)]]).length = st.acc.length + 1 := by simp
      rw [hp1] at hstarTail
      have hstar := star_call1 hF hlb hpos hst hargs hf.alloc hbind hret hstarTail
      have hposEq : st.acc.length + 1 + (limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh]).length =
          ((Lir.Stmt.call [st.fresh] t.alloc [.imm (UInt64.ofNat (litLimbs n).length)] ::
            (limbStores st.fresh ((litLimbs n).map .imm) 0 ++
            [.store .w64 { base := some (.v st.fresh), disp := Rt.Rc.Array.arraySizeOffset }
              (.imm (UInt64.ofNat (litLimbs n).length)), Rt.NatCells.markStatic st.fresh])).reverse
            ++ st.acc).length := by
        simp only [List.length_append, List.length_reverse, List.length_cons]
        omega
      rw [hposEq] at hstar
      have hfr3 : MemFrame m2 m3 (CellBytes u (allocClass (.packed .w64) (litLimbs n).length)) :=
        (MemFrame.write m2 .w64 (u + 8) (UInt64.ofNat (litLimbs n).length)
          (by rw [h8]; simp [X86.Width.bytes]; omega)).mono fun x hx => by
            unfold Span at hx; rw [h8] at hx; simp [X86.Width.bytes] at hx; unfold CellBytes
            omega
      have hcf := storeCount_frame m3 u (UInt64.ofNat Rt.immortalRc) (by omega)
      have hfr4' : MemFrame m3 m4 (CellBytes u (allocClass (.packed .w64) (litLimbs n).length)) :=
        ⟨hcf.readable, hcf.writable, fun a ha => hcf.outside a (by unfold CellBytes at ha; omega)⟩
      have hfr14 : MemFrame mem1 m4
          (CellBytes u (allocClass (.packed .w64) (litLimbs n).length)) :=
        hfr2.trans (hfr3.trans hfr4')
      have hfr4 : MemFrame mem m4 (fun y => AllocBytes ctx lists y ∨
          CellBytes u (allocClass (.packed .w64) (litLimbs n).length) y) :=
        hd.frame.trans (hfr14.mono fun x hx => .inr hx)
      have halloc4 : ArrayAllocator m4 ctx base bump1 limit lists1 :=
        hd.alloc.frame hfr14 fun x hx => hd.allocated.not_allocBytes hd.alloc x hx.1 hx.2
      obtain ⟨slots', hkept, ⟨sl, hslm, hslk, hsla, hslc⟩, hready'⟩ :=
        ready_install_reserved ready hd.step (by unfold minArrayClass at hlo; omega) hhi
          hs0.nonzero halloc4 hfr4
      have hkinds := arrKinds_of_alloc_same ready hd.step hfr4
      have hbytes : staticExtent n ≤ classBytes sl.cls := by
        rw [hslc]
        unfold staticExtent
        rw [← litLimbs_length]
        have hp := hs2.payload_le
        have hkb : (ElemKind.packed .w64).bytes = 8 := rfl
        rw [hkb] at hp
        have := Nat.mul_le_mul_left 8 hcapc
        omega
      have home' : StaticHome slots' (S.insert u n) := by
        have := (inv.home.mono hkept).insert hslm hslk hbytes
        rwa [hsla] at this
      have statics' : StaticNatCells m4 (S.insert u n) :=
        (StaticNatCells.of_alloc ready.idle halloc inv.statics inv.home hd.step hfr4).insert
          hstatic
      refine .inl ⟨2 + 0 + 1, ρl.insert st.fresh u, m4, bump1, slots', lists1, u, hstar,
        fun y hy => Lir.env_insert_ne _ _ (Nat.ne_of_gt hy), hρc,
        fun y h => by cases h; exact Nat.lt_succ_self _, ?_⟩
      exact
        { inv :=
            { ready := hready'
              ordered := inv.ordered
              balance := inv.balance
              bodies := inv.bodies
              extent := inv.extent
              statics := statics'
              home := home'
              packed := inv.packed.transfer ready hkinds
                (fun _ rc m _ hc _ => ⟨rc, m, hc⟩) }
          addrs := fun _ _ _ _ _ => rfl
          kinds := hkinds
          statics := fun _ _ hs => .inr hs }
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
      have hr := alloc_refuses hf.alloc hf.classFor hf.classWords halloc hlenL hno
        ({ fn, label := off + st.cur, pos := st.acc.length + 1, env := ρl, dsts := [st.fresh] } ::
          rest) 0
      exact failsHeap_of_reaches
        (reaches_call (context := ctx) hF hlb hpos hst hargs hf.alloc hbind hr) rfl
  · have hss : Rt.NatCells.bigLitStmts t.alloc st.fresh n =
        [.call [st.fresh] t.alloc [.imm (UInt64.ofNat (2 ^ 64 - 1))]] := by
      simp only [Rt.NatCells.bigLitStmts, hlen, ↓reduceIte]
    rw [hss] at hbody
    obtain ⟨hpos, hst⟩ := body_at (i := st.acc.length) (pre := st.acc.reverse) (post := post)
      (s := .call [st.fresh] t.alloc [.imm (UInt64.ofNat (2 ^ 64 - 1))])
      (by rw [hbody]; simp) (by simp)
    right
    have hr := alloc_refuses hf.alloc hf.classFor hf.classWords halloc (n := 2 ^ 64 - 1)
      (by omega) (.inl (by have := ElemKind.maxCap_lt (.packed .w64); omega))
      ({ fn, label := off + st.cur, pos := st.acc.length + 1, env := ρl, dsts := [st.fresh] } ::
        rest) 0
    exact failsHeap_of_reaches
      (reaches_call (context := ctx) hF hlb hpos hst
        (show Lir.evalArgs ρl [.imm (UInt64.ofNat (2 ^ 64 - 1))] = some [UInt64.ofNat (2 ^ 64 - 1)]
          from rfl) hf.alloc
        (show Lir.bindParams {} (Ops.alloc t (.packed .w64)).params [UInt64.ofNat (2 ^ 64 - 1)] =
          some (allocEnv (2 ^ 64 - 1)) from rfl) hr) rfl

end IxCC.Cfg.Rc.Proof.Array.Cells
