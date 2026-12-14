import IxCC.Cfg.Rc.Proof.Array.CellsEdgeMono
import IxCC.Cfg.Rc.Proof.Array.CellsCompareBounded
import IxCC.Cfg.Rc.Proof.Array.CellsSlowEdge

/-! # A tag-tested primitive with a slow edge (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.guarded` when the primitive has a library entry: a join label is
allocated, then the slow block (`slowBlock`, calling the entry), then the tag test of the operands
not known to be immediates (`tagTest`) whose failing edge goes to the slow block, then the fast
leaf on immediates into a fresh register, which jumps to the join. The fast leaf is taken as a
hypothesis (`FastLeaf`): it either reaches its end with the immediate of the model's result, or
reaches the slow block. `untested_sound` gives the premise that every operand holds an immediate
once the tested ones do; `projCells_star` is the `natSucc` peel. Every path ends at the join with the word of the model's placement of the
result (`slowBlock_spec` on the slow path), or the run stops with `.heap`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The tag test only grows the chunk -/

/-- `tagTest` keeps a block open, grows the chunk (`Mono`) and changes no block below its starting
`next` other than the open one (`Fwd`). -/
theorem tagTest_mono_fwd (ts : List Lir.Arg) (slow : Nat) :
    Mono (Rt.NatCells.tagTest ts slow) ∧ Fwd (Rt.NatCells.tagTest ts slow) := by
  cases ts with
  | nil => exact ⟨Mono.pure' _, Fwd.pure' _⟩
  | cons a as =>
    have key : ∀ {st st' : St}, (Rt.NatCells.tagTest (a :: as) slow).run st = .ok ((), st') →
        ∃ (ss : List Lir.Stmt) (t : Lir.Arg), st' = { st with
          done := st.done.insert st.cur
            { params := st.params, body := (ss.reverse ++ st.acc).reverse,
              term := .br .tz t (.imm 1) (loc slow) (loc st.next) },
          cur := st.next, params := [], acc := [], next := st.next + 1,
          fresh := st.fresh + as.length } := by
      intro st st' h
      simp only [Rt.NatCells.tagTest] at h
      obtain ⟨t, s₁, h1, hrest⟩ := run_bind h
      obtain ⟨ss, t', hfold, -, -⟩ := andFold_run as a st
      rw [hfold] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      have htail : ∀ s : St,
          (do
            let fast ← newLabel
            close (.br .tz t' (.imm 1) (loc slow) (loc fast))
            openAt fast : M Unit).run s =
          .ok ((), { s with
            done := s.done.insert s.cur
              { params := s.params, body := s.acc.reverse,
                term := .br .tz t' (.imm 1) (loc slow) (loc s.next) },
            cur := s.next, params := [], acc := [], next := s.next + 1 }) := fun _ => rfl
      rw [htail] at hrest
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hrest
      exact ⟨ss, t', hrest.symm⟩
    refine ⟨fun st u st' h hl ho => ?_, fun st u st' h hl => ?_⟩
    · obtain ⟨ss, t, rfl⟩ := key h
      have hcur := hl.cur
      let sa : St := { st with acc := ss.reverse ++ st.acc, fresh := st.fresh + as.length }
      have hga : Grows st sa := grows_acc _ _ (Nat.le_add_right _ _)
      have hla : Labels sa := labels_acc _ _ hl
      have hoa : Open sa := open_acc _ _ ho
      obtain ⟨hg, hl', ho'⟩ := grows_closeOpen (st := sa) (st' := { st with
          done := st.done.insert st.cur
            { params := st.params, body := (ss.reverse ++ st.acc).reverse,
              term := .br .tz t (.imm 1) (loc slow) (loc st.next) },
          cur := st.next, params := [], acc := [], next := st.next + 1,
          fresh := st.fresh + as.length }) hla hoa
        (.br .tz t (.imm 1) (loc slow) (loc st.next)) (Nat.le_succ _) (Nat.le_refl _)
        (by simp only [sa, NatMap.get?_insert, ↓reduceIte])
        (fun j _ hjc => by simp only [sa, NatMap.get?_insert, ite_eq_right hjc])
        (by
          intro j b hj
          simp only [NatMap.get?_insert] at hj
          split at hj
          · rename_i e; subst e; exact Nat.lt_succ_of_lt hcur
          · exact Nat.lt_succ_of_lt (hl.done hj))
        (Nat.lt_succ_self _)
        (by
          show (st.done.insert st.cur _).get? st.next = none
          rw [NatMap.get?_insert, ite_eq_right (Nat.ne_of_gt hcur)]
          cases hq : st.done.get? st.next with
          | none => rfl
          | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _))
      exact ⟨hga.trans hg, hl', ho'⟩
    · obtain ⟨ss, t, rfl⟩ := key h
      have hcur := hl.cur
      refine ⟨⟨Nat.lt_succ_self _, ?_⟩, Nat.le_succ _, Nat.le_add_right _ _,
        .inr (Nat.le_refl _), fun j _ hjc => ?_⟩
      · intro j b hj
        simp only [NatMap.get?_insert] at hj
        split at hj
        · rename_i e; subst e; exact Nat.lt_succ_of_lt hcur
        · exact Nat.lt_succ_of_lt (hl.done hj)
      · simp only [NatMap.get?_insert, ite_eq_right hjc]

/-! ## Operands kept across code that keeps their registers -/

theorem slowArgs_agree {sup : Nat} {ρ ρ' : Lir.Env} {addresses : AddressMap} {S : StaticSet}
    (hag : ∀ y, y < sup → ρ'[y]? = ρ[y]?) :
    ∀ {as : List Lir.Arg} {vs : List Own.RVal}, (∀ a ∈ as, ArgReads sup a) →
      ListRel (SlowArg ρ addresses S) as vs → ListRel (SlowArg ρ' addresses S) as vs
  | [], [], _, .nil => .nil
  | .v x :: as, v :: vs, h, .cons ⟨w, hx, hc⟩ hr =>
    .cons ⟨w, by rw [hag x (h _ List.mem_cons_self x rfl)]; exact hx, hc⟩
      (slowArgs_agree hag (fun b hb => h b (List.mem_cons_of_mem _ hb)) hr)
  | .imm _ :: as, _ :: vs, h, .cons hv hr =>
    .cons hv (slowArgs_agree hag (fun b hb => h b (List.mem_cons_of_mem _ hb)) hr)

/-- Operands holding the immediates of the naturals `ns`. -/
def ImmArgs (ρ : Lir.Env) (as : List Lir.Arg) (ns : List Nat) : Prop :=
  ListRel (fun a n => n < 2 ^ 63 ∧ a.eval ρ = some (UInt64.ofNat (2 * n + 1))) as ns

theorem immArgs_agree {sup : Nat} {ρ ρ' : Lir.Env} (hag : ∀ y, y < sup → ρ'[y]? = ρ[y]?) :
    ∀ {as : List Lir.Arg} {ns : List Nat}, (∀ a ∈ as, ArgReads sup a) →
      ImmArgs ρ as ns → ImmArgs ρ' as ns
  | [], [], _, .nil => .nil
  | a :: as, n :: ns, h, .cons ⟨hn, ha⟩ hr =>
    .cons ⟨hn, by rw [arg_eval_agree hag (h a List.mem_cons_self), ha]⟩
      (immArgs_agree hag (fun b hb => h b (List.mem_cons_of_mem _ hb)) hr)

/-! ## The fast leaf, as a hypothesis -/

/-- **What `guarded` needs of its fast leaf** `fast` (computing `op` on the operands `as` into a
register), on operands whose naturals satisfy `pre`: for every slow label and result register, the
leaf keeps a block open and grows the chunk (`Mono`) and changes no block below its starting `next`
other than the open one (`Fwd`); and, run from an open block where the operands hold the
immediates of naturals `ns` satisfying `pre`, with no change to the memory and the registers below
its start other than the result kept, it either reaches its end with the result register holding
the immediate of `op`'s natural `m` (below `2^63`), or reaches the slow block. -/
def FastLeaf (lp : Lir.Program) (ctx : Word) (fn : Nat) (off : Nat)
    (C : List PBlock) (op : Lam.Prim) (as : List Lir.Arg) (pre : List Nat → Prop)
    (fast : Option Nat → VReg → M Unit) : Prop :=
  ∀ (slow : Nat) (r : VReg), Mono (fast (some slow) r) ∧ Fwd (fast (some slow) r) ∧
    ∀ (s s' : St), (fast (some slow) r).run s = .ok ((), s') → Ext C s' → Labels s → Open s →
      r < s.fresh → (∃ b, C[slow]? = some b ∧ b.params = []) →
      (∀ a ∈ as, ArgReads s.fresh a) →
      ∀ (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame) (ns : List Nat),
        ImmArgs ρl as ns → pre ns →
        ∃ ρl' c, (∀ y, y < s.fresh → y ≠ r → ρl'[y]? = ρl[y]?) ∧
          ((∃ m, op.sem ns = some (.nat m) ∧ m < 2 ^ 63 ∧
              ρl'[r]? = some (UInt64.ofNat (2 * m + 1)) ∧
              Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) c
                (Lir.atState mem ctx fn (off + s'.cur) s'.acc.length ρl' rest)) ∨
            Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) c
              (Lir.atState mem ctx fn (off + slow) 0 ρl' rest))

/-! ## `guarded` with an entry -/

/-- **A tag-tested primitive with a value result and a library entry** (`Rt.NatCells.guarded`
with `Sl.entry op = some g`, `g` satisfying `EntryOk`, the fast leaf satisfying `FastLeaf`). The
operands `as` hold the values `vs` (naturals `ns`, `op`'s natural `n`) of the heap `H0`; the
tested operands `ts` evaluate to the words `tws`, and when all of them are odd every operand holds
an immediate (`himm`). From the open block the run reaches the join with `x` holding a word `uw`
of `n`: the heap is the model's placement of `n` on `H0` (`Own.Plain.placeNat`), `uw` the immediate
below `2^63` or a fresh leaf cell of one reference; addresses of `H0`'s live cells, the registers
below `st.fresh` other than `x` and the static cells are kept, each in its reserved slot. Or the
run stops with `.heap`. -/
theorem guarded_entry_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {Sl : Rt.NatCells.NatSlow} {bad : M Nat} {op : Lam.Prim} {as ts : List Lir.Arg} {x : VReg}
    {fast : Option Nat → VReg → M Unit} {st st' : St}
    (hrun : (Rt.NatCells.guarded Sl bad op as ts x fast).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hentry : EntryOk lp g op) {pre : List Nat → Prop}
    (hfast : FastLeaf lp ctx fn off C op as pre fast)
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    {vs : List Own.RVal} {ns : List Nat} {n : Nat}
    (hargs : ListRel (SlowArg ρ addresses S) as vs) (hreads : ∀ a ∈ as, ArgReads st.fresh a)
    (htsr : ∀ a ∈ ts, ArgReads st.fresh a) {tws : List Word}
    (htsw : Lir.evalArgs ρ ts = some tws) (himm : (∀ w ∈ tws, w &&& 1 = 1) → ImmArgs ρ as ns)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.nat n)) (hpre : pre ns) (hHok : Own.Rc.HeapOk H0)
    (ready : UnifiedAllocatorReady H0 addresses mem ext ctx base bump limit slots lists)
    (hS : StaticNatCells mem S) (home : StaticHome slots S) (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      UnifiedAllocatorReady H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump'' limit slots'' lists'' ∧
      valueWord addresses'' r = some uw ∧
      (∀ k rc m b, H0.cell? k = some (.live rc m b) → addresses'' k = addresses k) ∧
      NatRep mem'' n uw ∧
      ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n) ∧
      StaticNatCells mem'' S ∧ StaticHome slots'' S) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
      (.resource .heap) := by
  simp only [Rt.NatCells.guarded, hg] at hrun
  obtain ⟨jn, s1, h1, h2⟩ := run_bind hrun
  rw [newLabel_run] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨sl, s2, h3, h4⟩ := run_bind h2
  have h3' := h3
  rw [slowBlock_run Sl op as _ hg hi hu] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  obtain ⟨u5, s3, h5, h6⟩ := run_bind h4
  obtain ⟨r, s4, h7, h8⟩ := run_bind h6
  rw [freshReg_run] at h7
  simp only [Except.ok.injEq, Prod.mk.injEq] at h7
  obtain ⟨rfl, rfl⟩ := h7
  obtain ⟨u9, s5, h9, h10⟩ := run_bind h8
  obtain ⟨u11, s6, h11, h12⟩ := run_bind h10
  rw [close_run] at h11
  simp only [Except.ok.injEq, Prod.mk.injEq] at h11
  obtain ⟨-, rfl⟩ := h11
  rw [openAt_run] at h12
  simp only [Except.ok.injEq, Prod.mk.injEq] at h12
  obtain ⟨-, rfl⟩ := h12
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  -- the state after the slow block
  let s2 := slowSt { st with next := st.next + 1 } inc g uq as st.next
  have hs2get : ∀ j, j ≠ st.next + 1 → s2.done.get? j = st.done.get? j := fun j hj => by
    simp only [s2, slowSt, NatMap.get?_insert, ite_eq_right hj]
  have hl2 : Labels s2 := by
    refine ⟨show st.cur < st.next + 2 by omega, fun {j} {b} hj => ?_⟩
    show j < st.next + 2
    by_cases hj1 : j = st.next + 1
    · omega
    · rw [hs2get j hj1] at hj; have := hdone hj; omega
  have ho2 : Open s2 := by
    show s2.done.get? st.cur = none
    rw [hs2get _ (by omega)]
    exact ho
  -- the tag test, the fresh register and the fast leaf
  obtain ⟨hg3, hl3, ho3⟩ := (tagTest_mono_fwd ts (st.next + 1)).1 h5 hl2 ho2
  obtain ⟨-, hn3, hf3, hc3, hd3⟩ := (tagTest_mono_fwd ts (st.next + 1)).2 h5 hl2
  have hle2 : st.fresh ≤ s2.fresh := by
    show st.fresh ≤ st.fresh + (regOperands as).length + 2
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hf3' : st.fresh ≤ s3.fresh := Nat.le_trans hle2 hf3
  obtain ⟨hg4, hl4, ho4⟩ := Mono.freshReg' (rfl : freshReg.run s3 = _) hl3 ho3
  obtain ⟨hmono, hfwd, hspec⟩ := hfast (st.next + 1) s3.fresh
  obtain ⟨hg5, hl5, ho5⟩ := hmono h9 hl4 ho4
  obtain ⟨-, hn5, hf5, hc5, hd5⟩ := hfwd h9 hl4
  have hn3' : st.next + 2 ≤ s3.next := hn3
  have hn5' : s3.next ≤ s5.next := hn5
  have hc3' : s3.cur = st.cur ∨ st.next + 2 ≤ s3.cur := hc3
  have hc5' : s5.cur = s3.cur ∨ s3.next ≤ s5.cur := hc5
  -- the final state
  have hg6 : Grows s5 (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩)) := grows_close ho5 _
  have hgF : Grows (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩))
      { closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩) with
        cur := st.next, params := [x], acc := [] } := {
    next := Nat.le_refl _
    fresh := Nat.le_refl _
    done := fun h => h
    cur := fun hop => by
      exfalso
      have : (closeSt s5 (.jump ⟨.loc st.next, [.v s3.fresh]⟩)).done.get? s5.cur = none := hop
      simp only [closeSt, NatMap.get?_insert, ↓reduceIte] at this
      cases this }
  have hC5 : Ext C s5 := (hg6.trans hgF).ext hC
  have hC3 : Ext C s3 := (hg4.trans hg5).ext hC5
  have hC2 : Ext C s2 := hg3.ext hC3
  have hs3n : s3.done.get? st.next = none := by
    rw [hd3 st.next (by show st.next < st.next + 2; omega) (by show st.next ≠ st.cur; omega),
      hs2get _ (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega
  have hcur5 : s5.cur ≠ st.next := by
    rcases hc5' with h | h
    · rw [h]; rcases hc3' with h' | h' <;> omega
    · omega
  have hs5n : s5.done.get? st.next = none := by
    rw [hd5 st.next (by show st.next < s3.next; omega) (by
      show st.next ≠ s3.cur; rcases hc3' with h' | h' <;> omega)]
    exact hs3n
  -- the join and the slow block
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    show (closeSt s5 _).done.get? st.next = none
    simp only [closeSt, NatMap.get?_insert, ite_eq_right (Ne.symm hcur5)]
    exact hs5n)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  have hjp : jlb.params = [x] := by rw [hjlbp, hjbp]
  have hslowC : ∃ b, C[st.next + 1]? = some b ∧ b.params = [] :=
    ⟨_, hC2.done (j := st.next + 1) (by
      simp only [s2, slowSt, NatMap.get?_insert, ↓reduceIte]; rfl), rfl⟩
  -- the slow path, from any environment agreeing with `ρ` below `st.fresh`
  have slowCase : ∀ (ρs : Lir.Env) (c0 : Nat), (∀ y, y < st.fresh → ρs[y]? = ρ[y]?) →
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c0
        (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρs rest) →
      (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' ρj c,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
          (Lir.atState mem'' ctx fn (off + st.next) 0 ρj rest) ∧
        ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
        Own.Plain.placeNat H0 n = (r, H'') ∧
        UnifiedAllocatorReady H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r]) ctx
          base bump'' limit slots'' lists'' ∧
        valueWord addresses'' r = some uw ∧
        (∀ k rc m b, H0.cell? k = some (.live rc m b) → addresses'' k = addresses k) ∧
        NatRep mem'' n uw ∧
        ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
          ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n) ∧
        StaticNatCells mem'' S ∧ StaticHome slots'' S) ∨
      ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
        (.resource .heap) := by
    intro ρs c0 hag hstar0
    rcases slowBlock_spec (ctx := ctx) hF hH h3' hC2 hg hi hu hwrap hp hok huq hentry hjlb hjp
        (slowArgs_agree hag hreads hargs) hreads hdup hns hsem hHok ready hS home rest with
      ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', ρj, c, hstar, hx, hkeep, rest'⟩ |
        ⟨c, hreach⟩
    · exact .inl ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', ρj, _,
        hstar0.trans hstar, hx, fun y hy hyx => (hkeep y hy hyx).trans (hag y hy), rest'⟩
    · refine .inr ⟨c + c0, fun clock => ?_⟩
      rw [← Nat.add_assoc]
      exact Sem.Reaches.star hstar0 (hreach clock)
  -- the tag test
  obtain ⟨ρ1, hkeep1, hodd1, heven1⟩ := tagTest_star (ctx := ctx) (mem := mem) (rest := rest)
    hF hH h5 hC3 hl2 ho2 (show st.cur < st.next + 1 by omega) hslowC
    (fun a ha y hy => Nat.lt_of_lt_of_le (htsr a ha y hy) hle2) htsw
  by_cases hall : ∀ w ∈ tws, w &&& 1 = 1
  · have hstar1 := hodd1 hall
    have himm1 : ImmArgs ρ1 as ns := immArgs_agree hkeep1
      (fun a ha y hy => Nat.lt_of_lt_of_le (hreads a ha y hy) hle2) (himm hall)
    obtain ⟨ρ2, c2, hkeep2, hres⟩ := hspec _ _ h9 hC5 hl4 ho4 (Nat.lt_succ_self _) hslowC
      (fun a ha y hy => Nat.lt_of_lt_of_le (hreads a ha y hy)
        (Nat.le_trans hf3' (Nat.le_succ _)))
      ρ1 mem rest ns himm1 hpre
    have hag2 : ∀ y, y < st.fresh → ρ2[y]? = ρ[y]? := fun y hy => by
      rw [hkeep2 y (Nat.lt_of_lt_of_le hy (Nat.le_trans hf3' (Nat.le_succ _)))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hf3')), hkeep1 y (Nat.lt_of_lt_of_le hy hle2)]
    rcases hres with ⟨m, hsemm, hm, hr2, hstar2⟩ | hstar2
    · have hmn : m = n := by
        rw [hsem] at hsemm
        simp only [Option.some.injEq, Src.PrimResult.nat.injEq] at hsemm
        exact hsemm.symm
      subst hmn
      -- the fast block's end jumps to the join
      obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := s5.cur) (by
        show (closeSt s5 _).done.get? s5.cur = _
        simp only [closeSt, NatMap.get?_insert, ↓reduceIte]; rfl))
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hterm
      have hpos : s5.acc.length = lb.body.size := by
        rw [← Array.length_toList, hbody]; try simp
      have hj := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ2)
        (ρ' := ρ2.insert x (UInt64.ofNat (2 * m + 1))) (vals := [UInt64.ofNat (2 * m + 1)])
        hF hlb hpos hterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hr2]) hjlb
        (by simp [hjp, Lir.bindParams])
      have hext : ext = (fun k => ext k + Own.Rc.refsIn k [.lit (.nat m)]) :=
        funext fun k => by simp [Own.Rc.refsIn]
      refine .inl ⟨UInt64.ofNat (2 * m + 1), mem, .lit (.nat m), H0, addresses, bump, slots, lists,
        ρ2.insert x (UInt64.ofNat (2 * m + 1)), _,
        hstar1.trans (hstar2.trans (Lir.star_of_step hj)), by simp, fun y hy hyx => ?_,
        placeNat_small H0 hm, ready.congr_external hext,
        by simp [valueWord, natWord_of_lt hm], fun _ _ _ _ _ => rfl, .inl ⟨hm, rfl⟩,
        .inl ⟨hm, rfl⟩, hS, home⟩
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
      exact hag2 y hy
    · exact slowCase ρ2 _ hag2 (hstar1.trans hstar2)
  · have heven : ∃ w ∈ tws, w &&& 1 = 0 := by
      refine Classical.byContradiction fun hno => hall fun w hw => ?_
      exact (and_one_cases w).resolve_left fun h0 => hno ⟨w, hw, h0⟩
    exact slowCase ρ1 0 (fun y hy => hkeep1 y (Nat.lt_of_lt_of_le hy hle2)) (heven1 heven)

/-! ## The operands left out of the tag test -/

theorem mem_of_evalArgs {ρ : Lir.Env} :
    ∀ {ts : List Lir.Arg} {tws : List Word}, Lir.evalArgs ρ ts = some tws →
      ∀ {a : Lir.Arg} {w : Word}, a ∈ ts → a.eval ρ = some w → w ∈ tws
  | [], _, _, _, _, ha, _ => by cases ha
  | b :: ts, tws, h, a, w, ha, hw => by
    simp only [Lir.evalArgs_cons] at h
    cases hb : b.eval ρ with
    | none => simp [hb] at h
    | some wb =>
      cases hts : Lir.evalArgs ρ ts with
      | none => simp [hb, hts] at h
      | some ws =>
        simp only [hb, hts, Option.bind_some, Option.some.injEq, bind, pure] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hb] at hw; cases hw; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_of_evalArgs hts ha hw)

/-- **The operands left out of the tag test hold immediates.** Each operand's word represents its
natural (`NatRep`), and each operand is tested (in `ts`) or denotes a natural below `2^63`. Once
every tested word is odd, every operand holds the immediate of its natural. -/
theorem untested_sound {ρ : Lir.Env} {mem : Memory} {ts : List Lir.Arg} {tws : List Word}
    (htsw : Lir.evalArgs ρ ts = some tws) (hodd : ∀ w ∈ tws, w &&& 1 = 1) :
    ∀ {as : List Lir.Arg} {ns : List Nat},
      ListRel (fun a n => ∃ w, a.eval ρ = some w ∧ NatRep mem n w) as ns →
      ListRel (fun a n => a ∈ ts ∨ n < 2 ^ 63) as ns → ImmArgs ρ as ns
  | [], [], .nil, .nil => .nil
  | a :: as, n :: ns, .cons ⟨w, hw, hrep⟩ hr, .cons hc hcr => by
    have hlt : n < 2 ^ 63 := by
      rcases hc with hc | hc
      · exact hrep.odd_iff.mp (hodd w (mem_of_evalArgs htsw hc hw))
      · exact hc
    refine .cons ⟨hlt, ?_⟩ (untested_sound htsw hodd hr hcr)
    rcases hrep with ⟨_, rfl⟩ | ⟨hge, _⟩
    · exact hw
    · omega

/-- The selection `untested` makes, on a list of operands and flags: each operand left out is an
immediate operand or flagged. -/
theorem cover_zip {P : Lir.Arg × Bool → Nat → Prop} {sel : Lir.Arg × Bool → Option Lir.Arg}
    (hsome : ∀ p b, sel p = some b → b = p.1)
    (hnone : ∀ p n, sel p = none → P p n → n < 2 ^ 63) :
    ∀ {as : List Lir.Arg} {ks : List Bool} {ns : List Nat} (L : List Lir.Arg),
      as.length ≤ ks.length → (∀ b ∈ (as.zip ks).filterMap sel, b ∈ L) →
      ListRel P (as.zip ks) ns → ListRel (fun a n => a ∈ L ∨ n < 2 ^ 63) as ns
  | [], _, [], _, _, _, .nil => .nil
  | a :: as, k :: ks, n :: ns, L, hlen, hL, .cons hp hr => by
    refine .cons ?_ (cover_zip hsome hnone L (by simpa using hlen) (fun b hb => hL b ?_) hr)
    · cases hs : sel (a, k) with
      | none => exact .inr (hnone _ _ hs hp)
      | some b =>
        have hb := hsome _ _ hs
        subst hb
        exact .inl (hL _ (by simp [hs]))
    · simp only [List.zip_cons_cons, List.filterMap_cons]
      split <;> simp_all
  | [], _, _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen

/-- **Which operands `untested` leaves out**: for a primitive other than `natBeq`, each operand is
tested, or is an immediate operand, or is flagged known; with operands of those two kinds denoting
naturals below `2^63`, every operand is tested or denotes a natural below `2^63`. -/
theorem untested_cover {op : Lam.Prim} (hop : op ≠ .natBeq) {as : List Lir.Arg}
    {known : List Bool} {ns : List Nat}
    (h : ListRel (fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
        (∀ w, p.1 = .imm w → n < 2 ^ 63))
      (as.zip (known ++ List.replicate as.length false)) ns) :
    ListRel (fun a n => a ∈ Rt.NatCells.untested op as known ∨ n < 2 ^ 63) as ns := by
  have hne : (op == .natBeq) = false := by simpa using hop
  unfold Rt.NatCells.untested
  simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine cover_zip (P := fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
      (∀ w, p.1 = .imm w → n < 2 ^ 63)) ?_ ?_ _ (by simp) (fun b hb => hb) h
  · rintro ⟨a, k⟩ b hs
    cases a <;> cases k <;> simp_all
  · rintro ⟨a, k⟩ n hs ⟨hk, himm⟩
    cases a with
    | imm w => exact himm w rfl
    | v y => cases k <;> simp_all

/-! ## The `natSucc` peel -/

/-- **The `natSucc` peel** (`Rt.NatCells.projCells` of the successor's field of a tagged `y` the
analysis does not mark immediate): `guarded … .natPred [.v y] [.v y]` with the projection as fast
leaf, taken on successors (`pre`: the natural is `k + 1`). With `y` holding the word of `n + 1`
(`NatRep`) and `natPred`'s entry satisfying `EntryOk`, the run reaches the join with `x` holding a
word of `n`, as in `guarded_entry_star`, or stops with `.heap`. -/
theorem projCells_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {x y : VReg} {c : Key.CtorKey} {i : Nat} {st st' : St}
    (hrun : (Rt.NatCells.projCells f R x y c i).run st = .ok ((), st'))
    (hsucc : R.base.known.natSucc = some c) (himmy : R.immVar f y = false)
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {g inc uq p : Nat} (hg : R.slow.entry .natPred = some g) (hi : R.slow.inc = some inc)
    (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hentry : EntryOk lp g .natPred)
    (hfast : FastLeaf lp ctx fn off C .natPred [.v y] (fun ns => ∃ k, ns = [k + 1])
      (fun _ r => proj f R.base r y c i))
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    {v : Own.RVal} {n : Nat} {wy : Word}
    (hy : ρ[y]? = some wy) (hcw : CellWord addresses S v wy) (hrep : NatRep mem (n + 1) wy)
    (hyf : y < st.fresh) (hdup : Own.Rc.CanDup H0 v) (hns : v.natIn H0 = some (n + 1))
    (hHok : Own.Rc.HeapOk H0)
    (ready : UnifiedAllocatorReady H0 addresses mem ext ctx base bump limit slots lists)
    (hS : StaticNatCells mem S) (home : StaticHome slots S) (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ z, z < st.fresh → z ≠ x → ρj[z]? = ρ[z]?) ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      UnifiedAllocatorReady H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r]) ctx base
        bump'' limit slots'' lists'' ∧
      valueWord addresses'' r = some uw ∧
      (∀ k rc m b, H0.cell? k = some (.live rc m b) → addresses'' k = addresses k) ∧
      NatRep mem'' n uw ∧
      ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n) ∧
      StaticNatCells mem'' S ∧ StaticHome slots'' S) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
      (.resource .heap) := by
  have hcond : (R.base.known.natSucc == some c && !R.immVar f y) = true := by
    simp [hsucc, himmy]
  simp only [Rt.NatCells.projCells, hcond, ↓reduceIte] at hrun
  have hreads : ∀ a ∈ [Lir.Arg.v y], ArgReads st.fresh a := by
    intro a ha z hz
    simp only [List.mem_singleton] at ha
    subst ha
    cases hz
    exact hyf
  have hns' : Own.Plain.natArgsIn H0 [v] = some [n + 1] := by
    simp [Own.Plain.natArgsIn, hns]
  exact guarded_entry_star hF hH hrun hC hl ho hg hi hu hwrap hp hok huq hentry hfast
    (.cons ⟨wy, hy, hcw⟩ .nil) hreads hreads (tws := [wy]) (by simp [Lir.Arg.eval, hy])
    (fun hall => untested_sound (ts := [.v y]) (by simp [Lir.Arg.eval, hy]) hall
      (.cons ⟨wy, by simp [Lir.Arg.eval, hy], hrep⟩ .nil) (.cons (.inl (by simp)) .nil))
    (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact hdup) hns'
    (by simp [Lam.Prim.sem, Src.PrimOp.eval2]) ⟨n, rfl⟩ hHok ready hS home rest

end IxCC.Cfg.Rc.Proof.Array.Cells
