import IxCC.Cfg.Rc.Proof.Array.CellsSlowEdge

/-! # `natPow` in the cell layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

With a library entry, `Rt.NatCells.primCells` lowers `natPow` to its slow block alone: the open
block jumps to it and the result joins in the destination. The power has no fast path on
immediates (its runtime procedure fails on overflow), so every execution calls the entry. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- The lowering state after `primCells` of `natPow` with an entry: the join at `st.next`, the
slow block at `st.next + 1` (`slowSt`), the open block closed on a jump to it, and the join open
with parameter `x`. -/
def powSt (st : St) (inc g uq : Nat) (as : List Lir.Arg) (x : VReg) : St :=
  { closeSt (slowSt { st with next := st.next + 1 } inc g uq as st.next)
      (.jump (loc (st.next + 1))) with
    cur := st.next, params := [x], acc := [] }

theorem primCells_pow_run {f : Fir.FunId} {T : Tables} {Sl : Rt.NatCells.NatSlow} {bad : M Nat}
    {x : VReg} {as : List Lir.Arg} {known : List Bool} {g inc uq : Nat}
    (hg : Sl.entry .natPow = some g) (hi : Sl.inc = some inc) (hu : Sl.unique = some uq)
    (st : St) :
    (Rt.NatCells.primCells f T Sl bad x .natPow as known).run st =
      .ok ((), powSt st inc g uq as x) := by
  simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, hg, Option.isSome_some, Bool.and_self, beq_self_eq_true]
  refine run_bind_of (newLabel_run st) ?_
  refine run_bind_of (slowBlock_run Sl .natPow as st.next hg hi hu _) ?_
  rfl

/-- **`natPow` with an entry** (`Rt.NatCells.primCells … .natPow`, the entry `g` satisfying
`EntryOk`): from the open block, with the operands `as` holding the values `vs` (naturals `ns`)
of the heap `H0`, the run reaches the join with `x` holding a word `uw` of the power `n`: the heap
is the model's placement of `n` on `H0` (`Own.Plain.placeNat`), `uw` is the immediate below
`2^63` or a fresh leaf cell of one reference, and addresses of `H0`'s live cells, the registers
below `st.fresh` other than `x` and the static cells are kept, each in its reserved slot. Or the
run stops with `.heap`. -/
theorem primCells_pow_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} {Sl : Rt.NatCells.NatSlow} {bad : M Nat} {x : VReg} {as : List Lir.Arg}
    {known : List Bool} {st st' : St}
    (hrun : (Rt.NatCells.primCells f T Sl bad x .natPow as known).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {g inc uq p : Nat} (hg : Sl.entry .natPow = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hentry : EntryOk lp g .natPow)
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    {vs : List Own.RVal} {ns : List Nat} {n : Nat}
    (hargs : ListRel (SlowArg ρ addresses S) as vs) (hreads : ∀ a ∈ as, ArgReads st.fresh a)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : Lam.Prim.natPow.sem ns = some (.nat n)) (hHok : Own.Rc.HeapOk H0)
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
  rw [primCells_pow_run hg hi hu st] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl⟩ := hrun
  have hcur := hl.cur
  have hdone : ∀ {j : Nat} {b : PBlock}, st.done.get? j = some b → j < st.next := hl.done
  let s1 : St := { st with next := st.next + 1 }
  let s2 := slowSt s1 inc g uq as st.next
  have ho2 : Open s2 := by
    show (st.done.insert (st.next + 1) _).get? st.cur = none
    rw [NatMap.get?_insert, ite_eq_right (by omega)]
    exact ho
  have hg2 : Grows s2 (powSt st inc g uq as x) := {
    next := Nat.le_refl _
    fresh := Nat.le_refl _
    done := (grows_close ho2 _).done
    cur := fun _ => .inr ⟨_, by
      show ((s2.done.insert s2.cur _).get? s2.cur) = _
      rw [NatMap.get?_insert, ite_eq_left rfl], rfl, List.prefix_refl _⟩ }
  have hC2 : Ext C s2 := hg2.ext hC
  -- the closed block jumps to the slow block
  obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := st.cur) (b :=
    { params := s2.params, body := s2.acc.reverse, term := .jump (loc (st.next + 1)) }) (by
    show ((s2.done.insert s2.cur _).get? st.cur) = _
    rw [NatMap.get?_insert, ite_eq_left (show st.cur = s2.cur from rfl)]))
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  obtain ⟨sb, hsb, hsbp, -, -⟩ := blockAt hH (hC2.done (j := st.next + 1) (by
    show (st.done.insert (st.next + 1) _).get? (st.next + 1) = _
    rw [NatMap.get?_insert, ite_eq_left rfl]))
  have hpos : st.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; show st.acc.length = st.acc.reverse.length; simp
  have h1 := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ) (ρ' := ρ)
    (vals := []) hF hlb hpos hterm.symm (by simp) hsb (by simp [hsbp, Lir.bindParams])
  have hf1 : decide ((⟨off + (st.next + 1), []⟩ : Lir.Edge).target ≤ off + st.cur) = false := by
    simp only [decide_eq_false_iff_not]; show ¬ (off + (st.next + 1) ≤ off + st.cur); omega
  rw [hf1] at h1
  have hjmp : Sem.Star (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) 0
      (Lir.atState mem ctx fn (off + (st.next + 1)) 0 ρ rest) := Lir.star_of_step h1
  -- the join
  obtain ⟨jb, hjb, hjbp, -⟩ := hC.cur (by
    show ((s2.done.insert s2.cur _).get? st.next) = none
    rw [NatMap.get?_insert, ite_eq_right (by show ¬ st.next = st.cur; omega)]
    show (st.done.insert (st.next + 1) _).get? st.next = none
    rw [NatMap.get?_insert, ite_eq_right (by omega)]
    cases h : st.done.get? st.next with
    | none => rfl
    | some b => have := hdone h; omega)
  obtain ⟨jlb, hjlb, hjlbp, -, -⟩ := blockAt hH hjb
  have hspec := slowBlock_spec (ctx := ctx) hF hH (slowBlock_run Sl .natPow as st.next hg hi hu s1)
    hC2 hg hi hu hwrap hp hok huq hentry hjlb (by rw [hjlbp, hjbp]; rfl) hargs hreads hdup hns hsem
    hHok ready hS home rest
  rcases hspec with ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', ρj, c, hstar,
      hx, hkeep, rest'⟩ | ⟨c, hreach⟩
  · exact .inl ⟨uw, mem'', r, H'', addresses'', bump'', slots'', lists'', ρj, c,
      by have h := hjmp.trans hstar; rw [Nat.zero_add] at h; exact h, hx, hkeep, rest'⟩
  · refine .inr ⟨c, fun clock => ?_⟩
    have := Sem.Reaches.star hjmp (hreach clock)
    simpa using this

end IxCC.Cfg.Rc.Proof.Array.Cells
