import IxCC.Cfg.Rc.Proof.Array.CellsGuarded
import IxCC.Cfg.Rc.Proof.Array.CellsCompareRaw

/-! # A tag-tested decision with a slow edge (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Execution of `Rt.NatCells.guarded` for a decision (`natBeq`, `natBle`, `natBlt`) with a library
entry: as `guarded_entry_star`, but the fast leaf (`FastLeafDec`) and the entry (`EntryDecOk`)
deliver the word of a `Bool` constructor (`Rt.Lower.Tables.bools`), and the heap is unchanged.

The fast leaf's precondition is a predicate on the registers, the memory and the operands'
naturals, so that `natBeq` with an operand known to be an immediate, whose tag test is empty
(`Rt.NatCells.untested`), can run its word compare on an operand that may be a cell: an odd
word never equals an even one (`beq_word_iff`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The model's decision -/

/-- **The model's decision at `Heap true`**: a primitive whose operands hold the naturals `ns`
with `op.sem ns = some (.bool b)` leaves the heap unchanged and binds a constant constructor whose
word is `t` when `b` holds and `e` otherwise. -/
theorem evalPrim_bool_word {T : Rt.Lower.Tables} (hT : BoolsOk T) {t e : Word}
    (hte : T.bools = some (t, e)) {H H' : Own.Heap true} {op : Lam.Prim} {vs : List Own.RVal}
    {ns : List Nat} {b : Bool} (hns : Own.Plain.natArgsIn H vs = some ns)
    (hsem : op.sem ns = some (.bool b)) {v : Own.RVal}
    (hev : Own.Plain.evalPrim (ownTables T) H op vs = .ok (v, H')) :
    H' = H ∧ (∃ c, v = .ctor0 c) ∧
      ∀ addresses : AddressMap, valueWord addresses v = some (if b then t else e) := by
  simp only [Own.Plain.evalPrim, hns, hsem] at hev
  generalize hk : (if b then (ownTables T).known.boolTrue else (ownTables T).known.boolFalse) = ok
    at hev
  cases ok with
  | none => cases hev
  | some k =>
    cases h0 : Own.ctor0Of (ownTables T) k with
    | none => simp [h0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind] at hev
    | some v0 =>
      simp only [h0, Sem.Result.ofOption, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq,
        Prod.mk.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev
      have hrel := bool_rel (P := []) hT hte (b := b) (v := v0) (by
        show (match (if b then (ownTables T).known.boolTrue else (ownTables T).known.boolFalse) with
          | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
          | none => .stuck) = .ok v0
        rw [hk]
        show Sem.Result.ofOption (Own.ctor0Of (ownTables T) k) = .ok v0
        rw [h0]; rfl)
      unfold Own.ctor0Of at h0
      split at h0
      · split at h0
        · cases h0
          rename_i info _ hfl
          obtain ⟨hw, hcok, hz⟩ := hrel
          have arity : info.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using hz
          exact ⟨rfl, ⟨_, rfl⟩, fun addresses => by
            simp [Rt.Rc.Procs.valueWord, arity, hcok.tag, hw]⟩
        · cases h0
      · cases h0

/-! ## The fast leaf of a decision, as a hypothesis -/

/-- **What `guarded` needs of a decision's fast leaf** `fast` (deciding `op` on the operands `as`
into a register), on registers, memory and naturals satisfying `pre`: as `FastLeaf`, except that
on success the result register holds `t` or `e` (the words of `true` and `false`) as the model's
decision `op.sem ns` says. -/
def FastLeafDec (lp : Lir.Program) (ctx : Word) (fn : Nat) (off : Nat)
    (C : List PBlock) (op : Lam.Prim) (as : List Lir.Arg) (t e : Word)
    (pre : Lir.Env → Memory → List Nat → Prop)
    (fast : Option Nat → VReg → M Unit) : Prop :=
  ∀ (slow : Nat) (r : VReg), Mono (fast (some slow) r) ∧ Fwd (fast (some slow) r) ∧
    ∀ (s s' : St), (fast (some slow) r).run s = .ok ((), s') → Ext C s' → Labels s → Open s →
      r < s.fresh → (∃ b, C[slow]? = some b ∧ b.params = []) →
      (∀ a ∈ as, ArgReads s.fresh a) →
      ∀ (ρl : Lir.Env) (mem : Memory) (rest : List Lir.Frame) (ns : List Nat),
        pre ρl mem ns →
        ∃ ρl' c, (∀ y, y < s.fresh → y ≠ r → ρl'[y]? = ρl[y]?) ∧
          ((∃ b, op.sem ns = some (.bool b) ∧ ρl'[r]? = some (if b then t else e) ∧
              Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) c
                (Lir.atState mem ctx fn (off + s'.cur) s'.acc.length ρl' rest)) ∨
            Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρl rest) c
              (Lir.atState mem ctx fn (off + slow) 0 ρl' rest))

/-! ## `guarded` for a decision with an entry -/

/-- **A tag-tested decision with a library entry** (`Rt.NatCells.guarded` with
`Sl.entry op = some g`, `g` satisfying `EntryDecOk`, the fast leaf satisfying `FastLeafDec`). The
operands `as` hold the values `vs` (naturals `ns`, decided `b` by `op`) of the heap `H0`, and the
model binds `v`; the tested operands `ts` evaluate to the words `tws`, and once all of them are odd
the fast leaf's precondition holds of every register file agreeing with `ρ` below `st.fresh`
(`hpre`). From the open block the run reaches the join with `x` holding the word of `b`'s
constructor, the word of `v`; the model's heap is `H0`, under the allocator invariant, with the
addresses of `H0`'s live cells, the registers below `st.fresh` other than `x` and the static cells
kept, each in its reserved slot. Or the run stops with `.heap`. -/
theorem guarded_dec_entry_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {Sl : Rt.NatCells.NatSlow} {bad : M Nat} {op : Lam.Prim} {as ts : List Lir.Arg} {x : VReg}
    {fast : Option Nat → VReg → M Unit} {st st' : St}
    (hrun : (Rt.NatCells.guarded Sl bad op as ts x fast).run st = .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {tf : ArrStaticFns}
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc tf (.packed .w64)))
    {T : Rt.Lower.Tables} (hT : BoolsOk T) {t e : Word} (hte : T.bools = some (t, e))
    (hentry : EntryDecOk lp g op (ownTables T)) {pre : Lir.Env → Memory → List Nat → Prop}
    (hfast : FastLeafDec lp ctx fn off C op as t e pre fast)
    {ρ : Lir.Env} {H0 H' : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    {S : StaticSet} {vs : List Own.RVal} {ns : List Nat} {b : Bool} {v : Own.RVal}
    (hargs : ListRel (SlowArg ρ addresses S) as vs) (hreads : ∀ a ∈ as, ArgReads st.fresh a)
    (htsr : ∀ a ∈ ts, ArgReads st.fresh a) {tws : List Word}
    (htsw : Lir.evalArgs ρ ts = some tws)
    (hpre : (∀ w ∈ tws, w &&& 1 = 1) →
      ∀ ρ' : Lir.Env, (∀ y, y < st.fresh → ρ'[y]? = ρ[y]?) → pre ρ' mem ns)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.bool b))
    (heval : Own.Plain.evalPrim (ownTables T) H0 op vs = .ok (v, H')) (hHok : Own.Rc.HeapOk H0)
    (ready : UnifiedAllocatorReady H0 addresses mem ext ctx base bump limit slots lists)
    (hS : StaticNatCells mem S) (home : StaticHome slots S) (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some (if b then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      H' = H0 ∧
      UnifiedAllocatorReady H0 addresses' mem' ext ctx base bump' limit slots' lists' ∧
      valueWord addresses' v = some (if b then t else e) ∧
      (∀ k rc m b, H0.cell? k = some (.live rc m b) → addresses' k = addresses k) ∧
      StaticNatCells mem' S ∧ StaticHome slots' S) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
      (.resource .heap) := by
  obtain ⟨hH', hctor, hvw⟩ := evalPrim_bool_word hT hte hns hsem heval
  rw [hH'] at heval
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
      (∃ mem' addresses' bump' slots' lists' ρj c,
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
          (Lir.atState mem' ctx fn (off + st.next) 0 ρj rest) ∧
        ρj[x]? = some (if b then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
        H' = H0 ∧
        UnifiedAllocatorReady H0 addresses' mem' ext ctx base bump' limit slots' lists' ∧
        valueWord addresses' v = some (if b then t else e) ∧
        (∀ k rc m b, H0.cell? k = some (.live rc m b) → addresses' k = addresses k) ∧
        StaticNatCells mem' S ∧ StaticHome slots' S) ∨
      ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
        (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
        (.resource .heap) := by
    intro ρs c0 hag hstar0
    rcases slowBlock_dec_spec (ctx := ctx) hF hH h3' hC2 hg hi hu hwrap hp huq hentry hjlb hjp
        (slowArgs_agree hag hreads hargs) hreads hdup heval hctor hHok ready hS home rest with
      ⟨uw, mem', addresses', bump', slots', lists', ρj, c, hstar, hx, hkeep, ready', hvw', haddr,
        hS', home'⟩ | ⟨c, hreach⟩
    · have huw : uw = if b then t else e := by
        rw [hvw addresses'] at hvw'
        exact (Option.some.inj hvw').symm
      subst huw
      exact .inl ⟨mem', addresses', bump', slots', lists', ρj, _, hstar0.trans hstar, hx,
        fun y hy hyx => (hkeep y hy hyx).trans (hag y hy), hH', ready', hvw', haddr, hS', home'⟩
    · refine .inr ⟨c + c0, fun clock => ?_⟩
      rw [← Nat.add_assoc]
      exact Sem.Reaches.star hstar0 (hreach clock)
  -- the tag test
  obtain ⟨ρ1, hkeep1, hodd1, heven1⟩ := tagTest_star (ctx := ctx) (mem := mem) (rest := rest)
    hF hH h5 hC3 hl2 ho2 (show st.cur < st.next + 1 by omega) hslowC
    (fun a ha y hy => Nat.lt_of_lt_of_le (htsr a ha y hy) hle2) htsw
  by_cases hall : ∀ w ∈ tws, w &&& 1 = 1
  · have hstar1 := hodd1 hall
    have hpre1 : pre ρ1 mem ns := hpre hall ρ1 fun y hy => hkeep1 y (Nat.lt_of_lt_of_le hy hle2)
    obtain ⟨ρ2, c2, hkeep2, hres⟩ := hspec _ _ h9 hC5 hl4 ho4 (Nat.lt_succ_self _) hslowC
      (fun a ha y hy => Nat.lt_of_lt_of_le (hreads a ha y hy)
        (Nat.le_trans hf3' (Nat.le_succ _)))
      ρ1 mem rest ns hpre1
    have hag2 : ∀ y, y < st.fresh → ρ2[y]? = ρ[y]? := fun y hy => by
      rw [hkeep2 y (Nat.lt_of_lt_of_le hy (Nat.le_trans hf3' (Nat.le_succ _)))
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le hy hf3')), hkeep1 y (Nat.lt_of_lt_of_le hy hle2)]
    rcases hres with ⟨bb, hsemb, hr2, hstar2⟩ | hstar2
    · rw [hsem] at hsemb
      simp only [Option.some.injEq, Src.PrimResult.bool.injEq] at hsemb
      subst hsemb
      -- the fast block's end jumps to the join
      obtain ⟨lb, hlb, -, hbody, hterm⟩ := blockAt hH (hC.done (j := s5.cur) (by
        show (closeSt s5 _).done.get? s5.cur = _
        simp only [closeSt, NatMap.get?_insert, ↓reduceIte]; rfl))
      simp only [resolveTerm, resolveEdge, resolveTgt, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at hterm
      have hpos : s5.acc.length = lb.body.size := by
        rw [← Array.length_toList, hbody]; try simp
      have hj := Lir.jump_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρ2)
        (ρ' := ρ2.insert x (if b then t else e)) (vals := [if b then t else e])
        hF hlb hpos hterm.symm (by simp [Lir.evalArgs, Lir.Arg.eval, hr2]) hjlb
        (by simp [hjp, Lir.bindParams])
      refine .inl ⟨mem, addresses, bump, slots, lists, ρ2.insert x (if b then t else e), _,
        hstar1.trans (hstar2.trans (Lir.star_of_step hj)), by simp, fun y hy hyx => ?_,
        hH', ready, hvw addresses, fun _ _ _ _ _ => rfl, hS, home⟩
      rw [Lir.env_insert_ne _ _ (Ne.symm hyx)]
      exact hag2 y hy
    · exact slowCase ρ2 _ hag2 (hstar1.trans hstar2)
  · have heven : ∃ w ∈ tws, w &&& 1 = 0 := by
      refine Classical.byContradiction fun hno => hall fun w hw => ?_
      exact (and_one_cases w).resolve_left fun h0 => hno ⟨w, hw, h0⟩
    exact slowCase ρ1 0 (fun y hy => hkeep1 y (Nat.lt_of_lt_of_le hy hle2)) (heven1 heven)

/-! ## The fast leaf's precondition from the tag test -/

/-- The operands' words represent their naturals (`NatRep`). -/
def RepArgs (ρ : Lir.Env) (mem : Memory) (as : List Lir.Arg) (ns : List Nat) : Prop :=
  ListRel (fun a n => ∃ w, a.eval ρ = some w ∧ NatRep mem n w) as ns

theorem repArgs_agree {sup : Nat} {ρ ρ' : Lir.Env} {mem : Memory}
    (hag : ∀ y, y < sup → ρ'[y]? = ρ[y]?) :
    ∀ {as : List Lir.Arg} {ns : List Nat}, (∀ a ∈ as, ArgReads sup a) →
      RepArgs ρ mem as ns → RepArgs ρ' mem as ns
  | [], [], _, .nil => .nil
  | a :: as, _ :: _, h, .cons ⟨w, hw, hr⟩ hrs =>
    .cons ⟨w, by rw [arg_eval_agree hag (h a List.mem_cons_self), hw], hr⟩
      (repArgs_agree hag (fun b hb => h b (List.mem_cons_of_mem _ hb)) hrs)

/-- The precondition of `natBeq`'s fast leaf: the operands' words represent their naturals, and
one of the naturals is below `2^63` (its word an immediate). -/
def BeqArgs (as : List Lir.Arg) (ρ : Lir.Env) (mem : Memory) (ns : List Nat) : Prop :=
  RepArgs ρ mem as ns ∧ ∃ n ∈ ns, n < 2 ^ 63

/-- **Words decide equality once one natural is an immediate**: two immediates are equal exactly
when their naturals are, and an immediate (odd) never equals a cell's address (even), whose
natural is from `2^63` on. -/
theorem beq_word_iff {mem : Memory} {na nb : Nat} {wa wb : Word} (ha : NatRep mem na wa)
    (hb : NatRep mem nb wb) (hsmall : na < 2 ^ 63 ∨ nb < 2 ^ 63) : wa = wb ↔ na = nb := by
  rcases ha with ⟨hla, rfl⟩ | ⟨hga, hva⟩ <;> rcases hb with ⟨hlb, rfl⟩ | ⟨hgb, hvb⟩
  · exact natWord_eq_iff (natWord_of_lt hla) (natWord_of_lt hlb)
  · have hodd : UInt64.ofNat (2 * na + 1) &&& 1 = 1 :=
      IxCC.Rt.BigNat.natWord_low_bit (natWord_of_lt hla)
    have heven : wb &&& 1 = 0 := (NatRep.even_iff (.inr ⟨hgb, hvb⟩)).mpr hgb
    refine ⟨fun h => ?_, fun h => by omega⟩
    rw [h, heven] at hodd
    exact absurd hodd (by decide)
  · have hodd : UInt64.ofNat (2 * nb + 1) &&& 1 = 1 :=
      IxCC.Rt.BigNat.natWord_low_bit (natWord_of_lt hlb)
    have heven : wa &&& 1 = 0 := (NatRep.even_iff (.inr ⟨hga, hva⟩)).mpr hga
    refine ⟨fun h => ?_, fun h => by omega⟩
    rw [← h, heven] at hodd
    exact absurd hodd (by decide)
  · omega

/-- Operands holding immediates represent their naturals, each below `2^63`. -/
theorem ImmArgs.rep {ρ : Lir.Env} {mem : Memory} :
    ∀ {as : List Lir.Arg} {ns : List Nat}, ImmArgs ρ as ns → RepArgs ρ mem as ns
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨hn, ha⟩ hr => .cons ⟨_, ha, .inl ⟨hn, rfl⟩⟩ (ImmArgs.rep hr)

/-- A selection dropping fewer than all entries of a list related to `ns` drops one whose natural
is below `2^63` when every dropped entry's is. -/
theorem exists_small_of_drop {P : Lir.Arg × Bool → Nat → Prop}
    {sel : Lir.Arg × Bool → Option Lir.Arg} (hnone : ∀ p n, sel p = none → P p n → n < 2 ^ 63) :
    ∀ {ps : List (Lir.Arg × Bool)} {ns : List Nat}, ListRel P ps ns →
      (ps.filterMap sel).length < ps.length → ∃ n ∈ ns, n < 2 ^ 63
  | [], [], .nil, h => absurd h (by simp)
  | p :: ps, n :: ns, .cons hp hr, h => by
    cases hs : sel p with
    | none => exact ⟨n, List.mem_cons_self, hnone p n hs hp⟩
    | some b =>
      simp only [List.filterMap_cons, hs, List.length_cons] at h
      obtain ⟨m, hm, hlt⟩ := exists_small_of_drop hnone hr (by omega)
      exact ⟨m, List.mem_cons_of_mem _ hm, hlt⟩

/-- **The tag test of `natBeq`** (`Rt.NatCells.untested .natBeq as known`): each operand's word
represents its natural, an operand flagged known or an immediate operand denotes a natural below
`2^63`. Once every tested word is odd, `natBeq`'s fast-leaf precondition `BeqArgs` holds of every
register file agreeing with `ρ` on the operands' registers: either an operand was left out (it is
an immediate, and the tag test is empty) or every operand is tested. -/
theorem untested_beq_pre {sup : Nat} {ρ : Lir.Env} {mem : Memory} {as : List Lir.Arg}
    {known : List Bool} {ns : List Nat} {tws : List Word} (hne : as ≠ [])
    (hreads : ∀ a ∈ as, ArgReads sup a) (hrep : RepArgs ρ mem as ns)
    (hk : ListRel (fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
        (∀ w, p.1 = .imm w → n < 2 ^ 63))
      (as.zip (known ++ List.replicate as.length false)) ns)
    (htsw : Lir.evalArgs ρ (Rt.NatCells.untested .natBeq as known) = some tws) :
    (∀ w ∈ tws, w &&& 1 = 1) →
      ∀ ρ' : Lir.Env, (∀ y, y < sup → ρ'[y]? = ρ[y]?) → BeqArgs as ρ' mem ns := by
  intro hodd ρ' hag
  refine ⟨repArgs_agree hag hreads hrep, ?_⟩
  have hsome : ∀ (p : Lir.Arg × Bool) (b : Lir.Arg),
      (match p with
        | (a, k) => match a with
          | .imm _ => none
          | _ => if k then none else some a) = some b → b = p.1 := by
    rintro ⟨a, k⟩ b hs
    cases a <;> cases k <;> simp_all
  have hnone : ∀ (p : Lir.Arg × Bool) n,
      (match p with
        | (a, k) => match a with
          | .imm _ => none
          | _ => if k then none else some a) = none →
      ((p.2 = true → n < 2 ^ 63) ∧ (∀ w, p.1 = .imm w → n < 2 ^ 63)) → n < 2 ^ 63 := by
    rintro ⟨a, k⟩ n hs ⟨hk', himm⟩
    cases a with
    | imm w => exact himm w rfl
    | v y => cases k <;> simp_all
  have hzl : (as.zip (known ++ List.replicate as.length false)).length = as.length := by
    simp
  unfold Rt.NatCells.untested at htsw
  simp only [beq_self_eq_true, Bool.true_and] at htsw
  split at htsw
  · rename_i hlt
    try simp only [decide_eq_true_eq] at hlt
    refine exists_small_of_drop ?_ hk (Nat.lt_of_lt_of_eq hlt hzl.symm)
    rintro ⟨a, k⟩ n hs ⟨hk', himm⟩
    cases a with
    | imm w => exact himm w rfl
    | v y => cases k <;> simp_all
  · have hcov := cover_zip (P := fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
        (∀ w, p.1 = .imm w → n < 2 ^ 63)) hsome hnone _ (by simp) (fun b hb => hb) hk
    have himm := untested_sound htsw hodd hrep hcov
    cases as with
    | nil => exact absurd rfl hne
    | cons a as =>
      cases himm with
      | cons h _ => exact ⟨_, List.mem_cons_self, h.1⟩

/-- **The tag test of any other primitive** (`op ≠ natBeq`): under the same premises, once every
tested word is odd every operand holds the immediate of its natural (`ImmArgs`), in every
register file agreeing with `ρ` on the operands' registers. -/
theorem untested_imm_pre {sup : Nat} {ρ : Lir.Env} {mem : Memory} {op : Lam.Prim}
    (hop : op ≠ .natBeq) {as : List Lir.Arg} {known : List Bool} {ns : List Nat}
    {tws : List Word} (hreads : ∀ a ∈ as, ArgReads sup a) (hrep : RepArgs ρ mem as ns)
    (hk : ListRel (fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
        (∀ w, p.1 = .imm w → n < 2 ^ 63))
      (as.zip (known ++ List.replicate as.length false)) ns)
    (htsw : Lir.evalArgs ρ (Rt.NatCells.untested op as known) = some tws) :
    (∀ w ∈ tws, w &&& 1 = 1) →
      ∀ ρ' : Lir.Env, (∀ y, y < sup → ρ'[y]? = ρ[y]?) → ImmArgs ρ' as ns := fun hodd _ hag =>
  immArgs_agree hag hreads (untested_sound htsw hodd hrep (untested_cover hop hk))

end IxCC.Cfg.Rc.Proof.Array.Cells
