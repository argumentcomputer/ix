import IxCC.Cfg.Rc.Proof.Array.CellsPrimGuard
import IxCC.Cfg.Rc.Proof.Array.CellsPrimGates
import IxCC.Cfg.Rc.Proof.Array.CellsCtlFused
import IxCC.Cfg.Rc.Proof.Array.CellsStepArg
import IxCC.Cfg.Rc.Proof.Array.CellsStepWord

/-! # The `Nat` primitive step of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsCursor.step_prim`: at a `CellsCursor` whose next instruction is `x := op as` for a `Nat`
primitive `op`, the machine runs the instruction's code (or none, for a comparison fused into the
block's switch) and reaches a cursor past it with the register relation, the slow-heap step, the
fused comparison's evaluation (`FusedDoneCells`) and a tested switch's word (`TestedWord`); or
it stops with heap exhaustion.

* `instrRaw_prim_sim_guarded`, `instrRaw_prim_sim_guarded'`: the primitive simulation with the
  Boolean words of the tables required only at a comparison.
* `instrRaw_prim_true`: the lowering of a `Nat` primitive whose operands evaluate never closes the
  code with `natOverflow` (it reports `true`), given a leaf allocator and a raw result that fits.
* `cells_rawLowered_nat'`, `cells_htag64_tagged`: the tagged path of a non-comparison is not
  `rawLowered`, with no premise on the operands' wideness. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The tagged path of a non-comparison -/

/-- An operand `wideOperand` flags in tables `R` is `wideArg` at a layout `L` with `R`'s widths,
under register shapes `S` whose registers below `2^64` `R.below64` lists. -/
theorem wideArg_of_wideOperand {R : Rt.NatCells.CellTables} {L : Raw.ArrLayout}
    {S : NatMap Shape.Shape} {f : Nat} (hvw : ∀ y, R.varWidth f y = L.varWidth f y)
    (hb : ∀ y, NatCells.below64 S y = true → R.below64 f y = true) :
    ∀ {a : Fir.Arg}, R.wideOperand f a = true → NatCells.wideArg L S f a = true
  | .var y, h => by
    simp only [Rt.NatCells.CellTables.wideOperand, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hw, -⟩, hr⟩ := h
    have hb' : NatCells.below64 S y = false := by
      cases hs : NatCells.below64 S y with
      | false => rfl
      | true =>
        have := hb y hs
        rw [hr] at this
        cases this
    have hw' : ((L.vars.getD f .leaf).get? y).isSome = false := by
      have hl : L.varWidth f y = (L.vars.getD f .leaf).get? y := rfl
      rw [hvw, hl] at hw
      cases hg : (L.vars.getD f .leaf).get? y with
      | none => rfl
      | some w => rw [hg] at hw; cases hw
    simp only [NatCells.wideArg, hw', hb', Bool.not_false, Bool.and_self]
  | .lit (.nat n), h => by
    simpa only [Rt.NatCells.CellTables.wideOperand, NatCells.wideArg] using h
  | .lit (.str _), h => by simp [Rt.NatCells.CellTables.wideOperand] at h
  | .erased, h => by simp [Rt.NatCells.CellTables.wideOperand] at h

/-- `wideArg_of_wideOperand` for the cells tables at the register shapes of `f`'s source
function. -/
theorem cells_wideArg_of_wideOperand {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f : Nat} {sfd : Fir.Fun}
    (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd) {a : Fir.Arg}
    (h : (cellsTablesOf F P pairs slow).wideOperand f a = true) :
    NatCells.wideArg (cellsL F P) (NatCells.regShapes (cellsL F P) f sfd) f a = true :=
  wideArg_of_wideOperand (cellsTablesOf_varWidth F P pairs slow f)
    (fun y hy => cells_below64_of_regShapes hFinv hsfd (by rwa [regShapes_cellsL] at hy)) h

/-- **A non-comparison `instrRaw` lowers tagged is not `rawLowered`**: `rawNat64` and
`rawLowered` test the same result width and operation, and every operand `rawNat64` finds wide
is wide for `rawLowered` (`cells_wideArg_of_wideOperand`). -/
theorem cells_rawLowered_nat' {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {sfd : Fir.Fun} {op : Lam.Prim}
    {as : List Fir.Arg} (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd)
    (hnc : ∀ c a b, compareOf op = some c → as ≠ [a, b])
    (hr : (cellsTablesOf F P pairs slow).rawNat64 f x op as = false) :
    NatCells.rawLowered (cellsL F P) (NatCells.regShapes (cellsL F P) f sfd) f x op as =
      false := by
  rw [rawLowered_nonCompare hnc]
  have hr' : (((cellsTablesOf F P pairs slow).varWidth f x).isSome &&
      Rt.LowerRaw.isNatRaw64 op as &&
      !as.any ((cellsTablesOf F P pairs slow).wideOperand f)) = false := hr
  rw [cellsTablesOf_varWidth] at hr'
  simp only [Raw.ArrLayout.varWidth] at hr'
  cases hx : (((cellsL F P).vars.getD f .leaf).get? x).isSome <;>
    cases hn : Rt.LowerRaw.isNatRaw64 op as <;> simp only [hx, hn, Bool.false_and,
      Bool.true_and] at hr' ⊢
  cases hw : as.any (NatCells.wideArg (cellsL F P) (NatCells.regShapes (cellsL F P) f sfd) f) with
  | true => rfl
  | false =>
    exfalso
    have hw' : as.any ((cellsTablesOf F P pairs slow).wideOperand f) = false := by
      rw [List.any_eq_false] at hw ⊢
      intro a ha hwa
      exact hw a ha (cells_wideArg_of_wideOperand hFinv hsfd hwa)
    rw [hw'] at hr'
    cases hr'

/-- **`htag64` guarded by the tagged path**, from the word-boxing check at the register shapes of
`f`'s source function, the operand facts `hopd` and `NatMap.Inv F.funs`. -/
theorem cells_htag64_tagged {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {sfd : Fir.Fun} {op : Lam.Prim}
    {as : List Fir.Arg} {H : Own.Heap true} {ρ : Own.Env}
    (hbox : NatCells.BoxInstrOk (cellsTablesOf F P pairs slow).toRawTables (cellsL F P)
      (NatCells.regShapes (cellsL F P) f sfd) (cellsW F P) f (.bind x (.fir (.prim op as))))
    (hop : Rt.NatCells.isNatPrim op = true)
    (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd)
    (hopd : ∀ y u, .var y ∈ as → ρ.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) wy) :
    (cellsTablesOf F P pairs slow).rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        (cellsTablesOf F P pairs slow).rawCompare f a b = false) →
      ∀ y u, .var y ∈ as → (cellsTablesOf F P pairs slow).varWidth f y = some .w64 →
        ρ.get? y = some u → ∀ k, u.natIn H = some k → k < 2 ^ 63 := by
  intro hr hcmp
  refine cells_htag64 hbox hop ?_ hopd
  by_cases hpair : ∃ c a b, compareOf op = some c ∧ as = [a, b]
  · obtain ⟨c, a, b, hc, rfl⟩ := hpair
    exact cells_rawLowered_compare hFinv hsfd hc (hcmp a b rfl (by simp [hc]))
  · exact cells_rawLowered_nat' hFinv hsfd (fun c a b hc has => hpair ⟨c, a, b, hc, has⟩) hr

/-! ## The primitive simulation with guarded Boolean words -/

/-- `instrRaw_prim_sim` with the Boolean words of the tables (`R.base.bools`) required only when
`op` is a comparison. -/
theorem instrRaw_prim_sim_guarded {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    (hT : BoolsOk R.base)
    (hbools : (compareOf op).isSome = true → ∃ te ee : Word, R.base.bools = some (te, ee))
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    (hentry : (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R.rawCompare f a b = false) →
      R.rawNat64 f x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp ta (.packed .w64)) (halloc : R.leafAlloc = some ta.alloc)
    {addresses : AddressMap} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (htag64 : R.rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true → R.rawCompare f a b = false) →
      ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hcmpx : (compareOf op).isSome = true → R.varWidth f x = none)
    (hb64 : ∀ y u k, .var y ∈ as → R.below64 f y = true → fr.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    (hfit : ∀ w, R.varWidth f x = some w → ∀ k, v.natIn H' = some k → k < w.size ∧ k < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' ∧
      (∀ rs, CellsEnvRel R W fd addresses' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      (R.varWidth f x = none → ∃ w, ρl'[x]? = some w ∧ CellWord addresses' v w)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  cases hc : compareOf op with
  | some cnd =>
    obtain ⟨te, ee, hte⟩ := hbools (by simp [hc])
    have hxw := hcmpx (by simp [hc])
    obtain ⟨vs, ns, res, hvs, hns, hsem, -⟩ := evalRhs_natPrim_args hop heval
    have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
    obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
    have hlen := natArgs_length hvs hns
    obtain ⟨a, b, rfl⟩ : ∃ a b, as = [a, b] := by
      match as, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    cases hraw : R.rawCompare f a b with
    | true =>
      obtain ⟨-, ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ := instrRaw_cmpRaw_sim hF hH hfun
        hdefs hb hi hc hraw hxw hrun hC hl ho hsup hx hT hte hfn rel himmT hlive heval
        (fun y u k hy => hb64 y u k (by rcases hy with h | h <;> simp [h])) inv rest
      exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
        fun _ => ⟨w, hxr, hcw⟩⟩
    | false =>
      have h64 : R.rawNat64 f x op [a, b] = false := rawNat64_of_compareOf hc
      have hcg : ∀ a' b', [a, b] = [a', b'] → (compareOf op).isSome = true →
          R.rawCompare f a' b' = false := fun a' b' h _ => by
        simp only [List.cons.injEq, and_true] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hraw
      have hfold : Rt.NatCells.litFold op [a, b] = none := litFold_of_compareOf hc [a, b]
      rcases instrRaw_cmpTagged_sim hF hH hfun hdefs hb hi hc hraw hxw hrun hC hl ho hsup hx hgcd
          hT hte hcover (hentry hcg h64 hfold) hinc hu hwrap hp huq hfn rel himmT hlive heval hdup
          hlocs (htag64 h64 hcg) inv rest with
        ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ | hheap
      · exact .inl ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep,
          fun _ => ⟨w, hxr, hcw⟩⟩
      · exact .inr hheap
  | none =>
    have hcg : ∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R.rawCompare f a b = false := fun _ _ _ h => by simp [hc] at h
    cases hxw : R.varWidth f x with
    | none =>
      have h64 : R.rawNat64 f x op as = false := by
        simp [Rt.NatCells.CellTables.rawNat64, hxw]
      cases hfold : Rt.NatCells.litFold op as with
      | some m =>
        rcases instrRaw_foldTagged_sim hF hH hfun hdefs hb hi hc hxw hfold hrun hC ho hsup hx hfa
            halloc hnat hfn rel heval hlocs inv rest with
          ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ | hheap
        · exact .inl ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep,
            fun _ => ⟨w, hxr, hcw⟩⟩
        · exact .inr hheap
      | none =>
        rcases instrRaw_natTagged_sim hF hH hfun hdefs hb hi hop hc hxw hfold hrun hC hl ho hsup
            hx hgcd hcover (hentry hcg h64 hfold) hinc hu hwrap hp hok huq hnat hfn rel himmT hlive
            heval hdup hlocs
            (htag64 h64 hcg) inv rest with
          ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep, w, hxr, hcw⟩ | hheap
        · exact .inl ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep,
            fun _ => ⟨w, hxr, hcw⟩⟩
        · exact .inr hheap
    | some w =>
      cases h64 : R.rawNat64 f x op as with
      | true =>
        obtain ⟨ρl', c, hstar, hss, hrel, hkeep⟩ := instrRaw_natRaw64_sim hF hH hfun hdefs hb hi
          hop hc hxw h64 hrun hC hl ho hsup hx hfn rel himmT hlive heval hb64
          (hfit w hxw) inv rest
        exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
          fun h => by simp at h⟩
      | false =>
        cases hfold : Rt.NatCells.litFold op as with
        | some m =>
          obtain ⟨ρl', c, hstar, hss, hrel, hkeep⟩ := instrRaw_foldRaw_sim hF hH hfun hdefs hb hi
            hc hxw h64 hfold hrun hC ho hsup hx hfn rel heval (hfit w hxw) inv rest
          exact .inl ⟨mem, addresses, bump, slots, lists, ρl', c, hstar, hss, hrel, hkeep,
            fun h => by simp at h⟩
        | none =>
          rcases instrRaw_natRawDst_sim hF hH hfun hdefs hb hi hop hc hxw h64 hfold hrun hC hl ho
              hsup hx hgcd hcover (hentry hcg h64 hfold) hinc hu hwrap hp hok huq hnat hfn rel
              himmT hlive heval hdup
              hlocs (htag64 h64 hcg) (hfit w hxw) inv rest with
            ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep⟩ | hheap
          · exact .inl ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep,
              fun h => by simp at h⟩
          · exact .inr hheap

/-- `instrRaw_prim_sim_guarded` with the result bound read off the layout (`keepsRaw`), as
`instrRaw_prim_sim'`. -/
theorem instrRaw_prim_sim_guarded' {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {P : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W f fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {blk : Cfg.Block} (hb : blk ∈ fd.blocks) {x : VReg} {op : Lam.Prim} {as : List Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.prim op as)) ∈ blk.body)
    (hop : Rt.NatCells.isNatPrim op = true) {st st' : St}
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (true, st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) {bound : Nat} (hsup : bound ≤ st.fresh)
    (hx : x < bound) (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd)
    (hT : BoolsOk R.base)
    (hbools : (compareOf op).isSome = true → ∃ te ee : Word, R.base.bools = some (te, ee))
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    (hentry : (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R.rawCompare f a b = false) →
      R.rawNat64 f x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp ta (.packed .w64)) (halloc : R.leafAlloc = some ta.alloc)
    {addresses : AddressMap} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (htag64 : R.rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true → R.rawCompare f a b = false) →
      ∀ y u, .var y ∈ as → R.varWidth f y = some .w64 → fr.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hcmpx : (compareOf op).isSome = true → R.varWidth f x = none)
    (hb64 : ∀ y u k, .var y ∈ as → R.below64 f y = true → fr.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    {cert : Fir.Shape.ShapeCert} {σx : Shape.Shape} {wv : Fir.Val}
    (hkeeps : ∀ w, R.varWidth f x = some w → NatCells.keepsRaw w σx (W.mem f x) = true)
    (hden : Own.Proof.Den H' v wv) (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σx wv)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' ρl' c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρl' rest) ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' ∧
      (∀ rs, CellsEnvRel R W fd addresses' bound
        { fr with rest := rs, env := fr.env.insert x v } ρl') ∧
      (∀ y, y < st.fresh → y ≠ x → ρl'[y]? = ρl[y]?) ∧
      (R.varWidth f x = none → ∃ w, ρl'[x]? = some w ∧ CellWord addresses' v w)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  have hword : W.mem f x = false := by
    cases hm : W.mem f x with
    | false => rfl
    | true =>
      rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
        ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  refine instrRaw_prim_sim_guarded hF hH hfun hdefs hb hi hop hrun hC hl ho hsup hx hgcd hT hbools
    hcover hentry
    hinc hu hwrap hp hok huq hnat hfa halloc hfn rel himmT hlive heval hdup hlocs htag64 hcmpx
    hb64
    (fun w hw => fit_of_keepsRaw (by rw [← hword]; exact hkeeps w hw) hden hval) inv rest


/-! ## The lowering of a `Nat` primitive reports success -/

/-- **`toRaw` gives a word** for an evaluated operand that is a register, or a literal below
`2^64`. -/
theorem toRaw_isSome_cells {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg}
    {o : Option Lir.Arg} {st st' : St}
    (hrun : (Rt.NatCells.toRaw f R a).run st = .ok (o, st'))
    (hne : a ≠ .erased) (hlit : ∀ n, a = .lit (.nat n) → n < 2 ^ 64) :
    o.isSome = true := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.toRaw] at hrun
    split at hrun
    · obtain ⟨u, s1, -, h2⟩ := run_bind hrun
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      rw [← h2.1]
      rfl
    · simp only [LowerRaw.toRaw] at hrun
      split at hrun
      · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        rw [← hrun.1]
        rfl
      · obtain ⟨u, s1, -, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        rw [← h2.1]
        rfl
  | lit l =>
    cases l with
    | nat m =>
      have hlt := hlit m rfl
      simp only [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, pure, StateT.pure,
        Except.pure, Except.ok.injEq, Prod.mk.injEq, hlt, ↓reduceIte] at hrun
      rw [← hrun.1]
      rfl
    | str s =>
      simp [Rt.NatCells.toRaw, LowerRaw.toRaw, StateT.run, throw, throwThe, MonadExceptOf.throw,
        StateT.lift, Functor.map, Except.map] at hrun
  | erased => exact absurd rfl hne

/-- **One coercion gives an operand** when the operand evaluates and a literal at a raw
position is below `2^64`. -/
theorem coerceAt_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} {want : Option Src.Width}
    {a : Fir.Arg} {o : Option Lir.Arg} {st st' : St} {ρ : Own.Env} {v : Own.RVal}
    (hrun : (Rt.NatCells.coerceAt f R want a).run st = .ok (o, st'))
    (heval : Own.evalArg ρ a = some v) (hne : a ≠ .erased)
    (hlit : ∀ n, a = .lit (.nat n) → want.isSome = true → n < 2 ^ 64) : o.isSome = true := by
  cases want with
  | none =>
    change (Rt.NatCells.toTagged f R a).run st = .ok (o, st') at hrun
    cases a with
    | var y =>
      change (LowerRaw.toTagged f R.toRawTables (.var y)).run st = .ok (o, st') at hrun
      simp only [LowerRaw.toTagged] at hrun
      split at hrun
      · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hrun
        obtain ⟨rfl, -⟩ := hrun
        rfl
      · obtain ⟨_, _, _, h2⟩ := run_bind hrun
        obtain ⟨_, _, _, h3⟩ := run_bind h2
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h3
        obtain ⟨rfl, -⟩ := h3
        rfl
      · obtain ⟨_, _, _, h2⟩ := run_bind hrun
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rfl
    | lit l =>
      cases l with
      | nat k =>
        change (Rt.NatCells.natLitCells f k).run st = .ok (o, st') at hrun
        obtain ⟨-, rfl, -⟩ := IxCC.Cfg.Rc.NatCells.natLitCells_ok hrun
        rfl
      | str s =>
        change (LowerRaw.toTagged f R.toRawTables (.lit (.str s))).run st = .ok (o, st') at hrun
        simp [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
          monadLift, StateT.lift, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrun
    | erased =>
      change (LowerRaw.toTagged f R.toRawTables .erased).run st = .ok (o, st') at hrun
      simp only [LowerRaw.toTagged, Lower.operand, StateT.run, MonadLift.monadLift, liftM,
        monadLift, StateT.lift, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at hrun
      obtain ⟨rfl, -⟩ := hrun
      rfl
  | some sw =>
    exact toRaw_isSome_cells hrun hne fun n h => hlit n h rfl

/-- **`coerceArgs` gives every operand** when the operands evaluate and every literal is below `2^64` unless every position is tagged. -/
theorem coerceArgs_isSome {f : Fir.FunId} {R : Rt.NatCells.CellTables} {ρ : Own.Env} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {vs : List Own.RVal}
      {o : Option (List Lir.Arg)} {st st' : St},
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (o, st') →
      Own.evalArgs ρ as = some vs → (∀ a ∈ as, a ≠ .erased) →
      (∀ n, .lit (.nat n) ∈ as → n < 2 ^ 64 ∨ ∀ w ∈ ws, w = none) → o.isSome = true
  | _, [], _, o, st, st', hrun, _, _, _ => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    rfl
  | ws, a :: as, vs, o, st, st', hrun, hvs, hne, hlit => by
    simp only [Own.evalArgs] at hvs
    cases hva : Own.evalArg ρ a with
    | none => simp [hva] at hvs
    | some v =>
      cases hvas : Own.evalArgs ρ as with
      | none => simp [hva, hvas] at hvs
      | some vs' =>
        simp only [Rt.NatCells.coerceArgs] at hrun
        obtain ⟨oa, s1, h1, h2⟩ := run_bind hrun
        have hs1 := coerceAt_isSome h1 hva (hne a (List.mem_cons_self ..))
          (fun n hn hw => by
          subst hn
          rcases hlit n (List.mem_cons_self ..) with h | h
          · exact h
          · exfalso
            cases ws with
            | nil => simp at hw
            | cons w ws => simp [h w (List.mem_cons_self ..)] at hw)
        cases oa with
        | none => simp at hs1
        | some la =>
          obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
          have hs2 := coerceArgs_isSome h3 hvas
            (fun a' ha => hne a' (List.mem_cons_of_mem _ ha))
            (fun n hn => by
            rcases hlit n (List.mem_cons_of_mem _ hn) with h | h
            · exact .inl h
            · exact .inr fun w hw => h w (List.mem_of_mem_tail hw))
          cases ob with
          | none => simp at hs2
          | some las =>
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h4
            obtain ⟨rfl, -⟩ := h4
            rfl

/-- A run of `withCoercedArgs` whose coercion gives every operand reports `true`. -/
theorem withCoercedArgs_true {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ρ : Own.Env} {ws : List (Option Src.Width)}
    {as : List Fir.Arg} {vs : List Own.RVal} {k : List Lir.Arg → M Unit} {b : Bool} {st st' : St}
    (hrun : (Rt.NatCells.withCoercedArgs f R ws as k).run st = .ok (b, st'))
    (hvs : Own.evalArgs ρ as = some vs) (hne : ∀ a ∈ as, a ≠ .erased)
    (hlit : ∀ n, .lit (.nat n) ∈ as → n < 2 ^ 64 ∨ ∀ w ∈ ws, w = none) : b = true := by
  cases b with
  | true => rfl
  | false =>
    obtain ⟨st₁, hco⟩ := withCoercedArgsCells_false hrun
    have := coerceArgs_isSome hco hvs hne hlit
    simp at this

/-- The operands of a primitive the model evaluates on naturals are not erased. -/
theorem ne_erased_of_natArgs {ρ : Own.Env} {H : Own.Heap true} {as : List Fir.Arg}
    {vs : List Own.RVal} {ns : List Nat} (hvs : Own.evalArgs ρ as = some vs)
    (hns : Own.Plain.natArgsIn H vs = some ns) : ∀ a ∈ as, a ≠ .erased := by
  intro a ha he
  subst he
  obtain ⟨v, n, hv, hn, -⟩ := natArgs_mem hvs hns _ ha
  simp only [Own.evalArg, Option.some.injEq] at hv
  subst hv
  simp [Own.RVal.natIn] at hn

/-- A literal operand that is not wide is below `2^64`. -/
theorem lit_lt_of_not_wide {R : Rt.NatCells.CellTables} {f : Fir.FunId} {n : Nat}
    (h : R.wideOperand f (.lit (.nat n)) = false) : n < 2 ^ 64 := by
  simpa [Rt.NatCells.CellTables.wideOperand] using h

/-- A wide operand is read neither as a raw register nor as a word below `2^64` by
`compareReadsRaw`. -/
theorem wide_not_read {R : Rt.NatCells.CellTables} {f : Fir.FunId} {a : Fir.Arg}
    (h : R.wideOperand f a = true) :
    RawArg (fun y => (R.varWidth f y).isSome) a = false ∧
      BoundedArg (fun y => (R.varWidth f y).isSome) (R.below64 f) a = false := by
  cases a with
  | var y =>
    simp only [Rt.NatCells.CellTables.wideOperand, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hw, -⟩, hb⟩ := h
    have hs : (R.varWidth f y).isSome = false := by
      cases hv : R.varWidth f y with
      | none => rfl
      | some w => rw [hv] at hw; cases hw
    simp only [RawArg, BoundedArg, hs, hb, Bool.or_self, and_self]
  | lit l =>
    cases l with
    | nat n =>
      have hn : ¬ n < 2 ^ 64 := by
        simpa [Rt.NatCells.CellTables.wideOperand] using h
      simp [RawArg, BoundedArg, hn]
    | str s => simp [Rt.NatCells.CellTables.wideOperand] at h
  | erased => simp [Rt.NatCells.CellTables.wideOperand] at h

theorem rawArg_var {raw : Fir.Var → Bool} {a : Fir.Arg} (h : RawArg raw a = true) :
    ∃ y, a = .var y ∧ raw y = true := by
  cases a with
  | var y => exact ⟨y, rfl, h⟩
  | lit l => simp [RawArg] at h
  | erased => simp [RawArg] at h

/-- **A comparison read raw with a wide operand reports `true`**: one operand is the wide one,
the other a raw register (`compareReadsRaw` reads no other pair raw), or the wide one is a
literal. -/
theorem compareWide_true {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {c : Lir.Cond} {a b : Fir.Arg} {left : Bool} {t e : Word} {st st' : St} {ok : Bool}
    (hte : R.base.bools = some (t, e)) (hraw : R.rawCompare f a b = true)
    (hside : R.wideSide f a b = some left)
    (hrun : (Rt.NatCells.compareWide f R x c a b left).run st = .ok (ok, st')) : ok = true := by
  have hr : Rt.NatCells.compareReadsRaw (fun y => (R.varWidth f y).isSome) (R.below64 f) a b =
      true := hraw
  rw [compareReadsRaw_eq] at hr
  have fin : ∀ {s : St}, (Rt.NatCells.compareWide f R x c a b left).run st = .ok (true, s) →
      ok = true := fun h => by
    rw [h] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    exact hrun.1.symm
  cases hwa : R.wideOperand f a <;> cases hwb : R.wideOperand f b <;>
    simp [Rt.NatCells.CellTables.wideSide, hwa, hwb] at hside <;> subst hside
  · obtain ⟨hra, hba⟩ := wide_not_read hwb
    rw [hra, hba] at hr
    simp only [Bool.or_false, Bool.and_false] at hr
    obtain ⟨ya, rfl, hya⟩ := rawArg_var hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hya
    cases b with
    | var yb => exact fin (compareWide_run_right hte hw hwb st)
    | lit l => exact fin (compareWide_run_lit hte (by simp [Rt.NatCells.isLit]) st)
    | erased => simp [Rt.NatCells.CellTables.wideOperand] at hwb
  · obtain ⟨hra, hba⟩ := wide_not_read hwa
    rw [hra, hba] at hr
    simp only [Bool.false_or, Bool.false_and, Bool.or_false] at hr
    obtain ⟨yb, rfl, hyb⟩ := rawArg_var hr
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hyb
    cases a with
    | var ya => exact fin (compareWide_run_left hte hwa hw st)
    | lit l => exact fin (compareWide_run_lit hte (by simp [Rt.NatCells.isLit]) st)
    | erased => simp [Rt.NatCells.CellTables.wideOperand] at hwa
  · obtain ⟨hra, hba⟩ := wide_not_read hwa
    rw [hra, hba] at hr
    obtain ⟨hrb, hbb⟩ := wide_not_read hwb
    rw [hrb, hbb] at hr
    cases hr

/-- **The lowering of a `Nat` primitive reports `true`**: with a leaf allocator, operands the
model evaluates to naturals, the Boolean words at a comparison, and a raw result register wide
enough for a folded literal, no coercion and no fold closes the code with `natOverflow`. -/
theorem instrRaw_prim_true {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} {st st' : St} {ok : Bool} {alloc : Nat}
    (halloc : R.leafAlloc = some alloc) (hop : Rt.NatCells.isNatPrim op = true)
    {ρ : Own.Env} {vs : List Own.RVal} (hvs : Own.evalArgs ρ as = some vs)
    (hne : ∀ a ∈ as, a ≠ .erased)
    (hbools : (compareOf op).isSome = true → ∃ te ee : Word, R.base.bools = some (te, ee))
    (hfold : ∀ w m, R.varWidth f x = some w → Rt.NatCells.litFold op as = some m → m < w.size)
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op as)))).run st = .ok (ok, st')) :
    ok = true := by
  have hnw : ∀ w o, op = .word w o → False := by
    intro w o h
    subst h
    simp [Rt.NatCells.isNatPrim] at hop
  by_cases hpair : ∃ c a b, compareOf op = some c ∧ as = [a, b]
  · obtain ⟨c, a, b, hc, rfl⟩ := hpair
    rw [Rt.NatCells.instrRaw.eq_3 f R x op c a b hnw hc] at hrun
    obtain ⟨te, ee, hte⟩ := hbools (by simp [hc])
    by_cases hraw : R.rawCompare f a b = true
    · rw [ite_eq_left hraw] at hrun
      cases hside : R.wideSide f a b with
      | some left =>
        rw [hside] at hrun
        exact compareWide_true hte hraw hside hrun
      | none =>
        rw [hside] at hrun
        obtain ⟨hwa, hwb⟩ := wideSide_none hside
        refine withCoercedArgs_true hrun hvs hne fun n hn => .inl ?_
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
        rcases hn with rfl | rfl
        · exact lit_lt_of_not_wide hwa
        · exact lit_lt_of_not_wide hwb
    · rw [ite_eq_right hraw] at hrun
      exact withCoercedArgs_true hrun hvs hne fun n _ => .inr (by simp)
  · rw [Rt.NatCells.instrRaw.eq_4 f R x op as hnw
      (fun c a b hc h => hpair ⟨c, a, b, hc, h⟩)] at hrun
    by_cases hr : R.rawNat64 f x op as = true
    · rw [ite_eq_left hr] at hrun
      have hany : as.any (R.wideOperand f) = false := by
        simp only [Rt.NatCells.CellTables.rawNat64, Bool.and_eq_true, Bool.not_eq_true'] at hr
        exact hr.2
      refine withCoercedArgs_true hrun hvs hne fun n hn => .inl ?_
      rw [List.any_eq_false] at hany
      exact lit_lt_of_not_wide (Bool.eq_false_iff.mpr (hany _ hn))
    · rw [ite_eq_right hr] at hrun
      cases hw : R.varWidth f x with
      | some w =>
        cases hl : Rt.NatCells.litFold op as with
        | some m =>
          simp only [hw, hl] at hrun
          unfold Rt.NatCells.foldRaw at hrun
          rw [ite_eq_left (hfold w m hw hl)] at hrun
          obtain ⟨_, s1, -, h2⟩ := run_bind hrun
          simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
            Prod.mk.injEq] at h2
          exact h2.1.symm
        | none =>
          simp only [hw, hl] at hrun
          exact withCoercedArgs_true hrun hvs hne fun n _ =>
            .inr fun w hw' => List.eq_of_mem_replicate hw'
      | none =>
        cases hl : Rt.NatCells.litFold op as with
        | some m =>
          simp only [hw, hl] at hrun
          unfold Rt.NatCells.foldCells at hrun
          rw [halloc] at hrun
          split at hrun
          · obtain ⟨_, s1, -, h2⟩ := run_bind hrun
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h2
            exact h2.1.symm
          · obtain ⟨_, s1, -, h2⟩ := run_bind hrun
            simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
              Prod.mk.injEq] at h2
            exact h2.1.symm
          · rename_i hno
            simp at hno
        | none =>
          simp only [hw, hl] at hrun
          exact withCoercedArgs_true hrun hvs hne fun n _ =>
            .inr fun w hw' => List.eq_of_mem_replicate hw'

/-! ## A lowered comparison has the Boolean words -/

/-- `coerceArgs` that gives the operands gives one per operand. -/
theorem coerceArgs_length {f : Fir.FunId} {R : Rt.NatCells.CellTables} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {las : List Lir.Arg} {st st' : St},
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, st') → las.length = as.length
  | _, [], las, st, st', h => by
    simp only [Rt.NatCells.coerceArgs, StateT.run, pure, StateT.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at h
    rw [← h.1]
    rfl
  | ws, a :: as, las, st, st', h => by
    simp only [Rt.NatCells.coerceArgs] at h
    obtain ⟨oa, s1, -, h2⟩ := run_bind h
    cases oa with
    | none =>
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h2
      cases h2.1
    | some la =>
      obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
      cases ob with
      | none =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h4
        cases h4.1
      | some las' =>
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq, Option.some.injEq] at h4
        rw [← h4.1, List.length_cons, coerceArgs_length h3]
        rfl

/-- A run of `withCoercedArgs` whose coercion gives the operands `las` runs `k las`. -/
theorem withCoercedArgs_body {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {b : Bool} {st st' s1 : St} {las : List Lir.Arg}
    (hrun : (Rt.NatCells.withCoercedArgs f R ws as k).run st = .ok (b, st'))
    (hco : (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some las, s1)) :
    ∃ s2, (k las).run s1 = .ok ((), s2) := by
  unfold Rt.NatCells.withCoercedArgs at hrun
  obtain ⟨o, s1', h1, h2⟩ := run_bind hrun
  rw [hco] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨u, s2, h3, -⟩ := run_bind h2
  exact ⟨s2, h3⟩

/-- `Lower.primitive` of a comparison that runs has the Boolean words. -/
theorem primitive_cmp_bools {f : Fir.FunId} {T : Rt.Lower.Tables} {x : VReg} {op : Lam.Prim}
    {c : Lir.Cond} {la lb : Lir.Arg} {s s' : St} (hc : compareOf op = some c)
    (h : (Lower.primitive f T x op [la, lb]).run s = .ok ((), s')) :
    ∃ t e : Word, T.bools = some (t, e) := by
  cases hb : T.bools with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    exfalso
    rcases compareOf_cases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [Lower.primitive, hb, StateT.run, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, StateT.lift] at h

/-- A run of `guarded` runs its fast path. -/
theorem guarded_fast {S : Rt.NatCells.NatSlow} {bad : M Nat} {op : Lam.Prim}
    {as ts : List Lir.Arg} {x : VReg} {fast : Option Nat → VReg → M Unit} {s s' : St}
    (h : (Rt.NatCells.guarded S bad op as ts x fast).run s = .ok ((), s')) :
    ∃ slow r s1 s2, (fast slow r).run s1 = .ok ((), s2) := by
  unfold Rt.NatCells.guarded at h
  split at h
  · by_cases hc : (!ts.isEmpty) = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨_, _, -, h1⟩ := run_bind h
      obtain ⟨_, _, -, h2⟩ := run_bind h1
      exact ⟨_, _, _, _, h2⟩
    · simp only [hc] at h
      exact ⟨_, _, _, _, h⟩
  · obtain ⟨_, _, -, h1⟩ := run_bind h
    obtain ⟨_, _, -, h2⟩ := run_bind h1
    obtain ⟨_, _, -, h3⟩ := run_bind h2
    obtain ⟨_, _, -, h4⟩ := run_bind h3
    obtain ⟨_, _, h5, -⟩ := run_bind h4
    exact ⟨_, _, _, _, h5⟩

/-- `primCells` of a comparison that runs has the Boolean words. -/
theorem primCells_cmp_bools {f : Fir.FunId} {T : Rt.Lower.Tables} {S : Rt.NatCells.NatSlow}
    {bad : M Nat} {x : VReg} {op : Lam.Prim} {c : Lir.Cond} {la lb : Lir.Arg}
    {known : List Bool} {s s' : St} (hc : compareOf op = some c)
    (h : (Rt.NatCells.primCells f T S bad x op [la, lb] known).run s = .ok ((), s')) :
    ∃ t e : Word, T.bools = some (t, e) := by
  rcases compareOf_cases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
  · simp only [Rt.NatCells.primCells, Rt.NatCells.isNatPrim, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, reduceCtorEq,
      false_and] at h
    obtain ⟨slow, r, s1, s2, hf⟩ := guarded_fast h
    cases slow with
    | none =>
      dsimp only at hf
      exact primitive_cmp_bools hc hf
    | some sl =>
      dsimp only at hf
      unfold Rt.NatCells.overflowTo at hf
      obtain ⟨_, _, -, h1⟩ := run_bind hf
      obtain ⟨_, _, h2, -⟩ := run_bind h1
      exact primitive_cmp_bools hc h2

/-- **A lowered comparison has the Boolean words**: every path of `instrRaw` for
`x := op [a, b]` with `op` a comparison reads `R.base.bools` once its operands are coerced, and
throws `noBool` without them. -/
theorem instrRaw_compare_bools {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x : VReg}
    {op : Lam.Prim} {c : Lir.Cond} {a b : Fir.Arg} {st st' : St} {ok : Bool}
    (hc : compareOf op = some c)
    {ρ : Own.Env} {vs : List Own.RVal} (hvs : Own.evalArgs ρ [a, b] = some vs)
    (hne : ∀ a' ∈ [a, b], a' ≠ .erased)
    (hrun : (Rt.NatCells.instrRaw f R (.bind x (.fir (.prim op [a, b])))).run st =
      .ok (ok, st')) :
    ∃ t e : Word, R.base.bools = some (t, e) := by
  have hnw : ∀ w o, op = .word w o → False := by
    intro w o h
    subst h
    simp [compareOf] at hc
  rw [Rt.NatCells.instrRaw.eq_3 f R x op c a b hnw hc] at hrun
  cases hb : R.base.bools with
  | some p => exact ⟨p.1, p.2, rfl⟩
  | none =>
    exfalso
    by_cases hraw : R.rawCompare f a b = true
    · rw [ite_eq_left hraw] at hrun
      cases hside : R.wideSide f a b with
      | some left =>
        rw [hside] at hrun
        unfold Rt.NatCells.compareWide at hrun
        simp [hb, StateT.run, bind, Except.bind, throw, throwThe, StateT.lift,
          MonadExceptOf.throw] at hrun
      | none =>
        rw [hside] at hrun
        obtain ⟨hwa, hwb⟩ := wideSide_none hside
        unfold Rt.NatCells.withCoercedArgs at hrun
        obtain ⟨o, s1, h1, h2⟩ := run_bind hrun
        have hs := coerceArgs_isSome h1 hvs hne fun n hn => .inl (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
          rcases hn with rfl | rfl
          · exact lit_lt_of_not_wide hwa
          · exact lit_lt_of_not_wide hwb)
        obtain ⟨las, rfl⟩ := Option.isSome_iff_exists.1 hs
        have hlen := coerceArgs_length h1
        obtain ⟨u, s2, h3, -⟩ := run_bind h2
        match las, hlen with
        | [la, lb], _ =>
          simp [hb, StateT.run, bind, Except.bind, throw, throwThe, StateT.lift,
            MonadExceptOf.throw] at h3
    · rw [ite_eq_right hraw] at hrun
      unfold Rt.NatCells.withCoercedArgs at hrun
      obtain ⟨o, s1, h1, h2⟩ := run_bind hrun
      have hs := coerceArgs_isSome h1 hvs hne fun n _ => .inr (by simp)
      obtain ⟨las, rfl⟩ := Option.isSome_iff_exists.1 hs
      have hlen := coerceArgs_length h1
      obtain ⟨u, s2, h3, -⟩ := run_bind h2
      match las, hlen with
      | [la, lb], _ =>
        obtain ⟨t, e, hte⟩ := primCells_cmp_bools hc h3
        rw [hb] at hte
        cases hte

/-! ## The step -/

/-- `restCells_cons` with the instruction lowered whenever the block's fused comparison is
tested (its library entry runs the comparison, so `restActCells` lowers every instruction) or the
instruction is not the block's last. -/
theorem restCells_cons_tested {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {uses : NatMap Nat} {src : Nat} {b : Cfg.Block} {i : Cfg.Instr} {is : List Cfg.Instr}
    {st stF : St} (h : (restActCells f R uses src b (i :: is)).run st = .ok ((), stF))
    (hfused : ∀ init c a a', fusable R.base uses b = some (init, c, a, a') →
      (Rt.NatCells.fusedTested f R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true ∨ is ≠ []) :
    ∃ b₁ st₁, (Rt.NatCells.instrRaw f R i).run st = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ (restActCells f R uses src b is).run st₁ = .ok ((), stF)) ∨
       (b₁ = false ∧ stF = st₁)) := by
  unfold restActCells at h ⊢
  cases hf : fusable R.base uses b with
  | none => simp only [hf] at h ⊢; exact instrsCells_then h
  | some p =>
    obtain ⟨init, c, a, a'⟩ := p
    simp only [hf] at h ⊢
    by_cases ht : (Rt.NatCells.fusedTested f R c a a' &&
      (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true
    · rw [ite_eq_left ht] at h ⊢
      exact instrsCells_then h
    · rw [ite_eq_right ht] at h ⊢
      have hne := (hfused init c a a' hf).resolve_left ht
      rw [List.dropLast_cons_of_ne_nil hne] at h
      exact instrsCells_then h

/-- **The operand bound past a binding**: `x` is none of the operands, so binding it keeps each
operand register's natural that `below64` marks below `2^64`. -/
theorem below64_insert {R : Rt.NatCells.CellTables} {f : Fir.FunId} {ρ : Own.Env}
    {H : Own.Heap true} {x : Nat} {v : Own.RVal} {a a' : Fir.Arg}
    (different : ∀ z ∈ Cfg.Check.argVars [a, a'], z ≠ x)
    (hb64 : ∀ y u k, .var y ∈ [a, a'] → R.below64 f y = true → ρ.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64) :
    ∀ y u n, (a = .var y ∨ a' = .var y) → R.below64 f y = true →
      (ρ.insert x v).get? y = some u → u.natIn H = some n → n < 2 ^ 64 := by
  intro y u n hy hb hu hn
  have hyx : y ≠ x := by
    refine different y ?_
    rcases hy with rfl | rfl
    · simp [Cfg.Check.argVars]
    · cases a <;> simp [Cfg.Check.argVars]
  rw [Src.NatMap.get?_insert_ne _ _ hyx] at hu
  exact hb64 y u n (by rcases hy with rfl | rfl <;> simp) hb hu hn

/-- **The result of a scalar primitive is constructor-compatible**: a natural is a literal or a
fresh cell, and a `Bool` is the pinned field-less constructor the tables' Boolean words name. -/
theorem arrValueCtorOk_of_evalPrim {T : Rt.Lower.Tables} (hT : BoolsOk T)
    (hb : ∃ t e, T.bools = some (t, e)) {H H' : Own.Heap true} {op : Lam.Prim}
    {vs : List Own.RVal} {v : Own.RVal}
    (h : Own.Plain.evalPrim (ownTables T) H op vs = .ok (v, H')) : ArrValueCtorOk T v := by
  unfold Own.Plain.evalPrim at h
  split at h
  · split at h
    · split at h
      · cases h
        trivial
      · unfold Own.Plain.placeNat at h
        split at h
        · cases h
          trivial
        · have hv : v = .loc H.size := (congrArg Prod.fst (Sem.Result.ok.inj h)).symm
          rw [hv]
          trivial
    · rename_i b _
      obtain ⟨t, e, hte⟩ := hb
      split at h
      · rename_i c hk
        cases hc : Own.ctor0Of (ownTables T) c with
        | none =>
          rw [hc] at h
          cases h
        | some v0 =>
          rw [hc] at h
          have hv0 : v0 = v := congrArg Prod.fst (Sem.Result.ok.inj h)
          subst hv0
          have hv : (match (if b then T.known.boolTrue else T.known.boolFalse) with
              | some c => Sem.Result.ofOption (Own.ctor0Of (ownTables T) c)
              | none => .stuck) = .ok v0 := by
            rw [show (if b then T.known.boolTrue else T.known.boolFalse) = some c from hk]
            simp only [hc, Sem.Result.ofOption]
          have hrel := bool_rel (P := []) hT hte hv
          cases v0 with
          | ctor0 c0 => exact .inl hrel.2
          | _ => trivial
      · cases h
    · cases h
  · cases h

/-- **The `Nat` primitive step of the cell lowering.** At a cursor whose next instruction is
`x := op as` for a `Nat` primitive `op`, with the premises of the primitive simulation
(`instrRaw_prim_sim_guarded'`), the machine reaches a cursor past the instruction (with no code
run when the instruction is the comparison fused into the block's switch and not tested), with
the register relation over the model's binding, the slow-heap step, the registers below `bound`
other than `x` kept, and, at the end of the block, the fused comparison's evaluation
(`FusedDoneCells`) and a tested switch's word (`TestedWord`); or it stops with heap
exhaustion. -/
theorem CellsCursor.step_prim {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {P : Cfg.Program} {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    {addresses : AddressMap} {bound : Nat}
    (rel : CellsEnvRel R W fd addresses bound source target.env)
    (supply : bound ≤ supOf fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    {x : VReg} {op : Lam.Prim} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.prim op as)) :: tail)
    (hop : Rt.NatCells.isNatPrim op = true) (real : x < bound)
    (hgcd : lp.funcs[R.base.natGcd]? = some Procs.natGcd) (hT : BoolsOk R.base)
    {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp (ownTables R.base) ok)
    (hentry : (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R.rawCompare source.fn a b = false) →
      R.rawNat64 source.fn x op as = false → Rt.NatCells.litFold op as = none →
      (R.slow.entry op).isSome = true)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp ta (.packed .w64)) (halloc : R.leafAlloc = some ta.alloc)
    {H H' : Own.Heap true} {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) source.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs source.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, source.env.get? y = some (.loc l) →
      ∃ rc m b, H.cell? l = some (.live rc m b))
    (htag64 : R.rawNat64 source.fn x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        R.rawCompare source.fn a b = false) →
      ∀ y u, .var y ∈ as → R.varWidth source.fn y = some .w64 → source.env.get? y = some u →
      ∀ k, u.natIn H = some k → k < 2 ^ 63)
    (hcmpx : (compareOf op).isSome = true → R.varWidth source.fn x = none)
    (hb64 : ∀ y u k, .var y ∈ as → R.below64 source.fn y = true → source.env.get? y = some u →
      u.natIn H = some k → k < 2 ^ 64)
    {cert : Fir.Shape.ShapeCert} {σx : Shape.Shape} {wv : Fir.Val}
    (hkeeps : ∀ w, R.varWidth source.fn x = some w →
      NatCells.keepsRaw w σx (W.mem source.fn x) = true)
    (hden : Own.Proof.Den H' v wv) (hval : Fir.Shape.ValOk cert Fir.Shape.arrEnc σx wv)
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists)
    (callers : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists', ∃ after : Lir.Frame, ∃ c,
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem H' addresses' mem' (fun k => ext k + Own.Rc.refsIn k [v])
        ctx base bump' limit regionBytes slots' lists' ∧
      CellsEnvRel R W fd addresses' bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      (∀ y, y < bound → y ≠ x → after.env[y]? = target.env[y]?) ∧
      ∀ block, fd.blocks[source.blk]? = some block →
        FusedDoneCells R fd block H' { source with rest := tail, env := source.env.insert x v } ∧
        TestedWord R fd block addresses'
          { source with rest := tail, env := source.env.insert x v } after.env) ∨
    FailsHeap lp
      (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have hblockMem : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hinstrMem : Cfg.Instr.bind x (.fir (.prim op as)) ∈ block.body := by
    rw [← body]; simp
  obtain ⟨vs, ns, res, hvs, hns, hsem, hep⟩ := evalRhs_natPrim_args hop heval
  have hne := ne_erased_of_natArgs hvs hns
  have hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    rcases NatCells.WordLits.wordRhs_prim (hfun.bind block hblockMem x _ hinstrMem hm) with
      ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  have himm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd)
      (source.env.insert x v) :=
    immVarsOf_bind (T := ownTables R.base) hdefs rel.raws rel.imm hblockMem hinstrMem
      (fun _ => ⟨_, _, hvs, hep⟩)
  by_cases skip : ∃ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') ∧
      tail = [] ∧ (Rt.NatCells.fusedTested source.fn R c a a' &&
        (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = false
  · obtain ⟨init, c, a, a', hf, rfl, ht⟩ := skip
    obtain ⟨y, op', alts, d, equal, rfl, hc, hterm⟩ := fused_last hf body
    simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
    obtain ⟨rfl, rfl, rfl⟩ := equal
    have omitted : Fused R.base fd x :=
      ⟨source.blk, block, pre, c, a, a', alts, d, blockLookup, hf, hterm⟩
    have hxw := hcmpx (by simp [hc])
    obtain ⟨bb, rfl⟩ := sem_bool_of_compareOf_some hc hsem
    obtain ⟨⟨info, rfl⟩, rfl⟩ := evalPrim_bool hep hns hsem
    have hext : (fun k => ext k + Own.Rc.refsIn k [.ctor0 info]) = ext :=
      funext fun k => by simp [Own.Rc.refsIn]
    refine .inl ⟨mem, addresses, bump, slots, lists, { target with dsts := [] }, 0, rfl,
      .refl _, ?_, by rw [hext]; exact SlowStep.refl inv,
      rel.insert_omitted real omitted hxw (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        himm' hwl [], fun _ _ _ => rfl, ?_⟩
    · refine ⟨fd, block, function, starts, off, chunk, state, final, lookup, blockLookup,
        targetLookup, layout, start, held, ?_, extension, labeled, opened, fresh,
        ⟨pre ++ [.bind x (.fir (.prim op [a, a']))], by simpa using body⟩, fn, label, pos⟩
      unfold restActCells at lowering ⊢
      simp only [hf, ht, Bool.false_eq_true, ↓reduceIte] at lowering ⊢
      simpa using lowering
    · intro block' hb'
      rw [blockLookup] at hb'
      cases hb'
      obtain ⟨va, vb, rfl⟩ : ∃ va vb, vs = [va, vb] := by
        have hlen := natArgs_length hvs hns
        have hl2 : vs.length = 2 := by
          have := Own.evalArgs_length source.env hvs
          simpa using this
        match vs, hl2 with
        | [va, vb], _ => exact ⟨va, vb, rfl⟩
      have different : ∀ z ∈ Cfg.Check.argVars [a, a'], z ≠ x := by
        intro z member eq
        subst z
        exact instr_live (T := R.base) blockLookup body x
          (by simpa [Cfg.Check.rhsVars] using member) omitted
      refine ⟨FusedDoneCells.of_last ⟨pre, by simpa using body.symm⟩ ?_ hep
        (Src.NatMap.get?_insert_self _ _ _) (below64_insert different hb64), ?_⟩
      · rw [evalArgs_insert_irrel different]
        exact hvs
      · intro init' c' b0 b0' hf' ht' he' _
        rw [hf] at hf'
        simp only [Option.some.injEq, Prod.mk.injEq] at hf'
        obtain ⟨-, rfl, rfl, rfl⟩ := hf'
        rw [ht', he'] at ht
        cases ht
  · have hcons : ∀ init c a a', fusable R.base (useCounts fd) block = some (init, c, a, a') →
        (Rt.NatCells.fusedTested source.fn R c a a' &&
          (R.slow.entry (Rt.NatCells.compareOp c)).isSome) = true ∨ tail ≠ [] := by
      intro init c a a' hf
      by_cases htl : tail = []
      · left
        cases hb : (Rt.NatCells.fusedTested source.fn R c a a' &&
          (R.slow.entry (Rt.NatCells.compareOp c)).isSome) with
        | true => rfl
        | false => exact absurd ⟨init, c, a, a', hf, htl, hb⟩ skip
      · exact .inr htl
    have hword : W.mem source.fn x = false := by
      cases hm : W.mem source.fn x with
      | false => rfl
      | true =>
        rcases NatCells.WordLits.wordRhs_prim (hfun.bind block hblockMem x _ hinstrMem hm) with
          ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
    have hfold : ∀ w m, R.varWidth source.fn x = some w → Rt.NatCells.litFold op as = some m →
        m < w.size := by
      intro w m hw hl
      have hc : compareOf op = none := by
        cases h : compareOf op with
        | none => rfl
        | some _ =>
          have := hcmpx (by simp [h])
          rw [this] at hw
          cases hw
      obtain ⟨hpl, -⟩ := evalRhs_litFold hc hl heval
      have hfit := fit_of_keepsRaw (by rw [← hword]; exact hkeeps w hw) hden hval
      exact (hfit m (by have h := placeNat_natIn H m; rw [hpl] at h; exact h)).1
    obtain ⟨b₁, next, lowered, hk⟩ := restCells_cons_tested lowering hcons
    have hbools : (compareOf op).isSome = true →
        ∃ te ee : Word, R.base.bools = some (te, ee) := by
      intro hc'
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc'
      have hpred : op ≠ .natPred := by rintro rfl; simp [compareOf] at hc
      obtain ⟨na, nb, rfl⟩ := sem_binary (isWord_of_isNatPrim hop) hpred hsem
      have hlen := natArgs_length hvs hns
      match as, hlen, hvs, hne, lowered with
      | [a, b], _, hvs, hne, lowered => exact instrRaw_compare_bools hc hvs hne lowered
    have hb₁ : b₁ = true := instrRaw_prim_true halloc hop hvs hne hbools hfold lowered
    subst hb₁
    obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
    obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
    have nextExt : Ext chunk next := (restCells_grows rest labeled' opened').ext extension
    rcases instrRaw_prim_sim_guarded' targetLookup held hfun hdefs hblockMem hinstrMem hop lowered
        nextExt labeled opened hsup real hgcd hT hbools hcover hentry hinc hu hwrap hp hok huq
        hnat hfa
        halloc rfl rel himmT hlive heval hdup hlocs htag64 hcmpx hb64 hkeeps hden hval inv
        callers with
      ⟨mem', a', b', sl', li', ρl', c, hstar, hss, hrel, hkeep, hxw⟩ | ⟨c, hheap⟩
    · refine .inl ⟨mem', a', b', sl', li',
        { fn := source.fn, label := off + next.cur, pos := next.acc.length, env := ρl' }, c, rfl,
        ?_, ?_, hss, hrel tail, fun y hy hyx => hkeep y (Nat.lt_of_lt_of_le hy hsup) hyx, ?_⟩
      · rw [fn, label, pos]
        exact hstar
      · exact ⟨fd, block, function, starts, off, chunk, next, final,
          lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
          labeled', opened', Nat.le_trans fresh grows.fresh,
          ⟨pre ++ [.bind x (.fir (.prim op as))], by simpa using body⟩, rfl, rfl, rfl⟩
      · intro block' hb'
        rw [blockLookup] at hb'
        cases hb'
        by_cases htl : tail = []
        · subst htl
          cases hf : fusable R.base (useCounts fd) block with
          | none =>
            refine ⟨fun _ _ _ _ h => ?_, fun _ _ _ _ h => ?_⟩ <;> rw [hf] at h <;> cases h
          | some q =>
            obtain ⟨init, cnd, a, a'⟩ := q
            obtain ⟨y, op', alts, d, equal, rfl, hc, hterm⟩ := fused_last hf body
            simp only [Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq] at equal
            obtain ⟨rfl, rfl, rfl⟩ := equal
            obtain ⟨bb, rfl⟩ := sem_bool_of_compareOf_some hc hsem
            obtain ⟨-, rfl⟩ := evalPrim_bool hep hns hsem
            obtain ⟨w, hxr, hcw⟩ := hxw (hcmpx (by simp [hc]))
            obtain ⟨va, vb, rfl⟩ : ∃ va vb, vs = [va, vb] := by
              have hl2 : vs.length = 2 := by
                have := Own.evalArgs_length source.env hvs
                simpa using this
              match vs, hl2 with
              | [va, vb], _ => exact ⟨va, vb, rfl⟩
            have omitted : Fused R.base fd x :=
              ⟨source.blk, block, pre, cnd, a, a', alts, d, blockLookup, hf, hterm⟩
            have different : ∀ z ∈ Cfg.Check.argVars [a, a'], z ≠ x := by
              intro z member eq
              subst z
              exact instr_live (T := R.base) blockLookup body x
                (by simpa [Cfg.Check.rhsVars] using member) omitted
            refine ⟨FusedDoneCells.of_last ⟨pre, by simpa using body.symm⟩ ?_ hep
              (Src.NatMap.get?_insert_self _ _ _) (below64_insert different hb64),
              TestedWord.of_last ⟨pre, op, [a, a'], by simpa using body.symm⟩
                (Src.NatMap.get?_insert_self _ _ _) hcw hxr
                (arrValueCtorOk_of_evalPrim hT (hbools (by simp [hc])) hep)⟩
            rw [evalArgs_insert_irrel different]
            exact hvs
        · exact ⟨FusedDoneCells.of_rest htl, TestedWord.of_rest htl⟩
    · right
      rw [fn, label, pos]
      exact failsHeap_of_reaches (hheap 0)

end IxCC.Cfg.Rc.Proof.Array.Cells
