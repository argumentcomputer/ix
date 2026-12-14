import IxCC.Cfg.Rc.Proof.Array.CellsFastLeaf
import IxCC.Cfg.Rc.Proof.Array.CellsPrimDispatch
import IxCC.Cfg.Rc.Proof.Array.CellsInstrTagged
import IxCC.Cfg.Rc.Proof.Array.CellsRawDst
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec

/-! # Projections of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`x := proj y c i` under `Rt.NatCells.instrRaw`:

* the predecessor of a raw `Nat.succ` operand `y`: `x := y - 1` into a raw `x`, or `t := y - 1`
  delivered tagged by `deliverCells` (a natural from `2^63` on of a 64-bit `y` goes to a counted
  leaf cell, `checked64Cells`);
* otherwise `projCells` into `x`, or into a fresh `t` untagged into a raw `x` (`untagW`):
  the predecessor of a tagged `Nat.succ` operand is the guarded `natPred` (an immediate operand
  `y - 2`, a cell operand the slow edge to `natPred`'s library entry), and a constructor field is
  a load from the operand's cell.

`ProjModel` is what the model binds, read the way the lowering reads it. A loaded field's word is
the word of the field's value under `valueWord` (the field clause of the live-cell invariant), so
the field case never needs a static cell. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The model -/

/-- **What the model's `x := proj y c i` binds at `Heap true`**, as the cell lowering reads it.

* `Nat.succ`'s field: `y` holds a natural `n + 1` (a literal or a leaf cell, that the slow edge may
  duplicate); the result is `natPred`'s, the model's placement of `n` (`Own.Plain.placeNat`),
  owned by `x` (`ext'` counts its reference).
* a constructor field: the heap is kept, and the operand's word `addr` points at a cell whose
  field `i` holds the word of the value `v` under `valueWord`. -/
def ProjModel (K : Lam.Known) (env : Own.Env) (H : Own.Heap true) (ρl : Lir.Env)
    (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat) (y : Nat) (c : Key.CtorKey)
    (i : Nat) (v : Own.RVal) (H' : Own.Heap true) (ext' : Nat → Nat) : Prop :=
  (K.natSucc = some c ∧ i = 0 ∧ ext' = (fun k => ext k + Own.Rc.refsIn k [v]) ∧
    ∃ u n, env.get? y = some u ∧ u.natIn H = some (n + 1) ∧ Own.Rc.CanDup H u ∧
      Own.Plain.placeNat H n = (v, H')) ∨
  (K.natSucc ≠ some c ∧ H' = H ∧ ext' = ext ∧
    ∃ addr fieldW, ρl[y]? = some addr ∧
      Lir.loadWord mem .w64 .zero (addr + UInt64.ofNat (8 + 8 * i)) = some fieldW ∧
      valueWord addresses v = some fieldW)

theorem placeNat_small' {H : Own.Heap true} {n : Nat} (h : n < 2 ^ 63) :
    Own.Plain.placeNat H n = (.lit (.nat n), H) := by
  simp [Own.Plain.placeNat, Own.natCellMin, h]

theorem ext_refsIn_lit (ext : Nat → Nat) (n : Nat) :
    ext = (fun k => ext k + Own.Rc.refsIn k [.lit (.nat n)]) :=
  funext fun k => by simp [Own.Rc.refsIn]

/-! ## The constructor field -/

/-- **A constructor field** (`projCells` off the `Nat.succ` key is `Lower.proj`'s load): the run
reaches its end with `d` holding the loaded word, with no clock step. -/
theorem projCells_field_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {d y : VReg} {c : Key.CtorKey} {i : Nat} {st st' : St}
    (hrun : (Rt.NatCells.projCells f R d y c i).run st = .ok ((), st'))
    (hns : R.base.known.natSucc ≠ some c) (hC : Ext C st') (ho : Open st)
    {ρl : Lir.Env} {mem : Memory} {rest : List Lir.Frame} {addr fieldW : Word}
    (hy : ρl[y]? = some addr)
    (hload : Lir.loadWord mem .w64 .zero (addr + UInt64.ofNat (8 + 8 * i)) = some fieldW) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
      (Lir.atState mem ctx fn (off + st'.cur) st'.acc.length (ρl.insert d fieldW) rest) := by
  have hcond : (R.base.known.natSucc == some c && !R.immVar f y) = false := by
    simp [hns]
  simp only [Rt.NatCells.projCells, hcond, Bool.false_eq_true, ↓reduceIte] at hrun
  rcases proj_run hrun with ⟨hs, _, _⟩ | ⟨_, _, _, _, _, rfl⟩
  · exact absurd hs hns
  · have haddr : Lir.Addr.eval ρl ctx (Lower.mem y (Rt.fieldOffset i)) =
        some (addr + UInt64.ofNat (8 + 8 * i)) := by
      simp only [Lir.Addr.eval, Lower.mem, Rt.fieldOffset, Option.bind_eq_bind,
        Option.bind_some, hy]
      rw [show (8 + 8 * (i : Int)) = ((8 + 8 * i : Nat) : Int) from by omega, Lir.dispWord_ofNat]
      simp
    have hx : Lir.execList ρl mem ctx [.assign d (.load .w64 .zero (Lower.mem y (Rt.fieldOffset i)))] =
        some (ρl.insert d fieldW, mem) := by
      simp only [Lir.execList, Lir.Stmt.exec, Lir.Rhs.eval, Option.bind_eq_bind, haddr,
        Option.bind_some, hload]
    exact straight_star hF hH hC ho (by simp [Lir.Stmt.isCall]) hx

/-! ## The predecessor of a tagged `Nat.succ` operand -/

/-- The word of a natural held by a slow-heap state, as code reads it. -/
theorem slowHeap_natRep {ok : Own.Body → Prop} {H : Own.Heap true} {addresses : AddressMap}
    {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    {ρl : Lir.Env} {y : VReg} {u : Own.RVal} {wy : Word} {n : Nat}
    (hy : ρl[y]? = some wy) (hcw : CellWord addresses S u wy) (hn : u.natIn H = some n) :
    NatRep mem n wy := by
  have h := slowArg_natRep inv (las := [.v y]) (vs := [u]) (ns := [n])
    (.cons ⟨wy, hy, hcw⟩ .nil) (by simp [Own.Plain.natArgsIn, hn])
  match h with
  | .cons ⟨w, hw, hrep⟩ .nil =>
    simp only [Lir.Arg.eval, hy, Option.some.injEq] at hw
    subst hw
    exact hrep

/-- **The predecessor of a tagged `Nat.succ` operand** (`projCells … y c 0` with `y` tagged,
holding the word of a value whose natural is `n + 1`): the run reaches its end with `d` holding a
word of the model's placement of `n`, under a `SlowStep` from the heap; or it stops with
`.heap`. An operand the analysis marks immediate is an immediate below `2^63` (`y - 2`); any
other takes the guarded `natPred` (`projCells_star`), whose entry `EntriesCover` gives. -/
theorem projCells_succ_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {R : Rt.NatCells.CellTables} {d y : VReg} {c : Key.CtorKey} {st st' : St}
    (hrun : (Rt.NatCells.projCells f R d y c 0).run st = .ok ((), st'))
    (hsucc : R.base.known.natSucc = some c)
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    {T : Own.Tables} {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp T ok)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {ρl : Lir.Env} {H : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word} {S : StaticSet} {u : Own.RVal} {n : Nat} {wy : Word}
    (hy : ρl[y]? = some wy) (hcw : CellWord addresses S u wy) (hyf : y < st.fresh)
    (hn : u.natIn H = some (n + 1)) (hdup : Own.Rc.CanDup H u)
    (himm : R.immVar f y = true → ImmVal u)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' S'' ρj c',
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) c'
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[d]? = some uw ∧ (∀ z, z < st.fresh → z ≠ d → ρj[z]? = ρl[z]?) ∧
      Own.Plain.placeNat H n = (r, H'') ∧
      SlowStep ok H addresses mem S H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump'' limit regionBytes slots'' lists'' S'' ∧
      valueWord addresses'' r = some uw) ∨
    ∃ c', ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c')
      (.resource .heap) := by
  cases himmy : R.immVar f y with
  | true =>
    have hcond : (R.base.known.natSucc == some c && !R.immVar f y) = false := by
      simp [himmy]
    simp only [Rt.NatCells.projCells, hcond, Bool.false_eq_true, ↓reduceIte] at hrun
    have hp0 : proj f R.base d y c 0 = assign d (.bin .sub .w64 (.v y) (.imm 2)) := by
      simp [Lower.proj, hsucc]
    rw [hp0, assign_run] at hrun
    simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl⟩ := hrun
    have hk : n + 1 < 2 ^ 63 ∧ u = .lit (.nat (n + 1)) := by
      rcases himm himmy with ⟨k, hk, rfl⟩ | ⟨c0, rfl⟩
      · simp only [Own.RVal.natIn, Option.some.injEq] at hn
        subst hn
        exact ⟨hk, rfl⟩
      · simp [Own.RVal.natIn] at hn
    obtain ⟨hk, rfl⟩ := hk
    have hwy : wy = UInt64.ofNat (2 * (n + 1) + 1) := by
      rcases hcw with hvw | ⟨k, hkv, hge, -⟩
      · have hvw' : natWord (n + 1) = some wy := hvw
        rw [natWord_of_lt hk, Option.some.injEq] at hvw'
        exact hvw'.symm
      · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hkv
        subst hkv
        unfold Own.natCellMin at hge
        omega
    subst hwy
    have hw : natWord (n + 1) = some (UInt64.ofNat (2 * (n + 1) + 1)) := natWord_of_lt hk
    have hpw := natPred_word hw
    have hne : UInt64.ofNat (2 * (n + 1) + 1) ≠ 1 := by
      intro h
      have h2 := natWord_toNat hw
      rw [h] at h2
      simp at h2
    rw [ite_eq_right hne, Nat.add_sub_cancel, natWord_of_lt (by omega : n < 2 ^ 63)] at hpw
    have hres : UInt64.ofNat (2 * (n + 1) + 1) - 2 = UInt64.ofNat (2 * n + 1) :=
      (Option.some.inj hpw).symm
    have hx : Lir.execList ρl mem ctx [.assign d (.bin .sub .w64 (.v y) (.imm 2))] =
        some (ρl.insert d (UInt64.ofNat (2 * n + 1)), mem) := by
      simp only [lir_eval, Lir.BinOp.eval, truncate_w64, hy, hres]
    have hstar := straight_star (ss := [.assign d (.bin .sub .w64 (.v y) (.imm 2))])
      (f' := st.fresh) (rest := rest) hF hH hC ho (by simp [Lir.Stmt.isCall]) hx
    refine .inl ⟨UInt64.ofNat (2 * n + 1), mem, .lit (.nat n), H, addresses, bump, slots, lists,
      S, ρl.insert d (UInt64.ofNat (2 * n + 1)), 0, hstar, by simp,
      fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd), placeNat_small' (by omega),
      ext_refsIn_lit ext n ▸ SlowStep.refl inv, ?_⟩
    simp [valueWord, natWord_of_lt (by omega : n < 2 ^ 63)]
  | false =>
    obtain ⟨g, hg, -, hent⟩ := hcover.entry .natPred (by simp [Rt.NatCells.natPrims])
    have hrep := slowHeap_natRep inv hy hcw hn
    rcases projCells_star hF hH hrun hsucc himmy hC hl ho hg hinc hu hwrap hp hok huq hnat
        (hent (by simp [decLeafPrims])) (fastLeaf_peel hF hH hsucc) hy hcw hrep hyf hdup hn
        inv rest with
      ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hpl, hss, hvw,
        -, -⟩ | hheap
    · exact .inl ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hpl,
        hss, hvw⟩
    · exact .inr hheap

/-! ## The instruction -/

/-- **The code of a projection**, by its three shapes: the predecessor of a raw `Nat.succ` operand
into a raw `x` or delivered tagged from a fresh register; `projCells` into a fresh register
untagged into a raw `x`; or `projCells` into `x`. A successful lowering reports `true`. -/
theorem instrCells_proj_cases {f : Fir.FunId} {R : Rt.NatCells.CellTables} {x y : VReg}
    {c : Key.CtorKey} {i : Nat} {st st' : St} {b : Bool}
    (h : (Rt.NatCells.instrRaw f R (.bind x (.proj y c i))).run st = .ok (b, st')) :
    b = true ∧
    ((R.base.known.natSucc = some c ∧ (R.varWidth f y).isSome = true ∧ i = 0 ∧
      ((∃ w, R.varWidth f x = some w ∧
          st' = { st with acc := .assign x (.bin .sub .w64 (.v y) (.imm 1)) :: st.acc }) ∨
        (R.varWidth f x = none ∧
          (Rt.NatCells.deliverCells R.leafAlloc x none ((R.varWidth f y).getD .w64)
            (.v st.fresh)).run
            { st with fresh := st.fresh + 1,
                      acc := .assign st.fresh (.bin .sub .w64 (.v y) (.imm 1)) :: st.acc } =
            .ok ((), st')))) ∨
     (¬ (R.base.known.natSucc = some c ∧ (R.varWidth f y).isSome = true) ∧
      ((∃ w s2, R.varWidth f x = some w ∧
          (Rt.NatCells.projCells f R st.fresh y c i).run { st with fresh := st.fresh + 1 } =
            .ok ((), s2) ∧
          (rawDstTail w x st.fresh).run s2 = .ok ((), st')) ∨
        (R.varWidth f x = none ∧ (Rt.NatCells.projCells f R x y c i).run st = .ok ((), st'))))) := by
  simp only [Rt.NatCells.instrRaw] at h
  by_cases h1 : (R.base.known.natSucc == some c && (R.varWidth f y).isSome) = true
  · rw [ite_eq_left h1] at h
    have h1' := h1
    rw [Bool.and_eq_true, beq_iff_eq] at h1'
    by_cases h2 : (i == 0) = true
    · rw [ite_eq_left h2] at h
      have hi0 : i = 0 := beq_iff_eq.mp h2
      cases hx : R.varWidth f x with
      | some w =>
        simp only [hx] at h
        obtain ⟨_, s1, h3, h4⟩ := run_bind h
        rw [assign_run] at h3
        simp only [Except.ok.injEq, Prod.mk.injEq] at h3
        obtain ⟨-, rfl⟩ := h3
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h4
        exact ⟨h4.1.symm, .inl ⟨h1'.1, h1'.2, hi0, .inl ⟨w, rfl, h4.2.symm⟩⟩⟩
      | none =>
        simp only [hx] at h
        obtain ⟨t, s1, h3, h4⟩ := run_bind h
        rw [freshReg_run] at h3
        simp only [Except.ok.injEq, Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        obtain ⟨_, s2, h5, h6⟩ := run_bind h4
        rw [assign_run] at h5
        simp only [Except.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨-, rfl⟩ := h5
        obtain ⟨_, s3, h7, h8⟩ := run_bind h6
        simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h8
        obtain ⟨hb, rfl⟩ := h8
        exact ⟨hb.symm, .inl ⟨h1'.1, h1'.2, hi0, .inr ⟨rfl, h7⟩⟩⟩
    · rw [ite_eq_right h2] at h
      obtain ⟨_, _, hthrow, _⟩ := run_bind h
      exact absurd (by rw [hthrow]; rfl) (throw_not_ok _ _)
  · rw [ite_eq_right h1] at h
    have h1' : ¬ (R.base.known.natSucc = some c ∧ (R.varWidth f y).isSome = true) := by
      rw [Bool.and_eq_true, beq_iff_eq] at h1
      exact h1
    cases hx : R.varWidth f x with
    | some w =>
      simp only [hx] at h
      obtain ⟨t, s1, h3, h4⟩ := run_bind h
      rw [freshReg_run] at h3
      simp only [Except.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      obtain ⟨_, s2, h5, h6⟩ := run_bind h4
      obtain ⟨u, s3, h7, h8⟩ := run_bind h6
      obtain ⟨_, s4, h9, h10⟩ := run_bind h8
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h10
      obtain ⟨hb, rfl⟩ := h10
      exact ⟨hb.symm, .inr ⟨h1', .inl ⟨w, s2, rfl, h5, run_bind_of h7 h9⟩⟩⟩
    | none =>
      simp only [hx] at h
      obtain ⟨_, s1, h3, h4⟩ := run_bind h
      simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h4
      obtain ⟨hb, rfl⟩ := h4
      exact ⟨hb.symm, .inr ⟨h1', .inr ⟨rfl, h3⟩⟩⟩

/-- A placement that is a literal is the literal of a natural below `2^63` on the same heap. -/
theorem placeNat_lit {H H' : Own.Heap true} {n m : Nat}
    (h : Own.Plain.placeNat H n = (.lit (.nat m), H')) : n = m ∧ H' = H ∧ n < 2 ^ 63 := by
  unfold Own.Plain.placeNat at h
  split at h
  · rename_i hlt
    simp only [Prod.mk.injEq, Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at h
    exact ⟨h.1, h.2.symm, hlt⟩
  · simp [Own.Heap.alloc] at h

/-- **`x := proj y c i` at a cell-lowering position.** From the register relation and the
`SlowHeap` state of the heap `H`, with the model's binding `v` read by `ProjModel`, the run of the
instruction's code reaches the next instruction's position with a `SlowStep` from `H` to the
model's heap `H'` (external counts `ext'`) and the register relation of the frame with `x` bound;
or it stops with `.heap`.

A raw `x` of width `w` holds a natural below `w.size` and `2^63` (`hfit`: the cells layout keeps a
64-bit raw register that no word operation defines only under a shape bound below `2^63`). The
`fail natOverflow` edges of the code are not taken: `natPred` has an entry (`EntriesCover`), a
64-bit raw `y`'s predecessor delivered tagged has the leaf allocator (`halloc`), and `untagW`
reads a natural below its width. -/
theorem CellsCursor.step_proj {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk P lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {x y : Nat} {c : Key.CtorKey} {i : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.proj y c i) :: tail)
    {bound : Nat} (real : x < bound) (supply : bound ≤ supOf fd)
    (himmT : ∀ z, R.immVar source.fn z =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains z)
    {T : Own.Tables} {ok : Own.Body → Prop} (hcover : EntriesCover R.slow lp T ok)
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {fns : IxCC.Rt.Rc.Array.Ops.Fns} (halloc : R.leafAlloc = some fns.alloc)
    (hfns : FnsOk lp fns (.packed .w64))
    {addresses : AddressMap} {S : StaticSet} {H H' : Own.Heap true} {mem : Memory}
    {ext ext' : Nat → Nat} {ctx base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (hlocs : ∀ z l, source.env.get? z = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    {v : Own.RVal}
    (model : ProjModel R.base.known source.env H target.env addresses mem ext y c i v H' ext')
    (hfit : ∀ w, R.varWidth source.fn x = some w →
      ∃ n, v = .lit (.nat n) ∧ n < w.size ∧ n < 2 ^ 63)
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (callers : List Lir.Frame) :
    (∃ (after : Lir.Frame) (mem' : Memory) (addresses' : AddressMap) (bump' : Word)
        (slots' : List Slot) (lists' : Nat → List Word) (S' : StaticSet) (cost : Nat),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) cost
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem S H' addresses' mem' ext' ctx base bump' limit regionBytes
        slots' lists' S' ∧
      CellsEnvRel R W fd addresses' S' bound
        { source with rest := tail, env := source.env.insert x v } after.env) ∨
    FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hi : Cfg.Instr.bind x (.proj y c i) ∈ block.body := by rw [← body]; simp
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hyNotFused : ¬ Rt.Proof.Fused R.base fd y :=
    instr_live (T := R.base) blockLookup body y (by simp [Cfg.Check.rhsVars])
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, st₁, hlow, hk⟩ := restCells_cons lowering unfused
  obtain ⟨rfl, hcases⟩ := instrCells_proj_cases hlow
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells hlow labeled opened
  have nextExt : Ext chunk st₁ := (restCells_grows rest labeled' opened').ext extension
  have hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord v := fun hm => by
    have h := hfun.bind block hb x _ hi hm
    cases h
  have haddr : ∀ (a' : AddressMap), (∀ l rc m b, H.cell? l = some (.live rc m b) →
      a' l = addresses l) → ∀ z l, source.env.get? z = some (.loc l) → a' l = addresses l :=
    fun a' hs z l hz =>
      let ⟨rc, m, b, hc⟩ := hlocs z l hz
      hs l rc m b hc
  have finish : ∀ (ρl' : Lir.Env) (mem' : Memory) (a' : AddressMap) (b' : Word)
      (sl' : List Slot) (li' : Nat → List Word) (S' : StaticSet) (cost : Nat),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) cost
        (Lir.atState mem' ctx source.fn (off + st₁.cur) st₁.acc.length ρl' callers) →
      SlowStep ok H addresses mem S H' a' mem' ext' ctx base b' limit regionBytes sl' li' S' →
      (¬ OmitW (R.varWidth source.fn) (Rt.Proof.Fused R.base fd) x →
        ∃ u, CellWord a' S' v u ∧ ρl'[x]? = some u) →
      (∀ w, R.varWidth source.fn x = some w → ∃ word, ρl'[x]? = some word ∧ RawValW w v word) →
      (∀ z, z < state.fresh → z ≠ x → ρl'[z]? = target.env[z]?) →
      ∃ (after : Lir.Frame) (mem' : Memory) (addresses' : AddressMap) (bump' : Word)
        (slots' : List Slot) (lists' : Nat → List Word) (S' : StaticSet) (cost : Nat),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) cost
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      SlowStep ok H addresses mem S H' addresses' mem' ext' ctx base bump' limit regionBytes
        slots' lists' S' ∧
      CellsEnvRel R W fd addresses' S' bound
        { source with rest := tail, env := source.env.insert x v } after.env := by
    intro ρl' mem' a' b' sl' li' S' cost hstar hss hword hraw hkeep
    refine ⟨Lir.Frame.mk source.fn (off + st₁.cur) st₁.acc.length ρl' [], mem', a', b',
      sl', li', S', cost, rfl, ?_, ?_, hss, ?_⟩
    · rw [fn, label, pos]; exact hstar
    · exact ⟨fd, block, function, starts, off, chunk, st₁, final,
        lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
        labeled', opened', Nat.le_trans fresh grows.fresh,
        ⟨pre ++ [.bind x (.proj y c i)], by simpa using body⟩, rfl, rfl, rfl⟩
    · exact env.bind_of hdefs hb hi (T := T) (H := H) trivial real hword hraw
        (fun z hz hzx => hkeep z (Nat.lt_of_lt_of_le hz hsup) hzx) (haddr a' hss.addrs)
        hss.statics hwl tail
  have stop : (∃ c', ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers)
      (clock + c') (.resource .heap)) →
      FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers) := by
    rintro ⟨c', h⟩
    rw [fn, label, pos]
    exact failsHeap_of_reaches (h 0)
  by_cases hrs : R.base.known.natSucc = some c ∧ (R.varWidth source.fn y).isSome = true
  · -- the predecessor of a raw `Nat.succ` operand
    rcases hcases with ⟨-, -, -, hA⟩ | ⟨hno, -⟩
    rotate_left
    · exact absurd hrs hno
    obtain ⟨hns, hwySome⟩ := hrs
    obtain ⟨wy, hwy⟩ := Option.isSome_iff_exists.1 hwySome
    rcases model with ⟨_, rfl, hext, u, n, hyu, hn, -, hpl⟩ | ⟨hne, -⟩
    rotate_left
    · exact absurd hns hne
    obtain ⟨uy, hρy, hrawY⟩ := env.raws.word hyu hwy
    obtain ⟨ny, rfl, hltWy, rfl⟩ := hrawY.lit
    simp only [Own.RVal.natIn, Option.some.injEq] at hn
    subst hn
    have hlt64 : n + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le hltWy (width_size_le_u64 wy)
    rcases hA with ⟨sw, hwx, rfl⟩ | ⟨hwx, hdeliv⟩
    · obtain ⟨m, rfl, hm, -⟩ := hfit sw hwx
      obtain ⟨rfl, rfl, -⟩ := placeNat_lit hpl
      subst hext
      have hexec : Lir.execList target.env mem ctx [.assign x (.bin .sub .w64 (.v y) (.imm 1))] =
          some (target.env.insert x (UInt64.ofNat n), mem) := by
        simp [lir_eval, hρy]
      have hstar := straight_star (rest := callers) (f' := state.fresh) targetLookup held nextExt
        opened (by simp [Lir.Stmt.isCall]) hexec
      exact .inl (finish _ mem addresses bump slots lists S 0 hstar
        (ext_refsIn_lit ext n ▸ SlowStep.refl inv)
        (fun hom => absurd (omitW_of_raw hwx) hom)
        (fun w hw => by
          rw [hwx] at hw
          cases hw
          exact ⟨_, by simp, hm, rfl⟩)
        (fun z _ hzx => Lir.env_insert_ne _ _ (Ne.symm hzx)))
    · rw [hwy, Option.getD_some] at hdeliv
      let s : Lir.Stmt := .assign state.fresh (.bin .sub .w64 (.v y) (.imm 1))
      have hlB : Labels { state with acc := [s].reverse ++ state.acc, fresh := state.fresh + 1 } :=
        labels_acc [s] _ labeled
      have hoB : Open { state with acc := [s].reverse ++ state.acc, fresh := state.fresh + 1 } :=
        open_acc [s] _ opened
      obtain ⟨hgD, _, _⟩ := mono_deliverCells _ x none wy (.v state.fresh) hdeliv hlB hoB
      have hCB := hgD.ext nextExt
      have hexec1 : Lir.execList target.env mem ctx [s] =
          some (target.env.insert state.fresh (UInt64.ofNat n), mem) := by
        simp [s, lir_eval, hρy]
      have hstar1 := straight_star (rest := callers) targetLookup held hCB opened
        (by simp [s, Lir.Stmt.isCall]) hexec1
      have hn64 : n < 2 ^ 64 := by omega
      have hev : (Lir.Arg.v state.fresh).eval (target.env.insert state.fresh (UInt64.ofNat n)) =
          some (UInt64.ofNat n) := by
        simp [Lir.Arg.eval]
      have hkeepB : ∀ (ρl' : Lir.Env), (∀ z, z < state.fresh + 1 → z ≠ x →
          ρl'[z]? = (target.env.insert state.fresh (UInt64.ofNat n))[z]?) →
          ∀ z, z < state.fresh → z ≠ x → ρl'[z]? = target.env[z]? := by
        intro ρl' hk z hz hzx
        rw [hk z (Nat.lt_succ_of_lt hz) hzx, Lir.env_insert_ne _ _ (Nat.ne_of_gt hz)]
      by_cases hw64 : wy = .w64
      · subst hw64
        rw [deliverCells_checked, halloc] at hdeliv
        rcases checked64Cells_counted_star (ctx := ctx) targetLookup held hfns hdeliv nextExt hlB
            (fun z hz => by cases hz; exact Nat.lt_succ_self _)
            (ρl := target.env.insert state.fresh (UInt64.ofNat n)) (u := UInt64.ofNat n)
            hev hnat inv callers with
          ⟨uw, mem'', v0, H'', a'', b'', sl'', li'', S'', ρl', c', hstar2, hx, hkeep2, hpl',
            hss, hvw, -, -⟩ | ⟨c', h⟩
        · rw [toNat_ofNat_lt hn64, hpl] at hpl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
          subst hext
          exact .inl (finish ρl' mem'' a'' b'' sl'' li'' S'' _ (hstar1.trans hstar2) hss
            (fun _ => ⟨uw, .inl hvw, hx⟩) (fun w hw => by rw [hwx] at hw; cases hw)
            (hkeepB ρl' hkeep2))
        · exact .inr (stop ⟨c', fun clock => by simpa using Sem.Reaches.star hstar1 (h clock)⟩)
      · obtain ⟨ρl', w0, hstar2, hx, hslot, hkeep2⟩ := deliverCells_raw_star (ctx := ctx)
          (addresses := addresses) (rest := callers) (mem := mem) targetLookup held hdeliv
          (fun h => hw64 h.2) nextExt hlB hoB hev
          (toNat_ofNat_lt hn64) (by omega) (fun _ h => by cases h)
        have hslot' : natWord n = some w0 := hslot
        have hn63 := natWord_lt hslot'
        rw [placeNat_small' hn63] at hpl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl
        subst hext
        exact .inl (finish ρl' mem addresses bump slots lists S _ (hstar1.trans hstar2)
          (ext_refsIn_lit ext n ▸ SlowStep.refl inv)
          (fun _ => ⟨w0, .inl hslot, hx⟩) (fun w hw => by rw [hwx] at hw; cases hw)
          (hkeepB ρl' fun z _ hzx => hkeep2 z hzx))
  · -- `projCells`, into `x` or into a fresh register untagged into a raw `x`
    rcases hcases with ⟨h1, h2, -, -⟩ | ⟨-, hB⟩
    · exact absurd ⟨h1, h2⟩ hrs
    have core : ∀ (d : VReg) (s0 s2 : St),
        (Rt.NatCells.projCells source.fn R d y c i).run s0 = .ok ((), s2) → Ext chunk s2 →
        Labels s0 → Open s0 → s0.cur = state.cur → s0.acc = state.acc →
        state.fresh ≤ s0.fresh →
        (∃ uw mem'' a'' b'' sl'' li'' S'' ρj c',
          Sem.Star (Lir.semStep lp)
            (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) c'
            (Lir.atState mem'' ctx source.fn (off + s2.cur) s2.acc.length ρj callers) ∧
          ρj[d]? = some uw ∧ (∀ z, z < s0.fresh → z ≠ d → ρj[z]? = target.env[z]?) ∧
          SlowStep ok H addresses mem S H' a'' mem'' ext' ctx base b'' limit regionBytes sl''
            li'' S'' ∧
          CellWord a'' S'' v uw) ∨
        ∃ c', ∀ clock, Sem.Reaches (Lir.semStep lp)
          (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers)
          (clock + c') (.resource .heap) := by
      intro d s0 s2 hpr hC2 hl0 ho0 hcur hacc hle
      rw [← hcur, ← hacc]
      rcases model with ⟨hsucc, rfl, hext, u, n, hyu, hn, hdup, hpl⟩ |
        ⟨hne, rfl, hext, addr, fieldW, hy, hload, hvw⟩
      · have hyw : R.varWidth source.fn y = none := by
          cases h : R.varWidth source.fn y with
          | none => rfl
          | some _ => exact absurd ⟨hsucc, by simp [h]⟩ hrs
        have hnotOm : ¬ OmitW (R.varWidth source.fn) (Rt.Proof.Fused R.base fd) y := by
          rintro (hf | hr)
          · exact hyNotFused hf
          · simp [hyw] at hr
        obtain ⟨wy, hcw, hρy⟩ := env.words.word hyu hnotOm
        have hyf : y < s0.fresh :=
          Nat.lt_of_lt_of_le (env.words.dom hyu) (Nat.le_trans hsup hle)
        have himm : R.immVar source.fn y = true → ImmVal u := fun h =>
          env.imm y u (by rw [← himmT]; exact h) hyu
        rcases projCells_succ_star targetLookup held hpr hsucc hC2 hl0 ho0 hcover hinc hu hwrap
            hp hok huq hnat hρy hcw hyf hn hdup himm inv callers with
          ⟨uw, mem'', r, H'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hpl', hss,
            hvw⟩ | hheap
        · rw [hpl] at hpl'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpl'
          subst hext
          exact .inl ⟨uw, mem'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hss, .inl hvw⟩
        · exact .inr hheap
      · subst hext
        exact .inl ⟨fieldW, mem, addresses, bump, slots, lists, S, target.env.insert d fieldW, 0,
          projCells_field_star targetLookup held hpr hne hC2 ho0 hy hload, by simp,
          fun z _ hzd => Lir.env_insert_ne _ _ (Ne.symm hzd), SlowStep.refl inv, .inl hvw⟩
    rcases hB with ⟨w, s2, hwx, hpr, htail'⟩ | ⟨hwx, hcode⟩
    rotate_left
    · rcases core x state st₁ hcode nextExt labeled opened rfl rfl (Nat.le_refl _) with
        ⟨uw, mem'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hss, hcw⟩ | hheap
      · exact .inl (finish ρj mem'' a'' b'' sl'' li'' S'' c' hstar hss (fun _ => ⟨uw, hcw, hx⟩)
          (fun w hw => by rw [hwx] at hw; cases hw) hkeep)
      · exact .inr (stop hheap)
    · have hmt : Mono (rawDstTail w x state.fresh) := by
        unfold rawDstTail assign
        exact Mono.bind' (mono_untagW w _) fun _ => Mono.emit' _
      obtain ⟨_, hl4, ho4⟩ := Mono.freshReg' (rfl : freshReg.run state = _) labeled opened
      obtain ⟨hg2, hl2, ho2⟩ := (MF.projCells' source.fn R state.fresh y c i).mono hpr hl4 ho4
      have hCt : Ext chunk s2 := (hmt htail' hl2 ho2).1.ext nextExt
      rcases core state.fresh _ s2 hpr hCt hl4 ho4 rfl rfl (Nat.le_succ _) with
        ⟨uw, mem'', a'', b'', sl'', li'', S'', ρj, c', hstar, hx, hkeep, hss, hcw⟩ | hheap
      · obtain ⟨m, rfl, hm, -⟩ := hfit w hwx
        have hrep : NatRep mem'' m uw := cellWord_natRep hss.inv.statics hcw
        obtain ⟨ρl', hstar3, hxr, hkeep3⟩ := rawDst_tail_star (ctx := ctx) (rest := callers)
          targetLookup held htail' nextExt hl2 ho2
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hg2.fresh) hx hrep hm
        exact .inl (finish ρl' mem'' a'' b'' sl'' li'' S'' _ (hstar.trans hstar3) hss
          (fun hom => absurd (omitW_of_raw hwx) hom)
          (fun w' hw' => by
            rw [hwx] at hw'
            cases hw'
            exact ⟨_, hxr, hm, rfl⟩)
          (fun z hz hzx => by
            rw [hkeep3 z (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hz) hg2.fresh) hzx,
              hkeep z (Nat.lt_succ_of_lt hz) (Nat.ne_of_lt hz)]))
      · exact .inr (stop hheap)

end IxCC.Cfg.Rc.Proof.Array.Cells
