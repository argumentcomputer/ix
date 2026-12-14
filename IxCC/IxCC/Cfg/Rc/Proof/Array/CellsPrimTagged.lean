import IxCC.Cfg.Rc.Proof.Array.CellsPrimDispatch
import IxCC.Cfg.Rc.Proof.Array.CellsPrimPow

/-! # A tagged `Nat` primitive on coerced operands (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.primCells f T Sl failHere x op las known` with a library entry for `op`, after the
operands have been coerced to tagged words `las`. Each operand word represents its natural
(`RepArgs`) and is a slow-edge argument of its value (`SlowArg`); an operand flagged known, or an
immediate, denotes a natural below `2^63`.

* `primCells_nat_star`: a natural result. `natPow` calls its entry directly
  (`primCells_pow_star`); every other primitive is `guarded` with the fast leaf of
  `primCells_value`/`primCells_pred` (`guarded_entry_star`).
* `primCells_dec_star`: a decision (`natBeq`, `natBle`, `natBlt`), by `guarded_dec_entry_star`
  with the fast leaf of `primCells_dec`.

The premise that the operands left out of the tag test hold immediates is discharged here
(`untested_sound`, `untested_beq_pre`, `untested_imm_pre`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- What the operand flags promise: a known operand, and an immediate operand, denote a natural
below `2^63`. -/
def KnownArgs (las : List Lir.Arg) (known : List Bool) (ns : List Nat) : Prop :=
  ListRel (fun (p : Lir.Arg × Bool) n => (p.2 = true → n < 2 ^ 63) ∧
      (∀ w, p.1 = .imm w → n < 2 ^ 63))
    (las.zip (known ++ List.replicate las.length false)) ns

/-- The operands a tag test reads are operands. -/
theorem mem_untested {op : Lam.Prim} {as : List Lir.Arg} {known : List Bool} {a : Lir.Arg}
    (h : a ∈ Rt.NatCells.untested op as known) : a ∈ as := by
  unfold Rt.NatCells.untested at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨⟨b, k⟩, hp, hb⟩ := List.mem_filterMap.mp h
    have hbm : b ∈ as := (List.of_mem_zip hp).1
    cases b with
    | imm w => simp at hb
    | v y =>
      by_cases hk : k = true
      · simp [hk] at hb
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact hbm

/-- Operands that all evaluate give a list of words for any sub-list. -/
theorem evalArgs_of_forall {ρ : Lir.Env} :
    ∀ {ts : List Lir.Arg}, (∀ a ∈ ts, ∃ w, a.eval ρ = some w) → ∃ tws, Lir.evalArgs ρ ts = some tws
  | [], _ => ⟨[], rfl⟩
  | a :: ts, h => by
    obtain ⟨w, hw⟩ := h a List.mem_cons_self
    obtain ⟨tws, htws⟩ := evalArgs_of_forall (ts := ts) fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨w :: tws, by simp [Lir.evalArgs_cons, hw, htws, bind, pure]⟩

/-- Every operand of `RepArgs` evaluates. -/
theorem repArgs_eval {ρ : Lir.Env} {mem : Memory} :
    ∀ {as : List Lir.Arg} {ns : List Nat}, RepArgs ρ mem as ns →
      ∀ a ∈ as, ∃ w, a.eval ρ = some w
  | [], [], .nil, _, ha => by cases ha
  | b :: as, _ :: _, .cons ⟨w, hw, _⟩ hr, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨w, hw⟩
    · exact repArgs_eval hr a ha

/-- The words of the tag-tested operands. -/
theorem untested_eval {ρ : Lir.Env} {mem : Memory} {op : Lam.Prim} {as : List Lir.Arg}
    {known : List Bool} {ns : List Nat} (hrep : RepArgs ρ mem as ns) :
    ∃ tws, Lir.evalArgs ρ (Rt.NatCells.untested op as known) = some tws :=
  evalArgs_of_forall fun a ha => repArgs_eval hrep a (mem_untested ha)

/-- The binary shape of a primitive's operands, from a result of its semantics. -/
theorem sem_binary {op : Lam.Prim} (hw : op.isWord = false) (hpred : op ≠ .natPred)
    {ns : List Nat} {r : Src.PrimResult} (h : op.sem ns = some r) :
    ∃ na nb, ns = [na, nb] := by
  cases op with
  | word => cases hw
  | arr => simp [Lam.Prim.sem] at h
  | natPred => exact absurd rfl hpred
  | _ =>
    match ns, h with
    | [na, nb], _ => exact ⟨na, nb, rfl⟩
    | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Lam.Prim.sem] at h

/-- The unary shape of `natPred`'s operands. -/
theorem sem_pred {ns : List Nat} {r : Src.PrimResult} (h : Lam.Prim.natPred.sem ns = some r) :
    ∃ n, ns = [n] := by
  match ns, h with
  | [n], _ => exact ⟨n, rfl⟩
  | [], h | _ :: _ :: _, h => simp [Lam.Prim.sem] at h

/-- Two lists in relation with a two-element list have two elements. -/
theorem listRel_two {α β : Type} {R : α → β → Prop} {as : List α} {b1 b2 : β}
    (h : ListRel R as [b1, b2]) : ∃ a1 a2, as = [a1, a2] := by
  match as, h with
  | [a1, a2], _ => exact ⟨a1, a2, rfl⟩

/-- A list in relation with a one-element list has one element. -/
theorem listRel_one {α β : Type} {R : α → β → Prop} {as : List α} {b : β}
    (h : ListRel R as [b]) : ∃ a, as = [a] := by
  match as, h with
  | [a], _ => exact ⟨a, rfl⟩

/-- **A tagged `Nat` primitive with a natural result and a library entry.** From the open block
the run reaches the join with `x` holding a word of the model's placement of `n`, or stops with
`.heap`. -/
theorem primCells_nat_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hgcd : lp.funcs[T.natGcd]? = some Procs.natGcd)
    {Sl : Rt.NatCells.NatSlow} {x : VReg} {op : Lam.Prim} {las : List Lir.Arg}
    {known : List Bool} {st st' : St}
    (hrun : (Rt.NatCells.primCells f T Sl Rt.NatCells.failHere x op las known).run st =
      .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st)
    (hw : op.isWord = false) (hdec : op ∉ decLeafPrims)
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    {ok : Own.Body → Prop} (hnat : ∀ m, ok (Own.natBody m)) (hentry : EntryOk lp g op ok)
    {ρ : Lir.Env} {H0 : Own.Heap true} {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    {S : StaticSet} {vs : List Own.RVal} {ns : List Nat} {n : Nat}
    (hargs : ListRel (SlowArg ρ addresses S) las vs) (hreads : ∀ a ∈ las, ArgReads st.fresh a)
    (hrep : RepArgs ρ mem las ns) (hk : KnownArgs las known ns)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.nat n))
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ uw mem'' r H'' addresses'' bump'' slots'' lists'' S'' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem'' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some uw ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      Own.Plain.placeNat H0 n = (r, H'') ∧
      SlowStep ok H0 addresses mem S H'' addresses'' mem'' (fun k => ext k + Own.Rc.refsIn k [r])
        ctx base bump'' limit regionBytes slots'' lists'' S'' ∧
      valueWord addresses'' r = some uw ∧
      NatRep mem'' n uw ∧
      ((n < 2 ^ 63 ∧ uw = UInt64.ofNat (2 * n + 1)) ∨
        ∃ cls cap limbs, BigNat.NatLeafCell mem'' uw 1 cls cap limbs n)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
      (.resource .heap) := by
  have hbeq : op ≠ .natBeq := fun h => hdec (by subst h; simp [decLeafPrims])
  obtain ⟨tws, htsw⟩ := untested_eval (op := op) (known := known) hrep
  have htsr : ∀ a ∈ Rt.NatCells.untested op las known, ArgReads st.fresh a :=
    fun z hz => hreads z (mem_untested hz)
  have himm : (∀ w ∈ tws, w &&& 1 = 1) → ImmArgs ρ las ns := fun hall =>
    untested_sound htsw hall hrep (untested_cover hbeq hk)
  by_cases hpow : op = .natPow
  · subst hpow
    exact primCells_pow_star hF hH hrun hC hl ho hg hi hu hwrap hp hok huq hnat hentry hargs
      hreads hdup hns hsem inv rest
  by_cases hpred : op = .natPred
  · subst hpred
    obtain ⟨m, rfl⟩ := sem_pred hsem
    obtain ⟨a, rfl⟩ := listRel_one hrep
    obtain ⟨fast, heq, hfast⟩ := primCells_pred (lp := lp) (ctx := ctx) (fn := fn) (off := off)
      (C := C) hF hH T Sl Rt.NatCells.failHere x a known
    rw [heq] at hrun
    exact guarded_entry_star hF hH hrun hC hl ho hg hi hu hwrap hp hok huq hnat hentry hfast
      hargs hreads htsr htsw himm hdup hns hsem trivial inv rest
  · obtain ⟨na, nb, rfl⟩ := sem_binary hw hpred hsem
    obtain ⟨a, b, rfl⟩ := listRel_two hrep
    have hop : op ∈ valueLeafPrims := by
      cases op <;> simp_all [valueLeafPrims, decLeafPrims, Lam.Prim.isWord]
    obtain ⟨fast, heq, hfast⟩ := primCells_value (lp := lp) (ctx := ctx) (fn := fn) (off := off)
      (C := C) hF hH hgcd Sl Rt.NatCells.failHere x hop a b known
    rw [heq] at hrun
    exact guarded_entry_star hF hH hrun hC hl ho hg hi hu hwrap hp hok huq hnat hentry hfast
      hargs hreads htsr htsw himm hdup hns hsem trivial inv rest

/-- **A tagged comparison with a library entry.** From the open block the run reaches the join
with `x` holding the constructor word of the model's decision, or stops with `.heap`. -/
theorem primCells_dec_star {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
    {F : Lir.Func} {off : Nat} {starts : NatMap Nat} {C : List PBlock}
    (hF : lp.funcs[fn]? = some F) (hH : Holds f F off starts C)
    {T : Tables} (hT : BoolsOk T) {t e : Word} (hte : T.bools = some (t, e))
    {Sl : Rt.NatCells.NatSlow} {x : VReg} {op : Lam.Prim} {las : List Lir.Arg}
    {known : List Bool} {st st' : St}
    (hrun : (Rt.NatCells.primCells f T Sl Rt.NatCells.failHere x op las known).run st =
      .ok ((), st'))
    (hC : Ext C st') (hl : Labels st) (ho : Open st) (hdec : op ∈ decLeafPrims)
    {g inc uq p : Nat} (hg : Sl.entry op = some g) (hi : Sl.inc = some inc)
    (hu : Sl.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {tf : ArrStaticFns}
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc tf (.packed .w64)))
    {ok : Own.Body → Prop} (hentry : EntryDecOk lp g op (ownTables T) ok)
    {ρ : Lir.Env} {H0 H' : Own.Heap true} {addresses : AddressMap} {mem : Memory}
    {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Word}
    {S : StaticSet} {vs : List Own.RVal} {ns : List Nat} {b : Bool} {v : Own.RVal}
    (hargs : ListRel (SlowArg ρ addresses S) las vs) (hreads : ∀ a ∈ las, ArgReads st.fresh a)
    (hrep : RepArgs ρ mem las ns) (hk : KnownArgs las known ns)
    (hdup : ∀ v ∈ vs, Own.Rc.CanDup H0 v) (hns : Own.Plain.natArgsIn H0 vs = some ns)
    (hsem : op.sem ns = some (.bool b))
    (heval : Own.Plain.evalPrim (ownTables T) H0 op vs = .ok (v, H'))
    (inv : SlowHeap ok H0 addresses mem ext ctx base bump limit regionBytes slots lists S)
    (rest : List Lir.Frame) :
    (∃ mem' addresses' bump' slots' lists' S' ρj c,
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) c
        (Lir.atState mem' ctx fn (off + st'.cur) st'.acc.length ρj rest) ∧
      ρj[x]? = some (if b then t else e) ∧ (∀ y, y < st.fresh → y ≠ x → ρj[y]? = ρ[y]?) ∧
      H' = H0 ∧
      SlowStep ok H0 addresses mem S H0 addresses' mem' ext ctx base bump' limit regionBytes
        slots' lists' S' ∧
      valueWord addresses' v = some (if b then t else e)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρ rest) (clock + c)
      (.resource .heap) := by
  have hw : op.isWord = false := by
    simp only [decLeafPrims, List.mem_cons, List.mem_nil_iff, or_false] at hdec
    rcases hdec with rfl | rfl | rfl <;> rfl
  have hpred : op ≠ .natPred := by
    rintro rfl; simp [decLeafPrims] at hdec
  obtain ⟨na, nb, rfl⟩ := sem_binary hw hpred hsem
  obtain ⟨a, b', rfl⟩ := listRel_two hrep
  obtain ⟨tws, htsw⟩ := untested_eval (op := op) (known := known) hrep
  have htsr : ∀ z ∈ Rt.NatCells.untested op [a, b'] known, ArgReads st.fresh z :=
    fun z hz => hreads z (mem_untested hz)
  obtain ⟨fast, pre, heq, hfast, hpre⟩ := primCells_dec (lp := lp) (ctx := ctx) (fn := fn)
    (off := off) (C := C) hF hH hte Sl Rt.NatCells.failHere x hdec a b' known
  rw [heq] at hrun
  have hpre' : (∀ w ∈ tws, w &&& 1 = 1) →
      ∀ ρ' : Lir.Env, (∀ y, y < st.fresh → ρ'[y]? = ρ[y]?) → pre ρ' mem [na, nb] := by
    rcases hpre with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
    · exact untested_beq_pre (by simp) hreads hrep hk htsw
    · exact untested_imm_pre hne hreads hrep hk htsw
  exact guarded_dec_entry_star hF hH hrun hC hl ho hg hi hu hwrap hp huq hT hte hentry hfast
    hargs hreads htsr htsw hpre' hdup hns hsem heval inv rest

end IxCC.Cfg.Rc.Proof.Array.Cells
