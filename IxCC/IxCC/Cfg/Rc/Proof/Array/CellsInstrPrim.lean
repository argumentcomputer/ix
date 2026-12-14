import IxCC.Cfg.Rc.Proof.Array.CellsFoldLit

/-! # A `Nat` primitive of `Rt.NatCells.instrRaw` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`instrRaw_prim_sim` dispatches `x := op as` for a `Nat` primitive over the forms the lowering
chooses:

* a comparison read raw (`instrRaw_cmpRaw_sim`), with a wide side or with both sides raw;
* a comparison read tagged (`instrRaw_cmpTagged_sim`);
* a primitive into a raw `x` on raw 64-bit words (`instrRaw_natRaw64_sim`), when no operand is
  wide (`CellTables.rawNat64`);
* a primitive into a raw `x` through cells (`instrRaw_natRawDst_sim`) otherwise;
* a primitive into a tagged `x` (`instrRaw_natTagged_sim`);
* a primitive on literals, folded into either kind of `x` (`instrRaw_foldTagged_sim`,
  `instrRaw_foldRaw_sim`).

Each reaches the end of the instruction's code with a `SlowStep` from `H` to the model's heap,
the register relation with `x` bound and every register below `st.fresh` other than `x` kept, the
word of a tagged `x` being the cell word of its value; or it stops with `.heap`. -/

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

/-- The model reads one natural per operand. -/
theorem natArgs_length {ρ : Own.Env} {H : Own.Heap true} :
    ∀ {as : List Fir.Arg} {vs : List Own.RVal} {ns : List Nat}, Own.evalArgs ρ as = some vs →
      Own.Plain.natArgsIn H vs = some ns → ns.length = as.length
  | [], vs, ns, hvs, hns => by
    simp only [Own.evalArgs, Option.some.injEq] at hvs
    subst hvs
    simp only [Own.Plain.natArgsIn, Option.some.injEq] at hns
    subst hns
    rfl
  | a :: as, vs, ns, hvs, hns => by
    simp only [Own.evalArgs] at hvs
    cases ha : Own.evalArg ρ a with
    | none => simp [ha] at hvs
    | some v =>
      cases has : Own.evalArgs ρ as with
      | none => simp [ha, has] at hvs
      | some vs' =>
        simp only [ha, has, Option.some.injEq] at hvs
        subst hvs
        cases hn : v.natIn H with
        | none => simp [Own.Plain.natArgsIn, hn] at hns
        | some n =>
          cases hns' : Own.Plain.natArgsIn H vs' with
          | none => simp [Own.Plain.natArgsIn, hn, hns'] at hns
          | some ns' =>
            simp only [Own.Plain.natArgsIn, hn, hns', Option.some.injEq] at hns
            subst hns
            simp [natArgs_length has hns']
/-- A comparison is never lowered on raw 64-bit words (`CellTables.rawNat64`). -/
theorem rawNat64_of_compareOf {R : Rt.NatCells.CellTables} {f : Fir.FunId} {x : VReg}
    {op : Lam.Prim} {as : List Fir.Arg} {c : Lir.Cond} (hc : compareOf op = some c) :
    R.rawNat64 f x op as = false := by
  cases op <;> simp [compareOf] at hc <;>
    simp [Rt.NatCells.CellTables.rawNat64, LowerRaw.isNatRaw64]

/-- A comparison is never folded to a literal natural (`Rt.NatCells.litFold`). -/
theorem litFold_of_compareOf {op : Lam.Prim} {c : Lir.Cond} (hc : compareOf op = some c)
    (as : List Fir.Arg) : Rt.NatCells.litFold op as = none := by
  cases hlf : Rt.NatCells.litFold op as with
  | none => rfl
  | some m =>
    obtain ⟨ns, -, hs⟩ := litFold_sem hlf
    obtain ⟨_, h⟩ := sem_bool_of_compareOf_some hc hs
    cases h

/-- **`x := op as` for a `Nat` primitive in the cell layout.** From `CellsEnvRel` and the
`SlowHeap` state of the heap `H`, the run of the instruction's code reaches its end with a
`SlowStep` from `H` to the model's heap after the binding, the register relation of the frame with
`x` bound, every register below the starting `fresh` other than `x` kept, and, for a tagged `x`,
the cell word of its value in `x`; or it stops with `.heap`.

The table facts: a comparison's result is tagged (`hcmpx`); a tagged register certified below
`2^64` holds a natural below `2^64` (`hb64`); a raw `x` of width `w` receives a natural below
`w.size` and `2^63` (`hfit`); the leaf allocator is the `.packed .w64` allocator of `ta`
(`hfa`, `halloc`). The operand fact `htag64` bounds raw 64-bit operands below
`2^63` only where the lowering reads the operands tagged: not on raw words
(`CellTables.rawNat64`) and not in a comparison read raw (`CellTables.rawCompare`). -/
theorem instrRaw_prim_sim {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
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
    (hT : BoolsOk R.base) {te ee : Word} (hte : R.base.bools = some (te, ee))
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

end IxCC.Cfg.Rc.Proof.Array.Cells
