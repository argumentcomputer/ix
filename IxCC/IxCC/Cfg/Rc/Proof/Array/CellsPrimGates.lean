import IxCC.Cfg.Rc.Proof.Array.CellsInstrPrim

/-! # The result bound of a raw destination from the layout (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A register the cell layout keeps raw at width `w` passes `NatCells.keepsRaw`: its certified shape
is below `w.size`, and at 64 bits below `2^63` unless the register is word-defined. A value of such
a shape holds a natural below both bounds (`fit_of_keepsRaw`). A `Nat` primitive's result is
never word-defined, so `instrRaw_prim_sim'` takes the result bound `hfit` of `instrRaw_prim_sim`
from the layout and the result's certified shape. -/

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

/-- **A value of a shape `keepsRaw` keeps at width `w`**, not word-defined, holds a natural below
`w.size` and below `2^63`. -/
theorem fit_of_keepsRaw {cert : Fir.Shape.ShapeCert} {H : Own.Heap true} {v : Own.RVal}
    {wv : Fir.Val} {σ : Shape.Shape} {w : Src.Width}
    (hk : NatCells.keepsRaw w σ false = true) (hden : Own.Proof.Den H v wv)
    (hv : Fir.Shape.ValOk cert Fir.Shape.arrEnc σ wv) :
    ∀ k, v.natIn H = some k → k < w.size ∧ k < 2 ^ 63 := by
  intro k hk'
  simp only [NatCells.keepsRaw, Bool.and_eq_true, Bool.or_false, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at hk
  obtain ⟨hle, hw⟩ := hk
  obtain ⟨n, hn, hin, -⟩ := ValOk_of_den_natLt_cells hden hv hle
  rw [hin] at hk'
  cases hk'
  refine ⟨hn, ?_⟩
  rcases hw with hw | hw
  · cases w with
    | w64 => exact absurd rfl hw
    | _ => exact Nat.lt_of_lt_of_le hn (by decide)
  · obtain ⟨m, hm, hin', -⟩ := ValOk_of_den_natLt_cells hden hv hw
    rw [hin] at hin'
    cases hin'
    exact hm

/-- **`instrRaw_prim_sim` with the result bound from the layout.** For a raw `x` of width `w` the
layout's `keepsRaw` (`hkeeps`) and the certified shape of the model's result (`hden`, `hval`)
bound the result below `w.size` and `2^63`. -/
theorem instrRaw_prim_sim' {f : Fir.FunId} {lp : Lir.Program} {ctx : Word} {fn : Nat}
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
    {inc uq p : Nat} (hinc : R.slow.inc = some inc) (hu : R.slow.unique = some uq)
    (hwrap : lp.funcs[inc]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Procs.inc) {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (hok : ArrWrapperOk lp t wrapId ll)
    (huq : lp.funcs[uq]? = some (Cfg.Rc.ArrayUniq.wrapEnsureUniqFunc t (.packed .w64)))
    (hnat : ∀ m, ok (Own.natBody m))
    {ta : Ops.Fns} (hfa : FnsOk lp ta (.packed .w64)) (halloc : R.leafAlloc = some ta.alloc)
    {addresses : AddressMap} {S : StaticSet} {fr : Cfg.Frame} {ρl : Lir.Env}
    {H H' : Own.Heap true} {mem : Memory} {ext : Nat → Nat}
    {base bump limit : Word} {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (hfn : fr.fn = f) (rel : CellsEnvRel R W fd addresses S bound fr ρl)
    (himmT : ∀ y, R.immVar f y = (Rt.NatCells.immVarsOf (R.varWidth f) fd).contains y)
    (hlive : ∀ a ∈ as, LiveArg (Rt.Proof.Fused R.base fd) a)
    {v : Own.RVal}
    (heval : Own.Plain.evalRhs (ownTables R.base) fr.env H (.prim op as) = .ok (v, H'))
    (hdup : ∀ vs, Own.evalArgs fr.env as = some vs → ∀ u ∈ vs, Own.Rc.CanDup H u)
    (hlocs : ∀ y l, fr.env.get? y = some (.loc l) → ∃ rc m b, H.cell? l = some (.live rc m b))
    (hlit : Rt.NatCells.litFold op as = none → R.rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true → R.rawCompare f a b = false) →
      ∀ k, .lit (.nat k) ∈ as → k < 2 ^ 63)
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
      (R.varWidth f x = none → ∃ w, ρl'[x]? = some w ∧ CellWord addresses' S' v w)) ∨
    ∃ c, ∀ clock, Sem.Reaches (Lir.semStep lp)
      (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) (clock + c)
      (.resource .heap) := by
  have hword : W.mem f x = false := by
    cases hm : W.mem f x with
    | false => rfl
    | true =>
      rcases NatCells.WordLits.wordRhs_prim (hfun.bind blk hb x _ hi hm) with
        ⟨w', wop, rfl, -⟩ | ⟨aop, rfl⟩ <;> simp [Rt.NatCells.isNatPrim] at hop
  refine instrRaw_prim_sim hF hH hfun hdefs hb hi hop hrun hC hl ho hsup hx hgcd hT hte hcover
    hinc hu hwrap hp hok huq hnat hfa halloc hfn rel himmT hlive heval hdup hlocs hlit htag64 hcmpx
    hb64
    (fun w hw => fit_of_keepsRaw (by rw [← hword]; exact hkeeps w hw) hden hval) inv rest

end IxCC.Cfg.Rc.Proof.Array.Cells
