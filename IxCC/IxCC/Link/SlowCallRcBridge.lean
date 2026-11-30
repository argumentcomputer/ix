import IxCC.Link.Slow
import IxCC.Link.SlowCallRc
import IxCC.Cfg.Rc.Proof.Array.NatSlowStep

/-! # Bridging `IxCC.Link.SlowCallsRc` to `Cfg.Rc.Proof.Array.SlowEntriesRc`

Connects lane nat-link's slow-call contract (`IxCC.Link.SlowCallsRc`, built from `linkFir`,
`NatLib.Spec`, `NatLib.TotalBig`, and `CalleeRefinesRc`) directly to lane nat-rc's O6 entry
contract (`IxCC.Cfg.Rc.Proof.Array.SlowEntriesRc`, consumed by `arrNat_prim_cursor_step`):

* `slowProcs_entryOf`: every `Cfg.Rc.NatLower.entryOf E op = some s` for `slowProcs base L = some E`
  is `base + e` with `L.entry op = some e`.
* `SlowCallRc.toNatSlowStep`: field-for-field conversion from `IxCC.Link.SlowCallRc` to
  `IxCC.Cfg.Rc.Proof.Array.SlowCallRc`.
* `SlowCallsRc.toSlowEntriesRc` / `slowEntriesRc_of_linkFir`: builds `SlowEntriesRc lp E boolVal`
  for all 16 arbitrary-precision `Nat` primitives directly from `linkFir` and `slowProcs`. -/

set_option autoImplicit false

namespace IxCC.Link

private theorem slowFn_eq_some {base : Nat} {L : NatLib} {op : Lam.Prim} {s : Fir.FunId}
    (h : slowFn base L op = some s) : ∃ e, L.entry op = some e ∧ s = base + e := by
  unfold slowFn at h
  cases he : L.entry op with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨e, rfl, h.symm⟩

private theorem option_bind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- Every slow-path entry in `E` produced by `slowProcs base L = some E` comes from `L.entry`
shifted by `base`. -/
theorem slowProcs_entryOf {base : Nat} {L : NatLib} {E : Cfg.Rc.NatLower.Entries}
    (hp : slowProcs base L = some E) {op : Lam.Prim} {s : Lir.FunId}
    (he : Cfg.Rc.NatLower.entryOf E op = some s) :
    ∃ e, L.entry op = some e ∧ s = base + e := by
  unfold slowProcs at hp
  simp only [Bind.bind, Pure.pure] at hp
  obtain ⟨eAdd, hAdd, hp⟩ := option_bind_eq_some hp
  obtain ⟨eSub, hSub, hp⟩ := option_bind_eq_some hp
  obtain ⟨ePred, hPred, hp⟩ := option_bind_eq_some hp
  obtain ⟨eMul, hMul, hp⟩ := option_bind_eq_some hp
  obtain ⟨eDiv, hDiv, hp⟩ := option_bind_eq_some hp
  obtain ⟨eMod, hMod, hp⟩ := option_bind_eq_some hp
  obtain ⟨ePow, hPow, hp⟩ := option_bind_eq_some hp
  obtain ⟨eGcd, hGcd, hp⟩ := option_bind_eq_some hp
  obtain ⟨eBeq, hBeq, hp⟩ := option_bind_eq_some hp
  obtain ⟨eBle, hBle, hp⟩ := option_bind_eq_some hp
  obtain ⟨eBlt, hBlt, hp⟩ := option_bind_eq_some hp
  obtain ⟨eLand, hLand, hp⟩ := option_bind_eq_some hp
  obtain ⟨eLor, hLor, hp⟩ := option_bind_eq_some hp
  obtain ⟨eXor, hXor, hp⟩ := option_bind_eq_some hp
  obtain ⟨eShl, hShl, hp⟩ := option_bind_eq_some hp
  obtain ⟨eShr, hShr, hp⟩ := option_bind_eq_some hp
  simp only [Option.some.injEq] at hp
  subst hp
  cases op <;> simp only [Cfg.Rc.NatLower.entryOf, Cfg.Rc.NatLower.slowOf] at he
  · cases he; exact slowFn_eq_some hAdd
  · cases he; exact slowFn_eq_some hSub
  · cases he; exact slowFn_eq_some hMul
  · cases he; exact slowFn_eq_some hDiv
  · cases he; exact slowFn_eq_some hMod
  · cases he; exact slowFn_eq_some hPow
  · cases he; exact slowFn_eq_some hGcd
  · cases he; exact slowFn_eq_some hBeq
  · cases he; exact slowFn_eq_some hBle
  · cases he; exact slowFn_eq_some hLand
  · cases he; exact slowFn_eq_some hLor
  · cases he; exact slowFn_eq_some hXor
  · cases he; exact slowFn_eq_some hShl
  · cases he; exact slowFn_eq_some hShr
  · cases he; exact slowFn_eq_some hPred
  · cases he; exact slowFn_eq_some hBlt
  · cases he
  · cases he

/-- `IxCC.Link.SlowCallRc` implies `IxCC.Cfg.Rc.Proof.Array.SlowCallRc` (field-for-field
equivalent). -/
theorem SlowCallRc.toNatSlowStep {lp : Lir.Program} {g : Lir.FunId} {op : Lam.Prim}
    {boolVal : Bool → Own.RVal} (h : SlowCallRc lp g op boolVal) :
    Cfg.Rc.Proof.Array.SlowCallRc lp g op boolVal := by
  intro H addresses mem external context base bump limit slots lists args ns ws r hpre hsem
  have hpre' : RcPre H addresses mem external context base bump limit slots lists args ns ws :=
    { ok := hpre.ok, ready := hpre.ready, nats := hpre.nats, words := hpre.words }
  refine Rt.BigNat.ProcSpec.mono (h H addresses mem external context base bump limit slots lists
      args ns ws r hpre' hsem) ?_
  intro mem' w ⟨H', addresses', bump', slots', lists', v, hstep, hok', had, hready', hres, hvw⟩
  refine ⟨H', addresses', bump', slots', lists', v,
    { grow := hstep.grow, old := hstep.old, new := hstep.new, fresh := hstep.fresh },
    hok', had, hready', ?_, hvw⟩
  cases r with
  | nat n => exact hres
  | bool b => exact hres

/-- `IxCC.Link.SlowCallsRc` for `L` at `base` yields `Cfg.Rc.Proof.Array.SlowEntriesRc` for
`slowProcs base L = some E`. -/
theorem SlowCallsRc.toSlowEntriesRc {lp : Lir.Program} {base : Nat} {L : NatLib}
    {E : Cfg.Rc.NatLower.Entries} {boolVal : Bool → Own.RVal}
    (hp : slowProcs base L = some E) (h : SlowCallsRc lp base L boolVal) :
    Cfg.Rc.Proof.Array.SlowEntriesRc lp E boolVal := by
  intro op s hs
  obtain ⟨e, he, rfl⟩ := slowProcs_entryOf hp hs
  exact (h op e he).toNatSlowStep

/-- End-to-end construction of N2's O6 `SlowEntriesRc` directly from `linkFir`, `slowProcs`,
`CalleeRefinesRc`, `NatLib.Spec`, and `NatLib.TotalBig`. -/
theorem slowEntriesRc_of_linkFir {lp : Lir.Program} {P : Fir.Program} {L : NatLib}
    {linked : Linked} {E : Cfg.Rc.NatLower.Entries} {boolVal : Bool → Own.RVal}
    (hlink : linkFir P L.prog = .ok linked)
    (hp : slowProcs P.size L = some E)
    (hdist : P.known.boolTrue ≠ P.known.boolFalse)
    (href : ∀ op e, L.entry op = some e →
      CalleeRefinesRc lp (P.size + e) linked.prog (slowHookAt P.size L) boolVal)
    (hspec : L.Spec) (htot : L.TotalBig) :
    Cfg.Rc.Proof.Array.SlowEntriesRc lp E boolVal :=
  (SlowCallRc.fromLinkFir hlink hdist href hspec htot).toSlowEntriesRc hp

end IxCC.Link
