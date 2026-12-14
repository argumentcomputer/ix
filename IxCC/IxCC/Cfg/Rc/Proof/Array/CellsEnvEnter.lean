import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert

/-! # Entering a block: binding parameters in the cells register relation (`CellsEnvEnter`)

A jump, a switch arm or a call binds a block's parameters to the values its operands carry: the
model with `Own.bindAll`, the machine with `Lir.bindParams`, in the same order, so a parameter
named twice holds its last value in both. `CellsEnvRel.bindParams` carries the register relation
across it, from each parameter's word in the form `CellsEnvRel.insert_of` takes (the cell word of
the value when the parameter is in the tagged relation, its raw word when it is a raw register).
`ImmEnv` and the word clause of the entered environment are premises; `ImmEnv.bindAll` gives the
first when no parameter is an immediate-known register, `FrameWL.bindAll` the second from the
parameters' values. A callee's frame starts from the empty relation (`CellsEnvRel.empty`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap)

/-- A word for the value `v` at the register `x`: the cell word when `x` is outside `D`, the raw
word of width `w` when `x` has width `w`. -/
def ParamWord (addresses : AddressMap) (S : StaticSet) (D : Nat → Prop)
    (width : Nat → Option Src.Width) (x : Nat) (v : Own.RVal) (u : Lir.Word) : Prop :=
  (¬ D x → CellWord addresses S v u) ∧ ∀ w, width x = some w → RawValW w v u

/-- One register bound to a word that relates its value keeps `CellWords`. -/
theorem CellWords.insert_word {addresses : AddressMap} {S : StaticSet} {D : Nat → Prop}
    {bound : Nat} {source : Own.Env} {target target' : Lir.Env}
    (h : CellWords addresses S D bound source target) {x : Nat} {v : Own.RVal} {u : Lir.Word}
    (hx : x < bound) (hw : ¬ D x → CellWord addresses S v u) (hu : target'[x]? = some u)
    (hkeep : ∀ y, y < bound → y ≠ x → target'[y]? = target[y]?) :
    CellWords addresses S D bound (source.insert x v) target' where
  dom := fun {y _} hy => by
    rw [Src.NatMap.get?_insert] at hy
    split at hy
    · rename_i e
      subst e
      exact hx
    · exact h.dom hy
  word := fun {y _} hy hD => by
    rw [Src.NatMap.get?_insert] at hy
    split at hy
    · rename_i e
      subst e
      cases hy
      exact ⟨u, hw hD, hu⟩
    · rename_i ne
      obtain ⟨w, hcw, hρ⟩ := h.word hy hD
      exact ⟨w, hcw, (hkeep y (h.dom hy) ne).trans hρ⟩

/-- **Binding parameters** keeps the tagged and the raw register relations, and the machine's
binding succeeds. -/
theorem cellWords_bindParams {addresses : AddressMap} {S : StaticSet} {D : Nat → Prop}
    {width : Nat → Option Src.Width} {bound : Nat} :
    ∀ {params : List Nat} {values : List Own.RVal} {words : List Lir.Word}
      {source : Own.Env} {target : Lir.Env},
      CellWords addresses S D bound source target → RawWordsW width source target →
      (∀ (i : Nat) x v u, params[i]? = some x → values[i]? = some v → words[i]? = some u →
        ParamWord addresses S D width x v u) →
      params.length = values.length → values.length = words.length →
      (∀ x ∈ params, x < bound) →
      ∃ after, Lir.bindParams target params words = some after ∧
        CellWords addresses S D bound (Own.bindAll source params values) after ∧
        RawWordsW width (Own.bindAll source params values) after
  | [], [], [], _, target, hw, hr, _, _, _, _ => ⟨target, rfl, hw, hr⟩
  | [], _ :: _, _, _, _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, _, _, hl, _ => by simp at hl
  | x :: params, v :: values, u :: words, source, target, hw, hr, hslot, hl1, hl2, hb => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1 hl2
    have hx : x < bound := hb x List.mem_cons_self
    obtain ⟨hcw, hraw⟩ := hslot 0 x v u rfl rfl rfl
    have same : ∀ y, y < bound → y ≠ x → (target.insert x u)[y]? = target[y]? :=
      fun y _ ne => Lir.env_insert_ne _ _ (Ne.symm ne)
    have hw' := hw.insert_word hx hcw (Lir.env_insert_self ..) same
    have hr' := hr.insert_raw hw.dom hraw (Lir.env_insert_self ..) same
    obtain ⟨after, hbind, hw'', hr''⟩ := cellWords_bindParams hw' hr'
      (fun i y w' u' => hslot (i + 1) y w' u') hl1 hl2
      (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    exact ⟨after, hbind, hw'', hr''⟩

/-- No parameter is an immediate-known register: binding them keeps `ImmEnv`. -/
theorem ImmEnv.bindAll {imm : Src.NatSet} :
    ∀ {params : List Nat} {values : List Own.RVal} {ρ : Own.Env},
      ImmEnv imm ρ → (∀ x ∈ params, imm.contains x = false) →
      ImmEnv imm (Own.bindAll ρ params values)
  | [], _, _, h, _ => h
  | _ :: _, [], _, h, _ => h
  | x :: params, v :: values, ρ, h, hp => by
    refine ImmEnv.bindAll (params := params) (values := values) (fun y w hy hg => ?_)
      (fun y hy => hp y (List.mem_cons_of_mem _ hy))
    rw [Src.NatMap.get?_insert] at hg
    split at hg
    · rename_i e
      subst e
      rw [hp y List.mem_cons_self] at hy
      cases hy
    · exact h y w hy hg

/-- Binding parameters keeps the word clause, given a word for each member parameter. -/
theorem FrameWL.bindAll {W : WordDefs.WordDefs} {fr : Cfg.Frame}
    (h : NatCells.WordLits.FrameWL W fr) {params : List Nat} {values : List Own.RVal}
    (hp : ∀ (i : Nat) x v, params[i]? = some x → values[i]? = some v → W.mem fr.fn x = true →
      NatCells.WordLits.IsWord v)
    {fr' : Cfg.Frame} (hfn : fr'.fn = fr.fn) (henv : fr'.env = Own.bindAll fr.env params values) :
    NatCells.WordLits.FrameWL W fr' := by
  intro x v hm hg
  rw [henv] at hg
  rw [hfn] at hm
  rcases NatCells.WordLits.bindAll_get? _ _ _ _ _ hg with h0 | ⟨i, hx, hv⟩
  · exact h x v hm h0
  · exact hp i x v hx hv hm

/-- **Entering a block**: binding its parameters (`params`, every one below `bound`) to `values`
with machine words `words` keeps the register relation of an activation of `fd` for the entered
frame `fr'` (same function, environment `Own.bindAll fr.env params values`), given each
parameter's word (`ParamWord`), `ImmEnv` and the word clause of the entered frame. -/
theorem CellsEnvRel.bindParams {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {fd : Cfg.Fun} {addresses : AddressMap} {S : StaticSet} {bound : Nat} {fr : Cfg.Frame}
    {ρl : Lir.Env} (h : CellsEnvRel R W fd addresses S bound fr ρl)
    {params : List Nat} {values : List Own.RVal} {words : List Lir.Word}
    (hslot : ∀ (i : Nat) x v u, params[i]? = some x → values[i]? = some v → words[i]? = some u →
      ParamWord addresses S (OmitW (R.varWidth fr.fn) (Rt.Proof.Fused R.base fd))
        (R.varWidth fr.fn) x v u)
    (hl1 : params.length = values.length) (hl2 : values.length = words.length)
    (hb : ∀ x ∈ params, x < bound) :
    ∃ after, Lir.bindParams ρl params words = some after ∧
      ∀ fr' : Cfg.Frame, fr'.fn = fr.fn → fr'.env = Own.bindAll fr.env params values →
        ImmEnv (Rt.NatCells.immVarsOf (R.varWidth fr.fn) fd) fr'.env →
        NatCells.WordLits.FrameWL W fr' →
        CellsEnvRel R W fd addresses S bound fr' after := by
  obtain ⟨after, hbind, hw, hr⟩ := cellWords_bindParams h.words h.raws hslot hl1 hl2 hb
  refine ⟨after, hbind, fun fr' hfn henv himm hwl => ?_⟩
  exact {
    words := by rw [hfn, henv]; exact hw
    raws := by rw [hfn, henv]; exact hr
    imm := by rw [hfn]; exact himm
    wl := hwl }

/-- **A callee's frame before its parameters**: the empty environment is related to any
registers. -/
theorem CellsEnvRel.empty {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {fd : Cfg.Fun} {addresses : AddressMap} {S : StaticSet} {bound : Nat} {fr : Cfg.Frame}
    (henv : fr.env = .leaf) (ρl : Lir.Env) : CellsEnvRel R W fd addresses S bound fr ρl where
  words := {
    dom := fun {y _} hy => by
      rw [henv] at hy
      cases y <;> cases hy
    word := fun {y _} hy _ => by
      rw [henv] at hy
      cases y <;> cases hy }
  raws := by rw [henv]; exact RawWordsW.empty
  imm := fun y v _ hy => by rw [henv] at hy; cases y <;> cases hy
  wl := fun y v _ hy => by rw [henv] at hy; cases y <;> cases hy

end IxCC.Cfg.Rc.Proof.Array.Cells
