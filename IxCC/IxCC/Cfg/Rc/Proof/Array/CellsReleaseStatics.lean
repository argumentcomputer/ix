import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Rt.Rc.Array.Proof.FreeLeaf

/-! # A counted release keeps the static leaf cells (`IxCC.Cfg.Rc.Proof.Array.Cells`)

Static leaf cells of program literals live in `.reserved` arena slots (`StaticHome`). The releases
`Rt.Rc.Gen.decArr` and `Rt.Rc.Gen.freeLeaf` write only bytes of live, pending and free slots and the
class-head table (`decArr_release_unified_reserved`, `freeLeaf_release_unified_kept`), so they keep
every byte of a reserved slot (`ReservedFrame`) and with it every static cell
(`StaticNatCells.of_reservedFrame`).

A release reaches only words that are `valueWord`s of the owned heap: its walk starts at the
released value's `valueWord` and descends through fields that `UnifiedLiveCell` describes by
`valueWord`. It therefore never meets a static cell's address as a field word; the frame argument
does not depend on that, but the release theorems' invariant does.

`decArr`'s release is stated for every return of the procedure: a return is unique
(`returns0_det`), because a run that has returned to a caller whose function is not in the program
cannot step further. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady Returns0 Returns1 decArrEnv ReservedFrame
  InReserved ReservedKept)
open IxCC.Lir (Word)
open IxCC.X86 (Memory)

/-- **A frame over reserved slots keeps the static cells homed in them.** -/
theorem StaticNatCells.of_reservedFrame {mem mem' : Memory} {S : StaticSet} {slots : List Slot}
    (hS : StaticNatCells mem S) (home : StaticHome slots S) (hf : ReservedFrame slots mem mem') :
    StaticNatCells mem' S :=
  hS.frame hf (fun a n limbs hSa hc k hk1 hk2 hnot => hnot (by
    obtain ⟨slot, hs, hk, ha, hb⟩ := home a n hSa
    have hlen : staticExtent n = Rc.Array.arrayPayloadOffset + 8 * limbs.length := by
      rw [staticExtent, hc.limbs_eq, List.length_map]
    subst ha
    exact ⟨slot, hs, hk, hk1, by omega⟩))

/-- Two runs from one state that each end where no step follows end in the same state. -/
theorem star_stop_det {σ α : Type} {step : σ → Sem.Step σ α} {t₁ t₂ : σ}
    (hs₂ : ∀ s' b, step t₂ ≠ .next s' b) {s : σ} {c₁ : Nat} (h₁ : Sem.Star step s c₁ t₁) :
    (∀ s' b, step t₁ ≠ .next s' b) → ∀ {c₂ : Nat}, Sem.Star step s c₂ t₂ → t₁ = t₂ := by
  induction h₁ with
  | refl =>
    intro hs₁ c₂ h₂
    cases h₂ with
    | refl => rfl
    | free hs _ => exact absurd hs (hs₁ _ _)
    | charge hs _ => exact absurd hs (hs₁ _ _)
  | free hs _ ih =>
    intro hs₁ c₂ h₂
    cases h₂ with
    | refl => exact absurd hs (hs₂ _ _)
    | free hs' h' => rw [hs] at hs'; cases hs'; exact ih hs₁ h'
    | charge hs' _ => rw [hs] at hs'; cases hs'
  | charge hs _ ih =>
    intro hs₁ c₂ h₂
    cases h₂ with
    | refl => exact absurd hs (hs₂ _ _)
    | free hs' _ => rw [hs] at hs'; cases hs'
    | charge hs' h' => rw [hs] at hs'; cases hs'; exact ih hs₁ h'

/-- **A procedure returns at most one memory.** -/
theorem returns0_det {P : Lir.Program} {fn : Nat} {env : Lir.Env} {mem : Memory} {ctx : Word}
    {c₁ c₂ : Nat} {mem₁ mem₂ : Memory} (h₁ : Returns0 P fn env mem ctx c₁ mem₁)
    (h₂ : Returns0 P fn env mem ctx c₂ mem₂) : mem₁ = mem₂ := by
  let caller : Lir.Frame := { fn := P.funcs.size, label := 0, pos := 0, env := {}, dsts := [] }
  have hn : P.funcs[P.funcs.size]? = none := by simp
  have hstop : ∀ (m : Memory) s' b, Lir.semStep P (Lir.State.mk m ctx [caller]) ≠ .next s' b := by
    intro m s' b h
    rw [Lir.semStep_next] at h
    simp [Lir.step, caller] at h
  have := star_stop_det (hstop mem₂) (h₁ caller [] rfl) (hstop mem₁) (h₂ caller [] rfl)
  exact congrArg Lir.State.mem this

/-- **A release by `decArr` keeps every static leaf cell** (the body of `DecArrKeepsStatics`). -/
theorem decArr_keeps_statics_body :
    ∀ (lp : Lir.Program) (fn : Nat), lp.funcs[fn]? = some Rt.Rc.Gen.decArr →
      ∀ (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
        (ctx base bump limit : Word) (slots : List Slot) (lists : Nat → List Word)
        (S : StaticSet) (v : Own.RVal) (w : Word) (c : Nat) (mem' : Memory),
        UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [v]) ctx base bump
          limit slots lists →
        StaticNatCells mem S → StaticHome slots S → valueWord addresses v = some w →
        Returns0 lp fn (decArrEnv w) mem ctx c mem' → StaticNatCells mem' S := by
  intro lp fn hfn H addresses mem ext ctx base bump limit slots lists S v w c mem' hready hS home
    hw hret
  obtain ⟨_, mem0, _, _, _, _, hres, _, _, _, _, hret0⟩ :=
    Rt.Rc.Array.decArr_release_unified_reserved hfn hready hw
  rw [returns0_det hret hret0]
  exact hS.of_reservedFrame home hres

/-- **The static drop keeps every static leaf cell and its slot** (the body of
`FreeLeafKeepsStatics`). -/
theorem freeLeaf_keeps_statics :
    ∀ (lp : Lir.Program) (fn : Nat), lp.funcs[fn]? = some Rt.Rc.Gen.freeLeaf →
      ∀ (H : Own.Heap true) (addresses : AddressMap) (mem : Memory) (ext : Nat → Nat)
        (ctx base bump limit : Word) (slots : List Slot) (lists : Nat → List Word)
        (S : StaticSet) (v : Own.RVal) (w : Word),
        UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [v]) ctx base bump
          limit slots lists →
        StaticNatCells mem S → StaticHome slots S → valueWord addresses v = some w →
        (∀ l, v = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
          ∀ k, Own.Rc.refsIn k body.fields = 0) →
        ∃ (H' : Own.Heap true) (mem' : Memory) (slots' : List Slot) (lists' : Nat → List Word),
          Own.Rc.dropAll H [v] = some H' ∧
          UnifiedAllocatorReady H' addresses mem' ext ctx base bump limit slots' lists' ∧
          Rt.Rc.Array.LiveTagPreserved H' addresses mem mem' ∧
          Returns1 lp fn (decArrEnv w) mem ctx 0 1 mem' ∧ StaticNatCells mem' S ∧
          StaticHome slots' S := by
  intro lp fn hfn H addresses mem ext ctx base bump limit slots lists S v w hready hS home hw hleaf
  obtain ⟨H', mem', slots', lists', hkept, hres, hdrop, hready', _, htag, hret⟩ :=
    Rt.Rc.Array.freeLeaf_release_unified_kept hfn hready hw hleaf
  exact ⟨H', mem', slots', lists', hdrop, hready', htag, hret, hS.of_reservedFrame home hres,
    home.mono hkept⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
