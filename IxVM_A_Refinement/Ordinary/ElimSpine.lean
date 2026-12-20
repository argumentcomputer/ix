import IxVM_A_Refinement.Decl.NativeFront
import IxVM_A_Refinement.Ingress.RawAnnotationErasure
import IxVM_A.Obs.KernelGuard
import IxVM_A_Refinement.Ordinary.FirstMember

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (KExpr KKey KLevel W kexprEnum kexprListEnum load_cell_ne load_cell)
open IxVM.Refinement.Decl (RawTmExact)
open IxVM.Refinement.KernelLevels (RepKLevel)
open Ix.Kernel (Expr Level)

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 100000

inductive EndsAt : Nat → KExpr → Level → Prop
  | sort {u} : EndsAt 0 (.sort u) u
  | pi {n dom body bi u} (tail : EndsAt n body u) : EndsAt (n + 1) (.forallE dom body bi) u

theorem EndsAt.erase {n : Nat} {e : KExpr} {u : Level} (p : EndsAt n e u) :
    EndsAt n e.eraseMeta u := by
  induction p with
  | sort => exact .sort
  | pi _ ih => exact .pi ih

theorem EndsAt.restore {n : Nat} {e : KExpr} {u : Level} (p : EndsAt n e.eraseMeta u) :
    EndsAt n e u := by
  induction e generalizing n with
  | sort _ => cases p; exact .sort
  | forallE _ _ _ _ ih => cases p with | pi rest => exact .pi (ih rest)
  | _ => cases p

theorem binderPlan {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {p : SV} (rep : RawTmExact κ d Γ h k R E p) :
    ∃ plan, Ingress.HeapBinderLevels h p plan := by
  induction rep with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ => exact ⟨_, .bvar cell⟩
  | sort cell _ => exact ⟨_, .sort cell⟩
  | const cell _ _ => exact ⟨_, .const cell⟩
  | litNat cell _ _ | litStr cell _ _ => exact ⟨_, .lit cell⟩
  | app cell _ _ f a =>
    obtain ⟨_, func⟩ := f
    obtain ⟨_, arg⟩ := a
    exact ⟨_, .app cell func arg⟩
  | lam cell _ _ level t b =>
    obtain ⟨_, dom⟩ := t
    obtain ⟨_, body⟩ := b
    exact ⟨_, .lam cell level dom body⟩
  | forallE cell _ _ level t b =>
    obtain ⟨_, dom⟩ := t
    obtain ⟨_, body⟩ := b
    exact ⟨_, .forallE cell level dom body⟩
  | letE cell _ _ _ t v b =>
    obtain ⟨_, dom⟩ := t
    obtain ⟨_, val⟩ := v
    obtain ⟨_, body⟩ := b
    exact ⟨_, .letE cell dom val body⟩
  | proj cell _ _ p =>
    obtain ⟨_, inner⟩ := p
    exact ⟨_, .proj cell inner⟩

private theorem raw_sort_of_load {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {R E : KExpr} {p level : SourceValue F}
    (rep : RawTmExact κ d Γ h k R E p)
    (loaded : loadValue h p = .ok (.construct kexprEnum "Srt" [level])) :
    ∃ sort, R = .sort sort := by
  cases rep with
  | sort cell represented => exact ⟨_, rfl⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | const cell _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    exact (load_cell_ne cell loaded (by decide)).elim

theorem endOfFormer {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (n : Nat) {k : Nat} {raw E : KExpr} {p : SV} {h h' : Heap F} {cs : List (Call F)},
      n < 18446744069414584321 →
      RawTmExact κ 0 Γ h k raw E p →
      ObsFn W "KernelCheck::former_is_tele" [p, .field (n : F)] h (.field 1) h' cs →
      ∃ u, EndsAt n raw u
  | 0, _, _, _, _, _, _, _, _, rep, seen => by
    match Obs.«KernelCheck::former_is_tele».obs seen with
    | .n0_Srt (ld26 := ld) .. =>
      obtain ⟨s, rfl⟩ := raw_sort_of_load rep ld
      exact ⟨s, .sort⟩
    | .n0_other (he47 := hr) .. | .other_other (he125 := hr) .. => exact nomatch hr
    | .other_Forall (hne50 := hne) .. => exact absurd rfl hne
  | n + 1, _, _, _, _, _, _, _, small, rep, seen => by
    match Obs.«KernelCheck::former_is_tele».obs seen with
    | .n0_Srt (hv14 := hv) .. | .n0_other (hv14 := hv) .. =>
      exact absurd hv (Decl.succ_field_ne_zero_bounded small)
    | .other_other (he125 := hr) .. => exact nomatch hr
    | .other_Forall (ld65 := ld) (op118 := op) (ev95 := tail) .. =>
      obtain ⟨_, _, _, _, _, rfl, rfl, _, body, _⟩ := rep.forallE_of_load ld
      rw [Decl.evalBinOp_sub_succ n op] at tail
      obtain ⟨u, endAt⟩ := endOfFormer n (by omega) body tail
      exact ⟨u, .pi endAt⟩

private theorem keepHead {h h' : Heap F} {cs : List (Call F)}
    {p fuel output : SV} {tag : String} {args : List SV}
    (loaded : loadValue h p = .ok (.construct kexprEnum tag args))
    (form : tag = "Srt" ∨ tag = "Forall")
    (head : ObsFn W "KernelGuard::head" [p, fuel] h output h' cs) : output = p ∧ h' = h := by
  match Obs.«KernelGuard::head».obs head with
  | .n0 (heq40 := he) .. | .other_other (heq453 := he) .. =>
    exact absurd (Value.field.inj he) (by decide)
  | .other_Srt (he75 := hr) (he76 := hh) .. | .other_Forall (he104 := hr) (he105 := hh) .. =>
    exact ⟨hr, hh⟩
  | .other_Lam (ld60 := ld) .. | .other_Const (ld60 := ld) ..
  | .other_App (ld60 := ld) .. | .other_Let (ld60 := ld) .. =>
    have same := (Value.construct.inj (Except.ok.inj (loaded.symm.trans ld))).2.1
    rcases form with rfl | rfl <;> exact absurd same (by decide)

theorem endOfSort {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {u : Level} :
    ∀ (n : Nat) {k : Nat} {raw E : KExpr} {rc p ctx result : SV} {h h' : Heap F} {cs : List (Call F)},
      n < 18446744069414584321 → EndsAt n raw u → RawTmExact κ 0 Γ h k raw E p →
      ObsFn W "KernelCheck::get_result_sort_level" [rc, p, .field (n : F), ctx] h result h' cs →
      RepKLevel h' u result
  | 0, _, _, _, _, _, _, _, _, _, _, _, spine, rep, ev => by
    cases spine
    cases rep with
    | sort cell level =>
      match Obs.«KernelCheck::get_result_sort_level».obs ev with
      | .n0 (ev14 := guardHead) (ld55 := ld) (he69 := hr) (he70 := hh) .. =>
        obtain ⟨rfl, rfl⟩ := keepHead (Core.loadValue_enum_cell cell) (.inl rfl) guardHead
        obtain ⟨_, fields⟩ := load_cell cell ld
        injection fields with eq
        subst eq
        rw [hr, hh]
        exact level
      | .other (hne73 := ne) .. => exact (ne (by simp)).elim
  | n + 1, _, _, _, _, _, _, _, _, _, _, small, spine, rep, ev => by
    cases spine with
    | pi rest =>
      cases rep with
      | forallE cell _ body _ =>
        match Obs.«KernelCheck::get_result_sort_level».obs ev with
        | .n0 (hv43 := hv) .. => exact absurd hv (Decl.succ_field_ne_zero_bounded small)
        | .other (ev14 := guardHead) (ld88 := ld) (op149 := op) (hm160 := alloc) (ev117 := visit) .. =>
          obtain ⟨rfl, rfl⟩ := keepHead (Core.loadValue_enum_cell cell) (.inr rfl) guardHead
          obtain ⟨_, fields⟩ := load_cell cell ld
          have eq := (List.cons.inj (List.cons.inj fields).2).1
          subst eq
          subst alloc
          rw [Decl.evalBinOp_sub_succ n op] at visit
          exact endOfSort n (by omega) rest (body.mono (Heap.Extends.snoc _ _)) visit

end IxVM_A.Ordinary
