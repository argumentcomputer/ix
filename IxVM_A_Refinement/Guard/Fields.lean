import IxVM_A_Refinement.Guard.InferRep
import IxCK.Kernel.Semantics.Inductives.DeclNativeJ

/-! # Installation field sorts with actual classifier provenance

The checked field loop supplies its own sorts. Each sort retains the domain/context pointers,
actual classifier subcall, and zero-set agreement, so later consumers need not attach classifier
facts to an unrelated existential choice of typing derivations.
-/

namespace IxVM.Refinement.Core.GuardData

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open Ix.Kernel (Expr Level)
open Ix.Kernel.Rules (Infer Red)
open IxVM.Refinement.KernelLevels (RepKLevel)

/-- Evidence for one actually checked domain, including the physical classifier input. -/
def CheckedSortAt (c : ScopedCtx) (start : Heap F) (calls : List (Call F))
    (depth : Nat) (domain : KExpr) (sort : KLevel) : Prop :=
  ∃ (type : KExpr) (signature : KLevel) (Γ : Nat → KExpr)
    (input context predicted : SourceValue F) (before after : Heap F) (inner : List (Call F)),
    Infer c.env .full depth domain type ∧ Red c.env depth type (.sort sort) ∧
    Heap.Extends start before ∧ c.types Γ before depth context ∧
    Tm c.κ depth Γ before 0 domain input ∧
    ObsFn W "KernelGuard::sort_signature" [input, context] before predicted after inner ∧
    RepKLevel after signature predicted ∧ (∀ cl ∈ inner, cl ∈ calls) ∧
    ∀ φ, Level.eval φ sort = 0 ↔ Level.eval φ signature = 0

theorem CheckedSortAt.weaken {c : ScopedCtx} {start earlier : Heap F}
    {calls outer : List (Call F)} {depth : Nat} {domain : KExpr} {sort : KLevel}
    (checked : CheckedSortAt c start calls depth domain sort)
    (extension : Heap.Extends earlier start) (included : ∀ cl ∈ calls, cl ∈ outer) :
    CheckedSortAt c earlier outer depth domain sort := by
  obtain ⟨type, signature, Γ, input, context, predicted, before, after, inner,
    infer, reduce, visited, types, represented, observed, level, members, zero⟩ := checked
  exact ⟨type, signature, Γ, input, context, predicted, before, after, inner,
    infer, reduce, extension.trans visited, types, represented, observed, level,
    fun cl member => included cl (members cl member), zero⟩

/-- Actual assertion evidence retains the classifier's represented physical input. -/
theorem checked_sort_at {c : ScopedCtx} (hc : ScopedCoreFacts c)
    {d : Nat} {Γ : Nat → KExpr} {E : KExpr} {rc p ctx r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hg : CoreGood c cs)
    (hrc : c.rc h rc) (hctx : c.types Γ h d ctx) (hE : Tm c.κ d Γ h 0 E p)
    (ev : ObsFn W "KernelGuard::checked_sort" [rc, p, ctx] h r h' cs) :
    ∃ u, CheckedSortAt c h cs d E u := by
  obtain ⟨type, u, actual, signature, predicted, before, after, inner,
    infer, reduce, _, _, extension, observed, level, members, zero⟩ :=
      checked_sort_zero_iff hc hg hrc hctx hE ev
  exact ⟨u, type, signature, Γ, p, ctx, predicted, before, after, inner,
    infer, reduce, extension, types_mono extension hctx, hE.mono extension,
    observed, level, members, zero⟩

/-- With parameters already peeled, the actual installation loop chooses one sort per field
and retains each actual classifier call. -/
theorem check_fields_open {c : ScopedCtx} (hc : ScopedCoreFacts c) :
    ∀ (n : Nat) {d : Nat} {Γ : Nat → KExpr} {E body : KExpr} {fvs : List KExpr}
      {rc p ctx r : SourceValue F} {nf : F} {h h' : Heap F} {cs : List (Call F)},
      nf.val = n → Ix.Kernel.openPisAtFvars n E d = some (fvs, body) →
      CoreGood c cs → c.rc h rc → c.types Γ h d ctx → Tm c.κ d Γ h 0 E p →
      ObsFn W "KernelGuard::check_fields" [rc, p, .field 0, .field nf, ctx] h r h' cs →
      ∃ sorts : List KLevel, sorts.length = n ∧
        ∀ i < n, ∃ fv u, fvs[i]? = some fv ∧ sorts[i]? = some u ∧
          CheckedSortAt c h cs (d + i) fv.fvarTypeD u := by
  intro n
  induction n with
  | zero =>
    intro d Γ E body fvs rc p ctx r nf h h' cs _ _ _ _ _ _ _
    exact ⟨[], rfl, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    intro d Γ E body fvs rc p ctx r nf h h' cs hn hop hg hrc hctx hE ev
    have hn0 : nf ≠ 0 := by intro equal; rw [equal, ZMod.val_zero] at hn; omega
    match Obs.«KernelGuard::check_fields».obs ev with
    | .n0_n0 (hv28 := zero) .. => exact (hn0 (Value.field.inj zero)).elim
    | .other (hne183 := nonzero) .. => exact (nonzero rfl).elim
    | .n0_other (x_dom := dom) (x_body := tail) (m70 := checkedHeap)
        (cs80 := first) (cs110 := rest) (v116 := remaining) (m154 := nextHeap)
        (ld48 := loaded) (ev82 := checked) (op151 := subtracted) (hm162 := allocated)
        (ev112 := walked) (hc182 := events) .. =>
      obtain ⟨D, B, metadata, rfl, hD, hB, _⟩ := hE.forallE_of_load loaded
      simp only [Ix.Kernel.openPisAtFvars] at hop
      rcases opened : Ix.Kernel.openPisAtFvars n (B.instantiate1 (.fvar d D)) (d + 1) with
        _ | ⟨fvs', body'⟩ <;> rw [opened] at hop
      · exact nomatch hop
      · simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        have firstInside : ∀ cl ∈ first, cl ∈ cs := by intro cl member; rw [events]; simp [member]
        have restInside : ∀ cl ∈ rest, cl ∈ cs := by intro cl member; rw [events]; simp [member]
        obtain ⟨u, hu⟩ := checked_sort_at hc (hg.sub firstInside) hrc hctx hD checked
        have remainingValue : remaining = .field (nf - 1) := NatAux.sub_ok subtracted
        subst remainingValue allocated
        have decremented : (nf - 1).val = n := by have := NatAux.val_sub_one hn0; omega
        have extension := checked.heap_extends
        have cellExtension := Heap.Extends.snoc checkedHeap (.construct kexprListEnum "Cons" [dom, ctx])
        have allExtension := extension.trans cellExtension
        have newTypes := ProjAux.types_extend (types_mono extension hctx) (hD.mono extension)
        have newBody := Tm.open_body (Ghost.extend_at Γ d D) (Ghost.extend_below Γ d D)
          (hB.mono allExtension)
        obtain ⟨sorts, length, fields⟩ := ih decremented opened (hg.sub restInside)
          (hrc.mono allExtension) newTypes newBody walked
        refine ⟨u :: sorts, by simp [length], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨.fvar d D, u, rfl, rfl, ?_⟩
          simpa only [Nat.add_zero, Expr.fvarTypeD] using
            hu.weaken (Heap.Extends.refl h) firstInside
        | succ i =>
          obtain ⟨fv, v, hfv, hv, checkedField⟩ := fields i (by omega)
          refine ⟨fv, v, hfv, hv, ?_⟩
          have result := checkedField.weaken allExtension restInside
          simpa only [Nat.add_assoc, Nat.add_comm 1 i] using result

/-- The parameter-skipping arm preserves the field evidence and its original call provenance. -/
theorem check_fields_all {c : ScopedCtx} (hc : ScopedCoreFacts c) :
    ∀ (nP : Nat) {nF d : Nat} {Γ : Nat → KExpr} {E residual body : KExpr}
      {parameters fvs : List KExpr} {rc p ctx r : SourceValue F} {np nf : F}
      {h h' : Heap F} {cs : List (Call F)},
      np.val = nP → nf.val = nF →
      Ix.Kernel.openPisAtFvars nP E d = some (parameters, residual) →
      Ix.Kernel.openPisAtFvars nF residual (d + nP) = some (fvs, body) →
      CoreGood c cs → c.rc h rc → c.types Γ h d ctx → Tm c.κ d Γ h 0 E p →
      ObsFn W "KernelGuard::check_fields" [rc, p, .field np, .field nf, ctx] h r h' cs →
      ∃ sorts : List KLevel, sorts.length = nF ∧
        ∀ i < nF, ∃ fv u, fvs[i]? = some fv ∧ sorts[i]? = some u ∧
          CheckedSortAt c h cs (d + nP + i) fv.fvarTypeD u := by
  intro nP
  induction nP with
  | zero =>
    intro nF d Γ E residual body parameters fvs rc p ctx r np nf h h' cs
      hn hf opened openedFields hg hrc hctx hE ev
    have npZero := (ZMod.val_eq_zero np).mp hn
    subst np
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at opened
    obtain ⟨rfl, rfl⟩ := opened
    simpa only [Nat.add_zero] using
      check_fields_open hc nF hf (by simpa only [Nat.add_zero] using openedFields) hg hrc hctx hE ev
  | succ nP ih =>
    intro nF d Γ E residual body parameters fvs rc p ctx r np nf h h' cs
      hn hf opened openedFields hg hrc hctx hE ev
    have hn0 : np ≠ 0 := by intro equal; rw [equal, ZMod.val_zero] at hn; omega
    match Obs.«KernelGuard::check_fields».obs ev with
    | .n0_n0 (hv14 := zero) .. | .n0_other (hv14 := zero) .. =>
      exact (hn0 (Value.field.inj zero)).elim
    | .other (x_dom := dom) (x_body := tail) (cs221 := rest)
        (v226 := remaining) (m266 := nextHeap) (ld197 := loaded)
        (op256 := subtracted) (hm274 := allocated) (ev223 := walked) (hc294 := events) .. =>
      obtain ⟨D, B, metadata, rfl, hD, hB, _⟩ := hE.forallE_of_load loaded
      simp only [Ix.Kernel.openPisAtFvars] at opened
      rcases openedTail : Ix.Kernel.openPisAtFvars nP (B.instantiate1 (.fvar d D)) (d + 1) with
        _ | ⟨parameters', residual'⟩ <;> rw [openedTail] at opened
      · exact nomatch opened
      · simp only [Option.some.injEq, Prod.mk.injEq] at opened
        obtain ⟨rfl, rfl⟩ := opened
        have restInside : ∀ cl ∈ rest, cl ∈ cs := by intro cl member; rw [events]; simp [member]
        have remainingValue : remaining = .field (np - 1) := NatAux.sub_ok subtracted
        subst remainingValue allocated
        have decremented : (np - 1).val = nP := by have := NatAux.val_sub_one hn0; omega
        have extension := Heap.Extends.snoc h (.construct kexprListEnum "Cons" [dom, ctx])
        have newTypes := ProjAux.types_extend hctx hD
        have newBody := Tm.open_body (Ghost.extend_at Γ d D) (Ghost.extend_below Γ d D)
          (hB.mono extension)
        have nextFields : Ix.Kernel.openPisAtFvars nF residual' (d + 1 + nP) = some (fvs, body) := by
          simpa only [Nat.add_assoc, Nat.add_comm 1 nP] using openedFields
        obtain ⟨sorts, length, fields⟩ := ih decremented hf openedTail nextFields
          (hg.sub restInside) (hrc.mono extension) newTypes newBody walked
        refine ⟨sorts, length, fun i hi => ?_⟩
        obtain ⟨fv, u, hfv, hu, checked⟩ := fields i hi
        refine ⟨fv, u, hfv, hu, ?_⟩
        have result := checked.weaken extension restInside
        simpa only [Nat.add_assoc, Nat.add_comm 1 nP] using result

/-- The Prop constructor's ordinary field-sort witnesses can be chosen from the new checked
loop itself, with classifier provenance for exactly those witnesses. Large elimination is
handled separately by the native constructor route. -/
theorem check_fields_sorts {c : ScopedCtx} (hc : ScopedCoreFacts c)
    {nP nF : Nat} {Γ : Nat → KExpr} {E residual body : KExpr}
    {parameters fvs : List KExpr} {rc p ctx r : SourceValue F} {np nf : F}
    {h h' : Heap F} {cs : List (Call F)} (resultSort : KLevel)
    (hp : np.val = nP) (hf : nf.val = nF)
    (opened : Ix.Kernel.openPisAtFvars nP E 0 = some (parameters, residual))
    (openedFields : Ix.Kernel.openPisAtFvars nF residual nP = some (fvs, body))
    (hg : CoreGood c cs) (hrc : c.rc h rc) (hctx : c.types Γ h 0 ctx)
    (hE : Tm c.κ 0 Γ h 0 E p)
    (ev : ObsFn W "KernelGuard::check_fields" [rc, p, .field np, .field nf, ctx] h r h' cs) :
    ∃ sorts : List KLevel,
      Ix.Kernel.Semantics.FieldSortsJ Ix.Kernel.Model.rulesJ c.env true false resultSort
        nP fvs [] nF sorts ∧
      ∀ i < nF, ∃ fv u, fvs[i]? = some fv ∧ sorts[i]? = some u ∧
        CheckedSortAt c h cs (nP + i) fv.fvarTypeD u := by
  obtain ⟨sorts, length, fields⟩ := check_fields_all hc nP hp hf opened
    (by simpa only [Nat.zero_add] using openedFields) hg hrc hctx hE ev
  simp only [Nat.zero_add] at fields
  refine ⟨sorts, ⟨length, fun i hi => ?_⟩, fields⟩
  obtain ⟨fv, u, hfv, hu, checked⟩ := fields i hi
  obtain ⟨type, _, _, _, _, _, _, _, _, infer, reduce, _⟩ := checked
  exact ⟨fv, type, u, hfv, hu, infer, reduce, (fun impossible => nomatch impossible),
    (fun _ impossible => nomatch impossible)⟩

/-- For a single-constructor index-free proposition, the outer check necessarily invokes the
field loop. The alternative nonzero certificate contradicts the supplied semantic zero-set. -/
theorem check_prop_fields_call {c : ScopedCtx} (hc : ScopedCoreFacts c)
    {Γ : Nat → KExpr} {u : KLevel} {rc level p np nf r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hg : CoreGood c cs)
    (represented : RepKLevel h u level) (zero : ∀ φ, Level.eval φ u = 0)
    (ev : ObsFn W "KernelGuard::check_prop_fields"
      [rc, level, .field 1, .field 0, p, np, nf] h r h' cs) :
    ∃ before context inner, Heap.Extends h before ∧ c.types Γ before 0 context ∧
      ObsFn W "KernelGuard::check_fields" [rc, p, np, nf, context] before r h' inner ∧
      (∀ cl ∈ inner, cl ∈ cs) := by
  match Obs.«KernelGuard::check_prop_fields».obs ev with
  | .other (hne181 := nonone) .. => exact (nonone rfl).elim
  | .n1_other (hne172 := nonzero) .. => exact (nonzero rfl).elim
  | .n1_n0_n1 (m30 := compared) (m54 := zeroHeap) (m110 := contextHeap)
      (cs73 := inner) (hm62 := zeroAllocated) (ev43 := comparison)
      (hm118 := contextAllocated) (ev75 := walked) (hc122 := events) .. =>
    subst zeroAllocated contextAllocated
    have extension := (Heap.Extends.snoc h (.construct klevelEnum "Zero" [])).trans
      (comparison.heap_extends.trans (Heap.Extends.snoc compared (.construct kexprListEnum "Nil" [])))
    refine ⟨_, _, inner, extension, ?_, walked, fun cl member => ?_⟩
    · exact ⟨Decl.typesRep_alloc_nil c.κ Γ compared, Decl.ghostScoped_zero Γ⟩
    · rw [events]; simp [member]
  | .n1_n0_other (m30 := compared) (cs149 := inner) (hm62 := allocated)
      (ev43 := comparison) (ev151 := nonzero) (heq166 := answer) (hc171 := events) .. =>
    subst allocated
    have extension := (Heap.Extends.snoc h (.construct klevelEnum "Zero" [])).trans
      comparison.heap_extends
    have included : ∀ cl ∈ inner, cl ∈ cs := by intro cl member; rw [events]; simp [member]
    have spec := Registry.induction c (scoped_steps c hc) (.infer .level_may_be_nonzero)
      _ _ _ _ _ nonzero
    have result := spec level u rfl (hg.sub included) ⟨u, represented.mono extension, LvEq.refl u⟩
    exact (result.2 (by rw [answer]; exact Core.field_one_ne_zero) zero).elim

/-- A successful outer check for a structure-like proposition supplies actual checked field
sorts, with provenance relative to the entire outer invocation. -/
theorem check_prop_fields_sorts {c : ScopedCtx} (hc : ScopedCoreFacts c)
    {nP nF : Nat} {Γ : Nat → KExpr} {E residual body : KExpr}
    {parameters fvs : List KExpr} {rc level p r : SourceValue F} {np nf : F}
    {h h' : Heap F} {cs : List (Call F)} {u : KLevel}
    (hp : np.val = nP) (hf : nf.val = nF)
    (opened : Ix.Kernel.openPisAtFvars nP E 0 = some (parameters, residual))
    (openedFields : Ix.Kernel.openPisAtFvars nF residual nP = some (fvs, body))
    (hg : CoreGood c cs) (hrc : c.rc h rc) (hE : Tm c.κ 0 Γ h 0 E p)
    (represented : RepKLevel h u level) (zero : ∀ φ, Level.eval φ u = 0)
    (ev : ObsFn W "KernelGuard::check_prop_fields"
      [rc, level, .field 1, .field 0, p, .field np, .field nf] h r h' cs) :
    ∃ sorts : List KLevel,
      Ix.Kernel.Semantics.FieldSortsJ Ix.Kernel.Model.rulesJ c.env true false u
        nP fvs [] nF sorts ∧
      ∀ i < nF, ∃ fv v, fvs[i]? = some fv ∧ sorts[i]? = some v ∧
        CheckedSortAt c h cs (nP + i) fv.fvarTypeD v := by
  obtain ⟨before, context, inner, extension, types, walked, included⟩ :=
    check_prop_fields_call (Γ := Γ) hc hg represented zero ev
  obtain ⟨sorts, sorted, checked⟩ := check_fields_sorts hc u hp hf opened openedFields
    (hg.sub included) (hrc.mono extension) types (hE.mono extension) walked
  refine ⟨sorts, sorted, fun i hi => ?_⟩
  obtain ⟨fv, v, hfv, hv, field⟩ := checked i hi
  exact ⟨fv, v, hfv, hv, field.weaken extension included⟩

end IxVM.Refinement.Core.GuardData
