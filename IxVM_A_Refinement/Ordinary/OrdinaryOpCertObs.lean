import IxVM_A_Refinement.Binding.OpOpen
import IxVM_A_Refinement.Binding.OpRefine
import IxVM_A_Refinement.Binding.RenderedArms
import IxVM_A_Refinement.Binding.TermCells
import IxVM_A_Refinement.Binding.SubstConstProj
import IxVM_A_Refinement.RoleVal.GroupWalkLim
import IxVM_A_Refinement.Claim.RefSafetyExcept
import IxVM_A_Refinement.Roles.Lookups
import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Assembly.Closure

/-! # Channel-7-free `EqObs` & `CertObs` from `RoleVal.ValidateRoleIn`

Proves `OpRefine.EqObs` (for structural `Nat` operations) and `OpRefine.CertObs` (for
well-founded `Nat` operations) directly from `RoleVal.ValidateRoleIn`, `Decl.UsedRefsStored`,
`RoleOps.WfPrefix`, and `Binding.subst_const_proj_ne`, with zero dependency on legacy
`Decl.ModeledTele`, `Binding.RunPredicate`, `Binding.ClosureFold`, or `Binding.FamilyStep`.

* `eqObs_of_validateRole`: structural-operation recurrences (`OpRefine.EqObs`), naming only
  constants already stored by `RoleOps.WfPrefix` (plus the operation itself).
* `certObs_of_validateRole`: well-founded-operation certificates (`OpRefine.CertObs`), discharging
  projection-freedom inline via `Binding.subst_const_proj_ne` and naming only constants already
  stored by `RoleOps.WfPrefix` + `Open.StoreInv` (plus the operation and the certificate's own
  walked references).
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 120000
set_option linter.unusedVariables false

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core
open IxVM.Refinement.Binding
open Ix.Kernel (Role Expr)

local macro "ord_lt_calls" : term =>
  `(by simp only [List.length_cons, List.length_append, List.length_nil] <;> omega)

/-! ## Section 1: Pure `KernelRoleSpec` literal-table helpers and `get_ci` value load -/

private theorem op_evidence_is_proof_val_ord {ro : Role} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {v : F}
    (htab : RolesAux.evalLitTable
      (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body) (roleNum ro) = some v)
    (ev : ObsFn W "KernelRoleSpec::op_evidence_is_proof" [.field (roleNum ro)] h r h' cs) :
    r = .field v ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source)
    IxVM_A.KernelRoleSpec.op_evidence_is_proof.lookup
    (by simp [IxVM_A.KernelRoleSpec.op_evidence_is_proof, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.op_evidence_is_proof.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_evidence_is_proof.body =
      .matchValue (.var "r")
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨v1, m2, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := RolesAux.selectArm_litTable htab sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl⟩

private theorem op_equation_count_val_ord {ro : Role} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} {v : F}
    (htab : RolesAux.evalLitTable
      (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body) (roleNum ro) = some v)
    (ev : ObsFn W "KernelRoleSpec::op_equation_count" [.field (roleNum ro)] h r h' cs) :
    r = .field v ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source)
    IxVM_A.KernelRoleSpec.op_equation_count.lookup
    (by simp [IxVM_A.KernelRoleSpec.op_equation_count, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.op_equation_count.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_equation_count.body =
      .matchValue (.var "r")
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨v1, m2, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := RolesAux.selectArm_litTable htab sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl⟩

private theorem get_ci_defn_value_exact_ord {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    {E : Ixon.Env} {cs : List (Call F)}
    (hnc : ¬ View.HashedCollision { env := E } [] cs) {a : Bytes.Address}
    {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (ev : ObsFn W "Ingress::get_ci" [addr] h ptr h' cs) {c : Ixon.Constant}
    {d : Ixon.Definition} (hrec : recordOf E (ixAddr a) = some c)
    (hinfo : c.info = .defn d) (hlogic : InLogic c) {val₀ : Expr .anon}
    (hval : (exprReader t (fun x => E.blobs.get? x) c id
      (soloSelf t (ixAddr a))).read d.value = .ok val₀)
    (hval_lbb : val₀.looseBVarsBounded 0 = true)
    (hval_def : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true) :
    ∃ (tyPtr valPtr hint : SourceValue F) (blobs : List (_root_.Address × ByteArray))
      (val' : Expr .anon),
      LoadedReads.canonAnn c (List.range d.lvls.toNat) (0 + 1) d.value val₀ = some val' ∧
      loadValue h' ptr = .ok (Ingress.defnValShape d tyPtr valPtr hint) ∧
      Decl.TmCExact (Core.keyOf t) h' (Core.posOf (List.range d.lvls.toNat) val') valPtr ∧
      Ingress.RawConvExpr c.refs.toList [] c.univs.toList c.sharing.toList blobs h' 4294967295
        d.value valPtr := by
  obtain ⟨rawBytes, c', hh, haddr, hex, hres⟩ := Ingress.get_ci_trace_spec ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by
    rw [hb, hdec] at hex
    exact Except.ok.inj hex
  subst hc
  unfold Ingress.GetCITraceResult at hres
  rw [hinfo] at hres
  obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
  have hsafe : Ix.Kernel.Reader.safetyDecline d = none := by
    have hl := hlogic; unfold InLogic at hl; rw [hinfo] at hl; exact hl
  have hrecur : Ingress.defnRecurAddrs d (ixAddr a) = [] := by
    have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d).mpr hsafe
    simp [Ingress.defnRecurAddrs, hf]
  rw [hrecur] at htr
  obtain ⟨hnlvls, tyPtr, valPtr, hint, planT, planV, hv, rty, rval, hpT, hpV, hlT, hlV⟩ := htr
  subst hv
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  obtain ⟨val', hcV, hannV, htmV⟩ :=
    LoadedReads.annotation_canon_exact (recurAddrs := []) ht hnlvls
      (fun _ _ _ _ hx => by simp at hx) hagree rval built hpV hlV hval hval_lbb hval_def
  exact ⟨tyPtr, valPtr, hint, blobs, val', hcV, hld, htmV, rval⟩

/-! ## Section 2: Cells of `subst_const` and rendered side shapes -/

private theorem cell_load_ord {h : Heap F} {addr : Nat} {c : String} {xs : List (SourceValue F)}
    {v : SourceValue F} (cell : h[addr]? = some (.construct kexprEnum c xs))
    (hl : loadValue h (.ptr (.enum kexprEnum) addr) = .ok v) : h[addr]? = some v := by
  rw [loadValue_enum_cell cell] at hl
  injection hl with hv
  rw [← hv]
  exact cell

private theorem tm_cell_of_load_ord {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p v : SourceValue F}
    (rep : Tm κ d Γ h k E p) (hl : loadValue h p = .ok v) :
    ∃ addr, p = .ptr (.enum kexprEnum) addr ∧ h[addr]? = some v := by
  cases rep with
  | bvarLocal cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | bvarFree cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | sort cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | @const _ _ _ _ _ _ _ _ cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | app cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | lam cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | forallE cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | letE cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | litNat cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | litStr cell => exact ⟨_, rfl, cell_load_ord cell hl⟩
  | @proj _ _ _ _ _ _ _ _ _ cell => exact ⟨_, rfl, cell_load_ord cell hl⟩

private theorem ext_snoc_ord {h h' : Heap F} {x : SourceValue F} (hm : h' = h ++ [x]) :
    Heap.Extends h h' := by
  rw [hm]; exact Heap.Extends.snoc _ _

private theorem snoc_cell_ord {h : Heap F} {x : SourceValue F} :
    (h ++ [x])[h.length]? = some x := by simp

private theorem subst_const_cells_ord (κ : _root_.Address → KKey) (d : Nat) (Γ : Nat → KExpr)
    (a v : SourceValue F) (b : Bytes.Address) (val : KExpr)
    (hinj : ∀ b', κ (ixAddr b') = κ (ixAddr b) → b' = b) :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)), ObsFn W fname args h r h' cs →
      fname = "KernelSubst::subst_const" → ∀ (e : SourceValue F) (k : Nat) (X : KExpr),
        args = [e, a, v] → Tm κ d Γ h k X e → Bytes.RepAddressRef addrTy h b a →
        TmC κ h val v → ∀ h₂, Heap.Extends h' h₂ → ∀ x, AddrIn h₂ r x →
          AddrIn h₂ v x ∨ (AddrIn h₂ e x ∧ x ≠ b) ∨ ProjIn h₂ e x :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => fname = "KernelSubst::subst_const" →
      ∀ (e : SourceValue F) (k : Nat) (X : KExpr),
        args = [e, a, v] → Tm κ d Γ h k X e → Bytes.RepAddressRef addrTy h b a →
        TmC κ h val v → ∀ h₂, Heap.Extends h' h₂ → ∀ x, AddrIn h₂ r x →
          AddrIn h₂ v x ∨ (AddrIn h₂ e x ∧ x ≠ b) ∨ ProjIn h₂ e x)
    (fun fname args h r h' cs ev ih hfn e k X hargs hX ha hv => by
      subst hfn hargs
      match Obs.«KernelSubst::subst_const».obs ev with
      | .Const_n1_Nil (he85 := hr) .. =>
        subst hr; intro _ _ _ hin; exact Or.inl hin
      | .Const_n1_Cons (heq132 := h01) .. =>
        exact absurd (Value.field.inj h01) zero_ne_one
      | .Const_other (ld12 := ld) (ev44 := aeq) (hne138 := hne) (he143 := hr) (he144 := hh) .. =>
        have extA := aeq.heap_extends
        subst hr hh
        intro h₂ ext x hin
        refine Or.inr (Or.inl ⟨hin, ?_⟩)
        obtain ⟨a', us, hXe, ra, -⟩ := hX.const_of_load ld
        obtain ⟨h1, hm⟩ := Lib.address_eq_spec aeq ra ha
        subst h1
        have hab : a' ≠ b := fun hab => hne (by rw [ite_eq_left hab])
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        have ext' := extA.trans ext
        have hxr := addrIn_const_inv (ext'.getElem?_eq hcell) hin
        have e' : a' = x := Bytes.repAddressRef_inj U32.Goldilocks.compatible
          (Bytes.repAddressRef_heapMono₂ addrTy ext' ra) hxr
        rw [← e']; exact hab
      | .App (m210 := m₂) (v171 := r₁) (v172 := r₂) (ld12 := ld) (he167 := hr) (hm166 := hm)
          (ev184 := e1) (ev220 := e2) (hc245 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨Ef, Ea, hXe, hf, hx⟩ := hX.app_of_load ld
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        intro h₂ ext x hin
        have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
          (x := .construct "KernelTypes::KExprNode" "App" [r₁, r₂]))
        have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
        rcases addrIn_app_inv hnew hin with h1 | h1
        · rcases ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ k Ef rfl hf ha hv h₂
            (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.appFn hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.appFn hc₂ hp))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ k Ea rfl (hx.mono ext1)
            (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1) h₂
            (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.appArg hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.appArg hc₂ hp))
      | .Lam (m316 := m₂) (v276 := r₁) (v277 := r₂) (x_bl := xbl) (ld12 := ld) (he272 := hr)
          (hm271 := hm) (ev290 := e1) (ev326 := e2) (hc358 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨T, B, ℓ, hXe, ht, hb, hl⟩ := hX.lam_of_load ld
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        intro h₂ ext x hin
        have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
          (x := .construct "KernelTypes::KExprNode" "Lam" [r₁, r₂, xbl]))
        have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
        rcases addrIn_lam_inv hnew hin with h1 | h1
        · rcases ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ k T rfl ht ha hv h₂
            (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.lamTy hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.lamTy hc₂ hp))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ (k + 1) B rfl (hb.mono ext1)
            (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1) h₂
            (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.lamBody hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.lamBody hc₂ hp))
      | .Forall (m429 := m₂) (v389 := r₁) (v390 := r₂) (x_bl := xbl) (ld12 := ld)
          (he385 := hr) (hm384 := hm) (ev403 := e1) (ev439 := e2) (hc471 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨T, B, ℓ, hXe, ht, hb, hl⟩ := hX.forallE_of_load ld
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        intro h₂ ext x hin
        have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
          (x := .construct "KernelTypes::KExprNode" "Forall" [r₁, r₂, xbl]))
        have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
        rcases addrIn_forall_inv hnew hin with h1 | h1
        · rcases ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ k T rfl ht ha hv h₂
            (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.forallTy hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.forallTy hc₂ hp))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ (k + 1) B rfl (hb.mono ext1)
            (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1) h₂
            (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.forallBody hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.forallBody hc₂ hp))
      | .Let (m578 := m₂) (v502 := r₁) (v503 := r₂) (v504 := r₃) (ld12 := ld) (he498 := hr)
          (hm497 := hm) (ev516 := e1) (ev552 := e2) (ev588 := e3) (hc613 := hc) .. =>
        have ext4 := ext_snoc_ord hm; have ext1 := e1.heap_extends
        have ext2 := e2.heap_extends; have ext3 := e3.heap_extends
        subst hc hr hm
        obtain ⟨T, V, B, hXe, ht, hvv, hb⟩ := hX.letE_of_load ld
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        intro h₂ ext x hin
        have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
          (x := .construct "KernelTypes::KExprNode" "Let" [r₁, r₂, r₃]))
        have hc₂ := ((ext1.trans ext2).trans (ext3.trans (ext4.trans ext))).getElem?_eq hcell
        rcases addrIn_let_inv hnew hin with h1 | h1 | h1
        · rcases ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ k T rfl ht ha hv h₂
            (ext2.trans (ext3.trans (ext4.trans ext))) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.letTy hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.letTy hc₂ hp))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ k V rfl (hvv.mono ext1)
            (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1) h₂
            (ext3.trans (ext4.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.letVal hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.letVal hc₂ hp))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e3 rfl _ (k + 1) B rfl (hb.mono (ext1.trans ext2))
            (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans ext2) ha)
            (hv.mono (ext1.trans ext2)) h₂ (ext4.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.letBody hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.letBody hc₂ hp))
      | .Proj (m662 := m₂) (v646 := r₁) (x_s := xs) (x_i := xi) (ld12 := ld) (he640 := hr)
          (ev_fcagpdzw := aeq) (hm639 := hm) (ev672 := e1) (hc697 := hc) .. =>
        have ext2 := ext_snoc_ord hm; have ext0 := aeq.heap_extends
        have ext1 := ext0.trans e1.heap_extends
        subst hc hr hm
        obtain ⟨s, i, Es, hxi, hXe, ra, hes⟩ := hX.proj_of_load ld
        subst hxi
        obtain ⟨addr, he, hcell⟩ := tm_cell_of_load_ord hX ld
        subst he
        intro h₂ ext x hin
        have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
          (x := .construct "KernelTypes::KExprNode" "Proj" [xs, .field i, r₁]))
        have hc₂ := (ext1.trans (ext2.trans ext)).getElem?_eq hcell
        have ra₂ := Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans (ext2.trans ext)) ra
        rcases addrIn_proj_inv hnew hin with h1 | h1
        · have e' : s = x := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra₂ h1
          subst e'; exact Or.inr (Or.inr (.head hc₂ ra₂))
        · rcases ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ k Es rfl (hes.mono ext0)
            (Bytes.repAddressRef_heapMono₂ addrTy ext0 ha) (hv.mono ext0) h₂ (ext2.trans ext) x h1
            with hv' | ⟨hf', hne⟩ | hp
          · exact Or.inl hv'
          · exact Or.inr (Or.inl ⟨.projArg hc₂ hf', hne⟩)
          · exact Or.inr (Or.inr (.projArg hc₂ hp))
      | .other (ld12 := ld) (hne146 := n1) (hne246 := n2) (hne359 := n3) (hne472 := n4)
          (hne614 := n5) (hne698 := n6) (he703 := hr) (he704 := hh) .. =>
        subst hr hh
        intro h₂ ext x hin
        exfalso
        cases hX with
        | bvarLocal cell => exact addrIn_none (ext.getElem?_eq cell) (by decide) hin
        | bvarFree cell => exact addrIn_none (ext.getElem?_eq cell) (by decide) hin
        | sort cell => exact addrIn_none (ext.getElem?_eq cell) (by decide) hin
        | litNat cell => exact addrIn_none (ext.getElem?_eq cell) (by decide) hin
        | litStr cell => exact addrIn_none (ext.getElem?_eq cell) (by decide) hin
        | @const _ _ _ _ _ _ _ _ cell =>
          exact n1 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))
        | app cell => exact n2 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))
        | lam cell => exact n3 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))
        | forallE cell => exact n4 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))
        | letE cell => exact n5 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))
        | @proj _ _ _ _ _ _ _ _ _ cell =>
          exact n6 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell)))

private def pwRigidOrd : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => pwRigidOrd f && pwRigidOrd a
  | _ => false

private theorem eq_of_erasePw_rigid_ord : ∀ (L : KExpr), pwRigidOrd L = true → ∀ (T : KExpr),
    T.erasePw = L.erasePw → T = L
  | .bvar _, _, T, h => by
    cases T <;> simp only [Ix.Kernel.Expr.erasePw] at h <;> first | exact h | exact nomatch h
  | .sort _, _, T, h => by
    cases T <;> simp only [Ix.Kernel.Expr.erasePw] at h <;> first | exact h | exact nomatch h
  | .const _ _, _, T, h => by
    cases T <;> simp only [Ix.Kernel.Expr.erasePw] at h <;> first | exact h | exact nomatch h
  | .lit _, _, T, h => by
    cases T <;> simp only [Ix.Kernel.Expr.erasePw] at h <;> first | exact h | exact nomatch h
  | .app f a, hL, T, h => by
    simp only [pwRigidOrd, Bool.and_eq_true] at hL
    cases T with
    | app f' a' =>
      simp only [Ix.Kernel.Expr.erasePw] at h
      injection h with h1 h2
      rw [eq_of_erasePw_rigid_ord f hL.1 f' h1, eq_of_erasePw_rigid_ord a hL.2 a' h2]
    | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
  | .fvar _ _, hL, _, _ | .lam _ _ _, hL, _, _ | .forallE _ _ _, hL, _, _
  | .letE _ _ _ _, hL, _, _ | .proj _ _ _, hL, _, _ => by simp [pwRigidOrd] at hL

private def sideShapeOkOrd (l : KExpr) : Bool :=
  match opSideRaw l with
  | .lam A (.lam B L _) _ =>
    decide (A = OpOpen.natTy) && decide (B = OpOpen.natTy) && pwRigidOrd L &&
      decide (OpOpen.open₂ OpOpen.natTy OpOpen.natTy L = l)
  | _ => false

set_option maxRecDepth 100000 in
private theorem sideShape_all_ord : ∀ c ∈ Ix.Kernel.natOpNames, ∀ eq ∈ Ix.Kernel.natOpEquations 0 c,
    sideShapeOkOrd eq.1 = true ∧ sideShapeOkOrd eq.2 = true := by
  decide +kernel

private theorem rendered_side_shape_ord {l T : KExpr} (hs : sideShapeOkOrd l = true)
    (hT : T.erasePw = (opSideRaw l).erasePw) :
    ∃ L m₁ m₂, T = .lam OpOpen.natTy (.lam OpOpen.natTy L m₂) m₁ ∧ pwRigidOrd L = true ∧
      OpOpen.open₂ OpOpen.natTy OpOpen.natTy L = l := by
  unfold sideShapeOkOrd at hs
  split at hs
  · rename_i A B L m₂ m₁ hraw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨hA, hB⟩, hr⟩, ho⟩ := hs
    subst hA hB
    rw [hraw] at hT
    cases T with
    | lam A' X ma =>
      simp only [Ix.Kernel.Expr.erasePw] at hT
      injection hT with hA' hX _
      cases X with
      | lam B' L' mb =>
        simp only [Ix.Kernel.Expr.erasePw] at hX
        injection hX with hB' hL _
        have eA := eq_of_erasePw_rigid_ord OpOpen.natTy rfl A' hA'
        have eB := eq_of_erasePw_rigid_ord OpOpen.natTy rfl B' hB'
        have eL := eq_of_erasePw_rigid_ord L hr L' hL
        subst eA eB eL
        exact ⟨L', ma, mb, rfl, hr, ho⟩
      | _ => simp only [Ix.Kernel.Expr.erasePw] at hX; exact nomatch hX
    | _ => simp only [Ix.Kernel.Expr.erasePw] at hT; exact nomatch hT
  · cases hs

/-! ## Section 3: Constants named by recurrences & certificates (discharged from `WfPrefix`) -/

/-- Constants permitted in structural-operation recurrence sides, all guaranteed stored by
`RoleOps.WfPrefix env (.role r)` (other than `.role r` itself). -/
def sidePrefixOk (r : Role) (k : KKey) : Bool :=
  decide (k = .role r) ||
  decide (k = Ix.Kernel.natName) ||
  decide (k = Ix.Kernel.natZeroName) ||
  decide (k = Ix.Kernel.natSuccName) ||
  decide (k ∈ Ix.Kernel.natOpDeps (.role r)) ||
  ((decide (k = Ix.Kernel.boolTrueName) || decide (k = Ix.Kernel.boolFalseName)) &&
    (decide (r = .natBeq) || decide (r = .natBle)))

set_option maxRecDepth 100000 in
private theorem sidesPrefixNamed_all : Role.all.all (fun r =>
    if (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames then
      (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).all (fun eq =>
        eq.1.constsResolveBy (sidePrefixOk r) && eq.2.constsResolveBy (sidePrefixOk r))
    else true) = true := by
  decide +kernel

private theorem sidesPrefixNamed {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames)
    {eq : KExpr × KExpr} (heq : eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)) :
    eq.1.constsResolveBy (sidePrefixOk r) = true ∧
      eq.2.constsResolveBy (sidePrefixOk r) = true := by
  have h1 := List.all_eq_true.mp sidesPrefixNamed_all r (Role.mem_all r)
  rw [ite_eq_left hmem] at h1
  have h2 := List.all_eq_true.mp h1 eq heq
  simpa only [Bool.and_eq_true] using h2

private theorem natLitSupported_find_nat {env : Ix.Kernel.Env .anon}
    (h : Ix.Kernel.natLitSupported env = true) :
    (∃ ci, env.find? Ix.Kernel.natName = some ci) ∧
    (∃ ci, env.find? Ix.Kernel.natZeroName = some ci) ∧
    (∃ ci, env.find? Ix.Kernel.natSuccName = some ci) := by
  unfold Ix.Kernel.natLitSupported at h
  cases hN : env.find? Ix.Kernel.natName with
  | none => simp [hN, Ix.Kernel.natIndOk] at h
  | some ciN =>
    cases hZ : env.find? Ix.Kernel.natZeroName with
    | none => simp [hN, hZ, Ix.Kernel.natZeroOk] at h
    | some ciZ =>
      cases hS : env.find? Ix.Kernel.natSuccName with
      | none => simp [hN, hZ, hS, Ix.Kernel.natSuccOk] at h
      | some ciS => exact ⟨⟨ciN, rfl⟩, ⟨ciZ, rfl⟩, ⟨ciS, rfl⟩⟩

private theorem natOpStoredOk_find {env : Ix.Kernel.Env .anon} {n : KKey}
    (h : Ix.Kernel.natOpStoredOk env n = true) : ∃ ci, env.find? n = some ci := by
  unfold Ix.Kernel.natOpStoredOk at h
  cases hf : env.find? n with
  | none => simp [hf] at h
  | some ci => exact ⟨ci, rfl⟩

private theorem sidePrefix_stored {env : Ix.Kernel.Env .anon} {r : Role}
    (hpre : RoleOps.WfPrefix env (.role r)) {k : KKey}
    (hk : sidePrefixOk r k = true) (hne : k ≠ .role r) :
    ∃ ci, env.find? k = some ci := by
  simp only [sidePrefixOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hN, hZ, hS⟩ := natLitSupported_find_nat hpre.op.natLit
  rcases hk with ((((heq | rfl) | rfl) | rfl) | hdep) | ⟨hb, hr⟩
  · exact absurd heq hne
  · exact hN
  · exact hZ
  · exact hS
  · exact natOpStoredOk_find (hpre.op.deps k hdep hne)
  · obtain ⟨⟨ci₁, hci₁, -⟩, ⟨ci₂, hci₂, -⟩⟩ := hpre.op.boolCtors (by
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
    rcases hb with rfl | rfl
    · exact ⟨ci₁, hci₁⟩
    · exact ⟨ci₂, hci₂⟩

set_option maxRecDepth 100000 in
private theorem opTables_all_ord : Role.all.all (fun r =>
    (if (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames then
      RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
          (roleNum r) == some 0 &&
        RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
          (roleNum r) ==
          some (((Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length : Nat) : F) &&
        sidePrefixOk r (Ix.Kernel.natName : KKey) &&
        decide ((Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length < 64)
    else true) &&
    (if (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames then
      RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
          (roleNum r) == some 1 &&
        RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
          (roleNum r) ==
          some (((Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length : Nat) : F)
    else true)) = true := by
  decide +kernel

private theorem opTables_struct_ord {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames) :
    RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
        (roleNum r) = some 0 ∧
      RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
        (roleNum r) =
        some (((Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length : Nat) : F) ∧
      sidePrefixOk r (Ix.Kernel.natName : KKey) = true ∧
      (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length < 64 := by
  have h1 := List.all_eq_true.mp opTables_all_ord r (Role.mem_all r)
  rw [Bool.and_eq_true, ite_eq_left hmem] at h1
  simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] using h1.1

private theorem opTables_wf_ord {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames) :
    RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
        (roleNum r) = some 1 ∧
      RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
        (roleNum r) =
        some (((Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length : Nat) : F) := by
  have h1 := List.all_eq_true.mp opTables_all_ord r (Role.mem_all r)
  rw [Bool.and_eq_true] at h1
  have h2 := h1.2
  rw [ite_eq_left hmem] at h2
  simpa only [Bool.and_eq_true, beq_iff_eq] using h2

private theorem evList_length_ord {es : List (Ix.Kernel.Evidence _root_.Address)}
    {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<KernelRoles::RoleEvidence>» [l] h r h' cs)
    (hl : RepList evListEnum EvRep h es l) :
    r = .field (es.length : F) ∧ h' = h := by
  have ev' : ObsFn W (Instance.mk "Lists::length" [.named "KernelRoles::RoleEvidence" []]).symbol
      [l] h r h' cs := by
    rw [Obs.Names.«Lists::length<KernelRoles::RoleEvidence>».symbol]; exact ev
  have hl' : RepList (Instance.mk "Lists::Node" [.named "KernelRoles::RoleEvidence" []]).symbol
      EvRep h es l := by
    rw [Obs.Names.«Lists::Node<KernelRoles::RoleEvidence>».symbol]; exact hl
  exact Lib.Lists.length_spec ev' hl'

private theorem le_length_of_cast_ord {n m : Nat} (hn : n < 4294967296)
    (e : ((m : Nat) : F) = ((n : Nat) : F)) : n ≤ m := by
  have hv := congrArg ZMod.val e
  rw [ZMod.val_natCast, Claim.val_of_lt_u32 hn] at hv
  exact hv ▸ Nat.mod_le _ _

set_option maxRecDepth 100000 in
private theorem specKind_two_iff_ord (ro : Role) :
    RoleVal.roleSpecKindNat ro = 2 ↔ ro ∈ RoleOps.opRoles := by
  cases ro <;> decide

/-! ## Section 4: Structural operation recurrences (`eqObs_of_validateRole`) -/

private theorem open_two_lams_nat_ord {κ κ' : _root_.Address → KKey} {h h' : Heap F}
    {e r : SourceValue F} {cs : List (Call F)} {L : KExpr} {m₁ m₂ : Ix.Kernel.BinderMeta}
    (hE : TmC κ h (.lam OpOpen.natTy (.lam OpOpen.natTy L m₂) m₁) e) (hp : LetProjFree h e)
    (hnat : ∀ x : Bytes.Address, κ (ixAddr x) = (Ix.Kernel.natName : KKey) →
      κ' (ixAddr x) = (Ix.Kernel.natName : KKey))
    (ev : ObsFn W "KernelRoles::open_two_lams" [e] h r h' cs) :
    ∃ body types, r = .tuple [body, types] ∧
      Tm κ 2 (fun _ => OpOpen.natTy) h' 0 (OpOpen.open₂ OpOpen.natTy OpOpen.natTy L) body ∧
      LetProjFree h' body ∧ TypesRep κ' (fun _ => OpOpen.natTy) h' 2 types ∧
      Heap.Extends h h' := by
  let Γ : Nat → KExpr := fun _ => OpOpen.natTy
  match Obs.«KernelRoles::open_two_lams».obs ev with
  | .run (x_t1 := xt1) (x_t2 := xt2) (x_body := xbody) (m84 := m84) (m106 := m106)
      (m128 := m128) (ld12 := ld1) (ld47 := ld2) (he75 := hr) (hm92 := hm84) (hm114 := hm106)
      (hm136 := hm128) (he140 := hh) .. =>
    subst hr
    rw [hh]
    obtain ⟨T, B', ℓ, hEq, ht1, hin, -⟩ := (hE 0 Γ).lam_of_load ld1
    injection hEq with e1 e2 e3; subst e1 e2
    obtain ⟨T', B'', ℓ', hEq', ht2, hbody, -⟩ := hin.lam_of_load ld2
    injection hEq' with e4 e5 e6; subst e4 e5
    obtain ⟨p1, pin⟩ := hp.lam_of_load ld1
    obtain ⟨p2, pbody⟩ := pin.lam_of_load ld2
    have hnatP : (OpOpen.natTy : KExpr).constsResolveBy
        (fun n => decide (n = (Ix.Kernel.natName : KKey))) = true := by
      simp [Ix.Kernel.Expr.constsResolveBy]
    have rk : ∀ {k : Nat} {p : SourceValue F}, Tm κ 0 Γ h k OpOpen.natTy p → LetProjFree h p →
        Tm κ' 0 Γ h k OpOpen.natTy p := by
      intro k p rep pp
      refine rep.rekey (fun x hx => ?_) (fun x hx _ => (LetProjFree.not_projIn hx pp).elim)
      have hk := LetProjFree.addrIn_named rep pp x hx _ hnatP
      have hk' : κ (ixAddr x) = (Ix.Kernel.natName : KKey) := by simpa using hk
      rw [hnat x hk', hk']
    have ht1' := rk ht1 p1
    have ht2' := rk ht2 p2
    have c0 : m128[h.length]? = some (.construct kexprListEnum "Nil" []) := by rw [hm128]; simp
    have c1 : m106[m128.length]? = some (.construct kexprListEnum "Cons"
        [xt1, .ptr (.enum kexprListEnum) h.length]) := by rw [hm106]; simp
    have c2 : m84[m106.length]? = some (.construct kexprListEnum "Cons"
        [xt2, .ptr (.enum kexprListEnum) m128.length]) := by rw [hm84]; simp
    have x0 : Heap.Extends h m128 := by rw [hm128]; exact Heap.Extends.snoc _ _
    have x1 : Heap.Extends m128 m106 := by rw [hm106]; exact Heap.Extends.snoc _ _
    have x2 : Heap.Extends m106 m84 := by rw [hm84]; exact Heap.Extends.snoc _ _
    have ext : Heap.Extends h m84 := x0.trans (x1.trans x2)
    have hΓnil : ∀ j, j < 0 → Γ j = Γ j := fun _ _ => rfl
    refine ⟨xbody, _, rfl, ?_, pbody.mono ext, ?_, ext⟩
    · have b1 := hbody.open (d := 0) (Γ' := Γ) (T := OpOpen.natTy) rfl hΓnil 1 rfl
      have b2 := b1.open (d := 1) (Γ' := Γ)
        (T := OpOpen.natTy.instantiate1 (.fvar 0 OpOpen.natTy)) rfl (fun _ _ => rfl) 0 rfl
      exact b2.mono ext
    · refine .cons c2 ?_ (.cons (x2.getElem?_eq c1) ?_ (.nil ((x1.trans x2).getElem?_eq c0)))
      · exact (ht2'.open (d := 0) (Γ' := Γ) (T := OpOpen.natTy) rfl hΓnil 0 rfl).mono ext
      · exact ht1'.mono ext

private theorem opEquationLhs_full_ord {t : Ix.Kernel.RoleTable} {r : Role} {k : Nat}
    {eq : KExpr × KExpr} (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames)
    (hget : (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey))[k]? = some eq)
    (htwf : t.wf = true) {x_tbl res : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (htbl : TableRep t h x_tbl)
    (ev : ObsFn W "KernelRoleSpec::op_equation_lhs"
      [x_tbl, .field (roleNum r), .field ((k : Nat) : F)] h res h' cs) :
    Heap.Extends h h' ∧ ∃ L m₁ m₂,
      Decl.TmCExact (Core.keyOf t) h' (.lam OpOpen.natTy (.lam OpOpen.natTy L m₂) m₁) res ∧
      OpOpen.open₂ OpOpen.natTy OpOpen.natTy L = eq.1 ∧ LetProjFree h' res := by
  obtain ⟨hk, hread⟩ := opSide_read opEquationLhsArmsRead_true hmem hget
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.op_equation_lhs.lookup
    op_equation_lhs_noControl ev
  have hp : (IxVM_A.KernelRoleSpec.op_equation_lhs.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["tbl", "r", "k"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_equation_lhs.body =
      .matchValue (.binary .add (.binary .mul (.literal 64) (.var "r")) (.var "k"))
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_lhs.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨x1, ⟨T, hT, her⟩, -, hplain⟩ := keyed_renders htwf hk hread htbl d0
  have heq : eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey) :=
    List.mem_of_getElem? hget
  obtain ⟨L, m₁, m₂, rfl, -, hL⟩ :=
    rendered_side_shape_ord (sideShape_all_ord _ hmem eq heq).1 her
  exact ⟨x1, L, m₁, m₂, hT, hL, hplain⟩

private theorem opEquationRhs_full_ord {t : Ix.Kernel.RoleTable} {r : Role} {k : Nat}
    {eq : KExpr × KExpr} (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames)
    (hget : (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey))[k]? = some eq)
    (htwf : t.wf = true) {x_tbl res : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (htbl : TableRep t h x_tbl)
    (ev : ObsFn W "KernelRoleSpec::op_equation_rhs"
      [x_tbl, .field (roleNum r), .field ((k : Nat) : F)] h res h' cs) :
    Heap.Extends h h' ∧ ∃ L m₁ m₂,
      Decl.TmCExact (Core.keyOf t) h' (.lam OpOpen.natTy (.lam OpOpen.natTy L m₂) m₁) res ∧
      OpOpen.open₂ OpOpen.natTy OpOpen.natTy L = eq.2 ∧ LetProjFree h' res := by
  obtain ⟨hk, hread⟩ := opSide_read opEquationRhsArmsRead_true hmem hget
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.op_equation_rhs.lookup
    op_equation_rhs_noControl ev
  have hp : (IxVM_A.KernelRoleSpec.op_equation_rhs.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["tbl", "r", "k"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_equation_rhs.body =
      .matchValue (.binary .add (.binary .mul (.literal 64) (.var "r")) (.var "k"))
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_rhs.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨x1, ⟨T, hT, her⟩, -, hplain⟩ := keyed_renders htwf hk hread htbl d0
  have heq : eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey) :=
    List.mem_of_getElem? hget
  obtain ⟨L, m₁, m₂, rfl, -, hL⟩ :=
    rendered_side_shape_ord (sideShape_all_ord _ hmem eq heq).2 her
  exact ⟨x1, L, m₁, m₂, hT, hL, hplain⟩

private theorem eqObs_of_seg_ord {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames)
    (hpz : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (roleNum r) = some 0)
    (hnatOk : sidePrefixOk r (Ix.Kernel.natName : KKey) = true)
    {Ec : Ixon.Env} {env : Ix.Kernel.Env .anon} {lim : Nat} {val : KExpr}
    {x_rc x_tbl x_a x_val : SourceValue F} {b : Bytes.Address} {h₀ : Heap F}
    (hrc : RCRep t (some lim) h₀ x_rc) (htbl : TableRep t h₀ x_tbl)
    (hb : Bytes.RepAddressRef addrTy h₀ b x_a) (hkb : Core.keyOf t (ixAddr b) = .role r)
    (hv : TmC (Core.keyOf t) h₀ val x_val)
    (hvcells : ∀ h₂, Heap.Extends h₀ h₂ → ∀ x, AddrIn h₂ x_val x →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    (hside : ∀ x : Bytes.Address, sidePrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    {e rest x_ev : SourceValue F} {k : Nat} {h : Heap F} {res : SourceValue F} {h' : Heap F}
    {cs : List (Call F)} (ext0 : Heap.Extends h₀ h)
    (sg : Obs.«KernelRoles::validate_op_equations».Seg1 e rest x_rc x_tbl (.field (roleNum r))
      x_a x_val x_ev (.field ((k : Nat) : F)) h res h' cs)
    (hgood : Good ⟨Ec, env, t, none⟩ cs) :
    ∀ eq, (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey))[k]? = some eq →
      OpRefine.EqObs Ec t lim env (.role r) val eq := by
  intro eq hget
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  have heq : eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey) :=
    List.mem_of_getElem? hget
  obtain ⟨hsL, hsR⟩ := sidesPrefixNamed hmem heq
  let cx : Ctx := ⟨Ec, env, t, some lim⟩
  let Γ : Nat → KExpr := fun _ => OpOpen.natTy
  have hinj : ∀ b', Core.keyOf t (ixAddr b') = Core.keyOf t (ixAddr b) → b' = b :=
    fun b' hk => Decl.ixAddr_injective (Core.keyOf_inj htwf hk)
  have hnat : ∀ x : Bytes.Address, Core.keyOf t (ixAddr x) = (Ix.Kernel.natName : KKey) →
      cx.stored.κ (ixAddr x) = (Ix.Kernel.natName : KKey) := by
    intro x hx
    have hne : x ≠ b := by
      intro hxb; subst hxb; rw [hkb] at hx; rw [hx] at hmem; exact absurd hmem (by decide)
    obtain ⟨ci, hci⟩ := hside x (by rw [hx]; exact hnatOk) hne
    exact (Ctx.stored_key_of_find (c := cx) hci).trans hx
  match sg with
  | .n0_Defeq (m86 := m86) (m101 := m101) (m150 := m150) (m165 := m165) (m251 := m251)
      (m287 := m287) (m228 := m228) (x_lhs := xl) (x_types := xty) (x_rhs := xr) (v240 := vl)
      (v241 := vr) (v225 := v225) (cs236 := cs236) (ev56 := ev56) (ev111 := ev111)
      (ev98 := ev98) (ev175 := ev175) (ev162 := ev162) (ev261 := ev261) (ev297 := ev297)
      (ev238 := ev238) (heq335 := heq335) (hc340 := hc) .. =>
    obtain ⟨-, hm43⟩ := op_evidence_is_proof_val_ord hpz ev56
    subst hm43
    have x111 := ev111.heap_extends; have x98 := ev98.heap_extends
    have x175 := ev175.heap_extends; have x162 := ev162.heap_extends
    have x261 := ev261.heap_extends; have x297 := ev297.heap_extends
    obtain ⟨-, L₁, a₁, a₂, hTL, hLL, hpL0⟩ :=
      opEquationLhs_full_ord hmem hget htwf (htbl.mono ext0) ev111
    obtain ⟨bodyL, typesL, htupL, hbodyL, hpL, htypesL, -⟩ :=
      open_two_lams_nat_ord (κ' := cx.stored.κ) hTL.toTmC hpL0 hnat ev98
    cases htupL
    obtain ⟨-, L₂, b₁, b₂, hTR, hLR, hpR0⟩ := opEquationRhs_full_ord hmem hget htwf
      (htbl.mono (ext0.trans (x111.trans x98))) ev175
    obtain ⟨bodyR, typesR, htupR, hbodyR, hpR, -, -⟩ :=
      open_two_lams_nat_ord (κ' := cx.stored.κ) hTR.toTmC hpR0 hnat ev162
    cases htupR
    have e150 : Heap.Extends h₀ m150 := ext0.trans (x111.trans (x98.trans (x175.trans x162)))
    have hXL : Tm (Core.keyOf t) 2 Γ m150 0 eq.1 xl := by
      have := hbodyL.mono (x175.trans x162); rwa [hLL] at this
    have hXR : Tm (Core.keyOf t) 2 Γ m251 0 eq.2 xr := by
      have := hbodyR.mono x261; rwa [hLR] at this
    have hb150 := Bytes.repAddressRef_heapMono₂ addrTy e150 hb
    have hb251 := Bytes.repAddressRef_heapMono₂ addrTy (e150.trans x261) hb
    obtain ⟨hrL, -⟩ := OpOpen.subst_const_spec hinj hb150 (hv.mono e150) hXL ev261
    obtain ⟨hrR, -⟩ := OpOpen.subst_const_spec hinj hb251 (hv.mono (e150.trans x261)) hXR ev297
    rw [hkb, (OpOpen.substConstAll_eq_substConst0_of_natOpEquations (n := .role r) (r := val)
      heq).1] at hrL
    rw [hkb, (OpOpen.substConstAll_eq_substConst0_of_natOpEquations (n := .role r) (r := val)
      heq).2] at hrR
    have storedL : ∀ x, AddrIn m251 vl x → ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
      intro x hin
      have hpl := hpL.mono (x175.trans (x162.trans x261))
      rcases subst_const_cells_ord (Core.keyOf t) 2 Γ x_a x_val b val hinj _ _ _ _ _ _ ev261 rfl xl
          0 eq.1 rfl hXL hb150 (hv.mono e150) m251 (Heap.Extends.refl _) x hin with
        h1 | ⟨h1, hne⟩ | h1
      · exact hvcells m251 (e150.trans x261) x h1
      · exact hside x (LetProjFree.addrIn_named (hXL.mono x261) hpl x h1 _ hsL) hne
      · exact (LetProjFree.not_projIn h1 hpl).elim
    have storedR : ∀ x, AddrIn m287 vr x → ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
      intro x hin
      have hpr := hpR.mono (x261.trans x297)
      rcases subst_const_cells_ord (Core.keyOf t) 2 Γ x_a x_val b val hinj _ _ _ _ _ _ ev297 rfl xr
          0 eq.2 rfl hXR hb251 (hv.mono (e150.trans x261)) m287 (Heap.Extends.refl _) x hin with
        h1 | ⟨h1, hne⟩ | h1
      · exact hvcells m287 (e150.trans (x261.trans x297)) x h1
      · exact hside x (LetProjFree.addrIn_named (hXR.mono x297) hpr x h1 _ hsR) hne
      · exact (LetProjFree.not_projIn h1 hpr).elim
    have hlp : Tm cx.stored.κ 2 Γ m287 0 (Expr.substConst0 (.role r) val eq.1) vl :=
      (hrL.rekey
        (fun x hin => let ⟨ci, hci⟩ := storedL x hin; Ctx.stored_key_of_find (c := cx) hci)
        (fun x hp _ => let ⟨ci, hci⟩ := storedL x hp.addrIn;
          Ctx.stored_projPermitted_of_find (c := cx) hci)).mono x297
    have hrp : Tm cx.stored.κ 2 Γ m287 0 (Expr.substConst0 (.role r) val eq.2) vr :=
      hrR.rekey
        (fun x hin => let ⟨ci, hci⟩ := storedR x hin; Ctx.stored_key_of_find (c := cx) hci)
        (fun x hp _ => let ⟨ci, hci⟩ := storedR x hp.addrIn;
          Ctx.stored_projPermitted_of_find (c := cx) hci)
    rw [heq335] at ev238
    exact ⟨Γ, x_rc, xty, vl, vr, m287, m228, cs236,
      hrc.mono (e150.trans (x261.trans x297)),
      htypesL.mono (x175.trans (x162.trans (x261.trans x297))), OpOpen.ghostScoped_natTy 2,
      ev238, hgood.sub (fun cl hm => by rw [hc]; simp [hm]), hlp, hrp⟩
  | .n0_Proof (heq379 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
  | .other_Defeq (ev56 := ev56) (hne386 := hne) .. =>
    exact (hne (op_evidence_is_proof_val_ord hpz ev56).1).elim
  | .other_Proof_Defn_Theorem (ev56 := ev56) (hne386 := hne) .. =>
    exact (hne (op_evidence_is_proof_val_ord hpz ev56).1).elim
  | .other_Proof_Defn_other (ev56 := ev56) (hne386 := hne) .. =>
    exact (hne (op_evidence_is_proof_val_ord hpz ev56).1).elim
  | .other_Proof_other (ev56 := ev56) (hne386 := hne) .. =>
    exact (hne (op_evidence_is_proof_val_ord hpz ev56).1).elim

private theorem eqObs_of_evidence_ord {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames)
    (hpz : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (roleNum r) = some 0)
    (hnatOk : sidePrefixOk r (Ix.Kernel.natName : KKey) = true)
    {Ec : Ixon.Env} {env : Ix.Kernel.Env .anon} {lim : Nat} {val : KExpr}
    {x_rc x_tbl x_a x_val : SourceValue F} {b : Bytes.Address} {h₀ : Heap F}
    (hrc : RCRep t (some lim) h₀ x_rc) (htbl : TableRep t h₀ x_tbl)
    (hb : Bytes.RepAddressRef addrTy h₀ b x_a) (hkb : Core.keyOf t (ixAddr b) = .role r)
    (hv : TmC (Core.keyOf t) h₀ val x_val)
    (hvcells : ∀ h₂, Heap.Extends h₀ h₂ → ∀ x, AddrIn h₂ x_val x →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    (hside : ∀ x : Bytes.Address, sidePrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci) :
    ∀ {es : List (Ix.Kernel.Evidence _root_.Address)} (k : Nat) {x_ev res : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h → RepList evListEnum EvRep h es x_ev →
      ObsFn W "KernelRoles::validate_op_equations"
        [x_rc, x_tbl, .field (roleNum r), x_a, x_val, x_ev, .field ((k : Nat) : F)] h res h' cs →
      Good ⟨Ec, env, t, none⟩ cs →
      ∀ i, i < es.length → ∀ eq,
        (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey))[k + i]? = some eq →
        OpRefine.EqObs Ec t lim env (.role r) val eq
  | es, k, x_ev, res, h, h', cs, ext0, hlist, ev, hgood => by
    cases Obs.«KernelRoles::validate_op_equations».obs ev with
    | Nil ld12 _ he23 _ =>
      rw [← evListEnum] at ld12
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      intro i hi; cases hi
    | Cons x_e x_rest v2523 m2524 cs2526 cs2535 v2544 ld12 sg2531 op2600 ev2537 hc2602 =>
      rw [← evListEnum] at ld12
      obtain ⟨e, rest, rfl, he_rep, hrest_rep⟩ := Lib.rep_cons_of_load hlist ld12
      have tailMember : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (roleNum r), x_a, x_val, x_rest, v2544], m2524⟩ : Call F) ∈ cs := by
        rw [hc2602]; simp
      have ext1 : Heap.Extends h m2524 := (ev.call_heap_bounds tailMember).1
      obtain rfl := Decl.evalBinOp_add_one k op2600
      have hhead := eqObs_of_seg_ord ht hmem hpz hnatOk hrc htbl hb hkb hv hvcells hside ext0 sg2531
        (hgood.sub (fun cl hm => by rw [hc2602]; simp [hm]))
      have htail := eqObs_of_evidence_ord ht hmem hpz hnatOk hrc htbl hb hkb hv hvcells hside
        (k + 1) (ext0.trans ext1) (repList_heapMono₂ evListEnum evRep_heapMono₂ ext1 hrest_rep)
        ev2537 (hgood.sub (fun cl hm => by rw [hc2602]; simp [hm]))
      intro i hi eq hget
      cases i with
      | zero => exact hhead eq (by simpa using hget)
      | succ i =>
        exact htail i (by simp at hi; omega) eq
          (by rwa [show k + (i + 1) = k + 1 + i by omega] at hget)

/-- **Structural operation recurrences (`OpRefine.EqObs`) directly from `RoleVal.ValidateRoleIn`**,
requiring only `Decl.UsedRefsStored` and `RoleOps.WfPrefix` (zero `Decl.ModeledTele`, zero
`Binding.RunPredicate`). -/
theorem eqObs_of_validateRole {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    {g : Nat} {r : Role} {a : _root_.Address} {E₀ Ec : Ixon.Env}
    {env₁ : Ix.Kernel.Env .anon} {c : Ixon.Constant} {d : Ixon.Definition} {val₀ val : KExpr}
    (hval : RoleVal.ValidateRoleIn calls bAddr t g r)
    (hop : r ∈ RoleOps.opRoles) (ha : t.addressOf? r = some a)
    (hcEc : recordOf Ec a = some c) (hblobEc : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b)
    (hgood : Good ⟨Ec, env₁, t, none⟩ calls)
    (hinfo : c.info = .defn d) (hlv0 : d.lvls.toNat = 0) (hlogic : InLogic c)
    (hvl : (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀)
    (h3 : val₀.looseBVarsBounded 0 = true) (h4 : val₀.allLevelParamsDefined [] = true)
    (hcV : LoadedReads.canonAnn c [] (0 + 1) d.value val₀ = some val)
    (hstored : Decl.UsedRefsStored t env₁ c) (hpre : RoleOps.WfPrefix env₁ (.role r))
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natOpNames) :
    ∀ eq ∈ Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey),
      OpRefine.EqObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val eq := by
  intro eq heq
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨hpz, hcount, hnatOk, h64⟩ := opTables_struct_ord hmem
  have hk2 : RoleVal.roleSpecKindNat r = 2 := (specKind_two_iff_ord r).mpr hop
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
  have htblR : TableRep t h x_tbl := htbl.toTableRep
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
      ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev238 hc279 =>
    have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
    have hsub236 : ∀ cl ∈ cs236, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
    obtain ⟨ext_ba, a', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
    have ea : a' = a := Option.some.inj (had.symm.trans ha)
    subst ea
    obtain ⟨b, hbr, hba⟩ := ha_m2
    subst hba
    have hkb : Core.keyOf t (ixAddr b) = .role r := keyOf_of_addressOf htwf had
    have ext32_111 : Heap.Extends m32 m111 :=
      ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)
    have exth_111 : Heap.Extends h m111 := ext_ba.trans (ev47.heap_extends.trans ext32_111)
    have hvlEc := ReaderReads.exprReader_mono hblobEc hvl
    have h4' : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by rw [hlv0]; exact h4
    obtain ⟨tyPtr, valPtr, hintV, blobs, val', hcV', hldv, htmV, rval⟩ :=
      get_ci_defn_value_exact_ord ht (hgood.sub hsub45).1 hbr ev47 hcEc hinfo hlogic hvlEc h3 h4'
    have hvv : val' = val := by rw [hlv0] at hcV'; exact Option.some.inj (hcV'.symm.trans hcV)
    rw [hvv, hlv0, Decl.posOf_range] at htmV
    have hv31 : v31 = Ingress.defnValShape d tyPtr valPtr hintV :=
      Except.ok.inj (ld41.symm.trans hldv)
    match Obs.«KernelRoles::validate_op».obs ev238 with
    | .other (heq575 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
    | .Defn (m391 := m391) (m400 := m400) (m443 := m443) (m463 := m463) (v399 := v399)
        (v440 := v440) (v441 := v441) (x_val := x_val) (cs486 := cs486) (hv114 := hci)
        (ev412 := ev412) (ev453 := ev453) (ev473 := ev473) (heq482 := heq482) (ev488 := ev488)
        (hc544 := hca) .. =>
      have memE : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (roleNum r), v1, x_val, v399, .field 0], m463⟩ : Call F) ∈ cs236 := by
        rw [hca]; simp
      have memR : (⟨"KernelRoles::role_evidence", [x_tbl, .field (roleNum r)], m391⟩ : Call F) ∈
          cs236 := by rw [hca]; simp
      have ext111_463 : Heap.Extends m111 m463 := (ev238.call_heap_bounds memE).1
      have ext111_391 : Heap.Extends m111 m391 := (ev238.call_heap_bounds memR).1
      have hsub486 : ∀ cl ∈ cs486, cl ∈ calls := fun cl hm => hsub236 cl (by rw [hca]; simp [hm])
      rw [hv31] at hci
      have hkind : d.kind = .defn := by
        cases hk : d.kind with
        | defn => rfl
        | opaq => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci
        | thm => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci
      have hsh : Ingress.defnValShape d tyPtr valPtr hintV = .construct Core.kciEnum "Defn"
          [.field (d.lvls.toNat : F), tyPtr, valPtr, Ingress.repDefSafetyVal d.safety, hintV] := by
        simp [Ingress.defnValShape, hkind]
      rw [hsh] at hci
      have hfl := (Value.construct.inj hci).2.2
      simp only [List.cons.injEq] at hfl
      obtain ⟨-, -, hxval, -, -⟩ := hfl
      let c₀ : Ctx := { E := default, env := default, t := t, lim := none }
      obtain ⟨es, hlist, -⟩ := role_evidence_step (ScopedCtx.unrestricted c₀) ev412 x_tbl r rfl
        (htblR.mono (exth_111.trans ext111_391))
      obtain ⟨hlen, hm443⟩ := evList_length_ord ev453 hlist
      obtain ⟨hcnt, hm463⟩ := op_equation_count_val_ord hcount ev473
      have hlist463 : RepList evListEnum EvRep m463 es v399 := by rw [hm463, hm443]; exact hlist
      have hge : (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length ≤ es.length :=
        le_length_of_cast_ord (by omega) (Value.field.inj (hlen.symm.trans (heq482.trans hcnt)))
      have ext32_463 : Heap.Extends m32 m463 := ext32_111.trans ext111_463
      have hv463 : TmC (Core.keyOf t) m463 val valPtr := (htmV.mono ext32_463).toTmC
      have hvcells : ∀ h₂, Heap.Extends m463 h₂ → ∀ x, AddrIn h₂ valPtr x →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro h₂ e₂ x hin
        have hin32 := TmExact.addrIn_back (htmV 0 (fun _ => .sort .zero)) (ext32_463.trans e₂)
          x hin
        rcases Ingress.RawConvExpr.addrIn_used rval x hin32 with ⟨i, hi, hr⟩ | hr
        · have hu : i ∈ usedRefIdxs c := by
            unfold usedRefIdxs; rw [hinfo]
            rcases hi with hi | ⟨s, hs, his⟩
            · exact List.mem_append_right _ (List.mem_append_right _ hi)
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, his⟩)
          exact hstored i hu (ixAddr x) hr
        · cases hr
      have hside : ∀ x : Bytes.Address, sidePrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro x hn hne
        have hkne : Core.keyOf t (ixAddr x) ≠ .role r := fun hEq =>
          hne (Decl.ixAddr_injective (Core.keyOf_inj htwf (hEq.trans hkb.symm)))
        exact sidePrefix_stored hpre hn hkne
      have hall := eqObs_of_evidence_ord (Ec := Ec) (env := env₁) (lim := RoleVal.groupValLimit g)
        (val := val) ht hmem hpz hnatOk
        (Claim.RCFullRep.toRCRep (hrc.mono (exth_111.trans ext111_463)))
        (htblR.mono (exth_111.trans ext111_463))
        (Bytes.repAddressRef_heapMono₂ addrTy (ev47.heap_extends.trans ext32_463) hbr)
        hkb hv463 hvcells hside (es := es) 0 (Heap.Extends.refl _) hlist463
        (by rw [← hxval] at ev488; simpa using ev488) (hgood.sub hsub486)
      obtain ⟨i, hgi⟩ := List.mem_iff_getElem?.mp heq
      have hi : i < (Ix.Kernel.natOpEquations 0 (Ix.Kernel.Key.role r : KKey)).length := by
        by_contra hge'; rw [List.getElem?_eq_none (by omega)] at hgi; cases hgi
      exact hall i (by omega) eq (by simpa using hgi)
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk2] at hsk_f
    exact absurd (Value.field.inj hsk_f) (by decide)

/-! ## Section 5: Certificate proof reading (`TmROrd`), `subst_const_raw`, and `lower` -/

private inductive TmROrd (κ : _root_.Address → KKey) (h : Heap F) : KExpr → SourceValue F → Prop where
  | bvar {addr : Nat} {i : F}
      (cell : h[addr]? = some (.construct kexprEnum "BVar" [.field i]))
      (hsmall : ZMod.val i < 9223372036854775808) :
      TmROrd κ h (.bvar (ZMod.val i)) (.ptr (.enum kexprEnum) addr)
  | sort {addr : Nat} {lp : SourceValue F} {l : KLevel}
      (cell : h[addr]? = some (.construct kexprEnum "Srt" [lp]))
      (rl : Ingress.RawKLevel h l lp) :
      TmROrd κ h (.sort l) (.ptr (.enum kexprEnum) addr)
  | const {addr : Nat} {ap lsp : SourceValue F} {a : Bytes.Address} {ls : List KLevel}
      [res : Resolved (κ (ixAddr a))]
      (cell : h[addr]? = some (.construct kexprEnum "Const" [ap, lsp]))
      (ra : Bytes.RepAddressRef addrTy h a ap) (rls : Ingress.RawKLevelList h ls lsp) :
      TmROrd κ h (.const (κ (ixAddr a)) ls) (.ptr (.enum kexprEnum) addr)
  | app {addr : Nat} {fp ap : SourceValue F} {Ef Ea : KExpr}
      (cell : h[addr]? = some (.construct kexprEnum "App" [fp, ap]))
      (rf : TmROrd κ h Ef fp) (ra : TmROrd κ h Ea ap) :
      TmROrd κ h (.app Ef Ea) (.ptr (.enum kexprEnum) addr)
  | lam {addr : Nat} {tp bp lp : SourceValue F} {T B : KExpr} {ℓ : KLevel}
      (cell : h[addr]? = some (.construct kexprEnum "Lam" [tp, bp, lp]))
      (rt : TmROrd κ h T tp) (rb : TmROrd κ h B bp) (rl : KernelLevels.RepKLevel h ℓ lp) :
      TmROrd κ h (.lam T B (bmeta ℓ)) (.ptr (.enum kexprEnum) addr)
  | forallE {addr : Nat} {tp bp lp : SourceValue F} {T B : KExpr} {ℓ : KLevel}
      (cell : h[addr]? = some (.construct kexprEnum "Forall" [tp, bp, lp]))
      (rt : TmROrd κ h T tp) (rb : TmROrd κ h B bp) (rl : KernelLevels.RepKLevel h ℓ lp) :
      TmROrd κ h (.forallE T B (bmeta ℓ)) (.ptr (.enum kexprEnum) addr)
  | letE {addr : Nat} {tp vp bp : SourceValue F} {T V B : KExpr}
      (cell : h[addr]? = some (.construct kexprEnum "Let" [tp, vp, bp]))
      (rt : TmROrd κ h T tp) (rv : TmROrd κ h V vp) (rb : TmROrd κ h B bp) :
      TmROrd κ h (instShift V 0 B) (.ptr (.enum kexprEnum) addr)
  | litNat {addr : Nat} {lp : SourceValue F} {limbs : List UInt64}
      (cell : h[addr]? = some (.construct kexprEnum "Lit" [.construct klitEnum "Nat" [lp]]))
      (rl : RepList limbListEnum RepU64 h limbs lp) (hc : limbs.getLast? ≠ some 0) :
      TmROrd κ h (.lit (.natVal (limbsVal limbs))) (.ptr (.enum kexprEnum) addr)
  | litStr {addr : Nat} {bp : SourceValue F} {bytes : List UInt8} {s : String}
      (cell : h[addr]? = some (.construct kexprEnum "Lit" [.construct klitEnum "Str" [bp]]))
      (rb : Bytes.RepByteStream byteListEnum h bytes bp) (hs : StrBytes s bytes) :
      TmROrd κ h (.lit (.strVal s)) (.ptr (.enum kexprEnum) addr)
  | proj {addr : Nat} {ap ep : SourceValue F} {a : Bytes.Address} {i : F} {E : KExpr}
      [res : Resolved (κ (ixAddr a))] [perm : ProjPermitted κ (ixAddr a)]
      (cell : h[addr]? = some (.construct kexprEnum "Proj" [ap, .field i, ep]))
      (ra : Bytes.RepAddressRef addrTy h a ap) (re : TmROrd κ h E ep) :
      TmROrd κ h (.proj (κ (ixAddr a)) (ZMod.val i) E) (.ptr (.enum kexprEnum) addr)

private theorem TmROrd.mono {κ : _root_.Address → KKey} {h₁ h₂ : Heap F} {E : KExpr}
    {p : SourceValue F} (ext : Heap.Extends h₁ h₂) (rep : TmROrd κ h₁ E p) : TmROrd κ h₂ E p := by
  induction rep with
  | bvar cell hs => exact .bvar (ext.getElem?_eq cell) hs
  | sort cell rl => exact .sort (ext.getElem?_eq cell) (rl.mono ext)
  | const cell ra rls =>
    exact .const (ext.getElem?_eq cell) (Bytes.repAddressRef_heapMono₂ addrTy ext ra) (rls.mono ext)
  | app cell _ _ ihf iha => exact .app (ext.getElem?_eq cell) ihf iha
  | lam cell _ _ rl iht ihb => exact .lam (ext.getElem?_eq cell) iht ihb (rl.mono ext)
  | forallE cell _ _ rl iht ihb => exact .forallE (ext.getElem?_eq cell) iht ihb (rl.mono ext)
  | letE cell _ _ _ iht ihv ihb => exact .letE (ext.getElem?_eq cell) iht ihv ihb
  | litNat cell rl hc =>
    exact .litNat (ext.getElem?_eq cell) (repList_heapMono₂ _ repU64_heapMono₂ ext rl) hc
  | litStr cell rb hs =>
    exact .litStr (ext.getElem?_eq cell) (Bytes.repByteStream_heapMono₂ _ ext rb) hs
  | proj cell ra _ ihe =>
    exact .proj (ext.getElem?_eq cell) (Bytes.repAddressRef_heapMono₂ addrTy ext ra) ihe

private theorem TmROrd.cell_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p v : SourceValue F} (rep : TmROrd κ h E p) (hl : loadValue h p = .ok v) :
    ∃ addr, p = .ptr (.enum kexprEnum) addr ∧ h[addr]? = some v := by
  cases rep with
  | bvar cell | sort cell | const cell | app cell | lam cell | forallE cell
  | letE cell | litNat cell | litStr cell | proj cell => exact ⟨_, rfl, cell_load_ord cell hl⟩

private theorem TmROrd.const_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p ap lsp : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Const" [ap, lsp])) :
    ∃ a ls, E = .const (κ (ixAddr a)) ls ∧ Bytes.RepAddressRef addrTy h a ap ∧
      Ingress.RawKLevelList h ls lsp := by
  cases rep with
  | const cell ra rls =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2; subst h1 h2
    exact ⟨_, _, rfl, ra, rls⟩
  | bvar cell | sort cell | app cell | lam cell | forallE cell | letE cell
  | litNat cell | litStr cell | proj cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem TmROrd.app_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p fp ap : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "App" [fp, ap])) :
    ∃ Ef Ea, E = .app Ef Ea ∧ TmROrd κ h Ef fp ∧ TmROrd κ h Ea ap := by
  cases rep with
  | app cell rf ra =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2; subst h1 h2
    exact ⟨_, _, rfl, rf, ra⟩
  | bvar cell | sort cell | const cell | lam cell | forallE cell | letE cell
  | litNat cell | litStr cell | proj cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem TmROrd.lam_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p tp bp lp : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Lam" [tp, bp, lp])) :
    ∃ T B ℓ, E = .lam T B (bmeta ℓ) ∧ TmROrd κ h T tp ∧ TmROrd κ h B bp ∧
      KernelLevels.RepKLevel h ℓ lp := by
  cases rep with
  | lam cell rt rb rl =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2 h3; injection h3 with h3; subst h1 h2 h3
    exact ⟨_, _, _, rfl, rt, rb, rl⟩
  | bvar cell | sort cell | const cell | app cell | forallE cell | letE cell
  | litNat cell | litStr cell | proj cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem TmROrd.forallE_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p tp bp lp : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Forall" [tp, bp, lp])) :
    ∃ T B ℓ, E = .forallE T B (bmeta ℓ) ∧ TmROrd κ h T tp ∧ TmROrd κ h B bp ∧
      KernelLevels.RepKLevel h ℓ lp := by
  cases rep with
  | forallE cell rt rb rl =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2 h3; injection h3 with h3; subst h1 h2 h3
    exact ⟨_, _, _, rfl, rt, rb, rl⟩
  | bvar cell | sort cell | const cell | app cell | lam cell | letE cell
  | litNat cell | litStr cell | proj cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem TmROrd.letE_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p tp vp bp : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Let" [tp, vp, bp])) :
    ∃ T V B, E = instShift V 0 B ∧ TmROrd κ h T tp ∧ TmROrd κ h V vp ∧ TmROrd κ h B bp := by
  cases rep with
  | letE cell rt rv rb =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2 h3; injection h3 with h3; subst h1 h2 h3
    exact ⟨_, _, _, rfl, rt, rv, rb⟩
  | bvar cell | sort cell | const cell | app cell | lam cell | forallE cell
  | litNat cell | litStr cell | proj cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem TmROrd.proj_of_load {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p ap fp ep : SourceValue F} (rep : TmROrd κ h E p)
    (hl : loadValue h p = .ok (.construct kexprEnum "Proj" [ap, fp, ep])) :
    ∃ (a : Bytes.Address) (i : F) (E₁ : KExpr),
      fp = .field i ∧ E = .proj (κ (ixAddr a)) (ZMod.val i) E₁ ∧
      Bytes.RepAddressRef addrTy h a ap ∧ TmROrd κ h E₁ ep ∧
      Resolved (κ (ixAddr a)) ∧ ProjPermitted κ (ixAddr a) := by
  cases rep with
  | @proj addr ap' ep' a i E₁ res perm cell ra re =>
    obtain ⟨_, hxs⟩ := load_cell cell hl
    injection hxs with h1 h2; injection h2 with h2 h3; injection h3 with h3; subst h1 h2 h3
    exact ⟨_, _, _, rfl, rfl, ra, re, res, perm⟩
  | bvar cell | sort cell | const cell | app cell | lam cell | forallE cell | letE cell
  | litNat cell | litStr cell => exact (load_cell_ne cell hl (by decide)).elim

private theorem cert_val_lt_ord {n : Nat} (h : n < 72057594037927936) : ZMod.val (n : F) = n :=
  ZMod.val_natCast_of_lt (by change _ < 18446744069414584321; omega)

private theorem rawConv_tmR_ord {κ : _root_.Address → KKey} [∀ a, Resolved (κ a)]
    {refs recurAddrs : List _root_.Address} {univs : List Ixon.Univ} {sharing : List Ixon.Expr}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat} {e : Ixon.Expr}
    {p : SourceValue F} (raw : Ingress.RawConvExpr refs recurAddrs univs sharing blobs h bound e p) :
    ∃ E, TmROrd κ h E p := by
  induction raw with
  | var hidx cell => refine ⟨_, .bvar cell ?_⟩; rw [cert_val_lt_ord hidx]; omega
  | sort _ _ rl cell => exact ⟨_, .sort cell rl⟩
  | ref _ _ _ ra _ rls cell => exact ⟨_, .const cell ra rls⟩
  | recur _ _ _ ra _ rls cell => exact ⟨_, .const cell ra rls⟩
  | prj _ _ _ _ ra _ cell ih => obtain ⟨E, hE⟩ := ih; exact ⟨_, .proj cell ra hE⟩
  | str _ _ _ rbs hs cell => exact ⟨_, .litStr cell rbs hs⟩
  | nat _ _ _ _ rlimbs hlast _ cell => exact ⟨_, .litNat cell rlimbs hlast⟩
  | app _ _ cell ihf iha =>
    obtain ⟨Ef, hf⟩ := ihf; obtain ⟨Ea, ha⟩ := iha; exact ⟨_, .app cell hf ha⟩
  | lam rl _ _ cell iht ihb =>
    obtain ⟨T, ht⟩ := iht; obtain ⟨B, hb⟩ := ihb; exact ⟨_, .lam cell ht hb rl⟩
  | all rl _ _ cell iht ihb =>
    obtain ⟨T, ht⟩ := iht; obtain ⟨B, hb⟩ := ihb; exact ⟨_, .forallE cell ht hb rl⟩
  | letE _ _ _ cell iht ihv ihb =>
    obtain ⟨T, ht⟩ := iht; obtain ⟨V, hv⟩ := ihv; obtain ⟨B, hb⟩ := ihb
    exact ⟨_, .letE cell ht hv hb⟩
  | share _ _ _ ih => exact ih

private theorem repKLevel_raw_ord {h : Heap F} {l : KLevel} {p : SourceValue F}
    (rep : KernelLevels.RepKLevel h l p) : Ingress.RawKLevel h l p := by
  induction rep with
  | zero cell => exact .zero cell
  | succ cell _ ih => exact .succ cell ih
  | max cell _ _ ihu ihv => exact .max cell ihu ihv
  | imax cell _ _ ihu ihv => exact .imax cell ihu ihv
  | param hn cell => exact .param (by omega) cell

private theorem repKLevelList_raw_ord {h : Heap F} {ls : List KLevel} {p : SourceValue F}
    (rep : KernelLevels.RepKLevelList h ls p) : Ingress.RawKLevelList h ls p := by
  have h1 : RepList KernelLevels.klevelListEnum Ingress.RawKLevel h ls p :=
    OpOpen.repList_imp (fun _ _ _ x => repKLevel_raw_ord x) rep
  unfold Ingress.RawKLevelList; rw [Core.klevelListEnum_eq]; exact h1

private theorem tmExact_toTmR_ord {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F} (rep : Decl.TmExact κ 0 Γ h k E p) :
    TmROrd κ h E p := by
  induction rep with
  | bvarLocal cell hs hi => exact .bvar cell hs
  | bvarFree _ _ _ hd => omega
  | sort cell rl => exact .sort cell (repKLevel_raw_ord rl)
  | const cell ra rls => exact .const cell ra (repKLevelList_raw_ord rls)
  | app cell _ _ ihf iha => exact .app cell ihf iha
  | lam cell _ _ rl iht ihb => exact .lam cell iht ihb rl
  | forallE cell _ _ rl iht ihb => exact .forallE cell iht ihb rl
  | letE cell _ _ _ iht ihv ihb => exact .letE cell iht ihv ihb
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | proj cell ra _ ihe => exact .proj cell ra ihe

private theorem subst_const_raw_aux_ord (κ : _root_.Address → KKey) (a v : SourceValue F)
    (b : Bytes.Address) (val : KExpr) (hvc : val.looseBVarsBounded 0 = true)
    (hinj : ∀ b', κ (ixAddr b') = κ (ixAddr b) → b' = b) :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (cs : List (Call F)), ObsFn W fname args h r h' cs →
      fname = "KernelSubst::subst_const" → ∀ (e : SourceValue F) (X : KExpr),
        args = [e, a, v] → TmROrd κ h X e → Bytes.RepAddressRef addrTy h b a → TmROrd κ h val v →
        TmROrd κ h' (Expr.substConstAll (κ (ixAddr b)) val X) r ∧
          ∀ h₂, Heap.Extends h' h₂ → ∀ x, AddrIn h₂ r x →
            AddrIn h₂ v x ∨ (AddrIn h₂ e x ∧ x ≠ b) ∨ ProjIn h₂ e x :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => fname = "KernelSubst::subst_const" →
      ∀ (e : SourceValue F) (X : KExpr),
        args = [e, a, v] → TmROrd κ h X e → Bytes.RepAddressRef addrTy h b a → TmROrd κ h val v →
        TmROrd κ h' (Expr.substConstAll (κ (ixAddr b)) val X) r ∧
          ∀ h₂, Heap.Extends h' h₂ → ∀ x, AddrIn h₂ r x →
            AddrIn h₂ v x ∨ (AddrIn h₂ e x ∧ x ≠ b) ∨ ProjIn h₂ e x)
    (fun fname args h r h' cs ev ih hfn e X hargs hX ha hv => by
      subst hfn hargs
      match Obs.«KernelSubst::subst_const».obs ev with
      | .Const_n1_Nil (ld12 := ld) (ev44 := aeq) (ld76 := ldn) (he85 := hr) (he86 := hh) .. =>
        subst hr hh
        obtain ⟨a', us, hXe, ra, rls⟩ := hX.const_of_load ld
        subst hXe
        obtain ⟨h1, hm⟩ := Lib.address_eq_spec aeq ra ha
        subst hm
        by_cases hab : a' = b
        · have hls : us = [] := Core.RepList.nil_of_load rls ldn
          subst hls hab; rw [OpOpen.substConstAll_const_self]
          exact ⟨hv, fun _ _ x hin => Or.inl hin⟩
        · rw [ite_eq_right hab] at h1; exact absurd (Value.field.inj h1) one_ne_zero
      | .Const_n1_Cons (heq132 := h01) .. => exact absurd (Value.field.inj h01) zero_ne_one
      | .Const_other (ld12 := ld) (ev44 := aeq) (hne138 := hne) (he143 := hr) (he144 := hh) .. =>
        subst hr hh
        obtain ⟨a', us, hXe, ra, -⟩ := hX.const_of_load ld
        obtain ⟨h1, hm⟩ := Lib.address_eq_spec aeq ra ha
        subst hm h1
        have hab : a' ≠ b := fun hab => hne (by rw [ite_eq_left hab])
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hXe
        rw [OpOpen.substConstAll_const_ne val us (fun hk => hab (hinj a' hk))]
        refine ⟨hX, fun h₂ ext x hin => Or.inr (Or.inl ⟨hin, ?_⟩)⟩
        subst he
        have hxr := addrIn_const_inv (ext.getElem?_eq hcell) hin
        have e' : a' = x := Bytes.repAddressRef_inj U32.Goldilocks.compatible
          (Bytes.repAddressRef_heapMono₂ addrTy ext ra) hxr
        rw [← e']; exact hab
      | .App (m210 := m₂) (v171 := r₁) (v172 := r₂) (ld12 := ld) (he167 := hr) (hm166 := hm)
          (ev184 := e1) (ev220 := e2) (hc245 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨Ef, Ea, hXe, hf, hx⟩ := hX.app_of_load ld
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hXe he
        obtain ⟨t1, c1⟩ := ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ Ef rfl hf ha hv
        obtain ⟨t2, c2⟩ := ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ Ea rfl (hx.mono ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1)
        refine ⟨?_, fun h₂ ext x hin => ?_⟩
        · exact .app (by simp) ((t1.mono ext2).mono ext3) (t2.mono ext3)
        · have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
            (x := .construct "KernelTypes::KExprNode" "App" [r₁, r₂]))
          have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
          rcases addrIn_app_inv hnew hin with h1 | h1
          · rcases c1 h₂ (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.appFn hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.appFn hc₂ hp))
          · rcases c2 h₂ (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.appArg hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.appArg hc₂ hp))
      | .Lam (m316 := m₂) (v276 := r₁) (v277 := r₂) (x_bl := xbl) (ld12 := ld) (he272 := hr)
          (hm271 := hm) (ev290 := e1) (ev326 := e2) (hc358 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨T, B, ℓ, hXe, ht, hb, hl⟩ := hX.lam_of_load ld
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hXe he
        obtain ⟨t1, c1⟩ := ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ T rfl ht ha hv
        obtain ⟨t2, c2⟩ := ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ B rfl (hb.mono ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1)
        refine ⟨?_, fun h₂ ext x hin => ?_⟩
        · exact .lam (by simp) ((t1.mono ext2).mono ext3) (t2.mono ext3)
            (hl.mono ((ext1.trans ext2).trans ext3))
        · have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
            (x := .construct "KernelTypes::KExprNode" "Lam" [r₁, r₂, xbl]))
          have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
          rcases addrIn_lam_inv hnew hin with h1 | h1
          · rcases c1 h₂ (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.lamTy hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.lamTy hc₂ hp))
          · rcases c2 h₂ (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.lamBody hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.lamBody hc₂ hp))
      | .Forall (m429 := m₂) (v389 := r₁) (v390 := r₂) (x_bl := xbl) (ld12 := ld)
          (he385 := hr) (hm384 := hm) (ev403 := e1) (ev439 := e2) (hc471 := hc) .. =>
        have ext3 := ext_snoc_ord hm; have ext1 := e1.heap_extends; have ext2 := e2.heap_extends
        subst hc hr hm
        obtain ⟨T, B, ℓ, hXe, ht, hb, hl⟩ := hX.forallE_of_load ld
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hXe he
        obtain ⟨t1, c1⟩ := ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ T rfl ht ha hv
        obtain ⟨t2, c2⟩ := ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ B rfl (hb.mono ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1)
        refine ⟨?_, fun h₂ ext x hin => ?_⟩
        · exact .forallE (by simp) ((t1.mono ext2).mono ext3) (t2.mono ext3)
            (hl.mono ((ext1.trans ext2).trans ext3))
        · have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
            (x := .construct "KernelTypes::KExprNode" "Forall" [r₁, r₂, xbl]))
          have hc₂ := ((ext1.trans ext2).trans (ext3.trans ext)).getElem?_eq hcell
          rcases addrIn_forall_inv hnew hin with h1 | h1
          · rcases c1 h₂ (ext2.trans (ext3.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.forallTy hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.forallTy hc₂ hp))
          · rcases c2 h₂ (ext3.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.forallBody hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.forallBody hc₂ hp))
      | .Let (m578 := m₂) (v502 := r₁) (v503 := r₂) (v504 := r₃) (ld12 := ld) (he498 := hr)
          (hm497 := hm) (ev516 := e1) (ev552 := e2) (ev588 := e3) (hc613 := hc) .. =>
        have ext4 := ext_snoc_ord hm; have ext1 := e1.heap_extends
        have ext2 := e2.heap_extends; have ext3 := e3.heap_extends
        subst hc hr hm
        obtain ⟨T, V, B, hXe, ht, hvv, hb⟩ := hX.letE_of_load ld
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hXe he
        obtain ⟨t1, c1⟩ := ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ T rfl ht ha hv
        obtain ⟨t2, c2⟩ := ih _ _ _ _ _ _ ord_lt_calls e2 rfl _ V rfl (hvv.mono ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 ha) (hv.mono ext1)
        obtain ⟨t3, c3⟩ := ih _ _ _ _ _ _ ord_lt_calls e3 rfl _ B rfl (hb.mono (ext1.trans ext2))
          (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans ext2) ha)
          (hv.mono (ext1.trans ext2))
        refine ⟨?_, fun h₂ ext x hin => ?_⟩
        · rw [OpOpen.substConstAll_instShift hvc]
          exact .letE (by simp) (((t1.mono ext2).mono ext3).mono ext4) ((t2.mono ext3).mono ext4)
            (t3.mono ext4)
        · have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
            (x := .construct "KernelTypes::KExprNode" "Let" [r₁, r₂, r₃]))
          have hc₂ := ((ext1.trans ext2).trans (ext3.trans (ext4.trans ext))).getElem?_eq hcell
          rcases addrIn_let_inv hnew hin with h1 | h1 | h1
          · rcases c1 h₂ (ext2.trans (ext3.trans (ext4.trans ext))) x h1 with
              hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.letTy hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.letTy hc₂ hp))
          · rcases c2 h₂ (ext3.trans (ext4.trans ext)) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.letVal hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.letVal hc₂ hp))
          · rcases c3 h₂ (ext4.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.letBody hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.letBody hc₂ hp))
      | .Proj (m662 := m₂) (v646 := r₁) (x_s := xs) (x_i := xi) (ld12 := ld) (he640 := hr)
          (ev_fcagpdzw := aeq) (hm639 := hm) (ev672 := e1) (hc697 := hc) .. =>
        have ext2 := ext_snoc_ord hm; have ext0 := aeq.heap_extends
        have ext1 := ext0.trans e1.heap_extends
        subst hc hr hm
        obtain ⟨s, i, Es, hxi, hXe, ra, hes, hres, hperm⟩ := hX.proj_of_load ld
        obtain ⟨addr, he, hcell⟩ := hX.cell_of_load ld
        subst hxi hXe he
        obtain ⟨t1, c1⟩ := ih _ _ _ _ _ _ ord_lt_calls e1 rfl _ Es rfl (hes.mono ext0)
          (Bytes.repAddressRef_heapMono₂ addrTy ext0 ha) (hv.mono ext0)
        refine ⟨?_, fun h₂ ext x hin => ?_⟩
        · exact .proj (by simp) (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans ext2) ra)
            (t1.mono ext2)
        · have hnew := ext.getElem?_eq (snoc_cell_ord (h := m₂)
            (x := .construct "KernelTypes::KExprNode" "Proj" [xs, .field i, r₁]))
          have hc₂ := (ext1.trans (ext2.trans ext)).getElem?_eq hcell
          have ra₂ := Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans (ext2.trans ext)) ra
          rcases addrIn_proj_inv hnew hin with h1 | h1
          · have e' : s = x := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra₂ h1
            subst e'; exact Or.inr (Or.inr (.head hc₂ ra₂))
          · rcases c1 h₂ (ext2.trans ext) x h1 with hv' | ⟨hf', hne⟩ | hp
            · exact Or.inl hv'
            · exact Or.inr (Or.inl ⟨.projArg hc₂ hf', hne⟩)
            · exact Or.inr (Or.inr (.projArg hc₂ hp))
      | .other (ld12 := ld) (hne146 := n1) (hne246 := n2) (hne359 := n3) (hne472 := n4)
          (hne614 := n5) (hne698 := n6) (he703 := hr) (he704 := hh) .. =>
        subst hr hh
        cases hX with
        | bvar cell hs =>
          exact ⟨.bvar cell hs, fun _ ext _ hin =>
            (addrIn_none (ext.getElem?_eq cell) (by decide) hin).elim⟩
        | sort cell rl =>
          exact ⟨.sort cell rl, fun _ ext _ hin =>
            (addrIn_none (ext.getElem?_eq cell) (by decide) hin).elim⟩
        | litNat cell rl hc =>
          exact ⟨.litNat cell rl hc, fun _ ext _ hin =>
            (addrIn_none (ext.getElem?_eq cell) (by decide) hin).elim⟩
        | litStr cell rb hs =>
          exact ⟨.litStr cell rb hs, fun _ ext _ hin =>
            (addrIn_none (ext.getElem?_eq cell) (by decide) hin).elim⟩
        | const cell =>
          exact (n1 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim
        | app cell =>
          exact (n2 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim
        | lam cell =>
          exact (n3 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim
        | forallE cell =>
          exact (n4 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim
        | letE cell =>
          exact (n5 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim
        | proj cell =>
          exact (n6 _ rfl (Option.some.inj ((cell_load_ord cell ld).symm.trans cell))).elim)

private theorem subst_const_raw_ord {κ : _root_.Address → KKey} {h h' : Heap F} {X val : KExpr}
    {e a v r : SourceValue F} {b : Bytes.Address} {cs : List (Call F)}
    (hinj : ∀ b', κ (ixAddr b') = κ (ixAddr b) → b' = b) (hvc : val.looseBVarsBounded 0 = true)
    (ha : Bytes.RepAddressRef addrTy h b a) (hv : TmROrd κ h val v) (hX : TmROrd κ h X e)
    (ev : ObsFn W "KernelSubst::subst_const" [e, a, v] h r h' cs) :
    TmROrd κ h' (Expr.substConstAll (κ (ixAddr b)) val X) r ∧ Heap.Extends h h' ∧
      ∀ h₂, Heap.Extends h' h₂ → ∀ x, AddrIn h₂ r x →
        AddrIn h₂ v x ∨ (AddrIn h₂ e x ∧ x ≠ b) ∨ ProjIn h₂ e x := by
  obtain ⟨t, c⟩ := subst_const_raw_aux_ord κ a v b val hvc hinj _ _ _ _ _ _ ev rfl e X rfl hX ha hv
  exact ⟨t, ev.heap_extends, c⟩

private theorem raw_univ_params_seen_ord {h : Heap F} {u : KLevel} {pu : SourceValue F}
    (hu : Ingress.RawKLevel h u pu) :
    ∀ {nl : Nat} {h₁ h₂ : Heap F} {r : SourceValue F} {cs : List (Call F)},
      Heap.Extends h h₁ →
      ObsFn W "KernelCheck::validate_univ_params_seen" [pu, .field (nl : F)] h₁ r h₂ cs →
      KernelLevels.ParamsLt 4294967296 u := by
  induction hu with
  | zero cell => intros; trivial
  | succ cell _ ih =>
    intro nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_univ_params_seen».obs ev with
      ⟨ld12, _, _, _⟩ | ⟨x_inner, cs40, ld12, ev42, hc59⟩ |
      ⟨x_a, x_b, v77, m78, cs88, cs110, ld12, ev90, ev112, hc129⟩ |
      ⟨x_a, x_b, v147, m148, cs158, cs180, ld12, ev160, ev182, hc199⟩ |
      ⟨x_i, v223, m226, cs234, ld12, ev236, heq259, _, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; injection hxs with hx; subst hx
    exact ih ext ev42
  | max cell _ _ ihl ihr =>
    intro nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_univ_params_seen».obs ev with
      ⟨ld12, _, _, _⟩ | ⟨x_inner, cs40, ld12, ev42, hc59⟩ |
      ⟨x_a, x_b, v77, m78, cs88, cs110, ld12, ev90, ev112, hc129⟩ |
      ⟨x_a, x_b, v147, m148, cs158, cs180, ld12, ev160, ev182, hc199⟩ |
      ⟨x_i, v223, m226, cs234, ld12, ev236, heq259, _, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact ⟨ihl ext ev90, ihr (ext.trans ev90.heap_extends) ev112⟩
  | imax cell _ _ ihl ihr =>
    intro nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_univ_params_seen».obs ev with
      ⟨ld12, _, _, _⟩ | ⟨x_inner, cs40, ld12, ev42, hc59⟩ |
      ⟨x_a, x_b, v77, m78, cs88, cs110, ld12, ev90, ev112, hc129⟩ |
      ⟨x_a, x_b, v147, m148, cs158, cs180, ld12, ev160, ev182, hc199⟩ |
      ⟨x_i, v223, m226, cs234, ld12, ev236, heq259, _, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact ⟨ihl ext ev160, ihr (ext.trans ev160.heap_extends) ev182⟩
  | param hn cell =>
    intro nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_univ_params_seen».obs ev with
      ⟨ld12, _, _, _⟩ | ⟨x_inner, cs40, ld12, ev42, hc59⟩ |
      ⟨x_a, x_b, v77, m78, cs88, cs110, ld12, ev90, ev112, hc129⟩ |
      ⟨x_a, x_b, v147, m148, cs158, cs180, ld12, ev160, ev182, hc199⟩ |
      ⟨x_i, v223, m226, cs234, ld12, ev236, heq259, _, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; injection hxs with hx; subst hx
    obtain ⟨hlt, -, -, -, -⟩ := Lib.less_than_fields_field ev236
    rw [cert_val_lt_ord hn] at hlt; exact hlt

private theorem raw_univ_params_list_ord {us : List KLevel} :
    ∀ {h : Heap F} {pus : SourceValue F}, Ingress.RawKLevelList h us pus →
      ∀ {nl : Nat} {h₁ h₂ : Heap F} {r : SourceValue F} {cs : List (Call F)},
        Heap.Extends h h₁ →
        ObsFn W "KernelCheck::validate_univ_params_list" [pus, .field (nl : F)] h₁ r h₂ cs →
        ∀ l ∈ us, KernelLevels.ParamsLt 4294967296 l := by
  induction us with
  | nil => intros; simp_all
  | cons u rest ih =>
    intro h pus hus nl h₁ h₂ r cs ext ev
    have hrep : RepList Core.klevelListEnum Ingress.RawKLevel h₁ (u :: rest) pus :=
      Ingress.RawKLevelList.mono ext hus
    rcases Obs.«KernelCheck::validate_univ_params_list».obs ev with
      ⟨ld12, _, _, _⟩ | ⟨x_u, x_rest, v42, m43, cs53, cs75, ld12, ev55, ev77, hc94⟩
    · exact nomatch Core.RepList.nil_of_load hrep ld12
    · obtain ⟨u', rest', heq, hu, hrest⟩ := Core.RepList.cons_of_load hrep ld12
      injection heq with e1 e2; subst e1 e2
      have hrest' : Ingress.RawKLevelList h₁ rest x_rest := hrest
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact raw_univ_params_seen_ord hu (Heap.Extends.refl _) ev55
      · exact ih hrest' ev55.heap_extends ev77 l hl

private theorem TmROrd.lower {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p : SourceValue F} (rep : TmROrd κ h E p) (Γ : Nat → KExpr) :
    ∀ {j nl : Nat} {h₁ h₂ : Heap F} {r : SourceValue F} {cs : List (Call F)},
      Heap.Extends h h₁ →
      ObsFn W "KernelCheck::validate_expr_well_scoped" [p, .field (j : F), .field (nl : F)]
        h₁ r h₂ cs →
      Decl.TmExact κ 0 Γ h j E p := by
  induction rep with
  | bvar cell hs =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨x_i, v36, m39, cs47, ld12, ev49, heq72, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; injection hxs with hx; subst hx heq72
    obtain ⟨-, -, hlt, -, -⟩ := Lib.less_than_fields_field ev49
    have h1 := hlt.mp rfl
    have h2 : ZMod.val (j : F) ≤ j := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
    exact .bvarLocal cell hs (by omega)
  | sort cell rl =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨x_l, cs93, ld12, ev95, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; injection hxs with hx; subst hx
    exact .sort cell (rl.toRepKLevel (raw_univ_params_seen_ord rl ext ev95))
  | const cell ra rls =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨x_addr, x_lvls, v130, m131, p138, cs144, v155, m156, cs166, v188, m191, cs199, cs221,
        ld12, ev146, _, ev168, ev201, _, ev223, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    have e1 := ev146.heap_extends.trans (ev168.heap_extends.trans ev201.heap_extends)
    exact .const cell ra (rls.toRepKLevelList (raw_univ_params_list_ord rls (ext.trans e1) ev223))
  | app cell _ _ ihf iha =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨x_f, x_a, v258, m259, cs269, cs299, ld12, ev271, ev301, hc326⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    exact .app cell (ihf ext ev271) (iha (ext.trans ev271.heap_extends) ev301)
  | lam cell _ _ rl iht ihb =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨x_t, x_b, x_l, v349, m350, cs360, v379, m380, cs390, cs420, v424,
        ld12, ev362, ev392, op446, ev422, hc455⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := hxs
    have hv : v424 = .field ((j + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at op446; rw [← op446]; push_cast; rfl
    rw [hv] at ev422
    exact .lam cell (iht (ext.trans ev362.heap_extends) ev392)
      (ihb (ext.trans (ev362.heap_extends.trans ev392.heap_extends)) ev422) rl
  | forallE cell _ _ rl iht ihb =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨x_t, x_b, x_l, v478, m479, cs489, v508, m509, cs519, cs549, v553,
        ld12, ev491, ev521, op575, ev551, hc584⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := hxs
    have hv : v553 = .field ((j + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at op575; rw [← op575]; push_cast; rfl
    rw [hv] at ev551
    exact .forallE cell (iht (ext.trans ev491.heap_extends) ev521)
      (ihb (ext.trans (ev491.heap_extends.trans ev521.heap_extends)) ev551) rl
  | letE cell _ _ _ iht ihv ihb =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨x_t, x_v, x_b, v607, m608, cs618, v645, m646, cs656, cs686, v690,
        ld12, ev620, ev658, op712, ev688, hc721⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, _, _, ld12, _, _⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨rfl, rfl, rfl⟩ := hxs
    have hv : v690 = .field ((j + 1 : Nat) : F) := by
      simp only [evalBinOp, Except.ok.injEq] at op712; rw [← op712]; push_cast; rfl
    rw [hv] at ev688
    exact .letE cell (iht ext ev620) (ihv (ext.trans ev620.heap_extends) ev658)
      (ihb (ext.trans (ev620.heap_extends.trans ev658.heap_extends)) ev688)
  | litNat cell rl hc => intro _ _ _ _ _ _ _ _; exact .litNat cell rl hc
  | litStr cell rb hs => intro _ _ _ _ _ _ _ _; exact .litStr cell rb hs
  | proj cell ra _ ihe =>
    intro j nl h₁ h₂ r cs ext ev
    have cell₁ := ext.getElem?_eq cell
    rcases Obs.«KernelCheck::validate_expr_well_scoped».obs ev with
      ⟨_, _, _, _, ld12, _, _, _, _, _⟩ | ⟨_, _, ld12, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, ld12, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, ld12, _, _, _, _, _⟩ |
      ⟨_, ld12, _, _, _⟩ | ⟨_, _, x_e1, cs767, ld12, ev769, hc794⟩
    all_goals try exact (load_cell_ne cell₁ ld12 (by decide)).elim
    obtain ⟨-, hxs⟩ := load_cell cell₁ ld12; simp only [List.cons.injEq, and_true] at hxs
    obtain ⟨-, -, rfl⟩ := hxs
    exact .proj cell ra (ihe ext ev769)

private theorem TmROrd.closed_of_scope {κ : _root_.Address → KKey} {h : Heap F} {E : KExpr}
    {p : SourceValue F} (rep : TmROrd κ h E p) {h₁ h₂ : Heap F} {r : SourceValue F}
    {cs : List (Call F)} (ext : Heap.Extends h h₁)
    (ev : ObsFn W "KernelCheck::validate_expr_well_scoped" [p, .field 0, .field 0] h₁ r h₂ cs) :
    TmC κ h E p ∧ E.allLevelParamsDefined [] = true := by
  have ev' : ObsFn W "KernelCheck::validate_expr_well_scoped"
      [p, .field ((0 : Nat) : F), .field ((0 : Nat) : F)] h₁ r h₂ cs := by simpa using ev
  have hx : ∀ Γ, Decl.TmExact κ 0 Γ h 0 E p := fun Γ => rep.lower Γ ext ev'
  refine ⟨fun d Γ => (hx Γ).toTm.of_depth_zero d, ?_⟩
  have hl := Decl.validate_expr_well_scoped_spec (Γ := fun _ => .sort .zero) (nl := 0)
    (by decide) ((hx _).mono ext) ev'
  simpa using hl

/-! ## Section 6: Certificate statements & `certObs_of_validateRole` -/

private inductive EqUpToBindersOrd : Nat → KExpr → KExpr → Prop where
  | zero (T : KExpr) : EqUpToBindersOrd 0 T T
  | succ {n : Nat} (A : KExpr) {B B' : KExpr} (m m' : Ix.Kernel.BinderMeta) :
      EqUpToBindersOrd n B B' → EqUpToBindersOrd (n + 1) (.forallE A B m) (.forallE A B' m')

private def spineRigidOrd : Nat → KExpr → Bool
  | 0, e => pwRigidOrd e
  | n + 1, .forallE A B _ => pwRigidOrd A && spineRigidOrd n B
  | _ + 1, _ => false

private theorem eqUpTo_of_erasePw_ord (n : Nat) : ∀ (E T : KExpr), spineRigidOrd n E = true →
    T.erasePw = E.erasePw → EqUpToBindersOrd n T E := by
  induction n with
  | zero =>
    intro E T hs h; have e := eq_of_erasePw_rigid_ord E hs T h; subst e; exact .zero _
  | succ n ih =>
    intro E T hs h
    cases E with
    | forallE A B m =>
      simp only [spineRigidOrd, Bool.and_eq_true] at hs
      cases T with
      | forallE A' B' m' =>
        simp only [Ix.Kernel.Expr.erasePw] at h
        injection h with hA hB _
        have eA := eq_of_erasePw_rigid_ord A hs.1 A' hA; subst eA
        exact .succ _ _ _ (ih B B' hs.2 hB)
      | _ => simp only [Ix.Kernel.Expr.erasePw] at h; exact nomatch h
    | _ => simp [spineRigidOrd] at hs

private theorem EqUpToBindersOrd.instantiate1 {n : Nat} {T E : KExpr}
    (h : EqUpToBindersOrd n T E) :
    ∀ (v : KExpr) (j : Nat), EqUpToBindersOrd n (T.instantiate1 v j) (E.instantiate1 v j) := by
  induction h with
  | zero T => intro _ _; exact .zero _
  | succ A m m' _ ih => intro v j; exact .succ _ _ _ (ih v (j + 1))

private theorem openPisAtFvars_eqUpTo_ord (n : Nat) : ∀ {T E : KExpr}, EqUpToBindersOrd n T E →
    ∀ d, Ix.Kernel.openPisAtFvars n T d = Ix.Kernel.openPisAtFvars n E d := by
  induction n with
  | zero => intro T E h d; cases h; rfl
  | succ n ih =>
    intro T E h d
    cases h with
    | succ A m m' hB =>
      have ih' := ih (hB.instantiate1 (.fvar d A) 0) (d + 1)
      simp only [Ix.Kernel.openPisAtFvars, ih']

private theorem constsResolveBy_eqUpTo_ord (P : KKey → Bool) {n : Nat} {T E : KExpr}
    (h : EqUpToBindersOrd n T E) : T.constsResolveBy P = E.constsResolveBy P := by
  induction h with
  | zero _ => rfl
  | succ _ _ _ _ ih => simp only [Ix.Kernel.Expr.constsResolveBy, ih]

private theorem substConstAll_of_not_named_ord {n : KKey} {r : KExpr} :
    ∀ e : KExpr, e.constsResolveBy (fun k => k != n) = true → Expr.substConstAll n r e = e := by
  intro e
  induction e with
  | const k us =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, bne_iff_ne, ne_eq] at h
    simp [Expr.substConstAll, h]
  | app f a ihf iha =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, Bool.and_eq_true] at h
    simp only [Expr.substConstAll, ihf h.1, iha h.2]
  | lam ty b m iht ihb =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, Bool.and_eq_true] at h
    simp only [Expr.substConstAll, iht h.1, ihb h.2]
  | forallE ty b m iht ihb =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, Bool.and_eq_true] at h
    simp only [Expr.substConstAll, iht h.1, ihb h.2]
  | letE ty v b l iht ihv ihb =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, Bool.and_eq_true] at h
    simp only [Expr.substConstAll, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj s i e ih =>
    intro h; simp only [Ix.Kernel.Expr.constsResolveBy, Bool.and_eq_true] at h
    simp only [Expr.substConstAll, ih h.2]
  | bvar _ | fvar _ _ | sort _ | lit _ => intro _; rfl

private theorem substConstAll_instantiate1_fvar_ord {n : KKey} {r : KExpr}
    (hr : r.looseBVarsBounded 0 = true) (i : Nat) (T : KExpr) :
    ∀ (e : KExpr) (j : Nat),
      Expr.substConstAll n r (e.instantiate1 (.fvar i T) j) =
        (Expr.substConstAll n r e).instantiate1 (.fvar i T) j := by
  intro e
  induction e with
  | bvar k =>
    intro j
    simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll]
    split_ifs <;> rfl
  | const k us =>
    intro j
    show Expr.substConstAll n r (.const k us) =
      (Expr.substConstAll n r (.const k us)).instantiate1 (.fvar i T) j
    by_cases hc : k = n ∧ us = []
    · simp only [Expr.substConstAll]; rw [ite_eq_left hc]
      exact (Ix.Kernel.Expr.instantiate1_eq_self
        (Expr.looseBVarsBounded_mono (Nat.zero_le j) hr)).symm
    · simp only [Expr.substConstAll]; rw [ite_eq_right hc]; rfl
  | app f a ihf iha => intro j; simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll, ihf, iha]
  | lam ty b m iht ihb => intro j; simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll, iht, ihb]
  | forallE ty b m iht ihb => intro j; simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll, iht, ihb]
  | letE ty v b l iht ihv ihb => intro j; simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll, iht, ihv, ihb]
  | proj s k e ih => intro j; simp only [Ix.Kernel.Expr.instantiate1, Expr.substConstAll, ih]
  | fvar _ _ | sort _ | lit _ => intro _; rfl

private theorem openPisAtFvars_substConstAll_ord {c : KKey} {r : KExpr}
    (hr : r.looseBVarsBounded 0 = true) :
    ∀ (n : Nat) {E body : KExpr} {d : Nat} {fvs : List KExpr},
      Ix.Kernel.openPisAtFvars n E d = some (fvs, body) →
      (∀ i T, Expr.fvar i T ∈ fvs → Expr.substConstAll c r T = T) →
      Ix.Kernel.openPisAtFvars n (Expr.substConstAll c r E) d =
        some (fvs, Expr.substConstAll c r body) := by
  intro n
  induction n with
  | zero =>
    intro E body d fvs hop _
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨rfl, rfl⟩ := hop; rfl
  | succ n ih =>
    intro E body d fvs hop hfv
    obtain ⟨T, B, m, fvs', rfl, rfl, hop'⟩ := OpOpen.openPisAtFvars_succ_inv hop
    have hT : Expr.substConstAll c r T = T := hfv d T (List.Mem.head _)
    have ih' := ih hop' (fun i T' hm => hfv i T' (List.Mem.tail _ hm))
    rw [substConstAll_instantiate1_fvar_ord hr d T B 0] at ih'
    show Ix.Kernel.openPisAtFvars (n + 1)
      (.forallE (Expr.substConstAll c r T) (Expr.substConstAll c r B) m) d = _
    rw [hT]; simp only [Ix.Kernel.openPisAtFvars, ih']

private def fvScopedOrd : Nat → KExpr → Bool
  | d, .fvar idx ty => decide (idx < d) && fvScopedOrd idx ty
  | d, .app f a => fvScopedOrd d f && fvScopedOrd d a
  | d, .lam ty body _ => fvScopedOrd d ty && fvScopedOrd d body
  | d, .forallE ty body _ => fvScopedOrd d ty && fvScopedOrd d body
  | d, .letE ty val body _ => fvScopedOrd d ty && fvScopedOrd d val && fvScopedOrd d body
  | d, .proj _ _ e => fvScopedOrd d e
  | _, .bvar _ | _, .sort _ | _, .const _ _ | _, .lit _ => true

private theorem wscopedB_of_fvScoped_ord : ∀ (e : KExpr) (d : Nat), fvScopedOrd d e = true →
    e.wscopedB d = true := by
  intro e
  induction e with
  | fvar idx ty iht =>
    intro d h; simp only [fvScopedOrd, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Ix.Kernel.Expr.wscopedB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, iht idx h.2⟩
  | app f a ihf iha =>
    intro d h; simp only [fvScopedOrd, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.wscopedB, Bool.and_eq_true]; exact ⟨ihf d h.1, iha d h.2⟩
  | lam ty b m iht ihb =>
    intro d h; simp only [fvScopedOrd, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.wscopedB, Bool.and_eq_true]; exact ⟨iht d h.1, ihb d h.2⟩
  | forallE ty b m iht ihb =>
    intro d h; simp only [fvScopedOrd, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.wscopedB, Bool.and_eq_true]; exact ⟨iht d h.1, ihb d h.2⟩
  | letE ty v b l iht ihv ihb =>
    intro d h; simp only [fvScopedOrd, Bool.and_eq_true] at h
    simp only [Ix.Kernel.Expr.wscopedB, Bool.and_eq_true]; exact ⟨⟨iht d h.1.1, ihv d h.1.2⟩, ihb d h.2⟩
  | proj s i e ih =>
    intro d h; simp only [fvScopedOrd] at h; simp only [Ix.Kernel.Expr.wscopedB]; exact ih d h
  | bvar _ | sort _ | const _ _ | lit _ => intro _ _; simp [Ix.Kernel.Expr.wscopedB]

private def ctxOfOrd (st : List KExpr × KExpr) (j : Nat) : KExpr :=
  if j < 2 then OpOpen.natTy else st.1.getD (j - 2) OpOpen.natTy

/-- Constants permitted in well-founded certificate statements, all guaranteed stored by
`RoleOps.WfPrefix env (.role r)` + `Open.StoreInv env` (other than `.role r` itself). -/
def certPrefixOk (r : Role) (k : KKey) : Bool :=
  decide (k = .role r) ||
  decide (k = Ix.Kernel.natName) ||
  decide (k = Ix.Kernel.natZeroName) ||
  decide (k = Ix.Kernel.natSuccName) ||
  decide (k ∈ Ix.Kernel.natOpDeps (.role r)) ||
  decide (k = Ix.Kernel.eqName) ||
  decide (k = Ix.Kernel.boolName) ||
  decide (k = Ix.Kernel.boolTrueName) ||
  decide (k = Ix.Kernel.boolFalseName)

private def isAppOrd : KExpr → Bool
  | .app _ _ => true
  | _ => false

private def certOkOrd (r : Role) (st : List KExpr × KExpr) : Bool :=
  spineRigidOrd (2 + st.1.length) (certRaw st) &&
  decide (Ix.Kernel.openPisAtFvars (2 + st.1.length) (certRaw st) 0 =
    some ((List.range (2 + st.1.length)).map (fun j => .fvar j (ctxOfOrd st j)), st.2)) &&
  (certRaw st).constsResolveBy (certPrefixOk r) &&
  (List.range (2 + st.1.length)).all (fun j =>
    (ctxOfOrd st j).constsResolveBy (fun k => k != (Ix.Kernel.Key.role r : KKey)) &&
      fvScopedOrd j (ctxOfOrd st j)) &&
  OpOpen.binderFree st.2 && st.1.all OpOpen.binderFree &&
  (decide (st.1.length = 1) || decide (st.1.length = 2)) && isAppOrd st.2

set_option maxRecDepth 100000 in
private theorem certOk_all_ord : Role.all.all (fun r =>
    if (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames then
      (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).all (certOkOrd r)
    else true) = true := by
  decide +kernel

private theorem certOk_spec_ord {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    {st : List KExpr × KExpr}
    (hst : st ∈ Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)) :
    spineRigidOrd (2 + st.1.length) (certRaw st) = true ∧
    Ix.Kernel.openPisAtFvars (2 + st.1.length) (certRaw st) 0 =
      some ((List.range (2 + st.1.length)).map (fun j => .fvar j (ctxOfOrd st j)), st.2) ∧
    (certRaw st).constsResolveBy (certPrefixOk r) = true ∧
    (∀ j, j < 2 + st.1.length →
      (ctxOfOrd st j).constsResolveBy (fun k => k != (Ix.Kernel.Key.role r : KKey)) = true ∧
        fvScopedOrd j (ctxOfOrd st j) = true) ∧
    OpOpen.binderFree st.2 = true ∧ (∀ x ∈ st.1, OpOpen.binderFree x = true) ∧
    (st.1.length = 1 ∨ st.1.length = 2) ∧ isAppOrd st.2 = true := by
  have h1 := List.all_eq_true.mp certOk_all_ord r (Role.mem_all r)
  rw [ite_eq_left hmem] at h1
  have h2 := List.all_eq_true.mp h1 st hst
  simp only [certOkOrd, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true,
    List.mem_range] at h2
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, ho⟩, hn⟩, hc⟩, hb⟩, hbs⟩, hl⟩, ha⟩ := h2
  exact ⟨hs, ho, hn, fun j hj => (hc j hj), hb, hbs, hl, ha⟩

private theorem certPrefix_stored {env : Ix.Kernel.Env .anon} {r : Role}
    (hStore : Ix.Kernel.Open.StoreInv env)
    (hpre : RoleOps.WfPrefix env (.role r))
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    {k : KKey} (hk : certPrefixOk r k = true) (hne : k ≠ .role r) :
    ∃ ci, env.find? k = some ci := by
  simp only [certPrefixOk, Bool.or_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hN, hZ, hS⟩ := natLitSupported_find_nat hpre.op.natLit
  obtain ⟨⟨ciT, hciT, -⟩, ⟨ciF, hciF, -⟩⟩ := hpre.op.boolCtors (Or.inr (Or.inr hmem))
  rcases hk with (((((((heq | rfl) | rfl) | rfl) | hdep) | rfl) | rfl) | rfl) | rfl
  · exact absurd heq hne
  · exact hN
  · exact hZ
  · exact hS
  · exact natOpStoredOk_find (hpre.op.deps k hdep hne)
  · exact ⟨_, hpre.eq⟩
  · exact Option.isSome_iff_exists.mp (RoleOps.boolStored_of_ctorsTyped hStore hpre.boolCtorsTyped)
  · exact ⟨ciT, hciT⟩
  · exact ⟨ciF, hciF⟩

private theorem open_foralls_full_ord {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (n : Nat) {d m : Nat} {E body : KExpr} {fvs : List KExpr} {e acc r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      Ix.Kernel.openPisAtFvars n E d = some (fvs, body) →
      fvs = (List.range n).map (fun j => .fvar (d + j) (Γ (d + j))) →
      (∀ T B m, body ≠ .forallE T B m) →
      OpOpen.ForallSpine h n e → Tm κ d Γ h 0 E e → TypesRep κ Γ h d acc →
      RepList kexprListEnum (fun _ (_ : Unit) _ => True) h (List.replicate m ()) acc →
      ObsFn W "KernelRoles::open_foralls" [e, acc] h r h' cs →
      ∃ bodyp typesp, r = .tuple [bodyp, typesp] ∧ Tm κ (d + n) Γ h' 0 body bodyp ∧
        TypesRep κ Γ h' (d + n) typesp ∧
        RepList kexprListEnum (fun _ (_ : Unit) _ => True) h' (List.replicate (m + n) ()) typesp ∧
        Heap.Extends h h' := by
  intro n
  induction n with
  | zero =>
    intro d m E body fvs e acc r h h' cs hop hfvs hnf sp hE hacc hlist ev
    simp only [Ix.Kernel.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨-, rfl⟩ := hop
    match Obs.«KernelRoles::open_foralls».obs ev with
    | .Forall (ld12 := ld) .. =>
      obtain ⟨T, B, ℓ, hEq, -⟩ := hE.forallE_of_load ld
      exact (hnf _ _ _ hEq).elim
    | .other (he89 := hr) (he104 := hh) .. =>
      subst hr hh; exact ⟨e, acc, rfl, hE, hacc, hlist, Heap.Extends.refl _⟩
  | succ n ih =>
    intro d m E body fvs e acc r h h' cs hop hfvs hnf sp hE hacc hlist ev
    obtain ⟨T, B, m', fvs', rfl, rfl, hop'⟩ := OpOpen.openPisAtFvars_succ_inv hop
    rw [List.range_succ_eq_map, List.map_cons, List.map_map] at hfvs
    injection hfvs with hhd hrest; injection hhd with _ hT
    have hT' : Γ d = T := hT.symm
    have hfvs' : fvs' = (List.range n).map (fun j => .fvar (d + 1 + j) (Γ (d + 1 + j))) := by
      rw [hrest]; apply List.map_congr_left; intro j _
      have e' : d + (j + 1) = d + 1 + j := by omega
      simp only [Function.comp_apply, Nat.succ_eq_add_one, e']
    cases sp with
    | succ ld rest =>
      match Obs.«KernelRoles::open_foralls».obs ev with
      | .Forall (x_t := xt) (m52 := m52) (ld12 := l2) (hm60 := hm) (ev41 := er) .. =>
        have hcell := l2.symm.trans ld
        injection hcell with hcell; injection hcell with _ _ hxs
        injection hxs with ht hxs; injection hxs with hb; subst ht hb
        have ext : Heap.Extends h m52 := by rw [hm]; exact Heap.Extends.snoc _ _
        obtain ⟨T₀, B₀, ℓ, hEq, htT, hbB, -⟩ := hE.forallE_of_load ld
        injection hEq with e1 e2 e3; subst e1 e2
        have rt : Tm κ d Γ (h ++ [.construct kexprListEnum "Cons" [xt, acc]]) 0 (Γ d) xt := by
          rw [hT']; exact htT.mono (Heap.Extends.snoc _ _)
        have hacc' : TypesRep κ Γ m52 (d + 1) (.ptr (.enum kexprListEnum) h.length) := by
          rw [hm]; exact .cons (by simp) rt (hacc.mono (Heap.Extends.snoc _ _))
        have hlist' : RepList kexprListEnum (fun _ (_ : Unit) _ => True) m52
            (List.replicate (m + 1) ()) (.ptr (.enum kexprListEnum) h.length) := by
          rw [hm]
          have hc : (h ++ [Value.construct kexprListEnum "Cons" [xt, acc]])[h.length]? =
              some (.construct kexprListEnum "Cons" [xt, acc]) := by simp
          exact .cons hc trivial
            (repList_heapMono₂ _ (fun _ _ _ _ _ _ => trivial) (Heap.Extends.snoc _ _) hlist)
        have hbody := (hbB.open (d := d) (Γ' := Γ) hT' (fun _ _ => rfl) 0 rfl).mono ext
        obtain ⟨bodyp, typesp, hr, hb, ht, hl, hx⟩ :=
          ih hop' hfvs' hnf (rest.mono ext) hbody hacc' hlist' er
        have e' : d + 1 + n = d + (n + 1) := by omega
        have e'' : m + 1 + n = m + (n + 1) := by omega
        rw [e'] at hb ht; rw [e''] at hl
        exact ⟨bodyp, typesp, hr, hb, ht, hl, ext.trans hx⟩
      | .other (ld12 := l2) (hne81 := n4) .. =>
        have hcell := l2.symm.trans ld; injection hcell with hcell
        exact (n4 _ rfl hcell).elim

private theorem opCertificate_full_ord {t : Ix.Kernel.RoleTable} {r : Role} {k : Nat}
    {st : List KExpr × KExpr}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    (hget : (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey))[k]? = some st)
    (htwf : t.wf = true) {x_tbl res : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (htbl : TableRep t h x_tbl)
    (ev : ObsFn W "KernelRoleSpec::op_certificate"
      [x_tbl, .field (roleNum r), .field ((k : Nat) : F)] h res h' cs) :
    Heap.Extends h h' ∧ ∃ T, Decl.TmCExact (Core.keyOf t) h' T res ∧
      T.erasePw = (certRaw st).erasePw ∧ OpOpen.ForallSpine h' (2 + st.1.length) res ∧
      LetProjFree h' res := by
  have hr : (if (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames then
      allIdx (fun k st => decide (k < 64) &&
          armReadsAs (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_certificate.body)
            (64 * r.idx + k) (certRaw st) (2 + st.1.length)) 0
        (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey))
      else true) = true := List.all_eq_true.mp certArmsRead_true r (Role.mem_all r)
  rw [ite_eq_left hmem] at hr
  have hk := allIdx_get hr hget
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hk
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.op_certificate.lookup
    op_certificate_noControl ev
  have hp : (IxVM_A.KernelRoleSpec.op_certificate.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["tbl", "r", "k"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_certificate.body =
      .matchValue (.binary .add (.binary .mul (.literal 64) (.var "r")) (.var "k"))
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_certificate.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨x1, ⟨T, hT, her⟩, hsp, hplain⟩ := keyed_renders htwf hk.1 hk.2 htbl d0
  exact ⟨x1, T, hT, her, hsp, hplain⟩

private theorem certStmt_open_ord {t : Ix.Kernel.RoleTable} (htwf : t.wf = true) {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    {k : Nat} {st : List KExpr × KExpr}
    (hget : (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey))[k]? = some st)
    {Ec : Ixon.Env} {env : Ix.Kernel.Env .anon} {lim : Nat} {val : KExpr}
    {x_tbl x_a x_val : SourceValue F} {b : Bytes.Address} {h₀ : Heap F}
    (htbl : TableRep t h₀ x_tbl) (hb : Bytes.RepAddressRef addrTy h₀ b x_a)
    (hkb : Core.keyOf t (ixAddr b) = .role r) (hv : TmC (Core.keyOf t) h₀ val x_val)
    (hvcells : ∀ h₂, Heap.Extends h₀ h₂ → ∀ x, AddrIn h₂ x_val x →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    (hnamed : ∀ x : Bytes.Address, certPrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    {v1044 v1030 x_eqn x_types v1123 : SourceValue F}
    {h m1048 m1033 m1098 m1017 m1124 : Heap F} {cs1 cs2 cs3 cs4 : List (Call F)}
    (ext0 : Heap.Extends h₀ h)
    (ev1058 : ObsFn W "KernelRoleSpec::op_certificate"
      [x_tbl, .field (roleNum r), .field ((k : Nat) : F)] h v1044 m1048 cs1)
    (ev1043 : ObsFn W "KernelSubst::subst_const" [v1044, x_a, x_val] m1048 v1030 m1033 cs2)
    (hm1106 : m1098 = m1033 ++
      [.construct Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
    (ev1029 : ObsFn W "KernelRoles::open_foralls"
      [v1030, .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m1033.length]
      m1098 (.tuple [x_eqn, x_types]) m1017 cs3)
    (ev1136 : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [x_types] m1017 v1123
      m1124 cs4) :
    Heap.Extends h m1124 ∧ v1123 = .field ((2 + st.1.length : Nat) : F) ∧
    ∃ Γ : Nat → KExpr,
      TypesRep (Ctx.stored ⟨Ec, env, t, some lim⟩).κ Γ m1124 (2 + st.1.length) x_types ∧
      GhostScoped Γ (2 + st.1.length) ∧
      Tm (Ctx.stored ⟨Ec, env, t, some lim⟩).κ (2 + st.1.length) Γ m1124 0
        (Expr.substConst0 (.role r) val st.2) x_eqn ∧
      Γ 0 = OpOpen.natTy ∧ Γ 1 = OpOpen.natTy ∧
      (∀ i (hi : i < (st.1.map (Expr.substConst0 (.role r) val)).length),
        Γ (2 + i) = (st.1.map (Expr.substConst0 (.role r) val))[i]) ∧
      ((st.1.map (Expr.substConst0 (.role r) val)).length = 1 ∨
        (st.1.map (Expr.substConst0 (.role r) val)).length = 2) := by
  have hst : st ∈ Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey) :=
    List.mem_of_getElem? hget
  obtain ⟨hsr, hop, hnm, hctx, hbf2, hbf1, hlen, happ⟩ := certOk_spec_ord hmem hst
  let cx : Ctx := ⟨Ec, env, t, some lim⟩
  have hinj : ∀ b', Core.keyOf t (ixAddr b') = Core.keyOf t (ixAddr b) → b' = b :=
    fun b' hk => Decl.ixAddr_injective (Core.keyOf_inj htwf hk)
  obtain ⟨ext1, T, hT, her, hsp, hpl⟩ := opCertificate_full_ord hmem hget htwf (htbl.mono ext0) ev1058
  have hEq := eqUpTo_of_erasePw_ord (2 + st.1.length) (certRaw st) T hsr her
  have hTn : T.constsResolveBy (certPrefixOk r) = true := by
    rw [constsResolveBy_eqUpTo_ord _ hEq]; exact hnm
  have ext2 := ev1043.heap_extends
  have hb1 := Bytes.repAddressRef_heapMono₂ addrTy (ext0.trans ext1) hb
  have hv1 := hv.mono (ext0.trans ext1)
  have hS : TmC (Core.keyOf t) m1033 (Expr.substConstAll (.role r) val T) v1030 := by
    intro d Γ'
    have := (OpOpen.subst_const_spec hinj hb1 hv1 ((hT d Γ').toTm) ev1043).1
    rwa [hkb] at this
  have stored : ∀ x, AddrIn m1033 v1030 x → ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
    intro x hin
    rcases subst_const_cells_ord (Core.keyOf t) 0 (fun _ => .sort .zero) x_a x_val b val hinj _ _ _
        _ _ _ ev1043 rfl v1044 0 T rfl ((hT 0 _).toTm) hb1 hv1 m1033 (Heap.Extends.refl _) x hin with
      h1 | ⟨h1, hne⟩ | h1
    · exact hvcells m1033 (ext0.trans (ext1.trans ext2)) x h1
    · exact hnamed x (LetProjFree.addrIn_named (((hT 0 (fun _ => .sort .zero)).toTm).mono ext2)
        (hpl.mono ext2) x h1 _ hTn) hne
    · exact (LetProjFree.not_projIn h1 (hpl.mono ext2)).elim
  have hSs : TmC cx.stored.κ m1033 (Expr.substConstAll (.role r) val T) v1030 :=
    hS.rekey
      (fun x hin => let ⟨ci, hci⟩ := stored x hin; Ctx.stored_key_of_find (c := cx) hci)
      (fun x hp _ => let ⟨ci, hci⟩ := stored x hp.addrIn;
        Ctx.stored_projPermitted_of_find (c := cx) hci)
  have hvc : val.looseBVarsBounded 0 = true := Tm.looseBVarsBounded (hv 0 (fun _ => .sort .zero))
  have hfvs0 : ∀ i T', Expr.fvar i T' ∈
      (List.range (2 + st.1.length)).map (fun j => Expr.fvar j (ctxOfOrd st j)) →
      Expr.substConstAll (.role r) val T' = T' := by
    intro i T' hm
    obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp hm
    injection hjeq with _ e2; subst e2
    exact substConstAll_of_not_named_ord _ (hctx j (List.mem_range.mp hj)).1
  have hopS := openPisAtFvars_substConstAll_ord hvc (2 + st.1.length)
    ((openPisAtFvars_eqUpTo_ord _ hEq 0).trans hop) hfvs0
  have ext3 : Heap.Extends m1033 m1098 := by rw [hm1106]; exact Heap.Extends.snoc _ _
  have hacc : TypesRep cx.stored.κ (ctxOfOrd st) m1098 0
      (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m1033.length) := by
    rw [hm1106]; exact Decl.typesRep_alloc_nil cx.stored.κ (ctxOfOrd st) m1033
  have hlist0 : RepList kexprListEnum (fun _ (_ : Unit) _ => True) m1098 (List.replicate 0 ())
      (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m1033.length) := by
    rw [hm1106]; exact .nil (by simp)
  have hnf : ∀ T₁ B₁ m₁, Expr.substConstAll (.role r) val st.2 ≠ .forallE T₁ B₁ m₁ := by
    intro T₁ B₁ m₁ he
    obtain ⟨f, a, hs2⟩ : ∃ f a, st.2 = .app f a := by
      cases hs : st.2 <;> simp [isAppOrd, hs] at happ ⊢
    rw [hs2] at he; simp [Expr.substConstAll] at he
  obtain ⟨bodyp, typesp, htup, hbody, htypes, hlist, ext4⟩ :=
    open_foralls_full_ord (κ := cx.stored.κ) (Γ := ctxOfOrd st) (2 + st.1.length) (d := 0) (m := 0)
      hopS (by simp) hnf ((OpOpen.subst_const_forallSpine _ hsp ev1043).mono ext3)
      ((hSs 0 (ctxOfOrd st)).mono ext3) hacc hlist0 ev1029
  have htup' : [x_eqn, x_types] = [bodyp, typesp] := Value.tuple.inj htup
  simp only [List.cons.injEq, and_true] at htup'
  obtain ⟨rfl, rfl⟩ := htup'
  have ev' : ObsFn W (Instance.mk "Lists::length" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
      [x_types] m1017 v1123 m1124 cs4 := by
    rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev1136
  have hl' : RepList (Instance.mk "Lists::Node" [.ptr (.named "KernelTypes::KExprNode" [])]).symbol
      (fun _ (_ : Unit) _ => True) m1017 (List.replicate (0 + (2 + st.1.length)) ()) x_types := by
    rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hlist
  obtain ⟨hv1123, hm1124⟩ := Lib.Lists.length_spec ev' hl'
  simp only [List.length_replicate, Nat.zero_add] at hv1123
  subst hm1124
  rw [Nat.zero_add] at hbody htypes
  refine ⟨ext1.trans (ext2.trans (ext3.trans ext4)), hv1123, ctxOfOrd st, htypes,
    fun j hj => wscopedB_of_fvScoped_ord _ _ (hctx j hj).2, ?_, by simp [ctxOfOrd], by simp [ctxOfOrd],
    ?_, by simpa using hlen⟩
  · rw [OpOpen.substConstAll_eq_substConst0 _ _ st.2 hbf2] at hbody; exact hbody
  · intro i hi
    simp only [List.length_map] at hi; simp only [List.getElem_map]
    have hb1' := hbf1 _ (List.getElem_mem hi)
    rw [← OpOpen.substConstAll_eq_substConst0 _ _ _ hb1']
    have hc := (hctx (2 + i) (by omega)).1
    have e : ctxOfOrd st (2 + i) = st.1[i] := by
      unfold ctxOfOrd
      rw [ite_eq_right (show ¬ (2 + i < 2) by omega), show 2 + i - 2 = i by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rfl
    rw [e] at hc ⊢
    exact (substConstAll_of_not_named_ord _ hc).symm

private theorem walk_covered_mk_ord {t : Ix.Kernel.RoleTable} {n : Nat}
    {x_rc x_a r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (hrc : RCRep t (some n) h x_rc)
    (ev : ObsFn W "KernelRoles::walk_covered" [x_rc, x_a] h r h' calls) :
    r = .field 0 ∧ h' = h := by
  obtain ⟨tbl, ax, node, hl, hnode, _⟩ := hrc
  rcases hnode with ⟨n', _, _, rfl⟩ | ⟨hnone, _⟩
  · match Obs.«KernelRoles::walk_covered».obs ev with
    | .Mk (he38 := hr) (he39 := hh) .. => exact ⟨hr, hh⟩
    | .Assumed_n0 (ld12 := ld12) .. | .Assumed_other (ld12 := ld12) ..
    | .MkEval (ld12 := ld12) .. | .AssumedEval_n0 (ld12 := ld12) ..
    | .AssumedEval_other (ld12 := ld12) .. => rw [hl] at ld12; simp at ld12
  · cases hnone

private theorem except_guard_ord {x y y' v : SourceValue F} {p : Prop} [Decidable p]
    (hy : y = .field (if p then 1 else 0))
    (op1 : evalBinOp .sub (.field 1) y = .ok y')
    (op2 : evalBinOp .mul x y' = .ok v)
    (hx : x = .field 1) (hp : ¬ p) : v = .field 1 := by
  subst hy hx; simp only [hp, ↓reduceIte] at op1
  simp only [evalBinOp, Except.ok.injEq] at op1; subst op1
  simp only [evalBinOp, Except.ok.injEq] at op2; rw [← op2]; simp

private theorem walk_refs_except_notBlock_ord {t : Ix.Kernel.RoleTable} {n : Nat} {a : _root_.Address}
    {idxs : List Nat} :
    ∀ (refs : List _root_.Address) {i : Nat} {x_rc x_refs x_used x_a r : SourceValue F}
      {h h' : Heap F} {calls : List (Call F)},
      i + refs.length < 8589934592 →
      RCRep t (some n) h x_rc →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
      Claim.RepSortedIdxFrom h idxs i x_used →
      BaseSeams.addr h x_a a →
      ObsFn W "KernelRoles::walk_refs_except" [x_rc, x_refs, x_used, .field (i : F), x_a]
        h r h' calls →
      Heap.Extends h h' ∧
      ∀ j : Nat, (hj : j < refs.length) → i + j ∈ idxs → refs[j] ≠ a →
        Claim.NotBlockIn calls refs[j]
  | [], _, _, _, _, _, _, h, _, _, _, _, _, _, _, ev => by
    cases Obs.«KernelRoles::walk_refs_except».obs ev with
    | Nil _ _ he23 _ => subst he23; exact ⟨Heap.Extends.refl _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | Cons _ _ _ _ _ _ _ _ _ _ _ ld12 _ _ _ _ _ =>
      obtain ⟨_, _, hbad, -⟩ := Lib.rep_cons_of_load ‹_› ld12; cases hbad
  | b :: rest, i, x_rc, x_refs, x_used, x_a, r, h, h', calls, hbound, hrc, hrefs, hidxs, ha, ev => by
    cases Obs.«KernelRoles::walk_refs_except».obs ev with
    | Nil ld12 _ _ _ => cases Lib.rep_nil_of_load hrefs ld12
    | Cons x_b x_rest m_pop cs_pop x_hit x_next_used v264 m265 cs267 cs276 v282
        ld12 ev_pop sg272 op318 ev278 hc327 =>
      obtain ⟨b', rest', heq, hb_rep, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
      injection heq with hb hrs; subst hb hrs
      have hi : i < 72057594037927936 := by simp at hbound; omega
      obtain ⟨rfl, hiff, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi hidxs ev_pop
      obtain ⟨b₀, hb₀, hbix⟩ := id hb_rep
      obtain ⟨a₀, ha₀, haix⟩ := id ha
      have hseg : Heap.Extends h m265 ∧ (i ∈ idxs → b ≠ a → Claim.NotBlockIn cs267 b) := by
        cases sg272 with
        | n1_n0 m43 y52 y82 cs92 v115 m116 cs126 m146 cs157 v180 m181 cs191
            cs205 v208 m211 cs219 ev94 _ _ ev128 ev159 ev193 ev221 ev207 hc245 =>
          obtain ⟨_, hh43⟩ := Lib.address_eq_spec ev94 hb₀ ha₀
          have hh43' : h = m43 := hh43.symm; subst hh43'
          have e1 : Heap.Extends h m146 := ev128.heap_extends.trans ev159.heap_extends
          obtain ⟨e2, hnb⟩ := Claim.assert_not_block_ref_notBlock (BaseSeams.addr_mono e1 hb_rep) ev193
          exact ⟨e1.trans (e2.trans (ev221.heap_extends.trans ev207.heap_extends)),
            fun _ _ => hnb.mono (fun cl hm => by rw [hc245]; simp [hm])⟩
        | n1_other m43 y52 y82 cs92 v115 m116 cs126 v145 m146 cs157
            ev94 _ _ ev128 ev159 hne246 _ _ _ =>
          obtain ⟨_, hh43⟩ := Lib.address_eq_spec ev94 hb₀ ha₀
          have hh43' : h = m43 := hh43.symm; subst hh43'
          obtain ⟨hv, _⟩ := walk_covered_mk_ord (hrc.mono ev128.heap_extends) ev159
          exact absurd hv hne246
        | other v42 m43 y52 y82 cs92 ev94 op88 op58 hne255 _ he262 _ =>
          obtain ⟨hy, hh43⟩ := Lib.address_eq_spec ev94 hb₀ ha₀
          have hh43' : h = m43 := hh43.symm; subst hh43'
          refine ⟨by rw [he262], fun hin hne => ?_⟩
          exfalso
          have hba : ¬ b₀ = a₀ := fun e => hne (by rw [← hbix, ← haix, e])
          exact hne255 (except_guard_ord hy op88 op58 (hiff.mpr hin) hba)
      obtain ⟨ext1, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at op318; subst op318
      have hv_inc : ((i : F) + 1) = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [hv_inc] at ev278
      have hbound' : (i + 1) + rest.length < 8589934592 := by simp at hbound; omega
      obtain ⟨ext2, htail⟩ :=
        walk_refs_except_notBlock_ord rest hbound' (hrc.mono ext1)
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
          (hidxs_next.mono ext1) (BaseSeams.addr_mono ext1 ha) ev278
      have hsub1 : ∀ cl ∈ cs267, cl ∈ calls := fun cl hm => by rw [hc327]; simp [hm]
      have hsub2 : ∀ cl ∈ cs276, cl ∈ calls := fun cl hm => by rw [hc327]; simp [hm]
      refine ⟨ext1.trans ext2, fun j hj hij hne => ?_⟩
      cases j with
      | zero => simpa using (hhead (by simpa using hij) (by simpa using hne)).mono hsub1
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        simpa using (htail j' hj' (by rw [show i + 1 + j' = i + (j' + 1) by omega]; exact hij)
          (by simpa using hne)).mono hsub2

private theorem claimInfo_defn_ord {h : Heap F} {info : Ixon.ConstantInfo} {dv : SourceValue F}
    (hinfo : Claim.RepConstantInfo h info (.construct "Ixon::ConstantInfo" "Defn" [dv])) :
    ∃ d : Ixon.Definition, info = .defn d := by
  cases info with
  | defn d => exact ⟨d, rfl⟩
  | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ | muts _ =>
    obtain ⟨_, hmk, _⟩ := hinfo; simp at hmk

private theorem refs_size_lt_bound_ord {rawBytes : ByteArray} {c : Ixon.Constant}
    (hsz : rawBytes.size < 4294967296)
    (hdeExact : Ixon.deConstantExact rawBytes = .ok c) :
    c.refs.size < 8589934592 := by
  have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hdeExact
  have hrefs : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
  omega

/-- Certificate reference storage premise at a specific certificate theorem `thm`. -/
def OrdCertRefsStoredAt (calls : List (Call F)) (t : Ix.Kernel.RoleTable)
    (env : Ix.Kernel.Env .anon) (b : Bytes.Address) (thm : _root_.Address) : Prop :=
  ∀ (rawBytes : ByteArray) (c : Ixon.Constant), Hashed calls rawBytes →
    rawBytes.size < 4294967296 → Address.blake3Pure rawBytes = thm →
    Ixon.deConstantExact rawBytes = .ok c →
    ∀ i ∈ usedRefIdxs c, ∀ x : Bytes.Address,
      c.refs.toList[i]? = some (ixAddr x) → x ≠ b → Claim.NotBlockIn calls (ixAddr x) →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci

private theorem certObs_of_seg_ord {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    (hp1 : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (roleNum r) = some 1)
    {calls : List (Call F)} {E₀ : Ixon.Env} (hS : LoadedReads.RunStore calls E₀)
    {Ec : Ixon.Env} {env : Ix.Kernel.Env .anon} {lim : Nat} {val : KExpr}
    {x_rc x_tbl x_a x_val : SourceValue F} {b : Bytes.Address} {h₀ : Heap F}
    (hrc : RCRep t (some lim) h₀ x_rc) (htbl : TableRep t h₀ x_tbl)
    (hb : Bytes.RepAddressRef addrTy h₀ b x_a) (hkb : Core.keyOf t (ixAddr b) = .role r)
    (hv : Decl.TmCExact (Core.keyOf t) h₀ val x_val)
    (hvcells : ∀ h₂, Heap.Extends h₀ h₂ → ∀ x, AddrIn h₂ x_val x →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    (hnamed : ∀ x : Bytes.Address, certPrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    {ev0 : Ix.Kernel.Evidence _root_.Address}
    (hcert : ∀ thm : _root_.Address, ev0 = .proof thm → OrdCertRefsStoredAt calls t env b thm)
    {e rest x_ev : SourceValue F} {k : Nat} {h : Heap F} {res : SourceValue F} {h' : Heap F}
    {cs : List (Call F)} (ext0 : Heap.Extends h₀ h) (he : EvRep h ev0 e)
    (sg : Obs.«KernelRoles::validate_op_equations».Seg1 e rest x_rc x_tbl (.field (roleNum r))
      x_a x_val x_ev (.field ((k : Nat) : F)) h res h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) (hgood : Good ⟨Ec, env, t, none⟩ cs) :
    ∀ st, (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey))[k]? = some st →
      ∃ P : KExpr, P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧
        Decl.noLetExpr P = true ∧ P.allLevelParamsDefined [] = true ∧
        OpRefine.CertObs Ec t lim env (.role r) val st P := by
  intro st hget
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  let cx : Ctx := ⟨Ec, env, t, some lim⟩
  have hinj : ∀ b', Core.keyOf t (ixAddr b') = Core.keyOf t (ixAddr b) → b' = b :=
    fun b' hk => Decl.ixAddr_injective (Core.keyOf_inj htwf hk)
  match sg with
  | .n0_Defeq (ev56 := ev56) .. =>
    exact (zero_ne_one (Value.field.inj (op_evidence_is_proof_val_ord hp1 ev56).1)).elim
  | .n0_Proof (ev56 := ev56) .. =>
    exact (zero_ne_one (Value.field.inj (op_evidence_is_proof_val_ord hp1 ev56).1)).elim
  | .other_Defeq (heq431 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
  | .other_Proof_Defn_other (heq1257 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
  | .other_Proof_other (heq1904 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
  | .other_Proof_Defn_Theorem (x_thm := xthm) (w496 := w496) (x_nlvls := xnl) (w646 := w646)
      (x_pval := xpval) (m615 := m615) (v689 := v689) (m690 := m690) (v808 := v808)
      (m831 := m831) (v876 := v876) (m877 := m877) (x_eqn := xeqn)
      (x_types := xtypes) (v1123 := v1123) (m1124 := m1124) (v1152 := v1152) (m1163 := m1163)
      (v1175 := v1175) (cs629 := cs629) (cs460 := cs460) (cs887 := cs887) (cs1148 := cs1148)
      (ev56 := ev56) (hv442 := hv442) (ev462 := ev462) (ev631 := ev631) (ld625 := ld625)
      (ev702 := ev702) (ev740 := ev740) (ev821 := ev821) (ev843 := ev843) (ev889 := ev889)
      (ev960 := ev960) (ev980 := ev980) (ev934 := ev934) (ev1058 := ev1058)
      (ev1043 := ev1043) (hm1106 := hm1106) (ev1029 := ev1029) (ev1136 := ev1136)
      (ev1194 := ev1194) (ev1173 := ev1173) (ev1150 := ev1150) (hc1225 := hc) .. =>
    obtain ⟨-, hm43⟩ := op_evidence_is_proof_val_ord hp1 ev56
    have hm43' := hm43.symm; subst hm43'
    obtain ⟨thmB, hev0, hthB⟩ : ∃ thm : Bytes.Address, ev0 = .proof (ixAddr thm) ∧
        Bytes.RepAddressRef addrTy h thm xthm := by
      rcases he with ⟨_, hvd⟩ | ⟨a', p, hprf, hvp, hap⟩
      · rw [hv442] at hvd; injection hvd with _ hc' _; exact absurd hc' (by decide)
      · rw [hv442] at hvp; injection hvp with _ _ hps; injection hps with hps; subst hps
        exact ⟨a', hprf, hap⟩
    have e462 := ev462.heap_extends; have e631 := ev631.heap_extends
    have e702 := ev702.heap_extends; have e740 := ev740.heap_extends
    have e821 := ev821.heap_extends; have e843 := ev843.heap_extends
    have e889 := ev889.heap_extends; have e960 := ev960.heap_extends
    have e980 := ev980.heap_extends; have e934 := ev934.heap_extends
    have hsub460 : ∀ cl ∈ cs460, cl ∈ calls := fun cl hm => hsub cl (by rw [hc]; simp [hm])
    have hsub629 : ∀ cl ∈ cs629, cl ∈ calls := fun cl hm => hsub cl (by rw [hc]; simp [hm])
    have hsub887 : ∀ cl ∈ cs887, cl ∈ calls := fun cl hm => hsub cl (by rw [hc]; simp [hm])
    obtain ⟨-, rawBytes', c', hsz', hh', hbl', -, hdeE', hrep', -⟩ :=
      Claim.load_verified_constant_de ⟨thmB, hthB, rfl⟩ ev462
    have hrep0 := hrep'
    obtain ⟨infoVal, _, refsVal, _, _, hv_c, hinfo, _, hr_list, _, _⟩ := hrep'
    injection hv_c with _ _ hargs_c; simp only [List.cons.injEq] at hargs_c
    rw [← hargs_c.1] at hinfo; rw [← hargs_c.2.2.1] at hr_list
    obtain ⟨d, hinfo'⟩ := claimInfo_defn_ord hinfo
    obtain ⟨rawBytes, c, hh, haddr, hex, hres⟩ :=
      Ingress.get_ci_trace_spec (Bytes.repAddressRef_heapMono₂ addrTy e462 hthB) ev631
    have hraw : rawBytes = rawBytes' := hS.hashed_inj (Claim.hashed_mono hsub629 hh)
      (Claim.hashed_mono hsub460 hh') (haddr.trans hbl'.symm)
    subst hraw
    have hcc : c = c' := Except.ok.inj (hex.symm.trans hdeE')
    subst hcc
    unfold Ingress.GetCITraceResult at hres; rw [hinfo'] at hres
    obtain ⟨blobs, tree, v, hhp, built, hld, htr⟩ := hres
    obtain ⟨hnlvls, tyPtr, valPtr, hint, planT, planV, hvv, rty, rval, hpT, hpV, hlT, hlV⟩ := htr
    subst hvv
    have hshape : Ingress.defnValShape d tyPtr valPtr hint =
        .construct "KernelTypes::KConstantInfo" "Thm" [xnl, w646, xpval] :=
      Except.ok.inj (hld.symm.trans ld625)
    have hkind : d.kind = .thm := by
      cases hk : d.kind with
      | thm => rfl
      | defn => simp [Ingress.defnValShape, hk, Core.kciEnum] at hshape
      | opaq => simp [Ingress.defnValShape, hk, Core.kciEnum] at hshape
    have hxp : valPtr = xpval := by
      simp only [Ingress.defnValShape, hkind] at hshape
      injection hshape with _ _ hargs; simp only [List.cons.injEq, and_true] at hargs
      exact hargs.2.2
    have hrecur : Ingress.defnRecurAddrs d (ixAddr thmB) = [] := by
      simp [Ingress.defnRecurAddrs, Ingress.defnIsUnsafeCI, hkind]
    rw [hrecur, hxp] at rval
    obtain ⟨X, hX⟩ := rawConv_tmR_ord (κ := Core.keyOf t) rval
    have ext615 := ext0.trans (e462.trans e631)
    have hvR : TmROrd (Core.keyOf t) _ val x_val :=
      tmExact_toTmR_ord ((hv 0 (fun _ => .sort .zero)).mono ext615)
    have hvc : val.looseBVarsBounded 0 = true :=
      Tm.looseBVarsBounded ((hv 0 (fun _ => .sort .zero)).toTm)
    obtain ⟨hPR, -, hcells⟩ :=
      subst_const_raw_ord hinj hvc (Bytes.repAddressRef_heapMono₂ addrTy ext615 hb) hvR hX ev702
    rw [hkb] at hPR
    obtain ⟨hPC, hPlv⟩ := hPR.closed_of_scope (Heap.Extends.refl _) ev740
    have hrefs : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem _
        c.refs.toList w496 :=
      repList_heapMono₂ _ Claim.repAddrElem_heapMono₂
        (e631.trans (e702.trans (e740.trans (e821.trans e843)))) hr_list
    obtain ⟨-, hidxs⟩ := Claim.const_idxs_of_spec
      (hrep0.mono (e631.trans (e702.trans e740))) ev821
    have hbound : 0 + c.refs.toList.length < 8589934592 := by
      rw [Nat.zero_add, Array.length_toList]; exact refs_size_lt_bound_ord hsz' hdeE'
    have ev889' : ObsFn W "KernelRoles::walk_refs_except"
        [x_rc, w496, v808, .field ((0 : Nat) : F), x_a] m831 v876 m877 cs887 := by simpa using ev889
    have ext831 :=
      ext0.trans (e462.trans (e631.trans (e702.trans (e740.trans (e821.trans e843)))))
    obtain ⟨-, hwalk⟩ := walk_refs_except_notBlock_ord c.refs.toList hbound (hrc.mono ext831)
      hrefs (hidxs.mono e843)
      ⟨b, Bytes.repAddressRef_heapMono₂ addrTy ext831 hb, rfl⟩ ev889'
    have hused : ∀ i, i ∈ usedRefIdxs c → ∀ x : Bytes.Address,
        c.refs.toList[i]? = some (ixAddr x) → x ≠ b →
        ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
      intro i hu x hx hne
      have hlt : i < c.refs.toList.length := (List.getElem?_eq_some_iff.mp hx).1
      have hxe : c.refs.toList[i] = ixAddr x := (List.getElem?_eq_some_iff.mp hx).2
      have hnb := hwalk i hlt (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hu)
        (by rw [hxe]; intro e'; exact hne (Decl.ixAddr_injective e'))
      rw [hxe] at hnb
      exact hcert (ixAddr thmB) hev0 rawBytes c (Claim.hashed_mono hsub629 hh) hsz' haddr hex i
        hu x hx hne (hnb.mono hsub887)
    have huse_of : ∀ x : Bytes.Address,
        (∃ i, (i ∈ exprRefIdxs d.value ∨ ∃ s ∈ c.sharing.toList, i ∈ exprRefIdxs s) ∧
          c.refs.toList[i]? = some (ixAddr x)) → x ≠ b →
        ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
      rintro x ⟨i, hi, hr⟩ hne
      have hu : i ∈ usedRefIdxs c := by
        unfold usedRefIdxs; rw [hinfo']
        rcases hi with hi | ⟨s, hs, his⟩
        · exact List.mem_append_right _ (List.mem_append_right _ hi)
        · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, his⟩)
      exact hused i hu x hr hne
    have rval690 := rval.mono e702 (fun _ hm => hm)
    have stored : ∀ x, AddrIn m690 v689 x → ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci := by
      intro x hin
      rcases hcells m690 (Heap.Extends.refl _) x hin with h1 | ⟨h1, hne⟩ | h1
      · exact hvcells m690 (ext615.trans e702) x h1
      · rcases Ingress.RawConvExpr.addrIn_used rval690 x h1 with hr | hr
        · exact huse_of x hr hne
        · cases hr
      · -- Projection freedom discharged directly by `subst_const_proj_ne`
        have hne : x ≠ b :=
          subst_const_proj_ne ev702 (Bytes.repAddressRef_heapMono₂ addrTy ext615 hb) h1
        exact huse_of x (Ingress.RawConvExpr.projIn_used rval690 x h1) hne
    have hPs : TmC cx.stored.κ m690 (Expr.substConstAll (.role r) val X) v689 :=
      hPC.rekey
        (fun x hin => let ⟨ci, hci⟩ := stored x hin; Ctx.stored_key_of_find (c := cx) hci)
        (fun x hp _ => let ⟨ci, hci⟩ := stored x hp.addrIn;
          Ctx.stored_projPermitted_of_find (c := cx) hci)
    obtain ⟨hPnl, hPfv, hPcl, -⟩ := OpRefine.tmC_props hPs
    have ext764 := ext831.trans (e889.trans (e960.trans (e980.trans e934)))
    obtain ⟨ext1124, hv1123, Γ, htypes, hghost, heqn, hΓ0, hΓ1, hΓh, hlen⟩ :=
      certStmt_open_ord (Ec := Ec) (env := env) (lim := lim) htwf hmem hget htbl hb hkb hv.toTmC
        hvcells hnamed ext764 ev1058 ev1043 hm1106 ev1029 ev1136
    rw [hv1123] at ev1194
    have hnlen : st.1.length ≤ 2 := by simp only [List.length_map] at hlen; omega
    have htop : ZMod.val (((2 + st.1.length : Nat)) : F) = 2 + st.1.length :=
      ZMod.val_natCast_of_lt (by change _ < 18446744069414584321; omega)
    have ext690 : Heap.Extends m690 m1124 :=
      (e740.trans (e821.trans (e843.trans (e889.trans (e960.trans (e980.trans e934)))))).trans
        ((ev1058.heap_extends.trans ev1043.heap_extends).trans
          ((show Heap.Extends _ _ by rw [hm1106]; exact Heap.Extends.snoc _ _).trans
            (ev1029.heap_extends.trans ev1136.heap_extends)))
    obtain ⟨happ, ext1163⟩ := OpOpen.apply_bvars_desc_spec htop (by omega)
      ((hPs.mono ext690) (2 + st.1.length) Γ) ev1194 ev1173
    have hmk := OpOpen.mkAppN_fvars_divModCertApplied
      (P := Expr.substConstAll (.role r) val X) hΓ0 hΓ1 hΓh hlen
    rw [List.length_map] at hmk; rw [hmk] at happ
    refine ⟨Expr.substConstAll (.role r) val X, hPcl, hPfv, hPnl, hPlv, Γ, x_rc, xtypes, v1152,
      xeqn, res, m1163, h', cs1148, hrc.mono ((ext764.trans ext1124).trans ext1163),
      htypes.mono ext1163, hghost, ev1150, hgood.sub (fun cl hm => by rw [hc]; simp [hm]), happ,
      heqn.mono ext1163⟩

private theorem certObs_of_evidence_ord {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) {r : Role}
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames)
    (hp1 : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (roleNum r) = some 1)
    {calls : List (Call F)} {E₀ : Ixon.Env} (hS : LoadedReads.RunStore calls E₀)
    {Ec : Ixon.Env} {env : Ix.Kernel.Env .anon} {lim : Nat} {val : KExpr}
    {x_rc x_tbl x_a x_val : SourceValue F} {b : Bytes.Address} {h₀ : Heap F}
    (hrc : RCRep t (some lim) h₀ x_rc) (htbl : TableRep t h₀ x_tbl)
    (hb : Bytes.RepAddressRef addrTy h₀ b x_a) (hkb : Core.keyOf t (ixAddr b) = .role r)
    (hv : Decl.TmCExact (Core.keyOf t) h₀ val x_val)
    (hvcells : ∀ h₂, Heap.Extends h₀ h₂ → ∀ x, AddrIn h₂ x_val x →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci)
    (hnamed : ∀ x : Bytes.Address, certPrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
      ∃ ci, env.find? (Core.keyOf t (ixAddr x)) = some ci) :
    ∀ {es : List (Ix.Kernel.Evidence _root_.Address)} (k : Nat) {x_ev res : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      Heap.Extends h₀ h → RepList evListEnum EvRep h es x_ev →
      (∀ thm, Ix.Kernel.Evidence.proof thm ∈ es → OrdCertRefsStoredAt calls t env b thm) →
      ObsFn W "KernelRoles::validate_op_equations"
        [x_rc, x_tbl, .field (roleNum r), x_a, x_val, x_ev, .field ((k : Nat) : F)] h res h' cs →
      (∀ cl ∈ cs, cl ∈ calls) → Good ⟨Ec, env, t, none⟩ cs →
      ∀ i, i < es.length → ∀ st,
        (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey))[k + i]? = some st →
        ∃ P : KExpr, P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧
          Decl.noLetExpr P = true ∧ P.allLevelParamsDefined [] = true ∧
          OpRefine.CertObs Ec t lim env (.role r) val st P
  | es, k, x_ev, res, h, h', cs, ext0, hlist, hcert, ev, hsub, hgood => by
    cases Obs.«KernelRoles::validate_op_equations».obs ev with
    | Nil ld12 _ he23 _ =>
      rw [← evListEnum] at ld12
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      intro i hi; cases hi
    | Cons x_e x_rest v2523 m2524 cs2526 cs2535 v2544 ld12 sg2531 op2600 ev2537 hc2602 =>
      rw [← evListEnum] at ld12
      obtain ⟨e, rest, rfl, he_rep, hrest_rep⟩ := Lib.rep_cons_of_load hlist ld12
      have tailMember : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (roleNum r), x_a, x_val, x_rest, v2544], m2524⟩ : Call F) ∈ cs := by
        rw [hc2602]; simp
      have ext1 : Heap.Extends h m2524 := (ev.call_heap_bounds tailMember).1
      obtain rfl := Decl.evalBinOp_add_one k op2600
      have hhead := certObs_of_seg_ord ht hmem hp1 hS hrc htbl hb hkb hv hvcells hnamed (ev0 := e)
        (fun thm he' => hcert thm (by rw [← he']; exact List.mem_cons_self))
        ext0 he_rep sg2531 (fun cl hm => hsub cl (by rw [hc2602]; simp [hm]))
        (hgood.sub (fun cl hm => by rw [hc2602]; simp [hm]))
      have htail := certObs_of_evidence_ord ht hmem hp1 hS hrc htbl hb hkb hv hvcells hnamed
        (k + 1) (ext0.trans ext1) (repList_heapMono₂ evListEnum evRep_heapMono₂ ext1 hrest_rep)
        (fun thm hm => hcert thm (List.mem_cons_of_mem _ hm)) ev2537
        (fun cl hm => hsub cl (by rw [hc2602]; simp [hm]))
        (hgood.sub (fun cl hm => by rw [hc2602]; simp [hm]))
      intro i hi st hget
      cases i with
      | zero => exact hhead st (by simpa using hget)
      | succ i =>
        exact htail i (by simp at hi; omega) st
          (by rwa [show k + (i + 1) = k + 1 + i by omega] at hget)

set_option maxRecDepth 100000 in
private theorem certCount_small_ord : Role.all.all (fun r =>
    decide ((Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length < 64)) = true := by
  decide +kernel

private theorem exists_forall₂_of_getElem?_ord {α β : Type} {R : α → β → Prop} :
    ∀ (l : List α), (∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, R a b) →
      ∃ bs, List.Forall₂ R l bs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h 0 a rfl
    obtain ⟨bs, hbs⟩ := exists_forall₂_of_getElem?_ord l (fun i x hx => h (i + 1) x (by simpa using hx))
    exact ⟨b :: bs, .cons hb hbs⟩

/-- **Well-founded operation certificates (`OpRefine.CertObs`) directly from
`RoleVal.ValidateRoleIn`**, discharging projection-freedom inline via `subst_const_proj_ne`
(zero `CertProjFree` external hypothesis, zero `Decl.ModeledTele`, zero `Binding.RunPredicate`). -/
theorem certObs_of_validateRole {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    {g : Nat} {r : Role} {a : _root_.Address} {E₀ Ec : Ixon.Env}
    {env₁ : Ix.Kernel.Env .anon} {c : Ixon.Constant} {d : Ixon.Definition} {val₀ val : KExpr}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : RoleVal.ValidateRoleIn calls bAddr t g r)
    (hop : r ∈ RoleOps.opRoles) (ha : t.addressOf? r = some a)
    (hcEc : recordOf Ec a = some c)
    (hblobEc : ∀ x b, E₀.blobs.get? x = some b → Ec.blobs.get? x = some b)
    (hgood : Good ⟨Ec, env₁, t, none⟩ calls)
    (hStore : Ix.Kernel.Open.StoreInv env₁)
    (hinfo : c.info = .defn d) (hlv0 : d.lvls.toNat = 0) (hlogic : InLogic c)
    (hvl : (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok val₀)
    (h3 : val₀.looseBVarsBounded 0 = true) (h4 : val₀.allLevelParamsDefined [] = true)
    (hcV : LoadedReads.canonAnn c [] (0 + 1) d.value val₀ = some val)
    (hstored : Decl.UsedRefsStored t env₁ c) (hpre : RoleOps.WfPrefix env₁ (.role r))
    (hcertRef : ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      Typing.UsedRef E₀ thm x → x ≠ a →
      (Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
        ∃ (cx : Ixon.Constant) (r' : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          recordOf E₀ x = some cx ∧ (∀ ms, cx.info ≠ .muts ms) ∧ InLogic cx ∧
          (∀ cb, recordOf E₀ (Ix.Cert.ownerOf x cx) = some cb → InLogic cb) ∧
          r'.addr = x ∧ r'.c = cx) →
      ∃ ci, env₁.find? (Core.keyOf t x) = some ci)
    (hmem : (Ix.Kernel.Key.role r : KKey) ∈ Ix.Kernel.natDivModNames) :
    ∃ proofs : List KExpr, List.Forall₂ (fun st P =>
      P.looseBVarsBounded 0 = true ∧ P.hasFvar = false ∧ Decl.noLetExpr P = true ∧
        P.allLevelParamsDefined [] = true ∧
        OpRefine.CertObs Ec t (RoleVal.groupValLimit g) env₁ (.role r) val st P)
      (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)) proofs := by
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨hp1, hcount⟩ := opTables_wf_ord hmem
  have h64 : (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length < 64 := by
    simpa using List.all_eq_true.mp certCount_small_ord r (Role.mem_all r)
  have hk2 : RoleVal.roleSpecKindNat r = 2 := (specKind_two_iff_ord r).mpr hop
  have hval0 := hval
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hval
  have htblR : TableRep t h x_tbl := htbl.toTableRep
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
      ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev238 hc279 =>
    have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
    have hsub236 : ∀ cl ∈ cs236, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
    obtain ⟨ext_ba, a', ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htblR ev14
    have ea : a' = a := Option.some.inj (had.symm.trans ha)
    subst ea
    obtain ⟨b, hbr, hba⟩ := ha_m2
    subst hba
    have hkb : Core.keyOf t (ixAddr b) = .role r := keyOf_of_addressOf htwf had
    have ext32_111 : Heap.Extends m32 m111 :=
      ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends)
    have exth_111 : Heap.Extends h m111 := ext_ba.trans (ev47.heap_extends.trans ext32_111)
    have hvlEc := ReaderReads.exprReader_mono hblobEc hvl
    have h4' : val₀.allLevelParamsDefined (List.range d.lvls.toNat) = true := by rw [hlv0]; exact h4
    obtain ⟨tyPtr, valPtr, hintV, blobs, val', hcV', hldv, htmV, rval⟩ :=
      get_ci_defn_value_exact_ord ht (hgood.sub hsub45).1 hbr ev47 hcEc hinfo hlogic hvlEc h3 h4'
    have hvv : val' = val := by rw [hlv0] at hcV'; exact Option.some.inj (hcV'.symm.trans hcV)
    rw [hvv, hlv0, Decl.posOf_range] at htmV
    have hv31 : v31 = Ingress.defnValShape d tyPtr valPtr hintV :=
      Except.ok.inj (ld41.symm.trans hldv)
    match Obs.«KernelRoles::validate_op».obs ev238 with
    | .other (heq575 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
    | .Defn (m391 := m391) (m400 := m400) (m443 := m443) (m463 := m463) (v399 := v399)
        (v440 := v440) (v441 := v441) (x_val := x_val) (cs486 := cs486) (hv114 := hci)
        (ev412 := ev412) (ev453 := ev453) (ev473 := ev473) (heq482 := heq482) (ev488 := ev488)
        (hc544 := hca) .. =>
      have memE : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (roleNum r), v1, x_val, v399, .field 0], m463⟩ : Call F) ∈ cs236 := by
        rw [hca]; simp
      have memR : (⟨"KernelRoles::role_evidence", [x_tbl, .field (roleNum r)], m391⟩ : Call F) ∈
          cs236 := by rw [hca]; simp
      have ext111_463 : Heap.Extends m111 m463 := (ev238.call_heap_bounds memE).1
      have ext111_391 : Heap.Extends m111 m391 := (ev238.call_heap_bounds memR).1
      have hsub486 : ∀ cl ∈ cs486, cl ∈ calls := fun cl hm => hsub236 cl (by rw [hca]; simp [hm])
      rw [hv31] at hci
      have hkind : d.kind = .defn := by
        cases hk : d.kind with
        | defn => rfl
        | opaq => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci
        | thm => simp [Ingress.defnValShape, hk, Core.kciEnum] at hci
      have hsh : Ingress.defnValShape d tyPtr valPtr hintV = .construct Core.kciEnum "Defn"
          [.field (d.lvls.toNat : F), tyPtr, valPtr, Ingress.repDefSafetyVal d.safety, hintV] := by
        simp [Ingress.defnValShape, hkind]
      rw [hsh] at hci
      have hfl := (Value.construct.inj hci).2.2
      simp only [List.cons.injEq] at hfl
      obtain ⟨-, -, hxval, -, -⟩ := hfl
      let c₀ : Ctx := { E := default, env := default, t := t, lim := none }
      obtain ⟨es, hlist, hes⟩ := role_evidence_step (ScopedCtx.unrestricted c₀) ev412 x_tbl r rfl
        (htblR.mono (exth_111.trans ext111_391))
      obtain ⟨hlen, hm443⟩ := evList_length_ord ev453 hlist
      obtain ⟨hcnt, hm463⟩ := op_equation_count_val_ord hcount ev473
      have hlist463 : RepList evListEnum EvRep m463 es v399 := by rw [hm463, hm443]; exact hlist
      have hge : (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length ≤ es.length :=
        le_length_of_cast_ord (by omega) (Value.field.inj (hlen.symm.trans (heq482.trans hcnt)))
      have hesT : ∀ thm, Ix.Kernel.Evidence.proof thm ∈ es →
          ∃ arr, (r, arr) ∈ t.evidence.toList ∧ Ix.Kernel.Evidence.proof thm ∈ arr.toList := by
        intro thm hthm
        rcases hes with hnil | ⟨arr, harr, hae⟩
        · rw [hnil] at hthm; cases hthm
        · exact ⟨arr, harr, by rw [hae]; exact hthm⟩
      have ext32_463 : Heap.Extends m32 m463 := ext32_111.trans ext111_463
      have hvcells : ∀ h₂, Heap.Extends m463 h₂ → ∀ x, AddrIn h₂ valPtr x →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro h₂ e₂ x hin
        have hin32 := TmExact.addrIn_back (htmV 0 (fun _ => .sort .zero)) (ext32_463.trans e₂)
          x hin
        rcases Ingress.RawConvExpr.addrIn_used rval x hin32 with ⟨i, hi, hr⟩ | hr
        · have hu : i ∈ usedRefIdxs c := by
            unfold usedRefIdxs; rw [hinfo]
            rcases hi with hi | ⟨s, hs, his⟩
            · exact List.mem_append_right _ (List.mem_append_right _ hi)
            · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, his⟩)
          exact hstored i hu (ixAddr x) hr
        · cases hr
      have hnamed : ∀ x : Bytes.Address, certPrefixOk r (Core.keyOf t (ixAddr x)) = true → x ≠ b →
          ∃ ci, env₁.find? (Core.keyOf t (ixAddr x)) = some ci := by
        intro x hn hne
        have hkne : Core.keyOf t (ixAddr x) ≠ .role r := fun hEq =>
          hne (Decl.ixAddr_injective (Core.keyOf_inj htwf (hEq.trans hkb.symm)))
        exact certPrefix_stored hStore hpre hmem hn hkne
      have hcertD : ∀ thm, Ix.Kernel.Evidence.proof thm ∈ es →
          OrdCertRefsStoredAt calls t env₁ b thm := by
        intro thm hthm rawBytes c₁ hh hsz hbl hde i hu x hx hne hnb
        obtain ⟨arr, harr, hthmA⟩ := hesT thm hthm
        obtain ⟨raw', c', -, hh', hbl', hde', hg, hw⟩ :=
          RoleVal.ValidateRoleIn.op_certificate_walks hval0 hk2 had harr hthmA
        have hraw : rawBytes = raw' := hS.hashed_inj hh hh' (hbl.trans hbl'.symm)
        subst hraw
        have hcc : c₁ = c' := Except.ok.inj (hde.symm.trans hde')
        subst hcc
        have hxa : ixAddr x ≠ ixAddr b := fun e' => hne (Decl.ixAddr_injective e')
        have hlt : i < c₁.refs.toList.length := (List.getElem?_eq_some_iff.mp hx).1
        have hxe : c₁.refs.toList[i] = ixAddr x := (List.getElem?_eq_some_iff.mp hx).2
        have hu' : i ∈ BaseSeams.usedRefIdxs c₁ := by rw [Assembly.usedRefIdxs_eq]; exact hu
        obtain ⟨-, hcov⟩ := hw i hlt hu' (by rw [hxe]; exact hxa)
        rw [hxe] at hcov
        have hrecThm : recordOf E₀ thm = some c₁ := by
          rw [← hbl]
          exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hde) hde
        have hU : Typing.UsedRef E₀ thm (ixAddr x) :=
          ⟨c₁, i, hrecThm, hu, by rw [← Array.getElem?_toList]; exact hx⟩
        by_cases hcovP : Claim.CoveredAt t (some (RoleVal.groupValLimit g)) (ixAddr x)
        · exact hcertRef arr thm (ixAddr x) harr hthmA hU hxa (Or.inl hcovP)
        · obtain ⟨recs, hcl, hmem'⟩ := hcov.resolve_left hcovP
          obtain ⟨r', hr', hr'x⟩ := List.mem_map.mp hmem'
          have hxE : recordOf E₀ (ixAddr x) = some r'.c := by
            rw [← hr'x, ← r'.hblake]
            exact Claim.recordOf_hashed hS hH r'.hhashed r'.hsz r'.hde r'.hdeExact
          have hnm : ∀ ms, r'.c.info ≠ .muts ms := by
            obtain ⟨raw, c'', hhr, hbr, hdr, hnm⟩ := hnb
            have eraw : raw = r'.rawBytes :=
              hS.hashed_inj hhr r'.hhashed (hbr.trans (hr'x.symm.trans r'.hblake.symm))
            rw [eraw, r'.hde] at hdr
            rw [Except.ok.inj hdr]; exact hnm
          obtain ⟨hh₁, hh₁', x_rc₁, x_refs, x_used, x_a₁, r₁, cs₁, hrc₁, hrefs₁, hidx₁, ha₁, ev₁,
            hs₁⟩ := hg
          have hbnd : c₁.refs.toList.length < 8589934592 := by
            rw [Array.length_toList]; exact refs_size_lt_bound_ord hsz hde
          have hsafe := Claim.assert_safe_refs_except_spec (lim := some (RoleVal.groupValLimit g))
            hS hbnd hrc₁ hrefs₁ hidx₁ ha₁ ev₁ hs₁ i hlt hu' (by rw [hxe]; exact hxa)
            (by rw [hxe]; exact hcovP)
          rw [hxe] at hsafe
          obtain ⟨hlx, hox⟩ := hsafe r'.c hxE
          exact hcertRef arr thm (ixAddr x) harr hthmA hU hxa
            (Or.inr ⟨r'.c, r', hxE, hnm, hlx, hox, hr'x, rfl⟩)
      have hall := certObs_of_evidence_ord (Ec := Ec) (env := env₁) (lim := RoleVal.groupValLimit g)
        (val := val) ht hmem hp1 hS
        (Claim.RCFullRep.toRCRep (hrc.mono (exth_111.trans ext111_463)))
        (htblR.mono (exth_111.trans ext111_463))
        (Bytes.repAddressRef_heapMono₂ addrTy (ev47.heap_extends.trans ext32_463) hbr)
        hkb (htmV.mono ext32_463) hvcells hnamed (es := es) 0 (Heap.Extends.refl _) hlist463
        hcertD (by rw [← hxval] at ev488; simpa using ev488) hsub486 (hgood.sub hsub486)
      refine exists_forall₂_of_getElem?_ord _ (fun i st hgi => ?_)
      have hi : i < (Ix.Kernel.divModCertStmts (Ix.Kernel.Key.role r : KKey)).length :=
        (List.getElem?_eq_some_iff.mp hgi).1
      exact hall i (by omega) st (by simpa using hgi)
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, -⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk2] at hsk_f
    exact absurd (Value.field.inj hsk_f) (by decide)

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.eqObs_of_validateRole [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.certObs_of_validateRole [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
