import IxVM_A_Refinement.Ordinary.PositivityAndClassesRun
import IxVM_A_Refinement.Ordinary.Trace
import IxVM_A_Refinement.Ordinary.OrdinaryBlockParts
import IxVM_A_Refinement.Ordinary.RecordGate

/-! # Extracting `PositivityAndClassesRun` hypotheses from observed `KernelModeled` checks

Connects observed `KernelModeled::check_modeled_positivity` (`check_modeled_pos_fields`,
`check_modeled_pos_aug`), `KernelModeled::check_uniform_occs`, `KernelModeled::check_nested_aux`,
`KernelModeled::check_auxiliary_classes`, and `KernelModeled::check_auxiliary_ctors` calls in the
ordinary-record IxVM-A candidate (`w9-ordinary-a`) to the hypotheses of
`PositivityAndClassesRun.lean`:
- `blockNestCtx_ok`
- `nestUniform_ok`
- `PosFieldOk` / `ContKeyOk` / `FieldsPosOk` / `CtorsPosOk` / `checkBlockPositivity_ok`
- `ClassMajorOk` / `checkBlockClasses_ok`
- `nestSeeds_classSeeds_ok`
- `checkBlockPositivity_memberFree`
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000

/-! ## Section 1: Trace extraction from observed `KernelModeled` calls -/

/-- Bundled witness of the auxiliary-class membership check in `check_modeled_pos_aug`:
`cparams = occ_params_lower(take(args, cnp), length(types) - np)` and
`aux_entry_in(classes, caddr, cparams, us) = 1`. -/
def AuxContIn (calls : List (Call F)) (types args cnp caddr us np classes : SV)
    (h₀ h' : Heap F) : Prop :=
  ∃ taken tlen diff cparams h₁ h₂ h₃,
    ObservedIn calls Names.«Lists::take<&KernelTypes::KExprNode>» [args, cnp] h₀ taken h₁ ∧
    ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [types] h₁ tlen h₂ ∧
    Aiur.evalBinOp .sub tlen np = .ok diff ∧
    ObservedIn calls "KernelModeled::occ_params_lower" [taken, diff] h₂ cparams h₃ ∧
    ObservedIn calls "KernelModeled::aux_entry_in" [classes, caddr, cparams, us] h₃ (.field 1) h'

theorem AuxContIn.heap_extends {calls : List (Call F)} {types args cnp caddr us np classes : SV}
    {h₀ h' : Heap F} (haux : AuxContIn calls types args cnp caddr us np classes h₀ h') :
    Heap.Extends h₀ h' := by
  obtain ⟨_, _, _, _, _, _, _, htake, htlen, _, hlower, hin⟩ := haux
  exact htake.heap_extends.trans (htlen.heap_extends.trans
    (hlower.heap_extends.trans hin.heap_extends))

/-- Structured trace of an observed `KernelModeled::check_modeled_pos_aug` call,
indexed by its recursive Pi-nesting depth `d` and returned `nonOrd` flag (`0` when ordinary,
`1` when recursive/nested). Every sub-call is tracked in `calls` via `ObservedIn`. -/
inductive PosAugTrace (calls : List (Call F)) (rc blocks : SV) :
    Nat → SV → SV → SV → Heap F → Heap F → Prop where
  | free {types dom h h'}
      (hzero : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h (.field 0) h') :
      PosAugTrace calls rc blocks 0 types dom (.field 0) h h'
  | whnfFree {types dom v₁ w h h₁ h₂ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ (.field 0) h') :
      PosAugTrace calls rc blocks 0 types dom (.field 0) h h'
  | pi {d types dom nonOrd v₁ w v₂ idom ibody bi h h₁ h₂ h₃ h₄ h₅ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hload : loadValue h₃ w = .ok (.construct "KernelTypes::KExprNode" "Forall" [idom, ibody, bi]))
      (hidom : ObservedIn calls "KernelCheck::expr_mentions_block" [idom, blocks] h₃ (.field 0) h₄)
      (hcons : h₅ = h₄ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [idom, types]])
      (hrec : PosAugTrace calls rc blocks d
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₄.length) ibody nonOrd h₅ h') :
      PosAugTrace calls rc blocks (d + 1) types dom nonOrd h h'
  | memberApp {types dom v₁ w v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        tlen r h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hloadW : loadValue h₃ w = .ok wn)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hspine : ObservedIn calls "KernelTypes::collect_spine" [w] h₃ (.tuple [head, args]) h₄)
      (hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]))
      (hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅)
      (hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]))
      (hmem : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ (.field 1) h₆)
      (hlen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [types] h₆ tlen h₇)
      (hvalid : ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, args, blocks, tlen] h₇ r h') :
      PosAugTrace calls rc blocks 0 types dom (.field 1) h h'
  | contApp {types dom v₁ w v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        vmem alen dropped np classes h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hloadW : loadValue h₃ w = .ok wn)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hspine : ObservedIn calls "KernelTypes::collect_spine" [w] h₃ (.tuple [head, args]) h₄)
      (hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]))
      (hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅)
      (hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]))
      (hnotMem : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ vmem h₆)
      (hvmem : vmem ≠ .field 1)
      (halen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₆ alen h₇)
      (hge : ObservedIn calls "UInt32::less_than_fields" [alen, cnp] h₇ (.field 0) h₈)
      (hdrop : ObservedIn calls Names.«Lists::drop<&KernelTypes::KExprNode>» [args, cnp] h₈ dropped h₉)
      (hidxFree : ObservedIn calls "KernelCheck::list_any_mentions_block" [dropped, blocks] h₉ (.field 0) h₁₀)
      (hauxCont : AuxContIn calls types args cnp caddr us np classes h₁₀ h') :
      PosAugTrace calls rc blocks 0 types dom (.field 1) h h'

/-- Variant of `PosAugTrace` that pins the `(np, classes)` parameters threaded into every
recursive Pi step and every `contApp` auxiliary-class check. -/
inductive PosAugTraceAt (calls : List (Call F)) (rc blocks np classes : SV) :
    Nat → SV → SV → SV → Heap F → Heap F → Prop where
  | free {types dom h h'}
      (hzero : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h (.field 0) h') :
      PosAugTraceAt calls rc blocks np classes 0 types dom (.field 0) h h'
  | whnfFree {types dom v₁ w h h₁ h₂ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ (.field 0) h') :
      PosAugTraceAt calls rc blocks np classes 0 types dom (.field 0) h h'
  | pi {d types dom nonOrd v₁ w v₂ idom ibody bi h h₁ h₂ h₃ h₄ h₅ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hload : loadValue h₃ w = .ok (.construct "KernelTypes::KExprNode" "Forall" [idom, ibody, bi]))
      (hidom : ObservedIn calls "KernelCheck::expr_mentions_block" [idom, blocks] h₃ (.field 0) h₄)
      (hcons : h₅ = h₄ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [idom, types]])
      (hrec : PosAugTraceAt calls rc blocks np classes d
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₄.length) ibody nonOrd h₅ h') :
      PosAugTraceAt calls rc blocks np classes (d + 1) types dom nonOrd h h'
  | memberApp {types dom v₁ w v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        tlen r h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hloadW : loadValue h₃ w = .ok wn)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hspine : ObservedIn calls "KernelTypes::collect_spine" [w] h₃ (.tuple [head, args]) h₄)
      (hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]))
      (hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅)
      (hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]))
      (hmem : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ (.field 1) h₆)
      (hlen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [types] h₆ tlen h₇)
      (hvalid : ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, args, blocks, tlen] h₇ r h') :
      PosAugTraceAt calls rc blocks np classes 0 types dom (.field 1) h h'
  | contApp {types dom v₁ w v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        vmem alen dropped h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h'}
      (hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁)
      (hne₁ : v₁ ≠ .field 0)
      (hwhnf : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂)
      (hw : ObservedIn calls "KernelCheck::expr_mentions_block" [w, blocks] h₂ v₂ h₃)
      (hne₂ : v₂ ≠ .field 0)
      (hloadW : loadValue h₃ w = .ok wn)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hspine : ObservedIn calls "KernelTypes::collect_spine" [w] h₃ (.tuple [head, args]) h₄)
      (hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us]))
      (hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅)
      (hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]))
      (hnotMem : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ vmem h₆)
      (hvmem : vmem ≠ .field 1)
      (halen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₆ alen h₇)
      (hge : ObservedIn calls "UInt32::less_than_fields" [alen, cnp] h₇ (.field 0) h₈)
      (hdrop : ObservedIn calls Names.«Lists::drop<&KernelTypes::KExprNode>» [args, cnp] h₈ dropped h₉)
      (hidxFree : ObservedIn calls "KernelCheck::list_any_mentions_block" [dropped, blocks] h₉ (.field 0) h₁₀)
      (hauxCont : AuxContIn calls types args cnp caddr us np classes h₁₀ h') :
      PosAugTraceAt calls rc blocks np classes 0 types dom (.field 1) h h'

theorem PosAugTraceAt.toPosAugTrace {calls : List (Call F)} {rc blocks np classes : SV}
    {d : Nat} {types dom nonOrd : SV} {h h' : Heap F}
    (tr : PosAugTraceAt calls rc blocks np classes d types dom nonOrd h h') :
    PosAugTrace calls rc blocks d types dom nonOrd h h' := by
  induction tr with
  | free hzero => exact .free hzero
  | whnfFree hdom hne hwhnf hw => exact .whnfFree hdom hne hwhnf hw
  | pi hdom hne₁ hwhnf hw hne₂ hload hidom hcons _ ih =>
    exact .pi hdom hne₁ hwhnf hw hne₂ hload hidom hcons ih
  | memberApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi hmem hlen hvalid =>
    exact .memberApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi hmem hlen hvalid
  | contApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi hnotMem hvmem
      halen hge hdrop hidxFree hauxCont =>
    exact .contApp hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi hnotMem hvmem
      halen hge hdrop hidxFree hauxCont

private theorem field_zero_ne_one : (Aiur.Value.field (0 : IxVM_A.F) : SV) ≠ .field 1 := by
  intro h
  have h01 : (0 : IxVM_A.F) = 1 := Aiur.Value.field.inj h
  exact zero_ne_one h01

theorem extract_check_modeled_pos_aug_at {calls : List (Call F)}
    {rc dom blocks types np classes r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_modeled_pos_aug" [rc, dom, blocks, types, np, classes] h r h' cs) :
    ∃ d, PosAugTraceAt calls rc blocks np classes d types dom r h h' := by
  match «KernelModeled::check_modeled_pos_aug».obs ev with
  | .n0 _ _ hdom hr hh' hc =>
    subst hr hh'
    exact ⟨0, .free ⟨_, hdom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩
  | .other_n0 _ _ _ _ _ _ _ _ hdom hne hwhnf hw hr hh' hc =>
    subst hr hh'
    exact ⟨0, .whnfFree
      ⟨_, hdom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne
      ⟨_, hwhnf, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hw, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩
  | .other_other_Forall _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hne₁ hwhnf hw hne₂ hload hidom h0
      hcons hrec hc =>
    rw [h0] at hidom
    obtain ⟨d, hd⟩ := extract_check_modeled_pos_aug_at (fun _ hx => hsub _ (by simp [hc, hx])) hrec
    exact ⟨d + 1, .pi
      ⟨_, hdom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₁
      ⟨_, hwhnf, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hw, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₂ hload
      ⟨_, hidom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hcons hd⟩
  | .other_other_other_Const_Induct_n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi hmem hlen hvalid
      hr hh' hc =>
    subst hr hh'
    exact ⟨0, .memberApp
      ⟨_, hdom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₁
      ⟨_, hwhnf, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hw, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₂ hloadW hnotPi
      ⟨_, hspine, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hloadH
      ⟨_, hci, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hloadCi
      ⟨_, hmem, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hlen, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hvalid, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩
  | .other_other_other_Const_Induct_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hdom hne₁ hwhnf hw hne₂ hloadW hnotPi hspine hloadH hci hloadCi
      hnotMem hvmem halen hlt hlt0 hdrop hidx hidx0
      htake htlen hsubNp hlower hin hin1 hr hh' hc =>
    subst hr hh'
    rw [hlt0] at hlt
    rw [hidx0] at hidx
    rw [hin1] at hin
    exact ⟨0, .contApp
      ⟨_, hdom, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₁
      ⟨_, hwhnf, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hw, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hne₂ hloadW hnotPi
      ⟨_, hspine, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hloadH
      ⟨_, hci, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hloadCi
      ⟨_, hnotMem, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      hvmem
      ⟨_, halen, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hlt, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hdrop, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hidx, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, _, _, _, _, _, _,
        ⟨_, htake, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
        ⟨_, htlen, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
        hsubNp,
        ⟨_, hlower, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
        ⟨_, hin, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩⟩
  | .other_other_other_Const_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      habs _ _ _ =>
    exact absurd habs field_zero_ne_one
  | .other_other_other_other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ habs _ _ _ =>
    exact absurd habs field_zero_ne_one
termination_by cs.length
decreasing_by
  rw [hc]
  simp only [List.length_cons, List.length_append]
  omega

theorem extract_check_modeled_pos_aug {calls : List (Call F)}
    {rc dom blocks types np classes r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_modeled_pos_aug" [rc, dom, blocks, types, np, classes] h r h' cs) :
    ∃ d, PosAugTrace calls rc blocks d types dom r h h' := by
  obtain ⟨d, hd⟩ := extract_check_modeled_pos_aug_at hsub ev
  exact ⟨d, hd.toPosAugTrace⟩

/-- Structured trace of an observed `KernelModeled::check_modeled_pos_fields` call, tracking
all sub-calls in `calls` via `ObservedIn` and recording the `expr_has_bvar_at(body, 0) = 0`
assertion on non-ordinary fields. -/
inductive PosFieldsTrace (calls : List (Call F)) (rc blocks : SV) :
    SV → SV → Heap F → Heap F → Prop where
  | forallE {d nonOrd types ty dom body bi h h₁ h₂ h₃ h'}
      (hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Forall" [dom, body, bi]))
      (haug : PosAugTrace calls rc blocks d types dom nonOrd h h₁)
      (hnonOrd : (nonOrd = .field 0 ∧ h₂ = h₁) ∨
        (nonOrd ≠ .field 0 ∧
          ObservedIn calls "KernelSubst::expr_has_bvar_at" [body, .field 0] h₁ (.field 0) h₂))
      (hcons : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [dom, types]])
      (hrest : PosFieldsTrace calls rc blocks
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) body h₃ h') :
      PosFieldsTrace calls rc blocks types ty h h'
  | letE {types ty lt v b b' h h₁ h'}
      (hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Let" [lt, v, b]))
      (hinst : ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁)
      (hrest : PosFieldsTrace calls rc blocks types b' h₁ h') :
      PosFieldsTrace calls rc blocks types ty h h'
  | other {types ty v h}
      (hload : loadValue h ty = .ok v)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → v ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hnotLet : ∀ vs : List SV, vs.length = 3 → v ≠ .construct "KernelTypes::KExprNode" "Let" vs) :
      PosFieldsTrace calls rc blocks types ty h h

/-- Variant of `PosFieldsTrace` that pins `(np, classes)` across every field's `PosAugTraceAt`. -/
inductive PosFieldsTraceAt (calls : List (Call F)) (rc blocks np classes : SV) :
    SV → SV → Heap F → Heap F → Prop where
  | forallE {d nonOrd types ty dom body bi h h₁ h₂ h₃ h'}
      (hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Forall" [dom, body, bi]))
      (haug : PosAugTraceAt calls rc blocks np classes d types dom nonOrd h h₁)
      (hnonOrd : (nonOrd = .field 0 ∧ h₂ = h₁) ∨
        (nonOrd ≠ .field 0 ∧
          ObservedIn calls "KernelSubst::expr_has_bvar_at" [body, .field 0] h₁ (.field 0) h₂))
      (hcons : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [dom, types]])
      (hrest : PosFieldsTraceAt calls rc blocks np classes
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) body h₃ h') :
      PosFieldsTraceAt calls rc blocks np classes types ty h h'
  | letE {types ty lt v b b' h h₁ h'}
      (hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Let" [lt, v, b]))
      (hinst : ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁)
      (hrest : PosFieldsTraceAt calls rc blocks np classes types b' h₁ h') :
      PosFieldsTraceAt calls rc blocks np classes types ty h h'
  | other {types ty v h}
      (hload : loadValue h ty = .ok v)
      (hnotPi : ∀ vs : List SV, vs.length = 3 → v ≠ .construct "KernelTypes::KExprNode" "Forall" vs)
      (hnotLet : ∀ vs : List SV, vs.length = 3 → v ≠ .construct "KernelTypes::KExprNode" "Let" vs) :
      PosFieldsTraceAt calls rc blocks np classes types ty h h

theorem PosFieldsTraceAt.toPosFieldsTrace {calls : List (Call F)} {rc blocks np classes : SV}
    {types ty : SV} {h h' : Heap F}
    (tr : PosFieldsTraceAt calls rc blocks np classes types ty h h') :
    PosFieldsTrace calls rc blocks types ty h h' := by
  induction tr with
  | forallE hload haug hnonOrd hcons _ ih =>
    exact .forallE hload haug.toPosAugTrace hnonOrd hcons ih
  | letE hload hinst _ ih =>
    exact .letE hload hinst ih
  | other hload hnotPi hnotLet =>
    exact .other hload hnotPi hnotLet

theorem extract_check_modeled_pos_fields_at {calls : List (Call F)}
    {rc ty blocks types np classes r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_modeled_pos_fields" [rc, ty, blocks, types, np, classes] h r h' cs) :
    PosFieldsTraceAt calls rc blocks np classes types ty h h' := by
  match «KernelModeled::check_modeled_pos_fields».obs ev with
  | .Forall _ _ _ _ _ _ _ _ _ _ _ hload haug hseg hcons hrest hc =>
    obtain ⟨_, haugTr⟩ :=
      extract_check_modeled_pos_aug_at (fun _ hx => hsub _ (by simp [hc, hx])) haug
    have hrestTr :=
      extract_check_modeled_pos_fields_at (fun _ hx => hsub _ (by simp [hc, hx])) hrest
    cases hseg with
    | n0 h0 _ hh2 _ =>
      exact .forallE hload haugTr (Or.inl ⟨h0, hh2⟩) hcons hrestTr
    | other _ _ _ hne hev hv0 _ hh2 hcsSeg =>
      subst hh2
      rw [hv0] at hev
      exact .forallE hload haugTr
        (Or.inr ⟨hne, ⟨_, hev,
          hsub _ (by simp [hc, hcsSeg]),
          fun _ hx => hsub _ (by simp [hc, hcsSeg, hx])⟩⟩)
        hcons hrestTr
  | .Let _ _ _ _ _ _ _ hload hinst hrest hc =>
    exact .letE hload
      ⟨_, hinst, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      (extract_check_modeled_pos_fields_at (fun _ hx => hsub _ (by simp [hc, hx])) hrest)
  | .other _ hload hnotPi hnotLet _ hh' _ =>
    subst hh'
    exact .other hload hnotPi hnotLet
termination_by cs.length
decreasing_by
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega

theorem extract_check_modeled_pos_fields {calls : List (Call F)}
    {rc ty blocks types np classes r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_modeled_pos_fields" [rc, ty, blocks, types, np, classes] h r h' cs) :
    PosFieldsTrace calls rc blocks types ty h h' :=
  (extract_check_modeled_pos_fields_at hsub ev).toPosFieldsTrace

/-- Structured trace of an observed `KernelModeled::check_modeled_positivity` call, including
the reconstructed auxiliary class table, the parameter-domain block-freeness assertion, and
the `PosFieldsTraceAt` witness. -/
def PositivityTrace (calls : List (Call F)) (rc ctor_ty n_params block_addr : SV)
    (h h' : Heap F) : Prop :=
  ∃ h₁ h₂ h₂r h₃ h₄ h₅ classes body ptypes,
    h₁ = h ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []] ∧
    h₂ = h₁ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
      [block_addr, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h.length]] ∧
    ObservedIn calls "KernelModeled::reconstruct_flat" [block_addr, .field 0] h₂ classes h₂r ∧
    h₃ = h₂r ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []] ∧
    ObservedIn calls "KernelCheck::peel_n_foralls_with_types"
      [ctor_ty, n_params, .ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂r.length]
      h₃ (.tuple [body, ptypes]) h₄ ∧
    ObservedIn calls "KernelCheck::list_any_mentions_block"
      [ptypes, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₁.length] h₄ (.field 0) h₅ ∧
    PosFieldsTraceAt calls rc (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₁.length)
      n_params classes ptypes body h₅ h'

theorem extract_check_modeled_positivity {calls : List (Call F)} {rc ctor_ty n_params block_addr r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_modeled_positivity"
      [rc, ctor_ty, n_params, block_addr] h r h' cs) :
    PositivityTrace calls rc ctor_ty n_params block_addr h h' := by
  match «KernelModeled::check_modeled_positivity».obs ev with
  | .run _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 h1 hrec h3 hpeel hfree hfree0 hfields hc =>
    rw [hfree0] at hfree
    exact ⟨_, _, _, _, _, _, _, _, _, h1, h2,
      ⟨_, hrec, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
      h3,
      ⟨_, hpeel, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
      ⟨_, hfree, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩,
      extract_check_modeled_pos_fields_at (fun _ hx => hsub _ (by simp [hc, hx])) hfields⟩

/-- Structured trace of an observed `KernelModeled::check_uniform_occs` call. -/
inductive UniformOccsTrace (members nl np : SV) : SV → SV → SV → Heap F → Heap F → Prop where
  | bvar {depth args e v h}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "BVar" [v])) :
      UniformOccsTrace members nl np depth args e h h
  | srt {depth args e v h}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Srt" [v])) :
      UniformOccsTrace members nl np depth args e h h
  | lit {depth args e v h}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Lit" [v])) :
      UniformOccsTrace members nl np depth args e h h
  | constOther {depth args e addr us h h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Const" [addr, us]))
      (hnotMem : Observed "KernelCheck::addr_list_contains" [members, addr] h (.field 0) h') :
      UniformOccsTrace members nl np depth args e h h'
  | constMember {depth args e addr us vmem r₁ r₂ h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Const" [addr, us]))
      (hmem : Observed "KernelCheck::addr_list_contains" [members, addr] h vmem h₁)
      (hvmem : vmem ≠ .field 0)
      (hge : Observed "UInt32::less_than_fields" [depth, np] h₁ (.field 0) h₂)
      (hlvls : Observed "KernelCheck::assert_lvls_are_params" [us, nl, .field 0] h₂ r₁ h₃)
      (hbvars : Observed "KernelCheck::assert_occ_param_bvars" [args, np, depth, .field 0] h₃ r₂ h') :
      UniformOccsTrace members nl np depth args e h h'
  | app {depth args e f a h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "App" [f, a]))
      (hcons : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [a, args]])
      (hf : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) f h₁ h₂)
      (hnil : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ha : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) a h₃ h') :
      UniformOccsTrace members nl np depth args e h h'
  | lam {depth args e t b bi depth' h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Lam" [t, b, bi]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTrace members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) b h₃ h') :
      UniformOccsTrace members nl np depth args e h h'
  | forallE {depth args e t b bi depth' h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Forall" [t, b, bi]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTrace members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) b h₃ h') :
      UniformOccsTrace members nl np depth args e h h'
  | letE {depth args e t v b depth' h h₁ h₂ h₃ h₄ h₅ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Let" [t, v, b]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hv : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) v h₃ h₄)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₃ : h₅ = h₄ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTrace members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₄.length) b h₅ h') :
      UniformOccsTrace members nl np depth args e h h'
  | proj {depth args e s idx x h h₁ h'}
      (hload : loadValue h e = .ok (.construct "KernelTypes::KExprNode" "Proj" [s, idx, x]))
      (hnil : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hx : UniformOccsTrace members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) x h₁ h') :
      UniformOccsTrace members nl np depth args e h h'

theorem extract_check_uniform_occs {e members nl np depth args r : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_uniform_occs" [e, members, nl, np, depth, args] h r h' cs) :
    UniformOccsTrace members nl np depth args e h h' := by
  match «KernelModeled::check_uniform_occs».obs ev with
  | .BVar _ hload _ hh' _ => subst hh'; exact .bvar hload
  | .Srt _ hload _ hh' _ => subst hh'; exact .srt hload
  | .Lit _ hload _ hh' _ => subst hh'; exact .lit hload
  | .Const_n0 _ _ _ _ hload hnotMem _ hh' _ => subst hh'; exact .constOther hload ⟨_, hnotMem⟩
  | .Const_other _ _ _ _ _ _ _ _ _ _ _ _ hload hmem hvmem hlt hlt0 hlvls hbvars _ =>
    rw [hlt0] at hlt
    exact .constMember hload ⟨_, hmem⟩ hvmem ⟨_, hlt⟩ ⟨_, hlvls⟩ ⟨_, hbvars⟩
  | .App _ _ _ _ _ _ _ _ hload hcons hf hnil ha hc =>
    exact .app hload hcons (extract_check_uniform_occs hf) hnil (extract_check_uniform_occs ha)
  | .Lam _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb hc =>
    exact .lam hload hnil₁ (extract_check_uniform_occs ht) hinc hnil₂ (extract_check_uniform_occs hb)
  | .Forall _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb hc =>
    exact .forallE hload hnil₁ (extract_check_uniform_occs ht) hinc hnil₂ (extract_check_uniform_occs hb)
  | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hnil₂ hv hinc hnil₃ hb hc =>
    exact .letE hload hnil₁ (extract_check_uniform_occs ht) hnil₂ (extract_check_uniform_occs hv)
      hinc hnil₃ (extract_check_uniform_occs hb)
  | .Proj _ _ _ _ _ hload hnil hx hc =>
    exact .proj hload hnil (extract_check_uniform_occs hx)
termination_by cs.length
decreasing_by
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons]; omega

/-- Structured trace of an observed `KernelModeled::check_nested_aux` call. -/
def NestedAuxTrace (block flat off derived : SV) (h h' : Heap F) : Prop :=
  ∃ cnt h₁ h₂ h₃,
    Observed "KernelModeled::reconstruct_flat" [block, off] h derived h₁ ∧
    Observed "KernelModeled::aux_count" [derived] h₁ cnt h₂ ∧
    Observed "KernelModeled::aux_count" [flat] h₂ cnt h₃ ∧
    Observed "KernelModeled::aux_all_in" [derived, flat] h₃ (.field 1) h'

theorem extract_check_nested_aux {block flat off derived : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_nested_aux" [block, flat, off] h derived h' cs) :
    NestedAuxTrace block flat off derived h h' := by
  match «KernelModeled::check_nested_aux».obs ev with
  | .run _ _ _ _ _ _ _ _ _ _ _ _ hrec hcnt₁ hcnt₂ hcntEq hall hall1 hres hh' _ =>
    subst hres hh'
    rw [← hcntEq] at hcnt₂
    rw [hall1] at hall
    exact ⟨_, _, _, _, ⟨_, hrec⟩, ⟨_, hcnt₁⟩, ⟨_, hcnt₂⟩, ⟨_, hall⟩⟩

/-- Structured trace of an observed `KernelModeled::check_auxiliary_ctors` call. -/
inductive AuxCtorsTrace (rc block params args levels level owner slot count : SV) :
    SV → Heap F → Heap F → Prop where
  | done {j h}
      (hsub : Aiur.evalBinOp .sub count j = .ok (.field 0)) :
      AuxCtorsTrace rc block params args levels level owner slot count j h h
  | step {j diff ptr cnl cty cnp cnf cblk cind bodyL body rsort classes plen rlvl lv j'
        h h₁ h₂ h₃ h₄ h₄r h₅ h₆ h₆l h₇ h₈ h'}
      (hsub : Aiur.evalBinOp .sub count j = .ok diff)
      (hdiff : diff ≠ .field 0)
      (hcprj : Observed "Ingress::get_ci_cprj" [owner, slot, j] h ptr h₁)
      (hload : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Ctor"
        [cnl, cty, cnp, cnf, j, cblk, cind, .field 0]))
      (hinstL : Observed "KernelLevels::expr_inst_levels" [cty, levels] h₁ bodyL h₂)
      (hinstP : Observed "KernelModeled::inst_ctor_params" [bodyL, args] h₂ body h₃)
      (hsort : Observed "KernelInfer::k_ensure_sort" [rc, body, params] h₃ rsort h₄)
      (hrec : Observed "KernelModeled::reconstruct_flat" [block, .field 0] h₄ classes h₄r)
      (hnil : h₅ = h₄r ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []])
      (hcons : h₆ = h₅ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
        [block, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₄r.length]])
      (hplen : Observed Names.«Lists::length<&KernelTypes::KExprNode>» [params] h₆ plen h₆l)
      (hpos : ∃ callsPos, PosFieldsTraceAt callsPos rc
        (.ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅.length) plen classes params body h₆l h₇)
      (huniv :
        (loadValue h₇ level = .ok (.construct "KernelTypes::KLevelNode" "Zero" []) ∧ h₈ = h₇) ∨
        (loadValue h₇ level = .ok lv ∧
          (∀ vs : List SV, vs.length = 0 → lv ≠ .construct "KernelTypes::KLevelNode" "Zero" vs) ∧
          Observed "KernelCheck::check_field_universes_inner" [rc, body, level, params] h₇ rlvl h₈))
      (hinc : Aiur.evalBinOp .add j (.field 1) = .ok j')
      (hrest : AuxCtorsTrace rc block params args levels level owner slot count j' h₈ h') :
      AuxCtorsTrace rc block params args levels level owner slot count j h h'

theorem extract_check_auxiliary_ctors
    {rc block params args levels level owner slot count j r : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_auxiliary_ctors"
      [rc, block, params, args, levels, level, owner, slot, count, j] h r h' cs) :
    AuxCtorsTrace rc block params args levels level owner slot count j h h' := by
  match «KernelModeled::check_auxiliary_ctors».obs ev with
  | .n0 hsub _ hh' _ =>
    subst hh'
    exact .done hsub
  | .other _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hsub hdiff hcprj hload huns hidx hinstL hinstP hsort hrec hcons hnil hplen hpos hseg hinc hrest hc =>
    rw [huns, hidx] at hload
    cases hseg with
    | Zero hlv _ hh8 _ =>
      exact .step (lv := .field 0) (rlvl := .field 0) hsub hdiff ⟨_, hcprj⟩ hload ⟨_, hinstL⟩
        ⟨_, hinstP⟩ ⟨_, hsort⟩ ⟨_, hrec⟩ hnil hcons ⟨_, hplen⟩
        ⟨_, extract_check_modeled_pos_fields_at (fun _ hx => hx) hpos⟩
        (Or.inl ⟨hlv, hh8⟩) hinc (extract_check_auxiliary_ctors hrest)
    | other lv _ hlv hne hchk _ =>
      exact .step (lv := lv) hsub hdiff ⟨_, hcprj⟩ hload ⟨_, hinstL⟩
        ⟨_, hinstP⟩ ⟨_, hsort⟩ ⟨_, hrec⟩ hnil hcons ⟨_, hplen⟩
        ⟨_, extract_check_modeled_pos_fields_at (fun _ hx => hx) hpos⟩
        (Or.inr ⟨hlv, hne, ⟨_, hchk⟩⟩) hinc (extract_check_auxiliary_ctors hrest)
termination_by cs.length
decreasing_by
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega

/-- Structured trace of an observed `KernelModeled::check_auxiliary_classes` call. -/
inductive AuxClassesTrace (rc block params blockLevel : SV) : SV → Heap F → Heap F → Prop where
  | nil {entries h}
      (hload : loadValue h entries = .ok (.construct
        Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        "Nil" [])) :
      AuxClassesTrace rc block params blockLevel entries h h
  | skip {entries addr args levels rest h h'}
      (hload : loadValue h entries = .ok (.construct
        Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        "Cons" [.tuple [addr, .field 0, args, levels], rest]))
      (hrest : AuxClassesTrace rc block params blockLevel rest h h') :
      AuxClassesTrace rc block params blockLevel entries h h'
  | aux {entries addr auxFlag args levels rest ptr nl former_ty np ni nc owner slot npni
        formerL former rsort level h h₁ h₂ h₃ h₃t h₄ h₅ h₅a h₅b h₅m h₆ h₇ h₇e h₈ h'}
      (hload : loadValue h entries = .ok (.construct
        Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        "Cons" [.tuple [addr, auxFlag, args, levels], rest]))
      (haux : auxFlag ≠ .field 0)
      (hci : Observed "Ingress::get_ci" [addr] h ptr h₁)
      (hloadCi : loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [nl, former_ty, np, ni, nc, .field 0, owner, slot]))
      (hlvlsLen : Observed Names.«Lists::length<&KernelTypes::KLevelNode>» [levels] h₁ nl h₂)
      (hargsLen : Observed Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₂ np h₃)
      (hadd : Aiur.evalBinOp .add np ni = .ok npni)
      (obsFormerTele : Observed "KernelCheck::former_is_tele" [former_ty, npni] h₃ (.field 1) h₃t)
      (hinstL : Observed "KernelLevels::expr_inst_levels" [former_ty, levels] h₃t formerL h₄)
      (hinstP : Observed "KernelModeled::inst_ctor_params" [formerL, args] h₄ former h₅)
      (hnilBlk : h₅a = h₅ ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []])
      (hconsBlk : h₅b = h₅a ++ [.construct Names.«Lists::Node<&[Field; 32]>» "Cons"
        [block, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅.length]])
      (obsMentionsBlock : Observed "KernelCheck::expr_mentions_block"
        [former, .ptr (.enum Names.«Lists::Node<&[Field; 32]>») h₅a.length] h₅b (.field 0) h₅m)
      (hsort : Observed "KernelInfer::k_ensure_sort" [rc, former, params] h₅m rsort h₆)
      (hlevel : Observed "KernelCheck::get_result_sort_level" [rc, former, ni, params] h₆ level h₇)
      (obsLevelEq : Observed "KernelLevels::level_equal" [level, blockLevel] h₇ (.field 1) h₇e)
      (hctors : AuxCtorsTrace rc block params args levels level owner slot nc (.field 0) h₇e h₈)
      (hrest : AuxClassesTrace rc block params blockLevel rest h₈ h') :
      AuxClassesTrace rc block params blockLevel entries h h'

theorem extract_check_auxiliary_classes {rc block params blockLevel entries r : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "KernelModeled::check_auxiliary_classes"
      [rc, block, params, blockLevel, entries] h r h' cs) :
    AuxClassesTrace rc block params blockLevel entries h h' := by
  match «KernelModeled::check_auxiliary_classes».obs ev with
  | .Nil hload _ hh' _ =>
    subst hh'
    exact .nil hload
  | .Cons _ _ _ _ _ _ _ _ _ hload hseg hrest hc =>
    match hseg with
    | .n0 (hv_yyctfvvd := h0) (he_nqyyruls := hh1) .. =>
      subst h0 hh1
      exact .skip hload (extract_check_auxiliary_classes hrest)
    | .other (hne_hdufepzu := haux) (ev_jakfitne := hci) (ld_abdswqwt := hloadCi)
        (heq_kyorlsjx := huns) (ev_zbydbnbq := hlvlsLen) (heq_ppuahset := hlvlsEq)
        (ev_kwbdmssl := hargsLen) (heq_uuqlgghk := hargsEq) (op_qiiaglrb := hadd)
        (ev_xnwuepmg := htele) (heq_jsipfjtm := htele1)
        (ev_ydxhbpmm := hinstL) (ev_kgjynugf := hinstP)
        (hm_lestrrdn := hconsBlk) (hm_ffipwvkp := hnilBlk)
        (ev_ggknwjac := hment) (heq_gjdfutgy := hment0)
        (ev_mdpotmft := hsort) (ev_pnmyxtrx := hlevel)
        (ev_wwqmtcic := hlvlEq) (heq_gefxnzkn := hlvlEq1)
        (ev_gkzdorvc := hctors) .. =>
      rw [huns] at hloadCi
      rw [hlvlsEq] at hlvlsLen
      rw [hargsEq] at hargsLen
      rw [htele1] at htele
      rw [hment0] at hment
      rw [hlvlEq1] at hlvlEq
      exact .aux hload haux ⟨_, hci⟩ hloadCi ⟨_, hlvlsLen⟩ ⟨_, hargsLen⟩ hadd ⟨_, htele⟩
        ⟨_, hinstL⟩ ⟨_, hinstP⟩ hnilBlk hconsBlk ⟨_, hment⟩ ⟨_, hsort⟩ ⟨_, hlevel⟩ ⟨_, hlvlEq⟩
        (extract_check_auxiliary_ctors hctors)
        (extract_check_auxiliary_classes hrest)
termination_by cs.length
decreasing_by
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  · rw [hc]; simp only [List.length_cons, List.length_append]; omega

/-- Extracts both `NestedAuxTrace` and `AuxClassesTrace` directly from a `CheckedFamily` witness. -/
theorem checkedFamily_extract_nestedAux_and_auxClasses {rc block locator : SV} {h h' : Heap F}
    (fam : CheckedFamily rc block locator h h') :
    ∃ clean candidate off generated params blockLevel classes h₁₂ h₁₄ h₁₇ h₁₈,
      NestedAuxTrace block candidate off generated h₁₂ h₁₄ ∧
      AuxClassesTrace clean block params blockLevel classes h₁₇ h₁₈ := by
  obtain ⟨clean, _, _, _, _, _, _, _, _, off, _, _, _, candidate, generated, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, h₁₂, _, h₁₄, _, _, h₁₇, h₁₈, _, _,
    params, blockLevel, classes, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hnested, _, _, _, haux, _, _, _⟩ := fam
  obtain ⟨_, evNested⟩ := hnested
  obtain ⟨_, evAux⟩ := haux
  exact ⟨clean, candidate, off, generated, params, blockLevel, classes, h₁₂, h₁₄, h₁₇, h₁₈,
    extract_check_nested_aux evNested, extract_check_auxiliary_classes evAux⟩

/-! ## Section 2: `blockNestCtx` extraction -/

theorem extract_blockNestCtx_ok
    {p : BlockShape .anon} {cvTas : List (ConstantVal .anon)}
    {find? : Key .anon → Option (ConstantInfo .anon)}
    {cvTa0 : ConstantVal .anon} {bs0 : List (Expr .anon × BinderMeta)} {body0 : Expr .anon}
    (hhead : cvTas.head? = some cvTa0)
    (hstrip0 : cvTa0.type.stripPis p.nP = some (bs0, body0))
    (hmem : ∀ mm < p.memberNames.length,
      ∃ cv caps bs body,
        find? (p.memberNames.getD mm default) = some (.indInfo cv caps) ∧
        cv.type.stripPis p.nP = some (bs, body)) :
    ∃ (pq : List (Expr .anon) × Expr .anon) (holes : List (Expr .anon)),
      openPisAtFvars p.nP cvTa0.type 0 = some pq ∧
      pq.1.length = p.nP ∧
      blockNestCtx (m := CheckM .anon) p cvTas find? = .ok (p.nestCtx pq.1 find?, holes) ∧
      nestHoles (p.nestCtx pq.1 find?) = some holes ∧
      holes.length = p.memberNames.length := by
  obtain ⟨fvs, body', hopen, hlen⟩ := openPisAtFvars_isSome_of_stripPis (d := 0) hstrip0
  have hmemInst : ∀ mm < p.memberNames.length,
      ∃ cv caps ty,
        find? (p.memberNames.getD mm default) = some (.indInfo cv caps) ∧
        instPisWith fvs cv.type = some ty := by
    intro mm hmm
    obtain ⟨cv, caps, bs, body, hfind, hstrip⟩ := hmem mm hmm
    rw [← hlen] at hstrip
    obtain ⟨ty, hinst⟩ := instPisWith_isSome_of_stripPis hstrip
    exact ⟨cv, caps, ty, hfind, hinst⟩
  obtain ⟨holes, hctx, hholes, hholesLen⟩ := blockNestCtx_ok hhead hopen hmemInst
  exact ⟨(fvs, body'), holes, hopen, hlen, hctx, hholes, hholesLen⟩

/-! ## Section 3: Uniform occurrence extraction (`check_uniform_occs` → `nestUniform_ok`) -/

private theorem stripPis_instantiateLevelParams :
    ∀ {n : Nat} {e : Expr .anon} {lps : List LevelParam} {us : List Level}
      {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis n = some (bs, body) →
      ∃ bs' body', (e.instantiateLevelParams lps us).stripPis n = some (bs', body')
  | 0, _, _, _, _, _, _ => ⟨[], _, rfl⟩
  | n + 1, .forallE dom b bm, lps, us, bs, body, h => by
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis n with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs', body', ih⟩ := stripPis_instantiateLevelParams (lps := lps) (us := us) hs
      exact ⟨(dom.instantiateLevelParams lps us,
        { pw := Level.substPW lps us bm.pw, display := bm.display }) :: bs', body',
        by simp [Expr.instantiateLevelParams, Expr.stripPis, ih]⟩
  | _ + 1, .bvar _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .fvar _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .sort _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .const _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .app _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lam _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .lit _, _, _, _, _, h => by simp [Expr.stripPis] at h
  | _ + 1, .proj _ _ _, _, _, _, _, h => by simp [Expr.stripPis] at h

theorem nestRootCanon_isSome_of_stripPis {ctx : NestCtx .anon} {cv : ConstantVal .anon}
    {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon}
    (hstrip : cv.type.stripPis ctx.nP = some (bs, body)) :
    ∃ crest, nestRootCanon ctx cv = some crest := by
  have hlen : (nestPhs (md := .anon) ctx.nP).length = ctx.nP := by
    simp [nestPhs]
  obtain ⟨bs', body', hstripL⟩ :=
    stripPis_instantiateLevelParams (lps := cv.levelParams) (us := ctx.lps.map .param) hstrip
  rw [← hlen] at hstripL
  obtain ⟨inst, hinst⟩ := instPisWith_isSome_of_stripPis hstripL
  exact ⟨inst.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP,
    by simp [nestRootCanon, nestCanonCrest, hinst]⟩

theorem nestUniformOk_of_uniform {ctx : NestCtx .anon} {cv : ConstantVal .anon}
    {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon}
    (hdoms : cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false)
    (hstrip : cv.type.stripPis ctx.nP = some (bs, body))
    (hcrest : ∀ crest, nestRootCanon ctx cv = some crest → crest.nestOcc ctx.names 0 0 = false) :
    nestUniformOk ctx cv = true := by
  obtain ⟨crest, hrc⟩ := nestRootCanon_isSome_of_stripPis (ctx := ctx) hstrip
  have hocc := hcrest crest hrc
  simp [nestUniformOk, hdoms, hrc, hocc]

/-- Connects observed `check_uniform_occs` traces (one per constructor) to `nestUniform = .ok ()`. -/
theorem extract_nestUniform_ok {ctx : NestCtx .anon}
    {ctorss : List (List (ConstantVal .anon × Nat))}
    {members nl np : SV}
    (htraces : ∀ cs ∈ ctorss, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) :
    nestUniform (m := CheckM .anon) ctx ctorss = .ok () := by
  apply nestUniform_ok
  intro cs hcs c hc
  obtain ⟨_, _, _, _, _, hdoms, ⟨bs, body, hstrip⟩, hcrest⟩ := htraces cs hcs c hc
  exact nestUniformOk_of_uniform hdoms hstrip hcrest

/-! ## Section 4: Positivity extraction (`PosAugTrace` / `PosFieldsTrace` → `PosFieldOk` / `FieldsPosOk` / `CtorsPosOk` / `checkBlockPositivity_ok`) -/

/-- Semantic correspondence linking each branch of an observed `PosAugTrace` to the
`oracleOps T` / `NestCtx` invariants required by `PosFieldOk`. -/
inductive PosAugSemantic (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (env : Env .anon) (ctx : NestCtx .anon)
    (prog : List (NestHole .anon)) (active : List (NestKey .anon))
    (calls : List (Call F)) (rc blocks : SV) :
    ∀ {d : Nat} {types dom nonOrd : SV} {h h' : Heap F},
      PosAugTrace calls rc blocks d types dom nonOrd h h' → Nat → Nat → Expr .anon → Prop where
  | free {types dom : SV} {h h' : Heap F}
      {hzero : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h (.field 0) h'}
      {dep kb : Nat} {e w : Expr .anon}
      (hwhnf : (oracleOps T).whnf env dep e = .ok w)
      (hfree : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      PosAugSemantic eqLvl T env ctx prog active calls rc blocks (.free hzero) dep kb e
  | whnfFree {types dom v₁ wv : SV} {h h₁ h₂ h' : Heap F}
      {hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁}
      {hne : v₁ ≠ .field 0}
      {hwh : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂}
      {hw : ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ (.field 0) h'}
      {dep kb : Nat} {e w : Expr .anon}
      (hwhnf : (oracleOps T).whnf env dep e = .ok w)
      (hfree : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
      PosAugSemantic eqLvl T env ctx prog active calls rc blocks (.whnfFree hdom hne hwh hw) dep kb e
  | pi {d : Nat} {types dom nonOrd v₁ wv v₂ idom ibody bi : SV} {h h₁ h₂ h₃ h₄ h₅ h' : Heap F}
      {hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁}
      {hne₁ : v₁ ≠ .field 0}
      {hwh : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂}
      {hw : ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃}
      {hne₂ : v₂ ≠ .field 0}
      {hload : loadValue h₃ wv = .ok (.construct "KernelTypes::KExprNode" "Forall" [idom, ibody, bi])}
      {hidom : ObservedIn calls "KernelCheck::expr_mentions_block" [idom, blocks] h₃ (.field 0) h₄}
      {hcons : h₅ = h₄ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [idom, types]]}
      {hrec : PosAugTrace calls rc blocks d
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₄.length) ibody nonOrd h₅ h'}
      {dep kb : Nat} {e a b : Expr .anon} {bm : BinderMeta}
      (hwhnf : (oracleOps T).whnf env dep e = .ok (.forallE a b bm))
      (hocc : (Expr.forallE a b bm).nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (ha : a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
      (hsemRec : PosAugSemantic eqLvl T env ctx prog active calls rc blocks hrec (dep + 1) (kb + 1)
        (b.instantiate1 (.fvar dep a))) :
      PosAugSemantic eqLvl T env ctx prog active calls rc blocks
        (.pi hdom hne₁ hwh hw hne₂ hload hidom hcons hrec) dep kb e
  | memberApp {types dom v₁ wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        tlen r : SV} {h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h' : Heap F}
      {hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁}
      {hne₁ : v₁ ≠ .field 0}
      {hwh : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂}
      {hw : ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃}
      {hne₂ : v₂ ≠ .field 0}
      {hloadW : loadValue h₃ wv = .ok wn}
      {hnotPiV : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs}
      {hspine : ObservedIn calls "KernelTypes::collect_spine" [wv] h₃ (.tuple [head, args]) h₄}
      {hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us])}
      {hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅}
      {hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx])}
      {hmem : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ (.field 1) h₆}
      {hlen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [types] h₆ tlen h₇}
      {hvalid : ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, args, blocks, tlen] h₇ r h'}
      {dep kb i : Nat} {e w ty : Expr .anon} {hole : NestHole .anon}
      (hwhnf : (oracleOps T).whnf env dep e = .ok w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hnotPi : ∀ a b bm, w ≠ .forallE a b bm)
      (hfn : w.getAppFn = .fvar i ty)
      (hhole : nestHoleAt ctx prog i = some hole)
      (hargsFree : w.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true)
      (harity : w.getAppArgs.length + hole.key.ds.length = nestArity ctx hole.key.cname) :
      PosAugSemantic eqLvl T env ctx prog active calls rc blocks
        (.memberApp hdom hne₁ hwh hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hmem hlen hvalid)
        dep kb e
  | contApp {types dom v₁ wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
        vmem alen dropped np classes : SV} {h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h' : Heap F}
      {hdom : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h v₁ h₁}
      {hne₁ : v₁ ≠ .field 0}
      {hwh : ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂}
      {hw : ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃}
      {hne₂ : v₂ ≠ .field 0}
      {hloadW : loadValue h₃ wv = .ok wn}
      {hnotPiV : ∀ vs : List SV, vs.length = 3 → wn ≠ .construct "KernelTypes::KExprNode" "Forall" vs}
      {hspine : ObservedIn calls "KernelTypes::collect_spine" [wv] h₃ (.tuple [head, args]) h₄}
      {hloadH : loadValue h₄ head = .ok (.construct "KernelTypes::KExprNode" "Const" [caddr, us])}
      {hci : ObservedIn calls "Ingress::get_ci" [caddr] h₄ ptr h₅}
      {hloadCi : loadValue h₅ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx])}
      {hnotMemV : ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₅ vmem h₆}
      {hvmem : vmem ≠ .field 1}
      {halen : ObservedIn calls Names.«Lists::length<&KernelTypes::KExprNode>» [args] h₆ alen h₇}
      {hge : ObservedIn calls "UInt32::less_than_fields" [alen, cnp] h₇ (.field 0) h₈}
      {hdrop : ObservedIn calls Names.«Lists::drop<&KernelTypes::KExprNode>» [args, cnp] h₈ dropped h₉}
      {hidxFreeV : ObservedIn calls "KernelCheck::list_any_mentions_block" [dropped, blocks] h₉ (.field 0) h₁₀}
      {hauxCont : AuxContIn calls types args cnp caddr us np classes h₁₀ h'}
      {dep kb nPc nIdx : Nat} {e w ctyE : Expr .anon} {n : Key .anon} {usE : List Level}
      {ctors : List (ConstantVal .anon × Nat)}
      (hwhnf : (oracleOps T).whnf env dep e = .ok w)
      (hocc : w.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true)
      (hnotPi : ∀ a b bm, w ≠ .forallE a b bm)
      (hfn : w.getAppFn = .const n usE)
      (hnotMem : ctx.names.contains n = false)
      (hcont : nestContainer ctx n = some (nPc, ctors))
      (hres : nestCtorsResolved ctx.find? n = true)
      (hlen : nPc ≤ w.getAppArgs.length)
      (hidxFree : (w.getAppArgs.drop nPc).all
        (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) = true)
      (hquot : n ≠ quotName)
      (hparamScope : (w.getAppArgs.take nPc).all
        (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) = true)
      (hinst : nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt prog.length)
        ⟨n, usE, w.getAppArgs.take nPc⟩ = .ok (nIdx, ctyE))
      (hfull : w.getAppArgs.length = nPc + nIdx)
      (hkey : ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) env ctx fuel₀ prog active n usE
        (w.getAppArgs.take nPc) nPc ctyE) :
      PosAugSemantic eqLvl T env ctx prog active calls rc blocks
        (.contApp hdom hne₁ hwh hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hnotMemV hvmem
          halen hge hdrop hidxFreeV hauxCont)
        dep kb e

theorem posFieldOk_of_posAugTrace {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon}
    {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {calls : List (Call F)} {rc blocks types dom nonOrd : SV} {d : Nat} {h h' : Heap F}
    {tr : PosAugTrace calls rc blocks d types dom nonOrd h h'}
    {dep kb : Nat} {e : Expr .anon}
    (hsem : PosAugSemantic eqLvl T env ctx prog active calls rc blocks tr dep kb e) :
    ∃ fuel₀ : Nat, ∀ {fuel : Nat}, fuel₀ ≤ fuel →
      ∃ k nf, PosFieldOk eqLvl (oracleOps T) env ctx fuel prog active dep kb e k nf := by
  induction hsem with
  | free hwhnf hfree =>
    refine ⟨1, fun {fuel} hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' => exact ⟨_, _, .const hwhnf hfree⟩
  | whnfFree hwhnf hfree =>
    refine ⟨1, fun {fuel} hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' => exact ⟨_, _, .const hwhnf hfree⟩
  | pi hwhnf hocc ha _ ih =>
    obtain ⟨f₀, ih⟩ := ih
    refine ⟨f₀ + 1, fun {fuel} hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' =>
      obtain ⟨k, nb, hrec⟩ := ih (Nat.le_of_succ_le_succ hfuel)
      exact ⟨k, _, .pi hwhnf hocc ha hrec⟩
  | memberApp hwhnf hocc hnotPi hfn hhole hargsFree harity =>
    refine ⟨1, fun {fuel} hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' => exact ⟨_, _, .holeApp hwhnf hocc hnotPi hfn hhole hargsFree harity⟩
  | contApp hwhnf hocc hnotPi hfn hnotMem hcont hres hlen hidxFree hquot hparamScope hinst hfull hkey =>
    obtain ⟨f₀, hkey⟩ := hkey
    refine ⟨f₀ + 1, fun {fuel} hfuel => ?_⟩
    cases fuel with
    | zero => omega
    | succ fuel' =>
      exact ⟨_, _, .contApp hwhnf hocc hnotPi hfn hnotMem hcont hres hlen hidxFree hquot
        hparamScope hinst hfull (hkey.mono_fuel (Nat.le_of_succ_le_succ hfuel))⟩

/-- Semantic correspondence along `nF` fields of an observed `PosFieldsTrace` into `FieldsPosOk`. -/
inductive PosFieldsSemantic (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (env : Env .anon) (ctx : NestCtx .anon)
    (prog : List (NestHole .anon)) (active : List (NestKey .anon))
    (calls : List (Call F)) (rc blocks : SV) (base : Nat) :
    ∀ {types ty : SV} {h h' : Heap F},
      PosFieldsTrace calls rc blocks types ty h h' → Nat → Nat → Expr .anon → Prop where
  | zero {types ty : SV} {h h' : Heap F} {tr : PosFieldsTrace calls rc blocks types ty h h'}
      {j : Nat} {cur : Expr .anon} :
      PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base tr 0 j cur
  | succ {d : Nat} {nonOrd types ty dom body bi : SV} {h h₁ h₂ h₃ h' : Heap F}
      {hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Forall" [dom, body, bi])}
      {haug : PosAugTrace calls rc blocks d types dom nonOrd h h₁}
      {hnonOrd : (nonOrd = .field 0 ∧ h₂ = h₁) ∨
        (nonOrd ≠ .field 0 ∧
          ObservedIn calls "KernelSubst::expr_has_bvar_at" [body, .field 0] h₁ (.field 0) h₂)}
      {hcons : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [dom, types]]}
      {hrest : PosFieldsTrace calls rc blocks
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) body h₃ h'}
      {nF j : Nat} {a b : Expr .anon} {bm : BinderMeta}
      (hdom : PosAugSemantic eqLvl T env ctx prog active calls rc blocks haug (base + j) 0 a)
      (htail : PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base hrest nF (j + 1)
        (b.instantiate1 (.fvar (base + j) a))) :
      PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base
        (.forallE hload haug hnonOrd hcons hrest) (nF + 1) j (.forallE a b bm)
  | skipLet {types ty lt v b b' : SV} {h h₁ h' : Heap F}
      {hload : loadValue h ty = .ok (.construct "KernelTypes::KExprNode" "Let" [lt, v, b])}
      {hinst : ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁}
      {hrest : PosFieldsTrace calls rc blocks types b' h₁ h'}
      {nF j : Nat} {cur : Expr .anon}
      (htail : PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base hrest nF j cur) :
      PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base
        (.letE hload hinst hrest) nF j cur

theorem fieldsPosOk_of_posFieldsTrace {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon}
    {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {calls : List (Call F)} {rc blocks : SV} {base nF j : Nat} {types ty : SV} {h h' : Heap F}
    {tr : PosFieldsTrace calls rc blocks types ty h h'} {cur : Expr .anon}
    (hsem : PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks base tr nF j cur) :
    ∃ fuel₀ : Nat, ∀ {fuel : Nat}, fuel₀ ≤ fuel →
      ∃ ks nds res, FieldsPosOk eqLvl (oracleOps T) env ctx fuel prog active base nF j cur ks nds res := by
  induction hsem with
  | zero => exact ⟨0, fun _ => ⟨[], [], _, .nil⟩⟩
  | succ hdom _ ih =>
    obtain ⟨f₁, hf₁⟩ := posFieldOk_of_posAugTrace hdom
    obtain ⟨f₂, hf₂⟩ := ih
    refine ⟨max f₁ f₂, fun hle => ?_⟩
    obtain ⟨k, nd, hfield⟩ := hf₁ (Nat.le_trans (Nat.le_max_left _ _) hle)
    obtain ⟨ks, nds, res, hrest⟩ := hf₂ (Nat.le_trans (Nat.le_max_right _ _) hle)
    exact ⟨k :: ks, (nd, _) :: nds, res, .cons hfield hrest⟩
  | skipLet _ ih => exact ih

theorem ctorsPosOk_of_posFieldsTraces {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon}
    {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {hi : Nat} {us : List Level} {ds : List (Expr .anon)}
    {names : List (Key .anon)} {holes : List (Expr .anon)}
    {calls : List (Call F)} {rc : SV} :
    ∀ (cs : List (ConstantVal .anon × Nat)),
      (∀ c ∈ cs,
        LevelParam.nodup c.1.levelParams = true ∧
        ∃ blocks crest ty u types tyV h h', ∃ tr : PosFieldsTrace calls rc blocks types tyV h h',
          nestCrest names us ds holes (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest ∧
          (oracleOps T).inferType env hi crest = .ok ty ∧
          (oracleOps T).ensureSort env hi ty = .ok u ∧
          PosFieldsSemantic eqLvl T env ctx prog active calls rc blocks hi tr c.2 0 crest ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) env ctx fuel prog active hi c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds hi cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) = true) →
      ∃ (Fmin : Nat) (os : List (List NestFieldKind × Expr .anon)),
        os.length = cs.length ∧
        ∀ (fuelOf : Expr .anon → Nat), (∀ e, Fmin ≤ fuelOf e) →
          CtorsPosOk eqLvl (oracleOps T) env ctx fuelOf prog active hi us ds names holes cs os
  | [], _ => ⟨0, [], rfl, fun _ _ => .nil⟩
  | (cv, nF) :: cs, hall => by
    obtain ⟨hnodup, _, crest, ty, u, _, _, _, _, tr, hcrest, hinf, hsort, hsem, hpost⟩ :=
      hall (cv, nF) List.mem_cons_self
    obtain ⟨f₀, hf₀⟩ := fieldsPosOk_of_posFieldsTrace hsem
    obtain ⟨ks, nds, cur, hfields0⟩ := hf₀ (Nat.le_refl f₀)
    obtain ⟨horder, hhead, hresArgs⟩ := hpost f₀ ks nds cur hfields0
    obtain ⟨fTail, os, hlen, hrest⟩ :=
      ctorsPosOk_of_posFieldsTraces cs fun c hc => hall c (List.mem_cons_of_mem _ hc)
    refine ⟨max f₀ fTail, (ks, closeTelescope nds hi cur) :: os, by simp [hlen],
      fun fuelOf hfuel => ?_⟩
    exact .cons hnodup hcrest hinf hsort
      (hfields0.mono_fuel (Nat.le_trans (Nat.le_max_left _ _) (hfuel crest)))
      horder hhead hresArgs
      (hrest fuelOf fun e => Nat.le_trans (Nat.le_max_right _ _) (hfuel e))

private theorem ctorsPosOk_all_of_posFieldsTraces {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env : Env .anon}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} {calls : List (Call F)} {rc : SV} :
    ∀ (ctorss : List (List (ConstantVal .anon × Nat))),
      (∀ cs ∈ ctorss, ∀ c ∈ cs,
        LevelParam.nodup c.1.levelParams = true ∧
        ∃ blocks crest ty u types tyV h h', ∃ tr : PosFieldsTrace calls rc blocks types tyV h h',
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
          (oracleOps T).inferType env (ctx.hiAt 0) crest = .ok ty ∧
          (oracleOps T).ensureSort env (ctx.hiAt 0) ty = .ok u ∧
          PosFieldsSemantic eqLvl T env ctx [] [] calls rc blocks (ctx.hiAt 0) tr c.2 0 crest ∧
          ∀ fuel ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) env ctx fuel [] [] (ctx.hiAt 0) c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) →
      ∃ (Fmin : Nat) (outss : List (List (List NestFieldKind × Expr .anon))),
        ctorss.length = outss.length ∧
        ∀ (fuelOf : Expr .anon → Nat), (∀ e, Fmin ≤ fuelOf e) →
          ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
            ctorss[m]? = some cs → outss[m]? = some os →
            cs.length = os.length ∧
            CtorsPosOk eqLvl (oracleOps T) env ctx fuelOf [] [] (ctx.hiAt 0)
              (ctx.lps.map .param) ctx.params ctx.names holes cs os
  | [], _ => ⟨0, [], rfl, fun _ _ _ _ _ h _ => by simp at h⟩
  | cs :: css, hall => by
    obtain ⟨f0, os, hlen0, h0⟩ := ctorsPosOk_of_posFieldsTraces (eqLvl := eqLvl)
      (T := T) (env := env) (ctx := ctx)
      (prog := []) (active := []) (hi := ctx.hiAt 0)
      (us := ctx.lps.map .param) (ds := ctx.params) (names := ctx.names) (holes := holes)
      (calls := calls) (rc := rc) cs (hall cs List.mem_cons_self)
    obtain ⟨fTail, oss, hlenTail, htail⟩ := ctorsPosOk_all_of_posFieldsTraces css
      fun cs' hcs' => hall cs' (List.mem_cons_of_mem _ hcs')
    refine ⟨max f0 fTail, os :: oss, by simp [hlenTail], fun fuelOf hfuel m cs' os' hcs' hos' => ?_⟩
    cases m with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hcs' hos'
      subst hcs' hos'
      exact ⟨hlen0.symm, h0 fuelOf fun e => Nat.le_trans (Nat.le_max_left _ _) (hfuel e)⟩
    | succ m =>
      simp only [List.getElem?_cons_succ] at hcs' hos'
      exact htail fuelOf (fun e => Nat.le_trans (Nat.le_max_right _ _) (hfuel e)) m cs' os' hcs' hos'

theorem extract_checkBlockPositivity_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon}
    {find? : Key .anon → Option (ConstantInfo .anon)} {p : BlockParts .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {calls : List (Call F)} {rc members nl np : SV}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (hunifTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
        c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false))
    (hposTraces : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ blocks crest ty u types tyV h h', ∃ tr : PosFieldsTrace calls rc blocks types tyV h h',
        nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
          (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
        (oracleOps T).inferType env₁ (ctx.hiAt 0) crest = .ok ty ∧
        (oracleOps T).ensureSort env₁ (ctx.hiAt 0) ty = .ok u ∧
        PosFieldsSemantic eqLvl T env₁ ctx [] [] calls rc blocks (ctx.hiAt 0) tr c.2 0 crest ∧
        ∀ fuel ks nds cur,
          FieldsPosOk eqLvl (oracleOps T) env₁ ctx fuel [] [] (ctx.hiAt 0) c.2 0 crest ks nds cur →
          (((List.range c.2).any fun i =>
            ks.getD i .ordinary != .ordinary &&
            structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
          nestResHead cur = true ∧
          cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true)
    (hsorts : ∀ (rootFuel : Expr .anon → Nat)
        (outss : List (List (List NestFieldKind × Expr .anon))),
      ctorsAs.length = outss.length →
      (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
        ctorsAs[m]? = some cs → outss[m]? = some os →
        CtorsPosOk eqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
          (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
      ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
        ctorsAs[m]? = some cs →
        ∀ (os : List (List NestFieldKind × Expr .anon)),
          outss[m]? = some os →
          ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
          ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
            o.2.allLevelParamsDefined ctx.lps = true ∧
            ∃ xq : List (Expr .anon) × Expr .anon,
              openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
              ∀ j < c.2, ∃ fv ty u,
                xq.1[j]? = some fv ∧
                (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
                ((Level.isEquiv ctx.sort .zero == some true) = false →
                  ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∃ (rootFuel : Expr .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon))) (pos : NestState .anon),
      checkBlockPositivityAt eqLvl rootFuel (oracleOps T) env₁ find? p cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      pos.active = [] := by
  have hunif : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, nestUniformOk ctx c.1 = true := by
    intro cs hcs c hc
    obtain ⟨_, _, _, _, _, hdoms, ⟨bs, body, hstrip⟩, hcrest⟩ := hunifTraces cs hcs c hc
    exact nestUniformOk_of_uniform hdoms hstrip hcrest
  obtain ⟨Fmin, outss, hlen, hrootAll⟩ :=
    ctorsPosOk_all_of_posFieldsTraces (eqLvl := eqLvl) (T := T) (env := env₁)
      (ctx := ctx) (holes := holes) (calls := calls) (rc := rc) ctorsAs hposTraces
  let rootFuel : Expr .anon → Nat := fun _ => Fmin
  have hroot := hrootAll rootFuel (fun _ => Nat.le_refl Fmin)
  obtain ⟨pos, hpos, hact⟩ := checkBlockPositivity_ok (eqLvl := eqLvl) (rootFuel := rootFuel)
    (T := T) (env₁ := env₁) (find? := find?)
    (p := p) (cvTas := cvTas) (ctorsAs := ctorsAs) (ctx := ctx) (holes := holes) (outss := outss)
    hctx hunif hlen
    (fun m cs os hcs hos => (hroot m cs os hcs hos).2)
    (fun m cs os hcs hos =>
      ⟨(hroot m cs os hcs hos).1,
        fun i c o hc ho =>
          hsorts rootFuel outss hlen (fun m' cs' os' hcs' hos' => (hroot m' cs' os' hcs' hos').2)
            m cs hcs os hos i c hc o ho⟩)
  exact ⟨rootFuel, outss, pos, hpos, hact⟩

/-! ## Section 5: `ClassMajorOk` and `checkBlockClasses_ok` extraction -/

private theorem findIdx?_go_eq_some_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (t : Nat) (x : α),
      xs.Nodup → xs[t]? = some x → xs.findIdx? (· == x) = some t
  | [], _, _, _, h => by simp at h
  | a :: xs, 0, x, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [List.findIdx?_cons]
  | a :: xs, t + 1, x, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    obtain ⟨haNotIn, hndTail⟩ := List.nodup_cons.mp hnd
    have hne : a ≠ x := fun heq => haNotIn (heq ▸ List.mem_of_getElem? h)
    have hbeq : (a == x) = false := beq_false_of_ne hne
    have ih := findIdx?_go_eq_some_of_nodup xs t x hndTail h
    simp [List.findIdx?_cons, hbeq, ih]

private theorem findIdx?_eq_none_of_not_mem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (x : α), x ∉ xs → xs.findIdx? (· == x) = none
  | [], _, _ => rfl
  | a :: xs, x, hnot => by
    have hne : a ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
    have hbeq : (a == x) = false := beq_false_of_ne hne
    have hnotTail : x ∉ xs := fun hx => hnot (List.mem_cons_of_mem _ hx)
    simp [List.findIdx?_cons, hbeq, findIdx?_eq_none_of_not_mem xs x hnotTail]

theorem classMajorOk_member_of_prefix {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} {t : Nat} {ms : MemberShape .anon}
    {ctorsA : List (ConstantVal .anon × Nat)}
    (hnd : p.memberNames.Nodup)
    (hat : p.memberNames[t]? = some key.ind)
    (hms : p.members[t]? = some ms)
    (hctors : ctorsAs[t]? = some ctorsA)
    (hlvls : key.lvls = p.lps.map .param)
    (hds : key.ds.take p.nP = params.take p.nP) :
    ClassMajorOk eqLvl T env₁ p ctorsAs params key :=
  .member (findIdx?_go_eq_some_of_nodup p.memberNames t key.ind hnd hat) hms hctors hlvls hds

theorem classMajorOk_outside_of_auxClass {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p : BlockShape .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} {nPc : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
    {rc block paramsV blockLevelV entries : SV} {h h' : Heap F}
    (_htr : AuxClassesTrace rc block paramsV blockLevelV entries h h')
    (hnotMem : key.ind ∉ p.memberNames)
    (hquot : key.ind ≠ quotName)
    (hctors : targetCtorsOf (mkFEnv env₁) key.ind = some (nPc, ctors))
    (hres : nestCtorsResolved env₁.find? key.ind = true)
    (hlen : (key.ds.take nPc).length = nPc)
    (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p.memberNames 0 0) = true)
    (hfind : env₁.find? key.ind = some (.indInfo cvI capsI))
    (hinst : instPisWith (key.ds.take nPc) (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sI)
    (hequiv : eqLvl sI p.resSort = .ok true)
    (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer env₁ p.nP x t)
    (happInf : ∃ t, rulesJ.infer env₁ p.nP (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
    ClassMajorOk eqLvl T env₁ p ctorsAs params key :=
  .outside (findIdx?_eq_none_of_not_mem p.memberNames key.ind hnotMem)
    hquot hctors hres hlen hscope hnest hfind hinst hsort hequiv hpinInf happInf

private theorem filter_prefix_member_len {names : List (Key .anon)} (hnd : names.Nodup) :
    ∀ (xs : List (ClassKey .anon)) (base t : Nat),
      (∀ (j : Nat) (k : ClassKey .anon), xs[j]? = some k → names[base + j]? = some k.ind) →
      (xs.filter fun k => names.findIdx? (· == k.ind) == some t).length =
        if base ≤ t ∧ t < base + xs.length then 1 else 0
  | [], _, _, _ => by simp
  | k :: xs, base, t, hbase => by
    have h0 : names[base]? = some k.ind := by simpa using hbase 0 k rfl
    have hidx0 : names.findIdx? (· == k.ind) = some base :=
      findIdx?_go_eq_some_of_nodup names base k.ind hnd h0
    have htail := filter_prefix_member_len hnd xs (base + 1) t fun j k' hj => by
      have := hbase (j + 1) k' (by simpa using hj)
      rwa [show base + (j + 1) = (base + 1) + j by omega] at this
    by_cases hEq : base = t
    · subst hEq
      have hcond1 : (names.findIdx? (· == k.ind) == some base) = true := by simp [hidx0]
      simp [hcond1, htail]
    · have hcond1 : (names.findIdx? (· == k.ind) == some t) = false := by
        rw [hidx0]; simp [hEq]
      simp only [List.filter_cons, hcond1, Bool.false_eq_true, ↓reduceIte, htail]
      by_cases hrange : base + 1 ≤ t ∧ t < base + 1 + xs.length
      · rw [ite_eq_left hrange, ite_eq_left (by simp; omega)]
      · rw [ite_eq_right hrange, ite_eq_right (by simp; omega)]

theorem memberCount_one_of_prefix_classes {p : BlockShape .anon} {ks : List (ClassKey .anon)}
    (hnd : p.memberNames.Nodup)
    (hlen : p.k ≤ ks.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p.k → ks[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ ks.drop p.k, k.ind ∉ p.memberNames) :
    ∀ t < p.k,
      (ks.filter fun k => p.memberNames.findIdx? (· == k.ind) == some t).length = 1 := by
  intro t ht
  have hsplit : ks = ks.take p.k ++ ks.drop p.k := (List.take_append_drop p.k ks).symm
  have hdrop : (ks.drop p.k).filter (fun k => p.memberNames.findIdx? (· == k.ind) == some t) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    rw [findIdx?_eq_none_of_not_mem p.memberNames k.ind (hsuff k hk)]
    simp
  have htakeLen : (ks.take p.k).length = p.k := by simp [Nat.min_eq_left hlen]
  have htake := filter_prefix_member_len hnd (ks.take p.k) 0 t fun j k hj => by
    have hlt : j < p.k := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    rw [List.getElem?_take_of_lt hlt] at hj
    simpa using hpref j k hlt hj
  rw [htakeLen] at htake
  have hcond : 0 ≤ t ∧ t < 0 + p.k := by omega
  rw [ite_eq_left hcond] at htake
  rw [hsplit, List.filter_append, hdrop, List.append_nil, htake]

theorem extract_checkBlockClasses_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {p : BlockShape .anon}
    {params : List (Expr .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rd : ClassRead .anon}
    (hnd : p.memberNames.Nodup)
    (hread : classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs = some rd)
    (hkeyScope : ∀ k ∈ rd.classes,
      ((classKeyCanon params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) = true)
    (hkeyAnnot : ∀ k ∈ rd.classes, ∀ x ∈ (classKeyCanon params k).ds,
      ∃ x', rulesJ.annot env₁ p.nP x x')
    (hlen : p.k ≤ rd.classes.length)
    (hpref : ∀ (t : Nat) (k : ClassKey .anon), t < p.k → rd.classes[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuff : ∀ k ∈ rd.classes.drop p.k, k.ind ∉ p.memberNames)
    (hmajor : ∀ k ∈ rd.classes, ∀ ds' : List (Expr .anon),
      (classKeyCanon params k).ds.mapM ((oracleOps T).annotate env₁ p.nP) = .ok ds' →
      ClassMajorOk eqLvl T env₁ p ctorsAs params { classKeyCanon params k with ds := ds' }) :
    ∃ Ms : List (TargetMajor .anon),
      checkBlockClassesAt eqLvl (oracleOps T) (mkFEnv env₁) env₁ p params ctorsAs = .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      ∀ (i : Nat) (k : ClassKey .anon), rd.classes[i]? = some k →
        ∃ M, Ms[i]? = some M ∧ M.ind = k.ind ∧ M.lvls = k.lvls ∧
          M.member = p.memberNames.findIdx? (· == k.ind) :=
  checkBlockClasses_ok hread hkeyScope hkeyAnnot hmajor
    (memberCount_one_of_prefix_classes hnd hlen hpref hsuff)

/-! ## Section 6: `ContKeyOk`, `nestSeeds_classSeeds_ok`, and `checkBlockPositivity_memberFree` extraction -/

theorem contKeyOk_of_auxCtorsTrace {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env : Env .anon} {ctx : NestCtx .anon}
    {prog : List (NestHole .anon)} {active : List (NestKey .anon)}
    {n : Key .anon} {us : List Level} {ds : List (Expr .anon)} {nPc : Nat}
    {cty tyInf : Expr .anon}
    {grp : List (Key .anon × Expr .anon)} {ctors : List (ConstantVal .anon × Nat)}
    {calls : List (Call F)} {rc block paramsV argsV levelsV levelV ownerV slotV countV jV : SV}
    {h h' : Heap F} {blocks : SV}
    (_hauxCtors : AuxCtorsTrace rc block paramsV argsV levelsV levelV ownerV slotV countV jV h h')
    (hnotAct : active.contains ⟨n, us, ds⟩ = false)
    (hgrow : nestGrowGroupAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt (nestWalkStack ctx prog ds).length)
      us ds (nestFrameMates ctx n) [(n, cty)] = .ok grp)
    (hinf : (oracleOps T).inferType env (ctx.hiAt (nestWalkStack ctx prog ds).length)
      (Expr.mkAppN (.const (grp.headD default).1 us) ds) = .ok tyInf)
    (hctors : nestGroupCtors (m := CheckM .anon) ctx nPc (grp.map (·.1)) = .ok ctors)
    (hposTraces : ∀ c ∈ ctors,
      LevelParam.nodup c.1.levelParams = true ∧
      let prog' := (grp.mapIdx fun _ (c', _) =>
        ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
        ++ nestWalkStack ctx prog ds
      let active' := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active
      let hi' := ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length
      let holes' := grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx prog ds).length + i) ty
      ∃ crest ty u types tyV hc hc', ∃ tr : PosFieldsTrace calls rc blocks types tyV hc hc',
        nestCrest (grp.map (·.1)) us ds holes'
          (c.1.type.instantiateLevelParams c.1.levelParams us) = some crest ∧
        (oracleOps T).inferType env hi' crest = .ok ty ∧
        (oracleOps T).ensureSort env hi' ty = .ok u ∧
        PosFieldsSemantic eqLvl T env ctx prog' active' calls rc blocks hi' tr c.2 0 crest ∧
        ∀ fuel ks nds cur,
          FieldsPosOk eqLvl (oracleOps T) env ctx fuel prog' active' hi' c.2 0 crest ks nds cur →
          (((List.range c.2).any fun i =>
            ks.getD i .ordinary != .ordinary &&
            structUsedLater (closeTelescope nds hi' cur) 0 i) = false) ∧
          nestResHead cur = true ∧
          cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi') = true) :
    ∃ fuel : Nat, ContKeyOk eqLvl (oracleOps T) env ctx fuel prog active n us ds nPc cty := by
  obtain ⟨Fmin, outs, _, hwalk⟩ := ctorsPosOk_of_posFieldsTraces (eqLvl := eqLvl)
    (T := T) (env := env) (ctx := ctx)
    (prog := (grp.mapIdx fun _ (c', _) =>
      ({ key := ⟨c', us, ds⟩, base := ctx.hiAt (nestWalkStack ctx prog ds).length } : NestHole .anon)).reverse
      ++ nestWalkStack ctx prog ds)
    (active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey .anon)) ++ active)
    (hi := ctx.hiAt (nestWalkStack ctx prog ds).length + grp.length)
    (us := us) (ds := ds) (names := grp.map (·.1))
    (holes := grp.mapIdx fun i (_, ty) => Expr.fvar (ctx.hiAt (nestWalkStack ctx prog ds).length + i) ty)
    (calls := calls) (rc := rc) ctors (fun c hc => by
      obtain ⟨hnd, crest, ty, u, types, tyV, hc0, hc', tr, h1, h2, h3, h4, h5⟩ := hposTraces c hc
      exact ⟨hnd, blocks, crest, ty, u, types, tyV, hc0, hc', tr, h1, h2, h3, h4, h5⟩)
  exact ⟨Fmin, .mk hnotAct hgrow hinf hctors (hwalk (fun _ => Fmin) (fun _ => Nat.le_refl Fmin))⟩

theorem extract_nestSeeds_classSeeds_ok {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {holes : List (Expr .anon)} {Ms : List (TargetMajor .anon)} {pos : NestState .anon}
    {rc block paramsV blockLevelV entries : SV} {h h' : Heap F}
    (_haux : AuxClassesTrace rc block paramsV blockLevelV entries h h')
    (hact : pos.active = [])
    (houtside : ∀ M ∈ Ms, M.member = none →
      let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
      ∃ cvC capsC ty sL F,
        ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
        s.1.lvls.length = cvC.levelParams.length ∧
        (cvC.type.stripPis s.1.ds.length).isSome = true ∧
        instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
        ty.piBinders.2 = .sort sL ∧
        ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
        eqLvl sL ctx.sort = .ok true ∧
        ContKeyOk eqLvl (oracleOps T) env₁ ctx F
          [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) :
    ∃ (seedFuel : NestKey .anon → Nat) (st' : NestState .anon),
      nestSeedsAt eqLvl seedFuel (oracleOps T) env₁ ctx (classSeeds ctx holes Ms) pos = .ok st' ∧
      st'.active = [] := by
  apply nestSeeds_classSeeds_exists_fuel hact
  intro M hM hmem
  obtain ⟨cvC, capsC, ty, sL, F, hfind, hlvls, hstrip, hinst, hsort, hidxFree, hequiv, hkey⟩ :=
    houtside M hM hmem
  exact ⟨ty.piBinders.1.length, ty, F,
    nestInstType_ok hfind hlvls hstrip hinst hsort hidxFree hequiv, hkey⟩

theorem extract_checkBlockPositivity_memberFree {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {T : OracleTables} {env₁ : Env .anon}
    {find? : Key .anon → Option (ConstantInfo .anon)} {p : BlockParts .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {pos : NestState .anon}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas find? = .ok (ctx, holes))
    (hpos : checkBlockPositivityAt eqLvl rootFuel (oracleOps T) env₁ find? p cvTas ctorsAs = .ok (kinds, nfs, pos))
    (hwhnf : ∀ d e w, (oracleOps T).whnf env₁ d e = .ok w →
      e.occDeep p.memberNames = false → w.occDeep p.memberNames = false)
    (hlen : ctx.params.length = ctx.nP)
    (hparams : ∀ x ∈ ctx.params, x.occDeep p.memberNames = false)
    (hholes : ∀ x ∈ holes, x.occDeep p.memberNames = false)
    (hctors : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false) :
    Inductives.Gate.memberFree p.memberNames nfs.flatten = .ok :=
  checkBlockPositivity_memberFree hctx hpos hwhnf hlen hparams hholes hctors

/-! ## Axiom audit -/

#guard_kernel_axioms IxVM_A.Ordinary.AuxContIn.heap_extends [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosAugTraceAt.toPosAugTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.PosFieldsTraceAt.toPosFieldsTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_pos_aug_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_pos_aug [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_pos_fields_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_pos_fields [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_modeled_positivity [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_uniform_occs [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_nested_aux [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_auxiliary_ctors [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_check_auxiliary_classes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkedFamily_extract_nestedAux_and_auxClasses [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_blockNestCtx_ok [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestRootCanon_isSome_of_stripPis [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestUniformOk_of_uniform [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_nestUniform_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posFieldOk_of_posAugTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldsPosOk_of_posFieldsTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ctorsPosOk_of_posFieldsTraces [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_checkBlockPositivity_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_member_of_prefix [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classMajorOk_outside_of_auxClass [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memberCount_one_of_prefix_classes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_checkBlockClasses_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.contKeyOk_of_auxCtorsTrace [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_nestSeeds_classSeeds_ok [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.extract_checkBlockPositivity_memberFree [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
