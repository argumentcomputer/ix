import Ix.IxVM.Refinement.Claim
import Ix.IxVM.Consistency.Keys
import Ix.DynamicLink.Soundness
import Ix.Aggr.Verification

/-! # Conditional Shard Predicate Companion (`Ix.Cert.Aggr.ConditionalShard`)

Circuit-agnostic predicate companion and shard-claim metadata (with zero dependency on the
handwritten `IxVM` circuit):
1. Grounded `EvalAssumption` dischargers (Shape `18` Mode 2 `@Eq` `Claim.check`, Mode 1 helper,
   and Mode 3a Shape `17` `DynamicLinkStatement`),
2. Implication-level combinators (`ConditionalChecked`, `ConditionalCheckedWithLinks`) tracking
   explicit user axiom sets `Ax`, Tier 2 `evalAssumptions`, and Mode-3a `linkedCircuits`, and
3. Shard-claim predicates (`InScopeConditionalTyping`, `ShardClaimSeeds`, `ShardClaimAssumptions`)
   over a shared multi-tree `IxVM.Refinement.View`.

(The handwritten-`IxVM` single-run and sharded composition bridges — `ComposedModelConclusion`,
`ShardedComposedSpec`, `AcceptedCircuitRun`, `CircuitShardedComposed`, etc. — live in
`Ix.Cert.Aggr.HandwrittenConditionalShardBridge`.)

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.Aggr

open IxVM.Refinement
open Ix.DynamicLink
open _root_.Aggr

/-! ## 1. Grounded `EvalAssumption` Dischargers (Shape-18 Mode 2, Mode 1 Helper, & Mode 3a) -/

/-- Semantic validity of an `EvalAssumption` leaf `e` in a kernel environment `env`:
`e` is grounded into `Ix.DynamicLink.GroundedEval env` (`DefEq` and `Red` at every depth). -/
structure EvalLeafSound (env : Ix.Kernel.Env .anon)
    (interpExpr : Address → Ix.Kernel.Expr .anon) (e : EvalAssumption) : Prop where
  grounded : GroundedEval env (interpExpr e.lhs) (interpExpr e.rhs) (interpExpr e.typ)

/-- **Mode-2 Discharge (`@Eq` `Claim.check`, tag `228`):** a closed kernel proof `p` of
`@Eq.{u} typ lhs rhs` establishes `EvalLeafSound` via `Ix.DynamicLink.groundedEval_of_eqProof`. -/
theorem evalLeafSound_of_eqProof
    {env : Ix.Kernel.Env .anon} {interpExpr : Address → Ix.Kernel.Expr .anon}
    {e : EvalAssumption} {p ta tb sT : Ix.Kernel.Expr .anon}
    {lvlU lvlV : Ix.Kernel.Level} {ci : Ix.Kernel.ConstantInfo .anon}
    (hEq : env.find? Ix.Kernel.eqName = some ci)
    (hlhs_f : (interpExpr e.lhs).hasFvar = false)
    (hlhs_b : (interpExpr e.lhs).looseBVarsBounded 0 = true)
    (hrhs_f : (interpExpr e.rhs).hasFvar = false)
    (hrhs_b : (interpExpr e.rhs).looseBVarsBounded 0 = true)
    (hp_f : p.hasFvar = false) (hp_b : p.looseBVarsBounded 0 = true)
    (hp : Ix.Kernel.Rules.Infer env .full 0 p
      (.app (.app (.app (.const Ix.Kernel.eqName [lvlU]) (interpExpr e.typ))
        (interpExpr e.lhs)) (interpExpr e.rhs)))
    (hlhs : Ix.Kernel.Rules.Infer env .full 0 (interpExpr e.lhs) ta)
    (hta : Ix.Kernel.Rules.DefEq env 0 ta (interpExpr e.typ))
    (hrhs : Ix.Kernel.Rules.Infer env .full 0 (interpExpr e.rhs) tb)
    (htb : Ix.Kernel.Rules.DefEq env 0 tb (interpExpr e.typ))
    (htyp : Ix.Kernel.Rules.Infer env .full 0 (interpExpr e.typ) sT)
    (hsT : Ix.Kernel.Rules.Red env 0 sT (.sort lvlV))
    (huv : ∀ φ : Ix.Kernel.LevelParam → Nat,
      Ix.Kernel.Level.eval φ lvlV = Ix.Kernel.Level.eval φ lvlU) :
    EvalLeafSound env interpExpr e :=
  ⟨groundedEval_of_eqProof hEq hlhs_f hlhs_b hrhs_f hrhs_b hp_f hp_b
    hp hlhs hta hrhs htb htyp hsT huv⟩

/-- **Mode-1 Helper (`Claim.eval`, tag `227` — disabled in Release 0.5; excluded by `Shapes`):** a closed conversion
`DefEq env 0 lhs rhs` establishes `EvalLeafSound` via `Ix.DynamicLink.groundedEval_of_closedDefEq`. -/
theorem evalLeafSound_of_closedDefEq
    {env : Ix.Kernel.Env .anon} {interpExpr : Address → Ix.Kernel.Expr .anon}
    {e : EvalAssumption} {ta tb : Ix.Kernel.Expr .anon}
    (hlhs_f : (interpExpr e.lhs).hasFvar = false)
    (hlhs_b : (interpExpr e.lhs).looseBVarsBounded 0 = true)
    (hrhs_f : (interpExpr e.rhs).hasFvar = false)
    (hrhs_b : (interpExpr e.rhs).looseBVarsBounded 0 = true)
    (hlhs_lvl : (interpExpr e.lhs).allLevelParamsDefined [] = true)
    (hrhs_lvl : (interpExpr e.rhs).allLevelParamsDefined [] = true)
    (hlhs_inst : (interpExpr e.lhs).instantiateLevelParams [] [] = interpExpr e.lhs)
    (hrhs_inst : (interpExpr e.rhs).instantiateLevelParams [] [] = interpExpr e.rhs)
    (hlhs : Ix.Kernel.Rules.Infer env .full 0 (interpExpr e.lhs) ta)
    (hta : Ix.Kernel.Rules.DefEq env 0 ta (interpExpr e.typ))
    (hrhs : Ix.Kernel.Rules.Infer env .full 0 (interpExpr e.rhs) tb)
    (htb : Ix.Kernel.Rules.DefEq env 0 tb (interpExpr e.typ))
    (hdef : Ix.Kernel.Rules.DefEq env 0 (interpExpr e.lhs) (interpExpr e.rhs)) :
    EvalLeafSound env interpExpr e :=
  ⟨groundedEval_of_closedDefEq hlhs_f hlhs_b hrhs_f hrhs_b
    hlhs_lvl hrhs_lvl hlhs_inst hrhs_inst hlhs hta hrhs htb hdef⟩

/-- **Mode-3a Reification Helper (Shape 17 `DynamicLinkStatement`, tag `232`):** an accepted
external Multi-STARK accelerator trace plus its IxVM-verified soundness bridge `EvalSound`
reifies directly to `EvalLeafSound` via `Ix.DynamicLink.reify_accepted_eval_trace`. -/
theorem evalLeafSound_of_dynamicLink {accepts : TraceRelation}
    {env : Ix.Kernel.Env .anon} {interpExpr : Address → Ix.Kernel.Expr .anon}
    {s : DynamicLinkStatement} {e : EvalAssumption}
    {encode : Address → Address → Array UInt64}
    (hTrace : accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    (hEnc : encode e.lhs e.rhs = s.expectedMultiStarkClaim)
    (hBridge : EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode
      (fun lhs rhs => GroundedEval env (interpExpr lhs) (interpExpr rhs) (interpExpr e.typ))) :
    EvalLeafSound env interpExpr e :=
  ⟨reify_accepted_eval_trace
    (R := fun lhs rhs => GroundedEval env (interpExpr lhs) (interpExpr rhs) (interpExpr e.typ))
    hTrace hEnc hBridge⟩

/-! ## 2. Conditional Shard Judgment (`ConditionalChecked`) & Axiom/Eval Laws -/

/-- A conditional `EvalAssumption` discharger under binding/class `b` and user axioms `Ax`:
whenever every user axiom in `Ax` holds under `AxHolds b`, `EvalHolds b e` holds. -/
def ConditionalEvalValid (AxHolds : Address → Address → Prop)
    (EvalHolds : Address → EvalAssumption → Prop)
    (b : Address) (Ax : Address → Prop) (e : EvalAssumption) : Prop :=
  (∀ a, Ax a → AxHolds b a) → EvalHolds b e

/-- A conditional validity judgment for a subject constant `x : Address` under:
- binding / literal-class key `b : Address`,
- explicit user axiom set `Ax : Address → Prop`, and
- Tier 2 `evalAssumptions` `EvalA : EvalAssumption → Prop`.

Whenever every axiom in `Ax` satisfies `AxHolds b` and every eval assumption in `EvalA`
satisfies `EvalHolds b`, the subject `x` satisfies `TargetValid b x`. -/
def ConditionalChecked (AxHolds : Address → Address → Prop)
    (EvalHolds : Address → EvalAssumption → Prop)
    (TargetValid : Address → Address → Prop)
    (b : Address) (Ax : Address → Prop) (EvalA : EvalAssumption → Prop) (x : Address) : Prop :=
  (∀ a, Ax a → AxHolds b a) →
  (∀ e, EvalA e → EvalHolds b e) →
  TargetValid b x

/-- `A7` Axiom Monotonicity for `ConditionalEvalValid`. -/
theorem conditionalEvalValid_mono_ax
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {b : Address} {Ax₁ Ax₂ : Address → Prop} {e : EvalAssumption}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (hE : ConditionalEvalValid AxHolds EvalHolds b Ax₁ e) :
    ConditionalEvalValid AxHolds EvalHolds b Ax₂ e :=
  fun hAx2 => hE (fun a ha => hAx2 a (hSub a ha))

/-- `A7` Axiom Monotonicity for `ConditionalChecked`. -/
theorem conditionalChecked_mono_ax
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {TargetValid : Address → Address → Prop}
    {b : Address} {Ax₁ Ax₂ : Address → Prop} {EvalA : EvalAssumption → Prop} {x : Address}
    (hSub : ∀ a, Ax₁ a → Ax₂ a)
    (hC : ConditionalChecked AxHolds EvalHolds TargetValid b Ax₁ EvalA x) :
    ConditionalChecked AxHolds EvalHolds TargetValid b Ax₂ EvalA x :=
  fun hAx2 hEvals => hC (fun a ha => hAx2 a (hSub a ha)) hEvals

/-- Shape 18 Single-Leaf Discharge for `ConditionalChecked`: removing a valid `EvalAssumption`
leaf `e₀` via `EvalRemoveRel` preserves `ConditionalChecked`. -/
theorem conditionalChecked_discharge_eval
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {TargetValid : Address → Address → Prop}
    {b : Address} {Ax : Address → Prop}
    {EvalBefore EvalAfter : EvalAssumption → Prop} {e₀ : EvalAssumption} {x : Address}
    (hRem : EvalRemoveRel EvalBefore EvalAfter e₀)
    (hE : ConditionalEvalValid AxHolds EvalHolds b Ax e₀)
    (hC : ConditionalChecked AxHolds EvalHolds TargetValid b Ax EvalBefore x) :
    ConditionalChecked AxHolds EvalHolds TargetValid b Ax EvalAfter x := by
  intro hAx hAfter
  apply hC hAx
  intro e he
  rcases (hRem.before_iff e).mp he with rfl | hmem
  · exact hE hAx
  · exact hAfter e hmem

/-- **Unconditional Specialization (`Ax = ∅`, `EvalA = ∅`):**
When both user axioms and eval assumptions are empty, `ConditionalChecked` immediately
yields unconditional `TargetValid b x`! -/
theorem conditionalChecked_unconditional
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {TargetValid : Address → Address → Prop}
    {b x : Address}
    (hC : ConditionalChecked AxHolds EvalHolds TargetValid b (fun _ => False) (fun _ => False) x) :
    TargetValid b x :=
  hC (fun _ h => h.elim) (fun _ h => h.elim)

/-- Conditional validity judgment tracking user axioms `Ax`, remaining `evalAssumptions` `EvalA`,
AND Mode-3a `linkedCircuits` (`Linked : LinkedCircuitEntry → Prop`). -/
def ConditionalCheckedWithLinks (AxHolds : Address → Address → Prop)
    (EvalHolds : Address → EvalAssumption → Prop)
    (LinkHolds : Address → LinkedCircuitEntry → Prop)
    (TargetValid : Address → Address → Prop)
    (b : Address) (Ax : Address → Prop) (EvalA : EvalAssumption → Prop)
    (Linked : LinkedCircuitEntry → Prop) (x : Address) : Prop :=
  (∀ a, Ax a → AxHolds b a) →
  (∀ e, EvalA e → EvalHolds b e) →
  (∀ l, Linked l → LinkHolds b l) →
  TargetValid b x

/-- Shape 18 Mode 3a discharge for `ConditionalCheckedWithLinks`: discharging `e₀` via
a dynamically linked circuit `entry` records `entry` into `LinkedAfter` (`LinkedMergeRel`)
without any unverified `DynamicLinkValid → EvalValid` implication. -/
theorem conditionalCheckedWithLinks_discharge_via_link
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {LinkHolds : Address → LinkedCircuitEntry → Prop}
    {TargetValid : Address → Address → Prop}
    {b : Address} {Ax : Address → Prop}
    {EvalBefore EvalAfter : EvalAssumption → Prop}
    {LinkedBefore LinkedAfter : LinkedCircuitEntry → Prop}
    {e₀ : EvalAssumption} {entry : LinkedCircuitEntry} {x : Address}
    (hRem : EvalRemoveRel EvalBefore EvalAfter e₀)
    (hMerge : LinkedMergeRel LinkedBefore entry LinkedAfter)
    (hEntryCovers : LinkHolds b entry → EvalHolds b e₀)
    (hC : ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds TargetValid b Ax EvalBefore LinkedBefore x) :
    ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds TargetValid b Ax EvalAfter LinkedAfter x := by
  intro hAx hAfter hLinkedAfter
  apply hC hAx _ (fun l hl => hLinkedAfter l (hMerge.prev_sub hl))
  intro e he
  rcases (hRem.before_iff e).mp he with rfl | hmem
  · exact hEntryCovers (hLinkedAfter entry hMerge.entry_mem)
  · exact hAfter e hmem

/-- **Unconditional Zero-Link Specialization (`Ax = ∅`, `EvalA = ∅`, `Linked = ∅`):**
When user axioms, eval assumptions, and linked circuits are all empty (validators `3`/`5`),
`ConditionalCheckedWithLinks` yields unconditional `TargetValid b x` with zero external circuits. -/
theorem conditionalCheckedWithLinks_unconditional
    {AxHolds : Address → Address → Prop}
    {EvalHolds : Address → EvalAssumption → Prop}
    {LinkHolds : Address → LinkedCircuitEntry → Prop}
    {TargetValid : Address → Address → Prop}
    {b x : Address}
    (hC : ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds TargetValid b
      (fun _ => False) (fun _ => False) (fun _ => False) x) :
    TargetValid b x :=
  hC (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)

/-! ## 3. Conditional Shard Claim Predicates over a Shared Multi-Tree `View` -/

/-- **Conditional typing claims covered by shard partition composition:**
`check` or `checkEnv` claims with no user axioms (`ctx.axioms = none`), not a literal class
(`ctx.literalClass = false`), uniform table-validation mode (`ctx.bindingAssumed = assumed`,
matching validator `3` when `assumed = false` or validator `4` when `assumed = true`), and an
arbitrary optional assumption tree (`asm : Option Address`). -/
def InScopeConditionalTyping (assumed : Bool) : Ix.Claim → Prop
  | .check ctx _ _ =>
    ctx.axioms = none ∧ ctx.literalClass = false ∧ ctx.bindingAssumed = assumed
  | .checkEnv ctx _ _ =>
    ctx.axioms = none ∧ ctx.literalClass = false ∧ ctx.bindingAssumed = assumed
  | _ => False

/-- **A shard claim's claimed seeds in a shared multi-tree view `V`:**
- for `.check _ a _`, `seeds = [a]`;
- for `.checkEnv _ root _`, `V.trees` holds a tree `t` with `treeRoot t = root` and
  `seeds = treeLeaves t`. -/
def ShardClaimSeeds : Ix.Claim → View → List Address → Prop
  | .check _ a _, _, seeds => seeds = [a]
  | .checkEnv _ root _, V, seeds =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ seeds = treeLeaves t
  | _, _, _ => False

/-- **A shard claim's assumed leaves in a shared multi-tree view `V`:**
- when `asm = none`, `asms = []`;
- when `asm = some root`, `V.trees` holds a tree `t` with `treeRoot t = root` and
  `asms = treeLeaves t`. -/
def ShardClaimAssumptions : Ix.Claim → View → List Address → Prop
  | .check _ _ none, _, asms => asms = []
  | .check _ _ (some root), V, asms =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ asms = treeLeaves t
  | .checkEnv _ _ none, _, asms => asms = []
  | .checkEnv _ _ (some root), V, asms =>
    ∃ t ∈ V.trees, treeRoot t = root ∧ asms = treeLeaves t
  | _, _, _ => False

end Ix.Cert.Aggr
