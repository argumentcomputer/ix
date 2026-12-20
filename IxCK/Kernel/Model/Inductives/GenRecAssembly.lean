module

import IxCK.Kernel.Model.Inductives.DeclBlock
import IxCK.Kernel.Model.Inductives.ClassRecKit
public import IxCK.Kernel.Model.Inductives.ClassGenStep
public import IxCK.Kernel.Verify.Inductives.GenRecRun
public import IxCK.Kernel.Verify.Inductives.PosDerivInv
public import IxCK.Kernel.Verify.Inductives.ClassGenMinorSyn
import IxCK.Kernel.Model.Inductives.NestedRecRest
import IxCK.Kernel.Model.Inductives.BlockRecPreHpre
import IxCK.Kernel.Model.Inductives.BlockDeclRun
import IxCK.Kernel.Model.Inductives.BlockRecAssembly
import IxCK.Kernel.Model.Inductives.GenRecClasses
import IxCK.Kernel.Model.Inductives.GenRecPins
public import IxCK.Kernel.Model.Inductives.TargetClassRows

public section

/-!
# The generated recursor stage: its equation components and context

`genRecStage` — the recursors' stage's obligation (`BlockRecStagedT`)
from the GENERATED stage's run, through the generic stage
(`blockRecStaged_dataR`) at the generated family's equation components.
The stage itself is `genRecStage` (`GenRecFinal.lean`).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal BlockShape BlockParts TargetMajor
  ClassGen ClassCtor ClassRead FEnv GenRecRun)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

/-! ## 1. The generated family's equation components -/

section Components

/-- Recursor `c`'s class (the pre-pass's reading). -/
@[expose] def genClsOf (rd : (ClassRead md)) (c : Nat) : Nat := rd.recCls.getD c 0

/-- Recursor `c`'s `j`-th constructor, as the generator read it. -/
@[expose] def genCtorAt (g : (ClassGen md)) (rd : (ClassRead md)) (c j : Nat) : (ClassCtor md) :=
  (g.ctors.getD (genClsOf rd c) []).getD j default

/-- The prefix slot of the minor premise of recursor `c`'s `j`-th
constructor. -/
@[expose] def genMinorSlot (g : (ClassGen md)) (rd : (ClassRead md)) (c j : Nat) : Nat :=
  ((List.range g.slots.length).find? fun s => match g.slots.getD s default with
    | .minor c' C _ => c' == genClsOf rd c && C == (genCtorAt g rd c j).cv.name
    | _ => false).getD 0

/-- The recursor the generated rules call at class `t`: the family's
first recursor at that class (the kernel's `classRecOf`, as a position). -/
@[expose] def genRecIdx (rd : (ClassRead md)) (t : Nat) : Nat :=
  ((List.range rd.recCls.length).find? fun r => rd.recCls.getD r 0 == t).getD 0

/-- **The `ih` data of the generated rule**, read at the rule's frame
(depth `rP + nF`): per recursive field `(i, t, tele)` (`ClassCtor.recs`),
the callee RECURSOR (`genRecIdx rd t`, the graph's class index), the
walked field's telescope (read, at the family's elimination bit `bit`),
its index arguments and the applied field. -/
@[expose] noncomputable def genIhdAV (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))
    (g : (ClassGen md)) (rd : (ClassRead md)) (bit : Nat) (ψ : LevelParam → Nat) (c j : Nat) :
    List IhDatum :=
  let x := genCtorAt g rd c j
  let rP := g.pre.length
  let D := rP + x.nF
  let fvs := ((Ix.Kernel.openPisAtFvars x.nF x.tyD rP).map (·.1)).getD []
  let ws := (Ix.Kernel.targetPiDomsWith fvs x.tyN).getD []
  x.recs.map fun q =>
    let (xs, idx) := (g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) D).getD ([], [])
    (genRecIdx rd q.2.1,
     (readOpenedDoms acval env ψ D xs).map fun a => (bit, a),
     idx.map fun e => (denoteMeta acval env ψ (D + xs.length) e).getD default,
     (denoteMeta acval env ψ (D + xs.length)
        (Expr.mkAppN (fvs.getD q.1 default) xs)).getD default)

/-- **The `ih` terms** of the generated rule, in chain form (`genIhAV`:
the callee its chain variable below the frame). -/
@[expose] noncomputable def genIhsAV (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))
    (K : Nat) (g : (ClassGen md)) (rd : (ClassRead md)) (bit : Nat) (ψ : LevelParam → Nat) (c j : Nat) :
    List AnnotTerm :=
  (genIhdAV acval env g rd bit ψ c j).map
    (genIhAV K g.pre.length (g.pre.length + (genCtorAt g rd c j).nF))

/-- **The residue** of the generated rule: its minor premise applied to
the fields and the `ih` values (`genRb0`). -/
@[expose] def genRbAV (g : (ClassGen md)) (rd : (ClassRead md)) (c j : Nat) : AnnotTerm :=
  genRb0 g.pre.length (g.nP + genMinorSlot g rd c j) (genCtorAt g rd c j).nF
    (genCtorAt g rd c j).recs.length

/-- **The generated calls** at class data `tup` (the graph kit's call
relation): at the `j`-th rule of recursor `c`, the prefix spine `xs` and
the fields `fs`, every `ih` names, at every spine `bs` of its telescope,
its callee's tagged element at the index readings and the applied
field. -/
@[expose] def genCallT (tup : Nat → List V → V) (ρ : Nat → V)
    (ihd : Nat → Nat → List IhDatum) (xs : List V) (c j : Nat) (fs : List V) (v : V) : Prop :=
  ∃ q ∈ ihd c j, ∃ bs : List V,
    SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs ∧
    v = tagged q.1 (tup q.1 (q.2.2.1.map (interp V (consList bs (consList (xs ++ fs) ρ)))))
      (interp V (consList bs (consList (xs ++ fs) ρ)) q.2.2.2)

end Components

/-! ## 2. The context -/

/-- **The recursors' stage's context at the GENERATED stage**:
`NestedRecCtx` with the generated stage's run in place of the target
check's. -/
@[expose] def GenRecCtx (V : Type w) [SetTheory V] (μ : CheckMode)
    (ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md))
    (J : Judgements md)
    (block : List (ConstantInfo md)) (envC envI : (Env md)) (pp : (BlockParts md))
    (cvTasR : List (ConstantVal md)) (ctorsAsR : List (List ((ConstantVal md) × Nat)))
    (out : List ((ConstantVal md) × (Ix.Kernel.TargetMajor md) × List (Expr md)))
    (mpC : EnvModelM V μ envC) (dR : (BlockData md) V) (isRecR : Bool)
    (A : Nat → (LevelParam → Nat) → AnnotTerm)
    (kindsR : List (List (List Ix.Kernel.NestFieldKind))) (nfsR : List (List (Expr md)))
    (posR : Ix.Kernel.NestState md) : Prop :=
  (∃ eqLvl rootFuel, Ix.Kernel.EqLvlSound eqLvl ∧
    Ix.Kernel.checkBlockPositivityAt (m := Ix.Kernel.CheckM md) eqLvl rootFuel ops envI
      envI.find? pp cvTasR ctorsAsR = .ok (kindsR, nfsR, posR)) ∧
  envC = Ix.Kernel.consBlockCtors pp.nP ctorsAsR envI ∧
  ctorsAsR.map (·.map (fun cA => (cA.1.name, cA.2)))
    = pp.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) ∧
  pp.toBlockShape.memberNames.Nodup ∧
  BlockNamesOk (V := V) dR cvTasR ∧
  BlockCtorsStage (V := V) J dR pp.lps cvTasR pp.toBlockShape isRecR A envI pp.ctorNamesAt ∧
  BlockCtorsCore mpC.base2 dR pp.lps cvTasR pp.toBlockShape isRecR A dR.k ∧
  (∀ c, c < ctorsAsR.length → ctorsAsR[c]? = some (dR.ctorsM c)) ∧
  (∃ (pk : Nat → (BlockMemberPick md)) (uOfD : Nat → (LevelParam → Nat) → Nat)
      (ppsOf : Nat → (LevelParam → Nat) → List (Nat × Nat × AnnotTerm)),
    dR = blockDataOf V pp.toBlockShape ctorsAsR pk uOfD ppsOf) ∧
  dR.toLfp ∈ mpC.lfpBlocks ∧
  LfpCover mpC [] ∧
  FormersModelAt (V := V) envI pp.toBlockShape.memberNames mpC dR pp.lps cvTasR
    pp.toBlockShape isRecR ∧
  BlockOverEnv envC pp.toBlockShape.memberNames ∧
  -- the generated stage's run: its seeds walked at `envI`, continuing the
  -- positivity run's state
  Nonempty (GenRecRun ops (Ix.Kernel.mkFEnv envI) envI (Ix.Kernel.mkFEnv envC) pp.toBlockShape
    (Ix.Kernel.blockNestedBit pp.toBlockShape kindsR) posR cvTasR block ctorsAsR out) ∧
  -- the block's constructors conclude in its members
  (∀ c ∈ ctorsAsR.flatten, envI.find? c.1.name = none ∧
    ∀ C, (ctorEntry C (.ctorInfo c.1 pp.nP c.2)).isSome = true →
      C ∈ pp.toBlockShape.memberNames)

/-- **The induction over the classes' majors, at the GENERATED calls**
(`TgtClassInd` with `genCallT` in place of the target check's calls):
the interface between the family premise and the node route. -/
@[expose] def GenClassInd (acval : Key md → (LevelParam → Nat) → AnnotTerm) (envC : (Env md))
    (p : (BlockShape md)) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (d : (BlockData md) V)
    (Dc : Nat → LfpDatum md V) (mc : Nat → Nat) (cvc : Nat → (ConstantVal md))
    (ihd : Nat → Nat → List IhDatum) (ψ : LevelParam → Nat) (ρ : Nat → V) : Prop :=
  TgtClassIndG envC acval p out d Dc mc cvc ψ ρ (genCallT (tgtClsTup d Dc mc cvc p out ψ) ρ ihd)

/-! ## 3. The stage -/

/-- The family's elimination bit at `ψ`. -/
@[expose] def genBit (pp : (BlockParts md)) (ψ : LevelParam → Nat) : Nat :=
  pwBit ψ (Level.zeronessOf (Ix.Kernel.structElimLevel pp.elim pp.large))

end Ix.Kernel.Model
