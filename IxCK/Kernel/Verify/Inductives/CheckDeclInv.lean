module

public import IxCK.Kernel.CheckDecl
public import IxCK.Kernel.Verify.Inductives.BlockGateInv
public import IxCK.Kernel.Verify.Inductives.BlockInv

public section

/-!
# The uniform entry, inverted

What an accepted run of the exported entry `checkDeclU`/`checkDeclsU`
(`IxCK/Kernel/CheckDecl.lean`) guarantees, at the executed monad `CheckM md`:

* every accepted declaration passed the role-anchor check
  (`Declaration.anchorMismatch? = none`, `checkDeclU_anchor`);
* an accepted inductive declaration passed IxCK's declared-shape check and is
  either a pinned basis block installed by its pin, or a block the recogniser
  reads, with Lean's parameter count, installed by `checkBlock` at its stored
  records (`checkDeclU_indDecl_inv`): the recogniser's other outcome
  (`checkShapeless`) never accepts (`checkShapeless_not_ok`);
* such a block passed every admission check of `leanGate`: the distinct names,
  `gateDeclared`, `gateRawRec`, `gatePass` and `gateInstalled` each returned,
  around the installer's pass and tail (`checkDeclU_block_admitted`); the
  per-check lemmas `gateDeclared_inv`, `gateRawRec_inv`, `gatePass_inv` and
  `gateInstalled_inv` (`BlockGateInv.lean`) read each call into its verdicts;
* each structure-like member's projection table was installed at the member's
  own sort, which ends its installed former, is `Level.isEquiv` to the
  block's result sort and is decided to be `Prop` exactly when that sort is
  (`checkDeclU_tableSort`);
* an accepted fold accepted every declaration at the environment its prefix
  produced, from the empty one (`checkDeclsU_inv`), so every inductive block of
  the list was admitted as above (`checkDeclsU_block_admitted`).

No statement here takes a gate: the entry fixes it.
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode} {mode : CheckMode}

/-- `checkShapeless` never accepts. -/
theorem checkShapeless_not_ok {ops : CheckerOps md (CheckM md)} {env env' : Env md}
    {block : List (ConstantInfo md)} : checkShapeless ops env block ≠ .ok env' := by
  intro h
  unfold checkShapeless at h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  split at h <;> exact nomatch h

/-- **Every accepted declaration passed the role-anchor check.** -/
theorem checkDeclU_anchor {ops : CheckerOps md (CheckM md)} {ev : Evidences md}
    {env env' : Env md} {d : Declaration md} {recs? : Option (BlockRecords md)}
    (h : checkDeclU mode ops ev env d recs? = .ok env') : d.anchorMismatch? = none := by
  unfold checkDeclU at h
  cases ha : d.anchorMismatch? with
  | none => rfl
  | some k => simp only [ha] at h; exact nomatch h

/-- **An accepted inductive declaration**: the anchor check, IxCK's
declared-shape check, then either a pinned basis block installed by its pin,
or Lean's parameter count and a block the recogniser reads, installed by
`checkBlock` at the stored records `recs?`. -/
theorem checkDeclU_indDecl_inv {ops : CheckerOps md (CheckM md)} {ev : Evidences md}
    {env env' : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    {recs? : Option (BlockRecords md)}
    (h : checkDeclU mode ops ev env (.indDecl block nP) recs? = .ok env') :
    (Declaration.indDecl block nP).anchorMismatch? = none ∧
    indShapeOk env.find? block = true ∧
    ((∃ kind, basisPinHit block = some kind ∧ checkBasisDecl (m := CheckM md) env kind = .ok env') ∨
      (basisPinHit block = none ∧ indParamsOk nP block = true ∧
        ∃ p, blockParts? nP block = some p ∧ checkBlock recs? ops env block p = .ok env')) := by
  have hanc := checkDeclU_anchor h
  refine ⟨hanc, ?_⟩
  unfold checkDeclU at h
  simp only [hanc] at h
  obtain ⟨_, hshape, h⟩ := exceptBind_ok h
  have hok : indShapeOk env.find? block = true := by
    unfold checkIndShape at hshape
    cases hs : indShapeOk env.find? block with
    | true => rfl
    | false => simp only [hs] at hshape; exact nomatch hshape
  refine ⟨hok, ?_⟩
  cases hb : basisPinHit block with
  | some kind =>
    simp only [hb] at h
    exact .inl ⟨kind, rfl, h⟩
  | none =>
    simp only [hb] at h
    cases hp : indParamsOk nP block with
    | false => simp only [hp] at h; exact nomatch h
    | true =>
      simp only [hp, ↓reduceIte] at h
      cases hbp : blockParts? nP block with
      | none => simp only [hbp] at h; exact absurd h checkShapeless_not_ok
      | some p =>
        simp only [hbp] at h
        exact .inr ⟨rfl, rfl, p, rfl, h⟩

/-- **An accepted inductive declaration that is not a pinned basis block
passed every admission check**: the anchor check, the declared-shape check,
Lean's parameter count, the recogniser, the distinct names, and each call point
of the fixed gate (`gateDeclared`, `gateRawRec`, `gatePass`, `gateInstalled`)
returning, around the installer's pass and tail. -/
theorem checkDeclU_block_admitted {ops : CheckerOps md (CheckM md)} {ev : Evidences md}
    {env env' : Env md} {block : List (ConstantInfo md)} {nP : Nat}
    {recs? : Option (BlockRecords md)}
    (h : checkDeclU mode ops ev env (.indDecl block nP) recs? = .ok env')
    (hb : basisPinHit block = none) :
    (Declaration.indDecl block nP).anchorMismatch? = none ∧
    indShapeOk env.find? block = true ∧ indParamsOk nP block = true ∧
    ∃ p₀, blockParts? nP block = some p₀ ∧
      (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
      gateDeclared (m := CheckM md) p₀ = .ok () ∧
      gateRawRec (m := CheckM md) p₀ (blockRawRec p₀) = .ok () ∧
      ∃ q, checkBlockPass ops env p₀ (blockRawRec p₀) = .ok q ∧
        gatePass recs? ops block q = .ok () ∧
        checkBlockTail ops block q = .ok env' ∧
        gateInstalled ops block q env' = .ok () := by
  obtain ⟨hanc, hshape, hcase⟩ := checkDeclU_indDecl_inv h
  rcases hcase with ⟨kind, hk, -⟩ | ⟨-, hp, p₀, hbp, hblk⟩
  · rw [hb] at hk; exact nomatch hk
  · exact ⟨hanc, hshape, hp, p₀, hbp, checkBlock_inv hblk⟩

/-- **Each structure-like member's table sort, at the entry**: for an accepted
inductive declaration that is not a pinned basis block, run at the fueled
operations, the pass's record `q` carries every structure-like member's own sort
`s` (`q.p.memberSorts`), the member's installed former ends in `.sort s`, `s`
is `Level.isEquiv` to the block's result sort and agrees with it on the zero
test (`StructTableSort`), and its
projection table was installed at `s` (`checkBlockPassTail_tableSort`). -/
theorem checkDeclU_tableSort {F : Nat} {ev : Evidences md} {env env' : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {recs? : Option (BlockRecords md)}
    (h : checkDeclU mode (fueledOps mode F) ev env (.indDecl block nP) recs? = .ok env')
    (hb : basisPinHit block = none) :
    ∃ p₀ q, blockParts? nP block = some p₀ ∧
      checkBlockPass (fueledOps mode F) env p₀ (blockRawRec p₀) = .ok q ∧
      ∀ (i : Nat) (ms : MemberShape md) (cvTa : ConstantVal md) (cA : ConstantVal md × Nat)
        (sorts : List Level),
        q.p.members[i]? = some ms → q.cvTas[i]? = some cvTa → q.ctorsAs[i]? = some [cA] →
        q.sortsss[i]? = some [sorts] → ms.nIdx = 0 →
        ∃ s, q.p.memberSorts[i]? = some s ∧ StructTableSort q.p.nP cvTa s q.p.resSort ∧
          ∃ e e', checkStructProjTable (m := CheckM md) ms.cvT.name cA.1.name q.p.lps
            q.p.nP cA.2 s (structProjGuards cA.1.type q.p.nP cA.2 sorts) 1 cA.1 e = .ok e' := by
  obtain ⟨-, -, -, p₀, hbp, -, -, -, -, q, hpass, -, htail, -⟩ := checkDeclU_block_admitted h hb
  exact ⟨p₀, q, hbp, hpass, checkBlockPassTail_tableSort hpass htail⟩

/-- The fold from any environment: the environments it passes through, one
per declaration, each step an accepted `checkDeclU`. -/
theorem checkDeclsU_go_inv {ops : CheckerOps md (CheckM md)} {ev : Evidences md} :
    ∀ {ds : List (Declaration md × Option (BlockRecords md))} {env₀ envF : Env md},
      ds.foldlM (fun env (d, recs?) => checkDeclU mode ops ev env d recs?) env₀ = .ok envF →
      ∃ envs : List (Env md), envs.length = ds.length + 1 ∧ envs[0]? = some env₀ ∧
        envs[ds.length]? = some envF ∧
        ∀ (i : Nat) (d : Declaration md × Option (BlockRecords md)), ds[i]? = some d →
          ∃ e e', envs[i]? = some e ∧ envs[i + 1]? = some e' ∧
            checkDeclU mode ops ev e d.1 d.2 = .ok e'
  | [], env₀, envF, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨[env₀], rfl, rfl, rfl, fun i d hd => nomatch hd⟩
  | (d, recs?) :: ds, env₀, envF, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨env₁, h₁, h⟩ := exceptBind_ok h
    obtain ⟨envs, hlen, h0, hlast, hall⟩ := checkDeclsU_go_inv h
    refine ⟨env₀ :: envs, by simp [hlen], rfl, by simpa using hlast, fun i d' hd => ?_⟩
    cases i with
    | zero =>
      obtain rfl : (d, recs?) = d' := by simpa using hd
      exact ⟨env₀, env₁, rfl, by simpa using h0, h₁⟩
    | succ i =>
      obtain ⟨e, e', he, he', hstep⟩ := hall i d' (by simpa using hd)
      exact ⟨e, e', by simpa using he, by simpa using he', hstep⟩

/-- **An accepted run of `checkDeclsU`**: the environments it passes through,
from the empty one to the result, each step an accepted `checkDeclU` of the
list's declaration at that position. -/
theorem checkDeclsU_inv {ops : CheckerOps md (CheckM md)} {ev : Evidences md}
    {ds : List (Declaration md × Option (BlockRecords md))} {envF : Env md}
    (h : checkDeclsU mode ops ev ds = .ok envF) :
    ∃ envs : List (Env md), envs.length = ds.length + 1 ∧ envs[0]? = some Env.empty ∧
      envs[ds.length]? = some envF ∧
      ∀ (i : Nat) (d : Declaration md × Option (BlockRecords md)), ds[i]? = some d →
        ∃ e e', envs[i]? = some e ∧ envs[i + 1]? = some e' ∧
          checkDeclU mode ops ev e d.1 d.2 = .ok e' :=
  checkDeclsU_go_inv h

/-- **Every inductive block of an accepted `checkDeclsU` run that is not a
pinned basis block was admitted** (`checkDeclU_block_admitted`) at the
environment its prefix produced. -/
theorem checkDeclsU_block_admitted {ops : CheckerOps md (CheckM md)} {ev : Evidences md}
    {ds : List (Declaration md × Option (BlockRecords md))} {envF : Env md}
    (h : checkDeclsU mode ops ev ds = .ok envF) :
    ∀ (i : Nat) (block : List (ConstantInfo md)) (nP : Nat) (recs? : Option (BlockRecords md)),
      ds[i]? = some (.indDecl block nP, recs?) → basisPinHit block = none →
      ∃ e e', checkDeclU mode ops ev e (.indDecl block nP) recs? = .ok e' ∧
        (Declaration.indDecl block nP).anchorMismatch? = none ∧
        indShapeOk e.find? block = true ∧ indParamsOk nP block = true ∧
        ∃ p₀, blockParts? nP block = some p₀ ∧
          (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup ∧
          gateDeclared (m := CheckM md) p₀ = .ok () ∧
          gateRawRec (m := CheckM md) p₀ (blockRawRec p₀) = .ok () ∧
          ∃ q, checkBlockPass ops e p₀ (blockRawRec p₀) = .ok q ∧
            gatePass recs? ops block q = .ok () ∧
            checkBlockTail ops block q = .ok e' ∧
            gateInstalled ops block q e' = .ok () := by
  intro i block nP recs? hi hb
  obtain ⟨_, -, -, -, hall⟩ := checkDeclsU_inv h
  obtain ⟨e, e', -, -, hstep⟩ := hall i _ hi
  exact ⟨e, e', hstep, checkDeclU_block_admitted hstep hb⟩

end Ix.Kernel
