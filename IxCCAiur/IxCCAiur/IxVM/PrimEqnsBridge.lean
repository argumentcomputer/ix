import IxCCAiur.IxVM.ClaimVerify
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.Soundness
import IxCK.Kernel.Binding.BitVecEqns
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Verify.CoreFinal
import IxCK.Kernel.Verify.FinalCheck
import IxCK.Kernel.Verify.CoreFastThmBlind
import IxCK.Kernel.Verify.Cached.FinalRef
import IxCK.Kernel.Verify.AbstractRange
import IxCK.Kernel.Verify.SubstFast
import IxCK.Kernel.Verify.EqFast

/-! # Role-Equation & Native-Primitive Bridge (`IxCCAiur.IxVM.PrimEqnsBridge`)

Connects the pure single-source role-equation checkers (`ClaimVerify.checkRoleEquationsPure`,
`ClaimVerify.checkRoleEquationsStrictFO`, `ClaimVerify.checkBindingRoleShapesFO`) and the
shipped `Binding` verifier `PureVerify.verifyBindingStore` (used by `IxCCAiur.IxVM.verify`) to
the standalone `IxCK` native-operation reduction development in
`IxCK.Kernel.Binding.{Spec,EqnsKit,Defs,IntEqns,StrEqns,BitVecEqns}` AND directly to the
kernel checker's `IxCK.Kernel.Rules.PrimEqn` and `IxCK.Kernel.Rules.ThmBlind` contracts
(`Ix.Kernel.IntPrimEqns`, `Ix.Kernel.BitVecPrimEqns`, `Ix.Kernel.StrPrimEqns`,
`Ix.Kernel.PrimEnableValid`, `Ix.Kernel.PrimEnableValidND`).

## What is proved unconditionally
1. **Exact final-trie agreement & trie well-formedness** (`checkDeclsTrieFinalWithFinal_facts`,
   `runCertifiedKernelTrie_facts`, `runCertifiedKernelTrie_trieWF_and_prim`): whenever
   `checkDeclsTrieFinalWithFinal` accepts `(ctx, env)`, every key satisfies
   `finalFind? ctx.trie k = env.find? k`, `ctx.trie.WF`, and `ctx.prim = PrimEnable.none`
   (in addition to `FinalEnvAgree`, `EnvWF`, `StoreClosed`, `RecCtorsResolved`,
   `NatOpGuardInv`, and `EnvModelT`).
2. **108/108 bound coverage & specification parity** (`allRolesBoundB_all_roles`,
   `allEqnsBound_of_allRolesBoundB`, `roleEqnsSpec?_eq`, `roleOfIdx?_roleIdx`,
   `checkRoleEquationsPure_mem`, `checkBindingRoleShapesMinFinal_of_FO`):
   `allRolesBoundB rt = true` (enforced by `verifyBindingStore`) proves all 108 roles `0..107`
   are present in `rt.bound` (in particular `AllEqnsBound rt`); `ClaimVerify.roleEqnsSpec?`
   agrees bit-for-bit with `Ix.Kernel.Role.spec` on all 108 roles; `checkRoleEquationsStrictFO`
   implies `checkRoleEquationsStrict`; and `checkBindingRoleShapesFO` implies
   `checkBindingRoleShapesMinFinal` across all 44 equation/anchor roles (`59..102`).
3. **Telescope closure & statement annotation rigidity**
   (`closeRoleTelescopePure_eq`, `eqnsStmtExact_eq_foldTelescope`,
   `eqnsSideExact_eq_foldTelescope`, `all_role_eqns_atomsOk`, `stmtA_eq_eqnsStmtExact`).
4. **Equation-checker soundness — both full and theorem-value-blind (`Red.deltaThm`-free)**
   (`checkOneRoleEqPure_sound`, `checkOneRoleEqPureStrict_sound`,
   `checkOneRoleEqPureStrict_soundND`, `primEqnEnv_eraseThmVals_of_runCertifiedKernelTrie_checked`):
   translates accepted strict role-equation checks directly into both `PrimEqnEnv env` AND
   `PrimEqnEnv env.eraseThmVals` (zero `Red.deltaThm` reliance).
5. **`PrimEqnEnv → PrimEnableValid` / `PrimEnableValidND` bridge & `EnvExt`/`EnvExtThmBlind`
   transport** (`primEnableValid_of_primEqnEnv`, `primEnableValid_of_primEqnEnv_weaken`,
   `PrimEqnEnv.lift_thmBlind`, `primEnableValidND_of_primEqnEnv_erase`,
   `primEnableValidND_of_primEqnEnv_erase_weaken`, `primEnableValid_of_primEqnEnv_erase_weaken`):
   converts `PrimEqnEnv env.eraseThmVals` into `PrimEnableValid pe env'` AND
   `PrimEnableValidND pe env'` for every `PrimEnable` configuration `pe` across ANY
   `EnvExtThmBlind env env'` (including glued environments carrying real theorem proofs, with
   zero `PrimOpsPreserved` side condition).
6. **Unconditional shipped `PureVerify.verifyBindingStore` bridge**
   (`verifyBindingStore_semantic_bridge`): extracts validator `3`, `specDigestWords`,
   `loadRoleTableStore`, `allRolesBoundB` (108 roles and `AllEqnsBound rt`), certified
   `(ctx, env)` with `EnvModelT V .verified env`, `ctx.trie.WF`, `ctx.prim = .none`,
   `checkBindingRoleShapesMinFinal ctx = true`, `BindingRoleShapes env`,
   **unconditional `PrimEqnEnv env`**, **unconditional `PrimEqnEnv env.eraseThmVals`**,
   **unconditional `∀ pe, PrimEnableValid pe env`**, and **unconditional
   `∀ pe, PrimEnableValidND pe env`**.

## Legacy circuit boundary
`ClaimVerify.verifyBindingCircuit` is retained as a legacy non-FO reference that calls
`checkRoleEquationsPure` without `ctx.hasStr` or `checkBindingRoleShapesFO`; its lemma
`primEqnEnv_of_verifyBindingCircuit` accordingly keeps those conditions explicit. The shipped
binding verifier `PureVerify.verifyBindingStore` (and its first-order circuit mirror
`verifyBindingCircuitFO`) enforces `checkRoleEquationsStrictFO`, `ctx.hasStr`, and
`checkBindingRoleShapesFO`, so `verifyBindingStore_semantic_bridge` discharges all native-op
contracts unconditionally. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.PrimEqnsBridge

open Ix.Kernel Ix.Kernel.Binding Ix.Kernel.Model
open IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire IxCCAiur.IxVM.ClaimVerify

universe w

/-! ## Section 1: Exact `FinalEnv` lookup, resolution, and literal unpacking -/

private theorem natIndOk_isSome {o : Option (ConstantInfo .anon)} (h : natIndOk o = true) :
    o.isSome = true := by
  cases o <;> simp [natIndOk] at h ⊢

private theorem natZeroOk_isSome {o : Option (ConstantInfo .anon)} (h : natZeroOk o = true) :
    o.isSome = true := by
  cases o <;> simp [natZeroOk] at h ⊢

private theorem natSuccOk_isSome {o : Option (ConstantInfo .anon)} (h : natSuccOk o = true) :
    o.isSome = true := by
  cases o <;> simp [natSuccOk] at h ⊢

private theorem stringTyOk_isSome {o : Option (ConstantInfo .anon)} (h : stringTyOk o = true) :
    o.isSome = true := by
  cases o <;> simp [stringTyOk] at h ⊢

private theorem stringOfListTyOk_isSome {o : Option (ConstantInfo .anon)}
    (h : stringOfListTyOk o = true) : o.isSome = true := by
  cases o <;> simp [stringOfListTyOk] at h ⊢

private theorem listTyOk_isSome {o : Option (ConstantInfo .anon)} (h : listTyOk o = true) :
    o.isSome = true := by
  cases o <;> simp [listTyOk] at h ⊢

private theorem listNilTyOk_isSome {o : Option (ConstantInfo .anon)} (h : listNilTyOk o = true) :
    o.isSome = true := by
  cases o <;> simp [listNilTyOk] at h ⊢

private theorem listConsTyOk_isSome {o : Option (ConstantInfo .anon)} (h : listConsTyOk o = true) :
    o.isSome = true := by
  cases o <;> simp [listConsTyOk] at h ⊢

private theorem charTyOk_isSome {o : Option (ConstantInfo .anon)} (h : charTyOk o = true) :
    o.isSome = true := by
  cases o <;> simp [charTyOk] at h ⊢

private theorem charOfNatTyOk_isSome {o : Option (ConstantInfo .anon)}
    (h : charOfNatTyOk o = true) : o.isSome = true := by
  cases o <;> simp [charOfNatTyOk] at h ⊢

/-- Unpack `strLitSupported env = true` into `natLitSupported` and the seven
character, string, and list type-shape predicates used by `Shapes`. -/
theorem strLitSupported_unpack {env : Env .anon} (h : strLitSupported env = true) :
    natLitSupported env = true ∧
    stringTyOk (env.find? stringName) = true ∧
    stringOfListTyOk (env.find? stringOfListName) = true ∧
    listTyOk (env.find? listName) = true ∧
    listNilTyOk (env.find? listNilName) = true ∧
    listConsTyOk (env.find? listConsName) = true ∧
    charTyOk (env.find? charName) = true ∧
    charOfNatTyOk (env.find? charOfNatName) = true := by
  unfold strLitSupported at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hNat, hStr⟩, hSol⟩, hList⟩, hNil⟩, hCons⟩, hChar⟩, hCon⟩
  exact ⟨hNat, hStr, hSol, hList, hNil, hCons, hChar, hCon⟩

/-- Under exact lookup agreement and capability-flag agreement, `constsResolveFinal ctx e = true`
implies `e.constsResolve env = true`. -/
theorem constsResolveFinal_implies_constsResolve {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hNat : ctx.hasNat = natLitSupported env)
    (hStr : ctx.hasStr = strLitSupported env)
    {e : KExpr} (h : constsResolveFinal ctx e = true) : e.constsResolve env = true := by
  induction e with
  | bvar _ | sort _ => rfl
  | lit l =>
    cases l with
    | natVal _ =>
      simp only [constsResolveFinal, hNat, natLitSupported, Bool.and_eq_true] at h
      simp only [Expr.constsResolve, Bool.and_eq_true]
      exact ⟨⟨natIndOk_isSome h.1.1, natZeroOk_isSome h.1.2⟩, natSuccOk_isSome h.2⟩
    | strVal _ =>
      simp only [constsResolveFinal, hStr] at h
      obtain ⟨hN, hS, hSol, hL, hNil, hCons, hC, hCon⟩ := strLitSupported_unpack h
      unfold natLitSupported at hN
      simp only [Bool.and_eq_true] at hN
      simp only [Expr.constsResolve, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨natIndOk_isSome hN.1.1, natZeroOk_isSome hN.1.2⟩, natSuccOk_isSome hN.2⟩,
        stringTyOk_isSome hS⟩, stringOfListTyOk_isSome hSol⟩, listTyOk_isSome hL⟩,
        listNilTyOk_isSome hNil⟩, listConsTyOk_isSome hCons⟩, charTyOk_isSome hC⟩,
        charOfNatTyOk_isSome hCon⟩
  | const _ _ =>
    simp only [constsResolveFinal, hfind] at h
    exact h
  | fvar _ _ ih => exact ih h
  | app _ _ ihf iha =>
    simp only [constsResolveFinal, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb =>
    simp only [constsResolveFinal, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb =>
    simp only [constsResolveFinal, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    simp only [constsResolveFinal, Bool.and_eq_true] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj _ _ _ ihe =>
    simp only [constsResolveFinal, Bool.and_eq_true, hfind] at h
    simp only [Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, ihe h.2⟩

/-- Level-parameter instantiation preserves `Expr.constsResolve`. -/
theorem constsResolve_instantiateLevelParams (env : Env .anon)
    (ks : List LevelParam) (us : List Level) :
    ∀ (e : KExpr), (e.instantiateLevelParams ks us).constsResolve env = e.constsResolve env
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ ty => constsResolve_instantiateLevelParams env ks us ty
  | .app f a => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us f,
      constsResolve_instantiateLevelParams env ks us a]
  | .lam t b _ => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us t,
      constsResolve_instantiateLevelParams env ks us b]
  | .forallE t b _ => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us t,
      constsResolve_instantiateLevelParams env ks us b]
  | .letE t v b _ => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us t,
      constsResolve_instantiateLevelParams env ks us v,
      constsResolve_instantiateLevelParams env ks us b]
  | .proj _ _ e => by
    simp only [Expr.instantiateLevelParams, Expr.constsResolve,
      constsResolve_instantiateLevelParams env ks us e]

/-- Complete environment and lookup invariants extracted from an accepted
`checkDeclsTrieFinalFromWithFinal` run, including bi-directional exact lookup agreement
`∀ k, finalFind? ctx.trie k = env.find? k`. -/
theorem checkDeclsTrieFinalFromWithFinal_facts (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon}
    (h0 : EnvModelT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    EnvWF env ∧
    StoreClosed env ∧
    RecCtorsResolved env ∧
    NatOpGuardInv env ∧
    EnvModelT V .verified env ∧
    PrimEnableValid ctx.prim env := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnv (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    split at h
    · rename_i hlim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
      have hrc0 : RecCtorsResolved env₀ :=
        RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
          (fun _ hk => nomatch hk) hrcOk
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      obtain ⟨htrie', _, _, hag', _, hrc', hfa', hprim', hm'⟩ :=
        checkDeclsTrieFinalLoop_envModelT (V := V) hinv hag0 hnlaEnd hcaps0 hrc0
          (PrimEnableValid.none env₀) h0 hl
      have htrieEq : ctx1.trie = mkFinalTrieFrom env₀ plannedNew := htrie'
      have hag1 : EnvAgree (mkFinalTrieFrom env₀ plannedNew) limit1 env1 := hag'
      have hfind : ∀ k, finalFind? ctx1.trie k = env1.find? k := by
        intro k
        rw [htrieEq, ← hag1 k]
        unfold finalFind? indexedFind?
        cases hfk : (mkFinalTrieFrom env₀ plannedNew).find? k with
        | none => rfl
        | some p =>
          obtain ⟨c, _⟩ := p
          have hle : c ≤ limit1 := hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hfk
          simp [hle]
      obtain ⟨⟨mp, hT⟩, hE⟩ := hm'
      have hwf : EnvWF env1 := mp.base2.wf
      exact ⟨htrieEq.symm ▸ hinv, hfa', hfind, hwf, StoreClosed.of_envWF hwf,
        hrc', mp.toEnvFacts.nat_op_guard, ⟨⟨mp, hT⟩, hE⟩, hprim'⟩
    · exact nomatch h

/-- Complete environment and lookup invariants extracted from an accepted
`checkDeclsTrieFinalWithFinal` run from `Env.empty`. -/
theorem checkDeclsTrieFinalWithFinal_facts (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {planned : List (ConstantInfo .anon)} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : checkDeclsTrieFinalWithFinal fuel pre ev planned ds = .ok (ctx, env)) :
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    EnvWF env ∧
    StoreClosed env ∧
    RecCtorsResolved env ∧
    NatOpGuardInv env ∧
    EnvModelT V .verified env ∧
    PrimEnableValid ctx.prim env :=
  checkDeclsTrieFinalFromWithFinal_facts V EnvModelT.empty h

/-- Environment and lookup invariants extracted from `ClaimVerify.runCertifiedKernelTrie`. -/
theorem runCertifiedKernelTrie_facts (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    FinalTrieInv ctx.trie ∧
    FinalEnvAgree env ctx ∧
    (∀ k, finalFind? ctx.trie k = env.find? k) ∧
    EnvWF env ∧
    StoreClosed env ∧
    RecCtorsResolved env ∧
    NatOpGuardInv env ∧
    EnvModelT V .verified env ∧
    PrimEnableValid ctx.prim env := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => simp only [hp] at h; cases h
  | some planned =>
    simp only [hp] at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => simp only [hc] at h; cases h
    | ok res =>
      simp only [hc] at h
      cases h
      exact checkDeclsTrieFinalWithFinal_facts V hc

/-- Trie well-formedness (`ctx.trie.WF`) and unenabled-prim invariant
(`ctx.prim = PrimEnable.none`) extracted from an accepted `checkDeclsTrieFinalFromWithFinal` run. -/
theorem checkDeclsTrieFinalFromWithFinal_trieWF_and_prim (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {env₀ env : Env .anon} {plannedNew : List (ConstantInfo .anon)}
    {ds : List (Declaration .anon)} {ctx : FinalEnv .anon}
    (h0 : EnvModelT V .verified env₀)
    (h : checkDeclsTrieFinalFromWithFinal fuel pre ev env₀ plannedNew ds = .ok (ctx, env)) :
    ctx.trie.WF ∧ ctx.prim = PrimEnable.none := by
  unfold checkDeclsTrieFinalFromWithFinal at h
  dsimp only at h
  by_cases hrcOk :
      addedRecCtorsOkIdx (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length env₀.consts = true
  case neg => simp [hrcOk] at h
  simp only [hrcOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hl : checkDeclsTrieFinalLoop fuel pre ev
      (mkFinalEnv (mkFinalTrieFrom env₀ plannedNew) env₀.consts.length,
        env₀.consts.length, env₀) ds with
  | error _ => simp only [hl] at h; exact nomatch h
  | ok st =>
    obtain ⟨ctx1, limit1, env1⟩ := st
    simp only [hl] at h
    split at h
    · rename_i hlim
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SilentM.ok.inj h)
      have hlimEq : limit1 = env₀.consts.length + plannedNew.length :=
        Nat.eq_of_beq_eq_true hlim
      have hinv := mkFinalTrieFrom_inv env₀ plannedNew
      have hag0 := mkFinalTrieFrom_agree env₀ plannedNew
      have hcaps0 := FinalCapsMatch.mkFinalEnv hag0
      have hrc0 : RecCtorsResolved env₀ :=
        RecCtorsResolved.of_added hag0 RecCtorsResolved.empty (List.append_nil _).symm
          (fun _ hk => nomatch hk) hrcOk
      have hnlaEnd : NoLateAux (mkFinalTrieFrom env₀ plannedNew) limit1 :=
        NoLateAux.of_bound (fun _ _ _ hf =>
          hlimEq ▸ mkFinalTrieFrom_bound env₀ plannedNew hf)
      obtain ⟨htrie', hprimEq, _, _, _, _, _, _, _⟩ :=
        checkDeclsTrieFinalLoop_envModelT (V := V) hinv hag0 hnlaEnd hcaps0 hrc0
          (PrimEnableValid.none env₀) h0 hl
      exact ⟨htrie'.symm ▸ mkFinalTrieFrom_wf env₀ plannedNew, hprimEq⟩
    · exact nomatch h

/-- Trie well-formedness (`ctx.trie.WF`) and `ctx.prim = PrimEnable.none` extracted from
`checkDeclsTrieFinalWithFinal` starting at `Env.empty`. -/
theorem checkDeclsTrieFinalWithFinal_trieWF_and_prim (V : Type w) [SetTheory V]
    {fuel : Nat} {pre : Bool} {ev : Evidences .anon}
    {planned : List (ConstantInfo .anon)} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : checkDeclsTrieFinalWithFinal fuel pre ev planned ds = .ok (ctx, env)) :
    ctx.trie.WF ∧ ctx.prim = PrimEnable.none :=
  checkDeclsTrieFinalFromWithFinal_trieWF_and_prim V EnvModelT.empty h

/-- Trie well-formedness (`ctx.trie.WF`) and `ctx.prim = PrimEnable.none` extracted from
`ClaimVerify.runCertifiedKernelTrie`. -/
theorem runCertifiedKernelTrie_trieWF_and_prim (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon}
    (h : runCertifiedKernelTrie pre ev ds = some (ctx, env)) :
    ctx.trie.WF ∧ ctx.prim = PrimEnable.none := by
  unfold runCertifiedKernelTrie at h
  cases hp : planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
  | none => simp only [hp] at h; cases h
  | some planned =>
    simp only [hp] at h
    cases hc : checkDeclsTrieFinalWithFinal claimKernelFuel pre ev planned ds with
    | error _ => simp only [hc] at h; cases h
    | ok res =>
      simp only [hc] at h
      cases h
      exact checkDeclsTrieFinalWithFinal_trieWF_and_prim V hc

/-! ## Section 2: `roleEqnsSpec?` 108/108 parity and `checkRoleEquationsPure` unpacking -/

/-- Exact 108/108 invertibility of `roleOfIdx? (roleIdx r)`. -/
theorem roleOfIdx?_roleIdx (r : Role) : roleOfIdx? (roleIdx r) = some r := by
  cases r <;> rfl

/-- Exact 108/108 bit-for-bit parity between `ClaimVerify.roleEqnsSpec?` and `Role.spec`. -/
theorem roleEqnsSpec?_eq (r : Role) :
    roleEqnsSpec? (roleIdx r) =
      match r.spec (md := .anon) with
      | .eqns lv _ eqs => some (lv, eqs)
      | _ => none := by
  cases r <;> rfl

theorem roleSpecKindNat_eq_5_iff (r : Role) :
    roleSpecKindNat r = 5 ↔ ∃ lv ty eqs, r.spec (md := .anon) = .eqns lv ty eqs := by
  unfold roleSpecKindNat
  cases r.spec (md := .anon) with
  | block _ | anchor _ _ | ops _ _ => simp
  | «axiom» _ _ => cases r.inert <;> simp
  | eqns lv ty eqs => exact ⟨fun _ => ⟨lv, ty, eqs, rfl⟩, fun _ => rfl⟩

theorem listAppendExpr_eq : ∀ (xs ys : List KExpr), listAppendExpr xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => by simp [listAppendExpr, listAppendExpr_eq xs ys]

private theorem levelParamsRangeAux_eq :
    ∀ (n i : Nat), levelParamsRangeAux i n = (List.range n).map (i + ·)
  | 0, _ => rfl
  | n + 1, i => by
    simp only [levelParamsRangeAux, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.add_zero]
    rw [levelParamsRangeAux_eq n (i + 1)]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply]
    omega

theorem levelParamsRange_eq (n : Nat) : levelParamsRange n = List.range n := by
  unfold levelParamsRange
  rw [levelParamsRangeAux_eq]
  simp

theorem levelParamsAsLevels_eq : ∀ (ps : List LevelParam),
    levelParamsAsLevels ps = ps.map Level.param
  | [] => rfl
  | p :: ps => by simp [levelParamsAsLevels, levelParamsAsLevels_eq ps]

theorem checkEqEvPairs_mem {ctx : FinalEnv .anon} {levels : Nat} :
    ∀ {eqs : List (Equation .anon)} {evs : List (Evidence (Key .anon × KExpr))},
      checkEqEvPairs ctx levels eqs evs = true →
      ∀ eq ∈ eqs, ∃ ev, checkOneRoleEqPure ctx levels eq ev = true
  | [], _, _, _, hmem => nomatch hmem
  | _ :: _, [], h, _, _ => by simp [checkEqEvPairs] at h
  | eq :: eqs, e :: es, h, eq', hmem => by
    simp only [checkEqEvPairs] at h
    cases h1 : checkOneRoleEqPure ctx levels eq e with
    | false => simp only [h1] at h; cases h
    | true =>
      simp only [h1] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨e, h1⟩
      · exact checkEqEvPairs_mem h eq' hrest

theorem checkRoleEquationsAux_mem {ctx : FinalEnv .anon} {evs : Evidences .anon} :
    ∀ {bs : List WRoleBinding},
      checkRoleEquationsAux ctx evs bs = true →
      ∀ {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)},
        r.spec (md := .anon) = .eqns lv ty eqs →
        (∃ b ∈ bs, b.roleIdx = roleIdx r) →
        ∀ eq ∈ eqs, ∃ ev, checkOneRoleEqPure ctx lv eq ev = true
  | [], _, _, _, _, _, _, ⟨_, hmem, _⟩, _, _ => nomatch hmem
  | b :: rest, h, r, lv, ty, eqs, hspec, ⟨b', hb', hidx⟩, eq, heq => by
    simp only [checkRoleEquationsAux] at h
    cases hr : roleOfIdx? b.roleIdx with
    | none => simp only [hr] at h; cases h
    | some rb =>
      simp only [hr] at h
      cases hsp : roleEqnsSpec? b.roleIdx with
      | none =>
        simp only [hsp] at h
        rcases List.mem_cons.mp hb' with rfl | hrest
        · rw [hidx, roleEqnsSpec?_eq, hspec] at hsp
          cases hsp
        · exact checkRoleEquationsAux_mem h hspec ⟨b', hrest, hidx⟩ eq heq
      | some p =>
        simp only [hsp] at h
        cases hok : checkEqEvPairs ctx p.1 p.2 (evidencesOfFO rb evs) with
        | false => simp only [hok] at h; cases h
        | true =>
          simp only [hok] at h
          rcases List.mem_cons.mp hb' with rfl | hrest
          · rw [hidx, roleOfIdx?_roleIdx] at hr
            injection hr with hrb
            subst rb
            rw [hidx, roleEqnsSpec?_eq, hspec] at hsp
            injection hsp with hp
            subst hp
            exact checkEqEvPairs_mem hok eq heq
          · exact checkRoleEquationsAux_mem h hspec ⟨b', hrest, hidx⟩ eq heq

/-- If `checkRoleEquationsPure ctx rt evs = true`, then every equation of every bound
`.eqns` role `r` passes `checkOneRoleEqPure`. -/
theorem checkRoleEquationsPure_mem {ctx : FinalEnv .anon} {rt : WRoleTable}
    {evs : Evidences .anon} (h : checkRoleEquationsPure ctx rt evs = true)
    {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)}
    (hspec : r.spec (md := .anon) = .eqns lv ty eqs)
    (hbound : ∃ b ∈ rt.bound, b.roleIdx = roleIdx r) :
    ∀ eq ∈ eqs, ∃ ev, checkOneRoleEqPure ctx lv eq ev = true :=
  checkRoleEquationsAux_mem h hspec hbound

/-! ## Section 3: Telescope closure, `Annot` inversion, and `stmtA = eqnsStmtExact e` -/

/-- Build a single λ or ∀ binder with metadata `m`. -/
def mkTeleBinder (isLam : Bool) (m : BinderMeta) (dom body : KExpr) : KExpr :=
  match isLam with
  | true => .lam dom body m
  | false => .forallE dom body m

/-- Fold a telescope over `domains` starting at fvar index `idx`, with uniform metadata `m`. -/
def foldTelescope (isLam : Bool) (m : BinderMeta) (idx : Nat) :
    List KExpr → KExpr → KExpr
  | [], body => body
  | dom :: rest, body =>
    mkTeleBinder isLam m dom ((foldTelescope isLam m (idx + 1) rest body).abstract1 idx 0)

/-- Fold a telescope over `(domain, pw)` pairs starting at fvar index `idx`. -/
def foldTelescopeMetas (isLam : Bool) (idx : Nat) :
    List (KExpr × PropWhen) → KExpr → KExpr
  | [], body => body
  | (dom, pw) :: rest, body =>
    mkTeleBinder isLam { pw } dom ((foldTelescopeMetas isLam (idx + 1) rest body).abstract1 idx 0)

theorem foldTelescope_eq_zipIdx_foldr (isLam : Bool) (m : BinderMeta) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      foldTelescope isLam m idx domains body =
        (domains.zipIdx idx).foldr (fun ti b => mkTeleBinder isLam m ti.1 (b.abstract1 ti.2 0)) body
  | [], _, _ => rfl
  | _ :: rest, idx, body => by
    simp only [foldTelescope, List.zipIdx_cons, List.foldr_cons]
    rw [foldTelescope_eq_zipIdx_foldr isLam m rest (idx + 1) body]

theorem foldTelescope_append (isLam : Bool) (m : BinderMeta) :
    ∀ (xs ys : List KExpr) (idx : Nat) (body : KExpr),
      foldTelescope isLam m idx (xs ++ ys) body =
        foldTelescope isLam m idx xs (foldTelescope isLam m (idx + xs.length) ys body)
  | [], _, _, _ => by simp [foldTelescope]
  | _ :: xs, ys, idx, body => by
    simp only [List.cons_append, List.length_cons, foldTelescope]
    rw [foldTelescope_append isLam m xs ys (idx + 1) body,
      show idx + 1 + xs.length = idx + (xs.length + 1) by omega]

private theorem zipIdx_add_foldr_forallE (n : Nat) (m : BinderMeta) :
    ∀ (ys : List KExpr) (k : Nat) (body : KExpr),
      (ys.zipIdx k).foldr (fun hj b => Expr.forallE hj.1 (b.abstract1 (n + hj.2) 0) m) body =
        foldTelescope false m (n + k) ys body
  | [], _, _ => rfl
  | _ :: ys, k, body => by
    simp only [List.zipIdx_cons, List.foldr_cons, foldTelescope, mkTeleBinder]
    rw [zipIdx_add_foldr_forallE n m ys (k + 1) body, show n + (k + 1) = n + k + 1 by omega]

/-- `eqnsSideExact e side` is `foldTelescope true (bmeta e.level) 0 e.vars side`. -/
theorem eqnsSideExact_eq_foldTelescope (e : Equation .anon) (side : KExpr) :
    eqnsSideExact e side = foldTelescope true (bmeta e.level) 0 e.vars side := by
  unfold eqnsSideExact
  rw [foldTelescope_eq_zipIdx_foldr]
  rfl

/-- `eqnsStmtExact e` is `foldTelescope false { pw := .ifAllZero [] } 0 (e.vars ++ e.hyps) eqApp`. -/
theorem eqnsStmtExact_eq_foldTelescope (e : Equation .anon) :
    eqnsStmtExact e =
      foldTelescope false { pw := .ifAllZero [] } 0 (e.vars ++ e.hyps)
        (.app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs) := by
  unfold eqnsStmtExact
  rw [foldTelescope_append, Nat.zero_add, foldTelescope_eq_zipIdx_foldr]
  have hhyps :
      (e.hyps.zipIdx 0).foldr
        (fun hj b => Expr.forallE hj.1 (b.abstract1 (e.vars.length + hj.2) 0) { pw := .ifAllZero [] })
        (.app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs) =
      foldTelescope false { pw := .ifAllZero [] } e.vars.length e.hyps
        (.app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs) :=
    zipIdx_add_foldr_forallE e.vars.length { pw := .ifAllZero [] } e.hyps 0 _
  rw [← hhyps]
  rfl

theorem closeRoleTelescopeAux_eq (isLam : Bool) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      closeRoleTelescopeAux isLam idx domains body =
        (foldTelescope isLam default idx domains body).abstractRange 0 idx 0
  | [], idx, body => by
    simp [closeRoleTelescopeAux, foldTelescope, abstractRangeFO_eq]
  | dom :: rest, idx, body => by
    simp only [closeRoleTelescopeAux, foldTelescope, abstractRangeFO_eq, Nat.succ_eq_add_one]
    rw [closeRoleTelescopeAux_eq isLam rest (idx + 1) body]
    cases isLam <;>
      simp only [mkTeleBinder, Expr.abstractRange] <;>
      rw [abstractRange_succ, Nat.zero_add]

/-- `ClaimVerify.closeRoleTelescopePure` equals `foldTelescope isLam default 0`. -/
theorem closeRoleTelescopePure_eq (isLam : Bool) (domains : List KExpr) (body : KExpr) :
    closeRoleTelescopePure isLam domains body = foldTelescope isLam default 0 domains body := by
  unfold closeRoleTelescopePure
  rw [closeRoleTelescopeAux_eq, abstractRange_zero]

theorem foldTelescopeMetas_uniform (isLam : Bool) (pw : PropWhen) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      foldTelescopeMetas isLam idx (domains.map fun d => (d, pw)) body =
        foldTelescope isLam { pw } idx domains body
  | [], _, _ => rfl
  | _ :: rest, idx, body => by
    simp only [List.map_cons, foldTelescopeMetas, foldTelescope]
    rw [foldTelescopeMetas_uniform isLam pw rest (idx + 1) body]

/-- Atom-only expression (no binders, `let`, or projections). -/
def isAtomExpr : KExpr → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => isAtomExpr f && isAtomExpr a
  | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => false

/-- Every `.fvar d ty` leaf in `e` carries type `dom`. -/
def fvarAtHasTy (d : Nat) (dom : KExpr) : KExpr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .fvar j ty => if j == d then exprEqFO ty dom else true
  | .app f a => fvarAtHasTy d dom f && fvarAtHasTy d dom a
  | .lam t b _ => fvarAtHasTy d dom t && fvarAtHasTy d dom b
  | .forallE t b _ => fvarAtHasTy d dom t && fvarAtHasTy d dom b
  | .letE t v b _ => fvarAtHasTy d dom t && fvarAtHasTy d dom v && fvarAtHasTy d dom b
  | .proj _ _ e => fvarAtHasTy d dom e

/-- Every domain and the body of a telescope is atom-only, `looseBVarsBounded 0`, and
annotations on `.fvar idx _` match the `idx`-th domain. -/
def teleAtomsOk (idx : Nat) : List KExpr → KExpr → Bool
  | [], body => isAtomExpr body && body.looseBVarsBounded 0
  | dom :: rest, body =>
    isAtomExpr dom && dom.looseBVarsBounded 0 &&
    rest.all (fvarAtHasTy idx dom) && fvarAtHasTy idx dom body &&
    teleAtomsOk (idx + 1) rest body

/-- All three telescopes checked for equation `e` satisfy `teleAtomsOk`. -/
def eqnAtomsOk (e : Equation .anon) : Bool :=
  let eqApp : KExpr := .app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs
  teleAtomsOk 0 (e.vars ++ e.hyps) eqApp &&
  teleAtomsOk 0 e.vars e.lhs &&
  teleAtomsOk 0 e.vars e.rhs

set_option maxRecDepth 200000 in
/-- Every equation of every role in `Ix.Kernel.Role` passes `eqnAtomsOk`. -/
theorem all_role_eqns_atomsOk (r : Role) : (eqnsOfRole r).all eqnAtomsOk = true := by
  cases r <;> decide

theorem annot_of_isAtomExpr : ∀ {d : Nat} {e e' : KExpr},
    isAtomExpr e = true → Rules.Annot d e e' → e' = e
  | _, _, _, _, .bvar | _, _, _, _, .fvar _ | _, _, _, _, .sort
  | _, _, _, _, .const | _, _, _, _, .lit => rfl
  | _, _, _, h, .app hf ha => by
    simp only [isAtomExpr, Bool.and_eq_true] at h
    rw [annot_of_isAtomExpr h.1 hf, annot_of_isAtomExpr h.2 ha]

private theorem looseBVarsBounded_abstract1_succ :
    ∀ (e : KExpr) (d c : Nat),
      e.looseBVarsBounded c = true → (e.abstract1 d c).looseBVarsBounded (c + 1) = true
  | .bvar i, _, c, h => by
    simp only [Expr.abstract1, Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢
    omega
  | .fvar j _, d, c, _ => by
    unfold Expr.abstract1
    split <;> simp [Expr.looseBVarsBounded]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, d, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ f d c h.1, looseBVarsBounded_abstract1_succ a d c h.2⟩
  | .lam t b _, d, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ t d c h.1,
      looseBVarsBounded_abstract1_succ b d (c + 1) h.2⟩
  | .forallE t b _, d, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_abstract1_succ t d c h.1,
      looseBVarsBounded_abstract1_succ b d (c + 1) h.2⟩
  | .letE t v b _, d, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.abstract1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨looseBVarsBounded_abstract1_succ t d c h.1.1,
      looseBVarsBounded_abstract1_succ v d c h.1.2⟩,
      looseBVarsBounded_abstract1_succ b d (c + 1) h.2⟩
  | .proj _ _ e, d, c, h => looseBVarsBounded_abstract1_succ e d c h

private theorem fvarAtHasTy_abstract1 (d j : Nat) (dom : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      fvarAtHasTy d dom e = true → fvarAtHasTy d dom (e.abstract1 j c) = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar k ty, c, h => by
    unfold Expr.abstract1
    split
    · rfl
    · exact h
  | .app f a, c, h => by
    simp only [fvarAtHasTy, Bool.and_eq_true] at h
    simp only [Expr.abstract1, fvarAtHasTy, Bool.and_eq_true]
    exact ⟨fvarAtHasTy_abstract1 d j dom f c h.1, fvarAtHasTy_abstract1 d j dom a c h.2⟩
  | .lam t b _, c, h => by
    simp only [fvarAtHasTy, Bool.and_eq_true] at h
    simp only [Expr.abstract1, fvarAtHasTy, Bool.and_eq_true]
    exact ⟨fvarAtHasTy_abstract1 d j dom t c h.1, fvarAtHasTy_abstract1 d j dom b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [fvarAtHasTy, Bool.and_eq_true] at h
    simp only [Expr.abstract1, fvarAtHasTy, Bool.and_eq_true]
    exact ⟨fvarAtHasTy_abstract1 d j dom t c h.1, fvarAtHasTy_abstract1 d j dom b (c + 1) h.2⟩
  | .letE t v b _, c, h => by
    simp only [fvarAtHasTy, Bool.and_eq_true] at h
    simp only [Expr.abstract1, fvarAtHasTy, Bool.and_eq_true]
    exact ⟨⟨fvarAtHasTy_abstract1 d j dom t c h.1.1,
      fvarAtHasTy_abstract1 d j dom v c h.1.2⟩,
      fvarAtHasTy_abstract1 d j dom b (c + 1) h.2⟩
  | .proj _ _ e, c, h => fvarAtHasTy_abstract1 d j dom e c h

private theorem instantiate1_abstract1_of_fvarAtHasTy (d : Nat) (dom : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      e.looseBVarsBounded c = true →
      fvarAtHasTy d dom e = true →
      (e.abstract1 d c).instantiate1 (.fvar d dom) c = e
  | .bvar i, c, hlbb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlbb
    change (if i = c then Expr.fvar d dom else if i > c then .bvar (i - 1) else .bvar i) = .bvar i
    split
    · omega
    · split
      · omega
      · rfl
  | .fvar j ty, c, _, hty => by
    unfold Expr.abstract1
    split
    · rename_i hjd
      subst j
      simp only [fvarAtHasTy, beq_self_eq_true, ↓reduceIte, exprEqFO_eq, beq_iff_eq] at hty
      subst ty
      simp only [Expr.instantiate1, ↓reduceIte]
    · rfl
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, hlbb, hty => by
    simp only [Expr.looseBVarsBounded, fvarAtHasTy, Bool.and_eq_true] at hlbb hty
    simp only [Expr.abstract1, Expr.instantiate1,
      instantiate1_abstract1_of_fvarAtHasTy d dom f c hlbb.1 hty.1,
      instantiate1_abstract1_of_fvarAtHasTy d dom a c hlbb.2 hty.2]
  | .lam t b _, c, hlbb, hty => by
    simp only [Expr.looseBVarsBounded, fvarAtHasTy, Bool.and_eq_true] at hlbb hty
    simp only [Expr.abstract1, Expr.instantiate1,
      instantiate1_abstract1_of_fvarAtHasTy d dom t c hlbb.1 hty.1,
      instantiate1_abstract1_of_fvarAtHasTy d dom b (c + 1) hlbb.2 hty.2]
  | .forallE t b _, c, hlbb, hty => by
    simp only [Expr.looseBVarsBounded, fvarAtHasTy, Bool.and_eq_true] at hlbb hty
    simp only [Expr.abstract1, Expr.instantiate1,
      instantiate1_abstract1_of_fvarAtHasTy d dom t c hlbb.1 hty.1,
      instantiate1_abstract1_of_fvarAtHasTy d dom b (c + 1) hlbb.2 hty.2]
  | .letE t v b _, c, hlbb, hty => by
    simp only [Expr.looseBVarsBounded, fvarAtHasTy, Bool.and_eq_true] at hlbb hty
    simp only [Expr.abstract1, Expr.instantiate1,
      instantiate1_abstract1_of_fvarAtHasTy d dom t c hlbb.1.1 hty.1.1,
      instantiate1_abstract1_of_fvarAtHasTy d dom v c hlbb.1.2 hty.1.2,
      instantiate1_abstract1_of_fvarAtHasTy d dom b (c + 1) hlbb.2 hty.2]
  | .proj _ _ e, c, hlbb, hty => by
    simp only [Expr.abstract1, Expr.instantiate1,
      instantiate1_abstract1_of_fvarAtHasTy d dom e c hlbb hty]

private theorem foldTelescope_lbb0 (isLam : Bool) (m : BinderMeta) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      teleAtomsOk idx domains body = true →
      (foldTelescope isLam m idx domains body).looseBVarsBounded 0 = true
  | [], _, _, h => by
    simp only [teleAtomsOk, Bool.and_eq_true] at h
    exact h.2
  | dom :: rest, idx, body, h => by
    simp only [teleAtomsOk, Bool.and_eq_true] at h
    have hrest := foldTelescope_lbb0 isLam m rest (idx + 1) body h.2
    cases isLam <;>
      simp only [foldTelescope, mkTeleBinder, Expr.looseBVarsBounded, Bool.and_eq_true] <;>
      exact ⟨h.1.1.1.2, looseBVarsBounded_abstract1_succ _ idx 0 hrest⟩

private theorem foldTelescope_fvarAtHasTy (isLam : Bool) (m : BinderMeta) (d : Nat) (dom₀ : KExpr) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      domains.all (fvarAtHasTy d dom₀) = true →
      fvarAtHasTy d dom₀ body = true →
      fvarAtHasTy d dom₀ (foldTelescope isLam m idx domains body) = true
  | [], _, _, _, hb => hb
  | dom :: rest, idx, body, hds, hb => by
    simp only [List.all_cons, Bool.and_eq_true] at hds
    have hrest := foldTelescope_fvarAtHasTy isLam m d dom₀ rest (idx + 1) body hds.2 hb
    cases isLam <;>
      simp only [foldTelescope, mkTeleBinder, fvarAtHasTy, Bool.and_eq_true] <;>
      exact ⟨hds.1, fvarAtHasTy_abstract1 d idx dom₀ _ 0 hrest⟩

private theorem foldTelescopeMetas_lbb0 (isLam : Bool) :
    ∀ (pairs : List (KExpr × PropWhen)) (idx : Nat) (body : KExpr),
      teleAtomsOk idx (pairs.map Prod.fst) body = true →
      (foldTelescopeMetas isLam idx pairs body).looseBVarsBounded 0 = true
  | [], _, _, h => by
    simp only [List.map_nil, teleAtomsOk, Bool.and_eq_true] at h
    exact h.2
  | (_, _) :: rest, idx, body, h => by
    simp only [List.map_cons, teleAtomsOk, Bool.and_eq_true] at h
    have hrest := foldTelescopeMetas_lbb0 isLam rest (idx + 1) body h.2
    cases isLam <;>
      simp only [foldTelescopeMetas, mkTeleBinder, Expr.looseBVarsBounded, Bool.and_eq_true] <;>
      exact ⟨h.1.1.1.2, looseBVarsBounded_abstract1_succ _ idx 0 hrest⟩

private theorem foldTelescopeMetas_fvarAtHasTy (isLam : Bool) (d : Nat) (dom₀ : KExpr) :
    ∀ (pairs : List (KExpr × PropWhen)) (idx : Nat) (body : KExpr),
      (pairs.map Prod.fst).all (fvarAtHasTy d dom₀) = true →
      fvarAtHasTy d dom₀ body = true →
      fvarAtHasTy d dom₀ (foldTelescopeMetas isLam idx pairs body) = true
  | [], _, _, _, hb => hb
  | (_, _) :: rest, idx, body, hds, hb => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hds
    have hrest := foldTelescopeMetas_fvarAtHasTy isLam d dom₀ rest (idx + 1) body hds.2 hb
    cases isLam <;>
      simp only [foldTelescopeMetas, mkTeleBinder, fvarAtHasTy, Bool.and_eq_true] <;>
      exact ⟨hds.1, fvarAtHasTy_abstract1 d idx dom₀ _ 0 hrest⟩

private theorem annot_forallE_inv {d : Nat} {ty body out : KExpr} {mb : BinderMeta}
    (h : Rules.Annot d (.forallE ty body mb) out) :
    ∃ ty' body' pw, Rules.Annot d ty ty' ∧
      Rules.Annot (d + 1) (body.instantiate1 (.fvar d ty')) body' ∧
      out = .forallE ty' (body'.abstract1 d) { mb with pw } := by
  cases h with
  | forallE h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

private theorem annot_lam_inv {d : Nat} {ty body out : KExpr} {mb : BinderMeta}
    (h : Rules.Annot d (.lam ty body mb) out) :
    ∃ ty' body' pw, Rules.Annot d ty ty' ∧
      Rules.Annot (d + 1) (body.instantiate1 (.fvar d ty')) body' ∧
      out = .lam ty' (body'.abstract1 d) { mb with pw } := by
  cases h with
  | lam h1 h2 => exact ⟨_, _, _, h1, h2, rfl⟩

/-- Inverting `Rules.Annot` on a `foldTelescope` whose domains and body satisfy `teleAtomsOk`:
the annotated result is identical except for the outer binders' `PropWhen` metadata. -/
theorem annot_foldTelescope_inv (isLam : Bool) :
    ∀ (domains : List KExpr) (idx : Nat) (body out : KExpr),
      teleAtomsOk idx domains body = true →
      Rules.Annot idx (foldTelescope isLam default idx domains body) out →
      ∃ pairs : List (KExpr × PropWhen),
        pairs.map Prod.fst = domains ∧
        out = foldTelescopeMetas isLam idx pairs body
  | [], idx, body, out, hok, hann => by
    simp only [teleAtomsOk, Bool.and_eq_true] at hok
    exact ⟨[], rfl, annot_of_isAtomExpr hok.1 hann⟩
  | dom :: rest, idx, body, out, hok, hann => by
    simp only [teleAtomsOk, Bool.and_eq_true] at hok
    have hopen :
        ((foldTelescope isLam default (idx + 1) rest body).abstract1 idx 0).instantiate1
          (.fvar idx dom) 0 =
        foldTelescope isLam default (idx + 1) rest body :=
      instantiate1_abstract1_of_fvarAtHasTy idx dom _ 0
        (foldTelescope_lbb0 isLam default rest (idx + 1) body hok.2)
        (foldTelescope_fvarAtHasTy isLam default idx dom rest (idx + 1) body hok.1.1.2 hok.1.2)
    cases isLam with
    | false =>
      simp only [foldTelescope, mkTeleBinder] at hann
      obtain ⟨ty', body', pw, hdom, hbody, rfl⟩ := annot_forallE_inv hann
      have hdEq := annot_of_isAtomExpr hok.1.1.1.1 hdom
      subst ty'
      rw [hopen] at hbody
      obtain ⟨pairs, hmap, hout⟩ :=
        annot_foldTelescope_inv false rest (idx + 1) body body' hok.2 hbody
      refine ⟨(dom, pw) :: pairs, by simp [hmap], ?_⟩
      rw [hout]
      rfl
    | true =>
      simp only [foldTelescope, mkTeleBinder] at hann
      obtain ⟨ty', body', pw, hdom, hbody, rfl⟩ := annot_lam_inv hann
      have hdEq := annot_of_isAtomExpr hok.1.1.1.1 hdom
      subst ty'
      rw [hopen] at hbody
      obtain ⟨pairs, hmap, hout⟩ :=
        annot_foldTelescope_inv true rest (idx + 1) body body' hok.2 hbody
      refine ⟨(dom, pw) :: pairs, by simp [hmap], ?_⟩
      rw [hout]
      rfl

/-- Under `env.find? eqName = some eqA`, any full-grade inference on `@Eq.{u} C a b` yields `Prop`. -/
theorem infer_eqApp_sort {env : Env .anon}
    (heq : env.find? eqName = some eqA)
    {d : Nat} {u : KLevel} {C a b ty : KExpr}
    (h : Rules.Infer env .full d (.app (.app (.app (.const eqName [u]) C) a) b) ty) :
    ty = .sort .zero := by
  obtain ⟨_, _, body3, _, _, hf3, hr3, -, -, rfl⟩ := Rules.Infer.app_inv h
  obtain ⟨_, _, body2, _, _, hf2, hr2, -, -, rfl⟩ := Rules.Infer.app_inv hf3
  obtain ⟨_, _, body1, _, _, hf1, hr1, -, -, rfl⟩ := Rules.Infer.app_inv hf2
  obtain ⟨ci, hci, -, -, rfl⟩ := Rules.Infer.const_inv hf1
  rw [heq] at hci
  injection hci with hciEq
  subst hciEq
  obtain ⟨hlps, _, _, _, hty⟩ := eqA_type_shape
  rw [hlps, hty] at hr1
  simp only [Expr.instantiateLevelParams] at hr1
  have h1 := Rules.Red.rigid hr1 rfl
  injection h1 with _ hbody1 _
  rw [hbody1] at hr2
  simp only [Expr.instantiate1] at hr2
  have h2 := Rules.Red.rigid hr2 rfl
  injection h2 with _ hbody2 _
  rw [hbody2] at hr3
  simp only [Expr.instantiate1] at hr3
  have h3 := Rules.Red.rigid hr3 rfl
  injection h3 with _ hbody3 _
  rw [hbody3]
  rfl

private theorem infer_forallE_foldTelescopeMetas_prop {env : Env .anon}
    (heq : env.find? eqName = some eqA) {u : KLevel} {C a b : KExpr} :
    ∀ (pairs : List (KExpr × PropWhen)) (idx : Nat) (ty : KExpr),
      teleAtomsOk idx (pairs.map Prod.fst) (.app (.app (.app (.const eqName [u]) C) a) b) = true →
      Rules.Infer env .full idx
        (foldTelescopeMetas false idx pairs (.app (.app (.app (.const eqName [u]) C) a) b)) ty →
      (∃ v, ty = .sort v ∧ v.zeronessOf = .ifAllZero []) ∧
      pairs = (pairs.map Prod.fst).map (fun d => (d, .ifAllZero []))
  | [], _, _, _, hInf =>
    ⟨⟨.zero, infer_eqApp_sort heq hInf, rfl⟩, rfl⟩
  | (dom, pw) :: rest, idx, ty, hok, hInf => by
    simp only [List.map_cons, teleAtomsOk, Bool.and_eq_true] at hok
    simp only [foldTelescopeMetas, mkTeleBinder] at hInf
    obtain ⟨_, u0, bs, v, _, _, hbs, hrv, hpw, rfl⟩ := Rules.Infer.forallE_inv hInf
    have hopen :
        ((foldTelescopeMetas false (idx + 1) rest
            (.app (.app (.app (.const eqName [u]) C) a) b)).abstract1 idx 0).instantiate1
          (.fvar idx dom) 0 =
        foldTelescopeMetas false (idx + 1) rest
          (.app (.app (.app (.const eqName [u]) C) a) b) :=
      instantiate1_abstract1_of_fvarAtHasTy idx dom _ 0
        (foldTelescopeMetas_lbb0 false rest (idx + 1) _ hok.2)
        (foldTelescopeMetas_fvarAtHasTy false idx dom rest (idx + 1) _ hok.1.1.2 hok.1.2)
    rw [hopen] at hbs
    obtain ⟨⟨v', hbsEq, hv'z⟩, hrestEq⟩ :=
      infer_forallE_foldTelescopeMetas_prop heq rest (idx + 1) bs hok.2 hbs
    rw [hbsEq] at hrv
    have hvv' : v = v' := Rules.Red.sort_eq hrv
    subst hvv'
    have hpw0 : pw = .ifAllZero [] := hpw.symm.trans hv'z
    subst hpw0
    refine ⟨⟨.imax u0 v, rfl, ?_⟩, ?_⟩
    · exact hv'z
    · simp only [List.map_cons]
      exact congrArg (List.cons (dom, .ifAllZero [])) hrestEq

/-- **Unconditional statement-annotation rigidity**: whenever `stmtA` is obtained by
annotating `closeRoleTelescopePure false (listAppendExpr e.vars e.hyps) eqExpr` and
passes full-grade inference over an environment with `env.find? eqName = some eqA`,
`stmtA = eqnsStmtExact e` holds bit-for-bit. -/
theorem stmtA_eq_eqnsStmtExact {env : Env .anon}
    (heq : env.find? eqName = some eqA)
    {e : Equation .anon} (hok : eqnAtomsOk e = true)
    {stmtA sTy : KExpr}
    (hann : Rules.Annot 0
      (closeRoleTelescopePure false (listAppendExpr e.vars e.hyps)
        (.app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs)) stmtA)
    (hInf : Rules.Infer env .full 0 stmtA sTy) :
    stmtA = eqnsStmtExact e := by
  simp only [eqnAtomsOk, Bool.and_eq_true] at hok
  rw [listAppendExpr_eq, closeRoleTelescopePure_eq] at hann
  obtain ⟨pairs, hmap, rfl⟩ := annot_foldTelescope_inv false (e.vars ++ e.hyps) 0 _ stmtA hok.1.1 hann
  have hok' : teleAtomsOk 0 (pairs.map Prod.fst)
      (.app (.app (.app (.const eqName [e.level]) e.carrier) e.lhs) e.rhs) = true := by
    rw [hmap]; exact hok.1.1
  obtain ⟨-, hpairs⟩ := infer_forallE_foldTelescopeMetas_prop heq pairs 0 sTy hok' hInf
  rw [hpairs, hmap, foldTelescopeMetas_uniform, eqnsStmtExact_eq_foldTelescope]

private theorem lamPw_of_isAtomExpr : ∀ {e : KExpr}, isAtomExpr e = true → e.lamPw = none
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .app _ _, _ => rfl

private theorem infer_lam_foldTelescopeMetas_inv {env : Env .anon} :
    ∀ (pairs : List (KExpr × PropWhen)) (idx : Nat) (body ty : KExpr),
      pairs ≠ [] →
      teleAtomsOk idx (pairs.map Prod.fst) body = true →
      Rules.Infer env .full idx (foldTelescopeMetas true idx pairs body) ty →
      ∃ (pw : PropWhen) (bt : KExpr),
        pairs = (pairs.map Prod.fst).map (fun d => (d, pw)) ∧
        Rules.Infer env .full (idx + pairs.length) body bt ∧
        ((∃ (btt : KExpr) (v : KLevel),
            Rules.Infer env .io (idx + pairs.length) bt btt ∧
            Rules.Red env (idx + pairs.length) btt (.sort v) ∧
            v.zeronessOf = pw) ∨
          typeSortPW env.find? bt = some pw)
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | [(dom, pw)], idx, body, ty, _, hok, hInf => by
    simp only [List.map_cons, List.map_nil, teleAtomsOk, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hok
    simp only [foldTelescopeMetas, mkTeleBinder] at hInf
    have hopen : (body.abstract1 idx 0).instantiate1 (.fvar idx dom) 0 = body :=
      instantiate1_abstract1_of_fvarAtHasTy idx dom body 0 hok.2.2 hok.1.2
    cases hInf with
    | lam _ _ hbt _ hbtt hrt hz =>
      have hnone : (body.abstract1 idx 0).lamPw = none := by
        rw [lamPw_abstract1]; exact lamPw_of_isAtomExpr hok.2.1
      rw [hopen] at hbt
      exact ⟨pw, _, rfl, hbt, Or.inl ⟨_, _, hbtt hnone, hrt hnone, hz hnone⟩⟩
    | lamPW _ _ hbt _ hts =>
      rw [hopen] at hbt
      exact ⟨pw, _, rfl, hbt, Or.inr hts⟩
  | (dom, pw) :: (dom2, pw2) :: rest, idx, body, ty, _, hok, hInf => by
    change ((((isAtomExpr dom && dom.looseBVarsBounded 0) &&
        (((dom2, pw2) :: rest).map Prod.fst).all (fvarAtHasTy idx dom)) &&
        fvarAtHasTy idx dom body) &&
        teleAtomsOk (idx + 1) (((dom2, pw2) :: rest).map Prod.fst) body) = true at hok
    have hok1 := (Bool.and_eq_true _ _).mp hok
    have hok2 := (Bool.and_eq_true _ _).mp hok1.1
    have hok3 := (Bool.and_eq_true _ _).mp hok2.1
    change Rules.Infer env .full idx
      (.lam dom ((foldTelescopeMetas true (idx + 1) ((dom2, pw2) :: rest) body).abstract1 idx 0) { pw })
      ty at hInf
    have hsome :
        ((foldTelescopeMetas true (idx + 1) ((dom2, pw2) :: rest) body).abstract1 idx 0).lamPw =
          some pw2 := by
      rw [lamPw_abstract1]
      rfl
    cases hInf with
    | lam _ _ hbt hpw _ _ _ =>
      have hopen :
          ((foldTelescopeMetas true (idx + 1) ((dom2, pw2) :: rest) body).abstract1 idx 0).instantiate1
            (.fvar idx dom) 0 =
          foldTelescopeMetas true (idx + 1) ((dom2, pw2) :: rest) body :=
        instantiate1_abstract1_of_fvarAtHasTy idx dom _ 0
          (foldTelescopeMetas_lbb0 true ((dom2, pw2) :: rest) (idx + 1) body hok1.2)
          (foldTelescopeMetas_fvarAtHasTy true idx dom ((dom2, pw2) :: rest) (idx + 1) body hok3.2 hok2.2)
      have hpwEq : pw = pw2 := hpw pw2 hsome
      rw [hopen] at hbt
      obtain ⟨pw', bt, hrestEq, hIbt, hsort⟩ :=
        infer_lam_foldTelescopeMetas_inv ((dom2, pw2) :: rest) (idx + 1) body _
          (by simp) hok1.2 hbt
      have hpw2Eq : pw2 = pw' := by
        have hhead := congrArg List.head? hrestEq
        simp only [List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
        exact hhead.2
      subst pw
      subst pw2
      have hlen : idx + 1 + ((dom2, pw') :: rest).length =
          idx + ((dom, pw') :: (dom2, pw') :: rest).length := by
        simp only [List.length_cons]
        omega
      refine ⟨pw', bt, ?_, hlen ▸ hIbt, ?_⟩
      · change (dom, pw') :: (dom2, pw') :: rest =
          (dom, pw') :: (((dom2, pw') :: rest).map Prod.fst).map (fun d => (d, pw'))
        exact congrArg (List.cons (dom, pw')) hrestEq
      · rcases hsort with ⟨btt, v, hIbtt, hRv, hvz⟩ | hts
        · exact Or.inl ⟨btt, v, hlen ▸ hIbtt, hlen ▸ hRv, hvz⟩
        · exact Or.inr hts
    | lamPW _ _ _ hnone _ =>
      rw [hsome] at hnone
      exact nomatch hnone

/-! ## Section 4: Automatic `annotateFinal` identity on `allBindersPwWritten` terms -/

/-- `e` contains no `.letE` or `.proj` nodes and every binder already has written
`PropWhen` metadata (`pwWritten m.pw = true`, i.e., `m.pw ≠ .never`). -/
def allBindersPwWritten : KExpr → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => allBindersPwWritten f && allBindersPwWritten a
  | .lam t b m => pwWritten m.pw && allBindersPwWritten t && allBindersPwWritten b
  | .forallE t b m => pwWritten m.pw && allBindersPwWritten t && allBindersPwWritten b
  | .letE _ _ _ _ => false
  | .proj _ _ _ => false

private theorem fvarRange_le_of_fvarsLtDeep {k : Nat} {e : KExpr} (h : FvarsLtDeep k e) :
    e.fvarRange ≤ k := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => exact Nat.zero_le _
  | fvar _ _ _ => exact h.1
  | app _ _ ihf iha => exact Nat.max_le.mpr ⟨ihf h.1, iha h.2⟩
  | lam _ _ _ iht ihb => exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | forallE _ _ _ iht ihb => exact Nat.max_le.mpr ⟨iht h.1, ihb h.2⟩
  | letE _ _ _ _ iht ihv ihb =>
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨iht h.1, ihv h.2.1⟩, ihb h.2.2⟩
  | proj _ _ _ ihe => exact ihe h

private theorem allBindersPwWritten_instantiate1_fvar (d : Nat) (ty : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      allBindersPwWritten e = true →
      allBindersPwWritten (e.instantiate1 (.fvar d ty) c) = true
  | .bvar i, c, _ => by
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, h => by
    simp only [allBindersPwWritten, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWritten, Bool.and_eq_true]
    exact ⟨allBindersPwWritten_instantiate1_fvar d ty f c h.1,
      allBindersPwWritten_instantiate1_fvar d ty a c h.2⟩
  | .lam t b _, c, h => by
    simp only [allBindersPwWritten, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWritten, Bool.and_eq_true]
    exact ⟨⟨h.1.1, allBindersPwWritten_instantiate1_fvar d ty t c h.1.2⟩,
      allBindersPwWritten_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [allBindersPwWritten, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWritten, Bool.and_eq_true]
    exact ⟨⟨h.1.1, allBindersPwWritten_instantiate1_fvar d ty t c h.1.2⟩,
      allBindersPwWritten_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .letE _ _ _ _, _, h | .proj _ _ _, _, h => nomatch h

private theorem looseBVarsBounded_instantiate1_fvar (d : Nat) (ty : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      e.looseBVarsBounded (c + 1) = true →
      (e.instantiate1 (.fvar d ty) c).looseBVarsBounded c = true
  | .bvar i, c, h => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    unfold Expr.instantiate1
    split
    · rfl
    · split
      · simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
      · simp only [Expr.looseBVarsBounded, decide_eq_true_eq]; omega
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_fvar d ty f c h.1,
      looseBVarsBounded_instantiate1_fvar d ty a c h.2⟩
  | .lam t b _, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_fvar d ty t c h.1,
      looseBVarsBounded_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨looseBVarsBounded_instantiate1_fvar d ty t c h.1,
      looseBVarsBounded_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨⟨looseBVarsBounded_instantiate1_fvar d ty t c h.1.1,
      looseBVarsBounded_instantiate1_fvar d ty v c h.1.2⟩,
      looseBVarsBounded_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .proj _ _ e, c, h => looseBVarsBounded_instantiate1_fvar d ty e c h

private theorem fvarRange_instantiate1_fvar_le (d : Nat) (ty : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      e.fvarRange ≤ d → (e.instantiate1 (.fvar d ty) c).fvarRange ≤ d + 1
  | .bvar i, c, _ => by
    unfold Expr.instantiate1
    split
    · simp [Expr.fvarRange]
    · split <;> simp [Expr.fvarRange]
  | .fvar idx _, _, h => by
    simp only [Expr.instantiate1, Expr.fvarRange] at h ⊢; omega
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => Nat.zero_le _
  | .app f a, c, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨fvarRange_instantiate1_fvar_le d ty f c h.1,
      fvarRange_instantiate1_fvar_le d ty a c h.2⟩
  | .lam t b _, c, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨fvarRange_instantiate1_fvar_le d ty t c h.1,
      fvarRange_instantiate1_fvar_le d ty b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨fvarRange_instantiate1_fvar_le d ty t c h.1,
      fvarRange_instantiate1_fvar_le d ty b (c + 1) h.2⟩
  | .letE t v b _, c, h => by
    simp only [Expr.fvarRange, Nat.max_le] at h
    simp only [Expr.instantiate1, Expr.fvarRange, Nat.max_le]
    exact ⟨⟨fvarRange_instantiate1_fvar_le d ty t c h.1.1,
      fvarRange_instantiate1_fvar_le d ty v c h.1.2⟩,
      fvarRange_instantiate1_fvar_le d ty b (c + 1) h.2⟩
  | .proj _ _ e, c, h => fvarRange_instantiate1_fvar_le d ty e c h

private theorem abstract1_instantiate1_fvar (d : Nat) (ty : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      e.looseBVarsBounded (c + 1) = true →
      e.fvarRange ≤ d →
      (e.instantiate1 (.fvar d ty) c).abstract1 d c = e
  | .bvar i, c, hlbb, _ => by
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlbb
    unfold Expr.instantiate1
    by_cases hic : i = c
    · subst hic; simp [Expr.abstract1]
    · simp [hic, show ¬ (i > c) by omega, Expr.abstract1]
  | .fvar idx t, c, _, hfr => by
    simp only [Expr.fvarRange] at hfr
    simp [Expr.instantiate1, Expr.abstract1, show idx ≠ d by omega]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => rfl
  | .app f a, c, hlbb, hfr => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    simp only [Expr.fvarRange, Nat.max_le] at hfr
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar d ty f c hlbb.1 hfr.1,
      abstract1_instantiate1_fvar d ty a c hlbb.2 hfr.2]
  | .lam t b _, c, hlbb, hfr => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    simp only [Expr.fvarRange, Nat.max_le] at hfr
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar d ty t c hlbb.1 hfr.1,
      abstract1_instantiate1_fvar d ty b (c + 1) hlbb.2 hfr.2]
  | .forallE t b _, c, hlbb, hfr => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    simp only [Expr.fvarRange, Nat.max_le] at hfr
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar d ty t c hlbb.1 hfr.1,
      abstract1_instantiate1_fvar d ty b (c + 1) hlbb.2 hfr.2]
  | .letE t v b _, c, hlbb, hfr => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbb
    simp only [Expr.fvarRange, Nat.max_le] at hfr
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar d ty t c hlbb.1.1 hfr.1.1,
      abstract1_instantiate1_fvar d ty v c hlbb.1.2 hfr.1.2,
      abstract1_instantiate1_fvar d ty b (c + 1) hlbb.2 hfr.2]
  | .proj _ _ e, c, hlbb, hfr => by
    simp only [Expr.instantiate1, Expr.abstract1,
      abstract1_instantiate1_fvar d ty e c hlbb hfr]

/-- Whenever `e` has no `.letE`/`.proj` nodes and every binder carries written `PropWhen`
metadata (such as any `∀ ..., Eq ...` theorem statement), `annotateFinal` is the identity. -/
theorem annotateFinal_eq_self_of_pwWritten {ctx : FinalEnv .anon} :
    ∀ (fuel depth : Nat) (e out : KExpr),
      allBindersPwWritten e = true →
      e.looseBVarsBounded 0 = true →
      e.fvarRange ≤ depth →
      annotateFinal fuel ctx false depth e = .ok out →
      out = e
  | 0, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, depth, e, out, hpw, hlbb, hfr, h => by
    cases e with
    | bvar _ | sort _ | const _ _ =>
      exact (SilentM.ok.inj h).symm
    | fvar idx _ =>
      simp only [annotateFinal] at h
      split at h
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
    | lit l =>
      cases l <;> (simp only [annotateFinal] at h; split at h)
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
    | letE _ _ _ _ | proj _ _ _ => exact nomatch hpw
    | app f a =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.app f a)) (.app f a) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWritten fuel _ (.app f a) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWritten, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hf : annotateFinal fuel ctx false depth f with
        | error _ => simp only [hf] at h; exact nomatch h
        | ok f' =>
          simp only [hf] at h
          cases ha : annotateFinal fuel ctx false depth a with
          | error _ => simp only [ha] at h; exact nomatch h
          | ok a' =>
            simp only [ha] at h
            obtain rfl := SilentM.ok.inj h
            rw [annotateFinal_eq_self_of_pwWritten fuel depth f f' hpw.1 hlbb.1 hfr.1 hf,
              annotateFinal_eq_self_of_pwWritten fuel depth a a' hpw.2 hlbb.2 hfr.2 ha]
    | forallE ty body mb =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.forallE ty body mb))
            (.forallE ty body mb) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWritten fuel _ (.forallE ty body mb) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWritten, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hty : annotateFinal fuel ctx false depth ty with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ty' =>
          simp only [hty] at h
          have htyEq := annotateFinal_eq_self_of_pwWritten fuel depth ty ty' hpw.1.2 hlbb.1 hfr.1 hty
          subst ty'
          rw [instantiate1FO_eq] at h
          cases hb : annotateFinal fuel ctx false (depth + 1) (body.instantiate1 (.fvar depth ty) 0) with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok body' =>
            simp only [hb] at h
            have hbEq := annotateFinal_eq_self_of_pwWritten fuel (depth + 1)
              (body.instantiate1 (.fvar depth ty) 0) body'
              (allBindersPwWritten_instantiate1_fvar depth ty body 0 hpw.2)
              (looseBVarsBounded_instantiate1_fvar depth ty body 0 hlbb.2)
              (fvarRange_instantiate1_fvar_le depth ty body 0 hfr.2) hb
            subst body'
            simp only [Bool.false_or, hpw.1.1, ↓reduceIte, abstract1FO_eq] at h
            obtain rfl := SilentM.ok.inj h
            rw [abstract1_instantiate1_fvar depth ty body 0 hlbb.2 hfr.2]
    | lam ty body mb =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.lam ty body mb))
            (.lam ty body mb) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWritten fuel _ (.lam ty body mb) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWritten, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hty : annotateFinal fuel ctx false depth ty with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ty' =>
          simp only [hty] at h
          have htyEq := annotateFinal_eq_self_of_pwWritten fuel depth ty ty' hpw.1.2 hlbb.1 hfr.1 hty
          subst ty'
          rw [instantiate1FO_eq] at h
          cases hb : annotateFinal fuel ctx false (depth + 1) (body.instantiate1 (.fvar depth ty) 0) with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok body' =>
            simp only [hb] at h
            have hbEq := annotateFinal_eq_self_of_pwWritten fuel (depth + 1)
              (body.instantiate1 (.fvar depth ty) 0) body'
              (allBindersPwWritten_instantiate1_fvar depth ty body 0 hpw.2)
              (looseBVarsBounded_instantiate1_fvar depth ty body 0 hlbb.2)
              (fvarRange_instantiate1_fvar_le depth ty body 0 hfr.2) hb
            subst body'
            simp only [Bool.false_or, hpw.1.1, ↓reduceIte, abstract1FO_eq] at h
            obtain rfl := SilentM.ok.inj h
            rw [abstract1_instantiate1_fvar depth ty body 0 hlbb.2 hfr.2]

theorem fvarRange_eq_zero_of_hasFvar_false {e : KExpr} (h : e.hasFvar = false) :
    e.fvarRange = 0 := by
  induction e with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | fvar _ _ _ => exact nomatch h
  | app _ _ ihf iha =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, ihf h.1, iha h.2]
  | lam _ _ _ iht ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, iht h.1, ihb h.2]
  | forallE _ _ _ iht ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, iht h.1, ihb h.2]
  | letE _ _ _ _ iht ihv ihb =>
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Expr.fvarRange, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ _ ihe => exact ihe h

/-! ## Section 5: Soundness of `checkOneRoleEqPure` into `Ix.Kernel.Binding.EqnValid` -/

/-- The two minimal side conditions bridging `checkOneRoleEqPure` (on unmodified
`ClaimVerify.lean`) to `Ix.Kernel.Binding.EqnValid`:
1. `defeqSidePw`: for non-nullary `.defeq` equations, the codomain sort zero-ness inferred
   by `Infer.lam` for `e.lhs` and `e.rhs` matches `e.level.zeronessOf`.
2. `proofTyAnnotEq`: for `.proof` equations, `annotateFinal` leaves the stored proof
   constant's positionally instantiated type unchanged (automatically discharged whenever
   `allBindersPwWritten` holds on it via `annotateFinal_eq_self_of_pwWritten`). -/
structure EqnCheckSideCond (ctx : FinalEnv .anon) (env : Env .anon) : Prop where
  defeqSidePw : ∀ (r : Role) (e : Equation .anon),
    roleSpecKindNat r = 5 → e ∈ eqnsOfRole r → e.hyps = [] → e.vars ≠ [] →
    ∀ (side bt : KExpr) (pw : PropWhen),
      (side = e.lhs ∨ side = e.rhs) →
      Rules.Infer env .full e.vars.length side bt →
      ((∃ (btt : KExpr) (v : KLevel),
          Rules.Infer env .io e.vars.length bt btt ∧
          Rules.Red env e.vars.length btt (.sort v) ∧
          v.zeronessOf = pw) ∨
        typeSortPW env.find? bt = some pw) →
      pw = e.level.zeronessOf
  proofTyAnnotEq : ∀ (r : Role) (e : Equation .anon) (k : KKey) (ci : ConstantInfo .anon)
      (tyA : KExpr),
    roleSpecKindNat r = 5 → e ∈ eqnsOfRole r →
    env.find? k = some ci →
    ci.isTowerEntry = false →
    roleSpecLevels r = some ci.toConstantVal.levelParams.length →
    annotateFinal claimKernelFuel ctx false 0
      (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) = .ok tyA →
    tyA = posOf ci.toConstantVal.levelParams ci.toConstantVal.type

/-- Sufficient syntactic condition discharging `EqnCheckSideCond.proofTyAnnotEq` from
`EnvWF env` and `allBindersPwWritten` on the stored proof constant's type. -/
theorem proofTyAnnotEq_of_pwWritten {ctx : FinalEnv .anon} {env : Env .anon}
    (hwf : EnvWF env) {k : KKey} {ci : ConstantInfo .anon} {tyA : KExpr}
    (hf : env.find? k = some ci)
    (hpw : allBindersPwWritten (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) = true)
    (hann : annotateFinal claimKernelFuel ctx false 0
      (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) = .ok tyA) :
    tyA = posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
  have hwfC := hwf ci (List.mem_of_find?_eq_some hf)
  have hfv : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).hasFvar = false := by
    unfold posOf
    rw [hasFvar_instLevels]
    exact hwfC.1
  have hlbb : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).looseBVarsBounded 0 = true := by
    unfold posOf
    rw [looseBVarsBounded_instLevels]
    exact hwfC.2.2.2.1
  exact annotateFinal_eq_self_of_pwWritten claimKernelFuel 0 _ tyA hpw hlbb
    (Nat.le_of_eq (fvarRange_eq_zero_of_hasFvar_false hfv)) hann

private theorem proofEvidenceConstVal?_inv {o : Option (ConstantInfo .anon)} {cv : ConstantVal .anon}
    (h : proofEvidenceConstVal? o = some cv) :
    ∃ ci, o = some ci ∧ ci.toConstantVal = cv ∧ ci.isTowerEntry = false := by
  cases o with
  | none => cases h
  | some ci =>
    cases ci with
    | thmInfo cv' val =>
      simp only [proofEvidenceConstVal?, Option.some.injEq] at h
      subst h
      exact ⟨.thmInfo cv' val, rfl, rfl, rfl⟩
    | defnInfo cv' val hint =>
      cases hint with
      | «opaque» =>
        simp only [proofEvidenceConstVal?, Option.some.injEq] at h
        subst h
        exact ⟨.defnInfo cv' val .opaque, rfl, rfl, rfl⟩
      | «abbrev» | regular _ => simp [proofEvidenceConstVal?] at h
    | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ =>
      simp [proofEvidenceConstVal?] at h

/-- **Soundness of `ClaimVerify.checkOneRoleEqPure` into `Ix.Kernel.Binding.EqnValid`**:
turns an accepted `.defeq` or `.proof` check on an equation of role `r` into `EqnValid env r eq`. -/
theorem checkOneRoleEqPure_sound {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (heqA : env.find? eqName = some eqA)
    (hside : EqnCheckSideCond ctx env)
    {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)}
    (hspec : r.spec (md := .anon) = .eqns lv ty eqs)
    {eq : Equation .anon} (hmem : eq ∈ eqs)
    {ev : Evidence (Key .anon × KExpr)}
    (hchk : checkOneRoleEqPure ctx lv eq ev = true) :
    EqnValid env r eq := by
  have h5 : roleSpecKindNat r = 5 := (roleSpecKindNat_eq_5_iff r).mpr ⟨lv, ty, eqs, hspec⟩
  have heqsR : eqnsOfRole r = eqs := by simp [eqnsOfRole, hspec]
  have hmemR : eq ∈ eqnsOfRole r := by rw [heqsR]; exact hmem
  have hlvR : roleSpecLevels r = some lv := by
    simp [roleSpecLevels, specDecl, hspec]
  have hatom : eqnAtomsOk eq = true :=
    List.all_eq_true.mp (all_role_eqns_atomsOk r) eq hmemR
  unfold checkOneRoleEqPure at hchk
  dsimp only at hchk
  cases hguard : guardClosedExpr ctx (levelParamsRange lv)
      (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
  | false => simp only [hguard] at hchk; cases hchk
  | true =>
    simp only [hguard] at hchk
    have hstmtRes : (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)).constsResolve env = true := by
      unfold guardClosedExpr at hguard
      simp only [Bool.and_eq_true] at hguard
      exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hguard.2
    cases hann : annotateFinal claimKernelFuel ctx false 0
        (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
          (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
    | error _ => simp only [hann] at hchk; cases hchk
    | ok stmtA =>
      simp only [hann] at hchk
      obtain ⟨hannR, hstmtARes⟩ := annotateFinal_sound hfa hwf hrc hnop hstmtRes hann
      cases hinf : inferFinal claimKernelFuel ctx 0 stmtA with
      | error _ => simp only [hinf] at hchk; cases hchk
      | ok sTy =>
        simp only [hinf] at hchk
        obtain ⟨hinfR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hstmtARes hinf
        have hstmtEq : stmtA = eqnsStmtExact eq :=
          stmtA_eq_eqnsStmtExact heqA hatom hannR hinfR
        cases hsort : ensureSortFinal claimKernelFuel ctx 0 sTy with
        | error _ => simp only [hsort] at hchk; cases hchk
        | ok _ =>
          simp only [hsort] at hchk
          cases ev with
          | defeq =>
            unfold checkOneRoleEqDefeq at hchk
            cases hhyps : eq.hyps with
            | cons _ _ => simp only [hhyps] at hchk; cases hchk
            | nil =>
              simp only [hhyps] at hchk
              cases hgl : guardClosedExpr ctx (levelParamsRange lv)
                  (closeRoleTelescopePure true eq.vars eq.lhs) with
              | false => simp only [hgl] at hchk; cases hchk
              | true =>
                simp only [hgl] at hchk
                cases hgr : guardClosedExpr ctx (levelParamsRange lv)
                    (closeRoleTelescopePure true eq.vars eq.rhs) with
                | false => simp only [hgr] at hchk; cases hchk
                | true =>
                  simp only [hgr] at hchk
                  have hlhsRes : (closeRoleTelescopePure true eq.vars eq.lhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgl; simp only [Bool.and_eq_true] at hgl
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgl.2
                  have hrhsRes : (closeRoleTelescopePure true eq.vars eq.rhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgr; simp only [Bool.and_eq_true] at hgr
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgr.2
                  cases hanL : annotateFinal claimKernelFuel ctx false 0
                      (closeRoleTelescopePure true eq.vars eq.lhs) with
                  | error _ => simp only [hanL] at hchk; cases hchk
                  | ok lA =>
                    simp only [hanL] at hchk
                    cases hanR : annotateFinal claimKernelFuel ctx false 0
                        (closeRoleTelescopePure true eq.vars eq.rhs) with
                    | error _ => simp only [hanR] at hchk; cases hchk
                    | ok rA =>
                      simp only [hanR] at hchk
                      obtain ⟨hanLR, hlARes⟩ := annotateFinal_sound hfa hwf hrc hnop hlhsRes hanL
                      obtain ⟨hanRR, hrARes⟩ := annotateFinal_sound hfa hwf hrc hnop hrhsRes hanR
                      cases hiL : inferFinal claimKernelFuel ctx 0 lA with
                      | error _ => simp only [hiL] at hchk; cases hchk
                      | ok lTy =>
                        simp only [hiL] at hchk
                        cases hiR : inferFinal claimKernelFuel ctx 0 rA with
                        | error _ => simp only [hiR] at hchk; cases hchk
                        | ok rTy =>
                          simp only [hiR] at hchk
                          obtain ⟨hiLR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hlARes hiL
                          obtain ⟨hiRR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hrARes hiR
                          cases hdT : isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                          | error _ => simp only [hdT] at hchk; cases hchk
                          | ok eqTy =>
                            simp only [hdT] at hchk
                            cases eqTy with
                            | false => cases hchk
                            | true =>
                              dsimp only at hchk
                              cases hdV : isDefEqFinal claimKernelFuel ctx 0 lA rA with
                              | error _ => simp only [hdV] at hchk; cases hchk
                              | ok eqVal =>
                                simp only [hdV] at hchk
                                cases eqVal with
                                | false => cases hchk
                                | true =>
                                  have hdeLR : Rules.DefEq env 0 lA rA :=
                                    isDefEqFinal_sound hfa hwf hrc hnop hprim hlARes hrARes hdV
                                  simp only [eqnAtomsOk, Bool.and_eq_true] at hatom
                                  rw [closeRoleTelescopePure_eq] at hanLR hanRR
                                  obtain ⟨pL, hmapL, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.lhs lA hatom.1.2 hanLR
                                  obtain ⟨pR, hmapR, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.rhs rA hatom.2 hanRR
                                  refine Or.inl ⟨by simp [hhyps], ?_⟩
                                  rw [eqnsSideExact_eq_foldTelescope, eqnsSideExact_eq_foldTelescope]
                                  cases hvars : eq.vars with
                                  | nil =>
                                    have hpLnil : pL = [] := List.map_eq_nil_iff.mp (hmapL.trans hvars)
                                    have hpRnil : pR = [] := List.map_eq_nil_iff.mp (hmapR.trans hvars)
                                    subst hpLnil; subst hpRnil
                                    exact hdeLR
                                  | cons _ _ =>
                                    have hneVars : eq.vars ≠ [] := by rw [hvars]; simp
                                    have hneL : pL ≠ [] := fun h => hneVars (by rw [← hmapL, h]; rfl)
                                    have hneR : pR ≠ [] := fun h => hneVars (by rw [← hmapR, h]; rfl)
                                    have hokL : teleAtomsOk 0 (pL.map Prod.fst) eq.lhs = true := by
                                      rw [hmapL]; exact hatom.1.2
                                    have hokR : teleAtomsOk 0 (pR.map Prod.fst) eq.rhs = true := by
                                      rw [hmapR]; exact hatom.2
                                    obtain ⟨pwL, btL, hpLeq, hIbtL, hsortL⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pL 0 eq.lhs lTy hneL hokL hiLR
                                    obtain ⟨pwR, btR, hpReq, hIbtR, hsortR⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pR 0 eq.rhs rTy hneR hokR hiRR
                                    have hlenL : pL.length = eq.vars.length := by
                                      rw [← hmapL, List.length_map]
                                    have hlenR : pR.length = eq.vars.length := by
                                      rw [← hmapR, List.length_map]
                                    rw [Nat.zero_add, hlenL] at hIbtL hsortL
                                    rw [Nat.zero_add, hlenR] at hIbtR hsortR
                                    have hpwL : pwL = eq.level.zeronessOf :=
                                      hside.defeqSidePw r eq h5 hmemR hhyps hneVars
                                        eq.lhs btL pwL (Or.inl rfl) hIbtL hsortL
                                    have hpwR : pwR = eq.level.zeronessOf :=
                                      hside.defeqSidePw r eq h5 hmemR hhyps hneVars
                                        eq.rhs btR pwR (Or.inr rfl) hIbtR hsortR
                                    rw [hpLeq, hmapL, hpwL, foldTelescopeMetas_uniform] at hdeLR
                                    rw [hpReq, hmapR, hpwR, foldTelescopeMetas_uniform] at hdeLR
                                    simpa [bmeta, hvars] using hdeLR
          | proof p =>
            unfold checkOneRoleEqProof at hchk
            cases hcv : proofEvidenceConstVal? (finalFind? ctx.trie p.1) with
            | none => simp only [hcv] at hchk; cases hchk
            | some cv =>
              simp only [hcv] at hchk
              obtain ⟨ci, hciFind, hciCv, hciNt⟩ := proofEvidenceConstVal?_inv hcv
              rw [hfind] at hciFind
              cases hbeq : Nat.beq cv.levelParams.length lv with
              | false => simp only [hbeq] at hchk; cases hchk
              | true =>
                simp only [hbeq] at hchk
                have hlen : cv.levelParams.length = lv := Nat.eq_of_beq_eq_true hbeq
                have hthmEq :
                    exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) cv.type =
                      posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
                  rw [exprInstLevelParamsFO_eq, levelParamsAsLevels_eq, levelParamsRange_eq, ← hlen]
                  rw [← hciCv]
                  rfl
                rw [hthmEq] at hchk
                have hwfC := hwf ci (List.mem_of_find?_eq_some hciFind)
                have hthmRes :
                    (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).constsResolve env = true := by
                  unfold posOf
                  rw [constsResolve_instantiateLevelParams]
                  exact hwfC.2.2.1
                cases hanTy : annotateFinal claimKernelFuel ctx false 0
                    (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) with
                | error _ => simp only [hanTy] at hchk; cases hchk
                | ok tyA =>
                  simp only [hanTy] at hchk
                  obtain ⟨_, htyARes⟩ := annotateFinal_sound hfa hwf hrc hnop hthmRes hanTy
                  cases hanVal : annotateFinal claimKernelFuel ctx false 0
                      (exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) p.2) with
                  | error _ => simp only [hanVal] at hchk; cases hchk
                  | ok valA =>
                    simp only [hanVal] at hchk
                    cases hiVal : inferFinal claimKernelFuel ctx 0 valA with
                    | error _ => simp only [hiVal] at hchk; cases hchk
                    | ok _ =>
                      simp only [hiVal] at hchk
                      cases hdTy : isDefEqFinal claimKernelFuel ctx 0 tyA stmtA with
                      | error _ => simp only [hdTy] at hchk; cases hchk
                      | ok eqTy =>
                        simp only [hdTy] at hchk
                        cases eqTy with
                        | false => cases hchk
                        | true =>
                          have hdeTy : Rules.DefEq env 0 tyA stmtA :=
                            isDefEqFinal_sound hfa hwf hrc hnop hprim htyARes hstmtARes hdTy
                          have hlvCi : roleSpecLevels r = some ci.toConstantVal.levelParams.length := by
                            rw [hciCv, hlen]; exact hlvR
                          have htyAEq : tyA = posOf ci.toConstantVal.levelParams ci.toConstantVal.type :=
                            hside.proofTyAnnotEq r eq p.1 ci tyA h5 hmemR hciFind hciNt hlvCi hanTy
                          rw [htyAEq, hstmtEq] at hdeTy
                          exact Or.inr ⟨p.1, ci, hciFind, hciNt, hlvCi, hdeTy⟩

/-! ## Section 6: `BaseKit`, `Shapes (· < 77)`, and `PrimEqnEnv` assembly -/

/-- Every equation-specified role (`roleSpecKindNat r = 5`) is present in `rt.bound`. -/
def AllEqnsBound (rt : WRoleTable) : Prop :=
  ∀ r : Role, roleSpecKindNat r = 5 → ∃ b ∈ rt.bound, b.roleIdx = roleIdx r

/-- Role, basis, `Nat`-operation, `Bool`, `Iff`, and `Nonempty` shape pins required to assemble
`BaseKit` and `Shapes (· < 77)`. Enforced unconditionally in `PureVerify.verifyBindingStore`
via `checkBindingRoleShapesFO` + `ctx.hasStr` (and remains an explicit hypothesis only on the
legacy non-FO `ClaimVerify.verifyBindingCircuit`).
The seven string/char/list literal support types and `natLitSupported` are NOT
repeated here — they are discharged directly from `ctx.hasStr = true`. -/
structure BindingRoleShapes (env : Env .anon) : Prop where
  eqStored : env.find? eqName = some eqA
  eqReflStored : env.find? eqReflName = some eqReflA
  natStored : env.find? natName = some natA
  natZeroStored : env.find? natZeroName = some natZeroA
  natSuccStored : env.find? natSuccName = some natSuccA
  natPredOk : natOpStoredOk env natPredName = true
  natOpsOk : ∀ r : Role, (.role r : KKey) ∈ Rules.natBinOpNames →
    natOpStoredOk env (.role r) = true
  boolPinned : BoolPinned env
  boolCtorsStored : BoolCtorsStored env
  boolCtorsTyped : BoolCtorsTyped env
  iffPinned : IffPinned env
  nonemptyPinned : NonemptyPinned env
  eqnsRoleTys : ∀ r : Role, 46 ≤ groupOf r → roleSpecKindNat r = 5 →
    RoleExactTy env r ∧ ∀ ar ∈ eqnsAnchorsOf r, RoleExactTy env ar
  walkedAnchorTys : ∀ r : Role, 46 ≤ groupOf r → roleSpecKindNat r = 1 →
    anchorWalked r = true → RoleExactTy env r

/-- Assemble `Ix.Kernel.Binding.BaseKit env` from `FinalEnvAgree`, `EnvWF`,
`ctx.hasStr = true` (discharging `natLitSupported`), and `BindingRoleShapes env`. -/
theorem baseKit_of_finalEnv {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx) (hwf : EnvWF env)
    (hstr : ctx.hasStr = true) (hbr : BindingRoleShapes env) :
    BaseKit env where
  storeClosed := StoreClosed.of_envWF hwf
  wf := hwf
  eqStored := hbr.eqStored
  eqReflStored := hbr.eqReflStored
  natStored := hbr.natStored
  natZeroStored := hbr.natZeroStored
  natSuccStored := hbr.natSuccStored
  natLit := (strLitSupported_unpack (hfa.hasStr.symm.trans hstr)).1
  natPredOk := hbr.natPredOk
  natOpsOk := hbr.natOpsOk
  boolPinned := hbr.boolPinned
  boolCtorsStored := hbr.boolCtorsStored
  boolCtorsTyped := hbr.boolCtorsTyped

/-- Assemble `Ix.Kernel.Binding.Shapes (· < 77) env` from `checkRoleEquationsPure`,
`ctx.hasStr = true`, `AllEqnsBound rt`, `BindingRoleShapes env`, and `EqnCheckSideCond ctx env`. -/
theorem shapes_of_checkRoleEquationsPure {env : Env .anon} {ctx : FinalEnv .anon}
    {rt : WRoleTable} {evs : Evidences .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hside : EqnCheckSideCond ctx env)
    (hchk : checkRoleEquationsPure ctx rt evs = true) :
    Shapes (· < 77) env := by
  have hsup : strLitSupported env = true := hfa.hasStr.symm.trans hstr
  obtain ⟨_, hStrOk, hSolOk, hListOk, hNilOk, hConsOk, hCharOk, hConOk⟩ :=
    strLitSupported_unpack hsup
  exact {
    bool := fun _ => ⟨hbr.boolPinned, hbr.boolCtorsStored, hbr.boolCtorsTyped⟩
    char := fun _ => hCharOk
    string := fun _ => hStrOk
    list := fun _ => ⟨hListOk, hNilOk, hConsOk⟩
    charOfNat := fun _ => hConOk
    stringOfList := fun _ => hSolOk
    iff := fun _ => hbr.iffPinned
    nonempty := fun _ => hbr.nonemptyPinned
    eqns := fun r h46 _ =>
      ⟨fun h5 => by
        obtain ⟨hty, hanc⟩ := hbr.eqnsRoleTys r h46 h5
        obtain ⟨lv, ty, eqs, hspec⟩ := (roleSpecKindNat_eq_5_iff r).mp h5
        have heqsR : eqnsOfRole r = eqs := by simp [eqnsOfRole, hspec]
        refine ⟨hty, hanc, fun eq hmem => ?_⟩
        rw [heqsR] at hmem
        obtain ⟨ev, hev⟩ := checkRoleEquationsPure_mem hchk hspec (hall r h5) eq hmem
        exact checkOneRoleEqPure_sound hfa hfind hwf hrc hnop hprim hbr.eqStored hside hspec hmem hev,
       fun h1 haw => hbr.walkedAnchorTys r h46 h1 haw⟩ }

/-- Certified `Int` primitive equation reductions from `checkRoleEquationsPure`. -/
theorem intPrimEqns_of_checkRoleEquationsPure {env : Env .anon} {ctx : FinalEnv .anon}
    {rt : WRoleTable} {evs : Evidences .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hside : EqnCheckSideCond ctx env)
    (hchk : checkRoleEquationsPure ctx rt evs = true) :
    Ix.Kernel.Binding.IntPrimEqns env :=
  intPrimEqns_of_shapes (baseKit_of_finalEnv hfa hwf hstr hbr)
    (shapes_of_checkRoleEquationsPure hfa hfind hwf hrc hnop hprim hstr hall hbr hside hchk)

/-- Certified `String`/`Char` primitive equation reductions from `checkRoleEquationsPure`. -/
theorem strPrimEqns_of_checkRoleEquationsPure {env : Env .anon} {ctx : FinalEnv .anon}
    {rt : WRoleTable} {evs : Evidences .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hside : EqnCheckSideCond ctx env)
    (hchk : checkRoleEquationsPure ctx rt evs = true) :
    Ix.Kernel.Binding.StrPrimEqns env :=
  strPrimEqns_of_shapes (baseKit_of_finalEnv hfa hwf hstr hbr) (hfa.hasStr.symm.trans hstr)
    (shapes_of_checkRoleEquationsPure hfa hfind hwf hrc hnop hprim hstr hall hbr hside hchk)

/-- Certified complete `PrimEqnEnv env` (`Int`, `String`/`Char`, and `BitVec` — all 18
equation-specified native operations) from `checkRoleEquationsPure`. -/
theorem primEqnEnv_of_checkRoleEquationsPure {env : Env .anon} {ctx : FinalEnv .anon}
    {rt : WRoleTable} {evs : Evidences .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hside : EqnCheckSideCond ctx env)
    (hchk : checkRoleEquationsPure ctx rt evs = true) :
    PrimEqnEnv env :=
  primEqnEnv_of_shapes (baseKit_of_finalEnv hfa hwf hstr hbr) (hfa.hasStr.symm.trans hstr)
    (shapes_of_checkRoleEquationsPure hfa hfind hwf hrc hnop hprim hstr hall hbr hside hchk)

/-- End-to-end `PrimEqnEnv env` from `ClaimVerify.runCertifiedKernelTrie` +
`ClaimVerify.checkRoleEquationsPure` in any set theory `V`. -/
theorem primEqnEnv_of_runCertifiedKernelTrie (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon} {rt : WRoleTable}
    (hrun : runCertifiedKernelTrie pre ev ds = some (ctx, env))
    (hchk : checkRoleEquationsPure ctx rt ev = true)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hside : EqnCheckSideCond ctx env) :
    PrimEqnEnv env := by
  obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, _, hprim⟩ := runCertifiedKernelTrie_facts V hrun
  exact primEqnEnv_of_checkRoleEquationsPure hfa hfind hwf hrc hnop hprim hstr hall hbr hside hchk

private theorem strictAscBindings_length_le :
    ∀ (minNext : Nat) (bs : List WRoleBinding),
      strictAscBindings minNext bs = true →
      bs.length ≤ 108 - minNext
  | _, [], _ => Nat.zero_le _
  | minNext, b :: rest, h => by
    unfold strictAscBindings Nat.blt at h
    simp only [Bool.and_eq_true] at h
    have hle : minNext ≤ b.roleIdx := Nat.le_of_ble_eq_true h.1.1
    have hlt : Nat.succ b.roleIdx ≤ 108 := Nat.le_of_ble_eq_true h.1.2
    have ih := strictAscBindings_length_le (Nat.succ b.roleIdx) rest h.2
    simp only [List.length_cons]
    omega

private theorem strictAscBindings_surj :
    ∀ (minNext : Nat) (bs : List WRoleBinding),
      strictAscBindings minNext bs = true →
      bs.length = 108 - minNext →
      ∀ k, minNext ≤ k → k < 108 → ∃ b ∈ bs, b.roleIdx = k
  | minNext, [], _, hlen, k, hk1, hk2 => by
    simp only [List.length_nil] at hlen
    omega
  | minNext, b :: rest, h, hlen, k, hk1, hk2 => by
    unfold strictAscBindings Nat.blt at h
    simp only [Bool.and_eq_true] at h
    have hle : minNext ≤ b.roleIdx := Nat.le_of_ble_eq_true h.1.1
    have hlt : Nat.succ b.roleIdx ≤ 108 := Nat.le_of_ble_eq_true h.1.2
    have hrestLe := strictAscBindings_length_le (Nat.succ b.roleIdx) rest h.2
    simp only [List.length_cons] at hlen
    have hbEq : b.roleIdx = minNext := by omega
    have hrestLen : rest.length = 108 - Nat.succ b.roleIdx := by omega
    by_cases hk : k = b.roleIdx
    · exact ⟨b, List.Mem.head rest, hk.symm⟩
    · have hk' : Nat.succ b.roleIdx ≤ k := by omega
      obtain ⟨b', hb', hidx⟩ :=
        strictAscBindings_surj (Nat.succ b.roleIdx) rest h.2 hrestLen k hk' hk2
      exact ⟨b', List.Mem.tail b hb', hidx⟩

private theorem roleIdx_lt_108 (r : Role) : roleIdx r < 108 := by
  cases r <;> decide

/-- `allRolesBoundB rt = true` (enforced by `verifyBindingStore` / `verifyBindingCircuit`)
guarantees every one of the 108 kernel roles `0..107` is present in `rt.bound`. -/
theorem allRolesBoundB_all_roles {rt : WRoleTable} (h : allRolesBoundB rt = true) :
    ∀ r : Role, ∃ b ∈ rt.bound, b.roleIdx = roleIdx r := by
  unfold allRolesBoundB at h
  simp only [Bool.and_eq_true] at h
  have hlen : rt.bound.length = 108 - 0 := Nat.eq_of_beq_eq_true h.1
  intro r
  exact strictAscBindings_surj 0 rt.bound h.2 hlen (roleIdx r)
    (Nat.zero_le _) (roleIdx_lt_108 r)

/-- `allRolesBoundB rt = true` directly discharges `AllEqnsBound rt`. -/
theorem allEqnsBound_of_allRolesBoundB {rt : WRoleTable} (h : allRolesBoundB rt = true) :
    AllEqnsBound rt :=
  fun r _ => allRolesBoundB_all_roles h r

/-! ### Direct Bridge: `Ix.Kernel.Binding.PrimEqnEnv` → `Ix.Kernel.PrimEnableValid` -/

private theorem intLitExpr_eq (x : Int) :
    Ix.Kernel.intLitExpr (md := .anon) x = Ix.Kernel.Binding.intLitExpr x := by
  cases x <;> rfl

/-- Convert `Ix.Kernel.Binding.PrimEqnEnv env` directly to the checker's `Ix.Kernel.IntPrimEqns env`. -/
theorem intPrimEqns_of_primEqnEnv {env : Env .anon} (h : PrimEqnEnv env) :
    Ix.Kernel.IntPrimEqns env where
  intNeg := fun d x _ => by rw [intLitExpr_eq x, intLitExpr_eq (-x)]; exact h.intNeg d x
  intNatAbs := fun d x _ => by rw [intLitExpr_eq x]; exact h.intNatAbs d x
  intAdd := fun d x y _ => by
    rw [intLitExpr_eq x, intLitExpr_eq y, intLitExpr_eq (x + y)]; exact h.intAdd d x y
  intSub := fun d x y _ => by
    rw [intLitExpr_eq x, intLitExpr_eq y, intLitExpr_eq (x - y)]; exact h.intSub d x y
  intMul := fun d x y _ => by
    rw [intLitExpr_eq x, intLitExpr_eq y, intLitExpr_eq (x * y)]; exact h.intMul d x y
  intEdiv := fun d x y _ => by
    rw [intLitExpr_eq x, intLitExpr_eq y, intLitExpr_eq (x.ediv y)]; exact h.intEdiv d x y
  intEmod := fun d x y _ => by
    rw [intLitExpr_eq x, intLitExpr_eq y, intLitExpr_eq (x.emod y)]; exact h.intEmod d x y
  intPow := fun d x n hn _ => by
    rw [intLitExpr_eq x, intLitExpr_eq (x ^ n)]
    exact h.intPow d x n (Nat.le_trans hn (by decide))
  intBmod := fun d x m _ => by
    rw [intLitExpr_eq x, intLitExpr_eq (x.bmod m)]; exact h.intBmod d x m
  intBdiv := fun d x m _ => by
    rw [intLitExpr_eq x, intLitExpr_eq (x.bdiv m)]; exact h.intBdiv d x m

/-- Convert `Ix.Kernel.Binding.PrimEqnEnv env` directly to the checker's `Ix.Kernel.BitVecPrimEqns env`. -/
theorem bitVecPrimEqns_of_primEqnEnv {env : Env .anon} (h : PrimEqnEnv env) :
    Ix.Kernel.BitVecPrimEqns env where
  bitVecToNat := fun d w n hw _ => h.bitVecToNat d w n (Nat.le_trans hw (by decide))
  bitVecUlt := fun d w n₁ n₂ hw _ => h.bitVecUlt d w n₁ n₂ (Nat.le_trans hw (by decide))

/-- Convert `Ix.Kernel.Binding.PrimEqnEnv env` directly to the checker's `Ix.Kernel.StrPrimEqns env`. -/
theorem strPrimEqns_of_primEqnEnv {env : Env .anon} (h : PrimEqnEnv env) :
    Ix.Kernel.StrPrimEqns env where
  charUtf8Size := fun d c _ => h.charUtf8Size d c
  strUtf8ByteSize := fun d s _ => h.strUtf8ByteSize d s
  strBack := fun d s _ => h.strBack d s
  strToByteArrayEmpty := fun d _ => h.strToByteArrayEmpty d
  strDecEqRefl := fun d s _ => h.strDecEqRefl d s
  strAppend := fun d s₁ s₂ _ => h.strAppend d s₁ s₂

/-- **Direct bridge (`M3`)**: `Ix.Kernel.Binding.PrimEqnEnv env` discharges the checker's
`Ix.Kernel.PrimEnableValid p env` for every `PrimEnable` configuration `p` (all 18 equation-
specified `Int`, `BitVec`, and `String`/`Char` native operations). -/
theorem primEnableValid_of_primEqnEnv {env : Env .anon} (h : PrimEqnEnv env)
    (p : PrimEnable) :
    PrimEnableValid p env :=
  ⟨fun _ => intPrimEqns_of_primEqnEnv h,
   fun _ => bitVecPrimEqns_of_primEqnEnv h,
   fun _ => strPrimEqns_of_primEqnEnv h⟩

/-- Monotonicity across environment extensions: any environment `env'` extending a
`PrimEqnEnv`-validated binding environment `env` automatically satisfies `PrimEnableValid p env'`
for every `PrimEnable` configuration `p`. -/
theorem primEnableValid_of_primEqnEnv_weaken {env env' : Env .anon}
    (h : PrimEqnEnv env) (hext : EnvExt env env') (p : PrimEnable) :
    PrimEnableValid p env' :=
  primEnableValid_of_primEqnEnv (h.weaken hext) p

/-- Lift a theorem-value-erased `PrimEqnEnv env.eraseThmVals` directly into full
`PrimEqnEnv env'` across any theorem-value-blind extension `EnvExtThmBlind env env'`
(including glued environments `env'` carrying real theorem proofs). Zero `PrimOpsPreserved`
side condition is required because every primitive op and constructor is already stored in
`env.eraseThmVals`. -/
theorem primEqnEnv_lift_thmBlind {env env' : Env .anon}
    (h : PrimEqnEnv env.eraseThmVals) (hx : EnvExtThmBlind env env') :
    PrimEqnEnv env' where
  intOfNatStored :=
    let ⟨ci, hci⟩ := h.intOfNatStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  intNegSuccStored :=
    let ⟨ci, hci⟩ := h.intNegSuccStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  intOpStored := fun r hr =>
    let ⟨ci, hci⟩ := h.intOpStored r hr
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  intNeg := fun d x => Rules.redND_to_red hx (h.intNeg d x)
  intNatAbs := fun d x => Rules.redND_to_red hx (h.intNatAbs d x)
  intAdd := fun d x y => Rules.redND_to_red hx (h.intAdd d x y)
  intSub := fun d x y => Rules.redND_to_red hx (h.intSub d x y)
  intMul := fun d x y => Rules.redND_to_red hx (h.intMul d x y)
  intEdiv := fun d x y => Rules.redND_to_red hx (h.intEdiv d x y)
  intEmod := fun d x y => Rules.redND_to_red hx (h.intEmod d x y)
  intPow := fun d x n hn => Rules.redND_to_red hx (h.intPow d x n hn)
  intBmod := fun d x m => Rules.redND_to_red hx (h.intBmod d x m)
  intBdiv := fun d x m => Rules.redND_to_red hx (h.intBdiv d x m)
  strOpStored := fun r hr =>
    let ⟨ci, hci⟩ := h.strOpStored r hr
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  charOfNatStored :=
    let ⟨ci, hci⟩ := h.charOfNatStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  byteArrayEmptyStored :=
    let ⟨ci, hci⟩ := h.byteArrayEmptyStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  stringStored :=
    let ⟨ci, hci⟩ := h.stringStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  eqStored :=
    let ⟨ci, hci⟩ := h.eqStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  eqReflStored :=
    let ⟨ci, hci⟩ := h.eqReflStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  decidableIsTrueStored :=
    let ⟨ci, hci⟩ := h.decidableIsTrueStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  charUtf8Size := fun d c => Rules.redND_to_red hx (h.charUtf8Size d c)
  strUtf8ByteSize := fun d s => Rules.redND_to_red hx (h.strUtf8ByteSize d s)
  strBack := fun d s => Rules.redND_to_red hx (h.strBack d s)
  strToByteArrayEmpty := fun d => Rules.redND_to_red hx (h.strToByteArrayEmpty d)
  strDecEqRefl := fun d s => Rules.redND_to_red hx (h.strDecEqRefl d s)
  strAppend := fun d s₁ s₂ => Rules.redND_to_red hx (h.strAppend d s₁ s₂)
  bitVecOpStored := fun r hr =>
    let ⟨ci, hci⟩ := h.bitVecOpStored r hr
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  bitVecOfNatStored :=
    let ⟨ci, hci⟩ := h.bitVecOfNatStored
    let ⟨ci', hci', _, _⟩ := hx.find_erase_any hci
    ⟨ci', hci'⟩
  bitVecToNat := fun d w n hw => Rules.redND_to_red hx (h.bitVecToNat d w n hw)
  bitVecUlt := fun d w n₁ n₂ hw => Rules.redND_to_red hx (h.bitVecUlt d w n₁ n₂ hw)

/-- Direct `PrimEnableValidND p env` (`= PrimEnableValid p env.eraseThmVals`) from
`PrimEqnEnv env.eraseThmVals`. -/
theorem primEnableValidND_of_primEqnEnv_erase {env : Env .anon}
    (h : PrimEqnEnv env.eraseThmVals) (p : PrimEnable) :
    PrimEnableValidND p env :=
  primEnableValid_of_primEqnEnv h p

/-- Theorem-value-blind weakening: any environment `env'` extending `env` up to stored theorem
values (`EnvExtThmBlind env env'`) satisfies `PrimEnableValidND p env'` for every `PrimEnable`
configuration `p`, with zero `PrimOpsPreserved` side condition. -/
theorem primEnableValidND_of_primEqnEnv_erase_weaken {env env' : Env .anon}
    (h : PrimEqnEnv env.eraseThmVals) (hx : EnvExtThmBlind env env') (p : PrimEnable) :
    PrimEnableValidND p env' :=
  primEnableValid_of_primEqnEnv (h.weaken hx.toEnvExt_eraseThmVals) p

/-- Full `PrimEnableValid p env'` transport across any `EnvExtThmBlind env env'` (including
glued environments carrying real theorem proofs), with zero `PrimOpsPreserved` side condition. -/
theorem primEnableValid_of_primEqnEnv_erase_weaken {env env' : Env .anon}
    (h : PrimEqnEnv env.eraseThmVals) (hx : EnvExtThmBlind env env') (p : PrimEnable) :
    PrimEnableValid p env' :=
  primEnableValid_of_primEqnEnv (primEqnEnv_lift_thmBlind h hx) p

/-- Semantic extraction from `ClaimVerify.verifyBindingCircuit validator payload = 1`:
extracts the checked `(rt, ctx, env, ev)` with `allRolesBoundB rt = true` (all 108 roles and
`AllEqnsBound rt`), `FinalEnvAgree env ctx`, `EnvModelT V .verified env`, and
`checkRoleEquationsPure ctx rt ev = true`, together with the direct implication to
`PrimEqnEnv env` and `∀ p, PrimEnableValid p env` whenever `ctx.hasStr = true`,
`BindingRoleShapes env`, and `EqnCheckSideCond ctx env` hold on the extracted frontier. -/
theorem primEqnEnv_of_verifyBindingCircuit (V : Type w) [SetTheory V]
    {validator : Nat} {payload : ByteList}
    (h : verifyBindingCircuit validator payload = 1) :
    ∃ (rt : WRoleTable) (ctx : FinalEnv .anon) (env : Env .anon) (ev : Evidences .anon),
      allRolesBoundB rt = true ∧
      AllEqnsBound rt ∧
      FinalEnvAgree env ctx ∧
      EnvModelT V .verified env ∧
      checkRoleEquationsPure ctx rt ev = true ∧
      (ctx.hasStr = true →
       BindingRoleShapes env →
       EqnCheckSideCond ctx env →
       PrimEqnEnv env ∧ ∀ pe : PrimEnable, PrimEnableValid pe env) := by
  unfold verifyBindingCircuit at h
  cases hval : Nat.beq validator 3 with
  | false => rw [hval] at h; exact nomatch h
  | true =>
    rw [hval] at h; dsimp only at h
    set pSpec := parseAddrWords payload
    cases hsp : pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => rw [hsp] at h; exact nomatch h
    | true =>
      rw [hsp] at h; dsimp only at h
      set pBind := parseAddrWords pSpec.rest
      cases hbo : pBind.ok with
      | false => rw [hbo] at h; exact nomatch h
      | true =>
        rw [hbo] at h; dsimp only at h
        cases hbr : pBind.rest with
        | cons _ _ => rw [hbr] at h; exact nomatch h
        | nil =>
          rw [hbr] at h; dsimp only at h
          cases hrt : loadRoleTableCircuit pBind.addr with
          | none => rw [hrt] at h; exact nomatch h
          | some rt =>
            rw [hrt] at h; dsimp only at h
            cases hallB : allRolesBoundB rt with
            | false => rw [hallB] at h; exact nomatch h
            | true =>
              rw [hallB] at h; dsimp only at h
              cases hcol : collectCircuitFuel rt false false false .empty .empty claimWalkFuel
                  (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
                    (mkWorkItems false (collectEvProofAddrs rt.evidence)))
                  .empty default with
              | none => rw [hcol] at h; exact nomatch h
              | some st =>
                rw [hcol] at h; dsimp only at h
                cases hbd : buildDeclsFromLoadedCircuit rt st with
                | none => rw [hbd] at h; exact nomatch h
                | some bd =>
                  obtain ⟨ds, ev, preOk⟩ := bd
                  rw [hbd] at h; dsimp only at h
                  cases hrun : runCertifiedKernelTrie preOk ev ds with
                  | none => rw [hrun] at h; exact nomatch h
                  | some res =>
                    obtain ⟨ctx, env⟩ := res
                    rw [hrun] at h; dsimp only at h
                    cases hchk : checkRoleEquationsPure ctx rt ev with
                    | false => rw [hchk] at h; exact nomatch h
                    | true =>
                      obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, hm, hprim⟩ :=
                        runCertifiedKernelTrie_facts V hrun
                      have hall : AllEqnsBound rt := allEqnsBound_of_allRolesBoundB hallB
                      refine ⟨rt, ctx, env, ev, hallB, hall, hfa, hm, hchk, fun hstr hbrS hside => ?_⟩
                      have hpe :=
                        primEqnEnv_of_checkRoleEquationsPure hfa hfind hwf hrc hnop hprim hstr hall hbrS hside hchk
                      exact ⟨hpe, primEnableValid_of_primEqnEnv hpe⟩

/-! ## Section 7: Redundancy Elimination & Minimal Executable Runtime Checkers -/

/-- Extended syntactic `PropWhen`-written predicate allowing `.proj` nodes in addition
to binders and applications (still rejecting `.letE`). -/
def allBindersPwWrittenProj : KExpr → Bool
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a => allBindersPwWrittenProj f && allBindersPwWrittenProj a
  | .lam t b mb => pwWritten mb.pw && allBindersPwWrittenProj t && allBindersPwWrittenProj b
  | .forallE t b mb => pwWritten mb.pw && allBindersPwWrittenProj t && allBindersPwWrittenProj b
  | .proj _ _ e => allBindersPwWrittenProj e
  | .letE _ _ _ _ => false

private theorem allBindersPwWrittenProj_instantiate1_fvar (d : Nat) (ty : KExpr) :
    ∀ (e : KExpr) (c : Nat),
      allBindersPwWrittenProj e = true →
      allBindersPwWrittenProj (e.instantiate1 (.fvar d ty) c) = true
  | .bvar i, c, _ => by
    unfold Expr.instantiate1
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, c, h => by
    simp only [allBindersPwWrittenProj, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWrittenProj, Bool.and_eq_true]
    exact ⟨allBindersPwWrittenProj_instantiate1_fvar d ty f c h.1,
      allBindersPwWrittenProj_instantiate1_fvar d ty a c h.2⟩
  | .lam t b _, c, h => by
    simp only [allBindersPwWrittenProj, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWrittenProj, Bool.and_eq_true]
    exact ⟨⟨h.1.1, allBindersPwWrittenProj_instantiate1_fvar d ty t c h.1.2⟩,
      allBindersPwWrittenProj_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .forallE t b _, c, h => by
    simp only [allBindersPwWrittenProj, Bool.and_eq_true] at h
    simp only [Expr.instantiate1, allBindersPwWrittenProj, Bool.and_eq_true]
    exact ⟨⟨h.1.1, allBindersPwWrittenProj_instantiate1_fvar d ty t c h.1.2⟩,
      allBindersPwWrittenProj_instantiate1_fvar d ty b (c + 1) h.2⟩
  | .proj _ _ e, c, h => allBindersPwWrittenProj_instantiate1_fvar d ty e c h
  | .letE _ _ _ _, _, h => nomatch h

/-- Extension of `annotateFinal_eq_self_of_pwWritten` covering `.proj` nodes: whenever
`e` has no `.letE` nodes and every binder carries written `PropWhen` metadata,
`annotateFinal` returns `e` unchanged. -/
theorem annotateFinal_eq_self_of_pwWrittenProj {ctx : FinalEnv .anon} :
    ∀ (fuel depth : Nat) (e out : KExpr),
      allBindersPwWrittenProj e = true →
      e.looseBVarsBounded 0 = true →
      e.fvarRange ≤ depth →
      annotateFinal fuel ctx false depth e = .ok out →
      out = e
  | 0, _, _, _, _, _, _, h => nomatch h
  | fuel + 1, depth, e, out, hpw, hlbb, hfr, h => by
    cases e with
    | bvar _ | sort _ | const _ _ =>
      exact (SilentM.ok.inj h).symm
    | fvar idx _ =>
      simp only [annotateFinal] at h
      split at h
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
    | lit l =>
      cases l <;> (simp only [annotateFinal] at h; split at h)
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
      · exact (SilentM.ok.inj h).symm
      · exact nomatch h
    | letE _ _ _ _ => exact nomatch hpw
    | proj sn i pe =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.proj sn i pe)) (.proj sn i pe) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWrittenProj fuel _ (.proj sn i pe) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWrittenProj, Expr.looseBVarsBounded, Expr.fvarRange] at hpw hlbb hfr
        cases hpe : annotateFinal fuel ctx false depth pe with
        | error _ => simp only [hpe] at h; exact nomatch h
        | ok pe' =>
          simp only [hpe] at h
          have hpeEq := annotateFinal_eq_self_of_pwWrittenProj fuel depth pe pe' hpw hlbb hfr hpe
          subst pe'
          cases hinf : inferIOFinal fuel ctx depth pe with
          | error _ => simp only [hinf] at h; exact nomatch h
          | ok tpe =>
            simp only [hinf] at h
            cases hwh : whnfFinal fuel ctx depth tpe with
            | error _ => simp only [hwh] at h; exact nomatch h
            | ok te =>
              simp only [hwh] at h
              cases hhd : exprAsConst? (collectAppSpineAcc te []).fn with
              | none => simp only [hhd] at h; exact nomatch h
              | some hd =>
                simp only [hhd] at h
                cases hpr : finalFindProj? ctx.trie hd.name i with
                | none => simp only [hpr] at h; exact nomatch h
                | some entry =>
                  simp only [hpr] at h
                  split at h
                  · rename_i hchk
                    simp only [Bool.and_eq_true, keyEqFO_eq, beq_iff_eq] at hchk
                    obtain rfl := SilentM.ok.inj h
                    rw [hchk.1]
                  · exact nomatch h
    | app f a =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.app f a)) (.app f a) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWrittenProj fuel _ (.app f a) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWrittenProj, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hf : annotateFinal fuel ctx false depth f with
        | error _ => simp only [hf] at h; exact nomatch h
        | ok f' =>
          simp only [hf] at h
          cases ha : annotateFinal fuel ctx false depth a with
          | error _ => simp only [ha] at h; exact nomatch h
          | ok a' =>
            simp only [ha] at h
            obtain rfl := SilentM.ok.inj h
            rw [annotateFinal_eq_self_of_pwWrittenProj fuel depth f f' hpw.1 hlbb.1 hfr.1 hf,
              annotateFinal_eq_self_of_pwWrittenProj fuel depth a a' hpw.2 hlbb.2 hfr.2 ha]
    | forallE ty body mb =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.forallE ty body mb))
            (.forallE ty body mb) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWrittenProj fuel _ (.forallE ty body mb) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWrittenProj, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hty : annotateFinal fuel ctx false depth ty with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ty' =>
          simp only [hty] at h
          have htyEq := annotateFinal_eq_self_of_pwWrittenProj fuel depth ty ty' hpw.1.2 hlbb.1 hfr.1 hty
          subst ty'
          rw [instantiate1FO_eq] at h
          cases hb : annotateFinal fuel ctx false (depth + 1) (body.instantiate1 (.fvar depth ty) 0) with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok body' =>
            simp only [hb] at h
            have hbEq := annotateFinal_eq_self_of_pwWrittenProj fuel (depth + 1)
              (body.instantiate1 (.fvar depth ty) 0) body'
              (allBindersPwWrittenProj_instantiate1_fvar depth ty body 0 hpw.2)
              (looseBVarsBounded_instantiate1_fvar depth ty body 0 hlbb.2)
              (fvarRange_instantiate1_fvar_le depth ty body 0 hfr.2) hb
            subst body'
            simp only [Bool.false_or, hpw.1.1, ↓reduceIte, abstract1FO_eq] at h
            obtain rfl := SilentM.ok.inj h
            rw [abstract1_instantiate1_fvar depth ty body 0 hlbb.2 hfr.2]
    | lam ty body mb =>
      simp only [annotateFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        exprMetaFO_fvarBound, clampDepthWithFO_fvarRange] at h
      split at h
      · rename_i hk
        have hlt := (clampDepthFO_lt hk).2
        cases hrec : annotateFinal fuel ctx false (clampDepthFO depth (.lam ty body mb))
            (.lam ty body mb) with
        | error _ => simp only [hrec] at h; exact nomatch h
        | ok o =>
          simp only [hrec] at h
          split at h
          · obtain rfl := SilentM.ok.inj h
            exact annotateFinal_eq_self_of_pwWrittenProj fuel _ (.lam ty body mb) o hpw hlbb
              (fvarRange_le_of_fvarsLtDeep hlt) hrec
          · exact nomatch h
      · simp only [allBindersPwWrittenProj, Expr.looseBVarsBounded, Bool.and_eq_true] at hpw hlbb
        simp only [Expr.fvarRange, Nat.max_le] at hfr
        cases hty : annotateFinal fuel ctx false depth ty with
        | error _ => simp only [hty] at h; exact nomatch h
        | ok ty' =>
          simp only [hty] at h
          have htyEq := annotateFinal_eq_self_of_pwWrittenProj fuel depth ty ty' hpw.1.2 hlbb.1 hfr.1 hty
          subst ty'
          rw [instantiate1FO_eq] at h
          cases hb : annotateFinal fuel ctx false (depth + 1) (body.instantiate1 (.fvar depth ty) 0) with
          | error _ => simp only [hb] at h; exact nomatch h
          | ok body' =>
            simp only [hb] at h
            have hbEq := annotateFinal_eq_self_of_pwWrittenProj fuel (depth + 1)
              (body.instantiate1 (.fvar depth ty) 0) body'
              (allBindersPwWrittenProj_instantiate1_fvar depth ty body 0 hpw.2)
              (looseBVarsBounded_instantiate1_fvar depth ty body 0 hlbb.2)
              (fvarRange_instantiate1_fvar_le depth ty body 0 hfr.2) hb
            subst body'
            simp only [Bool.false_or, hpw.1.1, ↓reduceIte, abstract1FO_eq] at h
            obtain rfl := SilentM.ok.inj h
            rw [abstract1_instantiate1_fvar depth ty body 0 hlbb.2 hfr.2]

/-- Sufficient syntactic condition discharging `EqnCheckSideCond.proofTyAnnotEq` for
any `let`-free proof type (including `.proj` nodes) whose binders carry written `PropWhen`. -/
theorem proofTyAnnotEq_of_pwWrittenProj {ctx : FinalEnv .anon} {env : Env .anon}
    (hwf : EnvWF env) {k : KKey} {ci : ConstantInfo .anon} {tyA : KExpr}
    (hf : env.find? k = some ci)
    (hpw : allBindersPwWrittenProj (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) = true)
    (hann : annotateFinal claimKernelFuel ctx false 0
      (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) = .ok tyA) :
    tyA = posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
  have hwfC := hwf ci (List.mem_of_find?_eq_some hf)
  have hfv : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).hasFvar = false := by
    unfold posOf
    rw [hasFvar_instLevels]
    exact hwfC.1
  have hlbb : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).looseBVarsBounded 0 = true := by
    unfold posOf
    rw [looseBVarsBounded_instLevels]
    exact hwfC.2.2.2.1
  exact annotateFinal_eq_self_of_pwWrittenProj claimKernelFuel 0 _ tyA hpw hlbb
    (Nat.le_of_eq (fvarRange_eq_zero_of_hasFvar_false hfv)) hann

/-! ### Elimination of Redundant `BindingRoleShapes` Fields -/

/-- Any stored reserved-basis constant in a modeled environment equals its exact `pinnedInfo`. -/
theorem basis_find_eq_pinnedInfo {V : Type w} [SetTheory V] {env : Env .anon}
    (hm : EnvModelT V .verified env) {n : KKey}
    (hres : reservedBasisNames.contains n = true)
    (hsome : (env.find? n).isSome = true) :
    env.find? n = some (pinnedInfo n) := by
  obtain ⟨⟨mp, _⟩, _⟩ := hm
  cases hf : env.find? n with
  | none => rw [hf] at hsome; cases hsome
  | some ci =>
    have heq : ci = pinnedInfo n := (mp.base2.basis_pinnedL n ci hf hres).1
    rw [heq]

private theorem pinnedInfo_eqName : pinnedInfo (eqName : KKey) = eqA := by
  unfold pinnedInfo; rw [ite_eq_left rfl]

private theorem pinnedInfo_eqReflName : pinnedInfo (eqReflName : KKey) = eqReflA := by
  unfold pinnedInfo; rw [ite_eq_right (by decide), ite_eq_left rfl]

private theorem pinnedInfo_natName : pinnedInfo (natName : KKey) = natA := by
  unfold pinnedInfo
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

private theorem pinnedInfo_natZeroName : pinnedInfo (natZeroName : KKey) = natZeroA := by
  unfold pinnedInfo
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left rfl]

private theorem pinnedInfo_natSuccName : pinnedInfo (natSuccName : KKey) = natSuccA := by
  unfold pinnedInfo
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

/-- `ctx.hasStr = true` + `EnvModelT` discharges `natStored`, `natZeroStored`, and
`natSuccStored` with zero additional runtime checks. -/
theorem natBasisStored_of_hasStr {V : Type w} [SetTheory V] {env : Env .anon}
    {ctx : FinalEnv .anon}
    (hm : EnvModelT V .verified env) (hfa : FinalEnvAgree env ctx) (hstr : ctx.hasStr = true) :
    env.find? natName = some natA ∧
    env.find? natZeroName = some natZeroA ∧
    env.find? natSuccName = some natSuccA := by
  have hnat : natLitSupported env = true :=
    (strLitSupported_unpack (hfa.hasStr.symm.trans hstr)).1
  unfold natLitSupported at hnat
  simp only [Bool.and_eq_true] at hnat
  refine ⟨?_, ?_, ?_⟩
  · rw [← pinnedInfo_natName]
    exact basis_find_eq_pinnedInfo hm (by decide) (natIndOk_isSome hnat.1.1)
  · rw [← pinnedInfo_natZeroName]
    exact basis_find_eq_pinnedInfo hm (by decide) (natZeroOk_isSome hnat.1.2)
  · rw [← pinnedInfo_natSuccName]
    exact basis_find_eq_pinnedInfo hm (by decide) (natSuccOk_isSome hnat.2)

/-- Presence of `eqReflName` in `ctx.trie` + `EnvModelT` discharges `eqReflStored`. -/
theorem eqReflStored_of_isSome {V : Type w} [SetTheory V] {env : Env .anon}
    {ctx : FinalEnv .anon}
    (hm : EnvModelT V .verified env)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hsome : (finalFind? ctx.trie eqReflName).isSome = true) :
    env.find? eqReflName = some eqReflA := by
  rw [hfind] at hsome
  rw [← pinnedInfo_eqReflName]
  exact basis_find_eq_pinnedInfo hm (by decide) hsome

private def hasConstBody (n : KKey) : KExpr → Bool
  | .const c _ => c == n
  | .app f a => hasConstBody n f || hasConstBody n a
  | .lam _ b _ => hasConstBody n b
  | .forallE _ b _ => hasConstBody n b
  | .letE _ _ b _ => hasConstBody n b
  | .proj _ _ e => hasConstBody n e
  | _ => false

private theorem hasConstBody_abstract1 (n : KKey) :
    ∀ (e : KExpr) (d c : Nat), hasConstBody n (e.abstract1 d c) = hasConstBody n e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar j _, d, c => by
    unfold Expr.abstract1
    split <;> rfl
  | .app f a, d, c => by
    simp only [Expr.abstract1, hasConstBody,
      hasConstBody_abstract1 n f d c, hasConstBody_abstract1 n a d c]
  | .lam _ b _, d, c => hasConstBody_abstract1 n b d (c + 1)
  | .forallE _ b _, d, c => hasConstBody_abstract1 n b d (c + 1)
  | .letE _ _ b _, d, c => hasConstBody_abstract1 n b d (c + 1)
  | .proj _ _ e, d, c => hasConstBody_abstract1 n e d c

private theorem find_isSome_of_hasConstBody {env : Env .anon} {n : KKey} :
    ∀ {e : KExpr}, hasConstBody n e = true → e.constsResolve env = true →
      (env.find? n).isSome = true
  | .const c _, hc, hr => by
    simp only [hasConstBody, beq_iff_eq] at hc
    subst hc
    exact hr
  | .app f a, hc, hr => by
    simp only [hasConstBody, Bool.or_eq_true] at hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rcases hc with hf | ha
    · exact find_isSome_of_hasConstBody hf hr.1
    · exact find_isSome_of_hasConstBody ha hr.2
  | .lam _ b _, hc, hr => by
    simp only [hasConstBody] at hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    exact find_isSome_of_hasConstBody hc hr.2
  | .forallE _ b _, hc, hr => by
    simp only [hasConstBody] at hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    exact find_isSome_of_hasConstBody hc hr.2
  | .letE _ _ b _, hc, hr => by
    simp only [hasConstBody] at hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    exact find_isSome_of_hasConstBody hc hr.2
  | .proj _ _ e, hc, hr => by
    simp only [hasConstBody] at hc
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    exact find_isSome_of_hasConstBody hc hr.2
  | .bvar _, hc, _ | .fvar _ _, hc, _ | .sort _, hc, _ | .lit _, hc, _ => nomatch hc

private theorem hasConstBody_foldTelescope (isLam : Bool) (m : BinderMeta) (n : KKey) :
    ∀ (domains : List KExpr) (idx : Nat) (body : KExpr),
      hasConstBody n (foldTelescope isLam m idx domains body) = hasConstBody n body
  | [], _, _ => rfl
  | _ :: rest, idx, body => by
    cases isLam <;>
      simp only [foldTelescope, mkTeleBinder, hasConstBody, hasConstBody_abstract1,
        hasConstBody_foldTelescope _ m n rest (idx + 1) body]

private theorem eqName_isSome_of_guardClosed {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    {lv : Nat} {eq : Equation .anon}
    (hguard : guardClosedExpr ctx (levelParamsRange lv)
      (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) = true) :
    (env.find? eqName).isSome = true := by
  unfold guardClosedExpr at hguard
  simp only [Bool.and_eq_true] at hguard
  have hres := constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hguard.2
  rw [closeRoleTelescopePure_eq] at hres
  have hhas : hasConstBody eqName
      (foldTelescope false default 0 (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) = true := by
    rw [hasConstBody_foldTelescope]
    simp [hasConstBody]
  exact find_isSome_of_hasConstBody hhas hres

/-- `checkRoleEquationsPure = true` + `AllEqnsBound rt` + `EnvModelT` discharges
`eqStored` with zero additional runtime checks (the `.decidableDecide` equation
statement already resolves `eqName`). -/
theorem eqStored_of_checkRoleEquationsPure {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env) (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hall : AllEqnsBound rt) (hchk : checkRoleEquationsPure ctx rt evs = true) :
    env.find? eqName = some eqA := by
  have h5 : roleSpecKindNat .decidableDecide = 5 := by decide
  obtain ⟨lv, ty, eqs, hspec⟩ := (roleSpecKindNat_eq_5_iff .decidableDecide).mp h5
  have hne : eqs.isEmpty = false := by
    have heq : eqnsOfRole .decidableDecide = eqs := by simp [eqnsOfRole, hspec]
    rw [← heq]; decide
  cases heqs : eqs with
  | nil => rw [heqs] at hne; cases hne
  | cons eq0 rest =>
    subst heqs
    obtain ⟨ev, hev⟩ := checkRoleEquationsPure_mem hchk hspec (hall .decidableDecide h5)
      eq0 (List.mem_cons_self ..)
    unfold checkOneRoleEqPure at hev
    dsimp only at hev
    cases hg : guardClosedExpr ctx (levelParamsRange lv)
        (closeRoleTelescopePure false (listAppendExpr eq0.vars eq0.hyps)
          (.app (.app (.app (.const eqName [eq0.level]) eq0.carrier) eq0.lhs) eq0.rhs)) with
    | false => rw [hg] at hev; cases hev
    | true =>
      rw [← pinnedInfo_eqName]
      exact basis_find_eq_pinnedInfo hm (by decide) (eqName_isSome_of_guardClosed hfa hfind hg)

/-- `natOpStoredOk env natBeqName = true` directly discharges `BoolPinned env`
(`natOpCod` already checks `boolName`'s empty level params and `Sort 1` type). -/
theorem boolPinned_of_natBeqOk {env : Env .anon}
    (hbeq : natOpStoredOk env natBeqName = true) :
    BoolPinned env := by
  obtain ⟨cv, _, _, _, _, hty⟩ := natOpStoredOk_inv hbeq
  unfold natOpTyPinned at hty
  rw [ite_eq_right (by decide : (natBeqName : KKey) ≠ natPredName)] at hty
  cases hcv : cv.type with
  | forallE dom body _ =>
    rw [hcv] at hty
    cases hbody : body with
    | forallE dom2 cod _ =>
      rw [hbody] at hty
      simp only [Bool.and_eq_true] at hty
      have hcod := hty.2
      unfold natOpCod at hcod
      split at hcod
      · simp only [Bool.and_eq_true] at hcod
        have hfb := hcod.2
        cases hb : env.find? boolName with
        | none => rw [hb] at hfb; cases hfb
        | some ci =>
          rw [hb] at hfb
          simp only [Bool.and_eq_true] at hfb
          exact ⟨ci, hb, List.isEmpty_iff.mp hfb.1, eq_of_beq hfb.2⟩
      · rename_i hneg
        exact absurd (by decide) hneg
    | _ => rw [hbody] at hty; exact nomatch hty
  | _ => rw [hcv] at hty; exact nomatch hty

/-- `natOpStoredOk env natBeqName = true` + `NatOpGuardInv env` directly discharges
`BoolCtorsStored env`. -/
theorem boolCtorsStored_of_natBeqOk {env : Env .anon}
    (hnop : NatOpGuardInv env)
    (hbeq : natOpStoredOk env natBeqName = true) :
    BoolCtorsStored env := by
  have hguard := hnop natBeqName (Or.inl (by decide)) (natOpStored_of_storedOk hbeq)
  unfold natOpGuard at hguard
  simp only [Bool.and_eq_true] at hguard
  have hbc := hguard.2
  split at hbc
  · obtain ⟨hT, hF⟩ := (Bool.and_eq_true _ _).mp hbc
    constructor
    · cases hft : env.find? boolTrueName with
      | none => rw [hft] at hT; cases hT
      | some ci => rw [hft] at hT; exact ⟨ci, rfl, List.isEmpty_iff.mp hT⟩
    · cases hff : env.find? boolFalseName with
      | none => rw [hff] at hF; cases hF
      | some ci => rw [hff] at hF; exact ⟨ci, rfl, List.isEmpty_iff.mp hF⟩
  · rename_i hneg
    exact absurd (by decide) hneg

set_option maxRecDepth 100000 in
/-- Only `.ofDecideEqTrue` and `.ofDecideEqFalse` are walked anchors in groups `≥ 46`. -/
theorem walkedAnchor46_cases (r : Role) (h46 : 46 ≤ groupOf r)
    (h1 : roleSpecKindNat r = 1) (haw : anchorWalked r = true) :
    r = .ofDecideEqTrue ∨ r = .ofDecideEqFalse := by
  revert haw h46 h1
  cases r <;> decide

/-! ### Minimal Executable `FinalEnv` Checkers -/

/-- The exact 29 equation-specified roles (`roleSpecKindNat r = 5`). -/
def allEqnsRoles : List Role :=
  Role.all.filter fun r => roleSpecKindNat r == 5

/-- Executable `AllEqnsBound` check over `WRoleTable`. -/
def checkAllEqnsBound (rt : WRoleTable) : Bool :=
  allEqnsRoles.all fun r => rt.bound.any fun b => Nat.beq b.roleIdx (roleIdx r)

private theorem mem_role_all (r : Role) : r ∈ Role.all := by
  cases r <;> decide

private theorem mem_allEqnsRoles (r : Role) (h5 : roleSpecKindNat r = 5) :
    r ∈ allEqnsRoles :=
  List.mem_filter.mpr ⟨mem_role_all r, beq_iff_eq.mpr h5⟩

theorem allEqnsBound_of_check {rt : WRoleTable} (h : checkAllEqnsBound rt = true) :
    AllEqnsBound rt := by
  intro r h5
  have hr := List.all_eq_true.mp h r (mem_allEqnsRoles r h5)
  obtain ⟨b, hb, hidx⟩ := List.any_eq_true.mp hr
  exact ⟨b, hb, Nat.eq_of_beq_eq_true hidx⟩

/-- `FinalEnv`-backed mirror of `Ix.Kernel.natOpCod`. -/
def checkNatOpCodFinal (ctx : FinalEnv .anon) (c : KKey) (e : KExpr) : Bool :=
  if c = natBeqName || c = natBleName then
    e == .const boolName [] &&
    (match finalFind? ctx.trie boolName with
     | some ci => ci.toConstantVal.levelParams.isEmpty &&
         ci.toConstantVal.type == .sort (.succ .zero)
     | none => false)
  else e == .const natName []

private theorem checkNatOpCodFinal_eq {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k) (c : KKey) (e : KExpr) :
    checkNatOpCodFinal ctx c e = natOpCod env c e := by
  unfold checkNatOpCodFinal natOpCod
  by_cases hcb : (c = natBeqName || c = natBleName) = true
  · rw [ite_eq_left hcb, ite_eq_left hcb, hfind]
    cases env.find? boolName <;> rfl
  · rw [ite_eq_right hcb, ite_eq_right hcb]

/-- `FinalEnv`-backed mirror of `Ix.Kernel.natOpTyPinned`. -/
def checkNatOpTyPinnedFinal (ctx : FinalEnv .anon) (c : KKey) (ty : KExpr) : Bool :=
  if c = natPredName then
    match ty with
    | .forallE dom body _ => dom == .const natName [] && checkNatOpCodFinal ctx c body
    | _ => false
  else
    match ty with
    | .forallE dom (.forallE dom2 body _) _ =>
      dom == .const natName [] && dom2 == .const natName [] && checkNatOpCodFinal ctx c body
    | _ => false

/-- `FinalEnv`-backed mirror of `Ix.Kernel.natOpStoredOk`. -/
def checkNatOpStoredOkFinal (ctx : FinalEnv .anon) (n : KKey) : Bool :=
  match finalFind? ctx.trie n with
  | some (.defnInfo cv _ _) =>
    cv.levelParams.isEmpty && checkNatOpTyPinnedFinal ctx n cv.type
  | _ => false

theorem checkNatOpStoredOkFinal_eq {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k) (n : KKey) :
    checkNatOpStoredOkFinal ctx n = natOpStoredOk env n := by
  unfold checkNatOpStoredOkFinal natOpStoredOk
  rw [hfind]
  cases env.find? n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv _ _ =>
      apply congrArg (cv.levelParams.isEmpty && ·)
      unfold checkNatOpTyPinnedFinal natOpTyPinned
      by_cases hp : n = natPredName
      · rw [ite_eq_left hp, ite_eq_left hp]
        cases cv.type with
        | forallE _ b _ => exact congrArg (_ && ·) (checkNatOpCodFinal_eq hfind n b)
        | _ => rfl
      · rw [ite_eq_right hp, ite_eq_right hp]
        cases cv.type with
        | forallE _ b _ =>
          cases b with
          | forallE _ c _ => exact congrArg (_ && ·) (checkNatOpCodFinal_eq hfind n c)
          | _ => rfl
        | _ => rfl
    | _ => rfl

/-- Executable 2-lookup check for `BoolCtorsTyped`. -/
def checkBoolCtorsTypedFinal (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie boolTrueName with
   | some ci => ci.toConstantVal.type == .const boolName []
   | none => false) &&
  (match finalFind? ctx.trie boolFalseName with
   | some ci => ci.toConstantVal.type == .const boolName []
   | none => false)

theorem boolCtorsTyped_of_checkFinal {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (h : checkBoolCtorsTypedFinal ctx = true) :
    BoolCtorsTyped env := by
  unfold checkBoolCtorsTypedFinal at h
  simp only [Bool.and_eq_true, hfind] at h
  obtain ⟨hT, hF⟩ := h
  constructor
  · cases hft : env.find? boolTrueName with
    | none => rw [hft] at hT; cases hT
    | some ci => rw [hft] at hT; exact ⟨ci, rfl, eq_of_beq hT⟩
  · cases hff : env.find? boolFalseName with
    | none => rw [hff] at hF; cases hF
    | some ci => rw [hff] at hF; exact ⟨ci, rfl, eq_of_beq hF⟩

/-- Executable 3-lookup check for `IffPinned`. -/
def checkIffPinnedFinal (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie iffName with
   | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal
   | _ => false) &&
  (match finalFind? ctx.trie iffIntroName with
   | some (.ctorInfo cvIi np nf) =>
     Nat.beq np 2 && Nat.beq nf 2 && ConstantVal.matchesPin cvIi iffIntroA.toConstantVal
   | _ => false) &&
  (match finalFind? ctx.trie iffRecName with
   | some (.recInfo cvIr np nf _) =>
     Nat.beq np 4 && Nat.beq nf 4 && ConstantVal.matchesPin cvIr iffRecA.toConstantVal
   | _ => false)

theorem iffPinned_of_checkFinal {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (heqA : env.find? eqName = some eqA)
    (h : checkIffPinnedFinal ctx = true) :
    IffPinned env := by
  intro cvA hname hpin
  unfold checkIffPinnedFinal at h
  simp only [Bool.and_eq_true, hfind] at h
  obtain ⟨⟨hI, hIi⟩, hIr⟩ := h
  unfold stdAxiomOk
  rw [ite_eq_left hname, decide_eq_true heqA]
  cases hf1 : env.find? iffName with
  | none => rw [hf1] at hI; exact nomatch hI
  | some c1 =>
    rw [hf1] at hI
    cases c1 with
    | indInfo cvI _ =>
      simp only at hI
      cases hf2 : env.find? iffIntroName with
      | none => rw [hf2] at hIi; exact nomatch hIi
      | some c2 =>
        rw [hf2] at hIi
        cases c2 with
        | ctorInfo cvIi np nf =>
          simp only [Bool.and_eq_true] at hIi
          obtain rfl := Nat.eq_of_beq_eq_true hIi.1.1
          obtain rfl := Nat.eq_of_beq_eq_true hIi.1.2
          cases hf3 : env.find? iffRecName with
          | none => rw [hf3] at hIr; exact nomatch hIr
          | some c3 =>
            rw [hf3] at hIr
            cases c3 with
            | recInfo cvIr nrp nrf _ =>
              simp only [Bool.and_eq_true] at hIr
              obtain rfl := Nat.eq_of_beq_eq_true hIr.1.1
              obtain rfl := Nat.eq_of_beq_eq_true hIr.1.2
              simp only [hI, hIi.2, hIr.2, hpin]
              rfl
            | _ => exact nomatch hIr
        | _ => exact nomatch hIi
    | _ => exact nomatch hI

/-- Executable 3-lookup check for `NonemptyPinned`. -/
def checkNonemptyPinnedFinal (ctx : FinalEnv .anon) : Bool :=
  (match finalFind? ctx.trie nonemptyName with
   | some (.indInfo cvN _) => ConstantVal.matchesPin cvN nonemptyA.toConstantVal
   | _ => false) &&
  (match finalFind? ctx.trie nonemptyIntroName with
   | some (.ctorInfo cvNi np nf) =>
     Nat.beq np 1 && Nat.beq nf 1 && ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal
   | _ => false) &&
  (match finalFind? ctx.trie nonemptyRecName with
   | some (.recInfo cvNr np nf _) =>
     Nat.beq np 3 && Nat.beq nf 3 && ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal
   | _ => false)

theorem nonemptyPinned_of_checkFinal {env : Env .anon} {ctx : FinalEnv .anon}
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (h : checkNonemptyPinnedFinal ctx = true) :
    NonemptyPinned env := by
  intro cvA hname hpin
  unfold checkNonemptyPinnedFinal at h
  simp only [Bool.and_eq_true, hfind] at h
  obtain ⟨⟨hN, hNi⟩, hNr⟩ := h
  unfold stdAxiomOk
  have hne : cvA.name ≠ propextName := by rw [hname]; decide
  rw [ite_eq_right hne, ite_eq_left hname]
  cases hf1 : env.find? nonemptyName with
  | none => rw [hf1] at hN; exact nomatch hN
  | some c1 =>
    rw [hf1] at hN
    cases c1 with
    | indInfo cvN _ =>
      simp only at hN
      cases hf2 : env.find? nonemptyIntroName with
      | none => rw [hf2] at hNi; exact nomatch hNi
      | some c2 =>
        rw [hf2] at hNi
        cases c2 with
        | ctorInfo cvNi np nf =>
          simp only [Bool.and_eq_true] at hNi
          obtain rfl := Nat.eq_of_beq_eq_true hNi.1.1
          obtain rfl := Nat.eq_of_beq_eq_true hNi.1.2
          cases hf3 : env.find? nonemptyRecName with
          | none => rw [hf3] at hNr; exact nomatch hNr
          | some c3 =>
            rw [hf3] at hNr
            cases c3 with
            | recInfo cvNr nrp nrf _ =>
              simp only [Bool.and_eq_true] at hNr
              obtain rfl := Nat.eq_of_beq_eq_true hNr.1.1
              obtain rfl := Nat.eq_of_beq_eq_true hNr.1.2
              simp only [hN, hNi.2, hNr.2, hpin]
              rfl
            | _ => exact nomatch hNr
        | _ => exact nomatch hNi
    | _ => exact nomatch hN

/-- Executable `RoleExactTy` check over `FinalEnv` (`isDefEqFinal` against `roleTypeExact r`). -/
def checkRoleExactTyFinal (ctx : FinalEnv .anon) (r : Role) : Bool :=
  match finalFind? ctx.trie (.role r), roleSpecLevels r, roleTypeExact r with
  | some ci, some lv, some T₀ =>
    let cv := ci.toConstantVal
    if Nat.beq cv.levelParams.length lv && constsResolveFinal ctx T₀ then
      match isDefEqFinal claimKernelFuel ctx 0 (posOf cv.levelParams cv.type) T₀ with
      | .ok true => true
      | _ => false
    else false
  | _, _, _ => false

theorem roleExactTy_of_checkFinal {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    {r : Role} (h : checkRoleExactTyFinal ctx r = true) :
    RoleExactTy env r := by
  unfold checkRoleExactTyFinal at h
  cases hf : finalFind? ctx.trie (.role r) with
  | none => rw [hf] at h; cases h
  | some ci =>
    cases hlv : roleSpecLevels r with
    | none => rw [hf, hlv] at h; cases h
    | some lv =>
      cases hrt : roleTypeExact r with
      | none => rw [hf, hlv, hrt] at h; cases h
      | some T₀ =>
        rw [hf, hlv, hrt] at h
        dsimp only at h
        cases hg : (Nat.beq ci.toConstantVal.levelParams.length lv && constsResolveFinal ctx T₀) with
        | false => rw [hg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        | true =>
          rw [hg] at h; simp only [↓reduceIte] at h
          obtain ⟨hLenB, hResF⟩ := (Bool.and_eq_true _ _).mp hg
          have hLen : ci.toConstantVal.levelParams.length = lv := Nat.eq_of_beq_eq_true hLenB
          cases hde : isDefEqFinal claimKernelFuel ctx 0
              (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) T₀ with
          | error _ => rw [hde] at h; cases h
          | ok b =>
            rw [hde] at h
            cases b with
            | false => cases h
            | true =>
              have hciFind : env.find? (.role r) = some ci := by rw [← hfind]; exact hf
              have hnt : ci.isTowerEntry = false :=
                isTowerEntry_false_of_find? hciFind (fun T heq => (projTableName_ne_roleKey T r) heq.symm)
              have hwfC := hwf ci (List.mem_of_find?_eq_some hciFind)
              have hposRes : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).constsResolve env = true := by
                unfold posOf
                rw [constsResolve_instantiateLevelParams]
                exact hwfC.2.2.1
              have hT0Res := constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hResF
              have hdeR := isDefEqFinal_sound hfa hwf hrc hnop hprim hposRes hT0Res hde
              exact ⟨ci, T₀, hciFind, hnt, hLen ▸ hlv, hrt, hdeR⟩

/-- The 15 anchor roles required alongside `allEqnsRoles` (13 equation anchors via
`eqnsAnchorsOf` plus the 2 walked anchors `.ofDecideEqTrue` and `.ofDecideEqFalse`). -/
def bindingRoleAnchors : List Role :=
  [.decidable, .decidableIsTrue, .decidableIsFalse, .notProp,
   .natLe, .int, .intOfNat, .intNegSucc, .bitVec, .bitVecOfNat,
   .byteArray, .byteArrayEmpty, .intLe,
   .ofDecideEqTrue, .ofDecideEqFalse]

/-- Exact minimal list of 44 roles requiring `RoleExactTy` validation (29 `.eqns` roles
plus the 15 `bindingRoleAnchors`). -/
def bindingRoleCheckRoles : List Role :=
  allEqnsRoles ++ bindingRoleAnchors

private theorem mem_bindingRoleAnchors_eqns (r : Role) :
    ∀ ar ∈ eqnsAnchorsOf r, ar ∈ bindingRoleAnchors := by
  cases r <;> decide

private theorem mem_bindingRoleCheckRoles_eqns (r : Role) (h5 : roleSpecKindNat r = 5) :
    r ∈ bindingRoleCheckRoles ∧ ∀ ar ∈ eqnsAnchorsOf r, ar ∈ bindingRoleCheckRoles :=
  ⟨List.mem_append_left _ (mem_allEqnsRoles r h5),
   fun ar har => List.mem_append_right _ (mem_bindingRoleAnchors_eqns r ar har)⟩

/-- Minimal executable `FinalEnv` checker discharging all 14 fields of `BindingRoleShapes`
once paired with `ctx.hasStr = true`, `EnvModelT`, `NatOpGuardInv`, and `AllEqnsBound`. -/
def checkBindingRoleShapesMinFinal (ctx : FinalEnv .anon) : Bool :=
  (finalFind? ctx.trie eqReflName).isSome &&
  checkNatOpStoredOkFinal ctx natPredName &&
  Rules.natBinOpNames.all (checkNatOpStoredOkFinal ctx) &&
  checkBoolCtorsTypedFinal ctx &&
  checkIffPinnedFinal ctx &&
  checkNonemptyPinnedFinal ctx &&
  bindingRoleCheckRoles.all (checkRoleExactTyFinal ctx)

/-- Soundness of `checkBindingRoleShapesMinFinal`: discharges all 14 fields of
`BindingRoleShapes env` from the minimal executable check + `eqStored` + `ctx.hasStr = true`. -/
theorem bindingRoleShapes_of_checkMinFinal_with_eq {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (heqA : env.find? eqName = some eqA)
    (hmin : checkBindingRoleShapesMinFinal ctx = true) :
    BindingRoleShapes env := by
  unfold checkBindingRoleShapesMinFinal at hmin
  simp only [Bool.and_eq_true] at hmin
  obtain ⟨⟨⟨⟨⟨⟨hRefl, hPred⟩, hBin⟩, hBoolT⟩, hIff⟩, hNonempty⟩, hRoles⟩ := hmin
  obtain ⟨hNat, hZero, hSucc⟩ := natBasisStored_of_hasStr hm hfa hstr
  have hBinOk : ∀ n ∈ Rules.natBinOpNames, natOpStoredOk env n = true := by
    intro n hn
    rw [← checkNatOpStoredOkFinal_eq hfind]
    exact List.all_eq_true.mp hBin n hn
  have hBeqOk : natOpStoredOk env natBeqName = true :=
    hBinOk natBeqName (by decide)
  have hRoleOk : ∀ r ∈ bindingRoleCheckRoles, RoleExactTy env r :=
    fun r hr => roleExactTy_of_checkFinal hfa hfind hwf hrc hnop hprim (List.all_eq_true.mp hRoles r hr)
  exact {
    eqStored := heqA
    eqReflStored := eqReflStored_of_isSome hm hfind hRefl
    natStored := hNat
    natZeroStored := hZero
    natSuccStored := hSucc
    natPredOk := (checkNatOpStoredOkFinal_eq hfind natPredName).symm.trans hPred
    natOpsOk := fun r hr => hBinOk (.role r) hr
    boolPinned := boolPinned_of_natBeqOk hBeqOk
    boolCtorsStored := boolCtorsStored_of_natBeqOk hnop hBeqOk
    boolCtorsTyped := boolCtorsTyped_of_checkFinal hfind hBoolT
    iffPinned := iffPinned_of_checkFinal hfind heqA hIff
    nonemptyPinned := nonemptyPinned_of_checkFinal hfind hNonempty
    eqnsRoleTys := fun r _ h5 =>
      let ⟨hr, har⟩ := mem_bindingRoleCheckRoles_eqns r h5
      ⟨hRoleOk r hr, fun ar hmem => hRoleOk ar (har ar hmem)⟩
    walkedAnchorTys := fun r h46 h1 haw => by
      rcases walkedAnchor46_cases r h46 h1 haw with rfl | rfl
      · exact hRoleOk .ofDecideEqTrue (List.mem_append_right _ (by decide))
      · exact hRoleOk .ofDecideEqFalse (List.mem_append_right _ (by decide))
  }

/-- Soundness of `checkBindingRoleShapesMinFinal` paired with `checkRoleEquationsPure`:
`eqStored` is also discharged automatically from `checkRoleEquationsPure` + `AllEqnsBound`. -/
theorem bindingRoleShapes_of_checkMinFinal {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hchk : checkRoleEquationsPure ctx rt evs = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true) :
    BindingRoleShapes env :=
  bindingRoleShapes_of_checkMinFinal_with_eq hm hfa hfind hwf hrc hnop hprim hstr
    (eqStored_of_checkRoleEquationsPure hm hfa hfind hall hchk) hmin

/-! ### Zero-Side-Condition Executable Role-Equation Checker (`checkRoleEquationsStrict`) -/

/-- Zero-cost syntactic check on the outermost annotated λ-binder's `PropWhen` tag
(completely discharges `EqnCheckSideCond.defeqSidePw` with zero extra kernel calls). -/
def outerLamPwOk (e : KExpr) (ℓ : KLevel) : Bool :=
  match e with
  | .lam _ _ mb => mb.pw == ℓ.zeronessOf
  | _ => false

/-- Strict `.defeq` equation check: identical to `checkOneRoleEqDefeq` plus the
1-comparison `outerLamPwOk` check on non-nullary annotated sides. -/
def checkOneRoleEqDefeqStrict (ctx : FinalEnv .anon) (params : List LevelParam)
    (eq : Equation .anon) : Bool :=
  match eq.hyps with
  | _ :: _ => false
  | [] =>
    let lhsClosed := closeRoleTelescopePure true eq.vars eq.lhs
    let rhsClosed := closeRoleTelescopePure true eq.vars eq.rhs
    match guardClosedExpr ctx params lhsClosed with
    | false => false
    | true =>
      match guardClosedExpr ctx params rhsClosed with
      | false => false
      | true =>
        match annotateFinal claimKernelFuel ctx false 0 lhsClosed with
        | .error _ => false
        | .ok lA =>
          match annotateFinal claimKernelFuel ctx false 0 rhsClosed with
          | .error _ => false
          | .ok rA =>
            match inferFinal claimKernelFuel ctx 0 lA with
            | .error _ => false
            | .ok lTy =>
              match inferFinal claimKernelFuel ctx 0 rA with
              | .error _ => false
              | .ok rTy =>
                match isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                | .ok true =>
                  match isDefEqFinal claimKernelFuel ctx 0 lA rA with
                  | .ok true =>
                    match eq.vars with
                    | [] => true
                    | _ :: _ => outerLamPwOk lA eq.level && outerLamPwOk rA eq.level
                  | _ => false
                | _ => false

/-- Direct `.proof` equation check: skips the redundant `annotateFinal` on already-stored
`thmTy` (calling `isDefEqFinal` directly on `thmTy` vs `stmtA`), eliminating
`EqnCheckSideCond.proofTyAnnotEq` while saving circuit work. -/
def checkOneRoleEqProofDirect (ctx : FinalEnv .anon) (levels : Nat)
    (params : List LevelParam) (stmtA : KExpr)
    (thmKey : Key .anon) (proofVal : KExpr) : Bool :=
  match proofEvidenceConstVal? (finalFind? ctx.trie thmKey) with
  | none => false
  | some cv =>
    match Nat.beq cv.levelParams.length levels with
    | false => false
    | true =>
      let lvls := levelParamsAsLevels params
      let thmTy := exprInstLevelParamsFO cv.levelParams lvls cv.type
      let valInst := exprInstLevelParamsFO cv.levelParams lvls proofVal
      match annotateFinal claimKernelFuel ctx false 0 valInst with
      | .error _ => false
      | .ok valA =>
        match inferFinal claimKernelFuel ctx 0 valA with
        | .error _ => false
        | .ok _ =>
          match isDefEqFinal claimKernelFuel ctx 0 thmTy stmtA with
          | .ok true => true
          | _ => false

/-- Strict single-equation checker requiring ZERO `EqnCheckSideCond` assumptions. -/
def checkOneRoleEqPureStrict (ctx : FinalEnv .anon) (levels : Nat)
    (eq : Equation .anon) (ev : Evidence (Key .anon × KExpr)) : Bool :=
  let params := levelParamsRange levels
  let eqApp : KExpr := .app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs
  let stmt := closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps) eqApp
  match guardClosedExpr ctx params stmt with
  | false => false
  | true =>
    match annotateFinal claimKernelFuel ctx false 0 stmt with
    | .error _ => false
    | .ok stmtA =>
      match inferFinal claimKernelFuel ctx 0 stmtA with
      | .error _ => false
      | .ok sTy =>
        match ensureSortFinal claimKernelFuel ctx 0 sTy with
        | .error _ => false
        | .ok _ =>
          match ev with
          | .defeq => checkOneRoleEqDefeqStrict ctx params eq
          | .proof p => checkOneRoleEqProofDirect ctx levels params stmtA p.1 p.2

def checkEqEvPairsStrict (ctx : FinalEnv .anon) (levels : Nat)
    (eqs : List (Equation .anon))
    (evs : List (Evidence (Key .anon × KExpr))) : Bool :=
  match eqs with
  | [] =>
    match evs with
    | [] => true
    | _ :: _ => false
  | eq :: eqs' =>
    match evs with
    | [] => false
    | e :: es' =>
      match checkOneRoleEqPureStrict ctx levels eq e with
      | false => false
      | true => checkEqEvPairsStrict ctx levels eqs' es'

def checkRoleEquationsAuxStrict (ctx : FinalEnv .anon) (evs : Evidences .anon) :
    List WRoleBinding → Bool
  | [] => true
  | b :: rest =>
    match roleOfIdx? b.roleIdx with
    | none => false
    | some r =>
      let ok := match roleEqnsSpec? b.roleIdx with
        | none => true
        | some p => checkEqEvPairsStrict ctx p.1 p.2 (evidencesOfFO r evs)
      match ok with
      | false => false
      | true => checkRoleEquationsAuxStrict ctx evs rest

/-- Complete zero-side-condition executable role-equation checker over `FinalEnv`. -/
def checkRoleEquationsStrict (ctx : FinalEnv .anon) (rt : WRoleTable)
    (evs : Evidences .anon) : Bool :=
  checkRoleEquationsAuxStrict ctx evs rt.bound

private theorem checkEqEvPairsStrict_mem {ctx : FinalEnv .anon} {levels : Nat} :
    ∀ {eqs : List (Equation .anon)} {evs : List (Evidence (Key .anon × KExpr))},
      checkEqEvPairsStrict ctx levels eqs evs = true →
      ∀ eq ∈ eqs, ∃ ev, checkOneRoleEqPureStrict ctx levels eq ev = true
  | [], _, _, _, hmem => nomatch hmem
  | _ :: _, [], h, _, _ => by simp [checkEqEvPairsStrict] at h
  | eq :: eqs, e :: es, h, eq', hmem => by
    simp only [checkEqEvPairsStrict] at h
    cases h1 : checkOneRoleEqPureStrict ctx levels eq e with
    | false => simp only [h1] at h; cases h
    | true =>
      simp only [h1] at h
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact ⟨e, h1⟩
      · exact checkEqEvPairsStrict_mem h eq' hrest

private theorem checkRoleEquationsAuxStrict_mem {ctx : FinalEnv .anon} {evs : Evidences .anon} :
    ∀ {bs : List WRoleBinding},
      checkRoleEquationsAuxStrict ctx evs bs = true →
      ∀ {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)},
        r.spec (md := .anon) = .eqns lv ty eqs →
        (∃ b ∈ bs, b.roleIdx = roleIdx r) →
        ∀ eq ∈ eqs, ∃ ev, checkOneRoleEqPureStrict ctx lv eq ev = true
  | [], _, _, _, _, _, _, ⟨_, hmem, _⟩, _, _ => nomatch hmem
  | b :: rest, h, r, lv, ty, eqs, hspec, ⟨b', hb', hidx⟩, eq, heq => by
    simp only [checkRoleEquationsAuxStrict] at h
    cases hr : roleOfIdx? b.roleIdx with
    | none => simp only [hr] at h; cases h
    | some rb =>
      simp only [hr] at h
      cases hsp : roleEqnsSpec? b.roleIdx with
      | none =>
        simp only [hsp] at h
        rcases List.mem_cons.mp hb' with rfl | hrest
        · rw [hidx, roleEqnsSpec?_eq, hspec] at hsp; cases hsp
        · exact checkRoleEquationsAuxStrict_mem h hspec ⟨b', hrest, hidx⟩ eq heq
      | some p =>
        simp only [hsp] at h
        cases hok : checkEqEvPairsStrict ctx p.1 p.2 (evidencesOfFO rb evs) with
        | false => simp only [hok] at h; cases h
        | true =>
          simp only [hok] at h
          rcases List.mem_cons.mp hb' with rfl | hrest
          · rw [hidx, roleOfIdx?_roleIdx] at hr
            injection hr with hrb; subst rb
            rw [hidx, roleEqnsSpec?_eq, hspec] at hsp
            injection hsp with hp; subst hp
            exact checkEqEvPairsStrict_mem hok eq heq
          · exact checkRoleEquationsAuxStrict_mem h hspec ⟨b', hrest, hidx⟩ eq heq

theorem eqStored_of_checkRoleEquationsStrict {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env) (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hall : AllEqnsBound rt) (hchk : checkRoleEquationsStrict ctx rt evs = true) :
    env.find? eqName = some eqA := by
  have h5 : roleSpecKindNat .decidableDecide = 5 := by decide
  obtain ⟨lv, ty, eqs, hspec⟩ := (roleSpecKindNat_eq_5_iff .decidableDecide).mp h5
  have hne : eqs.isEmpty = false := by
    have heq : eqnsOfRole .decidableDecide = eqs := by simp [eqnsOfRole, hspec]
    rw [← heq]; decide
  cases heqs : eqs with
  | nil => rw [heqs] at hne; cases hne
  | cons eq0 rest =>
    subst heqs
    obtain ⟨ev, hev⟩ := checkRoleEquationsAuxStrict_mem hchk hspec (hall .decidableDecide h5)
      eq0 (List.mem_cons_self ..)
    unfold checkOneRoleEqPureStrict at hev
    dsimp only at hev
    cases hg : guardClosedExpr ctx (levelParamsRange lv)
        (closeRoleTelescopePure false (listAppendExpr eq0.vars eq0.hyps)
          (.app (.app (.app (.const eqName [eq0.level]) eq0.carrier) eq0.lhs) eq0.rhs)) with
    | false => rw [hg] at hev; cases hev
    | true =>
      rw [← pinnedInfo_eqName]
      exact basis_find_eq_pinnedInfo hm (by decide) (eqName_isSome_of_guardClosed hfa hfind hg)

private theorem outerLamPwOk_foldTelescopeMetas {p : List (KExpr × PropWhen)}
    {pw : PropWhen} {body : KExpr} {ℓ : KLevel}
    (hne : p ≠ [])
    (hunif : p = (p.map Prod.fst).map (fun d => (d, pw)))
    (hok : outerLamPwOk (foldTelescopeMetas true 0 p body) ℓ = true) :
    pw = ℓ.zeronessOf := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    cases hd with
    | mk dom p0 =>
      simp only [foldTelescopeMetas, mkTeleBinder, outerLamPwOk, beq_iff_eq] at hok
      have hhead := congrArg List.head? hunif
      simp only [List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      exact hhead.2.symm.trans hok

/-- **Zero-side-condition soundness of `checkOneRoleEqPureStrict`**:
discharges `EqnValid env r eq` directly without `EqnCheckSideCond`. -/
theorem checkOneRoleEqPureStrict_sound {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (heqA : env.find? eqName = some eqA)
    {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)}
    (hspec : r.spec (md := .anon) = .eqns lv ty eqs)
    {eq : Equation .anon} (hmem : eq ∈ eqs)
    {ev : Evidence (Key .anon × KExpr)}
    (hchk : checkOneRoleEqPureStrict ctx lv eq ev = true) :
    EqnValid env r eq := by
  have heqsR : eqnsOfRole r = eqs := by simp [eqnsOfRole, hspec]
  have hmemR : eq ∈ eqnsOfRole r := by rw [heqsR]; exact hmem
  have hlvR : roleSpecLevels r = some lv := by simp [roleSpecLevels, specDecl, hspec]
  have hatom : eqnAtomsOk eq = true :=
    List.all_eq_true.mp (all_role_eqns_atomsOk r) eq hmemR
  unfold checkOneRoleEqPureStrict at hchk
  dsimp only at hchk
  cases hguard : guardClosedExpr ctx (levelParamsRange lv)
      (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
  | false => simp only [hguard] at hchk; cases hchk
  | true =>
    simp only [hguard] at hchk
    have hstmtRes : (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)).constsResolve env = true := by
      unfold guardClosedExpr at hguard
      simp only [Bool.and_eq_true] at hguard
      exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hguard.2
    cases hann : annotateFinal claimKernelFuel ctx false 0
        (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
          (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
    | error _ => simp only [hann] at hchk; cases hchk
    | ok stmtA =>
      simp only [hann] at hchk
      obtain ⟨hannR, hstmtARes⟩ := annotateFinal_sound hfa hwf hrc hnop hstmtRes hann
      cases hinf : inferFinal claimKernelFuel ctx 0 stmtA with
      | error _ => simp only [hinf] at hchk; cases hchk
      | ok sTy =>
        simp only [hinf] at hchk
        obtain ⟨hinfR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hstmtARes hinf
        have hstmtEq : stmtA = eqnsStmtExact eq :=
          stmtA_eq_eqnsStmtExact heqA hatom hannR hinfR
        cases hsort : ensureSortFinal claimKernelFuel ctx 0 sTy with
        | error _ => simp only [hsort] at hchk; cases hchk
        | ok _ =>
          simp only [hsort] at hchk
          cases ev with
          | defeq =>
            unfold checkOneRoleEqDefeqStrict at hchk
            cases hhyps : eq.hyps with
            | cons _ _ => simp only [hhyps] at hchk; cases hchk
            | nil =>
              simp only [hhyps] at hchk
              cases hgl : guardClosedExpr ctx (levelParamsRange lv)
                  (closeRoleTelescopePure true eq.vars eq.lhs) with
              | false => simp only [hgl] at hchk; cases hchk
              | true =>
                simp only [hgl] at hchk
                cases hgr : guardClosedExpr ctx (levelParamsRange lv)
                    (closeRoleTelescopePure true eq.vars eq.rhs) with
                | false => simp only [hgr] at hchk; cases hchk
                | true =>
                  simp only [hgr] at hchk
                  have hlhsRes : (closeRoleTelescopePure true eq.vars eq.lhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgl; simp only [Bool.and_eq_true] at hgl
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgl.2
                  have hrhsRes : (closeRoleTelescopePure true eq.vars eq.rhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgr; simp only [Bool.and_eq_true] at hgr
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgr.2
                  cases hanL : annotateFinal claimKernelFuel ctx false 0
                      (closeRoleTelescopePure true eq.vars eq.lhs) with
                  | error _ => simp only [hanL] at hchk; cases hchk
                  | ok lA =>
                    simp only [hanL] at hchk
                    cases hanR : annotateFinal claimKernelFuel ctx false 0
                        (closeRoleTelescopePure true eq.vars eq.rhs) with
                    | error _ => simp only [hanR] at hchk; cases hchk
                    | ok rA =>
                      simp only [hanR] at hchk
                      obtain ⟨hanLR, hlARes⟩ := annotateFinal_sound hfa hwf hrc hnop hlhsRes hanL
                      obtain ⟨hanRR, hrARes⟩ := annotateFinal_sound hfa hwf hrc hnop hrhsRes hanR
                      cases hiL : inferFinal claimKernelFuel ctx 0 lA with
                      | error _ => simp only [hiL] at hchk; cases hchk
                      | ok lTy =>
                        simp only [hiL] at hchk
                        cases hiR : inferFinal claimKernelFuel ctx 0 rA with
                        | error _ => simp only [hiR] at hchk; cases hchk
                        | ok rTy =>
                          simp only [hiR] at hchk
                          obtain ⟨hiLR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hlARes hiL
                          obtain ⟨hiRR, _⟩ := inferFinal_sound hfa hwf hrc hnop hprim hrARes hiR
                          cases hdT : isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                          | error _ => simp only [hdT] at hchk; cases hchk
                          | ok eqTy =>
                            simp only [hdT] at hchk
                            cases eqTy with
                            | false => cases hchk
                            | true =>
                              dsimp only at hchk
                              cases hdV : isDefEqFinal claimKernelFuel ctx 0 lA rA with
                              | error _ => simp only [hdV] at hchk; cases hchk
                              | ok eqVal =>
                                simp only [hdV] at hchk
                                cases eqVal with
                                | false => cases hchk
                                | true =>
                                  have hdeLR : Rules.DefEq env 0 lA rA :=
                                    isDefEqFinal_sound hfa hwf hrc hnop hprim hlARes hrARes hdV
                                  simp only [eqnAtomsOk, Bool.and_eq_true] at hatom
                                  rw [closeRoleTelescopePure_eq] at hanLR hanRR
                                  obtain ⟨pL, hmapL, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.lhs lA hatom.1.2 hanLR
                                  obtain ⟨pR, hmapR, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.rhs rA hatom.2 hanRR
                                  refine Or.inl ⟨by simp [hhyps], ?_⟩
                                  rw [eqnsSideExact_eq_foldTelescope, eqnsSideExact_eq_foldTelescope]
                                  cases hvars : eq.vars with
                                  | nil =>
                                    have hpLnil : pL = [] := List.map_eq_nil_iff.mp (hmapL.trans hvars)
                                    have hpRnil : pR = [] := List.map_eq_nil_iff.mp (hmapR.trans hvars)
                                    subst hpLnil; subst hpRnil
                                    exact hdeLR
                                  | cons _ _ =>
                                    rw [hvars] at hchk
                                    obtain ⟨hPwL, hPwR⟩ := (Bool.and_eq_true _ _).mp hchk
                                    have hneVars : eq.vars ≠ [] := by rw [hvars]; simp
                                    have hneL : pL ≠ [] := fun h => hneVars (by rw [← hmapL, h]; rfl)
                                    have hneR : pR ≠ [] := fun h => hneVars (by rw [← hmapR, h]; rfl)
                                    have hokL : teleAtomsOk 0 (pL.map Prod.fst) eq.lhs = true := by
                                      rw [hmapL]; exact hatom.1.2
                                    have hokR : teleAtomsOk 0 (pR.map Prod.fst) eq.rhs = true := by
                                      rw [hmapR]; exact hatom.2
                                    obtain ⟨pwL, _, hpLeq, _, _⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pL 0 eq.lhs lTy hneL hokL hiLR
                                    obtain ⟨pwR, _, hpReq, _, _⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pR 0 eq.rhs rTy hneR hokR hiRR
                                    have hpwL : pwL = eq.level.zeronessOf :=
                                      outerLamPwOk_foldTelescopeMetas hneL hpLeq hPwL
                                    have hpwR : pwR = eq.level.zeronessOf :=
                                      outerLamPwOk_foldTelescopeMetas hneR hpReq hPwR
                                    rw [hpLeq, hmapL, hpwL, foldTelescopeMetas_uniform] at hdeLR
                                    rw [hpReq, hmapR, hpwR, foldTelescopeMetas_uniform] at hdeLR
                                    simpa [bmeta, hvars] using hdeLR
          | proof p =>
            unfold checkOneRoleEqProofDirect at hchk
            cases hcv : proofEvidenceConstVal? (finalFind? ctx.trie p.1) with
            | none => simp only [hcv] at hchk; cases hchk
            | some cv =>
              simp only [hcv] at hchk
              obtain ⟨ci, hciFind, hciCv, hciNt⟩ := proofEvidenceConstVal?_inv hcv
              rw [hfind] at hciFind
              cases hbeq : Nat.beq cv.levelParams.length lv with
              | false => simp only [hbeq] at hchk; cases hchk
              | true =>
                simp only [hbeq] at hchk
                have hlen : cv.levelParams.length = lv := Nat.eq_of_beq_eq_true hbeq
                have hthmEq :
                    exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) cv.type =
                      posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
                  rw [exprInstLevelParamsFO_eq, levelParamsAsLevels_eq, levelParamsRange_eq, ← hlen]
                  rw [← hciCv]
                  rfl
                rw [hthmEq] at hchk
                have hwfC := hwf ci (List.mem_of_find?_eq_some hciFind)
                have hthmRes :
                    (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).constsResolve env = true := by
                  unfold posOf
                  rw [constsResolve_instantiateLevelParams]
                  exact hwfC.2.2.1
                cases hanVal : annotateFinal claimKernelFuel ctx false 0
                    (exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) p.2) with
                | error _ => simp only [hanVal] at hchk; cases hchk
                | ok valA =>
                  simp only [hanVal] at hchk
                  cases hiVal : inferFinal claimKernelFuel ctx 0 valA with
                  | error _ => simp only [hiVal] at hchk; cases hchk
                  | ok _ =>
                    simp only [hiVal] at hchk
                    cases hdTy : isDefEqFinal claimKernelFuel ctx 0
                        (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) stmtA with
                    | error _ => simp only [hdTy] at hchk; cases hchk
                    | ok eqTy =>
                      simp only [hdTy] at hchk
                      cases eqTy with
                      | false => cases hchk
                      | true =>
                        have hdeTy : Rules.DefEq env 0
                            (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) stmtA :=
                          isDefEqFinal_sound hfa hwf hrc hnop hprim hthmRes hstmtARes hdTy
                        have hlvCi : roleSpecLevels r = some ci.toConstantVal.levelParams.length := by
                          rw [hciCv, hlen]; exact hlvR
                        rw [hstmtEq] at hdeTy
                        exact Or.inr ⟨p.1, ci, hciFind, hciNt, hlvCi, hdeTy⟩

/-- End-to-end `PrimEqnEnv env` from `AllEqnsBound rt`, `BindingRoleShapes env`,
`ctx.hasStr`, and `checkRoleEquationsStrict` (zero `EqnCheckSideCond` required). -/
theorem primEqnEnv_of_checkRoleEquationsStrict_with_shapes {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hbr : BindingRoleShapes env)
    (hchk : checkRoleEquationsStrict ctx rt evs = true) :
    PrimEqnEnv env := by
  have heqA := eqStored_of_checkRoleEquationsStrict hm hfa hfind hall hchk
  have hsup : strLitSupported env = true := hfa.hasStr.symm.trans hstr
  obtain ⟨_, hStrOk, hSolOk, hListOk, hNilOk, hConsOk, hCharOk, hConOk⟩ :=
    strLitSupported_unpack hsup
  have hshapes : Shapes (· < 77) env := {
    bool := fun _ => ⟨hbr.boolPinned, hbr.boolCtorsStored, hbr.boolCtorsTyped⟩
    char := fun _ => hCharOk
    string := fun _ => hStrOk
    list := fun _ => ⟨hListOk, hNilOk, hConsOk⟩
    charOfNat := fun _ => hConOk
    stringOfList := fun _ => hSolOk
    iff := fun _ => hbr.iffPinned
    nonempty := fun _ => hbr.nonemptyPinned
    eqns := fun r h46 _ =>
      ⟨fun h5 => by
        obtain ⟨hty, hanc⟩ := hbr.eqnsRoleTys r h46 h5
        obtain ⟨lv, ty, eqs, hspec⟩ := (roleSpecKindNat_eq_5_iff r).mp h5
        have heqsR : eqnsOfRole r = eqs := by simp [eqnsOfRole, hspec]
        refine ⟨hty, hanc, fun eq hmem => ?_⟩
        rw [heqsR] at hmem
        obtain ⟨ev, hev⟩ := checkRoleEquationsAuxStrict_mem hchk hspec (hall r h5) eq hmem
        exact checkOneRoleEqPureStrict_sound hfa hfind hwf hrc hnop hprim heqA hspec hmem hev,
       fun h1 haw => hbr.walkedAnchorTys r h46 h1 haw⟩
  }
  exact primEqnEnv_of_shapes (baseKit_of_finalEnv hfa hwf hstr hbr) hsup hshapes

/-- End-to-end `PrimEqnEnv env` from `AllEqnsBound rt` plus the standalone executable
`FinalEnv` checks (`ctx.hasStr`, `checkBindingRoleShapesMinFinal`, `checkRoleEquationsStrict`). -/
theorem primEqnEnv_of_checkRoleEquationsStrict_of_allEqnsBound {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt evs = true) :
    PrimEqnEnv env :=
  primEqnEnv_of_checkRoleEquationsStrict_with_shapes hm hfa hfind hwf hrc hnop hprim hstr hall
    (bindingRoleShapes_of_checkMinFinal_with_eq hm hfa hfind hwf hrc hnop hprim hstr
      (eqStored_of_checkRoleEquationsStrict hm hfa hfind hall hchk) hmin)
    hchk

/-- End-to-end `PrimEqnEnv env` from the executable `FinalEnv` checks (`ctx.hasStr`,
`checkAllEqnsBound`, `checkBindingRoleShapesMinFinal`, `checkRoleEquationsStrict`), which are
enforced by `PureVerify.verifyBindingStore` via `allRolesBoundB`, `ctx.hasStr`,
`checkBindingRoleShapesFO`, and `checkRoleEquationsStrictFO`. -/
theorem primEqnEnv_of_checkRoleEquationsStrict {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hallB : checkAllEqnsBound rt = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt evs = true) :
    PrimEqnEnv env :=
  primEqnEnv_of_checkRoleEquationsStrict_of_allEqnsBound hm hfa hfind hwf hrc hnop hprim hstr
    (allEqnsBound_of_check hallB) hmin hchk

/-- End-to-end `PrimEqnEnv env` from `ClaimVerify.runCertifiedKernelTrie` + the executable checks
(`ctx.hasStr`, `checkAllEqnsBound`, `checkBindingRoleShapesMinFinal`, `checkRoleEquationsStrict`)
in any set theory `V`. -/
theorem primEqnEnv_of_runCertifiedKernelTrie_checked (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon} {rt : WRoleTable}
    (hrun : runCertifiedKernelTrie pre ev ds = some (ctx, env))
    (hstr : ctx.hasStr = true)
    (hallB : checkAllEqnsBound rt = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt ev = true) :
    PrimEqnEnv env := by
  obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, hm, hprim⟩ := runCertifiedKernelTrie_facts V hrun
  exact primEqnEnv_of_checkRoleEquationsStrict hm hfa hfind hwf hrc hnop hprim hstr hallB hmin hchk

/-- Direct `Ix.Kernel.PrimEnableValid` from `ClaimVerify.runCertifiedKernelTrie` + the executable
checks (`ctx.hasStr`, `checkAllEqnsBound`, `checkBindingRoleShapesMinFinal`,
`checkRoleEquationsStrict`). -/
theorem primEnableValid_of_runCertifiedKernelTrie_checked (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon} {rt : WRoleTable}
    (hrun : runCertifiedKernelTrie pre ev ds = some (ctx, env))
    (hstr : ctx.hasStr = true)
    (hallB : checkAllEqnsBound rt = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt ev = true)
    (pe : PrimEnable) :
    PrimEnableValid pe env :=
  primEnableValid_of_primEqnEnv
    (primEqnEnv_of_runCertifiedKernelTrie_checked V hrun hstr hallB hmin hchk) pe

/-! ### Theorem-Value-Blind (`Red.deltaThm`-Free) `PrimEqnEnv env.eraseThmVals` Bridge (`B2b-2`) -/

private theorem natOpCod_eraseThmVals (env : Env .anon) (c : KKey) (e : KExpr) :
    natOpCod env.eraseThmVals c e = natOpCod env c e := by
  unfold natOpCod
  by_cases hcb : (c = natBeqName || c = natBleName) = true
  · rw [ite_eq_left hcb, ite_eq_left hcb, Env.find?_eraseThmVals]
    cases env.find? boolName with
    | none => rfl
    | some ci =>
      simp only [Option.map_some, ConstantInfo.eraseThmVal_toConstantVal]
  · rw [ite_eq_right hcb, ite_eq_right hcb]

private theorem natOpTyPinned_eraseThmVals (env : Env .anon) (c : KKey) (ty : KExpr) :
    natOpTyPinned env.eraseThmVals c ty = natOpTyPinned env c ty := by
  unfold natOpTyPinned
  by_cases hp : c = natPredName
  · rw [ite_eq_left hp, ite_eq_left hp]
    cases ty with
    | forallE _ b _ => exact congrArg (_ && ·) (natOpCod_eraseThmVals env c b)
    | _ => rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    cases ty with
    | forallE _ b _ =>
      cases b with
      | forallE _ c' _ => exact congrArg (_ && ·) (natOpCod_eraseThmVals env c c')
      | _ => rfl
    | _ => rfl

private theorem natOpStoredOk_eraseThmVals (env : Env .anon) (n : KKey) :
    natOpStoredOk env.eraseThmVals n = natOpStoredOk env n := by
  unfold natOpStoredOk
  rw [Env.find?_eraseThmVals]
  cases env.find? n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv _ _ =>
      simp only [Option.map_some, ConstantInfo.eraseThmVal, natOpTyPinned_eraseThmVals]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ => rfl

private theorem stdAxiomOk_eraseThmVals (env : Env .anon) (cvA : ConstantVal .anon) :
    stdAxiomOk env.eraseThmVals cvA = stdAxiomOk env cvA := by
  unfold stdAxiomOk
  by_cases hp : cvA.name = propextName
  · rw [ite_eq_left hp, ite_eq_left hp]
    have hEq : decide (env.eraseThmVals.find? eqName = some eqA) =
        decide (env.find? eqName = some eqA) := by
      rw [Env.find?_eraseThmVals]
      cases env.find? eqName with
      | none => rfl
      | some ci => cases ci <;> rfl
    have hIff :
        (match env.eraseThmVals.find? iffName with
         | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal
         | _ => false) =
        (match env.find? iffName with
         | some (.indInfo cvI _) => ConstantVal.matchesPin cvI iffA.toConstantVal
         | _ => false) := by
      rw [Env.find?_eraseThmVals]; cases env.find? iffName with | none => rfl | some ci => cases ci <;> rfl
    have hIffI :
        (match env.eraseThmVals.find? iffIntroName with
         | some (.ctorInfo cvIi 2 2) => ConstantVal.matchesPin cvIi iffIntroA.toConstantVal
         | _ => false) =
        (match env.find? iffIntroName with
         | some (.ctorInfo cvIi 2 2) => ConstantVal.matchesPin cvIi iffIntroA.toConstantVal
         | _ => false) := by
      rw [Env.find?_eraseThmVals]; cases env.find? iffIntroName with | none => rfl | some ci => cases ci <;> rfl
    have hIffR :
        (match env.eraseThmVals.find? iffRecName with
         | some (.recInfo cvIr 4 4 _) => ConstantVal.matchesPin cvIr iffRecA.toConstantVal
         | _ => false) =
        (match env.find? iffRecName with
         | some (.recInfo cvIr 4 4 _) => ConstantVal.matchesPin cvIr iffRecA.toConstantVal
         | _ => false) := by
      rw [Env.find?_eraseThmVals]; cases env.find? iffRecName with | none => rfl | some ci => cases ci <;> rfl
    rw [hEq, hIff, hIffI, hIffR]
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hc : cvA.name = choiceName
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hN :
          (match env.eraseThmVals.find? nonemptyName with
           | some (.indInfo cvN _) => ConstantVal.matchesPin cvN nonemptyA.toConstantVal
           | _ => false) =
          (match env.find? nonemptyName with
           | some (.indInfo cvN _) => ConstantVal.matchesPin cvN nonemptyA.toConstantVal
           | _ => false) := by
        rw [Env.find?_eraseThmVals]; cases env.find? nonemptyName with | none => rfl | some ci => cases ci <;> rfl
      have hNi :
          (match env.eraseThmVals.find? nonemptyIntroName with
           | some (.ctorInfo cvNi 1 1) => ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal
           | _ => false) =
          (match env.find? nonemptyIntroName with
           | some (.ctorInfo cvNi 1 1) => ConstantVal.matchesPin cvNi nonemptyIntroA.toConstantVal
           | _ => false) := by
        rw [Env.find?_eraseThmVals]; cases env.find? nonemptyIntroName with | none => rfl | some ci => cases ci <;> rfl
      have hNr :
          (match env.eraseThmVals.find? nonemptyRecName with
           | some (.recInfo cvNr 3 3 _) => ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal
           | _ => false) =
          (match env.find? nonemptyRecName with
           | some (.recInfo cvNr 3 3 _) => ConstantVal.matchesPin cvNr nonemptyRecA.toConstantVal
           | _ => false) := by
        rw [Env.find?_eraseThmVals]; cases env.find? nonemptyRecName with | none => rfl | some ci => cases ci <;> rfl
      rw [hN, hNi, hNr]
    · rw [ite_eq_right hc, ite_eq_right hc]

private theorem boolPinned_eraseThmVals {env : Env .anon} (h : BoolPinned env) :
    BoolPinned env.eraseThmVals := by
  obtain ⟨ci, hf, hl, ht⟩ := h
  refine ⟨ci.eraseThmVal, by rw [Env.find?_eraseThmVals, hf]; rfl, ?_, ?_⟩
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hl
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact ht

private theorem boolCtorsStored_eraseThmVals {env : Env .anon} (h : BoolCtorsStored env) :
    BoolCtorsStored env.eraseThmVals := by
  obtain ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := h
  refine ⟨⟨a.eraseThmVal, by rw [Env.find?_eraseThmVals, ha]; rfl, ?_⟩,
          ⟨b.eraseThmVal, by rw [Env.find?_eraseThmVals, hb]; rfl, ?_⟩⟩
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hla
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hlb

private theorem boolCtorsTyped_eraseThmVals {env : Env .anon} (h : BoolCtorsTyped env) :
    BoolCtorsTyped env.eraseThmVals := by
  obtain ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩ := h
  refine ⟨⟨a.eraseThmVal, by rw [Env.find?_eraseThmVals, ha]; rfl, ?_⟩,
          ⟨b.eraseThmVal, by rw [Env.find?_eraseThmVals, hb]; rfl, ?_⟩⟩
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hla
  · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hlb

private theorem iffPinned_eraseThmVals {env : Env .anon} (h : IffPinned env) :
    IffPinned env.eraseThmVals := by
  intro cvA hname hpin
  rw [stdAxiomOk_eraseThmVals]
  exact h cvA hname hpin

private theorem nonemptyPinned_eraseThmVals {env : Env .anon} (h : NonemptyPinned env) :
    NonemptyPinned env.eraseThmVals := by
  intro cvA hname hpin
  rw [stdAxiomOk_eraseThmVals]
  exact h cvA hname hpin

private theorem baseKit_eraseThmVals {env : Env .anon} (h : BaseKit env) :
    BaseKit env.eraseThmVals where
  storeClosed := h.storeClosed.eraseThmVals
  wf := h.wf.eraseThmVals
  eqStored := Env.find?_eraseThmVals_nonThm_mpr h.eqStored rfl
  eqReflStored := Env.find?_eraseThmVals_nonThm_mpr h.eqReflStored rfl
  natStored := Env.find?_eraseThmVals_nonThm_mpr h.natStored rfl
  natZeroStored := Env.find?_eraseThmVals_nonThm_mpr h.natZeroStored rfl
  natSuccStored := Env.find?_eraseThmVals_nonThm_mpr h.natSuccStored rfl
  natLit := by rw [natLitSupported_eraseThmVals]; exact h.natLit
  natPredOk := by rw [natOpStoredOk_eraseThmVals]; exact h.natPredOk
  natOpsOk := fun r hr => by rw [natOpStoredOk_eraseThmVals]; exact h.natOpsOk r hr
  boolPinned := boolPinned_eraseThmVals h.boolPinned
  boolCtorsStored := boolCtorsStored_eraseThmVals h.boolCtorsStored
  boolCtorsTyped := boolCtorsTyped_eraseThmVals h.boolCtorsTyped

/-- Theorem-value-blind (`Red.deltaThm`-free) `RoleExactTy` soundness over `env.eraseThmVals`. -/
theorem roleExactTy_eraseThmVals_of_checkFinal {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprimND : PrimEnableValidND ctx.prim env)
    {r : Role} (h : checkRoleExactTyFinal ctx r = true) :
    RoleExactTy env.eraseThmVals r := by
  unfold checkRoleExactTyFinal at h
  cases hf : finalFind? ctx.trie (.role r) with
  | none => rw [hf] at h; cases h
  | some ci =>
    cases hlv : roleSpecLevels r with
    | none => rw [hf, hlv] at h; cases h
    | some lv =>
      cases hrt : roleTypeExact r with
      | none => rw [hf, hlv, hrt] at h; cases h
      | some T₀ =>
        rw [hf, hlv, hrt] at h
        dsimp only at h
        cases hg : (Nat.beq ci.toConstantVal.levelParams.length lv && constsResolveFinal ctx T₀) with
        | false => rw [hg] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        | true =>
          rw [hg] at h; simp only [↓reduceIte] at h
          obtain ⟨hLenB, hResF⟩ := (Bool.and_eq_true _ _).mp hg
          have hLen : ci.toConstantVal.levelParams.length = lv := Nat.eq_of_beq_eq_true hLenB
          cases hde : isDefEqFinal claimKernelFuel ctx 0
              (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) T₀ with
          | error _ => rw [hde] at h; cases h
          | ok b =>
            rw [hde] at h
            cases b with
            | false => cases h
            | true =>
              have hciFind : env.find? (.role r) = some ci := by rw [← hfind]; exact hf
              have hnt : ci.isTowerEntry = false :=
                isTowerEntry_false_of_find? hciFind (fun T heq => (projTableName_ne_roleKey T r) heq.symm)
              have hwfC := hwf ci (List.mem_of_find?_eq_some hciFind)
              have hposRes : (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).constsResolve env = true := by
                unfold posOf
                rw [constsResolve_instantiateLevelParams]
                exact hwfC.2.2.1
              have hT0Res := constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hResF
              have hdeND := isDefEqFinal_soundND hfa hwfT hwf hrc hnop hprimND hposRes hT0Res hde
              refine ⟨ci.eraseThmVal, T₀, by rw [Env.find?_eraseThmVals, hciFind]; rfl, ?_, ?_, hrt, ?_⟩
              · rw [ConstantInfo.eraseThmVal_isTowerEntry]; exact hnt
              · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hLen ▸ hlv
              · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hdeND

/-- Theorem-value-blind (`Red.deltaThm`-free) soundness of `checkOneRoleEqPureStrict` directly
into `EqnValid env.eraseThmVals r eq`. -/
theorem checkOneRoleEqPureStrict_soundND {env : Env .anon} {ctx : FinalEnv .anon}
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprimND : PrimEnableValidND ctx.prim env)
    (heqA : env.find? eqName = some eqA)
    {r : Role} {lv : Nat} {ty : KExpr} {eqs : List (Equation .anon)}
    (hspec : r.spec (md := .anon) = .eqns lv ty eqs)
    {eq : Equation .anon} (hmem : eq ∈ eqs)
    {ev : Evidence (Key .anon × KExpr)}
    (hchk : checkOneRoleEqPureStrict ctx lv eq ev = true) :
    EqnValid env.eraseThmVals r eq := by
  have heqAE : env.eraseThmVals.find? eqName = some eqA :=
    Env.find?_eraseThmVals_nonThm_mpr heqA rfl
  have hatom : eqnAtomsOk eq = true := all_role_eqns_atomsOk r lv ty eqs hspec eq hmem
  have hlvR : roleSpecLevels r = some lv := by
    simp [roleSpecLevels, specDecl, hspec]
  unfold checkOneRoleEqPureStrict at hchk
  cases hguard : guardClosedExpr ctx (levelParamsRange lv)
      (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
  | false => simp only [hguard] at hchk; cases hchk
  | true =>
    simp only [hguard] at hchk
    have hstmtRes :
        (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
          (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)).constsResolve env = true := by
      unfold guardClosedExpr at hguard
      simp only [Bool.and_eq_true] at hguard
      exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hguard.2
    cases hann : annotateFinal claimKernelFuel ctx false 0
        (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
          (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
    | error _ => simp only [hann] at hchk; cases hchk
    | ok stmtA =>
      simp only [hann] at hchk
      obtain ⟨hannR, hstmtARes⟩ := annotateFinal_sound hfa hwf hrc hnop hstmtRes hann
      cases hinf : inferFinal claimKernelFuel ctx 0 stmtA with
      | error _ => simp only [hinf] at hchk; cases hchk
      | ok sTy =>
        simp only [hinf] at hchk
        obtain ⟨hinfR, _⟩ := inferFinal_soundND hfa hwfT hwf hrc hnop hprimND hstmtARes hinf
        have hstmtEq : stmtA = eqnsStmtExact eq :=
          stmtA_eq_eqnsStmtExact heqAE hatom hannR hinfR
        cases hsort : ensureSortFinal claimKernelFuel ctx 0 sTy with
        | error _ => simp only [hsort] at hchk; cases hchk
        | ok _ =>
          simp only [hsort] at hchk
          cases ev with
          | defeq =>
            unfold checkOneRoleEqDefeqStrict at hchk
            cases hhyps : eq.hyps with
            | cons _ _ => simp only [hhyps] at hchk; cases hchk
            | nil =>
              simp only [hhyps] at hchk
              cases hgl : guardClosedExpr ctx (levelParamsRange lv)
                  (closeRoleTelescopePure true eq.vars eq.lhs) with
              | false => simp only [hgl] at hchk; cases hchk
              | true =>
                simp only [hgl] at hchk
                cases hgr : guardClosedExpr ctx (levelParamsRange lv)
                    (closeRoleTelescopePure true eq.vars eq.rhs) with
                | false => simp only [hgr] at hchk; cases hchk
                | true =>
                  simp only [hgr] at hchk
                  have hlhsRes : (closeRoleTelescopePure true eq.vars eq.lhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgl; simp only [Bool.and_eq_true] at hgl
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgl.2
                  have hrhsRes : (closeRoleTelescopePure true eq.vars eq.rhs).constsResolve env = true := by
                    unfold guardClosedExpr at hgr; simp only [Bool.and_eq_true] at hgr
                    exact constsResolveFinal_implies_constsResolve hfind hfa.hasNat hfa.hasStr hgr.2
                  cases hanL : annotateFinal claimKernelFuel ctx false 0
                      (closeRoleTelescopePure true eq.vars eq.lhs) with
                  | error _ => simp only [hanL] at hchk; cases hchk
                  | ok lA =>
                    simp only [hanL] at hchk
                    cases hanR : annotateFinal claimKernelFuel ctx false 0
                        (closeRoleTelescopePure true eq.vars eq.rhs) with
                    | error _ => simp only [hanR] at hchk; cases hchk
                    | ok rA =>
                      simp only [hanR] at hchk
                      obtain ⟨hanLR, hlARes⟩ := annotateFinal_sound hfa hwf hrc hnop hlhsRes hanL
                      obtain ⟨hanRR, hrARes⟩ := annotateFinal_sound hfa hwf hrc hnop hrhsRes hanR
                      cases hiL : inferFinal claimKernelFuel ctx 0 lA with
                      | error _ => simp only [hiL] at hchk; cases hchk
                      | ok lTy =>
                        simp only [hiL] at hchk
                        cases hiR : inferFinal claimKernelFuel ctx 0 rA with
                        | error _ => simp only [hiR] at hchk; cases hchk
                        | ok rTy =>
                          simp only [hiR] at hchk
                          obtain ⟨hiLR, _⟩ := inferFinal_soundND hfa hwfT hwf hrc hnop hprimND hlARes hiL
                          obtain ⟨hiRR, _⟩ := inferFinal_soundND hfa hwfT hwf hrc hnop hprimND hrARes hiR
                          cases hdT : isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                          | error _ => simp only [hdT] at hchk; cases hchk
                          | ok eqTy =>
                            simp only [hdT] at hchk
                            cases eqTy with
                            | false => cases hchk
                            | true =>
                              dsimp only at hchk
                              cases hdV : isDefEqFinal claimKernelFuel ctx 0 lA rA with
                              | error _ => simp only [hdV] at hchk; cases hchk
                              | ok eqVal =>
                                simp only [hdV] at hchk
                                cases eqVal with
                                | false => cases hchk
                                | true =>
                                  have hdeLR : Rules.DefEq env.eraseThmVals 0 lA rA :=
                                    isDefEqFinal_soundND hfa hwfT hwf hrc hnop hprimND hlARes hrARes hdV
                                  simp only [eqnAtomsOk, Bool.and_eq_true] at hatom
                                  rw [closeRoleTelescopePure_eq] at hanLR hanRR
                                  obtain ⟨pL, hmapL, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.lhs lA hatom.1.2 hanLR
                                  obtain ⟨pR, hmapR, rfl⟩ :=
                                    annot_foldTelescope_inv true eq.vars 0 eq.rhs rA hatom.2 hanRR
                                  refine Or.inl ⟨by simp [hhyps], ?_⟩
                                  rw [eqnsSideExact_eq_foldTelescope, eqnsSideExact_eq_foldTelescope]
                                  cases hvars : eq.vars with
                                  | nil =>
                                    have hpLnil : pL = [] := List.map_eq_nil_iff.mp (hmapL.trans hvars)
                                    have hpRnil : pR = [] := List.map_eq_nil_iff.mp (hmapR.trans hvars)
                                    subst hpLnil; subst hpRnil
                                    exact hdeLR
                                  | cons _ _ =>
                                    rw [hvars] at hchk
                                    obtain ⟨hPwL, hPwR⟩ := (Bool.and_eq_true _ _).mp hchk
                                    have hneVars : eq.vars ≠ [] := by rw [hvars]; simp
                                    have hneL : pL ≠ [] := fun h => hneVars (by rw [← hmapL, h]; rfl)
                                    have hneR : pR ≠ [] := fun h => hneVars (by rw [← hmapR, h]; rfl)
                                    have hokL : teleAtomsOk 0 (pL.map Prod.fst) eq.lhs = true := by
                                      rw [hmapL]; exact hatom.1.2
                                    have hokR : teleAtomsOk 0 (pR.map Prod.fst) eq.rhs = true := by
                                      rw [hmapR]; exact hatom.2
                                    obtain ⟨pwL, _, hpLeq, _, _⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pL 0 eq.lhs lTy hneL hokL hiLR
                                    obtain ⟨pwR, _, hpReq, _, _⟩ :=
                                      infer_lam_foldTelescopeMetas_inv pR 0 eq.rhs rTy hneR hokR hiRR
                                    have hpwL : pwL = eq.level.zeronessOf :=
                                      outerLamPwOk_foldTelescopeMetas hneL hpLeq hPwL
                                    have hpwR : pwR = eq.level.zeronessOf :=
                                      outerLamPwOk_foldTelescopeMetas hneR hpReq hPwR
                                    rw [hpLeq, hmapL, hpwL, foldTelescopeMetas_uniform] at hdeLR
                                    rw [hpReq, hmapR, hpwR, foldTelescopeMetas_uniform] at hdeLR
                                    simpa [bmeta, hvars] using hdeLR
          | proof p =>
            unfold checkOneRoleEqProofDirect at hchk
            cases hcv : proofEvidenceConstVal? (finalFind? ctx.trie p.1) with
            | none => simp only [hcv] at hchk; cases hchk
            | some cv =>
              simp only [hcv] at hchk
              obtain ⟨ci, hciFind, hciCv, hciNt⟩ := proofEvidenceConstVal?_inv hcv
              rw [hfind] at hciFind
              cases hbeq : Nat.beq cv.levelParams.length lv with
              | false => simp only [hbeq] at hchk; cases hchk
              | true =>
                simp only [hbeq] at hchk
                have hlen : cv.levelParams.length = lv := Nat.eq_of_beq_eq_true hbeq
                have hthmEq :
                    exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) cv.type =
                      posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
                  rw [exprInstLevelParamsFO_eq, levelParamsAsLevels_eq, levelParamsRange_eq, ← hlen]
                  rw [← hciCv]
                  rfl
                rw [hthmEq] at hchk
                have hwfC := hwf ci (List.mem_of_find?_eq_some hciFind)
                have hthmRes :
                    (posOf ci.toConstantVal.levelParams ci.toConstantVal.type).constsResolve env = true := by
                  unfold posOf
                  rw [constsResolve_instantiateLevelParams]
                  exact hwfC.2.2.1
                cases hanVal : annotateFinal claimKernelFuel ctx false 0
                    (exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels (levelParamsRange lv)) p.2) with
                | error _ => simp only [hanVal] at hchk; cases hchk
                | ok valA =>
                  simp only [hanVal] at hchk
                  cases hiVal : inferFinal claimKernelFuel ctx 0 valA with
                  | error _ => simp only [hiVal] at hchk; cases hchk
                  | ok _ =>
                    simp only [hiVal] at hchk
                    cases hdTy : isDefEqFinal claimKernelFuel ctx 0
                        (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) stmtA with
                    | error _ => simp only [hdTy] at hchk; cases hchk
                    | ok eqTy =>
                      simp only [hdTy] at hchk
                      cases eqTy with
                      | false => cases hchk
                      | true =>
                        have hdeTy : Rules.DefEq env.eraseThmVals 0
                            (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) stmtA :=
                          isDefEqFinal_soundND hfa hwfT hwf hrc hnop hprimND hthmRes hstmtARes hdTy
                        have hlvCi : roleSpecLevels r = some ci.eraseThmVal.toConstantVal.levelParams.length := by
                          rw [ConstantInfo.eraseThmVal_toConstantVal, hciCv, hlen]; exact hlvR
                        rw [hstmtEq] at hdeTy
                        refine Or.inr ⟨p.1, ci.eraseThmVal, by rw [Env.find?_eraseThmVals, hciFind]; rfl, ?_, hlvCi, ?_⟩
                        · rw [ConstantInfo.eraseThmVal_isTowerEntry]; exact hciNt
                        · rw [ConstantInfo.eraseThmVal_toConstantVal]; exact hdeTy

/-- End-to-end theorem-value-blind (`Red.deltaThm`-free) `PrimEqnEnv env.eraseThmVals` directly
from `AllEqnsBound rt` and the executable `FinalEnv` checks (`ctx.hasStr`,
`checkBindingRoleShapesMinFinal`, `checkRoleEquationsStrict`). -/
theorem primEqnEnv_eraseThmVals_of_checkRoleEquationsStrict_of_allEqnsBound
    {V : Type w} [SetTheory V]
    {env : Env .anon} {ctx : FinalEnv .anon} {rt : WRoleTable} {evs : Evidences .anon}
    (hm : EnvModelT V .verified env)
    (hfa : FinalEnvAgree env ctx) (hwfT : ctx.trie.WF)
    (hfind : ∀ k, finalFind? ctx.trie k = env.find? k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env) (hnop : NatOpGuardInv env)
    (hprim : PrimEnableValid ctx.prim env)
    (hprimND : PrimEnableValidND ctx.prim env)
    (hstr : ctx.hasStr = true)
    (hall : AllEqnsBound rt)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt evs = true) :
    PrimEqnEnv env.eraseThmVals := by
  have heqA := eqStored_of_checkRoleEquationsStrict hm hfa hfind hall hchk
  have hbr := bindingRoleShapes_of_checkMinFinal_with_eq hm hfa hfind hwf hrc hnop hprim hstr heqA hmin
  have hsup : strLitSupported env = true := hfa.hasStr.symm.trans hstr
  have hsupE : strLitSupported env.eraseThmVals = true := by
    rw [strLitSupported_eraseThmVals]; exact hsup
  obtain ⟨_, hStrOk, hSolOk, hListOk, hNilOk, hConsOk, hCharOk, hConOk⟩ :=
    strLitSupported_unpack hsupE
  have hRoles : bindingRoleCheckRoles.all (checkRoleExactTyFinal ctx) = true := by
    unfold checkBindingRoleShapesMinFinal at hmin
    simp only [Bool.and_eq_true] at hmin
    exact hmin.2
  have hRoleOkE : ∀ r ∈ bindingRoleCheckRoles, RoleExactTy env.eraseThmVals r :=
    fun r hr => roleExactTy_eraseThmVals_of_checkFinal hfa hwfT hfind hwf hrc hnop hprimND
      (List.all_eq_true.mp hRoles r hr)
  have hshapesE : Shapes (· < 77) env.eraseThmVals := {
    bool := fun _ => ⟨boolPinned_eraseThmVals hbr.boolPinned,
      boolCtorsStored_eraseThmVals hbr.boolCtorsStored,
      boolCtorsTyped_eraseThmVals hbr.boolCtorsTyped⟩
    char := fun _ => hCharOk
    string := fun _ => hStrOk
    list := fun _ => ⟨hListOk, hNilOk, hConsOk⟩
    charOfNat := fun _ => hConOk
    stringOfList := fun _ => hSolOk
    iff := fun _ => iffPinned_eraseThmVals hbr.iffPinned
    nonempty := fun _ => nonemptyPinned_eraseThmVals hbr.nonemptyPinned
    eqns := fun r h46 _ =>
      ⟨fun h5 => by
        obtain ⟨hr, har⟩ := mem_bindingRoleCheckRoles_eqns r h5
        obtain ⟨lv, ty, eqs, hspec⟩ := (roleSpecKindNat_eq_5_iff r).mp h5
        have heqsR : eqnsOfRole r = eqs := by simp [eqnsOfRole, hspec]
        refine ⟨hRoleOkE r hr, fun ar hmem => hRoleOkE ar (har ar hmem), fun eq hmem => ?_⟩
        rw [heqsR] at hmem
        obtain ⟨ev, hev⟩ := checkRoleEquationsAuxStrict_mem hchk hspec (hall r h5) eq hmem
        exact checkOneRoleEqPureStrict_soundND hfa hwfT hfind hwf hrc hnop hprimND heqA hspec hmem hev,
       fun h1 haw => by
        rcases walkedAnchor46_cases r h46 h1 haw with rfl | rfl
        · exact hRoleOkE .ofDecideEqTrue (List.mem_append_right _ (by decide))
        · exact hRoleOkE .ofDecideEqFalse (List.mem_append_right _ (by decide))⟩
  }
  exact primEqnEnv_of_shapes (baseKit_eraseThmVals (baseKit_of_finalEnv hfa hwf hstr hbr))
    hsupE hshapesE

/-- End-to-end `PrimEqnEnv env.eraseThmVals` from `ClaimVerify.runCertifiedKernelTrie` +
the executable checks (`ctx.hasStr`, `checkAllEqnsBound`, `checkBindingRoleShapesMinFinal`,
`checkRoleEquationsStrict`). -/
theorem primEqnEnv_eraseThmVals_of_runCertifiedKernelTrie_checked (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon} {rt : WRoleTable}
    (hrun : runCertifiedKernelTrie pre ev ds = some (ctx, env))
    (hstr : ctx.hasStr = true)
    (hallB : checkAllEqnsBound rt = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt ev = true) :
    PrimEqnEnv env.eraseThmVals := by
  obtain ⟨_, hfa, hfind, hwf, _, hrc, hnop, hm, hprim⟩ := runCertifiedKernelTrie_facts V hrun
  obtain ⟨hwfT, hprimNone⟩ := runCertifiedKernelTrie_trieWF_and_prim V hrun
  have hprimND : PrimEnableValidND ctx.prim env := by
    rw [hprimNone]; exact PrimEnableValid.none env.eraseThmVals
  exact primEqnEnv_eraseThmVals_of_checkRoleEquationsStrict_of_allEqnsBound
    hm hfa hwfT hfind hwf hrc hnop hprim hprimND hstr (allEqnsBound_of_check hallB) hmin hchk

/-- Direct `Ix.Kernel.PrimEnableValidND` from `ClaimVerify.runCertifiedKernelTrie` +
the executable checks (`ctx.hasStr`, `checkAllEqnsBound`, `checkBindingRoleShapesMinFinal`,
`checkRoleEquationsStrict`). -/
theorem primEnableValidND_of_runCertifiedKernelTrie_checked (V : Type w) [SetTheory V]
    {pre : Bool} {ev : Evidences .anon} {ds : List (Declaration .anon)}
    {ctx : FinalEnv .anon} {env : Env .anon} {rt : WRoleTable}
    (hrun : runCertifiedKernelTrie pre ev ds = some (ctx, env))
    (hstr : ctx.hasStr = true)
    (hallB : checkAllEqnsBound rt = true)
    (hmin : checkBindingRoleShapesMinFinal ctx = true)
    (hchk : checkRoleEquationsStrict ctx rt ev = true)
    (pe : PrimEnable) :
    PrimEnableValidND pe env :=
  primEnableValidND_of_primEqnEnv_erase
    (primEqnEnv_eraseThmVals_of_runCertifiedKernelTrie_checked V hrun hstr hallB hmin hchk) pe

/-! ## Section 8: Shipped `PureVerify.verifyBindingStore` Semantic Bridge -/

private theorem outerLamPwOkFO_eq (e : KExpr) (ℓ : KLevel) :
    outerLamPwOkFO e ℓ = outerLamPwOk e ℓ := by
  cases e <;> simp [outerLamPwOkFO, outerLamPwOk, pwEqFO_eq]

private theorem checkOneRoleEqDefeqStrict_of_FO {ctx : FinalEnv .anon}
    {params : List LevelParam} {eq : Equation .anon}
    (h : checkOneRoleEqDefeqStrictFO ctx params eq = true) :
    checkOneRoleEqDefeqStrict ctx params eq = true := by
  unfold checkOneRoleEqDefeqStrictFO at h
  unfold checkOneRoleEqDefeqStrict
  cases h0 : eq.hyps with
  | cons _ _ => rw [h0] at h; exact nomatch h
  | nil =>
    rw [h0] at h; dsimp only at h ⊢
    cases h1 : guardClosedExpr ctx params (closeRoleTelescopePure true eq.vars eq.lhs) with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h; dsimp only at h ⊢
      cases h2 : guardClosedExpr ctx params (closeRoleTelescopePure true eq.vars eq.rhs) with
      | false => rw [h2] at h; exact nomatch h
      | true =>
        rw [h2] at h; dsimp only at h ⊢
        cases h3 : annotateFinal claimKernelFuel ctx false 0
            (closeRoleTelescopePure true eq.vars eq.lhs) with
        | error _ => rw [h3] at h; exact nomatch h
        | ok lA =>
          rw [h3] at h; dsimp only at h ⊢
          cases h4 : annotateFinal claimKernelFuel ctx false 0
              (closeRoleTelescopePure true eq.vars eq.rhs) with
          | error _ => rw [h4] at h; exact nomatch h
          | ok rA =>
            rw [h4] at h; dsimp only at h ⊢
            cases h5 : inferFinal claimKernelFuel ctx 0 lA with
            | error _ => rw [h5] at h; exact nomatch h
            | ok lTy =>
              rw [h5] at h; dsimp only at h ⊢
              cases h6 : inferFinal claimKernelFuel ctx 0 rA with
              | error _ => rw [h6] at h; exact nomatch h
              | ok rTy =>
                rw [h6] at h; dsimp only at h ⊢
                cases h7 : isDefEqFinal claimKernelFuel ctx 0 lTy rTy with
                | error _ => rw [h7] at h; exact nomatch h
                | ok eqTy =>
                  rw [h7] at h
                  cases eqTy with
                  | false => exact nomatch h
                  | true =>
                    dsimp only at h ⊢
                    cases h8 : isDefEqFinal claimKernelFuel ctx 0 lA rA with
                    | error _ => rw [h8] at h; exact nomatch h
                    | ok eqVal =>
                      rw [h8] at h
                      cases eqVal with
                      | false => exact nomatch h
                      | true =>
                        dsimp only at h ⊢
                        cases hv : eq.vars with
                        | nil => rw [hv] at h
                        | cons _ _ =>
                          rw [hv] at h; dsimp only at h ⊢
                          simpa only [outerLamPwOkFO_eq] using h

private theorem checkOneRoleEqProofDirect_of_FO {ctx : FinalEnv .anon}
    {levels : Nat} {params : List LevelParam} {stmtA : KExpr}
    {k : Key .anon} {val : KExpr}
    (h : checkOneRoleEqProofDirectFO ctx levels params stmtA k val = true) :
    checkOneRoleEqProofDirect ctx levels params stmtA k val = true := by
  unfold checkOneRoleEqProofDirectFO at h
  unfold checkOneRoleEqProofDirect
  cases h1 : proofEvidenceConstVal? (finalFind? ctx.trie k) with
  | none => rw [h1] at h; exact nomatch h
  | some cv =>
    rw [h1] at h; dsimp only at h ⊢
    cases h2 : Nat.beq cv.levelParams.length levels with
    | false => rw [h2] at h; exact nomatch h
    | true =>
      rw [h2] at h; dsimp only at h ⊢
      cases h3 : annotateFinal claimKernelFuel ctx false 0
          (exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels params) val) with
      | error _ => rw [h3] at h; exact nomatch h
      | ok valA =>
        rw [h3] at h; dsimp only at h ⊢
        cases h4 : inferFinal claimKernelFuel ctx 0 valA with
        | error _ => rw [h4] at h; exact nomatch h
        | ok _ =>
          rw [h4] at h; dsimp only at h ⊢
          cases h5 : isDefEqFinal claimKernelFuel ctx 0
              (exprInstLevelParamsFO cv.levelParams (levelParamsAsLevels params) cv.type) stmtA with
          | error _ => rw [h5] at h; exact nomatch h
          | ok eqTy =>
            rw [h5] at h
            cases eqTy with
            | false => exact nomatch h
            | true => rfl

private theorem checkOneRoleEqPureStrict_of_FO {ctx : FinalEnv .anon}
    {levels : Nat} {eq : Equation .anon} {ev : Evidence (Key .anon × KExpr)}
    (h : checkOneRoleEqPureStrictFO ctx levels eq ev = true) :
    checkOneRoleEqPureStrict ctx levels eq ev = true := by
  unfold checkOneRoleEqPureStrictFO at h
  unfold checkOneRoleEqPureStrict
  dsimp only at h ⊢
  cases h1 : guardClosedExpr ctx (levelParamsRange levels)
      (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
        (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
  | false => rw [h1] at h; exact nomatch h
  | true =>
    rw [h1] at h; dsimp only at h ⊢
    cases h2 : annotateFinal claimKernelFuel ctx false 0
        (closeRoleTelescopePure false (listAppendExpr eq.vars eq.hyps)
          (.app (.app (.app (.const eqName [eq.level]) eq.carrier) eq.lhs) eq.rhs)) with
    | error _ => rw [h2] at h; exact nomatch h
    | ok stmtA =>
      rw [h2] at h; dsimp only at h ⊢
      cases h3 : inferFinal claimKernelFuel ctx 0 stmtA with
      | error _ => rw [h3] at h; exact nomatch h
      | ok sTy =>
        rw [h3] at h; dsimp only at h ⊢
        cases h4 : ensureSortFinal claimKernelFuel ctx 0 sTy with
        | error _ => rw [h4] at h; exact nomatch h
        | ok _ =>
          rw [h4] at h; dsimp only at h ⊢
          cases ev with
          | defeq => exact checkOneRoleEqDefeqStrict_of_FO h
          | proof p => exact checkOneRoleEqProofDirect_of_FO h

private theorem checkEqEvPairsStrict_of_FO {ctx : FinalEnv .anon} {levels : Nat} :
    ∀ {eqs : List (Equation .anon)} {evs : List (Evidence (Key .anon × KExpr))},
      checkEqEvPairsStrictFO ctx levels eqs evs = true →
      checkEqEvPairsStrict ctx levels eqs evs = true
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | eq :: eqs', e :: es', h => by
    unfold checkEqEvPairsStrictFO at h
    unfold checkEqEvPairsStrict
    dsimp only at h ⊢
    cases h1 : checkOneRoleEqPureStrictFO ctx levels eq e with
    | false => rw [h1] at h; exact nomatch h
    | true =>
      rw [h1] at h; dsimp only at h
      rw [checkOneRoleEqPureStrict_of_FO h1]
      exact checkEqEvPairsStrict_of_FO h

private theorem checkRoleEquationsAuxStrict_of_FO {ctx : FinalEnv .anon} {evs : Evidences .anon} :
    ∀ {bs : List WRoleBinding},
      checkRoleEquationsAuxStrictFO ctx evs bs = true →
      checkRoleEquationsAuxStrict ctx evs bs = true
  | [], _ => rfl
  | b :: rest, h => by
    unfold checkRoleEquationsAuxStrictFO at h
    unfold checkRoleEquationsAuxStrict
    dsimp only at h ⊢
    cases hr : roleOfIdx? b.roleIdx with
    | none => rw [hr] at h; exact nomatch h
    | some r =>
      rw [hr] at h; dsimp only at h ⊢
      cases hs : roleEqnsSpec? b.roleIdx with
      | none =>
        rw [hs] at h; dsimp only at h ⊢
        exact checkRoleEquationsAuxStrict_of_FO h
      | some p =>
        rw [hs] at h; dsimp only at h ⊢
        cases hp : checkEqEvPairsStrictFO ctx p.1 p.2 (evidencesOfFO r evs) with
        | false => rw [hp] at h; exact nomatch h
        | true =>
          rw [hp] at h; dsimp only at h
          rw [checkEqEvPairsStrict_of_FO hp]
          exact checkRoleEquationsAuxStrict_of_FO h

/-- The first-order `ClaimVerify.checkRoleEquationsStrictFO` enforced by `verifyBindingStore`
implies `PrimEqnsBridge.checkRoleEquationsStrict`. -/
theorem checkRoleEquationsStrict_of_FO {ctx : FinalEnv .anon} {rt : WRoleTable}
    {evs : Evidences .anon}
    (h : checkRoleEquationsStrictFO ctx rt evs = true) :
    checkRoleEquationsStrict ctx rt evs = true :=
  checkRoleEquationsAuxStrict_of_FO h

private theorem checkNatOpCodFinalFO_eq (ctx : FinalEnv .anon) (c : KKey) (e : KExpr) :
    checkNatOpCodFinalFO ctx c e = checkNatOpCodFinal ctx c e := by
  unfold checkNatOpCodFinalFO checkNatOpCodFinal
  have hcond : (keyEqFO c natBeqName || keyEqFO c natBleName) =
      (c = natBeqName || c = natBleName) := by
    simp only [keyEqFO_eq]
    by_cases h1 : c = natBeqName <;> by_cases h2 : c = natBleName <;> simp [h1, h2]
  rw [hcond]
  by_cases hcb : (c = natBeqName || c = natBleName) = true
  · rw [hcb, ite_eq_left hcb]
    dsimp only
    rw [isConstNilFO_eq]
    cases finalFind? ctx.trie boolName with
    | none => rfl
    | some ci =>
      cases ci.toConstantVal.levelParams with
      | nil => simp only [List.isEmpty_nil, Bool.true_and, isSortOneFO_eq]
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_and]
  · have hcbF : (c = natBeqName || c = natBleName) = false := Bool.eq_false_iff.mpr hcb
    rw [hcbF, ite_eq_right hcb]
    exact isConstNilFO_eq natName e

private theorem checkNatOpTyPinnedFinalFO_eq (ctx : FinalEnv .anon) (c : KKey) (ty : KExpr) :
    checkNatOpTyPinnedFinalFO ctx c ty = checkNatOpTyPinnedFinal ctx c ty := by
  unfold checkNatOpTyPinnedFinalFO checkNatOpTyPinnedFinal
  by_cases hp : c = natPredName
  · have hkey : keyEqFO c natPredName = true := by rw [keyEqFO_eq]; exact beq_iff_eq.mpr hp
    rw [hkey, ite_eq_left hp]
    cases ty with
    | forallE _ body _ => simp only [isConstNilFO_eq, checkNatOpCodFinalFO_eq]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  · have hkey : keyEqFO c natPredName = false := by rw [keyEqFO_eq]; exact beq_false_of_ne hp
    rw [hkey, ite_eq_right hp]
    cases ty with
    | forallE _ inner _ =>
      cases inner with
      | forallE _ body _ =>
        simp only [isConstNilFO_eq, checkNatOpCodFinalFO_eq, Bool.and_assoc]
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp only [Bool.and_false]
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl

private theorem checkNatOpStoredOkFinalFO_eq (ctx : FinalEnv .anon) (n : KKey) :
    checkNatOpStoredOkFinalFO ctx n = checkNatOpStoredOkFinal ctx n := by
  unfold checkNatOpStoredOkFinalFO checkNatOpStoredOkFinal
  cases finalFind? ctx.trie n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv _ _ =>
      cases cv.levelParams with
      | nil => simp only [List.isEmpty_nil, Bool.true_and, checkNatOpTyPinnedFinalFO_eq]
      | cons _ _ => simp only [List.isEmpty_cons, Bool.false_and]
    | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ => rfl

private theorem checkAllNatOpsStoredOkFO_sound {ctx : FinalEnv .anon}
    (h : checkAllNatOpsStoredOkFO ctx = true) :
    checkNatOpStoredOkFinal ctx natPredName = true ∧
    Rules.natBinOpNames.all (checkNatOpStoredOkFinal ctx) = true := by
  unfold checkAllNatOpsStoredOkFO at h
  simp only [checkNatOpStoredOkFinalFO_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPred, hAdd⟩, hSub⟩, hMul⟩, hPow⟩, hBeq⟩, hBle⟩, hDiv⟩, hMod⟩, hGcd⟩,
    hLand⟩, hLor⟩, hXor⟩, hShl⟩, hShr⟩ := h
  refine ⟨hPred, ?_⟩
  simp only [Rules.natBinOpNames, natDivModNames, List.cons_append, List.nil_append,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨hAdd, hSub, hMul, hPow, hBeq, hBle, hDiv, hMod, hGcd, hLand, hLor, hXor, hShl, hShr⟩

private theorem checkBoolCtorsTypedFinalFO_eq (ctx : FinalEnv .anon) :
    checkBoolCtorsTypedFinalFO ctx = checkBoolCtorsTypedFinal ctx := by
  unfold checkBoolCtorsTypedFinalFO checkBoolCtorsTypedFinal
  congr 1
  · cases finalFind? ctx.trie boolTrueName with
    | none => rfl
    | some ci => exact isConstNilFO_eq boolName ci.toConstantVal.type
  · cases finalFind? ctx.trie boolFalseName with
    | none => rfl
    | some ci => exact isConstNilFO_eq boolName ci.toConstantVal.type

private theorem checkIffPinnedFinalFO_eq (ctx : FinalEnv .anon) :
    checkIffPinnedFinalFO ctx = checkIffPinnedFinal ctx := by
  unfold checkIffPinnedFinalFO checkIffPinnedFinal
  congr 1
  · congr 1
    · cases finalFind? ctx.trie iffName with
      | none => rfl
      | some ci =>
        cases ci with
        | indInfo cvI _ => exact constantValMatchesPinFO_eq cvI iffA.toConstantVal
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ => rfl
    · cases finalFind? ctx.trie iffIntroName with
      | none => rfl
      | some ci =>
        cases ci with
        | ctorInfo cvIi _ _ => simp only [constantValMatchesPinFO_eq]
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ => rfl
  · cases finalFind? ctx.trie iffRecName with
    | none => rfl
    | some ci =>
      cases ci with
      | recInfo cvIr _ _ _ => simp only [constantValMatchesPinFO_eq]
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ => rfl

private theorem checkNonemptyPinnedFinalFO_eq (ctx : FinalEnv .anon) :
    checkNonemptyPinnedFinalFO ctx = checkNonemptyPinnedFinal ctx := by
  unfold checkNonemptyPinnedFinalFO checkNonemptyPinnedFinal
  congr 1
  · congr 1
    · cases finalFind? ctx.trie nonemptyName with
      | none => rfl
      | some ci =>
        cases ci with
        | indInfo cvN _ => exact constantValMatchesPinFO_eq cvN nonemptyA.toConstantVal
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ | projInfo _ => rfl
    · cases finalFind? ctx.trie nonemptyIntroName with
      | none => rfl
      | some ci =>
        cases ci with
        | ctorInfo cvNi _ _ => simp only [constantValMatchesPinFO_eq]
        | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ | projInfo _ => rfl
  · cases finalFind? ctx.trie nonemptyRecName with
    | none => rfl
    | some ci =>
      cases ci with
      | recInfo cvNr _ _ _ => simp only [constantValMatchesPinFO_eq]
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ => rfl

private theorem roleExactTySpec?_eq (r : Role) :
    (59 ≤ roleIdx r ∧ roleIdx r < 103) →
    roleExactTySpec? (roleIdx r) =
      match roleSpecLevels r, roleTypeExact r with
      | some lv, some T₀ => some (lv, T₀)
      | _, _ => none := by
  cases r <;> intro h <;> first | rfl | (exfalso; revert h; decide)

private theorem bindingRoleCheckRoles_idx_bounds (r : Role)
    (hr : r ∈ bindingRoleCheckRoles) :
    59 ≤ roleIdx r ∧ roleIdx r < 103 := by
  have hall : bindingRoleCheckRoles.all
      (fun ro => decide (59 ≤ roleIdx ro ∧ roleIdx ro < 103)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr)

private theorem checkBindingRoleExactTysLoopFO_mem {ctx : FinalEnv .anon} :
    ∀ (start n idx : Nat),
      checkBindingRoleExactTysLoopFO ctx start n = true →
      start ≤ idx → idx < start + n →
      checkRoleExactTyFinalFO ctx idx = true
  | _, 0, _, _, hlo, hhi => by omega
  | start, n + 1, idx, h, hlo, hhi => by
    unfold checkBindingRoleExactTysLoopFO at h
    cases hc : checkRoleExactTyFinalFO ctx start with
    | false => rw [hc] at h; exact nomatch h
    | true =>
      rw [hc] at h; dsimp only at h
      by_cases heq : idx = start
      · rw [heq]; exact hc
      · exact checkBindingRoleExactTysLoopFO_mem (Nat.succ start) n idx h (by omega) (by omega)

private theorem checkRoleExactTyFinal_of_FO {ctx : FinalEnv .anon} {r : Role}
    (hb : 59 ≤ roleIdx r ∧ roleIdx r < 103)
    (h : checkRoleExactTyFinalFO ctx (roleIdx r) = true) :
    checkRoleExactTyFinal ctx r = true := by
  unfold checkRoleExactTyFinalFO at h
  rw [roleOfIdx?_roleIdx r, roleExactTySpec?_eq r hb] at h
  dsimp only at h
  unfold checkRoleExactTyFinal
  cases hlv : roleSpecLevels r with
  | none => rw [hlv] at h; exact nomatch h
  | some lv =>
    cases hrt : roleTypeExact r with
    | none => rw [hlv, hrt] at h; exact nomatch h
    | some T₀ =>
      rw [hlv, hrt] at h
      dsimp only at h
      cases hf : finalFind? ctx.trie (.role r) with
      | none => rw [hf] at h; exact nomatch h
      | some ci =>
        rw [hf] at h
        dsimp only at h ⊢
        cases hg : (Nat.beq ci.toConstantVal.levelParams.length lv && constsResolveFinal ctx T₀) with
        | false => rw [hg] at h; exact nomatch h
        | true =>
          rw [hg] at h
          dsimp only at h
          simp only [↓reduceIte]
          have hpos :
              exprInstLevelParamsFO ci.toConstantVal.levelParams
                (levelParamsAsLevels (levelParamsRange ci.toConstantVal.levelParams.length))
                ci.toConstantVal.type =
              posOf ci.toConstantVal.levelParams ci.toConstantVal.type := by
            rw [exprInstLevelParamsFO_eq, levelParamsAsLevels_eq, levelParamsRange_eq]
            rfl
          rw [hpos] at h
          cases hde : isDefEqFinal claimKernelFuel ctx 0
              (posOf ci.toConstantVal.levelParams ci.toConstantVal.type) T₀ with
          | error _ => rw [hde] at h; exact nomatch h
          | ok b =>
            rw [hde] at h
            cases b with
            | false => exact nomatch h
            | true => rfl

/-- **Exact FO-to-MinFinal equivalence (`B2b-1` / `N2`):**
the strictly first-order `ClaimVerify.checkBindingRoleShapesFO` enforced by
`PureVerify.verifyBindingStore` implies `PrimEqnsBridge.checkBindingRoleShapesMinFinal`
unconditionally across `eqReflName`, all 15 `Nat` ops, `Bool` ctor types, `Iff`/`Nonempty`
pins, and all 44 equation/anchor `RoleExactTy` checks (`59..102`). -/
theorem checkBindingRoleShapesMinFinal_of_FO {ctx : FinalEnv .anon}
    (h : checkBindingRoleShapesFO ctx = true) :
    checkBindingRoleShapesMinFinal ctx = true := by
  unfold checkBindingRoleShapesFO at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hRefl, hNat⟩, hBool⟩, hIff⟩, hNonempty⟩, hLoop⟩ := h
  obtain ⟨hPred, hBin⟩ := checkAllNatOpsStoredOkFO_sound hNat
  have hRoles : bindingRoleCheckRoles.all (checkRoleExactTyFinal ctx) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    have hb := bindingRoleCheckRoles_idx_bounds r hr
    exact checkRoleExactTyFinal_of_FO hb
      (checkBindingRoleExactTysLoopFO_mem 59 44 (roleIdx r) hLoop hb.1 hb.2)
  unfold checkBindingRoleShapesMinFinal
  rw [← checkBoolCtorsTypedFinalFO_eq, ← checkIffPinnedFinalFO_eq, ← checkNonemptyPinnedFinalFO_eq]
  simp only [hRefl, hPred, hBin, hBool, hIff, hNonempty, hRoles, Bool.and_self]

/-- **Unconditional shipped `PureVerify.verifyBindingStore` semantic bridge (`M2` + `M3` + `B2b-1` + `B2b-2`):**
whenever `verifyBindingStore s validator payload = 1`, extracts:
* `validator = 3`, exact spec digest `specDigestWords`, and role-table address `pBind.addr`;
* authenticated, `checkWRoleTable`-valid `rt` with `allRolesBoundB rt = true` (all 108 roles
  `0..107` bound, hence `AllEqnsBound rt`);
* collected `st`, compiled `(ds, ev, preOk)`, and certified kernel output `(ctx, env)` with
  `FinalTrieInv`, `ctx.trie.WF`, `ctx.prim = PrimEnable.none`, `FinalEnvAgree env ctx`,
  bi-directional `finalFind? ctx.trie = env.find?`, `EnvWF`, `StoreClosed`,
  `RecCtorsResolved`, `NatOpGuardInv`, `EnvModelT V .verified env`;
* `checkRoleEquationsStrictFO`, `ctx.hasStr`, `checkBindingRoleShapesFO`,
  `checkRoleEquationsStrict`, `checkBindingRoleShapesMinFinal`, and `seedsStored`;
* **unconditionally**: `BindingRoleShapes env`, `PrimEqnEnv env`, `PrimEqnEnv env.eraseThmVals`,
  `∀ pe : PrimEnable, PrimEnableValid pe env`, AND
  `∀ pe : PrimEnable, PrimEnableValidND pe env`. -/
theorem verifyBindingStore_semantic_bridge (V : Type w) [SetTheory V]
    {s : Store} {validator : Nat} {payload : ByteList}
    (h : verifyBindingStore s validator payload = 1) :
    validator = 3 ∧
    ∃ (pSpec pBind : ParseAddrWords) (rt : WRoleTable) (st : LoadedEnv)
      (ds : List (Declaration .anon)) (ev : Evidences .anon) (preOk : Bool)
      (ctx : FinalEnv .anon) (env : Env .anon),
      parseAddrWords payload = pSpec ∧
      pSpec.ok = true ∧
      pSpec.addr = specDigestWords ∧
      parseAddrWords pSpec.rest = pBind ∧
      pBind.ok = true ∧
      pBind.rest = .nil ∧
      loadRoleTableStore s pBind.addr = some rt ∧
      allRolesBoundB rt = true ∧
      (∀ r : Role, ∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
      AllEqnsBound rt ∧
      collectStoreFuel s rt false false .empty .empty claimWalkFuel
        (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
          (mkWorkItems false (collectEvProofAddrs rt.evidence)))
        .empty default = some st ∧
      buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
      FinalTrieInv ctx.trie ∧
      ctx.trie.WF ∧
      ctx.prim = PrimEnable.none ∧
      FinalEnvAgree env ctx ∧
      (∀ k, finalFind? ctx.trie k = env.find? k) ∧
      EnvWF env ∧
      StoreClosed env ∧
      RecCtorsResolved env ∧
      NatOpGuardInv env ∧
      EnvModelT V .verified env ∧
      PrimEnableValid ctx.prim env ∧
      (checkRoleEquationsStrictFO ctx rt ev = true ∧
       ctx.hasStr = true ∧
       checkBindingRoleShapesFO ctx = true ∧
       checkRoleEquationsStrict ctx rt ev = true ∧
       checkBindingRoleShapesMinFinal ctx = true) ∧
      seedsStored rt blake3PureWords st ctx.trie (nonInertBindingAddrs rt.bound) = true ∧
      BindingRoleShapes env ∧
      PrimEqnEnv env ∧
      PrimEqnEnv env.eraseThmVals ∧
      (∀ pe : PrimEnable, PrimEnableValid pe env) ∧
      (∀ pe : PrimEnable, PrimEnableValidND pe env) := by
  unfold verifyBindingStore at h
  cases hval : Nat.beq validator 3 with
  | false => rw [hval] at h; exact nomatch h
  | true =>
    rw [hval] at h; dsimp only at h
    have hvalEq : validator = 3 := Nat.eq_of_beq_eq_true hval
    set pSpec := parseAddrWords payload with hpSpec
    cases hsp : pSpec.ok && digestWordsEq pSpec.addr specDigestWords with
    | false => rw [hsp] at h; exact nomatch h
    | true =>
      rw [hsp] at h; dsimp only at h
      obtain ⟨hSpecOk, hSpecEq⟩ := (Bool.and_eq_true _ _).mp hsp
      have hSpecAddr : pSpec.addr = specDigestWords := digestWordsEq_eq_true hSpecEq
      set pBind := parseAddrWords pSpec.rest with hpBind
      cases hbo : pBind.ok with
      | false => rw [hbo] at h; exact nomatch h
      | true =>
        rw [hbo] at h; dsimp only at h
        cases hbr : pBind.rest with
        | cons _ _ => rw [hbr] at h; exact nomatch h
        | nil =>
          rw [hbr] at h; dsimp only at h
          cases hrt : loadRoleTableStore s pBind.addr with
          | none => rw [hrt] at h; exact nomatch h
          | some rt =>
            rw [hrt] at h; dsimp only at h
            cases hallB : allRolesBoundB rt with
            | false => rw [hallB] at h; exact nomatch h
            | true =>
              rw [hallB] at h; dsimp only at h
              cases hcol : collectStoreFuel s rt false false .empty .empty claimWalkFuel
                  (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
                    (mkWorkItems false (collectEvProofAddrs rt.evidence)))
                  .empty default with
              | none => rw [hcol] at h; exact nomatch h
              | some st =>
                rw [hcol] at h; dsimp only at h
                cases hbd : buildDeclsFromLoaded rt blake3PureWords st with
                | none => rw [hbd] at h; exact nomatch h
                | some bd =>
                  obtain ⟨ds, ev, preOk⟩ := bd
                  rw [hbd] at h; dsimp only at h
                  cases hrun : runCertifiedKernelTrie preOk ev ds with
                  | none => rw [hrun] at h; exact nomatch h
                  | some res =>
                    obtain ⟨ctx, env⟩ := res
                    rw [hrun] at h; dsimp only at h
                    cases hchkFO : checkRoleEquationsStrictFO ctx rt ev with
                    | false => rw [hchkFO] at h; exact nomatch h
                    | true =>
                      rw [hchkFO] at h; dsimp only at h
                      cases hstr : ctx.hasStr with
                      | false => rw [hstr] at h; exact nomatch h
                      | true =>
                        rw [hstr] at h; dsimp only at h
                        cases hshFO : checkBindingRoleShapesFO ctx with
                        | false => rw [hshFO] at h; exact nomatch h
                        | true =>
                          rw [hshFO] at h; dsimp only at h
                          cases hseeds : seedsStored rt blake3PureWords st ctx.trie (nonInertBindingAddrs rt.bound) with
                          | false => rw [hseeds] at h; exact nomatch h
                          | true =>
                            obtain ⟨htinv, hfa, hfind, hwf, hsc, hrc, hnop, hm, hprim⟩ :=
                              runCertifiedKernelTrie_facts V hrun
                            obtain ⟨hwfT, hprimNone⟩ :=
                              runCertifiedKernelTrie_trieWF_and_prim V hrun
                            have hprimND : PrimEnableValidND ctx.prim env := by
                              rw [hprimNone]; exact PrimEnableValid.none env.eraseThmVals
                            have hallR := allRolesBoundB_all_roles hallB
                            have hall : AllEqnsBound rt := allEqnsBound_of_allRolesBoundB hallB
                            have hstrict : checkRoleEquationsStrict ctx rt ev = true :=
                              checkRoleEquationsStrict_of_FO hchkFO
                            have hmin : checkBindingRoleShapesMinFinal ctx = true :=
                              checkBindingRoleShapesMinFinal_of_FO hshFO
                            have heqA := eqStored_of_checkRoleEquationsStrict hm hfa hfind hall hstrict
                            have hbrS :=
                              bindingRoleShapes_of_checkMinFinal_with_eq hm hfa hfind hwf hrc hnop
                                hprim hstr heqA hmin
                            have hpe :=
                              primEqnEnv_of_checkRoleEquationsStrict_of_allEqnsBound hm hfa hfind
                                hwf hrc hnop hprim hstr hall hmin hstrict
                            have hpeE :=
                              primEqnEnv_eraseThmVals_of_checkRoleEquationsStrict_of_allEqnsBound
                                hm hfa hwfT hfind hwf hrc hnop hprim hprimND hstr hall hmin hstrict
                            exact ⟨hvalEq, pSpec, pBind, rt, st, ds, ev, preOk, ctx, env,
                              hpSpec.symm, hSpecOk, hSpecAddr, hpBind.symm, hbo, hbr, hrt, hallB,
                              hallR, hall, hcol, hbd, hrun, htinv, hwfT, hprimNone, hfa, hfind,
                              hwf, hsc, hrc, hnop, hm, hprim,
                              ⟨hchkFO, hstr, hshFO, hstrict, hmin⟩, hseeds,
                              hbrS, hpe, hpeE,
                              primEnableValid_of_primEqnEnv hpe,
                              primEnableValidND_of_primEqnEnv_erase hpeE⟩

/-! ## Section 9: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.intPrimEqns_of_checkRoleEquationsPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms intPrimEqns_of_checkRoleEquationsPure

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.strPrimEqns_of_checkRoleEquationsPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strPrimEqns_of_checkRoleEquationsPure

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_of_checkRoleEquationsPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_of_checkRoleEquationsPure

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_of_runCertifiedKernelTrie' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_of_runCertifiedKernelTrie

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_of_verifyBindingCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_of_verifyBindingCircuit

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEnableValid_of_primEqnEnv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEnableValid_of_primEqnEnv

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_lift_thmBlind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_lift_thmBlind

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEnableValidND_of_primEqnEnv_erase_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEnableValidND_of_primEqnEnv_erase_weaken

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEnableValid_of_primEqnEnv_erase_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEnableValid_of_primEqnEnv_erase_weaken

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.bindingRoleShapes_of_checkMinFinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bindingRoleShapes_of_checkMinFinal

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.checkOneRoleEqPureStrict_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkOneRoleEqPureStrict_sound

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.checkOneRoleEqPureStrict_soundND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkOneRoleEqPureStrict_soundND

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.checkBindingRoleShapesMinFinal_of_FO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkBindingRoleShapesMinFinal_of_FO

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_of_checkRoleEquationsStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_of_checkRoleEquationsStrict

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_of_runCertifiedKernelTrie_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_of_runCertifiedKernelTrie_checked

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEqnEnv_eraseThmVals_of_runCertifiedKernelTrie_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEqnEnv_eraseThmVals_of_runCertifiedKernelTrie_checked

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEnableValid_of_runCertifiedKernelTrie_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEnableValid_of_runCertifiedKernelTrie_checked

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.primEnableValidND_of_runCertifiedKernelTrie_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primEnableValidND_of_runCertifiedKernelTrie_checked

/-- info: 'IxCCAiur.IxVM.PrimEqnsBridge.verifyBindingStore_semantic_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBindingStore_semantic_bridge

end IxCCAiur.IxVM.PrimEqnsBridge
