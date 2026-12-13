import IxCCGrounding.BigNatRoot
import IxCCCorrect.TrapTiers

/-!
# The grounding for programs with `Array` entries (`IxCCCorrect.GroundArray`, IxMP lane R, E1)

The grounded verifier's grounding (`groundOkB`, `Grounded`, `GroundOkR`) reads the word family's
check, whose word conjunct refuses every `.array` entry, so no program that uses an array is
grounded by it. The grounding library has the family that admits them: `groundCheckBigNat`
(`IxCCGrounding.BigNatRoot`: the word facts for word entries, `arrayB` for the array entries,
`limbB`, the `List` constructors), whose all-programs fundamental theorem is
`allPK_of_checkBigNat` (proved, without `ToNatModel`). This module states the grounding over that
family **beside** the existing one, which stays as it is (`groundOkB_sound` lists its conjuncts):

* `GroundedA`: the decided hypotheses (the family's check, no limb entry, the canonicity-free
  fact, the literal definitions, the instance set with the constructors F6a materializes
  (`arrOkB`), the per-spine typing, each on `selEnv`, and the root's facts); `GroundedA.same`, the
  root theorem at a canonical result in the form `Grounded.same` has (`rootCanon_coreWK` over
  `allPK_of_checkArr`, which is `allPK_of_checkBigNat` with the limb clause discharged by
  `NoLimb`, so `Prod.mk` need not be in the instance set).
* `arrayAuxOf?`: **the keys the array clause reads, found by an untrusted search.** The verifier's
  parameters cannot grow (`verifySound_sound` names them), so the decision finds them itself: the
  `Array` keys and the `List` operations' keys by their pinned addresses (`ArrayPins.fixed`) through
  the reading's own key table, `List.rec` and the fourteen `List` helper theorems (`list_id_eq` and
  the thirteen universe-0 equations, which `ix compile` adds with the array equations) by a search
  of the reading's environment for the stored shapes the array clause compares. Nothing trusts the
  search: whatever keys it returns are checked by `arrayB` (`arrayBasisB`, `listCanonB`,
  `listOpsStoredB`, `arrayStmtOkB`/`arrayMkOkB` per entry), and a wrong key makes the decision
  false. Limb entries (`.limb`) are not grounded here (their keys are not searched): `limbB` holds
  only when there is none.
* `groundOkBA` (the decision, with the root, target and result parts of `groundOkB`),
  `groundOkBA_sound`, `GroundOkRA` (`GroundOkR` with `GroundedA`) and `groundPredA` (the closure and
  instance witnesses extended by the constructors F6a materializes, untrusted, checked).
* `GroundOkS`: **what the Tier1 composition reads of a grounding** (root, key, parameters, the
  `same` property at every arity-length input, the result part), with `GroundOkR.toS` and
  `GroundOkRA.toS`, and the Tier1 lemmas over it: `tier1Clauses_of_outcomeS` (from
  `PlainExeOutcome`), `tier1Clauses_of_outcomeST` (from `PlainExeOutcomeT`, sources that may trap),
  `tier12_shippedTS`, `Rc.tier12_shippedTS` (`Tier1OnFile ∧ Tier2` on a shipped file from
  `GroundOkS`, canonical results and `NeverStuck`). Their proofs are `VerifySound`'s and
  `TrapTiers`' over the interface.

No existing definition or statement changes here.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Result)
open IxCC.Grounding
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert
open IxCC.Exe.Plain (PlainExeOutcomeT TrapReported SourceTraps SourceStuck)

universe u w

/-! ## The array family without limb entries -/

/-- `bigNatOkB`'s part for the constructors F6a materializes (`Array.mk`, `List.nil`, `List.cons`
at `[0]`), without `Prod.mk`, which only the limb entries (F6l) materialize. -/
def arrOkB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels)) : Bool :=
  optOkInB p ann Inst p.known.arrayMk [0] &&
  optOkInB p ann Inst p.known.listNil [0] &&
  optOkInB p ann Inst p.known.listCons [0]

theorem arrOk_of_check {p : Program} {ann : IxCC.Src.Relevance.Ann} {Inst : List (CId × Levels)}
    (h : arrOkB p ann Inst = true) :
    ∀ c, (p.known.arrayMk = some c ∨ p.known.listNil = some c ∨ p.known.listCons = some c) →
      OkIn p ann Inst c [0] := by
  unfold arrOkB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hArr, hNil⟩, hCons⟩ := h
  intro c hc
  rcases hc with h1 | h2 | h3
  · simp only [optOkInB, h1] at hArr; exact okIn_of_check hArr
  · simp only [optOkInB, h2] at hNil; exact okIn_of_check hNil
  · simp only [optOkInB, h3] at hCons; exact okIn_of_check hCons

/-- No limb entry (`.limb`, F6l) in the closure. -/
def noLimbB (p : Program) (Sl : List CId) : Bool :=
  Sl.all fun c =>
    match p.table.resolveOf c with
    | some (.limb ..) => false
    | _ => true

theorem noLimb_of_check {p : Program} {Sl : List CId} (h : noLimbB p Sl = true) :
    NoLimb p (· ∈ Sl) := by
  intro c op thm hc hr
  have h1 := List.all_eq_true.mp h c hc
  simp [hr] at h1

section AllPA

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {M : Model V env}

/-- **`AllP` for the array family without limb entries**: `allPK_of_checkBigNat` with the limb
clause discharged by `NoLimb` (`limbFires_of_noLimb`), so the instance set needs `OkIn` for the
constructors F6a materializes only (`arrOkB`, not `Prod.mk`). -/
theorem allPK_of_checkArr {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {arrAux : ArrayAuxKeys}
    {limbAux : LimbAuxKeys} {seeds : List CId} {Inst : List (CId × Levels)}
    (hchk : IxCC.Grounding.groundCheckBigNat p env κ lpsOf ann Sl arrAux limbAux = true)
    (hnc : noCanonAB p env κ Sl = true) (hld : litDefsB env = true)
    (hinst : instCheckB p env κ lpsOf seeds Inst = true)
    (hhr : headRegimeSB p env κ lpsOf ann Sl = true)
    (harr : arrOkB p ann Inst = true) (hnl : noLimbB p Sl = true) :
    ∀ k, AllP M p κ lpsOf (· ∈ Sl) (OkIn p ann Inst) k := by
  obtain ⟨_, hI, hU⟩ := instFacts_of_check hinst
  have hOkArr := arrOk_of_check harr
  have hLN := lawsNoCanon_of_model M (litDefs_of_check hld)
  have hG := groundFactsBigNat_of_check hchk
  have hC := caseFactsReadOkP_of_checkBigNat hchk
  have hPU := punitPropFacts_of_checkBigNat hchk
  have hNC := noCanonA_of_check hnc
  have hT := sitesOk_of_headRegime M.defn_value M.graded
    (headRegimeS_of_sansKS (sansKS_of_checkBigNat hchk) hhr)
  have hAF := arrayFacts_of_check (array_of_checkBigNat hchk)
  exact allPK (fundHypsK_of_instBigNat hLN.core (.inr hNC.recs) hG hT hI hU
    (fun c r hc hcls hr hk => by
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hc hcls hr hk
      exact caseFires_of_agreeWK hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hG.natBasis
        hc hr hst hpr (hNC.cases c r hc hr)
        (fun _ _ _ _ _ _ _ _ _ _ hd => caseLevelAgree_of_inst hU hr hsh hd))
    (fun c r w hc hcls hr hk => by
      obtain ⟨sh, hsh, hst, hpr⟩ := hC c r hc hcls hr (by rw [hk]; simp)
      obtain ⟨sh', hsh', hps⟩ := hPU c r w [] hc hr hk
      rw [hsh] at hsh'; cases hsh'
      exact caseSubFires_of_punit hLN.defn_value hLN.iota_rule hLN.cval_params hG.faith hc hr hk
        hst hpr (hNC.cases c r hc hr) hps)
    (wordFires_of_factsOnly hLN.core M.proj_law M.graded hG.natBasis hG.faith.words)
    (arrayFires_of_facts hLN.core hG.natBasis hAF
      (listCtors_of_check (listCtors_of_checkBigNat hchk)) hOkArr)
    (limbFires_of_noLimb (noLimb_of_check hnl))
    (strLitsB_sound (strLits_of_checkBigNat hchk) fun _ => hOkArr))

end AllPA

/-! ## The decided hypotheses over the array family -/

/-- **The decided hypotheses of the array family's root theorem** at a root, on `selEnv` of the
reading and the closure `Sl`: the family's check (`groundCheckBigNat`, with the array clause's keys
`aux` and the limb clause's `limbAux`), no limb entry, the canonicity-free fact, the literal
definitions, the instance set with the constructors F6a materializes (`arrOkB`), the per-spine
typing, and the root's facts. -/
structure GroundedA (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (Inst : List (CId × Levels))
    (aux : ArrayAuxKeys) (limbAux : LimbAuxKeys) (root : CId) (args : List FoTy) (res : FoTy) :
    Prop where
  check : IxCC.Grounding.groundCheckBigNat p (selEnv p env κ Sl) κ lpsOf ann Sl aux limbAux = true
  noLimb : noLimbB p Sl = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  arrOk : arrOkB p ann Inst = true
  root : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}
variable {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
  {aux : ArrayAuxKeys} {limbAux : LimbAuxKeys} {root : CId} {args : List FoTy} {res : FoTy}

/-- **The array family's root theorem at a canonical result**, for the reading. -/
theorem GroundedA.canon_sound (h : GroundedA p env κ lpsOf ann Sl Inst aux limbAux root args res)
    (M : Model V env) {k : Nat} {xs : List Value} {es : List KExpr} {v : Value}
    (hA : FoArgs p κ args xs es) (hrun : IxCC.Src.run p k root xs = .ok v)
    (hcan : CanonAt p res v) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V)
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X) :
    Denotes M.cval env φ ρ (canonTerm κ v) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLN := lawsNoCanon_of_model M' (litDefs_of_check h.litDefs)
  have hG := groundFactsBigNat_of_check h.check
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hres := rootCanon_coreWK (M := M') hLN.core hG h.root
    (allPK_of_checkArr (M := M') h.check h.noCanon h.litDefs h.inst h.headRegime h.arrOk h.noLimb)
    ⟨h.root.ok, hroot⟩ hA hrun hcan φ ρ X (by rw [hc, hden]; exact hX)
  rw [hc, hden] at hres
  exact hres

/-- **The root applied to literals denotes** (as `Grounded.app_denotes`). -/
theorem GroundedA.app_denotes {ns : List Nat}
    (h : GroundedA p env κ lpsOf ann Sl Inst aux limbAux root
      (List.replicate ns.length FoTy.nat) res)
    (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
      (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  have hG := groundFactsBigNat_of_check h.check
  have hF0 := natFacts M' hG.natBasis φ
  obtain ⟨ci, hfr, hlr, -⟩ := h.root.stored
  have hd : Denotes M'.cval (selEnv p env κ Sl) φ ρ
      (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))
      ((ns.map (litSet M' φ)).foldl app (M'.cval (κ root) φ)) :=
    (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl, denotesList_lits M' hF0 ρ ns, rfl⟩
  rw [hc, hden] at hd
  exact ⟨_, hd⟩

/-- **The root on literals and its canonical result denote the same set** (as `Grounded.same`). -/
theorem GroundedA.same {ns : List Nat}
    (h : GroundedA p env κ lpsOf ann Sl Inst aux limbAux root
      (List.replicate ns.length FoTy.nat) res)
    (M : Model V env) {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hcan : CanonAt p res v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X := by
  obtain ⟨X, hX⟩ := h.app_denotes M φ ρ
  exact ⟨X, hX, h.canon_sound M (foArgs_nats p κ ns) hrun hcan φ ρ X hX⟩

end Sem

/-! ## The keys: an untrusted search, checked by `arrayB` -/

/-- The level-monomorphic theorems of an environment (the candidates of the helper search). -/
def thm0Keys (env : KEnv) : List KKey :=
  env.consts.filterMap fun ci =>
    match ci with
    | .thmInfo cv _ => if cv.levelParams.isEmpty then some ci.name else none
    | _ => none

/-- The first candidate whose stored statement is `mk` (`thm0B`). Untrusted. -/
def findThm0 (env : KEnv) (cands : List KKey) (n : Nat) (mk : List BinderMeta → KExpr) :
    Option KKey :=
  cands.find? fun k => thm0B env k n mk

/-- **The `List` helpers' keys, searched** (untrusted): the thirteen theorem keys of
`ListOpsKeys` found by the statements `listOpsStoredB` compares (the builders below are copies of
its, so a theorem found here is one it accepts), given the five operations' keys. -/
def listOpsKeysOf? (env : KEnv) (kLength kConcat kDropLast kSet kGetD : KKey) :
    Option ListOpsKeys := do
  let cs := thm0Keys env
  let f := findThm0 env cs
  let thmLengthNil ← f 1 fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) natK
        (.app (.app (.const kLength [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (litE 0)) (bmAt ms 0)
  let thmLengthCons ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (eqE (.succ .zero) natK
        (.app (.app (.const kLength [.zero]) (.bvar 2))
          (listConsAppK .zero 2 (.bvar 1) (.bvar 0)))
        (.app (.const natSuccName [])
          (.app (.app (.const kLength [.zero]) (.bvar 2)) (.bvar 0))))
      (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmConcatNil ← f 2 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.app (.const kConcat [.zero]) (.bvar 1)) (listNilAppK .zero 1)) (.bvar 0))
        (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
      (bmAt ms 1)) (bmAt ms 0)
  let thmConcatCons ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.app (.const kConcat [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (.bvar 1))) (.bvar 0))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.app (.const kConcat [.zero]) (.bvar 3)) (.bvar 1)) (.bvar 0))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmDropLastNil ← f 1 fun ms =>
    .forallE (.sort (.succ .zero))
      (eqE (.succ .zero) (listAppK .zero 0)
        (.app (.app (.const kDropLast [.zero]) (.bvar 0)) (listNilAppK .zero 0))
        (listNilAppK .zero 0)) (bmAt ms 0)
  let thmDropLastSingle ← f 2 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0)
      (eqE (.succ .zero) (listAppK .zero 1)
        (.app (.app (.const kDropLast [.zero]) (.bvar 1))
          (listConsAppK .zero 1 (.bvar 0) (listNilAppK .zero 1)))
        (listNilAppK .zero 1)) (bmAt ms 1)) (bmAt ms 0)
  let thmDropLastCons2 ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (.bvar 1)
      (.forallE (listAppK .zero 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (.app (.app (.const kDropLast [.zero]) (.bvar 3))
            (listConsAppK .zero 3 (.bvar 2) (listConsAppK .zero 3 (.bvar 1) (.bvar 0))))
          (listConsAppK .zero 3 (.bvar 2)
            (.app (.app (.const kDropLast [.zero]) (.bvar 3))
              (listConsAppK .zero 3 (.bvar 1) (.bvar 0)))))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetNil ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (listAppK .zero 2)
        (Expr.mkAppN (.const kSet [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (listNilAppK .zero 2)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetZero ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (listAppK .zero 3)
          (Expr.mkAppN (.const kSet [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (listConsAppK .zero 3 (.bvar 0) (.bvar 1)))
        (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmSetSucc ← f 5 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (listAppK .zero 4)
          (Expr.mkAppN (.const kSet [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (listConsAppK .zero 4 (.bvar 3)
            (Expr.mkAppN (.const kSet [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0])))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDNil ← f 3 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE natK (.forallE (.bvar 1)
      (eqE (.succ .zero) (.bvar 2)
        (Expr.mkAppN (.const kGetD [.zero]) [.bvar 2, listNilAppK .zero 2, .bvar 1, .bvar 0])
        (.bvar 0)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDZero ← f 4 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE (.bvar 2)
        (eqE (.succ .zero) (.bvar 3)
          (Expr.mkAppN (.const kGetD [.zero])
            [.bvar 3, listConsAppK .zero 3 (.bvar 2) (.bvar 1), litE 0, .bvar 0])
          (.bvar 2)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  let thmGetDSucc ← f 5 fun ms =>
    .forallE (.sort (.succ .zero)) (.forallE (.bvar 0) (.forallE (listAppK .zero 1)
      (.forallE natK (.forallE (.bvar 3)
        (eqE (.succ .zero) (.bvar 4)
          (Expr.mkAppN (.const kGetD [.zero])
            [.bvar 4, listConsAppK .zero 4 (.bvar 3) (.bvar 2),
             .app (.const natSuccName []) (.bvar 1), .bvar 0])
          (Expr.mkAppN (.const kGetD [.zero]) [.bvar 4, .bvar 2, .bvar 1, .bvar 0]))
        (bmAt ms 4)) (bmAt ms 3)) (bmAt ms 2)) (bmAt ms 1)) (bmAt ms 0)
  pure { kLength, kConcat, kDropLast, kSet, kGetD, thmLengthNil, thmLengthCons, thmConcatNil,
         thmConcatCons, thmDropLastNil, thmDropLastSingle, thmDropLastCons2, thmSetNil,
         thmSetZero, thmSetSucc, thmGetDNil, thmGetDZero, thmGetDSucc }

/-- **The array clause's keys, found** (untrusted; `arrayB` checks them). The `Array` keys and
the `List` operations' keys are the reading's keys of their pinned addresses (`ArrayPins.fixed`);
`Array`'s level parameter is read off its stored declaration; `List.rec` is the first recursor
whose first rule is `List.nil`'s; `list_id_eq` the first level-monomorphic theorem `listCanonB`
accepts with it; the `List` helpers by `listOpsKeysOf?`. -/
def arrayAuxOf? (r : EnvReading) : Option ArrayAuxKeys := do
  let pins := IxCC.Src.Table.ArrayPins.fixed
  let key := fun (n : Option Nat) => n.bind fun n => r.keyAt (IxCC.Src.Pinned.addrOfNat n)
  let array ← key pins.arrayType
  let arrayMk ← key pins.arrayMk
  let toList ← key pins.arrayToList
  let lvlParam ← (r.kenv.find? array).bind fun ci => ci.toConstantVal.levelParams.head?
  let kLength ← key pins.listLength
  let kConcat ← key pins.listConcat
  let kDropLast ← key pins.listDropLast
  let kSet ← key pins.listSet
  let kGetD ← key pins.listGetD
  let listRec ← (r.kenv.consts.find? fun ci =>
    match ci with
    | .recInfo _ 4 4 [r0, _] => r0.ctor == listNilName
    | _ => false).map (·.name)
  let listIdEq ← (thm0Keys r.kenv).find? fun k => listCanonB r.kenv { listRec, listIdEq := k }
  let lo ← listOpsKeysOf? r.kenv kLength kConcat kDropLast kSet kGetD
  pure { ak := { array, arrayMk, toList, lvlParam }, lc := { listRec, listIdEq }, lo }

/-- The limb clause's keys when the program has no limb entry: never read (`limbB` holds without
a `.limb` entry and fails with one, whatever the keys). -/
def limbAuxNone : LimbAuxKeys :=
  { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
            cond := natName },
    kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
    kLog2Thm := natName }

/-- **The instance set with the constructors F6a materializes** (`Array.mk`, `List.nil`,
`List.cons` at `[0]`, which `arrOkB` asks for), added to the caller's witness when absent: an
untrusted extension of an untrusted witness, checked by `instCheckB`. -/
def instWithArrays (src : Program) (Inst : List (CId × Levels)) : List (CId × Levels) :=
  let extra := ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).map
      (·, ([0] : Levels))
  Inst ++ extra.filter (!Inst.contains ·)

/-- **The closure with the constructors F6a materializes** (`Array.mk`, `List.nil`, `List.cons`,
which `arrayPinsOkB` asks to be in it; no run term need name them), added to the caller's witness
when absent: an untrusted extension of an untrusted witness, every check of which runs over the
extended closure. -/
def slWithArrays (src : Program) (Sl : List CId) : List CId :=
  Sl ++ ([src.known.arrayMk, src.known.listNil, src.known.listCons].filterMap id).filter
    (!Sl.contains ·)

/-! ## The decision and its soundness -/

/-- **The array family's grounding decision** at a root: `groundOkB`'s parts with the word
family's check replaced by the array family's (`groundCheckBigNat`), no limb entry (`noLimbB`), and
the constructors F6a materializes in the instance set (`arrOkB`). -/
def groundOkBA (src : Program) (ann : Src.Relevance.Ann) (I : Lam.Erase.Input) (view : View)
    (key : Ixon.Address → Option KKey) (target addr : Ixon.Address) (root : CId) (res : FoTy)
    (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (env' : KEnv)
    (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (limbAux : LimbAuxKeys) : Bool :=
  rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res &&
  IxCC.Grounding.groundCheckBigNat src env' κ lpsOf ann Sl aux limbAux &&
  noLimbB src Sl &&
  noCanonAB src env' κ Sl &&
  litDefsB env' &&
  instCheckB src env' κ lpsOf [root] Inst &&
  headRegimeSB src env' κ lpsOf ann Sl &&
  arrOkB src ann Inst &&
  decide (addr = target) &&
  decide (key target = some (κ root)) &&
  resultOkB src I view key κ res

theorem groundOkBA_sound {src : Program} {ann : Src.Relevance.Ann} {I : Lam.Erase.Input}
    {view : View} {key : Ixon.Address → Option KKey} {target addr : Ixon.Address} {root : CId}
    {res : FoTy} {κ : CId → KKey} {lpsOf : CId → List Nat} {Sl : List CId} {env' : KEnv}
    {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {limbAux : LimbAuxKeys}
    (h : groundOkBA src ann I view key target addr root res κ lpsOf Sl env' Inst aux limbAux =
      true) :
    rootCheck src env' κ Sl ann root (List.replicate (arityOf src root) FoTy.nat) res = true ∧
    IxCC.Grounding.groundCheckBigNat src env' κ lpsOf ann Sl aux limbAux = true ∧ noLimbB src Sl = true ∧
    noCanonAB src env' κ Sl = true ∧ litDefsB env' = true ∧
    instCheckB src env' κ lpsOf [root] Inst = true ∧
    headRegimeSB src env' κ lpsOf ann Sl = true ∧ arrOkB src ann Inst = true ∧
    addr = target ∧ key target = some (κ root) ∧ resultOkB src I view key κ res = true := by
  simp only [groundOkBA, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- **`GroundOkR` over the array family**: the reading's grounding facts at the claim's target,
with `GroundedA` in place of `Grounded`. -/
def GroundOkRA (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (limbAux : LimbAuxKeys) (root : CId)
      (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    GroundedA src r.kenv κ lpsOf ann Sl Inst aux limbAux root
      (List.replicate (arityOf src root) FoTy.nat) res ∧
    ResultOk src I view r.keyAt κ res abi.result

/-- **The array family's grounding and ABI check** over a reading (as `groundShapePred`, without
the Tier2 root shape, which the integration adds): the keys found by `arrayAuxOf?`, the decision
`groundOkBA` on the closure and instance witnesses extended by `slWithArrays` and
`instWithArrays`, and the claim's ABI. -/
def groundPredA (claim : Claim) (r : EnvReading) (κ : Src.NatMap KKey) (Sl : List CId)
    (Inst : List (CId × Levels)) (src : Program) (checked : Src.Relevance.Checked)
    (ann : Src.Relevance.Ann) (view : View) : Bool :=
  match src.roots.head? with
  | none => false
  | some (addr, root) =>
    match resTy src root with
    | none => false
    | some res =>
      match arrayAuxOf? r with
      | none => false
      | some aux =>
        let Sl' := slWithArrays src Sl
        let κFn := keyFnOfMap κ
        let tab := KTab.of r.kenv
        let lpsOf := lpsMapK tab κFn
        let env' := selEnv src r.kenv κFn Sl'
        let I := Lam.Erase.Input.ofProgram src checked
        budgetBK src tab κFn Sl' &&
        groundOkBA src ann I view r.keyAt claim.target addr root res κFn lpsOf Sl' env'
          (instWithArrays src Inst) aux limbAuxNone &&
        decide (abiOf src I view root res = claim.abi)

/-- **Soundness of `groundPredA`**: acceptance establishes `GroundOkRA`, and names the root and its
result type. -/
theorem groundPredA_sound {claim : Claim} {r : EnvReading} {κ : Src.NatMap KKey} {Sl : List CId}
    {Inst : List (CId × Levels)} {src : Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {view : View}
    (h : groundPredA claim r κ Sl Inst src checked ann view = true) :
    GroundOkRA r src (Lam.Erase.Input.ofProgram src checked) view claim.target claim.abi ∧
    ∃ (root : CId) (res : FoTy),
      src.roots.head? = some (claim.target, root) ∧ resTy src root = some res := by
  unfold groundPredA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h
      cases haux : arrayAuxOf? r with
      | none => rw [haux] at h; cases h
      | some aux =>
        rw [haux] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨-, hok⟩, habi⟩ := h
        obtain ⟨h1, h2, h2', h3, h4, h5, h6, h7, h8, h9, h10⟩ := groundOkBA_sound hok
        subst h8
        refine ⟨?_, root, res, rfl, hres⟩
        rw [← habi]
        exact ⟨keyFnOfMap κ, lpsMapK (KTab.of r.kenv) (keyFnOfMap κ), ann, slWithArrays src Sl,
          instWithArrays src Inst, aux,
          limbAuxNone, root, res, hr, hres, h9, rfl,
          ⟨h2, h2', h3, h4, h5, h6, h7, rootFacts_of_check h1⟩, resultOk_sound h10⟩

/-! ## What the Tier1 composition reads of a grounding -/

/-- **The grounding interface of the Tier1 composition**: the root at the claim's target, its key,
the parameters, the result part, and the root theorem at a canonical result at every input of the
root's arity (at universe `v`). `GroundOkR` and `GroundOkRA` both give it. -/
def GroundOkS.{v} (r : EnvReading) (src : Program) (I : Lam.Erase.Input) (view : View)
    (target : Ixon.Address) (abi : Abi) : Prop :=
  ∃ (κ : CId → KKey) (root : CId) (res : FoTy),
    src.roots.head? = some (target, root) ∧
    resTy src root = some res ∧
    r.keyAt target = some (κ root) ∧
    abi.params = List.replicate (arityOf src root) ArgTy.nat ∧
    (∀ ns : List Nat, arityOf src root = ns.length →
      ∀ (V : Type v) [Ix.Kernel.SetTheory V] (M : Model V r.kenv) {k : Nat} {val : Value},
        IxCC.Src.run src k root (ns.map Value.lit) = .ok val → CanonAt src res val →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
          Denotes M.cval r.kenv φ ρ
            (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
          Denotes M.cval r.kenv φ ρ (canonTerm κ val) X) ∧
    ResultOk src I view r.keyAt κ res abi.result

theorem GroundOkR.toS {r : EnvReading} {src : Program} {I : Lam.Erase.Input} {view : View}
    {target : Ixon.Address} {abi : Abi} (h : GroundOkR r src I view target abi) :
    GroundOkS.{u} r src I view target abi := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, hres, hkey, hparams, hG, hRes⟩ := h
  refine ⟨κ, root, res, hroot, hres, hkey, hparams, ?_, hRes⟩
  intro ns harity V _ M k val hrun hcan φ ρ
  rw [harity] at hG
  exact hG.same M hrun hcan φ ρ

theorem GroundOkRA.toS {r : EnvReading} {src : Program} {I : Lam.Erase.Input} {view : View}
    {target : Ixon.Address} {abi : Abi} (h : GroundOkRA r src I view target abi) :
    GroundOkS.{u} r src I view target abi := by
  obtain ⟨κ, lpsOf, ann, Sl, Inst, aux, limbAux, root, res, hroot, hres, hkey, hparams, hG,
    hRes⟩ := h
  refine ⟨κ, root, res, hroot, hres, hkey, hparams, ?_, hRes⟩
  intro ns harity V _ M k val hrun hcan φ ρ
  rw [harity] at hG
  exact hG.same M hrun hcan φ ρ

theorem GroundOkS.result_not_word {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {target : Ixon.Address} {abi : Abi} (h : GroundOkS.{u} r src I view target abi)
    (bits : Nat) (a : Ixon.Address) : abi.result ≠ ResTy.word bits a := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

theorem GroundOkS.result_not_data {r : EnvReading} {src : Program} {I : Lam.Erase.Input}
    {view : View} {target : Ixon.Address} {abi : Abi} (h : GroundOkS.{u} r src I view target abi)
    (ty : DataTy) : abi.result ≠ ResTy.data ty := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := h
  intro hw
  cases res with
  | nat =>
    have h1 : abi.result = ResTy.nat := hRes
    rw [h1] at hw; cases hw
  | enum D =>
    obtain ⟨addrs, h1, -⟩ := hRes
    rw [h1] at hw; cases hw

/-- `agrees_of_srcPlainEvalR` over the interface. -/
theorem agrees_of_srcPlainEvalS {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {ns : List Nat} (hlen : ns.length = claim.abi.arity)
    (hcanon : ReturnsCanon src ns) {o : Obs}
    (h : IxCC.Exe.Plain.srcPlainEval src checked view ns (some o)) :
    ∃ answer, o = abiObs claim.abi answer ∧ Agrees.{u} claim r ns answer := by
  obtain ⟨κ, root, res, hroot, hres, hkey, hparams, hS, hRes⟩ := hok
  obtain ⟨k, val, hrun, hview⟩ := h
  obtain ⟨v, hsrc, rfl⟩ := srcRun_ok hroot hrun
  have hview' : view 0 (obsOf (Lam.Erase.Input.ofProgram src checked) v) = some (some o) := hview
  obtain ⟨res', hres', hcan⟩ := hcanon _ root k v hroot hsrc
  rw [hres] at hres'
  cases hres'
  have harity : arityOf src root = ns.length := by
    rw [hlen]
    simp [Abi.arity, hparams]
  have hargT : argTerms claim.abi.params ns = ns.map fun n => (litE n : KExpr) := by
    rw [hparams, harity, argTerms_replicate]
  have hcan0 := hcan
  cases res with
  | nat =>
    obtain ⟨n, rfl⟩ := hcan
    have ho : o = .nat n := hnat n o (by rw [obsOf_lit] at hview'; exact hview')
    have hr : claim.abi.result = ResTy.nat := hRes
    refine ⟨.nat n, by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, litE n, hkey, by simp only [answerTerm, hr], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hS ns harity V M hsrc hcan0 φ ρ
  | enum D =>
    obtain ⟨c, ls, ps, s, lv, i, ty, rfl, hdc⟩ := hcan
    obtain ⟨addrs, hr, -, hall⟩ := hRes
    obtain ⟨hl, t, hvt, haddr, hk⟩ := hall c s lv i ty hdc
    have ho : o = .ctor t [] := by
      rw [obsOf_con hl, hvt] at hview'
      cases hview'
      rfl
    refine ⟨.node t [], by rw [ho]; rfl, ?_⟩
    unfold Agrees
    refine ⟨κ root, .const (κ c) [], hkey,
      by simp only [answerTerm, hr, haddr, Option.bind_some, hk, Option.map_some], ?_⟩
    rw [hargT]
    intro V _ M φ ρ
    exact hS ns harity V M hsrc hcan0 φ ρ

theorem answer_lt_of_agreesS {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r src I view claim.target claim.abi) {xs : List Nat} {t : Nat}
    {fs : List Answer} (hag : Agrees.{u} claim r xs (.node t fs)) {cs : List Ixon.Address}
    (hr : claim.abi.result = ResTy.enum cs) : t < 2 ^ 63 := by
  obtain ⟨κ, root, res, -, -, -, -, -, hRes⟩ := hok
  cases res with
  | nat =>
    have h1 : claim.abi.result = ResTy.nat := hRes
    rw [hr] at h1; cases h1
  | enum D =>
    obtain ⟨addrs, hr', hlt, -⟩ := hRes
    rw [hr] at hr'
    have hcs : addrs = cs := by cases hr'; rfl
    rw [hcs] at hlt
    obtain ⟨target, out, -, hterm, -⟩ := hag
    cases fs with
    | cons f fs => simp [answerTerm, hr] at hterm
    | nil =>
      simp only [answerTerm, hr] at hterm
      cases hget : cs[t]? with
      | none => rw [hget] at hterm; cases hterm
      | some a =>
        obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.mp hget
        omega

theorem render_eq_of_obsS {claim : Claim} {r : EnvReading} {src : Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r src I view claim.target claim.abi) {xs : List Nat} {answer : Answer}
    (hag : Agrees.{u} claim r xs answer) {result : ResultKind} {v : Nat}
    (hmatch : PlainCallMatches result (.ok (some (IxCC.Exe.Plain.resultObs result v))) (.value v))
    (hobs : IxCC.Exe.Plain.resultObs result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v ∧ (renderPlain result v).length < 2 ^ 63 := by
  have hag0 := hag
  obtain ⟨target, out, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        have hv : v < 2 ^ 63 := (show _ ∧ v < 2 ^ 63 from hmatch).2
        have hl := (natDecimal_length_le v hv).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr], by simp [renderPlain]; omega⟩
      | enum k => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      have hlt := answer_lt_of_agreesS hok hag0 hr
      cases result with
      | nat => simp [IxCC.Exe.Plain.resultObs, abiObs] at hobs
      | enum k =>
        simp only [IxCC.Exe.Plain.resultObs, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        have hl := (natDecimal_length_le v hlt).2
        exact ⟨by simp [Abi.render, Abi.resultKind, hr, renderPlain], by simp [renderPlain]; omega⟩

/-- `tier1Clauses_of_outcomeR` over the interface. -/
theorem tier1Clauses_of_outcomeS {claim : Claim} {r : EnvReading} {src : Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Plain.PlainExeOutcome (IxCC.Exe.Plain.srcPlainEval src checked view)
      (fun _ => False) arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  constructor
  · rcases stdout_of_outcome h with h0 | ⟨ns, v, ρ, hlen, hparse, hmatch, hsrc, rfl, hprint⟩
    · exact Or.inl h0
    · have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
      obtain ⟨answer, hobs, hag⟩ :=
        agrees_of_srcPlainEvalS hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
      refine Or.inr ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
      have hout : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
      rw [hout]
      obtain ⟨hre, hl⟩ := render_eq_of_obsS hok hag hmatch hobs
      rw [hre]
      exact stdout_printsResult hprint hl
  · intro hexit
    obtain ⟨ns, v, full, hlen, hparse, hmatch, hsrc, rfl, hw⟩ := exit_of_outcome h hexit
    have hns : ns.length = arity := (parseArgsList_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ :=
      agrees_of_srcPlainEvalS hok hnat (hns.trans harity.symm) (hcanon ns hns) hsrc
    refine ⟨ns, answer, abi_parse_of_parseArgsList (hlen.trans harity.symm) hparse, ?_, hag⟩
    have hout : stdout (started D ++ full) = stdout full := (written_append 1 (started D) full).trans rfl
    rw [hout]
    obtain ⟨hre, hl⟩ := render_eq_of_obsS hok hag hmatch hobs
    rw [hre]
    exact writeSeq_written_full hw hl

/-- `tier1Clauses_of_outcomeRT` over the interface (sources that may trap). -/
theorem tier1Clauses_of_outcomeST {claim : Claim} {r : EnvReading} {src : Src.Program}
    {checked : Src.Relevance.Checked} {view : Nat → Option Obs → Option (Option Obs)}
    (hok : GroundOkS.{u} r src (Lam.Erase.Input.ofProgram src checked) (view 0) claim.target
      claim.abi)
    (hnat : ViewNat (view 0)) {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {traps : List Nat → Prop} {result : ResultKind} {D : Nat} {args : List (List Nat)}
    {σ : List Sys}
    (h : PlainExeOutcomeT (IxCC.Exe.Plain.srcPlainEval src checked view) traps (fun _ => False)
      arity result D args σ) :
    (stdout σ = [] ∨
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ <+: claim.abi.render answer ∧ Agrees.{u} claim r xs answer) ∧
    (exitStatus σ = some 0 →
      ∃ xs answer, claim.abi.parse args = some xs ∧
        stdout σ = claim.abi.render answer ∧ Agrees.{u} claim r xs answer) := by
  rcases h with h | ⟨ρ, ns, rfl, -, -, -, hrep⟩
  · exact tier1Clauses_of_outcomeS hok hnat harity hcanon h
  · exact ⟨.inl (stdout_started_report hrep), fun hexit => absurd hexit (exitStatus_started_report hrep)⟩

/-- **`Tier1OnFile ∧ Tier2` for a shipped plain-RC executable whose source may trap, over the
grounding interface** (`Rc.tier12_shippedT` with `GroundOkS`). -/
theorem Rc.tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (rc.front.view 0) claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon rc.front.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck rc.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck rc.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, Rc.tier2_plain_shippedT h hto hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.Rc.plain_exe_trailer_soundT h hto hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := rc.front.view) hok (viewNat_treeViewOf _ _ 0) harity
    hcanon hout

/-- **`Tier1OnFile ∧ Tier2` for a shipped immortal or zero-RC executable whose source may trap,
over the grounding interface.** -/
theorem tier12_shippedTS {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp', ce⟩)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    {claim : Claim} {r : EnvReading}
    (hok : GroundOkS.{u} r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      claim.target claim.abi)
    (harity : claim.abi.arity = inp'.arity)
    (hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns)) :
    Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  have hns : ∀ ns : List Nat, ns.length = inp'.arity → SourceStuck a.front.source ns → False :=
    fun ns hlen ⟨k, hk⟩ => hp ns hlen k hk
  refine ⟨?_, tier2_plain_shippedT h hb hp hchk claim⟩
  intro args hargs s₀ hload σ hσ
  have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
    unfold FileTrace at hσ; rwa [himg] at hσ
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  have hout := PlainExeOutcomeT.mono (fun ns hlen hgw => hns ns hlen hgw)
    (IxCC.Exe.Plain.plain_exe_trailer_soundT h hb hag hargs hcoreLoad hargCore heq hσ')
  exact tier1Clauses_of_outcomeST (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
    hcanon hout

end IxCC.Correct

/-! ## Axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.GroundedA.canon_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedA.canon_sound

/-- info: 'IxCC.Correct.GroundedA.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedA.same

/-- info: 'IxCC.Correct.groundOkBA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundOkBA_sound

/-- info: 'IxCC.Correct.groundPredA_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundPredA_sound

/-- info: 'IxCC.Correct.GroundOkR.toS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkR.toS

/-- info: 'IxCC.Correct.GroundOkRA.toS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundOkRA.toS

/-- info: 'IxCC.Correct.agrees_of_srcPlainEvalS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.agrees_of_srcPlainEvalS

/-- info: 'IxCC.Correct.tier1Clauses_of_outcomeST' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier1Clauses_of_outcomeST

/-- info: 'IxCC.Correct.Rc.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier12_shippedTS

/-- info: 'IxCC.Correct.tier12_shippedTS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.tier12_shippedTS

/-- info: 'IxCC.Correct.allPK_of_checkArr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.allPK_of_checkArr

/-- info: 'IxCC.Correct.arrOk_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.arrOk_of_check

/-- info: 'IxCC.Correct.noLimb_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.noLimb_of_check
