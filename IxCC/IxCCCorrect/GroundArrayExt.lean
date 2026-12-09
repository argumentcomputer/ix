import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundExtRes

/-!
# Extended results over the array check (`IxCCCorrect.GroundArrayExt`)

The Route M + F6a array check (`groundCheckArrL` and its companions, as in `GroundedNatAL`) at a
root of `Nat` parameters whose result is an extended first-order type (`FoTyExt`: words,
`ByteArray`, pairs, lists, …) rather than a `Nat` or an enumeration. With the result
canonicalization facts `ExtResCanon`, the root applied to literals denotes the kernel term of any
`FoValExt` reading of its SrcEval result.

* `GroundedNatALExt`: `GroundedNatAL` with `RootFactsExt` and `ExtResCanon` at the result.
* `GroundedNatALExt.same`: the root on literals and the result's kernel term denote the same set.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Grounding

universe w

/-- **The decided hypotheses of the Route M + F6a array root theorem at `Nat` arguments and an
extended result type**, on `selEnv` of the reading and the closure `Sl`. -/
structure GroundedNatALExt (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (Inst : List (CId × Levels))
    (aux : ArrayAuxKeys) (sch : ExtSchema) (root : CId) (n : Nat) (res : FoTyExt) : Prop where
  check : groundCheckArrL p (selEnv p env κ Sl) κ lpsOf ann Sl aux = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  arrOk : arrOkCtorPB p ann Inst = true
  root : RootFactsExt p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root (List.replicate n .nat) res
  resCanon : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) res

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **The root on literals and the kernel term of its extended result denote the same set**:
whenever SrcEval returns `v` on the literals `ns` and `eo` is a `FoValExt` reading of `v` at the
root's result type, the kernel application of the root to the literals and `eo` denote one set,
in every model of the environment. -/
theorem GroundedNatALExt.same {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root : CId} {res : FoTyExt} {ns : List Nat}
    (h : GroundedNatALExt p env κ lpsOf ann Sl Inst aux sch root ns.length res)
    (M : Model V env) {k : Nat} {v : Value} {eo : KExpr}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hO : FoValExt p sch κ res v eo)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
      Denotes M.cval env φ ρ eo X := by
  have hS := selRetype_selEnv p env κ Sl
  obtain ⟨M', hc⟩ := model_selRetype M hS
  have hden := denotes_selRetype hS M.cval φ
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check h.inst
  have hLD := litDefs_of_check h.litDefs
  have hLN := lawsNoCanon_of_model M' hLD
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb h.check
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hF0 := natFacts M' hN φ
  obtain ⟨ci, hfr, hlr, -⟩ := h.root.stored
  have hApp' : Denotes M'.cval (selEnv p env κ Sl) φ ρ
      (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))
      ((ns.map (litSet M' φ)).foldl app (M'.cval (κ root) φ)) :=
    (den_mkAppN _).mpr ⟨_, _, (den_const0 hfr hlr).mpr rfl, denotesList_lits M' hF0 ρ ns, rfl⟩
  have hA : FoArgsExt p sch κ (List.replicate ns.length FoTyExt.nat) (ns.map Value.lit)
      (ns.map fun n => (litE n : KExpr)) := by
    have := foArgsExt_of_foArgs (sch := sch) (foArgs_nats p κ ns)
    simpa [List.map_replicate, FoTy.toExt] using this
  have hPS : ExtArgsSlotsOk sch κ (List.replicate ns.length FoTyExt.nat) (ns.map Value.lit) := by
    have go : ∀ l : List Nat,
        ExtArgsSlotsOk sch κ (List.replicate l.length FoTyExt.nat) (l.map Value.lit) := by
      intro l
      induction l with
      | nil => trivial
      | cons _ _ ih => exact ⟨by simp [ExtValSlotsOk], ih⟩
    exact go ns
  have hRes' := rootSoundExt_coreFaith (M := M') hLN.core hfaith hN h.root
    (allPK_of_groundCheckArrL_ctor (M := M') h.check h.noCanon h.litDefs h.inst h.headRegime
      h.arrOk)
    ⟨h.root.ok.1, .inl h.root.ok, hroot⟩
    (fun t ht => by rw [List.eq_of_mem_replicate ht]; trivial) h.resCanon hA hPS hrun hO φ ρ _ hApp'
  rw [hc, hden] at hApp' hRes'
  exact ⟨_, hApp', hRes'⟩

end Sem

/-- **Soundness of production `groundCheckAExtRes`**: acceptance at result type `res` establishes
`GroundedNatALExt` at root 0, whose key is the kernel's key of `target`. -/
theorem groundCheckAExtRes_sound {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {res : FoTyExtP}
    (h : groundCheckAExtRes k src ann n target = .ok res) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)
        (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId),
      src.roots.head? = some (target, root) ∧
      keyOf k.acc target = some (κ root) ∧
      GroundedNatALExt src k.acc.env κ lpsOf ann Sl Inst aux sch.toGrounding root n
        res.toGrounding := by
  unfold groundCheckAExtRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    split at h
    next res0 sch _ _ =>
      split at h
      · split at h
        next aux _ =>
          split at h
          next hok =>
            simp only [Except.ok.injEq] at h
            subst h
            simp only [groundOkBALExt, Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hok
            subst h9
            rw [rootCheckExtPB_eq] at h1
            have hargs : (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding =
                List.replicate n FoTyExt.nat := by
              simp [List.map_replicate, FoTyExtP.toGrounding]
            rw [hargs] at h1
            refine ⟨sch, _, _, _, _, aux, root, rfl, by rw [keyOf_eq]; exact h10,
              ⟨h2, h3, h4, h5, h6, h7, rootFactsExt_of_check h1, extResCanon_of_check h8⟩⟩
          next => split at h <;> cases h
        next => cases h
      · cases h
    next => cases h
    next => cases h

/-- **A grounded data-result object on the array route** (plain RC, `--no-opt`): the
trap-allowing shape check `checkShapeRcT` and the array data-result grounding
`checkGroundReplayAExt` accepted root 0 at `n` parameters. On every covered input `ns` of arity
`n`, a value `w` the linked object returns is either the root's view of a value `sv` SrcEval
returns, where in every kernel model each kernel reading `eo` of `sv` at the grounded result type
denotes one set with the kernel application of the root to the literals `ns`; or SrcEval traps on
that input. The object is stuck at no clock. -/
theorem checkGroundReplayAExt_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert} (hs : Compile.checkShapeRcT a n = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address} {res : FoTyExtP}
    (hg : Compile.checkGroundReplayAExt inp (.plain c a art) n target = .ok res)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          (∃ k' sv, IxCC.Src.run a.front.src k' root (ns.map .lit) = .ok sv ∧
            a.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.front.src a.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {eo : KExpr},
              foValExtPB a.front.src sch κ res sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∨
          ∃ k', Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
            (0, ns) k' = .trap) ∧
        (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  unfold Compile.checkGroundReplayAExt at hg
  dsimp only at hg
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, hroot, hkey, hG⟩ :=
    groundCheckAExtRes_sound (mapError_eq_ok hg)
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hobj, hnst⟩ := Compile.checkShapeRcT_object_sound hrun hs D hD ns hns hi
  refine ⟨fun k w hw => ?_, hnst⟩
  rcases hobj k w hw with ⟨k', v, hv, hview⟩ | htrap
  · refine .inl ?_
    have hr0 : a.front.src.roots[0]? = some (target, root) := by
      cases hl : a.front.src.roots with
      | nil => rw [hl] at hroot; cases hroot
      | cons x xs => rw [hl] at hroot; simpa using hroot
    change Lam.Erase.Proof.srcRun ⟨a.front.src, a.front.checked⟩ (0, ns) k' = .ok v at hv
    unfold Lam.Erase.Proof.srcRun at hv
    rw [hr0] at hv
    dsimp only at hv
    cases hsv : IxCC.Src.run a.front.src k' root (ns.map .lit) with
    | ok sv =>
      rw [hsv] at hv
      cases hv
      refine ⟨k', sv, hsv, hview, fun M eo hO φ ρ => ?_⟩
      subst hns
      rw [foValExtPB_eq] at hO
      exact hG.same M hsv (foValExt_of_check hO) φ ρ
    | _ => rw [hsv] at hv; cases hv
  · exact .inr htrap

/-! ## Axiom pins -/

/-- info: 'IxCC.Correct.GroundedNatALExt.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALExt.same

/-- info: 'IxCC.Correct.groundCheckAExtRes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtRes_sound

/-- info: 'IxCC.Correct.checkGroundReplayAExt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayAExt_object_sound

end IxCC.Correct
