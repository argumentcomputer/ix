import IxCCCorrect.GroundArrayExt
import IxCCGrounding.StrRoot
import IxCCGrounding.StrUtf8
import IxCCCorrect.StrView
import IxCCCorrect.ExtShape
import IxCC.Exe.CertTrapFree

/-!
# A `String` result over the array check (`IxCCCorrect.GroundStrRes`)

Soundness of the `String`-result gate `groundCheckAStrRes` (`IxCC.Ground.StrRes`): a `String`
result is read through its byte field (`IxCC.Grounding.rootSoundStr_bytes`), the array check
(`groundCheckArrL` and its companions, as `GroundedNatALExt`) supplying the root's relation. The
production gate is `trapFreeAStr` (`IxCC.Exe.CertTrapFree`): the `String`-result gate with its
reading on the claim's kernel, and the same gate with the trap-free decisions (`trapFreeOn`) on a
second kernel.

* `GroundedNatALStr`: the decided hypotheses; `GroundedNatALStr.sameCall`: on literals, field 0 of
  the root's kernel application and the kernel term of the result's byte field denote one set, and
  the application is `String.ofByteArray` of that term's denotation and `pt`
  (`IxCC.Grounding.rootSoundStr_call`, under `strUtf8StoredB`); `.same` is its first half.
* `GroundedNatALStr.noTrap`: with the trap-free decisions (`GroundedStrict`) on the same closure,
  the root on literals never traps; `trapFreeAStr_noTrap` gives it from the production gate.
* `groundCheckAStrRes_sound`, `groundCheckAStrRes_soundW`: the gate decides `GroundedNatALStr`.
* The object theorems, one per route the default pipeline takes with a plain-RC object:
  `checkGroundReplayAStr_object_sound` (`--no-opt` without a sidecar, `Compile.check`),
  `checkArtifactGroundedAStr_rc_object_sound` (`--no-opt` with a sidecar) and
  `checkArtifactGroundedAStr_rcOpt_object_sound` (the optimizer, the default). Each concludes,
  for a value the object returns, the byte-field reading of SrcEval's value, and that the source
  never traps on the input.
* `groundCheckAStrResR_ok`, `checkGroundReplayAStr_readOk`, `checkArtifactGroundedAStr_readOk`: the
  gates also decide `strReadOkB`, the reading of the result's observation.
* `strRes_readsT`: under `strResShapeB` on the shape certificate, SrcEval's value of root 0 has
  a byte field with a kernel reading at `ByteArray`. The `_direct` theorems
  (`checkGroundReplayAStr_direct`, `checkArtifactGroundedAStr_rc_direct`,
  `checkArtifactGroundedAStr_rcOpt_direct`) compose it with the object theorems: the reading
  exists and agrees with field 0 of the kernel application (`StrResRead`), and the returned
  observation itself reads back at `ByteArray` as such a term (`StrObsRead`,
  `strObsRead_of_parts`, through `IxCCCorrect.StrView`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Grounding

universe u w

theorem strResStoredPB_eq (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey) (str ofBA : CId) :
    strResStoredPB env sch κ str ofBA = strResStoredB env sch.toGrounding κ str ofBA := rfl

theorem strUtf8StoredPB_eq (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey) (ofBA : CId) :
    strUtf8StoredPB env sch κ ofBA = strUtf8StoredB env sch.toGrounding κ ofBA := rfl

theorem rootCheckStrResPB_eq (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) (ann : Src.Relevance.Ann) (root : CId) (args : List FoTyExtP) (str : CId) :
    rootCheckStrResPB p env sch κ Sl ann root args str =
      rootCheckStrResB p env sch.toGrounding κ Sl ann root (args.map FoTyExtP.toGrounding) str := by
  unfold rootCheckStrResPB rootCheckStrResB
  have hAll : args.all (extTypeStoredPB p env sch κ Sl) =
      (args.map FoTyExtP.toGrounding).all (extTypeStoredB p env sch.toGrounding κ Sl) := by
    rw [List.all_map]
    induction args with
    | nil => rfl
    | cons a as ih =>
      simp only [List.all_cons, Function.comp_apply, extTypeStoredPB_eq, ih]
  simp only [List.map_map, foTyExtP_kexpr_eq, hAll]
  rfl

/-- **The decided hypotheses of the byte-field reading of a `String` result over the array
check**, at `n` `Nat` arguments, on `selEnv` of the reading and the closure `Sl`. -/
structure GroundedNatALStr (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (Inst : List (CId × Levels))
    (aux : ArrayAuxKeys) (sch : ExtSchema) (root : CId) (n : Nat) (str ofBA : CId) : Prop where
  check : groundCheckArrL p (selEnv p env κ Sl) κ lpsOf ann Sl aux = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  arrOk : arrOkCtorPB p ann Inst = true
  root : RootFactsStrRes p (selEnv p env κ Sl) sch κ ann (· ∈ Sl) root (List.replicate n .nat) str
  strStored : StrResStored (selEnv p env κ Sl) sch κ str ofBA
  utf8 : StrUtf8Stored (selEnv p env κ Sl) sch κ ofBA
  baStored : ExtTypeStored p (selEnv p env κ Sl) sch κ (· ∈ Sl) .byteArray
  baCanon : ExtResCanon p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) .byteArray

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **Field 0 of the root on literals and the kernel term of the result's bytes denote one set,
and the call denotes `String.ofByteArray` of the bytes**: whenever SrcEval returns `v` on the
literals `ns`, `v`'s constructor form is `String.ofByteArray b …` and `eBA` is a result-side
reading of `b` at `ByteArray`, then in every model of the environment field 0 of the kernel
application of the root to the literals and `eBA` denote one set, and whatever that application
denotes is `String.ofByteArray` applied to a denotation of `eBA` and to `pt`. -/
theorem GroundedNatALStr.sameCall {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root str ofBA : CId} {ns : List Nat}
    (h : GroundedNatALStr p env κ lpsOf ann Sl Inst aux sch root ns.length str ofBA)
    (M : Model V env) {k : Nat} {v : Value} {ls : Levels} {ps : List Slot} {b : Value}
    {rest : List Value} {eBA : KExpr}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v)
    (hcf : p.ctorForm v = .con ofBA ls ps (b :: rest))
    (hO : FoValExtR p sch κ .byteArray b eBA)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    (∃ Y, Denotes M.cval env φ ρ
        (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))) Y ∧
      Denotes M.cval env φ ρ eBA Y) ∧
    ∀ Y, Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))
        Y →
      ∃ Xb, Denotes M.cval env φ ρ eBA Xb ∧ Y = app (app (M.cval (κ ofBA) φ) Xb) pt := by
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
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_natLibL dummyLimb h.check
  have hsans := sansKS_of_checkNatLibL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkNatLibL hbn))
      (caseRecK_of_checkNatLibL hbn)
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
  obtain ⟨entry, hproj, -, -⟩ := h.strStored.proj
  obtain ⟨entry, hproj, -, -⟩ := h.strStored.proj
  have hAllK := allPK_of_groundCheckArrL_ctor (M := M') h.check h.noCanon h.litDefs h.inst
    h.headRegime h.arrOk
  have hArgC : ∀ t ∈ List.replicate ns.length FoTyExt.nat,
      ExtArgCtorOk p (selEnv p env κ Sl) sch κ lpsOf (· ∈ Sl) (OkInCtor p ann Inst) t :=
    fun t ht => by rw [List.eq_of_mem_replicate ht]; trivial
  refine ⟨?_, fun Y hYc => ?_⟩
  · have hY := Denotes.proj_table (cval := M'.cval) (env := selEnv p env κ Sl) (φ := φ) (ρ := ρ)
      (T := κ str) (i := 0) hproj hApp'
    have hRes' := rootSoundStr_bytes (M := M') hLN.core hfaith hN h.root h.strStored h.baStored
      h.baCanon hAllK ⟨h.root.ok.1, .inl h.root.ok, hroot⟩ hArgC hA hPS hrun hcf hO φ ρ _ hY
    rw [hc, hden] at hY hRes'
    exact ⟨_, hY, hRes'⟩
  · have hYc' : Denotes M'.cval (selEnv p env κ Sl) φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) Y := by
      rw [hc, hden]; exact hYc
    obtain ⟨Xb, hXb, hYe⟩ := rootSoundStr_call (M := M') hLN.core hfaith hN h.root h.strStored
      h.utf8 h.baStored h.baCanon hAllK ⟨h.root.ok.1, .inl h.root.ok, hroot⟩ hArgC hA hPS hrun
      hcf hO φ ρ Y hYc'
    rw [hc, hden] at hXb
    rw [hc] at hYe
    exact ⟨Xb, hXb, hYe⟩

/-- **Field 0 of the root on literals and the kernel term of the result's bytes denote one set**
(the first half of `GroundedNatALStr.sameCall`). -/
theorem GroundedNatALStr.same {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root str ofBA : CId} {ns : List Nat}
    (h : GroundedNatALStr p env κ lpsOf ann Sl Inst aux sch root ns.length str ofBA)
    (M : Model V env) {k : Nat} {v : Value} {ls : Levels} {ps : List Slot} {b : Value}
    {rest : List Value} {eBA : KExpr}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v)
    (hcf : p.ctorForm v = .con ofBA ls ps (b :: rest))
    (hO : FoValExtR p sch κ .byteArray b eBA)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ Y, Denotes M.cval env φ ρ
        (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr)))) Y ∧
      Denotes M.cval env φ ρ eBA Y :=
  (h.sameCall M hrun hcf hO φ ρ).1

end Sem

/-- **Soundness of production `groundCheckAStrRes`**: acceptance establishes `GroundedNatALStr`
at root 0, whose key is the kernel's key of `target`, at the `String` constants `strResIds?`
reads and the schema of `String.ofByteArray`'s field 0. -/
theorem groundCheckAStrRes_sound {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    (h : groundCheckAStrRes k src ann n target = .ok ()) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)
        (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root str ofBA : CId) (baTy : Term),
      src.roots.head? = some (target, root) ∧
      strResIds? src root = some (str, ofBA, baTy) ∧
      extSchemaOf? src baTy = some sch ∧
      keyOf k.acc target = some (κ root) ∧
      GroundedNatALStr src k.acc.env κ lpsOf ann Sl Inst aux sch.toGrounding root n str ofBA := by
  unfold groundCheckAStrRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hids : strResIds? src root with
    | none => rw [hids] at h; cases h
    | some ids =>
      obtain ⟨str, ofBA, baTy⟩ := ids
      rw [hids] at h; dsimp only at h
      cases hsch : extSchemaOf? src baTy with
      | none => rw [hsch] at h; cases h
      | some sch =>
        rw [hsch] at h; dsimp only at h
        split at h
        · split at h
          next aux _ =>
            split at h
            next hok =>
              simp only [groundOkBALStr, Bool.and_eq_true, decide_eq_true_eq] at hok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hU⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hok
              subst h11
              rw [rootCheckStrResPB_eq] at h1
              have hargs : (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding =
                  List.replicate n FoTyExt.nat := by
                simp [List.map_replicate, FoTyExtP.toGrounding]
              rw [hargs] at h1
              rw [strResStoredPB_eq] at h2
              rw [strUtf8StoredPB_eq] at hU
              rw [extTypeStoredPB_eq] at h3
              exact ⟨sch, _, _, _, _, aux, root, str, ofBA, baTy, rfl, hids, hsch,
                by rw [keyOf_eq]; exact h12,
                ⟨h5, h6, h7, h8, h9, h10, rootFactsStrRes_of_check h1, strResStored_of_check h2,
                  strUtf8Stored_of_check hU, extTypeStored_of_check h3, extResCanon_of_check h4⟩⟩
            next => cases h
          next => cases h
        · cases h

/-- **`groundCheckAStrRes_sound` at its witnesses**: acceptance gives `GroundedNatALStr` at the
closure, key map, instances and array keys `groundCheckAStrRes` computes. -/
theorem groundCheckAStrRes_soundW {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    (h : groundCheckAStrRes k src ann n target = .ok ()) :
    ∃ (sch : ExtSchemaP) (aux : ArrayAuxKeys) (root str ofBA : CId) (baTy : Term),
      src.roots.head? = some (target, root) ∧
      strResIds? src root = some (str, ofBA, baTy) ∧
      extSchemaOf? src baTy = some sch ∧
      arrayAuxOfEnv? k.acc.env
        (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption) = some aux ∧
      GroundedNatALStr src k.acc.env (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd)) ann
        (slWithArraysP src (closureOfExt src root (ofBA :: resultSeeds src sch .byteArray)))
        (instWithArraysP src ((instWalk src [root] instFuel).getD [])) aux sch.toGrounding root n
        str ofBA := by
  unfold groundCheckAStrRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hids : strResIds? src root with
    | none => rw [hids] at h; cases h
    | some ids =>
      obtain ⟨str, ofBA, baTy⟩ := ids
      rw [hids] at h; dsimp only at h
      cases hsch : extSchemaOf? src baTy with
      | none => rw [hsch] at h; cases h
      | some sch =>
        rw [hsch] at h; dsimp only at h
        split at h
        · split at h
          next aux haux =>
            split at h
            next hok =>
              simp only [groundOkBALStr, Bool.and_eq_true, decide_eq_true_eq] at hok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hU⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, -⟩ := hok
              subst h11
              rw [rootCheckStrResPB_eq] at h1
              have hargs : (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding =
                  List.replicate n FoTyExt.nat := by
                simp [List.map_replicate, FoTyExtP.toGrounding]
              rw [hargs] at h1
              rw [strResStoredPB_eq] at h2
              rw [strUtf8StoredPB_eq] at hU
              rw [extTypeStoredPB_eq] at h3
              exact ⟨sch, aux, root, str, ofBA, baTy, rfl, hids, hsch, haux,
                ⟨h5, h6, h7, h8, h9, h10, rootFactsStrRes_of_check h1, strResStored_of_check h2,
                  strUtf8Stored_of_check hU, extTypeStored_of_check h3, extResCanon_of_check h4⟩⟩
            next => cases h
          next => cases h
        · cases h

section NoTrap

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **The root on literals never traps**, at any clock, under the decided hypotheses of the
`String`-result gate and the trap-free decisions on the same closure, in any model of the
environment. -/
theorem GroundedNatALStr.noTrap {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root str ofBA : CId} {ns : List Nat}
    (h : GroundedNatALStr p env κ lpsOf ann Sl Inst aux sch root ns.length str ofBA)
    (hS : GroundedStrict p env κ Sl aux) (M : Model V env) :
    ∀ k, IxCC.Src.run p k root (ns.map Value.lit) ≠ .trap :=
  noTrap_of_groundCheckArrL h.check h.noCanon h.litDefs h.inst h.headRegime h.arrOk h.root.mem
    h.root.ok h.root.stored hS M

end NoTrap

/-- **Soundness of `groundCheckAStrResT`**: `groundCheckAStrRes` accepts, and root 0, the target,
never traps on `Nat` literals of arity `n`, at any clock, in every set theory (the acceptance
carries the environment's model). -/
theorem groundCheckAStrResT_noTrap {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {ltKeys : List (CId × Ixon.Address)}
    (h : groundCheckAStrResT k src ann n target ltKeys = .ok ())
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundCheckAStrRes k src ann n target = .ok () ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = n →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundCheckAStrResT at h
  cases hA : groundCheckAStrRes k src ann n target with
  | error e => rw [hA] at h; cases h
  | ok u =>
    cases u
    rw [hA] at h; dsimp only at h
    obtain ⟨sch, aux, root, str, ofBA, baTy, hr, hids, hsch, haux, hG⟩ :=
      groundCheckAStrRes_soundW hA
    rw [hr] at h; dsimp only at h
    rw [hids] at h; dsimp only at h
    rw [hsch] at h; dsimp only at h
    have hS := trapFreeOn_sound h
    rw [haux, Option.getD_some] at hS
    refine ⟨rfl, root, hr, fun ns hns => ?_⟩
    obtain ⟨M⟩ := acceptedEnv_model V k.acc
    subst hns
    exact hG.noTrap hS M

/-- **The `String`-result hook never admits a trapping root**: when `trapFreeAStr` accepts, root 0
of `src`, the target, never traps on `Nat` literals of arity `n`, at any clock. Every hypothesis
is discharged on the second kernel alone, so nothing about the in-range record is assumed. -/
theorem trapFreeAStr_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Program} {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    (h : trapFreeAStr record thm inp src ann n target I T ty0 = .ok ())
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = n →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨k', hT⟩ := trapFreeAStr_T h
  exact (groundCheckAStrResT_noTrap hT V).2

/-- **The call is the `String` of its bytes**, in the model `M`: whatever the kernel application of
the root to the literals `ns` denotes is `String.ofByteArray` applied to a denotation of `eBA`
and to the proof point `pt`. -/
def StrCallIs {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} (M : Model V env)
    (κ : CId → KKey) (root ofBA : CId) (ns : List Nat) (eBA : KExpr) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) : Prop :=
  ∀ Y, Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))
      Y →
    ∃ Xb, Denotes M.cval env φ ρ eBA Xb ∧ Y = app (app (M.cval (κ ofBA) φ) Xb) pt

/-- What the reading concludes of a SrcEval value `sv` of root `root` on the literals `ns`: in
every model, whenever `sv`'s constructor form is `String.ofByteArray b …` and `eBA` reads `b` at
`ByteArray`, field 0 of the root's kernel application to the literals and `eBA` denote one set,
and the application is the `String` of `eBA`'s bytes (`StrCallIs`). -/
def StrResReads {V : Type w} [Ix.Kernel.SetTheory V] (env : KEnv) (src : Program)
    (sch : ExtSchemaP) (κ : CId → KKey) (root str ofBA : CId) (ns : List Nat) (sv : Value) :
    Prop :=
  ∀ (M : Model V env) {ls : Levels} {ps : List Slot} {b : Value} {rest : List Value}
    {eBA : KExpr},
    src.ctorForm sv = .con ofBA ls ps (b :: rest) →
    foValExtRPB src sch κ .byteArray b eBA = true →
    ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), (∃ Y,
      Denotes M.cval env φ ρ
        (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))) Y ∧
      Denotes M.cval env φ ρ eBA Y) ∧ StrCallIs M κ root ofBA ns eBA φ ρ

theorem GroundedNatALStr.reads {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}
    {src : Program} {κ : CId → KKey} {lpsOf : CId → List Nat} {ann : IxCC.Src.Relevance.Ann}
    {Sl : List CId} {Inst : List (CId × Levels)} {aux : ArrayAuxKeys} {sch : ExtSchemaP}
    {root str ofBA : CId} {ns : List Nat}
    (hG : GroundedNatALStr src env κ lpsOf ann Sl Inst aux sch.toGrounding root ns.length str ofBA)
    {k : Nat} {sv : Value} (hsv : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    StrResReads (V := V) env src sch κ root str ofBA ns sv := by
  intro M ls ps b rest eBA hcf hO φ ρ
  have hO' := foValExtR_of_RPB hO
  exact hG.sameCall M hsv hcf hO' φ ρ

/-- What `groundCheckAStrResR` decided: the `String`-result gate and the reading of the
result's observation. -/
theorem groundCheckAStrResR_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {I : Lam.Erase.Input}
    {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    (h : groundCheckAStrResR k src ann n target I T ty0 = .ok ()) :
    groundCheckAStrRes k src ann n target = .ok () ∧ strReadOkB I T src ty0 = true := by
  unfold groundCheckAStrResR at h
  cases hg : groundCheckAStrRes k src ann n target with
  | error e => rw [hg] at h; cases h
  | ok u =>
    rw [hg] at h
    dsimp only at h
    split at h
    · next hR => exact ⟨rfl, hR⟩
    · cases h


/-- **Root 0's `String` result has a byte-field reading**, trap-allowing judgment: under a
certificate `certOkT` accepts, if `strResShapeB` holds then a value SrcEval returns for root 0 on
`n` `Nat` inputs is `String.ofByteArray b …` with a source-side kernel reading of `b` at
`ByteArray`. -/
theorem strRes_readsT {src : Program} {sc : SrcShape.Cert} {n : Nat}
    (hc : SrcShape.certOkT src sc = true) (h : strResShapeB src sc n = true)
    {target : Ixon.Address} {root str ofBA : CId} {baTy : Term} {sch : ExtSchemaP}
    (hr : src.roots.head? = some (target, root))
    (hids : strResIds? src root = some (str, ofBA, baTy))
    (hsch : extSchemaOf? src baTy = some sch) (κ : CId → KKey)
    (ns : List Nat) (hns : ns.length = n) {k : Nat} {sv : Value}
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv) :
    ∃ (ls : Levels) (ps : List Slot) (b : Value) (rest : List Value) (eBA : KExpr),
      src.ctorForm sv = .con ofBA ls ps (b :: rest) ∧
      foValExtRPB src sch κ .byteArray b eBA = true := by
  unfold strResShapeB at h
  rw [hr] at h
  simp only [hids, hsch] at h
  obtain ⟨⟨c, ls, σ⟩, hmem, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨rfl, rfl⟩, hσ⟩, hres⟩ := he
  subst hns
  have hinst : sc.sig.inst c [] (IxCC.Shape.arrows (List.replicate ns.length .nat)
      (SrcShape.resAfter ns.length σ)) := by
    show (c, [], _) ∈ sc.insts
    rw [← hσ]
    exact hmem
  rcases SrcShape.run_okT (SrcShape.sigOkT_of_certT hc) ns hinst k with ht | ht | ⟨v, hv, hok⟩
  · rw [hrun] at ht; cases ht
  · rw [hrun] at ht; cases ht
  · rw [hrun] at hv
    cases hv
    generalize SrcShape.resAfter ns.length σ = τ at hres hok
    split at hres
    · rename_i d
      split at hres
      · rename_i E hE
        obtain ⟨c', ls, ps, fs, D, j, fl, hcf, hD, hcj, -, -, hfs⟩ := hok.data_inv_all
        have hD' : sc.datas[d]? = some D := hD
        rw [hE] at hD'
        cases hD'
        have hall := List.all_eq_true.1 hres (c', fl) (List.mem_of_getElem? hcj)
        simp only [Bool.and_eq_true, beq_iff_eq] at hall
        obtain ⟨rfl, hx⟩ := hall
        cases fl with
        | nil => simp at hx
        | cons x fl' =>
          obtain ⟨b, hb0, hb⟩ := hfs.get _ _ 0 x (by simp)
          cases fs with
          | nil => simp at hb0
          | cons b' rest =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb0
            subst hb0
            obtain ⟨eBA, hF⟩ := ExtShape.foValExtRPB_existsT (κ := κ) hx hb
            exact ⟨ls, ps, b', rest, eBA, hcf, hF⟩
      · simp at hres
    · simp at hres

/-- The byte-field reading of a `String` value `sv` and its agreement with the kernel: `sv` is
`String.ofByteArray b …`, `b` reads at `ByteArray` as `eBA`, and in every kernel model field 0 of
the kernel application of the root to the literals `ns` denotes what `eBA` denotes, and the
application itself is `String.ofByteArray` of a denotation of `eBA` (`StrCallIs`). -/
def StrResRead {V : Type w} [Ix.Kernel.SetTheory V] (env : KEnv) (src : Program)
    (sch : ExtSchemaP) (κ : CId → KKey) (root str ofBA : CId) (ns : List Nat) (sv : Value) :
    Prop :=
  ∃ (ls : Levels) (ps : List Slot) (b : Value) (rest : List Value) (eBA : KExpr),
    src.ctorForm sv = .con ofBA ls ps (b :: rest) ∧
    foValExtRPB src sch κ .byteArray b eBA = true ∧
    ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), (∃ Y,
      Denotes M.cval env φ ρ
        (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))) Y ∧
      Denotes M.cval env φ ρ eBA Y) ∧ StrCallIs M κ root ofBA ns eBA φ ρ

theorem strResRead_of_reads {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {sc : SrcShape.Cert} {sch : ExtSchemaP} {κ : CId → KKey} {target : Ixon.Address}
    {root str ofBA : CId} {baTy : Term} {ns : List Nat} {k : Nat} {sv : Value}
    (hc : SrcShape.certOkT src sc = true) (hw : strResShapeB src sc ns.length = true)
    (hr : src.roots.head? = some (target, root))
    (hids : strResIds? src root = some (str, ofBA, baTy))
    (hsch : extSchemaOf? src baTy = some sch)
    (hrun : IxCC.Src.run src k root (ns.map .lit) = .ok sv)
    (hR : StrResReads (V := V) env src sch κ root str ofBA ns sv) :
    StrResRead (V := V) env src sch κ root str ofBA ns sv := by
  obtain ⟨ls, ps, b, rest, eBA, hcf, hF⟩ := strRes_readsT hc hw hr hids hsch κ ns rfl hrun
  exact ⟨ls, ps, b, rest, eBA, hcf, hF, fun M φ ρ => hR M hcf hF φ ρ⟩

/-- **What a returned `String` observation reads as**: `w` is an observation `o` from which
`kreadExt` reads, at `ByteArray`, a kernel term `eBA`; in every kernel model field 0 of the kernel
application of the root to the literals `ns` denotes what `eBA` denotes, and the application itself
is `String.ofByteArray` of a denotation of `eBA` (`StrCallIs`). -/
def StrObsRead {V : Type w} [Ix.Kernel.SetTheory V] (env : KEnv) (I : Lam.Erase.Input)
    (T : List Lam.CtorInfo) (src : Program) (sch : ExtSchemaP) (κ : CId → KKey)
    (root str ofBA : CId) (ns : List Nat) (w : Option Sem.Obs) : Prop :=
  ∃ o eBA, w = some o ∧ kreadExt I T src sch κ .byteArray o = some eBA ∧
    ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), (∃ Y,
      Denotes M.cval env φ ρ
        (.proj (κ str) 0 (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))) Y ∧
      Denotes M.cval env φ ρ eBA Y) ∧ StrCallIs M κ root ofBA ns eBA φ ρ

/-- One returned value: under `strReadOkB`, the plain-RC view of SrcEval's `String` value `sv`
with its byte-field reading (`StrResRead`) is an observation that reads back as that reading. -/
theorem strObsRead_of_parts {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sch : ExtSchemaP} {κ : CId → KKey}
    {target : Ixon.Address} {root str ofBA : CId} {baTy : Term} {ns : List Nat}
    {sv : Value} {w : Option Sem.Obs}
    (hR : strReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) = true)
    (hroot : src.roots.head? = some (target, root))
    (hids : strResIds? src root = some (str, ofBA, baTy))
    (hsch : extSchemaOf? src baTy = some sch)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (hS : StrResRead (V := V) env src sch κ root str ofBA ns sv) :
    StrObsRead (V := V) env (Lam.Erase.Input.ofProgram src checked) T src sch κ root str ofBA ns
      w := by
  obtain ⟨ls, ps, b, rest, eBA, hcf, hF, hden⟩ := hS
  unfold strReadOkB at hR
  rw [hroot] at hR
  simp only [hids, hsch, Bool.and_eq_true] at hR
  obtain ⟨⟨hty, hpin⟩, hFacts⟩ := hR
  obtain ⟨⟨G, ty⟩, hty⟩ := Option.isSome_iff_exists.1 hty
  unfold Recheck.RcReplay.treeViewOf at hview
  rw [hty] at hview
  cases hE : (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) sv).bind
      Lam.Erase.Proof.obsV with
  | none => rw [hE] at hview; simp at hview
  | some o =>
    rw [hE] at hview
    cases hW : IxCC.Rt.Rc.Procs.Readback.treeView T G ty o with
    | none => simp [hW] at hview
    | some w' =>
      simp only [Option.bind_some, hW, Option.map_some, Option.some.injEq] at hview
      subst hview
      exact ⟨w', eBA, rfl, StrView.kreadStr_of_view hpin (StrView.strResIds?_ofBA hids) hFacts
        hcf hF hE hW, hden⟩

/-- info: 'IxCC.Correct.strResStoredPB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.strResStoredPB_eq

/-- info: 'IxCC.Correct.strUtf8StoredPB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.strUtf8StoredPB_eq

/-- info: 'IxCC.Correct.rootCheckStrResPB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.rootCheckStrResPB_eq

/-- info: 'IxCC.Correct.GroundedNatALStr.sameCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALStr.sameCall

/-- info: 'IxCC.Correct.GroundedNatALStr.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALStr.same

/-- info: 'IxCC.Correct.groundCheckAStrRes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAStrRes_sound

/-- info: 'IxCC.Correct.groundCheckAStrRes_soundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAStrRes_soundW

/-- info: 'IxCC.Correct.GroundedNatALStr.noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALStr.noTrap

/-- info: 'IxCC.Correct.groundCheckAStrResT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAStrResT_noTrap

/-- info: 'IxCC.Correct.trapFreeAStr_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.trapFreeAStr_noTrap

/-- info: 'IxCC.Correct.GroundedNatALStr.reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALStr.reads

/-- info: 'IxCC.Correct.groundCheckAStrResR_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAStrResR_ok

/-- info: 'IxCC.Correct.strRes_readsT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.strRes_readsT

/-- info: 'IxCC.Correct.strResRead_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.strResRead_of_reads

/-- info: 'IxCC.Correct.strObsRead_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.strObsRead_of_parts

end IxCC.Correct
