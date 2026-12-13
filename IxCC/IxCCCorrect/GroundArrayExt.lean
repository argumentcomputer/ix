import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundArrayLT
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
* `GroundedNatALExt.noTrap`: with the trap-free decisions (`GroundedStrict`) on the same closure,
  the root on literals never traps. `trapFreeAExt_noTrap` gives it from the production gate
  `trapFreeAExt`, so the data-result object theorems on the array route conclude without a trap
  case.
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
whenever SrcEval returns `v` on the literals `ns` and `eo` is a result-side `FoValExtR` reading of
`v` at the root's result type, the kernel application of the root to the literals and `eo` denote
one set, in every model of the environment. -/
theorem GroundedNatALExt.same {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root : CId} {res : FoTyExt} {ns : List Nat}
    (h : GroundedNatALExt p env κ lpsOf ann Sl Inst aux sch root ns.length res)
    (M : Model V env) {k : Nat} {v : Value} {eo : KExpr}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hO : FoValExtR p sch κ res v eo)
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

/-- **A root of `Nat` parameters on literals never traps**, at any clock, under the Route M array
check with the trap-free decisions (`GroundedStrict`) on its closure, whatever the codomain `R`
of the root's stored type, in any model of the environment. -/
theorem noTrap_of_groundCheckArrL {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root : CId} {R : KExpr} {ns : List Nat}
    (hcheck : groundCheckArrL p (selEnv p env κ Sl) κ lpsOf ann Sl aux = true)
    (hnoCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true)
    (hlitDefs : litDefsB (selEnv p env κ Sl) = true)
    (hinst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true)
    (hheadRegime : headRegimeSBL p (selEnv p env κ Sl) κ lpsOf ann Sl = true)
    (harrOk : arrOkCtorPB p ann Inst = true) (hmem : root ∈ Sl) (hok : Ok p ann root [])
    (hstored : ∃ ci : ConstantInfo .anon, (selEnv p env κ Sl).find? (κ root) = some ci ∧
      ci.toConstantVal.levelParams = [] ∧
      ci.toConstantVal.type =
        piTele ((List.replicate ns.length FoTyExt.nat).map
          fun t => (t.kexpr sch κ, { pw := PropWhen.never })) R)
    (hS : GroundedStrict p env κ Sl aux) (M : Model V env) :
    ∀ k, IxCC.Src.run p k root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨M', -⟩ := model_selRetype M (selRetype_selEnv p env κ Sl)
  obtain ⟨hseeds, -, -⟩ := instFacts_of_check hinst
  have hLN := lawsNoCanon_of_model M' (litDefs_of_check hlitDefs)
  let dummyLimb : LimbAuxKeys :=
    { lk := { prodTy := natName, prodMk := natName, natLog2 := natName, boolToNat := natName,
              cond := natName },
      kB2N_F := natName, kB2N_T := natName, kCond_T := natName, kCond_F := natName,
      kLog2Thm := natName }
  obtain ⟨hbn, -⟩ := groundCheckArrL_implies_bigNatL dummyLimb hcheck
  have hsans := sansKS_of_checkBigNatL hbn
  obtain ⟨hfaith, hN, -, -⟩ :=
    coreFacts_of_sansKS hsans (wordFactsOnly_of_check (wordOnly_of_checkBigNatL hbn))
      (caseRecK_of_checkBigNatL hbn)
  have H := fundHypsKS_of_groundCheckArrL_ctor (M := M') (strict := true) hcheck hnoCanon
    hlitDefs hinst hheadRegime harrOk (fun _ => hS.lets)
  have hO := trapOrigins_of_checkArrL (M := M') (Ok := OkInCtor p ann Inst) hLN.core hcheck
    hS.arrayLt hS.emptyRecs hS.emptyCases
  have hroot : (root, ([] : Levels)) ∈ Inst := hseeds root (List.mem_singleton_self _)
  have hOkR : OkInCtor p ann Inst root [] := ⟨hok.1, .inl hok, hroot⟩
  let φ : LevelParam → Nat := fun _ => 0
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨ci, hfr, hlr, htr⟩ := hstored
  obtain ⟨ci2, hf2, hlps⟩ := hfaith.stored root hmem
  rw [hfr] at hf2
  cases hf2
  have hlv : LvAt φ (lpsOf root) [] := by rw [← hlps, hlr]; intro i q h; simp at h
  have hF0 := natFacts M' hN φ
  have htr' : ci.toConstantVal.type =
      piTele ((List.replicate ns.length FoTy.nat).map
        fun t => (t.kexpr κ, { pw := PropWhen.never })) R := by
    rw [htr, List.map_replicate, List.map_replicate]
    rfl
  have hchain : AppChain (M'.cval (κ root) φ) (ns.map (litSet M' φ)) := by
    obtain ⟨TT, hTT, hmem'⟩ := mem_key M' hfr φ ρ
    rw [htr'] at hTT
    exact appChain_of_fits _ _ hTT hmem' (fits_nats M' hF0 κ _ ns ρ) (by simp)
      (fun b hb => by
        simp only [List.mem_map] at hb
        obtain ⟨_, _, rfl⟩ := hb
        simp [regime])
  intro k
  unfold IxCC.Src.run
  cases hec : IxCC.Src.evalConst p k [] root with
  | ok f =>
    have hrelf := (allPK H k).evalConst [] root f φ hec hmem hOkR hlv
    exact (noTrapK H hO k).applyAll f _ _ _ hrelf (relSlots_lits hN φ ns) hchain
  | trap => exact absurd hec (noTrap_const H hO hmem hOkR hlv k)
  | timeout => simp
  | resource _ => simp
  | stuck => simp

/-- **The root on literals never traps**, at any clock, under the Route M array check at an
extended result type and the trap-free decisions on the same closure, in any model of the
environment. -/
theorem GroundedNatALExt.noTrap {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)}
    {aux : ArrayAuxKeys} {sch : ExtSchema} {root : CId} {res : FoTyExt} {ns : List Nat}
    (h : GroundedNatALExt p env κ lpsOf ann Sl Inst aux sch root ns.length res)
    (hS : GroundedStrict p env κ Sl aux) (M : Model V env) :
    ∀ k, IxCC.Src.run p k root (ns.map Value.lit) ≠ .trap :=
  noTrap_of_groundCheckArrL h.check h.noCanon h.litDefs h.inst h.headRegime h.arrOk h.root.mem
    h.root.ok h.root.stored hS M

end Sem

/-- **Soundness of production `groundCheckAExtRes`**: acceptance at result type `res` establishes
`GroundedNatALExt` at root 0, whose key is the kernel's key of `target`. -/
theorem groundCheckAExtRes_sound {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {res : FoTyExtP}
    (h : groundCheckAExtRes k src ann n target = .ok res) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)
        (Inst : List (CId × Levels)) (aux : ArrayAuxKeys) (root : CId),
      src.roots.head? = some (target, root) ∧
      extSchemaOf? src (resTermOf src root) = some sch ∧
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
    next res0 sch _ hsch =>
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
            refine ⟨sch, _, _, _, _, aux, root, rfl, hsch, by rw [keyOf_eq]; exact h10,
              ⟨h2, h3, h4, h5, h6, h7, rootFactsExt_of_check h1, extResCanon_of_check h8⟩⟩
          next => split at h <;> cases h
        next => cases h
      · cases h
    next => cases h
    next => cases h

/-- **`groundCheckAExtRes_sound` at its witnesses**: acceptance gives `GroundedNatALExt` at the
closure, key map, instances and array keys `groundCheckAExtRes` computes. -/
theorem groundCheckAExtRes_soundW {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {res : FoTyExtP}
    (h : groundCheckAExtRes k src ann n target = .ok res) :
    ∃ (sch : ExtSchemaP) (aux : ArrayAuxKeys) (root : CId),
      src.roots.head? = some (target, root) ∧
      extSchemaOf? src (resTermOf src root) = some sch ∧
      arrayAuxOfEnv? k.acc.env
        (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption) = some aux ∧
      GroundedNatALExt src k.acc.env (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd)) ann
        (slWithArraysP src (closureOfExt src root (resultSeeds src sch res)))
        (instWithArraysP src ((instWalk src [root] instFuel).getD [])) aux sch.toGrounding root n
        res.toGrounding := by
  unfold groundCheckAExtRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    split at h
    next res0 sch _ hsch =>
      split at h
      · split at h
        next aux haux =>
          split at h
          next hok =>
            simp only [Except.ok.injEq] at h
            subst h
            simp only [groundOkBALExt, Bool.and_eq_true, decide_eq_true_eq] at hok
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, -⟩ := hok
            subst h9
            rw [rootCheckExtPB_eq] at h1
            have hargs : (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding =
                List.replicate n FoTyExt.nat := by
              simp [List.map_replicate, FoTyExtP.toGrounding]
            rw [hargs] at h1
            exact ⟨sch, aux, root, rfl, hsch, haux,
              ⟨h2, h3, h4, h5, h6, h7, rootFactsExt_of_check h1, extResCanon_of_check h8⟩⟩
          next => split at h <;> cases h
        next => cases h
      · cases h
    next => cases h
    next => cases h

/-- **Soundness of `groundCheckAExtResT`**: `groundCheckAExtRes` accepts with the same result
type, and root 0, the target, never traps on `Nat` literals of arity `n`, at any clock, in every
set theory (the acceptance carries the environment's model). -/
theorem groundCheckAExtResT_noTrap {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {ltKeys : List (CId × Ixon.Address)} {res : FoTyExtP}
    (h : groundCheckAExtResT k src ann n target ltKeys = .ok res)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundCheckAExtRes k src ann n target = .ok res ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = n →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundCheckAExtResT at h
  cases hA : groundCheckAExtRes k src ann n target with
  | error e => rw [hA] at h; cases h
  | ok res' =>
    rw [hA] at h; dsimp only at h
    obtain ⟨sch, aux, root, hr, hsch, haux, hG⟩ := groundCheckAExtRes_soundW hA
    rw [hr] at h; dsimp only at h
    rw [hsch] at h; dsimp only at h
    split at h
    · rename_i hgate
      cases h
      have hS := trapFreeOn_sound hgate
      rw [haux, Option.getD_some] at hS
      refine ⟨rfl, root, hr, fun ns hns => ?_⟩
      obtain ⟨M⟩ := acceptedEnv_model V k.acc
      subst hns
      exact hG.noTrap hS M
    · cases h

/-- **The array data-result hook never admits a trapping root**: when `trapFreeAExt` accepts,
root 0 of `src`, the target, never traps on `Nat` literals of arity `n`, at any clock. Every
hypothesis is discharged on the second kernel alone, so nothing about the in-range record is
assumed. -/
theorem trapFreeAExt_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Program} {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    {res : FoTyExtP} (h : trapFreeAExt record thm inp src ann n target I T ty0 = .ok res)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = n →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold trapFreeAExt at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    change groundCheckAExtResRTB inp.kernel k' src ann n target I T ty0 thm = .ok res at h
    unfold groundCheckAExtResRTB at h
    cases hR : groundCheckAExtResR inp.kernel src ann n target I T ty0 with
    | error e => rw [hR] at h; cases h
    | ok res' =>
      rw [hR] at h
      dsimp only at h
      cases hT : groundCheckAExtResT k' src ann n target (ltKeysOf src thm) with
      | error e => rw [hT] at h; cases h
      | ok _ => exact (groundCheckAExtResT_noTrap hT V).2

/-- A run of a checked program at root 0 that traps is a trap of SrcEval at the root. -/
theorem srcRun_trap_of_run {s : Lam.Erase.Proof.CheckedProgram} {ns : List Nat} {k : Nat}
    {addr : Ixon.Address} {root : CId} (hr : s.p.roots.head? = some (addr, root))
    (h : Sem.Lang.run s (0, ns) k = .trap) :
    IxCC.Src.run s.p k root (ns.map Value.lit) = .trap := by
  have h0 : s.p.roots[0]? = some (addr, root) := by
    rw [← List.head?_eq_getElem?]; exact hr
  change Lam.Erase.Proof.srcRun s (0, ns) k = .trap at h
  unfold Lam.Erase.Proof.srcRun at h
  rw [h0] at h
  dsimp only at h
  cases hs : IxCC.Src.run s.p k root (ns.map Value.lit) with
  | trap => rfl
  | _ => rw [hs] at h; cases h

/-- What `Exe.Cert.checkArtifactGroundedAExt` accepts never traps: root 0 of the artifact's
source, the target, on `Nat` literals of arity `n`, at any clock. -/
theorem checkArtifactGroundedAExt_noTrap {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : X86.Exe.Cert.ExeKind} {n : Nat} {rcert : Recheck.RouteCert}
    {a : Recheck.Artifact} {res : FoTyExtP}
    (h : Exe.Cert.checkArtifactGroundedAExt inp policy target kind n rcert a = .ok res)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, a.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = n →
        ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold Exe.Cert.checkArtifactGroundedAExt at h
  by_cases hp : (policy == .plainRc && kind == .plain) = true
  · cases hr : Exe.Cert.relevanceOfRouteCert policy rcert with
    | error e =>
      simp [hp, hr, bind, Except.bind] at h
    | ok ann =>
      simp only [hp, hr, ↓reduceIte, bind, Except.bind] at h
      exact trapFreeAExt_noTrap (mapError_eq_ok h) V
  · simp [hp, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h

/-- **A grounded data-result object on the array route** (plain RC, `--no-opt`): the
trap-allowing shape check `checkShapeRcT` and the array data-result grounding
`checkGroundReplayAExt` accepted root 0 at `n` parameters. On every covered input `ns` of arity
`n`, a value `w` the linked object returns is the root's view of a value `sv` SrcEval returns,
where in every kernel model each kernel reading `eo` of `sv` at the grounded result type denotes
one set with the kernel application of the root to the literals `ns`. The object is stuck at no
clock, and the source never traps on that input (`trapFreeAExt_noTrap`). -/
theorem checkGroundReplayAExt_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert} (hs : Compile.checkShapeRcT a n = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address} {res : FoTyExtP}
    (hg : Compile.checkGroundReplayAExt inp (.plain c a art) n target = .ok res)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      extSchemaOf? a.front.src (resTermOf a.front.src root) = some sch ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run a.front.src k' root (ns.map .lit) = .ok sv ∧
            a.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.front.src a.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {eo : KExpr},
              foValExtRPB a.front.src sch κ res sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) ∧
        (∀ fuel, IxCC.Src.run a.front.src fuel root (ns.map .lit) ≠ .trap) := by
  unfold Compile.checkGroundReplayAExt at hg
  dsimp only at hg
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, hroot, hsch, hkey, hG⟩ :=
    groundCheckAExtRes_sound (groundCheckAExtResR_ok (trapFreeAExt_R (mapError_eq_ok hg))).1
  obtain ⟨root', hroot', hNT⟩ := trapFreeAExt_noTrap (mapError_eq_ok hg) V
  rw [hroot] at hroot'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hroot'
  subst hroot'
  refine ⟨sch, κ, root, hroot, hsch, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hobj, hnst⟩ := Compile.checkShapeRcT_object_sound hrun hs D hD ns hns hi
  refine ⟨fun k w hw => ?_, hnst, hNT ns hns⟩
  rcases hobj k w hw with ⟨k', v, hv, hview⟩ | ⟨k', htrap⟩
  · have hr0 : a.front.src.roots[0]? = some (target, root) := by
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
      have hO := foValExtR_of_RPB hO
      exact hG.same M hsv hO φ ρ
    | _ => rw [hsv] at hv; cases hv
  · exact absurd (srcRun_trap_of_run hroot htrap) (hNT ns hns k')

/-- What `Exe.Cert.checkArtifactGroundedAExt` decided: a plain-RC object, and the array
data-result gate on the artifact's source under the certificate's relevance annotation. -/
theorem checkArtifactGroundedAExt_ground {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : X86.Exe.Cert.ExeKind} {n : Nat} {rcert : Recheck.RouteCert}
    {a : Recheck.Artifact} {res : FoTyExtP}
    (h : Exe.Cert.checkArtifactGroundedAExt inp policy target kind n rcert a = .ok res) :
    (policy == .plainRc) = true ∧ (kind == .plain) = true ∧
      ∃ ann, groundCheckAExtRes inp.kernel a.src ann n target = .ok res := by
  unfold Exe.Cert.checkArtifactGroundedAExt at h
  by_cases hp : (policy == .plainRc && kind == .plain) = true
  · have hp' := hp
    simp only [Bool.and_eq_true] at hp'
    refine ⟨hp'.1, hp'.2, ?_⟩
    cases hr : Exe.Cert.relevanceOfRouteCert policy rcert with
    | error e =>
      simp [hp, hr, bind, Except.bind] at h
    | ok ann =>
      refine ⟨ann, ?_⟩
      simp only [hp, hr, ↓reduceIte, bind, Except.bind] at h
      exact (groundCheckAExtResR_ok (trapFreeAExt_R (mapError_eq_ok h))).1
  · simp [hp, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h

/-- **A grounded data-result object on the array route, `--opt`** (plain RC): the trap-allowing
shape check `checkArtifactShapeT` and the array data-result grounding
`checkArtifactGroundedAExt` accepted root 0 of the optimized replay's artifact at `n`
parameters. The conclusion of `checkGroundReplayAExt_object_sound`, for the optimized object. -/
theorem checkArtifactGroundedAExt_rcOpt_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.OptReplay.RcOptReplayCert}
    {a : Recheck.OptReplay.RcOptArtifact} (hrun : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    {shapeBytes : ByteArray}
    (hs : Exe.Cert.checkArtifactShapeT .plainRc kind n shapeBytes a.toRecheckArtifact = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {rcert : Recheck.RouteCert} {res : FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedAExt inp .plainRc target kind n rcert
      a.toRecheckArtifact = .ok res)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      extSchemaOf? a.front.src (resTermOf a.front.src root) = some sch ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.rc (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run a.front.src k' root (ns.map .lit) = .ok sv ∧
            a.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.front.src a.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {eo : KExpr},
              foValExtRPB a.front.src sch κ res sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) ∧
        (∀ fuel, IxCC.Src.run a.front.src fuel root (ns.map .lit) ≠ .trap) := by
  obtain ⟨-, -, ann, hg'⟩ := checkArtifactGroundedAExt_ground hg
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, hroot, hsch, hkey, hG⟩ := groundCheckAExtRes_sound hg'
  change a.front.src.roots.head? = some (target, root) at hroot
  obtain ⟨root', hroot', hNT⟩ := checkArtifactGroundedAExt_noTrap hg V
  change a.front.src.roots.head? = some (target, root') at hroot'
  change ∀ ns : List Nat, ns.length = n →
    ∀ fuel, IxCC.Src.run a.front.src fuel root' (ns.map Value.lit) ≠ .trap at hNT
  rw [hroot] at hroot'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hroot'
  subst hroot'
  refine ⟨sch, κ, root, hroot, hsch, hkey, fun ns hns hi => ?_⟩
  have hst : IxCC.Progress.NeverStuck a.front.source (0, ns) :=
    Exe.Cert.checkArtifactShapeT_plainRc_notStuck hs rfl rfl rfl rfl ns hns
  refine ⟨fun k w hw => ?_, IxCC.Progress.not_stuck_of_refinesOn
    (Recheck.OptReplay.runOpt_rc_refines hrun D hD) hi hst, hNT ns hns⟩
  rcases (Recheck.OptReplay.runOpt_rc_sound hrun D hD (0, ns) hi).1 k w hw with
    ⟨k', v, hv, hview⟩ | ⟨k', hk'⟩
  · have hr0 : a.front.src.roots[0]? = some (target, root) := by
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
      have hO := foValExtR_of_RPB hO
      exact hG.same M hsv hO φ ρ
    | _ => rw [hsv] at hv; cases hv
  · refine absurd (srcRun_trap_of_run (s := ⟨a.front.src, a.front.checked⟩) hroot ?_)
      (hNT ns hns k')
    have hk := IxCC.Progress.neverStuck_iff.1 hst k'
    rcases hk' with hgw | ⟨v, hv, hn⟩
    · cases hr : Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' with
      | trap => rfl
      | stuck => exact absurd hr hk.1
      | ok _ => rw [hr] at hgw; exact hgw.elim
      | timeout => rw [hr] at hgw; exact hgw.elim
      | resource _ => rw [hr] at hgw; exact hgw.elim
    · exact absurd hn (hk.2 v hv)

/-- **A grounded data-result object on the array route, artifact path** (plain RC without
`--opt`, as `compile` runs it on a replayed artifact): `checkArtifactShapeT` and
`checkArtifactGroundedAExt` accepted the `Recheck.Artifact` projection of the RC replay. The
conclusion of `checkGroundReplayAExt_object_sound`. -/
theorem checkArtifactGroundedAExt_rc_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {art : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok art)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    {shapeBytes : ByteArray}
    (hs : Exe.Cert.checkArtifactShapeT .plainRc kind n shapeBytes art = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {rcert : Recheck.RouteCert} {res : FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedAExt inp .plainRc target kind n rcert art = .ok res)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      rc.front.src.roots.head? = some (target, root) ∧
      extSchemaOf? rc.front.src (resTermOf rc.front.src root) = some sch ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → rc.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (rc.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run rc.front.src k' root (ns.map .lit) = .ok sv ∧
            rc.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {eo : KExpr},
              foValExtRPB rc.front.src sch κ res sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, Sem.Lang.run (rc.linked D) (0, ns) k ≠ .stuck) ∧
        (∀ fuel, IxCC.Src.run rc.front.src fuel root (ns.map .lit) ≠ .trap) := by
  obtain ⟨hsrc, hchk, hanf, hcfg⟩ := Exe.Cert.rcToRecheck_fields hto
  obtain ⟨-, -, ann, hg'⟩ := checkArtifactGroundedAExt_ground hg
  rw [← hsrc] at hg'
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, hroot, hsch, hkey, hG⟩ := groundCheckAExtRes_sound hg'
  obtain ⟨root', hroot', hNT⟩ := checkArtifactGroundedAExt_noTrap hg V
  rw [← hsrc] at hroot' hNT
  rw [hroot] at hroot'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hroot'
  subst hroot'
  refine ⟨sch, κ, root, hroot, hsch, hkey, fun ns hns hi => ?_⟩
  have hst : IxCC.Progress.NeverStuck rc.front.source (0, ns) :=
    Exe.Cert.checkArtifactShapeT_plainRc_notStuck hs hsrc hchk hanf hcfg ns hns
  refine ⟨fun k w hw => ?_, IxCC.Progress.rc_not_stuck hrun D hD (0, ns) hi hst, hNT ns hns⟩
  rcases (Recheck.RcReplay.soundUnified hrun D hD (0, ns) hi).1 k w hw with
    ⟨k', v, hv, hview⟩ | ⟨k', hk'⟩
  · have hr0 : rc.front.src.roots[0]? = some (target, root) := by
      cases hl : rc.front.src.roots with
      | nil => rw [hl] at hroot; cases hroot
      | cons x xs => rw [hl] at hroot; simpa using hroot
    change Lam.Erase.Proof.srcRun ⟨rc.front.src, rc.front.checked⟩ (0, ns) k' = .ok v at hv
    unfold Lam.Erase.Proof.srcRun at hv
    rw [hr0] at hv
    dsimp only at hv
    cases hsv : IxCC.Src.run rc.front.src k' root (ns.map .lit) with
    | ok sv =>
      rw [hsv] at hv
      cases hv
      refine ⟨k', sv, hsv, hview, fun M eo hO φ ρ => ?_⟩
      subst hns
      have hO := foValExtR_of_RPB hO
      exact hG.same M hsv hO φ ρ
    | _ => rw [hsv] at hv; cases hv
  · refine absurd (srcRun_trap_of_run (s := ⟨rc.front.src, rc.front.checked⟩) hroot ?_)
      (hNT ns hns k')
    have hk := IxCC.Progress.neverStuck_iff.1 hst k'
    rcases hk' with hgw | ⟨v, hv, hn⟩
    · cases hr : Sem.Lang.run (⟨rc.front.src, rc.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
          (0, ns) k' with
      | trap => rfl
      | stuck => exact absurd hr hk.1
      | ok _ => rw [hr] at hgw; exact hgw.elim
      | timeout => rw [hr] at hgw; exact hgw.elim
      | resource _ => rw [hr] at hgw; exact hgw.elim
    · exact absurd hn (hk.2 v hv)

/-! ## Axiom pins -/

/-- info: 'IxCC.Correct.GroundedNatALExt.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALExt.same

/-- info: 'IxCC.Correct.GroundedNatALExt.noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.GroundedNatALExt.noTrap

/-- info: 'IxCC.Correct.groundCheckAExtRes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtRes_sound

/-- info: 'IxCC.Correct.groundCheckAExtRes_soundW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtRes_soundW

/-- info: 'IxCC.Correct.groundCheckAExtResT_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckAExtResT_noTrap

/-- info: 'IxCC.Correct.trapFreeAExt_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.trapFreeAExt_noTrap

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_noTrap

/-- info: 'IxCC.Correct.checkGroundReplayAExt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayAExt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rcOpt_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rcOpt_object_sound

/-- info: 'IxCC.Correct.checkArtifactGroundedAExt_rc_object_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkArtifactGroundedAExt_rc_object_sound

end IxCC.Correct
