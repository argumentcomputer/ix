import IxCCCorrect.GroundExtRes
import IxCCCorrect.GroundArrayExt
import IxCCCorrect.ExtRead
import IxCCCorrect.ExtShape

/-!
# Direct data-result object theorems (`IxCCCorrect.GroundExtDirect`)

The data-result object theorems (`checkGroundReplayExt_object_sound` and the artifact-path ones)
conclude for a kernel reading `eo` of SrcEval's value with `foValExtRPB … sv eo = true`. Here
the reading is taken off what the object returns: when `dataResShapeB` holds of the shape
certificate the shape check produced, every value the object returns is `some o`, `kreadExt`
reads a kernel term `eo` off `o`, and in every model and at every level and variable assignment the
root applied to the inputs' literals and `eo` denote one and the same set (the form of
`SameDenotation`, which the scalar `Agrees` uses; `Denotes` is functional, so that set is the
denotation of each). The source value does not appear in the statements.

The proof composes the object theorem, lemma (i) (`ExtShape.dataRes_reads`: a reading of the
source value exists) and lemma (ii) (`ExtRead.kreadExt_of_view`: that reading is the one read
off the object's observation).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

universe w

namespace ExtDirect

theorem foArgsExtPB_nat (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    ∀ ns : List Nat, foArgsExtPB p sch κ (List.replicate ns.length .nat) (ns.map .lit)
      (ns.map litE) = true
  | [] => rfl
  | n :: ns => by
    simp only [List.length_cons, List.replicate_succ, List.map_cons, foArgsExtPB, foValExtPB,
      decide_true, Bool.true_and]
    exact foArgsExtPB_nat p sch κ ns


/-- What `Exe.Cert.checkArtifactGroundedExt` decided of the reading: `extReadOkB` on the
artifact at the result type it returned. -/
theorem checkArtifactGroundedExt_readOk {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : X86.Exe.Cert.ExeKind} {n : Nat} {certText : String}
    {a : Recheck.Artifact} {sig : List FoTyExtP × FoTyExtP}
    (h : Exe.Cert.checkArtifactGroundedExt inp policy target kind n certText a = .ok sig) :
    extReadOkB (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors a.src
      (SrcShape.artTys a 0) sig.2 = true := by
  unfold Exe.Cert.checkArtifactGroundedExt at h
  by_cases hp : (policy == .plainRc && kind == .plain) = true
  · by_cases hb : Recheck.BigNatReplay.isBigNatCertText certText = true
    · simp [hp, hb, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind,
        Except.bind] at h
    · cases hr : Exe.Cert.relevanceOfCertText policy certText with
      | error e =>
        simp [hp, hb, hr, bind, Except.bind] at h
      | ok ann =>
        simp only [hp, hb, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        exact (groundCheckExtResR_ok (mapError_eq_ok h)).2
  · simp [hp, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h

/-- What the composed theorems conclude of one run, from the object theorem's conclusion for
that run, the reading facts and lemma (i)'s hypotheses. -/
theorem read_of_parts {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {sch : ExtSchemaP}
    {κ : CId → KKey} {res : FoTyExtP} {n : Nat} {target : Ixon.Address} {root : CId}
    (hc : SrcShape.certOk src sc = true) (hw : dataResShapeB src sc res n = true)
    (hroot : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch)
    (hR : extReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) res = true)
    {ns : List Nat} (hns : ns.length = n) {k : Nat} {sv : Value} {w : Option Sem.Obs}
    (hsv : IxCC.Src.run src k root (ns.map .lit) = .ok sv)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (happ : ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
      Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X)
    (hden : ∀ (M : Model V env) {es : List KExpr} {eo : KExpr},
      foArgsExtPB src sch κ (List.replicate n .nat) (ns.map .lit) es = true →
      foValExtRPB src sch κ res sv eo = true →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
        Denotes M.cval env φ ρ eo X) :
    ∃ o eo, w = some o ∧
      kreadExt (Lam.Erase.Input.ofProgram src checked) T src sch κ res o = some eo ∧
      ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ
          (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
        Denotes M.cval env φ ρ eo X := by
  obtain ⟨eo, hO⟩ := ExtShape.dataRes_reads hc hw hroot hsch κ ns hns hsv
  unfold extReadOkB at hR
  rw [hroot] at hR
  simp only [hsch, Bool.and_eq_true] at hR
  obtain ⟨hty, hF⟩ := hR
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
      refine ⟨w', eo, rfl, ExtRead.kreadExt_of_view hF hO hE hW, fun M φ ρ => ?_⟩
      have hA := foArgsExtPB_nat src sch κ ns
      rw [hns] at hA
      obtain ⟨X, hX⟩ := happ M φ ρ
      exact ⟨X, hX, hden M hA hO φ ρ X hX⟩

end ExtDirect

/-- **A data-result object, read directly** (plain RC, `--no-opt`): the shape check
`checkShapeRc`, the data-result gate `checkGroundReplayExt` and `dataResShapeB` on the shape
certificate accepted root 0 at `n` parameters. On every covered input `ns` of arity `n`, every
value the linked object returns is an observation `o`, `kreadExt` reads a kernel term `eo` off
`o` at the grounded result type, and in every kernel model `eo` and the kernel application of the
root to the inputs' literals denote one set; the object goes wrong at no clock. -/
theorem checkGroundReplayExt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert} (hs : Compile.checkShapeRc a n = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayExt inp (.plain c a art) n target = .ok sig)
    (hw : dataResShapeB a.front.src sc sig.2 n = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hobj⟩ :=
    checkGroundReplayExt_object_sound (V := V) hrun hs hg D hD
  have hR := (groundCheckExtResR_ok (mapError_eq_ok hg)).2
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnw⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', sv, hsv, hview, hden⟩ := hk k w hw'
  rw [hargs] at hden
  exact ExtDirect.read_of_parts ((Compile.checkShapeRc_checks hs).2.1) hw hroot hsch hR hns hsv
    hview (fun M φ ρ => happ M ns hns φ ρ) hden

/-- **A data-result object, read directly, artifact path** (plain RC without `--opt`, under
`--equations`): the conclusion of `checkGroundReplayExt_direct`, from `checkArtifactShape`,
`checkArtifactGroundedExt` and `dataResShapeB` on the replayed artifact. -/
theorem checkArtifactGroundedExt_rc_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {art : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok art)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShape .plainRc kind n art = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExt inp .plainRc target kind n certText art = .ok sig)
    (hw : dataResShapeB art.src sc sig.2 n = true)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      rc.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → rc.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (rc.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) rc.front.anf.ctors
              rc.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (rc.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hobj⟩ :=
    checkArtifactGroundedExt_rc_object_sound (V := V) hrun hto hs hg D hD
  obtain ⟨hsrc, hchk, hanf, hcfg⟩ := Exe.Cert.rcToRecheck_fields hto
  obtain ⟨-, -, ann, -⟩ := checkArtifactGroundedExt_ground hg
  have hR : extReadOkB (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      rc.front.anf.ctors rc.front.src (rc.front.tys 0) sig.2 = true := by
    have e : rc.front.tys = SrcShape.artTys art := by
      funext r
      simp only [Recheck.RcReplay.Front.tys, SrcShape.artTys, hsrc, hcfg]
    rw [e, hsrc, hchk, hanf]
    exact ExtDirect.checkArtifactGroundedExt_readOk hg
  have hc : SrcShape.certOk rc.front.src sc = true := by
    rw [hsrc]; exact (Exe.Cert.checkArtifactShape_plainRc_checks hs).1
  rw [← hsrc] at hw
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnw⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', sv, hsv, hview, hden⟩ := hk k w hw'
  rw [hargs] at hden
  exact ExtDirect.read_of_parts hc hw hroot hsch hR hns hsv hview
    (fun M φ ρ => happ M ns hns φ ρ) hden

/-- **A data-result object, read directly, `--opt`** (plain RC): the conclusion of
`checkGroundReplayExt_direct` for the optimized object, from `checkArtifactShape`,
`checkArtifactGroundedExt` and `dataResShapeB` on the optimized replay's artifact. -/
theorem checkArtifactGroundedExt_rcOpt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.OptReplay.RcOptReplayCert}
    {a : Recheck.OptReplay.RcOptArtifact} (hrun : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShape .plainRc kind n a.toRecheckArtifact = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExt inp .plainRc target kind n certText
      a.toRecheckArtifact = .ok sig)
    (hw : dataResShapeB a.toRecheckArtifact.src sc sig.2 n = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.rc (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hobj⟩ :=
    checkArtifactGroundedExt_rcOpt_object_sound (V := V) hrun hs hg D hD
  have hR : extReadOkB (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      a.front.anf.ctors a.front.src (a.front.tys 0) sig.2 = true :=
    ExtDirect.checkArtifactGroundedExt_readOk hg
  have hc : SrcShape.certOk a.front.src sc = true := (Exe.Cert.checkArtifactShape_plainRc_checks hs).1
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnw⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', sv, hsv, hview, hden⟩ := hk k w hw'
  rw [hargs] at hden
  exact ExtDirect.read_of_parts hc hw hroot hsch hR hns hsv hview
    (fun M φ ρ => happ M ns hns φ ρ) hden


/-! ## The trap-allowing (array) route -/

namespace ExtDirect

/-- What `Exe.Cert.checkArtifactGroundedAExt` decided of the reading: `extReadOkB` on the
artifact at the result type it returned. -/
theorem checkArtifactGroundedAExt_readOk {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : X86.Exe.Cert.ExeKind} {n : Nat} {certText : String}
    {a : Recheck.Artifact} {res : FoTyExtP}
    (h : Exe.Cert.checkArtifactGroundedAExt inp policy target kind n certText a = .ok res) :
    extReadOkB (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors a.src
      (SrcShape.artTys a 0) res = true := by
  unfold Exe.Cert.checkArtifactGroundedAExt at h
  by_cases hp : (policy == .plainRc && kind == .plain) = true
  · by_cases hb : Recheck.BigNatReplay.isBigNatCertText certText = true
    · simp [hp, hb, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind,
        Except.bind] at h
    · cases hr : Exe.Cert.relevanceOfCertText policy certText with
      | error e =>
        simp [hp, hb, hr, bind, Except.bind] at h
      | ok ann =>
        simp only [hp, hb, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        exact (groundCheckAExtResR_ok (mapError_eq_ok h)).2
  · simp [hp, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h

/-- `read_of_parts` on the trap-allowing judgment, with the array route's kernel half. -/
theorem read_of_partsT {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv} {src : Program}
    {checked : Src.Relevance.Checked} {T : List Lam.CtorInfo}
    {tys : Nat → Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {sch : ExtSchemaP}
    {κ : CId → KKey} {res : FoTyExtP} {n : Nat} {target : Ixon.Address} {root : CId}
    (hc : SrcShape.certOkT src sc = true) (hw : dataResShapeB src sc res n = true)
    (hroot : src.roots.head? = some (target, root))
    (hsch : extSchemaOf? src (resTermOf src root) = some sch)
    (hR : extReadOkB (Lam.Erase.Input.ofProgram src checked) T src (tys 0) res = true)
    {ns : List Nat} (hns : ns.length = n) {k : Nat} {sv : Value} {w : Option Sem.Obs}
    (hsv : IxCC.Src.run src k root (ns.map .lit) = .ok sv)
    (hview : Recheck.RcReplay.treeViewOf T tys 0 ((Lam.Erase.eraseVal
      (Lam.Erase.Input.ofProgram src checked) sv).bind Lam.Erase.Proof.obsV) = some w)
    (hden : ∀ (M : Model V env) {eo : KExpr}, foValExtRPB src sch κ res sv eo = true →
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))
          X ∧ Denotes M.cval env φ ρ eo X) :
    ∃ o eo, w = some o ∧
      kreadExt (Lam.Erase.Input.ofProgram src checked) T src sch κ res o = some eo ∧
      ∀ (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
        Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr)))
          X ∧ Denotes M.cval env φ ρ eo X := by
  obtain ⟨eo, hO⟩ := ExtShape.dataRes_readsT hc hw hroot hsch κ ns hns hsv
  unfold extReadOkB at hR
  rw [hroot] at hR
  simp only [hsch, Bool.and_eq_true] at hR
  obtain ⟨hty, hF⟩ := hR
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
      exact ⟨w', eo, rfl, ExtRead.kreadExt_of_view hF hO hE hW, fun M φ ρ => hden M hO φ ρ⟩

end ExtDirect

/-- **A data-result object on the array route, read directly** (plain RC, `--no-opt`): the
trap-allowing shape check `checkShapeRcT`, the array data-result gate `checkGroundReplayAExt` and
`dataResShapeB` on the shape certificate accepted root 0 at `n` parameters. On every covered
input `ns` of arity `n`, every value the linked object returns is an observation `o` from which
`kreadExt` reads a kernel term `eo` that, in every kernel model, denotes one set with the kernel
application of the root to the literals `ns`, or SrcEval traps on that input; the object is
stuck at no clock. -/
theorem checkGroundReplayAExt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert} (hs : Compile.checkShapeRcT a n = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address} {res : FoTyExtP}
    (hg : Compile.checkGroundReplayAExt inp (.plain c a art) n target = .ok res)
    (hw : dataResShapeB a.front.src sc res n = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          (∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ res o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∨
          ∃ k', Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
            (0, ns) k' = .trap) ∧
        (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  obtain ⟨sch, κ, root, hroot, hsch, hkey, hobj⟩ :=
    checkGroundReplayAExt_object_sound (V := V) hrun hs hg D hD
  have hR := by
    unfold Compile.checkGroundReplayAExt at hg
    dsimp only at hg
    exact (groundCheckAExtResR_ok (mapError_eq_ok hg)).2
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnst⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnst⟩
  rcases hk k w hw' with ⟨k', sv, hsv, hview, hden⟩ | htrap
  · exact .inl (ExtDirect.read_of_partsT (Compile.checkShapeRcT_checks hs).2.1 hw hroot hsch hR
      hns hsv hview hden)
  · exact .inr htrap

/-- **A data-result object on the array route, read directly, artifact path** (plain RC without
`--opt`, under `--equations`): the conclusion of `checkGroundReplayAExt_direct`, from
`checkArtifactShapeT`, `checkArtifactGroundedAExt` and `dataResShapeB` on the replayed
artifact. -/
theorem checkArtifactGroundedAExt_rc_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {art : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok art)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShapeT .plainRc kind n art = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String} {res : FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedAExt inp .plainRc target kind n certText art = .ok res)
    (hw : dataResShapeB art.src sc res n = true)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      rc.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → rc.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (rc.linked D) (0, ns) k = .ok w →
          (∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) rc.front.anf.ctors
              rc.front.src sch κ res o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∨
          ∃ k', Sem.Lang.run (⟨rc.front.src, rc.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
            (0, ns) k' = .trap) ∧
        (∀ k, Sem.Lang.run (rc.linked D) (0, ns) k ≠ .stuck) := by
  obtain ⟨sch, κ, root, hroot, hsch, hkey, hobj⟩ :=
    checkArtifactGroundedAExt_rc_object_sound (V := V) hrun hto hs hg D hD
  obtain ⟨hsrc, hchk, hanf, hcfg⟩ := Exe.Cert.rcToRecheck_fields hto
  have hR : extReadOkB (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      rc.front.anf.ctors rc.front.src (rc.front.tys 0) res = true := by
    have e : rc.front.tys = SrcShape.artTys art := by
      funext r
      simp only [Recheck.RcReplay.Front.tys, SrcShape.artTys, hsrc, hcfg]
    rw [e, hsrc, hchk, hanf]
    exact ExtDirect.checkArtifactGroundedAExt_readOk hg
  have hc : SrcShape.certOkT rc.front.src sc = true := by
    rw [hsrc]; exact (Exe.Cert.checkArtifactShapeT_checks hs).2.1
  rw [← hsrc] at hw
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnst⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnst⟩
  rcases hk k w hw' with ⟨k', sv, hsv, hview, hden⟩ | htrap
  · exact .inl (ExtDirect.read_of_partsT hc hw hroot hsch hR hns hsv hview hden)
  · exact .inr htrap

/-- **A data-result object on the array route, read directly, `--opt`** (plain RC): the
conclusion of `checkGroundReplayAExt_direct` for the optimized object, from
`checkArtifactShapeT`, `checkArtifactGroundedAExt` and `dataResShapeB` on the optimized
replay's artifact. -/
theorem checkArtifactGroundedAExt_rcOpt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.OptReplay.RcOptReplayCert}
    {a : Recheck.OptReplay.RcOptArtifact} (hrun : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {kind : X86.Exe.Cert.ExeKind} {n : Nat} {sc : SrcShape.Cert}
    (hs : Exe.Cert.checkArtifactShapeT .plainRc kind n a.toRecheckArtifact = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String} {res : FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedAExt inp .plainRc target kind n certText
      a.toRecheckArtifact = .ok res)
    (hw : dataResShapeB a.toRecheckArtifact.src sc res n = true)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.rc (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          (∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.front.src a.front.checked) a.front.anf.ctors
              a.front.src sch κ res o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∨
          ∃ k', Sem.Lang.run (⟨a.front.src, a.front.checked⟩ : Lam.Erase.Proof.CheckedProgram)
            (0, ns) k' = .trap) ∧
        (∀ k, Sem.Lang.run (a.linked D) (0, ns) k ≠ .stuck) := by
  obtain ⟨sch, κ, root, hroot, hsch, hkey, hobj⟩ :=
    checkArtifactGroundedAExt_rcOpt_object_sound (V := V) hrun hs hg D hD
  have hR : extReadOkB (Lam.Erase.Input.ofProgram a.front.src a.front.checked)
      a.front.anf.ctors a.front.src (a.front.tys 0) res = true :=
    ExtDirect.checkArtifactGroundedAExt_readOk hg
  have hc : SrcShape.certOkT a.front.src sc = true := (Exe.Cert.checkArtifactShapeT_checks hs).2.1
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hk, hnst⟩ := hobj ns hns hi
  refine ⟨fun k w hw' => ?_, hnst⟩
  rcases hk k w hw' with ⟨k', sv, hsv, hview, hden⟩ | htrap
  · exact .inl (ExtDirect.read_of_partsT hc hw hroot hsch hR hns hsv hview hden)
  · exact .inr htrap

end IxCC.Correct
