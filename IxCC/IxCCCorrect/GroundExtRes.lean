import IxCCCorrect.GroundExt
import IxCC.Ground.ExtRes
import IxCC.Compile.Proof
import IxCC.Exe.CertShaped
import IxCC.VerifySound

/-!
# Soundness of the data-result grounding gate (`IxCCCorrect.GroundExtRes`)

`pairResFactsB`, `listResFactsB` and `extResCanonB` decide the result canonicalization facts
`ExtResCanon` that `groundCheckExt_sound` takes as a hypothesis, so the gate
`groundCheckExtRes` grounds a data root with no hypothesis beyond the kernel model and
SrcEval's run (`groundCheckExtRes_sound`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding

universe w

theorem pairResFacts_of_check {env : KEnv} {ps : PairSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} (h : pairResFactsB env ps κ lpsOf = true) :
    PairResFacts env ⟨ps.ind, ps.mkCtor⟩ κ lpsOf := by
  unfold pairResFactsB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hI, hM⟩, hP⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · split at hI
    next cvI capsI hf => exact ⟨cvI, capsI, hf⟩
    next => cases hI
  · split at hM
    next cvM hf =>
      split at hM
      next u v hl => exact ⟨cvM, u, v, hf, hl, of_decide_eq_true hM⟩
      next => cases hM
    next => cases hM
  · split at hP
    next e0 hf0 =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, projSortPos, bne_iff_ne,
        ne_eq] at hP
      obtain ⟨⟨⟨⟨⟨⟨hc, hnp⟩, hnf⟩, hoff⟩, hs⟩, hb⟩, -⟩ := hP
      exact ⟨e0, hf0, hc, hnp, hnf, hoff, hs, hb⟩
    next => cases hP
  · split at hP
    next e0 hf0 =>
      simp only [Bool.and_eq_true] at hP
      obtain ⟨-, h1⟩ := hP
      split at h1
      next e1 hf1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, projSortPos, bne_iff_ne,
          ne_eq] at h1
        obtain ⟨⟨⟨⟨⟨hc, hnp⟩, hnf⟩, hoff⟩, hs⟩, hb⟩ := h1
        exact ⟨e1, hf1, hc, hnp, hnf, ⟨e0, hf0, hoff⟩, hs, hb⟩
      next => cases h1
    next => cases hP

theorem listResFacts_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {lc : ListCanonKeys}
    (h : listResFactsB p env sch.list κ lpsOf lc = true) :
    ListResFacts p env sch.toGrounding κ lpsOf := by
  unfold listResFactsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hE, hL⟩, hC⟩, hkI⟩, hkN⟩, hkC⟩, hpN⟩, hpC⟩, hnil⟩, hcons⟩ := h
  refine
    { eqBasis := eqBasis_of_check hE
      listBasis := listBasis_of_check hL
      canon := ⟨lc, listCanon_of_check hC⟩
      kInd := hkI
      kNil := hkN
      kCons := hkC
      pNil := hpN
      pCons := hpC
      nilPin := ?_
      consPin := ?_ }
  · intro c hc
    rw [hpN] at hc
    cases hc
    refine ⟨hkN, ?_⟩
    split at hnil
    next ci hf => exact ⟨ci, hf, of_decide_eq_true hnil⟩
    next => cases hnil
  · intro c hc
    rw [hpC] at hc
    cases hc
    refine ⟨hkC, ?_⟩
    split at hcons
    next ci hf => exact ⟨ci, hf, of_decide_eq_true hcons⟩
    next => cases hcons

theorem extResCanon_of_check {p : Program} {env : KEnv} {sch : ExtSchemaP} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {lc? : Option ListCanonKeys} {S : CId → Prop} :
    ∀ {t : FoTyExtP}, extResCanonB p env sch κ lpsOf lc? t = true →
      ExtResCanon p env sch.toGrounding κ lpsOf S t.toGrounding
  | .nat, _ => trivial
  | .enum _, _ => trivial
  | .word _, h => by simp [extResCanonB] at h
  | .option _, h => by simp [extResCanonB] at h
  | .byteArray, h => by simp [extResCanonB] at h
  | .pair a b, h => by
    simp only [extResCanonB, Bool.and_eq_true] at h
    obtain ⟨⟨hp, ha⟩, hb⟩ := h
    exact ⟨pairResFacts_of_check hp, extResCanon_of_check ha, extResCanon_of_check hb⟩
  | .list t, h => by
    simp only [extResCanonB, Bool.and_eq_true] at h
    obtain ⟨hl, ht⟩ := h
    refine ⟨?_, extResCanon_of_check ht⟩
    split at hl
    next lc => exact listResFacts_of_check hl
    next => cases hl

theorem extArgsSlotsOk_nat {sch : ExtSchema} {κ : CId → KKey} :
    ∀ (n : Nat) (xs : List Value), xs.length = n →
      ExtArgsSlotsOk sch κ ((List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding) xs
  | 0, [], _ => trivial
  | n + 1, _ :: xs, h => ⟨by simp [FoTyExtP.toGrounding, ExtValSlotsOk],
      extArgsSlotsOk_nat n xs (by simpa using h)⟩

theorem foArgsExtPB_length {p : Program} {sch : ExtSchemaP} {κ : CId → KKey} :
    ∀ {ts : List FoTyExtP} {xs : List Value} {es : List KExpr},
      foArgsExtPB p sch κ ts xs es = true → xs.length = ts.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [foArgsExtPB, Bool.and_eq_true] at h
    simp [foArgsExtPB_length h.2]
  | [], _ :: _, _, h => by simp [foArgsExtPB] at h
  | [], [], _ :: _, h => by simp [foArgsExtPB] at h
  | _ :: _, [], _, h => by simp [foArgsExtPB] at h
  | _ :: _, _ :: _, [], h => by simp [foArgsExtPB] at h

/-- **The data-result grounding gate is sound** (`groundCheckExtRes`): when it accepts root 0
of `src` at `n` `Nat` parameters, at the result type `res` it returns, then in every kernel model
of the admitted environment, SrcEval's result on `Nat` inputs, read as a kernel term `eo` at
`res` (`foValExtPB`), denotes what the kernel application of the root to the inputs denotes. No
hypothesis on the environment remains: the result canonicalization facts are decided. -/
theorem groundCheckExtRes_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann} {n : Nat}
    {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtRes k src ann n target = .ok sig) :
    sig.1 = List.replicate n .nat ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      src.roots.head? = some (target, root) ∧
      keyOf k.acc target = some (κ root) ∧
      ∀ (M : Model V k.acc.env) {fuel : Nat} {xs : List Value} {es : List KExpr} {v : Value}
        {eo : KExpr},
        foArgsExtPB src sch κ sig.1 xs es = true →
        IxCC.Src.run src fuel root xs = .ok v →
        foValExtPB src sch κ sig.2 v eo = true →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
          Denotes M.cval k.acc.env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
          Denotes M.cval k.acc.env φ ρ eo X := by
  unfold groundCheckExtRes at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    next res sch hres hsch =>
      split at h
      next hcanon =>
        have h := mapError_eq_ok h
        unfold groundCheckExt at h
        rw [hr] at h
        dsimp only at h
        split at h
        · split at h
          · rename_i _ hok
            simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtProdB_sound hok
            subst h7
            rw [rootCheckExtPB_eq] at h1
            refine ⟨rfl, sch, keyMap k.rd, root, rfl, by rw [keyOf_eq]; exact h8, ?_⟩
            intro M fuel xs es v eo hA hrun hO φ ρ X hX
            have hPS := extArgsSlotsOk_nat (sch := sch.toGrounding) (κ := keyMap k.rd) n xs
              (by rw [foArgsExtPB_length hA, List.length_replicate])
            rw [foArgsExtPB_eq] at hA
            rw [foValExtPB_eq] at hO
            have hArgC : ∀ t ∈ (List.replicate n FoTyExtP.nat).map FoTyExtP.toGrounding,
                ExtArgCtorOk src (selEnv src k.acc.env (keyMap k.rd) (closureOfExt src root []))
                  sch.toGrounding (keyMap k.rd) (lpsMap k.acc.env (keyMap k.rd))
                  (· ∈ closureOfExt src root [])
                  (fun c ls => Ok src ann c ls ∧
                    (c, ls) ∈ (instWalk src [root] instFuel).getD []) t := by
              intro t ht
              simp only [List.map_replicate, List.mem_replicate] at ht
              rw [ht.2]
              trivial
            exact rootSoundExt_of_check (M := M) h2 h3 h4 h5 h6 h1 hArgC
              (extResCanon_of_check hcanon) hA hPS hrun hO φ ρ X hX
          · cases h
        · cases h
      next => cases h
    next => cases h
    next => cases h

/-- **A grounded data-result object** (plain RC, `--no-opt`): the shape check `checkShapeRc` and
the data-result grounding `checkGroundReplayExt` accepted root 0 at `n` parameters. On every
covered input `ns` of arity `n`, a value `w` the linked object returns is the root's view of a
value `sv` SrcEval returns, and in every kernel model, `sv` read as a kernel term `eo` at the
grounded result type denotes what the kernel application of the root to the inputs denotes; the
object goes wrong at no clock. -/
theorem checkGroundReplayExt_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert} (hs : Compile.checkShapeRc a n = .ok sc)
    {inp : Recheck.Input} {art : Recheck.Artifact} {target : Ixon.Address}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayExt inp (.plain c a art) n target = .ok sig)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    sig.1 = List.replicate n .nat ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run a.front.src k' root (ns.map .lit) = .ok sv ∧
            a.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.front.src a.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {es : List KExpr} {eo : KExpr},
              foArgsExtPB a.front.src sch κ sig.1 (ns.map .lit) es = true →
              foValExtPB a.front.src sch κ sig.2 sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) es) X →
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  unfold Compile.checkGroundReplayExt at hg
  dsimp only at hg
  have hg' : groundCheckExtRes inp.kernel a.front.src c.base.relevance n target = .ok sig := by
    cases h : groundCheckExtRes inp.kernel a.front.src c.base.relevance n target with
    | error e => rw [h] at hg; simp [Except.mapError] at hg
    | ok s => rw [h] at hg; simpa [Except.mapError] using hg
  obtain ⟨hargs, sch, κ, root, hroot, hkey, hden⟩ := groundCheckExtRes_sound (V := V) hg'
  refine ⟨hargs, sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  obtain ⟨hobj, hnw⟩ := Compile.checkShapeRc_object_sound hrun hs D hD ns hns hi
  refine ⟨fun k w hw => ?_, hnw⟩
  obtain ⟨k', v, hv, hview⟩ := hobj k w hw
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
    exact ⟨k', sv, hsv, hview, fun M es eo hA hO φ ρ X hX => hden M hA hsv hO φ ρ X hX⟩
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource r => rw [hsv] at hv; cases hv

/-- What `Exe.Cert.checkArtifactGroundedExt` (the `--opt` and `-o` route of `compile`) decided:
a plain-RC object, and the data-result gate on the replayed artifact's source under the
certificate's relevance annotation, so `groundCheckExtRes_sound` applies to `a.src`. -/
theorem checkArtifactGroundedExt_ground {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : X86.Exe.Cert.ExeKind} {n : Nat} {certText : String}
    {a : Recheck.Artifact} {sig : List FoTyExtP × FoTyExtP}
    (h : Exe.Cert.checkArtifactGroundedExt inp policy target kind n certText a = .ok sig) :
    (policy == .plainRc) = true ∧ (kind == .plain) = true ∧
      ∃ ann, groundCheckExtRes inp.kernel a.src ann n target = .ok sig := by
  unfold Exe.Cert.checkArtifactGroundedExt at h
  by_cases hp : (policy == .plainRc && kind == .plain) = true
  · have hp' := hp
    simp only [Bool.and_eq_true] at hp'
    refine ⟨hp'.1, hp'.2, ?_⟩
    by_cases hb : Recheck.BigNatReplay.isBigNatCertText certText = true
    · simp [hp, hb, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind,
        Except.bind] at h
    · cases hr : Exe.Cert.relevanceOfCertText policy certText with
      | error e =>
        simp [hp, hb, hr, bind, Except.bind] at h
      | ok ann =>
        refine ⟨ann, ?_⟩
        simp only [hp, hb, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        exact mapError_eq_ok h
  · simp [hp, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, bind, Except.bind] at h

/-- **A grounded data-result object on the `--opt` route** (plain RC with certified LIR
optimization; what `compile -o` grounds by default): the plain-RC optimized replay produced
`a`, `Exe.Cert.checkArtifactShape` accepted its projection at `n` parameters, and the
data-result gate `Exe.Cert.checkArtifactGroundedExt` grounded root 0. On every covered input
`ns` of arity `n`, a value `w` the linked object returns is the root's view of a value `sv`
SrcEval returns, and in every kernel model, `sv` read as a kernel term `eo` at the grounded
result type denotes what the kernel application of the root to the inputs denotes; the object
goes wrong at no clock. The conclusion has the shape of `checkGroundReplayExt_object_sound`
(`--no-opt`); the kernel half is stated per reading `eo`, as there. -/
theorem checkArtifactGroundedExt_object_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.OptReplay.RcOptReplayCert}
    {a : Recheck.OptReplay.RcOptArtifact} (hrun : Recheck.OptReplay.runOptRc cfg P c = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    {shapeBytes : ByteArray} (hs : Exe.Cert.checkArtifactShape .plainRc .plain n shapeBytes a.toRecheckArtifact = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExt inp .plainRc target .plain n certText
      a.toRecheckArtifact = .ok sig)
    (D : X86.Driver) (hD : D.Ok a.backend.encoded.text.size) :
    sig.1 = List.replicate n .nat ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.rc (0, ns) →
        (∀ k w, Sem.Lang.run (a.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run a.front.src k' root (ns.map .lit) = .ok sv ∧
            a.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.front.src a.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {es : List KExpr} {eo : KExpr},
              foArgsExtPB a.front.src sch κ sig.1 (ns.map .lit) es = true →
              foValExtPB a.front.src sch κ sig.2 sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) es) X →
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (a.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨-, -, ann, hg'⟩ := checkArtifactGroundedExt_ground hg
  replace hg' : groundCheckExtRes inp.kernel a.front.src ann n target = .ok sig := hg'
  obtain ⟨hargs, sch, κ, root, hroot, hkey, hden⟩ := groundCheckExtRes_sound (V := V) hg'
  refine ⟨hargs, sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  have hnw : ¬ a.front.GoesWrong (0, ns) :=
    Exe.Cert.checkArtifactShape_plainRc_notWrong hs rfl rfl rfl rfl ns hns
  obtain ⟨hobj, hnwObj⟩ := IxCC.rcOpt_sound_of_neverWrong hrun D hD (0, ns) hi
    (IxCC.Progress.rc_not_goesWrong_iff.1 hnw)
  refine ⟨fun k w hw => ?_, hnwObj⟩
  obtain ⟨k', v, hv, hview⟩ := hobj k w hw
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
    exact ⟨k', sv, hsv, hview, fun M es eo hA hO φ ρ X hX => hden M hA hsv hO φ ρ X hX⟩
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource r => rw [hsv] at hv; cases hv

/-- **A grounded data-result object on `compile`'s plain-RC route without `--opt`** (a sidecar,
a certificate or several flags taking `Cli.compileCore` rather than `Compile.check`): the
plain-RC replay produced `rc`, its projection `a` (`toRecheckArtifact`, same backend and so the
same object) passed `Exe.Cert.checkArtifactShape` at `n` parameters, and the data-result gate
`Exe.Cert.checkArtifactGroundedExt` grounded root 0. The conclusion is that of
`checkArtifactGroundedExt_object_sound`, about `rc`'s linked object. -/
theorem checkArtifactGroundedExt_object_sound_rc {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    {shapeBytes : ByteArray} (hs : Exe.Cert.checkArtifactShape .plainRc .plain n shapeBytes a = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address} {certText : String}
    {sig : List FoTyExtP × FoTyExtP}
    (hg : Exe.Cert.checkArtifactGroundedExt inp .plainRc target .plain n certText a = .ok sig)
    (D : X86.Driver) (hD : D.Ok rc.backend.encoded.text.size) :
    sig.1 = List.replicate n .nat ∧
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      rc.front.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → rc.front.Covered c (0, ns) →
        (∀ k w, Sem.Lang.run (rc.linked D) (0, ns) k = .ok w →
          ∃ k' sv, IxCC.Src.run rc.front.src k' root (ns.map .lit) = .ok sv ∧
            rc.front.view 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            ∀ (M : Model V inp.kernel.acc.env) {es : List KExpr} {eo : KExpr},
              foArgsExtPB rc.front.src sch κ sig.1 (ns.map .lit) es = true →
              foValExtPB rc.front.src sch κ sig.2 sv eo = true →
              ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
                Denotes M.cval inp.kernel.acc.env φ ρ
                  (Expr.mkAppN (.const (κ root) []) es) X →
                Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (Sem.Lang.run (rc.linked D) (0, ns) k).GoesWrong) := by
  obtain ⟨hsrc, hchk, hanf, hcfg⟩ := Exe.Cert.rcToRecheck_fields hto
  obtain ⟨-, -, ann, hg'⟩ := checkArtifactGroundedExt_ground hg
  rw [← hsrc] at hg'
  obtain ⟨hargs, sch, κ, root, hroot, hkey, hden⟩ := groundCheckExtRes_sound (V := V) hg'
  refine ⟨hargs, sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  have hnw : ¬ rc.front.GoesWrong (0, ns) :=
    Exe.Cert.checkArtifactShape_plainRc_notWrong hs hsrc hchk hanf hcfg ns hns
  obtain ⟨hobj, hnwObj⟩ := IxCC.Progress.rc_sound_of_neverWrong hrun D hD (0, ns) hi
    (IxCC.Progress.rc_not_goesWrong_iff.1 hnw)
  refine ⟨fun k w hw => ?_, hnwObj⟩
  obtain ⟨k', v, hv, hview⟩ := hobj k w hw
  have hr0 : rc.front.src.roots[0]? = some (target, root) := by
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
    exact ⟨k', sv, hsv, hview, fun M es eo hA hO φ ρ X hX => hden M hA hsv hO φ ρ X hX⟩
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource r => rw [hsv] at hv; cases hv

end IxCC.Correct
