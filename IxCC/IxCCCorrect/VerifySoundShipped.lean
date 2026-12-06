import IxCCCorrect.VerifySound
import IxCCCorrect.Trailer
import IxCCCorrect.GroundArray
import IxCCCorrect.GroundShapeT
import IxCCCorrect.OptTiers

/-! # End-to-end Shipped-File Soundness Verifier (`IxCCCorrect.VerifySoundShipped`)

Composes the pure soundness verifier (`IxCCCorrect.VerifySound.verifySound`) with
the hardened `.ix.cert` trailer transfer (`IxCCCorrect.Trailer`) and `Tier2`
`Kept` (`IxCC.Exe.Plain.Kept`) across BOTH zero-RC/immortal (`Recheck.run`) and
algebraic plain-RC (`Recheck.RcReplay.runRawFull`) certificates:

```lean
verifySoundShipped_sound :
  verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m →
  ReadsClaim claim envBytes r →
  HasModel r.kenv →
  Admits claim envBytes r ∧
  Tier1 claim envBytes shipped ∧
  Tier2 claim shipped ∧
  LayoutIs claim shipped ∧
  ∃ rep, replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m
```

Also provides:
- `Rc.tier2_plain_shipped`: full `Tier2` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`)
  directly on a shipped `.ix.cert` plain-RC executable.
- `verifySoundShipped_binds`: connects `verifySoundShipped` to `Claim.Binds` and
  `X86.Exe.Cert.coreHashOf`.
- `verifySoundShippedMode02` and `verifySoundShippedMode02_sound`: binds a
  decoded `.ix.cert` mode `0x02` payload (`CertMode02Payload`) — inner
  `coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, and
  `QualityMetrics` — directly to the shipped-file soundness theorem.

**Two routes, one statement** (IxMP lane R, E7). `verifySoundShipped` runs the existing route
(`verifySoundShippedCore` with `groundShapePred`: the shape check `certOk`, which gives `NeverWrong`,
and the word family's grounding) and, when it refuses, the **array route** (`verifySoundShippedA`:
the shape decision with arrays `certOkT`, which gives `NeverStuck` — a trap is allowed and reported,
never printed as an answer — and the array family's grounding `groundPredA`, whose keys are found by
an untrusted search that `arrayB` checks). `verifySoundShipped_tier12Core` and
`verifySoundShipped_sound` keep their statements; their proofs take one branch per route (the array
route's through `verifySoundShippedA_tier12Core`, `tier12_shippedTS`, `GroundOkRA.toS`). -/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Sem (Obs Lang Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Grounding
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert

universe u

/-! ## Checked-core ELF header bridge and plain-RC shipped `Tier2` -/

/-- Any checked standalone executable core satisfies `CoreElfHeaderOk`, enabling
`X86.Exe.Cert.extractTrailer_of_coreElfHeaderOk` and `coreHashOf_of_checkTrailer`. -/
theorem coreElfHeaderOk_of_checked {f : Frame} {object : ByteArray} (c : Checked f object) :
    CoreElfHeaderOk c.bytes := by
  obtain ⟨parts, -, -, hf⟩ := c.valid
  obtain ⟨view, hp, hhdr, hprogs⟩ := hf.header
  have hpo : 64 ≤ view.header.programOffset := by
    rw [congrArg X86.ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  refine ⟨view, hp, hpo, ⟨1, 5, 0, fileBase, fileBase, c.bytes.size, c.bytes.size, 0x1000⟩,
    ?_, rfl, rfl, rfl, rfl⟩
  rw [hprogs, hf.size]
  unfold expectedProgramsFor programHeadersFor
  rfl

/-- **`Tier2` for a shipped `.ix.cert` plain-RC executable** when the source is
`NeverWrong` on all inputs of the executable's arity. -/
theorem Rc.tier2_plain_shipped {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp' : X86.Exe.Input} {ce : X86.Exe.Certified inp'}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp', ce⟩)
    (hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong rc.front.source (0, ns))
    {payload shipped : ByteArray} (hchk : checkTrailer ce.bytes payload shipped = true)
    (claim : Claim) :
    Tier2 claim shipped := by
  have himg := execImage_trailer (Certified.checked ce) hchk
  have hag := execAgree_trailer hchk
  intro args hargs s₀ hload
  obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core (Certified.checked ce) hchk hload
  constructor
  · intro σ hσ
    have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := plainExeOutcome_mono (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw)
      (IxCC.Exe.Plain.Rc.plain_exe_trailer_sound h hto hb hag hargs hcoreLoad hargCore heq hσ')
    have hconv : claim.abi.sysAllowed = SysAllowed := by
      cases claim.abi.convention; rfl
    rw [hconv]
    exact sysAllowed_of_outcome hout
  · intro σ s hr
    have hr' : Run (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ s := by
      unfold FileRun at hr; rwa [himg] at hr
    constructor
    · intro hu
      rw [himg] at hu
      obtain ⟨hlen, ns, hparse, hgw, -⟩ :=
        IxCC.Exe.Plain.Rc.plain_exe_trailer_unspecified h hto hb hag hargs hcoreLoad hargCore heq hr' hu
      exact rc_not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw
    · intro addr hnw
      have hout := (writable_trailer_iff (Certified.checked ce) hchk addr).mp hnw
      rcases IxCC.Exe.Plain.Rc.plain_exe_kept h hto hb hag hargs hcoreLoad hargCore heq hr' with
        hk | ⟨hlen, ns, hparse, hgw, -⟩
      · exact hk addr hout
      · exact (rc_not_goesWrong_iff.mpr (hp ns ((parseArgsList_ok_length hparse).trans hlen)) hgw).elim

/-! ## Shipped-file verifier definitions -/

/-- **The array route's predicate** (IxMP lane R, E7): the array family's grounding and ABI
(`groundPredA`) and the root's shape at its first-order type (`shapeRootB`, as on the existing
route). -/
def groundShapePredA (claim : Claim) (r : EnvReading) (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (src : Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View) :
    Bool :=
  groundPredA claim r κ Sl Inst src checked ann view &&
  match src.roots.head? with
  | none => false
  | some (_, root) =>
    match resTy src root with
    | none => false
    | some res => shapeRootB src sc root (arityOf src root) res

/-- **The array route's verifier** (IxMP lane R, E7), beside `verifySoundShippedCore`: the
trailer, the replay, the rebuild and byte match, the shape decision with arrays
(`SrcShape.certOkT`: `NeverStuck`, a trap allowed) and `groundShapePredA`. -/
def verifySoundShippedA (claim : Claim) (r : EnvReading) (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert) (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  if X86.Exe.Cert.checkTrailer core payload shipped then
    match replayOne cfg P cert with
    | none => none
    | some rep =>
      match buildExeK rep.artifact claim.layout with
      | none => none
      | some ⟨_, ce⟩ =>
        if X86.ELF.bytesEq core ce.bytes &&
           SrcShape.certOkT rep.src sc &&
           groundShapePredA claim r sc κ Sl Inst rep.src rep.checked rep.ann rep.view0 then
          some (computeQualityMetrics rep.artifact ce.bytes rep.policyTier)
        else none
  else none

/-- **Pure shipped-file soundness verifier**: checks deterministic `.ix.cert`
trailer assembly (`X86.Exe.Cert.checkTrailer core payload shipped = true`) and
runs `verifySound`'s checks on `core`, returning deterministic `QualityMetrics`; when that route
refuses, the array route (`verifySoundShippedA`, IxMP lane R, E7). -/
def verifySoundShipped
    (claim : Claim)
    (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  match verifySoundShippedCore claim.layout core payload shipped cfg P cert sc
      (groundShapePred claim r sc κ Sl Inst) with
  | some m => some m
  | none => verifySoundShippedA claim r core payload shipped cfg P cert sc κ Sl Inst

/-- Variant of `verifySoundShipped` taking the constant-key map as `List (CId × KKey)`. -/
def verifySoundShippedList
    (claim : Claim)
    (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : List (CId × KKey)) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundShipped claim r core payload shipped cfg P cert sc (keyMapOfList κ) Sl Inst

/-- **Mode `0x02` shipped-file soundness verifier**: checks `verifySoundShipped`
AND decodes `payload` as a `.ix.cert` mode `0x02` envelope (`CertMode02Payload`)
whose inner `coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`,
and `metrics` match `core`, `claim`, and the computed `QualityMetrics`. -/
def verifySoundShippedMode02
    (claim : Claim)
    (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option (CertMode02Payload × QualityMetrics) :=
  match verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst with
  | none => none
  | some m =>
    match decodeMode02Payload payload with
    | .error _ => none
    | .ok p =>
      if p.coreHash == Ixon.Address.blake3Pure (zeroShdr core) &&
         p.claimEnvAddr == claim.env &&
         p.roleTableAddr == claim.roleTable &&
         p.targetAddr == claim.target &&
         p.layout.stack == claim.layout.stack &&
         p.layout.region == claim.layout.region &&
         p.metrics == m then
        some (p, m)
      else none

/-! ## Arity and `NeverWrong` helpers on both replay paths -/

private theorem shipped_recheck_arityR {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r a.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  obtain ⟨f, -, hsrc, -, -, -, -, -, -, -, hroots⟩ := Recheck.run_runLir h
  rw [hroots, List.head?_eq_getElem?] at hahead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hahead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [hsrc, List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

private theorem shipped_rc_toRecheck_fields {rc : Recheck.RcReplay.Artifact}
    {c : Recheck.RcReplay.Cert} {a' : Recheck.Artifact}
    (hto : rc.toRecheckArtifact c = .ok a') :
    a'.src = rc.front.src ∧ a'.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.select rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      exact ⟨rfl, rfl⟩

private theorem shipped_rc_recheck_arityR {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkR r rc.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨hsrc', hroots'⟩ := shipped_rc_toRecheck_fields hto
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  rw [hroots'] at hahead
  rw [hsrc'] at hnat
  have hhead : rc.roots.head? = some rt := hahead
  rw [Recheck.RcReplay.runUnified_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : rc.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

private theorem shipped_neverWrong_of_groundShapeR {r : EnvReading} {a : Recheck.Artifact}
    {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkR r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0) target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOk a.src sc = true) {root : CId} {res : FoTy}
    (hroot : a.src.roots.head? = some (target, root)) (hres : resTy a.src root = some res)
    {ns : List Nat} (hs : shapeRootB a.src sc root ns.length res = true) :
    NeverWrong a.front.source (0, ns) := by
  have hroot0 : a.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have h2 : Recheck.resultTy a.front.src root = some .nat := hs.2
    have hty : a.front.tys 0 = some ({}, .nat) := by
      simp [Recheck.Front.tys, hroot0, Recheck.rootTy, h2]
    exact Shape2.neverWrong_of_cert_nat (f := a.front) hc hroot0 ns hs.1 (.inr hty)
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    have hsig := Shape2.sigOk_of_cert hc
    obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine Shape2.neverWrong_of_cert_enum (f := a.front) hc hroot0 ns hinst hcs ?_
    intro c' hc'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hc'
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs hcs i c' hi
    obtain ⟨hl, t, hv, -, -⟩ := hall c' s lv i ty hd
    refine ⟨hl, ?_⟩
    show a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked) (.con c' [] [] [])) ≠ none
    rw [hv]
    exact Option.some_ne_none _

private theorem shipped_rc_neverWrong_of_groundShapeR {r : EnvReading}
    {rc : Recheck.RcReplay.Artifact} {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkR r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (rc.front.view 0) target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOk rc.front.src sc = true) {root : CId} {res : FoTy}
    (hroot : rc.front.src.roots.head? = some (target, root))
    (hres : resTy rc.front.src root = some res)
    {ns : List Nat} (hs : shapeRootB rc.front.src sc root ns.length res = true) :
    NeverWrong rc.front.source (0, ns) := by
  have hroot0 : rc.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hsig := SrcShape.sigOk_of_cert hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hty := SrcShape.rc_tys_nat_of_resultTy (f := rc.front) hroot0 hs.2
    exact SrcShape.neverWrong_of_shape_view (sig := sc.sig) (view := rc.front.view)
      hsig hroot0 ns hs.1 (SrcShape.rc_view_nat_ok hty)
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine SrcShape.neverWrong_of_shape_view (sig := sc.sig) (view := rc.front.view)
      hsig hroot0 ns hinst ?_
    intro v hv
    obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
    have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
    subst hcsEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
    obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i ty hd
    show rc.front.view 0 (obsOf (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (.con c' ls [] [])) ≠ none
    rw [obsOf_con hl, hvt]
    exact Option.some_ne_none _

/-! ## The array route (IxMP lane R, E7) -/

/-- Decomposition of an accepting `verifySoundShippedA` run. -/
theorem verifySoundShippedA_ok {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)} {m : QualityMetrics}
    (h : verifySoundShippedA claim r core payload shipped cfg P cert sc κ Sl Inst = some m) :
    X86.Exe.Cert.checkTrailer core payload shipped = true ∧
    ∃ (rep : Replayed) (inp' : X86.Exe.Input) (ce : X86.Exe.Certified inp'),
      replayOne cfg P cert = some rep ∧
      Exe.build rep.artifact claim.layout = .ok ⟨inp', ce⟩ ∧
      ce.bytes = core ∧
      SrcShape.certOkT rep.src sc = true ∧
      groundShapePredA claim r sc κ Sl Inst rep.src rep.checked rep.ann rep.view0 = true ∧
      MetricsMatch rep.artifact core m := by
  unfold verifySoundShippedA at h
  cases hchk : X86.Exe.Cert.checkTrailer core payload shipped with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    cases hrep : replayOne cfg P cert with
    | none => simp [hrep] at h
    | some rep =>
      simp only [hrep] at h
      cases hb : buildExeK rep.artifact claim.layout with
      | none => simp [hb] at h
      | some built =>
        obtain ⟨inp', ce⟩ := built
        simp only [hb] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h
          simp only [Bool.and_eq_true, X86.ELF.bytesEq_eq, beq_iff_eq] at hcond
          obtain ⟨⟨hbytes, hshape⟩, hground⟩ := hcond
          have htier : rep.policyTier = 0 ∨ rep.policyTier = 1 := by
            cases rep <;> simp [Replayed.policyTier]
          exact ⟨rep, inp', ce, rfl, buildExeK_to_build hb, hbytes.symm, hshape, hground,
            ⟨rep.policyTier, htier, by rw [← h, hbytes]⟩⟩
        · cases h

private theorem shipped_recheck_arityS {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {a : Recheck.Artifact} (h : Recheck.run cfg P c = .ok a)
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r a.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  obtain ⟨f, -, hsrc, -, -, -, -, -, -, -, hroots⟩ := Recheck.run_runLir h
  rw [hroots, List.head?_eq_getElem?] at hahead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hahead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [hsrc, List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : a.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

private theorem shipped_rc_recheck_arityS {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {rc : Recheck.RcReplay.Artifact}
    (h : Recheck.RcReplay.runUnified cfg P c = .ok rc)
    {a' : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a')
    {layout : X86.Exe.Layout} {inp : X86.Exe.Input} {ce : X86.Exe.Certified inp}
    (hb : IxCC.Exe.build a' layout = .ok ⟨inp, ce⟩)
    {claim : Claim} {r : EnvReading} {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} r rc.front.src I view claim.target claim.abi) :
    claim.abi.arity = inp.arity := by
  obtain ⟨hsrc', hroots'⟩ := shipped_rc_toRecheck_fields hto
  obtain ⟨rt, hf, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  obtain ⟨hahead, -, hnat, -⟩ := IxCC.Exe.Plain.fragment_spec hf
  rw [hroots'] at hahead
  rw [hsrc'] at hnat
  have hhead : rc.roots.head? = some rt := hahead
  rw [Recheck.RcReplay.runUnified_roots h, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, -⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  obtain ⟨κ, root, res, hroot, -, -, hparams, -, -⟩ := hok
  rw [List.head?_eq_getElem?, hsrc0] at hroot
  simp only [Option.some.injEq, Prod.mk.injEq] at hroot
  obtain ⟨-, hrc⟩ := hroot
  subst hrc
  have harity : inp.arity = rt.params := by rw [hinp]
  rw [harity]
  unfold CompileClaim.rootParamsAllNat at hnat
  cases hd : rc.front.src.decl? rt.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    simp [Abi.arity, hparams, arityOf, hd, hnat.1.2]

/-- `NeverStuck` at root 0 from the shape decision with arrays and the root's shape (immortal and
zero-RC front). -/
private theorem shipped_neverStuck_of_groundShapeS {r : EnvReading} {a : Recheck.Artifact}
    {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkS.{u} r a.src (Lam.Erase.Input.ofProgram a.src a.checked) (a.front.view 0)
      target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOkT a.src sc = true) {root : CId} {res : FoTy}
    (hroot : a.src.roots.head? = some (target, root)) (hres : resTy a.src root = some res)
    {ns : List Nat} (hs : shapeRootB a.src sc root ns.length res = true) :
    NeverStuck a.front.source (0, ns) := by
  have hroot0 : a.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hsig := SrcShape.sigOkT_of_certT hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact SrcShape.neverStuck_of_checkT (view := a.front.view) hc hroot0 ns hs.1
      (SrcShape.view_nat_okT (.inr (SrcShape.tys_nat_of_resultTy hroot0 hs.2)))
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨κ, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine SrcShape.neverStuck_of_checkT (view := a.front.view) hc hroot0 ns hinst ?_
    intro v hv
    obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
    have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
    subst hcsEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
    obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i ty hd
    show a.front.view 0 (obsOf (Lam.Erase.Input.ofProgram a.src a.checked)
      (.con c' ls [] [])) ≠ none
    rw [obsOf_con hl, hvt]
    exact Option.some_ne_none _

/-- `NeverStuck` at root 0 from the shape decision with arrays (reference-counted front). -/
private theorem shipped_rc_neverStuck_of_groundShapeS {r : EnvReading}
    {rc : Recheck.RcReplay.Artifact} {target : Ixon.Address} {abi : Abi}
    (hok : GroundOkS.{u} r rc.front.src (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (rc.front.view 0) target abi)
    {sc : SrcShape.Cert} (hc : SrcShape.certOkT rc.front.src sc = true) {root : CId} {res : FoTy}
    (hroot : rc.front.src.roots.head? = some (target, root))
    (hres : resTy rc.front.src root = some res)
    {ns : List Nat} (hs : shapeRootB rc.front.src sc root ns.length res = true) :
    NeverStuck rc.front.source (0, ns) := by
  have hroot0 : rc.front.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  have hsig := SrcShape.sigOkT_of_certT hc
  cases res with
  | nat =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    have hty := SrcShape.rc_tys_nat_of_resultTy (f := rc.front) hroot0 hs.2
    refine SrcShape.neverStuck_of_checkT (view := rc.front.view) hc hroot0 ns hs.1 fun v hv => ?_
    obtain ⟨n, rfl⟩ := hv.nat_inv
    exact SrcShape.rc_view_nat_ok (sig := sc.sig) hty (.lit n) .lit
  | enum D =>
    simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨hinst, hB⟩ := hs
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
    obtain ⟨κ, root', res', hroot', hres', -, -, -, hRes⟩ := hok
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    rw [hrr, hres] at hres'
    have hD : FoTy.enum D = res' := Option.some.inj hres'
    subst hD
    obtain ⟨addrs, -, -, hall⟩ := hRes
    refine SrcShape.neverStuck_of_checkT (view := rc.front.view) hc hroot0 ns hinst ?_
    intro v hv
    obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
    have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
    subst hcsEq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
    obtain ⟨s, lv, ty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
    obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i ty hd
    show rc.front.view 0 (obsOf (Lam.Erase.Input.ofProgram rc.front.src rc.front.checked)
      (.con c' ls [] [])) ≠ none
    rw [obsOf_con hl, hvt]
    exact Option.some_ne_none _

/-- **The array route's shipped-file soundness**: what `verifySoundShipped_tier12Core` concludes,
from an accepting `verifySoundShippedA` run (`NeverStuck` from `certOkT`, the grounding from
`GroundOkRA` through `GroundOkS`, `Tier1OnFile ∧ Tier2` from `tier12_shippedTS`). -/
theorem verifySoundShippedA_tier12Core
    {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShippedA claim r core payload shipped cfg P cert sc κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    Tier1OnFile.{u} claim r shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some (Ixon.Address.blake3Pure core) ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨hchk, rep, inp', ce, hrep, hb, hbytes, hcertOk, hground, hmetrics⟩ :=
    verifySoundShippedA_ok h
  unfold groundShapePredA at hground
  simp only [Bool.and_eq_true] at hground
  obtain ⟨hgA, hsh⟩ := hground
  obtain ⟨hokA, root, res, hroot, hres⟩ := groundPredA_sound hgA
  have hok := GroundOkRA.toS.{u} hokA
  have hshapeRoot : shapeRootB rep.src sc root (arityOf rep.src root) res = true := by
    rw [hroot] at hsh
    dsimp only at hsh
    rw [hres] at hsh
    exact hsh
  have hkey : r.keyAt claim.target ≠ none := by
    obtain ⟨κ', root', res', -, -, hk, -⟩ := hok
    rw [hk]
    exact Option.some_ne_none _
  obtain ⟨rt, -, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  have hlayEq : inp'.layout = claim.layout := by rw [hinp]
  have hchkCe : checkTrailer ce.bytes payload shipped = true := by rw [hbytes]; exact hchk
  have hlay : LayoutIs claim shipped := layoutIs_trailer hlayEq ce hchkCe
  have hcoreHash : coreHashOf shipped = some (Ixon.Address.blake3Pure core) := by
    rw [← hbytes]
    exact coreHashOf_of_checkTrailer (coreElfHeaderOk_of_checked (Certified.checked ce)) hchkCe
  have htier12 : Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
    cases cert with
    | zero c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_zero hrep
      have harity := shipped_recheck_arityS hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.src root := by
          obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns) :=
        fun ns hns => shipped_neverStuck_of_groundShapeS hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
        fun ns hns => returnsCanon_of_shapeT hcertOk hroot hres (hsr ns hns)
      exact tier12_shippedTS hrun hb hchkCe hok harity hcanon hp
    | plainRc c =>
      obtain ⟨full, hrunRaw, rfl⟩ := replayOne_plainRc hrep
      obtain ⟨hrun, hto⟩ := Recheck.RcReplay.runRawFull_to_run hrunRaw
      have harity := shipped_rc_recheck_arityS hrun hto hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB full.artifact.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf full.artifact.front.src root := by
          obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity →
          NeverStuck full.artifact.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverStuck_of_groundShapeS hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity →
          ReturnsCanon full.artifact.front.src ns :=
        fun ns hns => returnsCanon_of_shapeT hcertOk hroot hres (hsr ns hns)
      exact Rc.tier12_shippedTS hrun hto hb hchkCe hok harity hcanon hp
    | opt c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_opt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
        exact Opt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns) :=
        fun ns hns => shipped_neverStuck_of_groundShapeS (a := a.toRecheckArtifact) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shapeT hcertOk hroot hres (hsr ns hns)
      exact Opt.tier12_shippedTS hrun hb hchkCe hok harity hcanon hp
    | rcOpt c =>
      obtain ⟨a, -, hrun, rfl⟩ := replayOne_rcOpt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
        exact RcOpt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, root', -, hroot', -, -, hparams, -, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverStuck a.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverStuck_of_groundShapeS
          (rc := { front := a.front, backend := a.backend, roots := a.roots }) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shapeT hcertOk hroot hres (hsr ns hns)
      exact RcOpt.tier12_shippedTS hrun hb hchkCe hok harity hcanon hp
  exact ⟨hkey, htier12.1, htier12.2, hlay, hcoreHash, rfl, rep, hrep, hmetrics⟩

/-- **What every accepting `verifySoundShipped` run has** (either route): the trailer, and a
replayed artifact whose certified rebuild is the core. -/
theorem verifySoundShipped_core {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)} {m : QualityMetrics}
    (h : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m) :
    X86.Exe.Cert.checkTrailer core payload shipped = true ∧
    ∃ (rep : Replayed) (inp' : X86.Exe.Input) (ce : X86.Exe.Certified inp'),
      replayOne cfg P cert = some rep ∧
      Exe.build rep.artifact claim.layout = .ok ⟨inp', ce⟩ ∧ ce.bytes = core := by
  unfold verifySoundShipped at h
  cases hbase : verifySoundShippedCore claim.layout core payload shipped cfg P cert sc
      (groundShapePred claim r sc κ Sl Inst) with
  | some m' =>
    obtain ⟨hchk, hcore⟩ := verifySoundShippedCore_ok hbase
    obtain ⟨rep, inp', ce, hrep, hb, hbytes, -⟩ := verifySoundCore_ok hcore
    exact ⟨hchk, rep, inp', ce, hrep, hb, hbytes⟩
  | none =>
    rw [hbase] at h
    obtain ⟨hchk, rep, inp', ce, hrep, hb, hbytes, -⟩ := verifySoundShippedA_ok h
    exact ⟨hchk, rep, inp', ce, hrep, hb, hbytes⟩

/-! ## Headline shipped-file soundness theorems -/

/-- The existing route's shipped-file soundness (the proof `verifySoundShipped_tier12Core` had
before the array route was added). -/
private theorem verifySoundShippedBase_tier12Core
    {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShippedCore claim.layout core payload shipped cfg P cert sc
      (groundShapePred claim r sc κ Sl Inst) = some m) :
    r.keyAt claim.target ≠ none ∧
    Tier1OnFile.{u} claim r shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some (Ixon.Address.blake3Pure core) ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨hchk, hcore⟩ := verifySoundShippedCore_ok h
  obtain ⟨rep, inp', ce, hrep, hb, hbytes, hcertOk, hground, -, hmetrics⟩ := verifySoundCore_ok hcore
  obtain ⟨hok, root, res, hroot, hres, hshapeRoot⟩ := groundShapePred_sound hground
  obtain ⟨rt, -, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  have hlayEq : inp'.layout = claim.layout := by rw [hinp]
  have hchkCe : checkTrailer ce.bytes payload shipped = true := by rw [hbytes]; exact hchk
  have hlay : LayoutIs claim shipped := layoutIs_trailer hlayEq ce hchkCe
  have hcoreHash : coreHashOf shipped = some (Ixon.Address.blake3Pure core) := by
    rw [← hbytes]
    exact coreHashOf_of_checkTrailer (coreElfHeaderOk_of_checked (Certified.checked ce)) hchkCe
  have hag := execAgree_trailer hchkCe
  have himg := execImage_trailer (Certified.checked ce) hchkCe
  have htier12 : Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
    cases cert with
    | zero c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_zero hrep
      have harity := shipped_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      refine ⟨?_, tier2_plain_shipped hrun hb hp hchkCe claim⟩
      intro args hargs s₀ hload σ hσ
      have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      obtain ⟨hcoreLoad, hargCore, heq⟩ :=
        loadedFile_trailer_to_core (Certified.checked ce) hchkCe hload
      have hout0 := IxCC.Exe.Plain.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ'
      have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw) hout0
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | plainRc c =>
      obtain ⟨full, hrunRaw, rfl⟩ := replayOne_plainRc hrep
      obtain ⟨hrun, hto⟩ := Recheck.RcReplay.runRawFull_to_run hrunRaw
      have harity := shipped_rc_recheck_arityR hrun hto hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB full.artifact.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf full.artifact.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity →
          NeverWrong full.artifact.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity →
          ReturnsCanon full.artifact.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      refine ⟨?_, Rc.tier2_plain_shipped hrun hto hb hp hchkCe claim⟩
      intro args hargs s₀ hload σ hσ
      have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      obtain ⟨hcoreLoad, hargCore, heq⟩ :=
        loadedFile_trailer_to_core (Certified.checked ce) hchkCe hload
      have hout0 := IxCC.Exe.Plain.Rc.plain_exe_trailer_sound hrun hto hb hag hargs hcoreLoad hargCore heq hσ'
      have hout := plainExeOutcome_mono (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw) hout0
      exact tier1Clauses_of_outcomeR (view := full.artifact.front.view) hok
        (viewNat_treeViewOf _ _ 0) harity hcanon hout
    | opt c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_opt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
        exact Opt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_neverWrong_of_groundShapeR (a := a.toRecheckArtifact) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      exact Opt.tier12_shipped hrun hb hchkCe hok harity hcanon hp
    | rcOpt c =>
      obtain ⟨a, -, hrun, rfl⟩ := replayOne_rcOpt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
        exact RcOpt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverWrong_of_groundShapeR
          (rc := { front := a.front, backend := a.backend, roots := a.roots }) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      exact RcOpt.tier12_shipped hrun hb hchkCe hok harity hcanon hp
  exact ⟨hok.target_key, htier12.1, htier12.2, hlay, hcoreHash, rfl, rep, hrep, hmetrics⟩

/-- **Reading-parametric shipped-file soundness** (covering BOTH `.zero` and
`.plainRc`, directly over disk bytes `shipped` with `LoadedFile shipped`,
`FileTrace shipped`, `FileRun shipped`, and `Kept shipped`), on either route: the existing one
(`verifySoundShippedBase_tier12Core`) and the array route (`verifySoundShippedA_tier12Core`). -/
theorem verifySoundShipped_tier12Core
    {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    Tier1OnFile.{u} claim r shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some (Ixon.Address.blake3Pure core) ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  unfold verifySoundShipped at h
  cases hbase : verifySoundShippedCore claim.layout core payload shipped cfg P cert sc
      (groundShapePred claim r sc κ Sl Inst) with
  | some m' =>
    rw [hbase] at h
    cases h
    exact verifySoundShippedBase_tier12Core hbase
  | none =>
    rw [hbase] at h
    exact verifySoundShippedA_tier12Core h

/-- **Headline shipped-file soundness theorem (`verifySoundShipped_sound`)**:
if `verifySoundShipped` accepts `(claim, r, core, payload, shipped, ...)` with
static quality metrics `m` (for EITHER `.zero` or `.plainRc`), and `r` reads
`envBytes` for `claim` with `HasModel r.kenv`, then directly on the shipped
trailered ELF64 bytes `shipped` on disk:
1. `Admits claim envBytes r`;
2. `Tier1 claim envBytes shipped` (stdout prefix + exit-0 exact rendering);
3. `Tier2 claim shipped` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`);
4. `LayoutIs claim shipped`;
5. `MetricsMatch rep.artifact core m` for the single replayed artifact `rep`. -/
theorem verifySoundShipped_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  obtain ⟨hkey, htier1, htier2, hlay, -, -, rep, hrep, hmetrics⟩ :=
    verifySoundShipped_tier12Core.{u} h
  obtain ⟨env, hdec, hroot, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hroot, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier1⟩, htier2, hlay, rep, hrep, hmetrics⟩

/-- Convenience corollary for `verifySoundShippedList`. -/
theorem verifySoundShippedList_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : List (CId × KKey)} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShippedList claim r core payload shipped cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m :=
  verifySoundShipped_sound h hread hmodel

/-- **`Claim.Binds` and `coreHashOf` from `verifySoundShipped`**: whenever the
core's BLAKE3 digest equals `claim.exeCore`, the shipped file satisfies
`claim.Binds shipped` and `coreHashOf shipped = some claim.exeCore`. -/
theorem verifySoundShipped_binds
    {claim : Claim} {r : EnvReading} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m)
    (hhash : Ixon.Address.blake3Pure core = claim.exeCore) :
    claim.Binds shipped ∧ coreHashOf shipped = some claim.exeCore := by
  obtain ⟨hchk, rep, inp', ce, -, -, hbytes⟩ := verifySoundShipped_core h
  have hchkCe : checkTrailer ce.bytes payload shipped = true := by rw [hbytes]; exact hchk
  have hhashCe : Ixon.Address.blake3Pure ce.bytes = claim.exeCore := by rw [hbytes]; exact hhash
  have hbinds : claim.Binds shipped := binds_of_checkTrailer (Certified.checked ce) hchkCe hhashCe
  have hch : coreHashOf shipped = some claim.exeCore := by
    rw [← hhashCe]
    exact coreHashOf_of_checkTrailer (coreElfHeaderOk_of_checked (Certified.checked ce)) hchkCe
  exact ⟨hbinds, hch⟩

/-- **Mode `0x02` shipped-file soundness theorem**: combines
`verifySoundShipped_sound` with exact `.ix.cert` mode `0x02` payload binding
(pinning `coreHashOf shipped = some p.coreHash`, `envelopeHashOf shipped`,
`claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, and `metrics`). -/
theorem verifySoundShippedMode02_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {p : CertMode02Payload} {m : QualityMetrics}
    (h : verifySoundShippedMode02 claim r core payload shipped cfg P cert sc κ Sl Inst = some (p, m))
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some p.coreHash ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    p.claimEnvAddr = claim.env ∧
    p.roleTableAddr = claim.roleTable ∧
    p.targetAddr = claim.target ∧
    p.layout = claim.layout ∧
    p.metrics = m ∧
    ∃ (rep : Replayed), replayOne cfg P cert = some rep ∧ MetricsMatch rep.artifact core m := by
  unfold verifySoundShippedMode02 at h
  cases hvs : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst with
  | none => rw [hvs] at h; cases h
  | some m' =>
    rw [hvs] at h
    dsimp only at h
    cases hdec : decodeMode02Payload payload with
    | error e => rw [hdec] at h; cases h
    | ok p' =>
      rw [hdec] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨⟨⟨hcoreH, henvA⟩, hroleA⟩, htgtA⟩, hstack⟩, hreg⟩, hmet⟩ := hcond
        have hlayEq : p'.layout = claim.layout := by
          cases hp : p'.layout; cases hc : claim.layout
          simp only [hp, hc] at hstack hreg
          rw [hstack, hreg]
        obtain ⟨hadm, htier1, htier2, hlay, rep, hrep, hmetrics⟩ :=
          verifySoundShipped_sound.{u} hvs hread hmodel
        obtain ⟨-, -, -, -, hch, henvH, -⟩ := verifySoundShipped_tier12Core.{u} hvs
        obtain ⟨hchk, -⟩ := verifySoundShipped_core hvs
        obtain ⟨-, hz, -, -, -, -⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer hchk)
        rw [hz] at hcoreH
        rw [← hcoreH] at hch
        exact ⟨hadm, htier1, htier2, hlay, hch, henvH, henvA, hroleA, htgtA, hlayEq, hmet,
          rep, hrep, hmetrics⟩
      · cases h

/-! ## Exact axiom fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Correct.coreElfHeaderOk_of_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.coreElfHeaderOk_of_checked

/-- info: 'IxCC.Correct.Rc.tier2_plain_shipped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.Rc.tier2_plain_shipped

/-- info: 'IxCC.Correct.verifySoundShipped_tier12Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShipped_tier12Core

/-- info: 'IxCC.Correct.verifySoundShipped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShipped_sound

/-- info: 'IxCC.Correct.verifySoundShippedList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedList_sound

/-- info: 'IxCC.Correct.verifySoundShipped_binds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShipped_binds

/-- info: 'IxCC.Correct.verifySoundShippedMode02_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedMode02_sound

/-- info: 'IxCC.Correct.verifySoundShippedA_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedA_ok

/-- info: 'IxCC.Correct.verifySoundShippedA_tier12Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedA_tier12Core

/-- info: 'IxCC.Correct.verifySoundShipped_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShipped_core

/-! ## Upgraded `FoTyExt` Shipped-File & Mode `0x02` Soundness Verifiers -/

/-- **`FoTyExt`-upgraded shipped-file soundness verifier**: checks deterministic
`.ix.cert` trailer assembly (`checkTrailer`) and runs `verifySoundExt`
(backed by `RootCheckExt.rootCheckExt` over `FoTyExt`). -/
def verifySoundShippedExt
    (claim : Claim)
    (r : EnvReading)
    (sch : ExtSchema)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option QualityMetrics :=
  verifySoundShippedCore claim.layout core payload shipped cfg P cert sc
    (groundShapePredExt claim r sch sc κ Sl Inst)

/-- **`FoTyExt`-upgraded Mode `0x02` shipped-file soundness verifier**: delegates
to production `IxCC.verifySoundShippedMode02Core` with `groundShapePredExt`
(binding `decodeMode02Payload`, `coreHash`, `claimEnvAddr`, `roleTableAddr`,
`targetAddr`, `layout`, `metrics`, and `RootCheckExt.FoTyExt`). -/
def verifySoundShippedMode02Ext
    (claim : Claim)
    (r : EnvReading)
    (sch : ExtSchema)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels)) :
    Option (CertMode02Payload × QualityMetrics) :=
  verifySoundShippedMode02Core claim.layout claim.env claim.roleTable claim.target
    core payload shipped cfg P cert sc
    (groundShapePredExt claim r sch sc κ Sl Inst)

theorem verifySoundShippedExt_tier12Core
    {claim : Claim} {r : EnvReading} {sch : ExtSchema} {core payload shipped : ByteArray}
    {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShippedExt claim r sch core payload shipped cfg P cert sc κ Sl Inst = some m) :
    r.keyAt claim.target ≠ none ∧
    Tier1OnFile.{u} claim r shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some (Ixon.Address.blake3Pure core) ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      ∃ (root : CId) (res : FoTy),
        rep.src.roots.head? = some (claim.target, root) ∧
        GroundOkExtR r rep.src sch claim.target
          (List.replicate (arityOf rep.src root) FoTyExt.nat) res.toExt := by
  obtain ⟨hchk, hcore⟩ := verifySoundShippedCore_ok h
  obtain ⟨rep, inp', ce, hrep, hb, hbytes, hcertOk, hground, -, hmetrics⟩ := verifySoundCore_ok hcore
  obtain ⟨hok, root, res, hroot, hres, hshapeRoot, hExt⟩ := groundShapePredExt_sound hground
  obtain ⟨rt, -, hinp⟩ := IxCC.Exe.Plain.build_spec hb
  have hlayEq : inp'.layout = claim.layout := by rw [hinp]
  have hchkCe : checkTrailer ce.bytes payload shipped = true := by rw [hbytes]; exact hchk
  have hlay : LayoutIs claim shipped := layoutIs_trailer hlayEq ce hchkCe
  have hcoreHash : coreHashOf shipped = some (Ixon.Address.blake3Pure core) := by
    rw [← hbytes]
    exact coreHashOf_of_checkTrailer (coreElfHeaderOk_of_checked (Certified.checked ce)) hchkCe
  have hag := execAgree_trailer hchkCe
  have himg := execImage_trailer (Certified.checked ce) hchkCe
  have htier12 : Tier1OnFile.{u} claim r shipped ∧ Tier2 claim shipped := by
    cases cert with
    | zero c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_zero hrep
      have harity := shipped_recheck_arityR hrun hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      refine ⟨?_, tier2_plain_shipped hrun hb hp hchkCe claim⟩
      intro args hargs s₀ hload σ hσ
      have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      obtain ⟨hcoreLoad, hargCore, heq⟩ :=
        loadedFile_trailer_to_core (Certified.checked ce) hchkCe hload
      have hout0 := IxCC.Exe.Plain.plain_exe_trailer_sound hrun hb hag hargs hcoreLoad hargCore heq hσ'
      have hout := plainExeOutcome_mono (fun ns hlen hgw => not_goesWrong_iff.mpr (hp ns hlen) hgw) hout0
      exact tier1Clauses_of_outcomeR (view := a.front.view) hok (viewNat_viewOf _ _ 0) harity
        hcanon hout
    | plainRc c =>
      obtain ⟨full, hrunRaw, rfl⟩ := replayOne_plainRc hrep
      obtain ⟨hrun, hto⟩ := Recheck.RcReplay.runRawFull_to_run hrunRaw
      have harity := shipped_rc_recheck_arityR hrun hto hb hok
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB full.artifact.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf full.artifact.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity →
          NeverWrong full.artifact.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverWrong_of_groundShapeR hok hcertOk hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity →
          ReturnsCanon full.artifact.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      refine ⟨?_, Rc.tier2_plain_shipped hrun hto hb hp hchkCe claim⟩
      intro args hargs s₀ hload σ hσ
      have hσ' : Trace (shipped.extract 0 (alignUp ce.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      obtain ⟨hcoreLoad, hargCore, heq⟩ :=
        loadedFile_trailer_to_core (Certified.checked ce) hchkCe hload
      have hout0 := IxCC.Exe.Plain.Rc.plain_exe_trailer_sound hrun hto hb hag hargs hcoreLoad hargCore heq hσ'
      have hout := plainExeOutcome_mono (fun ns hlen hgw => rc_not_goesWrong_iff.mpr (hp ns hlen) hgw) hout0
      exact tier1Clauses_of_outcomeR (view := full.artifact.front.view) hok
        (viewNat_treeViewOf _ _ 0) harity hcanon hout
    | opt c =>
      obtain ⟨a, hrun, rfl⟩ := replayOne_opt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
        exact Opt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_neverWrong_of_groundShapeR (a := a.toRecheckArtifact) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      exact Opt.tier12_shipped hrun hb hchkCe hok harity hcanon hp
    | rcOpt c =>
      obtain ⟨a, -, hrun, rfl⟩ := replayOne_rcOpt hrep
      have harity : claim.abi.arity = inp'.arity := by
        obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
        exact RcOpt.abi_arity hrun hb hroot' hparams
      have hsr : ∀ ns : List Nat, ns.length = inp'.arity →
          shapeRootB a.front.src sc root ns.length res = true := fun ns hns => by
        have hlen : ns.length = arityOf a.front.src root := by
          obtain ⟨-, -, -, -, -, root', -, hroot', -, -, hparams, -⟩ := hok
          have hrr := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
          rw [hns, ← harity]
          simp [Abi.arity, hparams, hrr, Replayed.src]
        rw [hlen]; exact hshapeRoot
      have hp : ∀ ns : List Nat, ns.length = inp'.arity → NeverWrong a.front.source (0, ns) :=
        fun ns hns => shipped_rc_neverWrong_of_groundShapeR
          (rc := { front := a.front, backend := a.backend, roots := a.roots }) hok hcertOk
          hroot hres (hsr ns hns)
      have hcanon : ∀ ns : List Nat, ns.length = inp'.arity → ReturnsCanon a.front.src ns :=
        fun ns hns => returnsCanon_of_shape hcertOk hroot hres (hsr ns hns)
      exact RcOpt.tier12_shipped hrun hb hchkCe hok harity hcanon hp
  exact ⟨hok.target_key, htier12.1, htier12.2, hlay, hcoreHash, rfl,
    rep, hrep, hmetrics, root, res, hroot, hExt⟩

/-- **Headline `FoTyExt` shipped-file soundness theorem (`verifySoundShippedExt_sound`)**. -/
theorem verifySoundShippedExt_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {sch : ExtSchema} {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {m : QualityMetrics}
    (h : verifySoundShippedExt claim r sch core payload shipped cfg P cert sc κ Sl Inst = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      ∃ (root : CId) (res : FoTy),
        rep.src.roots.head? = some (claim.target, root) ∧
        GroundOkExtR r rep.src sch claim.target
          (List.replicate (arityOf rep.src root) FoTyExt.nat) res.toExt := by
  obtain ⟨hkey, htier1, htier2, hlay, -, -, rep, hrep, hmetrics, root, res, hroot, hExt⟩ :=
    verifySoundShippedExt_tier12Core.{u} h
  obtain ⟨env, hdec, hrootE, hrole, hre⟩ := hread
  have hadmits : Admits.{u} claim envBytes r := ⟨env, hdec, hrootE, hrole, hre, hmodel, hkey⟩
  exact ⟨hadmits, ⟨r, hadmits, htier1⟩, htier2, hlay, rep, hrep, hmetrics, root, res, hroot, hExt⟩

/-- **Headline `FoTyExt` Mode `0x02` shipped-file soundness theorem
(`verifySoundShippedMode02Ext_sound`)**. -/
theorem verifySoundShippedMode02Ext_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {sch : ExtSchema} {cfg : Recheck.Config} {P : Src.Program} {cert : ZeroOrRcRawCert}
    {sc : SrcShape.Cert} {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {p : CertMode02Payload} {m : QualityMetrics}
    (h : verifySoundShippedMode02Ext claim r sch core payload shipped cfg P cert sc κ Sl Inst =
      some (p, m))
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some p.coreHash ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    p.claimEnvAddr = claim.env ∧
    p.roleTableAddr = claim.roleTable ∧
    p.targetAddr = claim.target ∧
    p.layout = claim.layout ∧
    p.metrics = m ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      ∃ (root : CId) (res : FoTy),
        rep.src.roots.head? = some (claim.target, root) ∧
        GroundOkExtR r rep.src sch claim.target
          (List.replicate (arityOf rep.src root) FoTyExt.nat) res.toExt := by
  obtain ⟨hvs, _, hhdr⟩ := verifySoundShippedMode02Core_ok h
  obtain ⟨hcoreH, henvA, hroleA, htgtA, hlayEq, hmet⟩ := checkMode02Header_ok hhdr
  obtain ⟨hadm, htier1, htier2, hlay, rep, hrep, hmetrics, root, res, hroot, hExt⟩ :=
    verifySoundShippedExt_sound.{u} hvs hread hmodel
  obtain ⟨-, -, -, -, hch, henvH, -⟩ := verifySoundShippedExt_tier12Core.{u} hvs
  obtain ⟨hchk, -⟩ := verifySoundShippedCore_ok hvs
  obtain ⟨-, hz, -, -, -, -⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer hchk)
  rw [hz] at hcoreH
  rw [← hcoreH] at hch
  exact ⟨hadm, htier1, htier2, hlay, hch, henvH, henvA, hroleA, htgtA, hlayEq, hmet,
    rep, hrep, hmetrics, root, res, hroot, hExt⟩

/-- info: 'IxCC.Correct.verifySoundShippedExt_tier12Core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedExt_tier12Core

/-- info: 'IxCC.Correct.verifySoundShippedExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedExt_sound

/-- info: 'IxCC.Correct.verifySoundShippedMode02Ext_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedMode02Ext_sound

/-! ## `DefAsserts`-enforcing shipped-file soundness verifiers (`verifySoundShippedWithAsserts`) -/

/-- **Array-route shipped-file verifier with `DefAsserts` enforcement**: mirrors
`verifySoundShippedA` while additionally checking `rep.checkDefAsserts rd witness? = .ok ()`
across all 4 certificate forms (`.zero`, `.plainRc`, `.opt`, `.rcOpt`). -/
def verifySoundShippedAWithAsserts (claim : Claim) (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert) (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Option QualityMetrics :=
  if X86.Exe.Cert.checkTrailer core payload shipped then
    match replayOne cfg P cert with
    | none => none
    | some rep =>
      match rep.checkDefAsserts rd witness? with
      | .error _ => none
      | .ok () =>
        match buildExeK rep.artifact claim.layout with
        | none => none
        | some ⟨_, ce⟩ =>
          if X86.ELF.bytesEq core ce.bytes &&
             SrcShape.certOkT rep.src sc &&
             groundShapePredA claim r sc κ Sl Inst rep.src rep.checked rep.ann rep.view0 then
            some (computeQualityMetrics rep.artifact ce.bytes rep.policyTier)
          else none
  else none

theorem verifySoundShippedAWithAsserts_ok {claim : Claim} {r : EnvReading}
    {core payload shipped : ByteArray} {cfg : Recheck.Config} {P : Src.Program}
    {rd : Src.KernelFront.Reading} {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {witness? : Option Recheck.DefAsserts.StackWitness} {m : QualityMetrics}
    (h : verifySoundShippedAWithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst
      witness? = some m) :
    verifySoundShippedA claim r core payload shipped cfg P cert sc κ Sl Inst = some m ∧
    ∃ rep, replayOne cfg P cert = some rep ∧ rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundShippedAWithAsserts at h
  cases hchk : X86.Exe.Cert.checkTrailer core payload shipped with
  | false => simp [hchk] at h
  | true =>
    simp only [hchk, ↓reduceIte] at h
    cases hrep : replayOne cfg P cert with
    | none => simp [hrep] at h
    | some rep =>
      simp only [hrep] at h
      cases hda : rep.checkDefAsserts rd witness? with
      | error e => simp [hda] at h
      | ok u =>
        cases u
        simp only [hda] at h
        exact ⟨by unfold verifySoundShippedA; simp only [hchk, ↓reduceIte, hrep]; exact h, rep, rfl, hda⟩

/-- **Shipped-file soundness verifier with `DefAsserts` enforcement** across BOTH
routes (scalar `certOk` and array `certOkT`) and ALL 4 certificate forms
(`.zero`, `.plainRc`, `.opt`, `.rcOpt`). -/
def verifySoundShippedWithAsserts
    (claim : Claim)
    (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Option QualityMetrics :=
  match verifySoundShippedCoreWithAsserts claim.layout core payload shipped cfg P rd cert sc
      (groundShapePred claim r sc κ Sl Inst) witness? with
  | some m => some m
  | none =>
    verifySoundShippedAWithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst witness?

/-- **Mode `0x02` shipped-file soundness verifier with `DefAsserts` enforcement**. -/
def verifySoundShippedMode02WithAsserts
    (claim : Claim)
    (r : EnvReading)
    (core payload shipped : ByteArray)
    (cfg : Recheck.Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (cert : ZeroOrRcRawCert)
    (sc : SrcShape.Cert)
    (κ : Src.NatMap KKey) (Sl : List CId) (Inst : List (CId × Levels))
    (witness? : Option Recheck.DefAsserts.StackWitness := none) :
    Option (CertMode02Payload × QualityMetrics) :=
  match verifySoundShippedWithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst
      witness? with
  | none => none
  | some m =>
    match decodeMode02Payload payload with
    | .error _ => none
    | .ok p =>
      if p.coreHash == Ixon.Address.blake3Pure (zeroShdr core) &&
         p.claimEnvAddr == claim.env &&
         p.roleTableAddr == claim.roleTable &&
         p.targetAddr == claim.target &&
         p.layout.stack == claim.layout.stack &&
         p.layout.region == claim.layout.region &&
         p.metrics == m then
        some (p, m)
      else none

/-- **Headline shipped-file soundness with `DefAsserts` enforcement** across all 4
routes (`.zero`, `.plainRc`, `.opt`, `.rcOpt`) and both scalar & array disciplines. -/
theorem verifySoundShippedWithAsserts_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {witness? : Option Recheck.DefAsserts.StackWitness} {m : QualityMetrics}
    (h : verifySoundShippedWithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst
      witness? = some m)
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundShippedWithAsserts at h
  cases hbase : verifySoundShippedCoreWithAsserts claim.layout core payload shipped cfg P rd cert sc
      (groundShapePred claim r sc κ Sl Inst) witness? with
  | some m' =>
    rw [hbase] at h
    cases h
    obtain ⟨hship, rep, hrep, hda⟩ := verifySoundShippedCoreWithAsserts_ok hbase
    have hvs : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst = some m := by
      unfold verifySoundShipped; rw [hship]
    obtain ⟨hadm, htier1, htier2, hlay, rep', hrep', hmet⟩ :=
      verifySoundShipped_sound.{u} hvs hread hmodel
    have hEq : rep' = rep := Option.some.inj (hrep'.symm.trans hrep)
    subst hEq
    exact ⟨hadm, htier1, htier2, hlay, rep', hrep', hmet, hda⟩
  | none =>
    rw [hbase] at h
    obtain ⟨hA, rep, hrep, hda⟩ := verifySoundShippedAWithAsserts_ok h
    obtain ⟨hkey, htier1, htier2, hlay, -, -, rep', hrep', hmet⟩ :=
      verifySoundShippedA_tier12Core.{u} hA
    obtain ⟨env, hdec, hrootE, hrole, hre⟩ := hread
    have hadm : Admits.{u} claim envBytes r := ⟨env, hdec, hrootE, hrole, hre, hmodel, hkey⟩
    have hEq : rep' = rep := Option.some.inj (hrep'.symm.trans hrep)
    subst hEq
    exact ⟨hadm, ⟨r, hadm, htier1⟩, htier2, hlay, rep', hrep', hmet, hda⟩

/-- **Mode `0x02` shipped-file soundness with `DefAsserts` enforcement**. -/
theorem verifySoundShippedMode02WithAsserts_sound
    {claim : Claim} {envBytes core payload shipped : ByteArray} {r : EnvReading}
    {cfg : Recheck.Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {cert : ZeroOrRcRawCert} {sc : SrcShape.Cert}
    {κ : Src.NatMap KKey} {Sl : List CId} {Inst : List (CId × Levels)}
    {witness? : Option Recheck.DefAsserts.StackWitness}
    {p : CertMode02Payload} {m : QualityMetrics}
    (h : verifySoundShippedMode02WithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst
      witness? = some (p, m))
    (hread : ReadsClaim claim envBytes r)
    (hmodel : HasModel.{u} r.kenv) :
    Admits.{u} claim envBytes r ∧
    Tier1.{u} claim envBytes shipped ∧
    Tier2 claim shipped ∧
    LayoutIs claim shipped ∧
    coreHashOf shipped = some p.coreHash ∧
    envelopeHashOf shipped = Ixon.Address.blake3Pure shipped ∧
    p.claimEnvAddr = claim.env ∧
    p.roleTableAddr = claim.roleTable ∧
    p.targetAddr = claim.target ∧
    p.layout = claim.layout ∧
    p.metrics = m ∧
    ∃ (rep : Replayed),
      replayOne cfg P cert = some rep ∧
      MetricsMatch rep.artifact core m ∧
      rep.checkDefAsserts rd witness? = .ok () := by
  unfold verifySoundShippedMode02WithAsserts at h
  cases hvs : verifySoundShippedWithAsserts claim r core payload shipped cfg P rd cert sc κ Sl Inst
      witness? with
  | none => rw [hvs] at h; cases h
  | some m' =>
    rw [hvs] at h
    dsimp only at h
    cases hdec : decodeMode02Payload payload with
    | error e => rw [hdec] at h; cases h
    | ok p' =>
      rw [hdec] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨⟨⟨hcoreH, henvA⟩, hroleA⟩, htgtA⟩, hstack⟩, hreg⟩, hmet⟩ := hcond
        have hlayEq : p'.layout = claim.layout := by
          cases hp : p'.layout; cases hc : claim.layout
          simp only [hp, hc] at hstack hreg
          rw [hstack, hreg]
        obtain ⟨hadm, htier1, htier2, hlay, rep, hrep, hmetrics, hda⟩ :=
          verifySoundShippedWithAsserts_sound.{u} hvs hread hmodel
        have hch : coreHashOf shipped = some p'.coreHash := by
          unfold verifySoundShippedWithAsserts at hvs
          cases hbase : verifySoundShippedCoreWithAsserts claim.layout core payload shipped cfg P rd
              cert sc (groundShapePred claim r sc κ Sl Inst) witness? with
          | some m0 =>
            rw [hbase] at hvs; cases hvs
            obtain ⟨hship, -⟩ := verifySoundShippedCoreWithAsserts_ok hbase
            have hvs0 : verifySoundShipped claim r core payload shipped cfg P cert sc κ Sl Inst =
                some m' := by unfold verifySoundShipped; rw [hship]
            obtain ⟨-, -, -, -, hch0, -, -⟩ := verifySoundShipped_tier12Core.{u} hvs0
            obtain ⟨hchk, -⟩ := verifySoundShipped_core hvs0
            obtain ⟨-, hz, -, -, -, -⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer hchk)
            rw [hz] at hcoreH; rw [hcoreH]; exact hch0
          | none =>
            rw [hbase] at hvs
            obtain ⟨hA, -⟩ := verifySoundShippedAWithAsserts_ok hvs
            obtain ⟨-, -, -, -, hch0, -, -⟩ := verifySoundShippedA_tier12Core.{u} hA
            obtain ⟨hchk, -⟩ := verifySoundShippedA_ok hA
            obtain ⟨-, hz, -, -, -, -⟩ := attachTrailer_parts (checkTrailer_eq_attachTrailer hchk)
            rw [hz] at hcoreH; rw [hcoreH]; exact hch0
        exact ⟨hadm, htier1, htier2, hlay, hch, rfl, henvA, hroleA, htgtA, hlayEq, hmet,
          rep, hrep, hmetrics, hda⟩
      · cases h

/-- info: 'IxCC.Correct.verifySoundShippedWithAsserts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedWithAsserts_sound

/-- info: 'IxCC.Correct.verifySoundShippedMode02WithAsserts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifySoundShippedMode02WithAsserts_sound

end IxCC.Correct
