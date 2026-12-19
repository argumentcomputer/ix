import IxCCCorrect.GroundArrayLT
import IxCCCorrect.ScalarNoTrap
import IxCCCorrect.GroundShape
import IxCCCorrect.VerifySoundShipped
import IxCC.Exe.CertShaped

/-!
# A grounded executable never traps (`IxCCCorrect.TrapFreeB`)

The grounded level's hooks on the array routes run the trap-free check on a second kernel `k'` (in
production: the acceptance of the closure with the in-range record added, `trapFreeKernel`) next
to the array grounding on the claim's kernel `k`. Both checks read the same source program,
certificate and target, so the root is the same: the first root of the source, at the target.
`groundShapeCheckSrcATB_sound` and `groundShapeCheckStdinATB_sound` give the claim's array
grounding on `k` unchanged, and that root never traps; every hypothesis of the never-trap theorems
is discharged from `k'` alone, and the statements hold for every `k'`, so nothing about how `k'`
was built is assumed.

`NeverTraps limits bytes v` is the shipped file's statement: the core image the trailer carries
is the build of an artifact a certificate replays from the program ingested from the claim's
environment, and the first root of the artifact's source, the claim's target, never traps at any
clock, on `Nat` literals of its arity (a plain executable) or on the `ByteArray` value of any byte
string (a standard-input executable). Each grounded verifier establishes it:
`neverTraps_of_verifyExeBytesGrounded` (the scalar route, whose shape check already excludes a
trap), `neverTraps_of_verifyExeBytesGroundedAT` (the array route) and
`neverTraps_of_verifyExeBytesGroundedBytes` (standard input).
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Value Program CId)

universe u

/-! ## The two-kernel checks -/

/-- **Soundness of the two-kernel trap-free check.** -/
theorem groundShapeCheckSrcATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckSrcATB k k' src checked ann view sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf src root →
        ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold groundShapeCheckSrcATB at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckSrcAT_noTrap hT V⟩

/-- **Soundness of the two-kernel trap-free check on a standard-input root.** -/
theorem groundShapeCheckStdinATB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {thm : Ixon.Address} {target : Ixon.Address}
    {abi : Abi}
    (h : groundShapeCheckStdinATB k k' src checked ann view ids sc thm target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi ∧
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ (bs : List UInt8) (vBa : Value),
        Recheck.srcByteArray? src ids (.val (.irr (some (.const ids.u8Ind [])) [] []))
          (.val (.irr (some (.const ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run src fuel root [vBa] ≠ .trap := by
  unfold groundShapeCheckStdinATB at h
  cases hA : groundShapeCheckStdinA k src checked ann view ids sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    cases hT : groundShapeCheckStdinAT k' src checked ann view ids sc (ltKeysOf src thm)
        target with
    | error e => rw [hT] at h; cases h
    | ok abiT =>
      rw [hT] at h
      cases h
      exact ⟨rfl, groundShapeCheckStdinAT_noTrap hT V⟩

/-- The zero-RC / immortal trap-free hook's acceptance: the artifact's root never traps. -/
theorem trapFreeZ_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.Cert} {a : Recheck.Artifact} {sc : SrcShape.Cert} {target : Ixon.Address}
    {abi : Abi} (h : trapFreeZ record thm inp c a sc target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, a.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf a.src root →
        ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold trapFreeZ at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' a.src a.checked c.relevance (a.front.view 0) sc
        thm target = .ok abi := h
    exact (groundShapeCheckSrcATB_sound h' V).2

/-- The plain-RC front trap-free hook's acceptance: the front's root never traps. -/
theorem trapFreeRcF_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert}
    {target : Ixon.Address} {abi : Abi} (h : trapFreeRcF record thm inp c f sc target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, f.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf f.src root →
        ∀ fuel, IxCC.Src.run f.src fuel root (ns.map Value.lit) ≠ .trap := by
  unfold trapFreeRcF at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' f.src f.checked c.base.relevance (f.view 0) sc
        thm target = .ok abi := h
    exact (groundShapeCheckSrcATB_sound h' V).2

/-- The standard-input trap-free hook's acceptance: the root never traps on any byte string. -/
theorem trapFreeStdin_noTrap {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : trapFreeStdin record thm inp src checked ann view ids sc target = .ok abi)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    ∃ root, src.roots.head? = some (target, root) ∧
      ∀ (bs : List UInt8) (vBa : Value),
        Recheck.srcByteArray? src ids (.val (.irr (some (.const ids.u8Ind [])) [] []))
          (.val (.irr (some (.const ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run src fuel root [vBa] ≠ .trap := by
  unfold trapFreeStdin at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckStdinATB inp.kernel k' src checked ann view ids sc thm target =
        .ok abi := h
    exact (groundShapeCheckStdinATB_sound h' V).2

/-- **The array route's grounded verifier path** (`verify-exe`): when
`verifyExeBytesGroundedAT` accepts an executable, its trailer, claim, ingress, trailer re-assembly,
trap-allowing shape check and core are those of `verifyExeBytesGroundedWith_sound`, the artifact
`a` is replayed from the input by the embedded certificate on one of the four certificate routes,
and the source program of `a` never traps at its root (the claim's target), on `Nat` literals of
the root's arity, at any clock: `groundShapeCheckSrcATB_sound` applied to the verifier's own
replayed artifact and kernels. -/
theorem verifyExeBytesGroundedAT_noTrap {record : ByteArray} {thm : Ixon.Address}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGroundedAT record thm exeBytes extEnv? extEq? limits = .ok vg)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : X86.Exe.Cert.Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      X86.Exe.Cert.extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      X86.Exe.Cert.checkTrailer expectedCore payloadBytes exeBytes = true ∧
      Exe.Cert.checkArtifactShapeT v.claim.policy .plain v.claim.abiArity payload.shapeBytes a =
        .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      ((∃ cert, rc = .plain cert ∧
          Recheck.run cfg inp.program cert = .ok a) ∨
       (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
       (∃ cert optArt, rc = .opt cert ∧
          Recheck.OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a) ∨
       (∃ cert optArt, rc = .rcOpt cert ∧
          Recheck.OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      ∃ root, a.src.roots.head? = some (v.claim.target, root) ∧
        ∀ ns : List Nat, ns.length = arityOf a.src root →
          ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨hkind, payloadBytes, payload, envBytes, hints, rc, inp, _tc, _cl, a,
    expectedCore, hext, hclm, hing, -, _henv, _hrole, hchk, hshape, hbuild, hcase⟩ :=
    Exe.Cert.verifyExeBytesGroundedWith_sound h
  refine ⟨hkind, payloadBytes, payload, envBytes, hints, rc, inp, a, expectedCore,
    hext, hclm, hing, hchk, hshape, hbuild, ?_⟩
  rcases hcase with ⟨_, cert, hcert, hrun, hg⟩ | ⟨_, cert, rcArt, hcert, hrun, hto, hg⟩ |
      ⟨_, cert, optArt, hcert, hrun, hto, hg⟩ | ⟨_, cert, optArt, hcert, hrun, hto, hg⟩
  · exact ⟨.inl ⟨cert, hcert, hrun⟩, trapFreeZ_noTrap hg V⟩
  · have hs := (Exe.Cert.rcToRecheck_fields hto).1
    refine ⟨.inr (.inl ⟨cert, rcArt, hcert, hrun, hto⟩), ?_⟩
    rw [← hs]
    exact trapFreeRcF_noTrap hg V
  · exact ⟨.inr (.inr (.inl ⟨cert, optArt, hcert, hrun, hto⟩)), trapFreeZ_noTrap hg V⟩
  · refine ⟨.inr (.inr (.inr ⟨cert, optArt, hcert, hrun, hto⟩)), ?_⟩
    subst hto
    exact trapFreeRcF_noTrap hg V

/-! ## The scalar route never traps -/

/-- What the scalar zero-RC / immortal grounding accepts never traps at its root. -/
theorem groundShapeCheck_noTrap {inp : Recheck.Input} {c : Recheck.Cert} {a : Recheck.Artifact}
    {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheck inp c a sc target = .ok abi) :
    ∃ root, a.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf a.src root →
        ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap := by
  have hG := groundShapeCheck_sound h
  obtain ⟨-, -, -, -, -, root, -, hr, -, -, hparams, -, -⟩ := hG.ground
  refine ⟨root, hr, fun ns hns fuel => ?_⟩
  have hns' : ns.length = abi.arity := by rw [hns]; simp [Abi.arity, hparams]
  have hnw := Progress.not_goesWrong_iff.mpr (hG.neverWrong ns hns')
  exact srcRun_ne_trap (s := ⟨a.front.src, a.front.checked⟩) hr fun hw => hnw ⟨fuel, .inl hw⟩

/-- What the scalar grounding accepts on a reference-counted front never traps at its root. -/
theorem groundShapeCheckRcFront_noTrap {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckRcFront inp c f sc target = .ok abi) :
    ∃ root, f.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf f.src root →
        ∀ fuel, IxCC.Src.run f.src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨hok, hc, root, res, hr, hres, hs⟩ := groundShapeCheckRcFront_sound h
  refine ⟨root, hr, fun ns hns fuel => ?_⟩
  have hs' : shapeRootB f.src sc root ns.length res = true := by rw [hns]; exact hs
  have hnw := Progress.rc_not_goesWrong_iff.mpr
    (rcFront_neverWrong_of_groundShapeR (GroundOkR.of_groundOk hok) hc hr hres hs')
  exact srcRun_ne_trap (s := ⟨f.src, f.checked⟩) hr fun hw => hnw ⟨fuel, .inl hw⟩

/-- What the scalar grounding accepts on a reference-counted artifact never traps at the root of
its front. -/
theorem groundShapeCheckRc_noTrap {inp : Recheck.Input} {c : Recheck.RcReplay.Cert}
    {rc : Recheck.RcReplay.Artifact} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckRc inp c rc sc target = .ok abi) :
    ∃ root, rc.front.src.roots.head? = some (target, root) ∧
      ∀ ns : List Nat, ns.length = arityOf rc.front.src root →
        ∀ fuel, IxCC.Src.run rc.front.src fuel root (ns.map Value.lit) ≠ .trap := by
  obtain ⟨hok, hc, root, res, hr, hres, hs⟩ := groundShapeCheckRc_sound h
  refine ⟨root, hr, fun ns hns fuel => ?_⟩
  have hs' : shapeRootB rc.front.src sc root ns.length res = true := by rw [hns]; exact hs
  have hnw := Progress.rc_not_goesWrong_iff.mpr
    (rcFront_neverWrong_of_groundShapeR (GroundOkR.of_groundOk hok) hc hr hres hs')
  exact srcRun_ne_trap (s := ⟨rc.front.src, rc.front.checked⟩) hr fun hw => hnw ⟨fuel, .inl hw⟩

/-! ## The shipped file's source never traps -/

/-- The first root of `src` is `target`, and on `Nat` literals of its arity it never traps at any
clock. -/
def RootNoTrap (src : Program) (target : Ixon.Address) : Prop :=
  ∃ root, src.roots.head? = some (target, root) ∧
    ∀ ns : List Nat, ns.length = arityOf src root →
      ∀ fuel, IxCC.Src.run src fuel root (ns.map Value.lit) ≠ .trap

/-- The first root of `a`'s source is `target`, and on the `ByteArray` value of any byte string
(at the `UInt8` type of the identifiers its first exported root reads) it never traps at any
clock. -/
def ByteRootNoTrap (a : Recheck.Artifact) (target : Ixon.Address) : Prop :=
  ∃ root, a.src.roots.head? = some (target, root) ∧
    ∀ (r0 : Recheck.Root) (ids : Exe.ByteArrayIds), a.roots.head? = some r0 →
      Exe.rootByteArrayIds? a.src r0 = some ids →
      ∀ (bs : List UInt8) (vBa : Value),
        Recheck.srcByteArray? a.src ids (.val (.irr (some (.const ids.u8Ind [])) [] []))
          (.val (.irr (some (.const ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run a.src fuel root [vBa] ≠ .trap

/-- **The shipped file's source never traps.** The trailer of `bytes` carries the core image
`core` (`checkTrailer`); the program ingested from the claim's environment replays, under a
certificate, to an artifact `a` whose build is `core`; and the first root of `a`'s source, the
claim's target, never traps at any clock: on `Nat` literals of its arity for a plain executable
(`RootNoTrap`), on the `ByteArray` value of any byte string for a standard-input executable
(`ByteRootNoTrap`). -/
def NeverTraps (limits : Ix.Kernel.Admission.Limits) (bytes : ByteArray)
    (v : Exe.Cert.VerifiedExe) : Prop :=
  ∃ (payloadBytes core envBytes : ByteArray) (hints : Src.Hints) (inp : Recheck.Input)
    (a : Recheck.Artifact),
    let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
    let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
    X86.Exe.Cert.extractTrailer bytes = .ok (v.coreSize, payloadBytes) ∧
    X86.Exe.Cert.checkTrailer core payloadBytes bytes = true ∧
    Recheck.ingressHints envBytes hints
      (CompileClaim.selectTargetRootsH selCfg hints v.claim.target) limits = .ok inp ∧
    inp.env.root = v.claim.env ∧
    ((v.exeKind = .plain ∧
        (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = core) ∧
        ((∃ cert, Recheck.run cfg inp.program cert = .ok a) ∨
         (∃ cert rcArt, Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a) ∨
         (∃ cert optArt, Recheck.OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a) ∨
         (∃ cert optArt, Recheck.OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a)) ∧
        RootNoTrap a.src v.claim.target) ∨
     (v.exeKind = .bytes ∧
        (∃ (i : X86.Exe.Input) (ce : X86.Exe.Bytes.Certified i),
          Exe.buildBytesFor a v.layout (allowArr := v.claim.policy == .plainRc) = .ok ⟨i, ce⟩ ∧
            ce.checked.bytes = core) ∧
        (∃ rc, Exe.Cert.StdinReplayAccepted cfg inp v.claim rc a limits) ∧
        ByteRootNoTrap a v.claim.target))

/-- A grounded verifier over grounding decisions whose acceptance never traps at the root gives
`NeverTraps`. -/
theorem neverTraps_of_verifyExeBytesGroundedWith
    {shape : CompilePolicy → X86.Exe.Cert.ExeKind → Nat → ByteArray → Recheck.Artifact →
      Except Recheck.Err SrcShape.Cert}
    {gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String Abi}
    {gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String Abi}
    {gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String Abi}
    (hZ : ∀ {inp c a sc target abi}, gZ inp c a sc target = .ok abi → RootNoTrap a.src target)
    (hRc : ∀ {inp c rcArt sc target abi}, gRc inp c rcArt sc target = .ok abi →
      RootNoTrap rcArt.front.src target)
    (hRcF : ∀ {inp c f sc target abi}, gRcF inp c f sc target = .ok abi →
      RootNoTrap f.src target)
    {bytes : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGroundedWith shape gZ gRc gRcF bytes extEnv? extEq? limits =
      .ok vg) :
    NeverTraps limits bytes vg.verified := by
  obtain ⟨hkind, payloadBytes, _payload, envBytes, hints, _rc, inp, _tc, _cl, a,
    expectedCore, hext, -, hing, -, henv, -, hchk, -, hbuild, hcase⟩ :=
    Exe.Cert.verifyExeBytesGroundedWith_sound h
  refine ⟨payloadBytes, expectedCore, envBytes, hints, inp, a, hext, hchk, hing, henv,
    .inl ⟨hkind, hbuild, ?_⟩⟩
  rcases hcase with ⟨_, cert, -, hrun, hg⟩ | ⟨_, cert, rcArt, -, hrun, hto, hg⟩ |
      ⟨_, cert, optArt, -, hrun, hto, hg⟩ | ⟨_, cert, optArt, -, hrun, hto, hg⟩
  · exact ⟨.inl ⟨cert, hrun⟩, hZ hg⟩
  · refine ⟨.inr (.inl ⟨cert, rcArt, hrun, hto⟩), ?_⟩
    rw [← (Exe.Cert.rcToRecheck_fields hto).1]
    exact hRc hg
  · exact ⟨.inr (.inr (.inl ⟨cert, optArt, hrun, hto⟩)), hZ hg⟩
  · refine ⟨.inr (.inr (.inr ⟨cert, optArt, hrun, hto⟩)), ?_⟩
    subst hto
    exact hRcF hg

/-- **The scalar route's grounded executable never traps**: its shape check excludes a trap. -/
theorem neverTraps_of_verifyExeBytesGrounded {bytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGrounded bytes extEnv? extEq? limits = .ok vg) :
    NeverTraps limits bytes vg.verified :=
  neverTraps_of_verifyExeBytesGroundedWith (fun h => groundShapeCheck_noTrap h)
    (fun h => groundShapeCheckRc_noTrap h) (fun h => groundShapeCheckRcFront_noTrap h) h

/-- **The array route's grounded executable never traps**: the trap-free decisions, on the
kernel's acceptance of the closure with the in-range record, at every certificate route, in any
set theory (a model of the accepted environment makes the in-range theorem true). -/
theorem neverTraps_of_verifyExeBytesGroundedAT {record : ByteArray} {thm : Ixon.Address}
    {bytes : ByteArray} {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGroundedAT record thm bytes extEnv? extEq? limits = .ok vg)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    NeverTraps limits bytes vg.verified :=
  neverTraps_of_verifyExeBytesGroundedWith (fun h => trapFreeZ_noTrap h V)
    (fun h => trapFreeRcF_noTrap h V) (fun h => trapFreeRcF_noTrap h V) h

/-- **The standard-input grounded executable never traps** on any byte string: the trap-free
decisions on the byte root's closure (`trapFreeStdin`), in any set theory. -/
theorem neverTraps_of_verifyExeBytesGroundedBytes {bytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : Exe.Cert.VerifiedExeGrounded}
    (h : Exe.Cert.verifyExeBytesGroundedBytes bytes extEnv? extEq? limits = .ok vg)
    (V : Type u) [Ix.Kernel.SetTheory V] :
    NeverTraps limits bytes vg.verified := by
  obtain ⟨hkind, payloadBytes, _payload, envBytes, hints, rc, inp, a, r0, ids, _ann, inpExe,
    ce, hext, -, -, -, hing, -, henv, -, hrep, hbuild, hchk, -, hr0, hids, -, htf, -⟩ :=
    Exe.Cert.verifyExeBytesGroundedBytes_sound h
  refine ⟨payloadBytes, ce.checked.bytes, envBytes, hints, inp, a, hext, hchk, hing, henv,
    .inr ⟨hkind, ⟨inpExe, ce, hbuild, rfl⟩, ⟨rc, hrep⟩, ?_⟩⟩
  obtain ⟨root, hr, hno⟩ := trapFreeStdin_noTrap htf V
  refine ⟨root, hr, fun r0' ids' hr0' hids' => ?_⟩
  rw [hr0] at hr0'
  cases hr0'
  rw [hids] at hids'
  cases hids'
  exact hno

/-- **Soundness of the two-kernel trap-free `Nat` library check.** -/
theorem groundNatEntriesTB_sound {k k' : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × CId × CId)} {thm : Ixon.Address}
    (h : groundNatEntriesTB k k' src ann E thm = .ok ())
    (V : Type u) [Ix.Kernel.SetTheory V] :
    groundNatEntries k src ann E = .ok () ∧
    ∀ op e thmE, (op, e, thmE) ∈ E →
      ∀ ns : List Nat, ns.length = op.arity →
        ∀ fuel, IxCC.Src.run src fuel e (ns.map Value.lit) ≠ .trap := by
  obtain ⟨h1, h2⟩ := groundNatEntriesTB_natEntries h
  exact ⟨h1, groundNatEntriesT_noTrap h2 V⟩

end IxCC.Correct
