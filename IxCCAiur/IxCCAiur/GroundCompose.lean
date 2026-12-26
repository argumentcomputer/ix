import IxCCAiur.GroundComposeCore
import IxCCAiur.Driver

set_option autoImplicit false

namespace IxCC.AiurBackend.GroundCompose

open Aiur Aiur.Generic
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedBackward
open IxCC.AiurBackend.Claim
open IxCC.AiurBackend.Progress
open IxCC.AiurBackend.TypedClaim
open IxCC.AiurBackend.TypedClaimExt
  (obsNatTuple obsByteList obsByteArray DataByteListDecl DataByteArrayDecl DataByteListRomRel
   typed_accepted_word typed_accepted_natTuple typed_accepted_optionNat
   typed_accepted_byteList typed_accepted_byteArray)

universe u w

/-! ## 9. Byte-Level `Driver.frontCertified` End-to-End Grounding (`S1-01` + `S1-06`) -/

/-- **Byte-level end-to-end grounded theorem from `Driver.frontCertified` (`S1-01` + `S1-06`)**:
starting directly from raw `.ixe` closure bytes and equations JSON passed to `Driver.frontCertified`,
extracts Ixon decoding, `KernelFront.accept`, `defaultModeCheck`, `Reading.build`,
`checkCanonicalRelevance`, and `Recheck.runFir` via `Driver.frontCertified_spec`, and composes with
`grounded_typed_accepted_nat` to conclude `SameDenotation` in every `Ix.Kernel.Model V`. -/
theorem grounded_driver_frontCertified_nat {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir⟩ := Driver.frontCertified_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontCertified_nat` (`S1-06` + `S1-09`). -/
theorem grounded_driver_frontCertified_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hwit, -, hsame⟩ :=
    grounded_driver_frontCertified_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontAutoCertified` (`S1-01` + `S1-06`). -/
theorem grounded_driver_frontAutoCertified_nat {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoCertified bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck { fr.input.kernel.acc with eqns := Recheck.modeCheckEqns fr.input.hints } = .ok () ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir⟩ := Driver.frontAutoCertified_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontAutoCertified_nat`. -/
theorem grounded_driver_frontAutoCertified_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoCertified bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck { fr.input.kernel.acc with eqns := Recheck.modeCheckEqns fr.input.hints } = .ok () ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hwit, -, hsame⟩ :=
    grounded_driver_frontAutoCertified_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontGrounded` (`S1-06` + `S1-12`):
in addition to `grounded_driver_frontCertified_nat`, exposes the `Driver.frontGrounded` table
grounding witnesses (`Src.Table.validateGrounded`, no opaque-by-value entries, only grounded
`Resolve` entries, and no guess entries). -/
theorem grounded_driver_frontGrounded_nat {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontGrounded bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir, hvg, -, hnoOpAll, hresOk, hnoGuess⟩ :=
    Driver.frontGrounded_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontGrounded_nat`. -/
theorem grounded_driver_frontGrounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontGrounded bytes equations roots noInlineAddrs limits opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, -, hsame⟩ :=
    grounded_driver_frontGrounded_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- Byte-level end-to-end grounded theorem from `Driver.frontAutoGrounded` (`S1-06` + `S1-12`). -/
theorem grounded_driver_frontAutoGrounded_nat {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoGrounded bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck { fr.input.kernel.acc with eqns := Recheck.modeCheckEqns fr.input.hints } = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hrunFir, hvg, -, hnoOpAll, hresOk, hnoGuess⟩ :=
    Driver.frontAutoGrounded_spec hfr
  obtain ⟨hwit, hkey, hsame⟩ :=
    grounded_typed_accepted_nat.{w} hacc hrd hcanonRel hrunFir hnc hlow prepared hw hexp hret
      hfn hg hroot hlen acc hshape
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_driver_frontAutoGrounded_nat`. -/
theorem grounded_driver_frontAutoGrounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontAutoGrounded bytes roots limits noInlineAddrs opts = .ok fr)
    {cert : Fir.Shape.ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    (hnc : natCoreProgram fr.levels.fir cert = true)
    (hlow : TypedLower.lowerProgram fr.levels.fir cert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : checkTypedWorld prepared.environment.source lp = true)
    {g : Fir.FunId} (hexp : fr.levels.fir.exports[0]? = some g)
    {retR : Rep} (hret : lp.exportReps[0]? = some retR) (hfn : retR.isFieldNat = true)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked fr.cert.relevance
      view target = .ok abi)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.field y))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat fr.levels.src shapes 0 as.length = true) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck { fr.input.kernel.acc with eqns := Recheck.modeCheckEqns fr.input.hints } = .ok () ∧
      (∃ table,
        Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
        Src.Table.validateGrounded fr.cfg.table { fr.input.program with table } = .ok ()) ∧
      (∀ c, fr.levels.src.table.isOpaqueByValue c = false) ∧
      (∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.groundedResolveOk r = true) ∧
      (∀ c, fr.levels.src.table.guessOf c = none) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, -, hsame⟩ :=
    grounded_driver_frontAutoGrounded_nat.{u + 1} hfr hnc hlow prepared hw hexp hret hfn hg hroot
      hlen acc hshape
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hdec, hmode, hvg, hnoOpAll, hresOk, hnoGuess, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-! ## 10. `resourceModeCheck` Semantic Bridge (`S1-10`) -/

section ResourceModeBridge

/-- **Semantic soundness of `Src.KernelFront.resourceModeCheck` (`S1-10`)**:
connects `KernelFront.Proof.resourceModeCheck_spec` directly to `IxCK.Resource.Proof.checkSound`
and `IxCK.Resource.Proof.readsRespectErasure`. The checker runs on every accepted closure, every
logical record a seed, with the run table bound: `runTableOf s acc.eqns`, the targets of the
closure's equations whose source record is not all-default, which the reader takes as roots
beside the seeds. -/
theorem resourceModeCheck_sound {acc : Src.KernelFront.Accepted}
    (h : Src.KernelFront.resourceModeCheck acc = .ok ()) :
    let s := Src.KernelFront.resourceSubject acc
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (∀ lim P, IxCK.Resource.Reads lim acc.env s P → IxCK.Resource.RespectsErasure s P) ∧
    IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle acc.env
      { s with runTable := Src.KernelFront.runTableOf s acc.eqns } := by
  obtain ⟨hwf, n, fp, hchk⟩ := Src.KernelFront.resourceModeCheck_spec h
  exact ⟨hwf, fun lim P hr => IxCK.Resource.Proof.readsRespectErasure lim acc.env _ P hr,
    IxCK.Resource.Proof.checkSound (fun _ _ => True) Src.KernelFront.modeCheckLimits acc.env
      { Src.KernelFront.resourceSubject acc with
        runTable := Src.KernelFront.runTableOf (Src.KernelFront.resourceSubject acc) acc.eqns }
      n fp trivial hchk⟩

/-- **End-to-end `Driver.frontCertified` resource-mode semantic bridge (`S1-10`)**:
connects `Driver.frontCertified`'s `defaultModeCheck` (`resourceModeCheck_spec`) directly to
`IxCK.Resource.Proof.checkSound` and `IxCK.Resource.Proof.readsRespectErasure`. -/
theorem driver_frontCertified_resourceMode_sound {bytes : ByteArray} {equations : Lean.Json}
    {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr) :
    let acc := fr.input.kernel.acc
    let s := Src.KernelFront.resourceSubject acc
    (∀ a c, (a, c) ∈ acc.constants → IxCK.Resource.recordWellFormed a c = .ok ()) ∧
    (∀ lim P, IxCK.Resource.Reads lim acc.env s P → IxCK.Resource.RespectsErasure s P) ∧
    IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle acc.env
      { s with runTable := Src.KernelFront.runTableOf s acc.eqns } :=
  resourceModeCheck_sound (Driver.frontCertified_spec hfr).2.2.1

/-- **`ModeSafe` for `Driver.frontCertified` (`S1-10`)**: the subject the gate decided, the
resource subject with the run table bound to `runTableOf s acc.eqns`, is `ModeSafe` at
`modeCheckLimits.oracle`. The gate has no all-default short cut, so no reading or
`rolesDisjointOk` premise is needed. -/
theorem driver_frontCertified_resourceMode_modeSafe_of_reads {bytes : ByteArray}
    {equations : Lean.Json} {roots : List String} {noInlineAddrs : List Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {opts : Driver.FrontOptions} {fr : Driver.Front}
    (hfr : Driver.frontCertified bytes equations roots noInlineAddrs limits opts = .ok fr) :
    IxCK.Resource.ModeSafe Src.KernelFront.modeCheckLimits.oracle fr.input.kernel.acc.env
      { Src.KernelFront.resourceSubject fr.input.kernel.acc with
        runTable := Src.KernelFront.runTableOf (Src.KernelFront.resourceSubject fr.input.kernel.acc)
          fr.input.kernel.acc.eqns } := by
  obtain ⟨-, -, hsafe⟩ := driver_frontCertified_resourceMode_sound hfr
  exact hsafe

end ResourceModeBridge

/-! ## 11. Pin-Independence (`S1-12`) & Guess-Completeness (`S1-11`) Composition -/

section PinsAndGuess

/-- **Pin-independence of grounded compilation (`S1-12`)**:
composes `groundCheck_spec`, `CsimpQuot.pins_verified_by_groundCheckWPP`,
`CsimpQuot.pins_verified_by_groundCheck`, and `CsimpQuot.groundCheck_pins_invariant` to prove
that hardcoded hashes in `KernelFront.pinsOfTable` / `Src.Pins` are completely outside the TCB:
1. Every pinned constant (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`, `Eq`, `.prim`
   ops, and every `.word` tower/bridge/statement) has its kernel declaration and type directly
   verified against `selEnv src k.acc.env (keyMap k.rd) (closureOf src root)`.
2. Swapping `src.known.pins` to ANY `pins' : Src.Pins` leaves `IxCC.Grounding.groundCheck`
   literally unchanged. -/
theorem grounded_pins_independent_of_source {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : Correct.View}
    {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k src checked ann view target = .ok abi)
    (hroot : src.roots.head? = some (target, root)) :
    Grounding.PinsVerifiedWPP src
      (Grounding.selEnv src k.acc.env (Correct.keyMap k.rd) (Correct.closureOf src root))
      (Correct.keyMap k.rd)
      (Correct.lpsMap k.acc.env (Correct.keyMap k.rd))
      (Correct.closureOf src root) ∧
    ∀ (pins' : Src.Pins) (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey)
      (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.groundCheck { src with known := { src.known with pins := pins' } }
          env κ lpsOf ann Sl =
        Grounding.groundCheck src env κ lpsOf ann Sl := by
  obtain ⟨root', _, hroot', -, -, -, hG, -⟩ := groundCheck_spec hg
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  exact ⟨Grounding.pins_verified_by_groundCheckWPL hG.check,
    fun pins' env κ lpsOf Sl => Grounding.groundCheck_pins_invariant src pins' env κ lpsOf ann Sl⟩

/-- **`S1-12` TCB elimination export (`pins_tcb_eliminated`)**:
alias of `Correct.pins_independent_of_source` proving that once `Correct.groundCheck` accepts,
every pinned constant is verified directly in `k.acc.env` and `IxCC.Grounding.groundCheck` is
invariant under replacing `src.known.pins` with any `pins' : Src.Pins`. -/
theorem pins_tcb_eliminated {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : Correct.View}
    {target : Ixon.Address} {abi : Correct.Abi}
    (hg : Correct.groundCheck k src checked ann view target = .ok abi) :
    (∃ (κ : Src.CId → Grounding.KKey) (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.PinsVerifiedWPP src (Grounding.selEnv src k.acc.env κ Sl) κ lpsOf Sl) ∧
    (∀ (pins' : Src.Pins) (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey)
      (lpsOf : Src.CId → List Nat) (Sl : List Src.CId),
      Grounding.groundCheck { src with known := { src.known with pins := pins' } }
          env κ lpsOf ann Sl =
        Grounding.groundCheck src env κ lpsOf ann Sl) :=
  Correct.pins_independent_of_source hg

/-- **`S1-12` Direct `groundCheck` pin-source independence (`groundCheck_independent_of_pins_source`)**:
for any `src`, replacing `src.known.pins` with ANY `pins' : Src.Pins` preserves
`IxCC.Grounding.groundCheck` identically and verifies `Grounding.PinsVerifiedBase` directly
against `env` via `CsimpQuot.pins_verified_by_groundCheck`. -/
theorem groundCheck_independent_of_pins_source (src : Src.Program) (pins' : Src.Pins)
    (env : Grounding.KEnv) (κ : Src.CId → Grounding.KKey) (lpsOf : Src.CId → List Nat)
    (ann : Src.Relevance.Ann) (Sl : List Src.CId)
    (h : Grounding.groundCheck src env κ lpsOf ann Sl = true) :
    Grounding.groundCheck { src with known := { src.known with pins := pins' } }
        env κ lpsOf ann Sl = true ∧
      Grounding.PinsVerifiedBase src env κ Sl := by
  refine ⟨?_, Grounding.pins_verified_by_groundCheck h⟩
  rw [Grounding.groundCheck_pins_invariant]
  exact h

/-- **End-to-end grounded guess-completeness over `Recheck.runFir` (`S1-11`)**:
composes `KernelFront.accept` (via `acceptedEnv_strongModel`, eliminating any abstract `Model`
parameter!), `Recheck.runFir` → `Recheck.front_table_guess_validated` (from `GuessBridge`),
and `IxCCGrounding.Guess.runG_guess_complete_of_cert`:
for every complete `guess` entry in the certificate-rebuilt table `t` (`f.src.table.guess = t.guess`),
the checker **must accept** the true witness `v_true` (`b = true`, `vRes = .con boolTrueC [] [] []`,
and `Src.RunG { P with table := t } ls cid xs v_true`), ruling out the `checker _ _ := false`
obstruction end-to-end! -/
theorem grounded_guess_complete_of_cert (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {t : Src.Table} (ht : Src.Table.ofCert cfg.table P c.table = .ok t)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {ls : Src.Levels} {cid : Src.CId} {g : Src.GuessEntry} {xs : List Src.Value}
    {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf cid = some g)
    (hComp : g.comp?.isSome = true)
    (hEnvCorr : Grounding.Guess.GuessEnvCorr { P with table := t } k.acc.env κ (lpsOf cid)
      cid g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf cid)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, P.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : xs.length = g.arity)
    (hSubj : Src.runAt { P with table := t } kf ls cid xs = .ok v_true)
    (hChkTerm : Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) = .ok vRes)
    (hAsBool : ({ P with table := t } : Src.Program).asBool? vRes = some b)
    (hModelHyps : ∀ (M : Ix.Kernel.Model V k.acc.env),
      (∀ k', Grounding.AllP M { P with table := t } κ lpsOf S Ok k') ∧
      Grounding.Guess.DomDenEq M { P with table := t } κ (lpsOf cid) ∧
      (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
          (ρ0' : Ix.Kernel.BVarIdx → V) (Xs' : List V) (TR' : V),
        Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
        S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
      ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → V) (Xs : List V) (TR : V),
        M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
        Grounding.LvAt φ (lpsOf cid) ls ∧
        Grounding.RelVs M { P with table := t } κ lpsOf S Ok xs Xs ∧
        Grounding.Guess.CallFits M κ cid φ ρ0 Xs TR) :
    f.src.table.guess = t.guess ∧
    (∀ cid' g', f.src.table.guessOf cid' = some g' → Src.Table.Guess.validateGuess P cid' g' = .ok ()) ∧
    ∃ boolTrueC cv,
      P.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.evalConst { P with table := t } kc ls g.checker = .ok cv ∧
      Src.applyAll { P with table := t } kc cv ((xs ++ [v_true]).map .val) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.RunG { P with table := t } ls cid xs v_true := by
  obtain ⟨t', ht', hgtEq, hValAll⟩ := Recheck.front_table_guess_validated (Recheck.runFir_spec hf).1
  have htEq : t' = t := by rw [ht'] at ht; exact Except.ok.inj ht
  subst htEq
  have hgT : t'.guessOf cid = some g := by
    unfold Src.Table.guessOf at hg ⊢
    rwa [← hgtEq]
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨hAll, hDom, hSrcOk, φ, ρ0, Xs, TR, hBoolNe, hlv, hxs, hfit⟩ := hModelHyps sm.model
  refine ⟨hgtEq, hValAll, ?_⟩
  exact Grounding.Guess.runG_guess_complete_of_cert (M := sm.model) ht' hAll hgT hComp
    hEnvCorr hDom hBoolF hbfPin hSrcOk hBoolNe hlv hxs hlen hfit hSubj hChkTerm hAsBool

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_guess_complete_of_cert` (`S1-11` + `S1-09`). -/
theorem grounded_guess_complete_of_cert_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {t : Src.Table} (ht : Src.Table.ofCert cfg.table P c.table = .ok t)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {ls : Src.Levels} {cid : Src.CId} {g : Src.GuessEntry} {xs : List Src.Value}
    {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf cid = some g)
    (hComp : g.comp?.isSome = true)
    (hEnvCorr : Grounding.Guess.GuessEnvCorr { P with table := t } k.acc.env κ (lpsOf cid)
      cid g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf cid)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, P.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : xs.length = g.arity)
    (hSubj : Src.runAt { P with table := t } kf ls cid xs = .ok v_true)
    (hChkTerm : Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) = .ok vRes)
    (hAsBool : ({ P with table := t } : Src.Program).asBool? vRes = some b)
    (hModelHyps :
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ (M : Ix.Kernel.Model Ix.Kernel.VSet.{u} k.acc.env),
        (∀ k', Grounding.AllP M { P with table := t } κ lpsOf S Ok k') ∧
        Grounding.Guess.DomDenEq M { P with table := t } κ (lpsOf cid) ∧
        (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
            (ρ0' : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u}) (Xs' : List Ix.Kernel.VSet.{u})
            (TR' : Ix.Kernel.VSet.{u}),
          Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
          S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
        ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u})
            (Xs : List Ix.Kernel.VSet.{u}) (TR : Ix.Kernel.VSet.{u}),
          M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
          Grounding.LvAt φ (lpsOf cid) ls ∧
          Grounding.RelVs M { P with table := t } κ lpsOf S Ok xs Xs ∧
          Grounding.Guess.CallFits M κ cid φ ρ0 Xs TR) :
    f.src.table.guess = t.guess ∧
    (∀ cid' g', f.src.table.guessOf cid' = some g' → Src.Table.Guess.validateGuess P cid' g' = .ok ()) ∧
    ∃ boolTrueC cv,
      P.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.evalConst { P with table := t } kc ls g.checker = .ok cv ∧
      Src.applyAll { P with table := t } kc cv ((xs ++ [v_true]).map .val) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.runAt { P with table := t } kc ls g.checker (xs ++ [v_true]) =
        .ok (.con boolTrueC [] [] []) ∧
      Src.RunG { P with table := t } ls cid xs v_true := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_guess_complete_of_cert Ix.Kernel.VSet.{u} hf ht hg hComp hEnvCorr hBoolF
    hbfPin hlen hSubj hChkTerm hAsBool hModelHyps

/-- **End-to-end grounded guess-completeness all the way into `Fir.run` (`S1-11` + `GuessBridge`)**:
composes `acceptedEnv_strongModel` + `IxCCGrounding.Guess.runG_guess_complete_of_relV` directly on
`f.src` + `Recheck.front_fir_guess_forward` (from `IxCC.Recheck.Proof.GuessBridge`) to prove that
a forward-complete guess entry at root 0 accepts the true witness `v_true`, admits `Src.RunG`,
and compiles forward across `Recheck.runFir` into `Fir.run` with `Fir.Proof.VR` and equal
observations! -/
theorem grounded_guess_complete_to_fir (V : Type w) [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {target : Ixon.Address} {root : Src.CId} {gExp : Fir.FunId}
    (hsrc : f.src.roots[0]? = some (target, root))
    (hexp : f.fir.exports[0]? = some gExp)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : Recheck.ExactDeclaredFO f.src 0 firArgs.length)
    (hAgree : Recheck.GuessObsAgree f.src f.srcObs)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {g : Src.GuessEntry} {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf root = some g)
    (hvc : Src.Table.Guess.validateGuessComplete f.src root g = .ok ())
    (hEnvCorr : Grounding.Guess.GuessEnvCorr f.src k.acc.env κ (lpsOf root)
      root g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf root)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, f.src.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : srcArgs.length = g.arity)
    (hSubj : Src.run f.src kf root srcArgs = .ok v_true)
    (hChkTerm : Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok vRes)
    (hAsBool : f.src.asBool? vRes = some b)
    (hModelHyps : ∀ (M : Ix.Kernel.Model V k.acc.env),
      (∀ k', Grounding.AllP M f.src κ lpsOf S Ok k') ∧
      Grounding.Guess.DomDenEq M f.src κ (lpsOf root) ∧
      (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
          (ρ0' : Ix.Kernel.BVarIdx → V) (Xs' : List V) (TR' : V),
        Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
        S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
      ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → V) (Xs : List V) (TR : V),
        M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
        Grounding.LvAt φ (lpsOf root) [] ∧
        Grounding.RelVs M f.src κ lpsOf S Ok srcArgs Xs ∧
        Grounding.Guess.CallFits M κ root φ ρ0 Xs TR) :
    (∃ boolTrueC,
      f.src.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok (.con boolTrueC [] [] []) ∧
      Src.RunG f.src [] root srcArgs v_true) ∧
    (∃ kFir vAnf w, Fir.run f.fir kFir gExp firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs v_true = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors) := by
  obtain ⟨sm⟩ := acceptedEnv_strongModel V k.acc
  obtain ⟨hAll, hDom, hSrcOk, φ, ρ0, Xs, TR, hBoolNe, hlv, hxs, hfit⟩ := hModelHyps sm.model
  have hlenXs : Xs.length = g.arity := by
    rw [Grounding.Guess.valDenList_length (Grounding.Guess.valDenList_of_relVs hxs), hlen]
  obtain ⟨_, _, _, _, hfitC⟩ :=
    Grounding.Guess.validateGuessComplete_ground sm.model hvc hEnvCorr.1 hDom hlenXs hfit
  obtain ⟨fv, hevF, happF⟩ := Grounding.Guess.runAt_eq_ok_iff.mp hSubj
  obtain ⟨hSf, hOkf, hChainF⟩ := hSrcOk root [] φ ρ0 Xs TR hlv hfit
  have hfv := (hAll kf).evalConst [] root fv φ hevF hSf hOkf hlv
  have hv_true := (hAll kf).applyAll fv (srcArgs.map .val) v_true (sm.model.cval (κ root) φ) Xs
    happF hfv (Grounding.Guess.relSlots_of_relVs hxs) hChainF
  have hChkOk := hSrcOk g.checker [] φ ρ0 (Xs ++ [Xs.foldl Ix.Kernel.SetTheory.app (sm.model.cval (κ root) φ)])
    (sm.model.cval Grounding.Guess.boolKey φ) (by rwa [hEnvCorr.2]) hfitC
  obtain ⟨boolTrueC, _, hbt, hbTrue, hvResEq, _, _, hChkTrue, hRunG⟩ :=
    Grounding.Guess.runG_guess_complete_of_relV sm.model hAll hg hvc hEnvCorr.1 hEnvCorr.2
      hDom hBoolF hbfPin hBoolNe hlv hxs hlen hfit hChkOk hv_true hChkTerm hAsBool
  exact ⟨⟨boolTrueC, hbt, hbTrue, hvResEq, hChkTrue, hRunG⟩,
    Recheck.front_fir_guess_forward hf hsrc hexp hargs hexact hAgree hRunG⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `grounded_guess_complete_to_fir` (`S1-11` + `S1-09`). -/
theorem grounded_guess_complete_to_fir_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {target : Ixon.Address} {root : Src.CId} {gExp : Fir.FunId}
    (hsrc : f.src.roots[0]? = some (target, root))
    (hexp : f.fir.exports[0]? = some gExp)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : Recheck.StructuredArgs f srcArgs firArgs)
    (hexact : Recheck.ExactDeclaredFO f.src 0 firArgs.length)
    (hAgree : Recheck.GuessObsAgree f.src f.srcObs)
    {κ : Src.CId → Grounding.KKey} {lpsOf : Src.CId → List Nat}
    {S : Src.CId → Prop} {Ok : Src.CId → Src.Levels → Prop}
    {g : Src.GuessEntry} {v_true vRes : Src.Value} {b : Bool} {kf kc : Nat}
    (hg : f.src.table.guessOf root = some g)
    (hvc : Src.Table.Guess.validateGuessComplete f.src root g = .ok ())
    (hEnvCorr : Grounding.Guess.GuessEnvCorr f.src k.acc.env κ (lpsOf root)
      root g.checker g.thm g.comp? ∧ lpsOf g.checker = lpsOf root)
    (hBoolF : Grounding.Guess.GuessBoolFalseBasis k.acc.env)
    (hbfPin : ∀ boolFalseC, f.src.known.boolFalse = some boolFalseC →
      κ boolFalseC = Ix.Kernel.boolFalseName)
    (hlen : srcArgs.length = g.arity)
    (hSubj : Src.run f.src kf root srcArgs = .ok v_true)
    (hChkTerm : Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok vRes)
    (hAsBool : f.src.asBool? vRes = some b)
    (hModelHyps :
      let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ (M : Ix.Kernel.Model Ix.Kernel.VSet.{u} k.acc.env),
        (∀ k', Grounding.AllP M f.src κ lpsOf S Ok k') ∧
        Grounding.Guess.DomDenEq M f.src κ (lpsOf root) ∧
        (∀ (d : Src.CId) (ls' : Src.Levels) (φ' : Ix.Kernel.LevelParam → Nat)
            (ρ0' : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u}) (Xs' : List Ix.Kernel.VSet.{u})
            (TR' : Ix.Kernel.VSet.{u}),
          Grounding.LvAt φ' (lpsOf d) ls' → Grounding.Guess.CallFits M κ d φ' ρ0' Xs' TR' →
          S d ∧ Ok d ls' ∧ Grounding.AppChain (M.cval (κ d) φ') Xs') ∧
        ∃ (φ : Ix.Kernel.LevelParam → Nat) (ρ0 : Ix.Kernel.BVarIdx → Ix.Kernel.VSet.{u})
            (Xs : List Ix.Kernel.VSet.{u}) (TR : Ix.Kernel.VSet.{u}),
          M.cval Ix.Kernel.boolTrueName φ ≠ M.cval Ix.Kernel.boolFalseName φ ∧
          Grounding.LvAt φ (lpsOf root) [] ∧
          Grounding.RelVs M f.src κ lpsOf S Ok srcArgs Xs ∧
          Grounding.Guess.CallFits M κ root φ ρ0 Xs TR) :
    (∃ boolTrueC,
      f.src.known.boolTrue = some boolTrueC ∧
      b = true ∧
      vRes = .con boolTrueC [] [] [] ∧
      Src.run f.src kc g.checker (srcArgs ++ [v_true]) = .ok (.con boolTrueC [] [] []) ∧
      Src.RunG f.src [] root srcArgs v_true) ∧
    (∃ kFir vAnf w, Fir.run f.fir kFir gExp firArgs = .ok w ∧
      Fir.Proof.VR f.anf vAnf w ∧ f.srcObs v_true = Fir.obsV w ∧ f.fir.ctors = f.anf.ctors) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact grounded_guess_complete_to_fir Ix.Kernel.VSet.{u} hf hsrc hexp hargs hexact hAgree hg hvc
    hEnvCorr hBoolF hbfPin hlen hSubj hChkTerm hAsBool hModelHyps

end PinsAndGuess

/-! ## 12. Axiom Footprint Pins -/

/--
info: 'IxCC.AiurBackend.GroundCompose.returnsCanon_of_checkShapeCanonNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms returnsCanon_of_checkShapeCanonNat

/--
info: 'IxCC.AiurBackend.GroundCompose.returnsCanon_of_checkShapeCanonEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms returnsCanon_of_checkShapeCanonEnum

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_defEq_eq

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_nat_defEq_eq_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_enum

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_enum_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat_of_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_src_to_fir_forward_nat_of_shape

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_ext_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_ext_sameDenotation

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_word

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_word_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_natTuple

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_natTuple_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_optionNat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_optionNat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteList

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteList_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteArray

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_typed_accepted_byteArray_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontGrounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontGrounded_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontGrounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontGrounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoGrounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoGrounded_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoGrounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_driver_frontAutoGrounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.resourceModeCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms resourceModeCheck_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms driver_frontCertified_resourceMode_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_modeSafe_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms driver_frontCertified_resourceMode_modeSafe_of_reads

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_pins_independent_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_pins_independent_of_source

/--
info: 'IxCC.AiurBackend.GroundCompose.pins_tcb_eliminated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms pins_tcb_eliminated

/--
info: 'IxCC.AiurBackend.GroundCompose.groundCheck_independent_of_pins_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms groundCheck_independent_of_pins_source

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_of_cert

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_of_cert_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_to_fir

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms grounded_guess_complete_to_fir_VSet

end IxCC.AiurBackend.GroundCompose
