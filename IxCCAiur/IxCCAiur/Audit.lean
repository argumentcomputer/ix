import IxCCAiur.Backward
import IxCCAiur.Compose
import IxCCAiur.CompiledCert
import IxCCAiur.ArtifactReplay
import IxCCAiur.Fib
import IxCCAiur.Gcd
import IxCCAiur.Roots
import IxCCAiur.TypedClaim
import IxCCAiur.GuessLowerProof
import IxCCAiur.WitnessIO
import IxCCAiur.WitnessIOProofs
import IxCCAiur.CompressionIntrinsics
import IxCCAiur.Blake3KeyedSpec
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.EvalAbi
import IxCCAiur.PolySpec
import IxCCAiur.TypedClaimExt
import IxCCAiur.KernelPrimLink
import IxCCAiur.BytesPrimLink
import IxCCAiur.CodecPrimLink
import IxCCAiur.ContainerPrimLink
import IxCCAiur.BigNatProof
import IxCCAiur.TypedWordBackward
import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.SplitFastpath
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.FirPassCompose
import IxCCAiur.InlineFuseCheck
import IxCCAiur.PtrEqReflect
import IxCCAiur.IxVM.Soundness
import IxCCAiur.GroundCompose
import IxCCAiur.BigNatChainBridge
import IxCCAiur.CertifiedBuild
import IxCCAiur.TypedForward
import IxCCAiur.BigNatForward
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.BigNatClaim
import IxCCAiur.ParamsEntrySound
import IxCCAiur.TypedBackward.WordSim
import IxCCAiur.BigNatWordBackward
import IxCCAiur.CertifiedBuildBridges
import IxCCAiur.FieldLowerProof
import IxCCAiur.LinkPasses
import IxCCAiur.BoundSound
import IxCCAiur.CodecBytesBoundSound
import IxCCAiur.CertifiedBindings23
import IxCCAiur.InlineFuseNonVac
import IxCCAiur.PartialEvalNonVac
import IxCCAiur.BoundAdapters
import IxCCAiur.PrimLinkBridges
import IxCCAiur.BoundHookBelow
import IxCCAiur.SourceForward
import IxCCAiur.GeneralDriverSound
import IxCCAiur.IxVM.CompiledDriverBridge
import IxCCAiur.OptimizedForwardBridge
import IxCCAiur.MultiStarkForwardBridge
import IxCCAiur.PartitionCoherence
import IxCCAiur.GroundedClaim
import IxCCAiur.FibCert
import IxCCAiur.IxVMCert
import IxCCAiur.BidirectionalClaim

/-! # Direct `IxCC Fir → Formal Aiur` Certified Compiler Audit Surface

Verifies that every headline theorem of the package `IxCCAiur` (namespace
`IxCC.AiurBackend`) depends ONLY on Lean's three standard axioms
(`[propext, Classical.choice, Quot.sound]`, or a subset thereof) — zero `sorry`,
zero `native_decide`, zero `bv_decide`, zero custom axioms — and exercises a
concrete `IxCC.Fir.Program` covering `.src` and `.clo` constructors, `Lit.str`
byte lists, non-recursive & recursive join points (`.jp`/`.jmp`), `Nat`
primitives, and `.trap`. The Fir program, its evaluator and its values are the
compiler's own (`IxCC.Fir`); section 5 pins the composition with the compiler's
front half (`IxCCAiur.Compose`), and section 6 the world check
(`IxCCAiur.World`), the public result (`IxCCAiur.Claim`) and the `fib` instance
(`IxCCAiur.Fib`).

The fixture of section 4 is lowered and run in Fir only; the lowered `fib`
closure is prepared and world-checked by the driver (`IxCCAiur.Driver`,
`ixcc-aiur`) and proved and verified by the Rust host, outside this file. -/

namespace IxCC.AiurBackend.Audit

open IxCC.Fir IxCC.Key IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets
open IxCC.Lam (Lit Prim)
open IxCC.AiurBackend.Backward

/-! ## 1. Fir Operational Semantics & Monotonicity -/

/--
info: FirFacts.eval_mono : ∀ (P : Program) {k k' : ℕ} {ρ : Env} {J : List JEntry} {c : Code} {v : Val},
  eval P k ρ J c = Sem.Result.ok v → k ≤ k' → eval P k' ρ J c = Sem.Result.ok v
-/
#guard_msgs (whitespace := lax) in
#check @FirFacts.eval_mono

/--
info: FirFacts.evalCall_mono : ∀ (P : Program) {k k' : ℕ} {f : FunId} {vs : List Val} {v : Val},
  evalCall P k f vs = Sem.Result.ok v → k ≤ k' → evalCall P k' f vs = Sem.Result.ok v
-/
#guard_msgs (whitespace := lax) in
#check @FirFacts.evalCall_mono

/--
info: FirFacts.run_mono : ∀ (P : Program) {k k' : ℕ} {f : FunId} {vs : List Val} {v : Val},
  run P k f vs = Sem.Result.ok v → k ≤ k' → run P k' f vs = Sem.Result.ok v
-/
#guard_msgs (whitespace := lax) in
#check @FirFacts.run_mono

/-- info: 'IxCC.AiurBackend.FirFacts.eval_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FirFacts.eval_mono

/-- info: 'IxCC.AiurBackend.FirFacts.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms FirFacts.run_mono

/-! ## 2. `UInt8` / `UInt64` & Primitive Helper Gadget Contracts -/

/-- info: goldilocks_fieldCompatible : FieldCompatible Aiur.Library.U32.Goldilocks.F -/
#guard_msgs (whitespace := lax) in
#check @Gadgets.goldilocks_fieldCompatible

/--
info: @u8MapSpec_of_source : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] (s : Aiur.Generic.Source F),
  U8TablesMatch s → U8MapSpec s.world
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.u8MapSpec_of_source

/--
info: @U64Contracts.ofLibraryWorld : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F}, U64LibraryWorld world → FieldCompatible F → U64Contracts world
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.U64Contracts.ofLibraryWorld

/--
info: @pAdd_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_add") [natV objQName x, natV objQName y] h r h' →
                x + y < natLimit ∧ r = natV objQName (x + y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pAdd_sound

/--
info: @pSub_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_sub") [natV objQName x, natV objQName y] h r h' →
                x - y < natLimit ∧ r = natV objQName (x - y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pSub_sound

/--
info: @pMul_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_mul") [natV objQName x, natV objQName y] h r h' →
                x * y < natLimit ∧ r = natV objQName (x * y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pMul_sound

/--
info: @divmod_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            y ≠ 0 →
              ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
                Aiur.Generic.SourceSemantics.EvalFn world (qualified "divmod")
                    [Aiur.Value.field ↑x, Aiur.Value.field ↑y] h r h' →
                  x / y < natLimit ∧
                    x % y < natLimit ∧
                      r = Aiur.Value.tuple [Aiur.Value.field ↑(x / y), Aiur.Value.field ↑(x % y)] ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.divmod_sound

/--
info: @pDiv_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_div") [natV objQName x, natV objQName y] h r h' →
                (if (y == 0) = true then 0 else x / y) < natLimit ∧
                  r = natV objQName (if (y == 0) = true then 0 else x / y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pDiv_sound

/--
info: @pMod_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_mod") [natV objQName x, natV objQName y] h r h' →
                (if (y == 0) = true then x else x % y) < natLimit ∧
                  r = natV objQName (if (y == 0) = true then x else x % y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pMod_sound

/--
info: @pPred_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x : ℕ},
        x < natLimit →
          ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
            Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_pred") [natV objQName x] h r h' →
              x - 1 < natLimit ∧ r = natV objQName (x - 1) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pPred_sound

/--
info: @pLand_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_land") [natV objQName x, natV objQName y] h r h' →
                x &&& y < natLimit ∧ r = natV objQName (x &&& y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pLand_sound

/--
info: @pLor_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_lor") [natV objQName x, natV objQName y] h r h' →
                x ||| y < natLimit ∧ r = natV objQName (x ||| y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pLor_sound

/--
info: @pXor_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {x y : ℕ},
        x < natLimit →
          y < natLimit →
            ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
              Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_xor") [natV objQName x, natV objQName y] h r h' →
                x ^^^ y < natLimit ∧ r = natV objQName (x ^^^ y) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pXor_sound

/--
info: @pBeq_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {tt ff : String},
        { P := P }.boolNames = some (tt, ff) →
          ∀ {x y : ℕ},
            x < natLimit →
              y < natLimit →
                ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
                  Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_beq") [natV objQName x, natV objQName y] h r
                      h' →
                    r = Aiur.Value.construct objQName (if (x == y) = true then tt else ff) [] ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pBeq_sound

/--
info: @pBle_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {tt ff : String},
        { P := P }.boolNames = some (tt, ff) →
          ∀ {x y : ℕ},
            x < natLimit →
              y < natLimit →
                ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
                  Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_ble") [natV objQName x, natV objQName y] h r
                      h' →
                    r = Aiur.Value.construct objQName (if decide (x ≤ y) = true then tt else ff) [] ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pBle_sound

/--
info: @pBlt_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {tt ff : String},
        { P := P }.boolNames = some (tt, ff) →
          ∀ {x y : ℕ},
            x < natLimit →
              y < natLimit →
                ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
                  Aiur.Generic.SourceSemantics.EvalFn world (qualified "p_blt") [natV objQName x, natV objQName y] h r
                      h' →
                    r = Aiur.Value.construct objQName (if decide (x < y) = true then tt else ff) [] ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.pBlt_sound

/-- info: 'IxCC.AiurBackend.Gadgets.goldilocks_fieldCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.goldilocks_fieldCompatible

/-- info: 'IxCC.AiurBackend.Gadgets.U64Contracts.ofLibraryWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.U64Contracts.ofLibraryWorld

/-- info: 'IxCC.AiurBackend.Gadgets.pAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pAdd_sound

/-- info: 'IxCC.AiurBackend.Gadgets.pMul_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pMul_sound

/-- info: 'IxCC.AiurBackend.Gadgets.pDiv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pDiv_sound

/-- info: 'IxCC.AiurBackend.Gadgets.pMod_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pMod_sound

/-- info: 'IxCC.AiurBackend.Gadgets.pXor_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pXor_sound

/-- info: 'IxCC.AiurBackend.Gadgets.pBlt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.pBlt_sound

/-! 64-bit word addition (`w_add`) and division (`w_divmod`): the host hints the quotient and
the remainder on `ixcc.divmod64`; whatever it hints, a derivation returns `a / b` and `a % b`,
and there is none for `b = 0`. -/

/--
info: @wAdd_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {a b : ℕ} {xw yw r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
        isU64Val a xw →
          isU64Val b yw →
            Aiur.Generic.SourceSemantics.EvalFn world (qualified "w_add") [xw, yw] h r h' →
              isU64Val ((a + b) % Aiur.Library.U64.base) r ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.wAdd_sound

/--
info: 'IxCC.AiurBackend.Gadgets.wAdd_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.wAdd_sound

/--
info: @wDivmod_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    PrimHelpersWorld P world →
      ∀ {a b : ℕ} {xw yw r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
        isU64Val a xw →
          isU64Val b yw →
            Aiur.Generic.SourceSemantics.EvalFn world (qualified "w_divmod") [xw, yw] h r h' →
              0 < b ∧ ∃ qw rw, isU64Val (a / b) qw ∧ isU64Val (a % b) rw ∧ r = Aiur.Value.tuple [qw, rw] ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
#check @Gadgets.wDivmod_sound

/--
info: 'IxCC.AiurBackend.Gadgets.wDivmod_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Gadgets.wDivmod_sound

/-! ## 3. Full Backward Simulation & End-to-End Certified Circuit Soundness -/

/--
info: @VR.extend : ∀ {F : Type} [inst : Field F] {P : Program} {e be : String} {h h' : Aiur.Heap F},
  h.Extends h' → ∀ {v : Val} {w : Aiur.SourceValue F}, VR P e be h v w → VR P e be h' v w
-/
#guard_msgs (whitespace := lax) in
#check @Backward.VR.extend

/--
info: @trap_no_derivation : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F} {types : Aiur.Generic.SourceSemantics.Types}
  {locals : Aiur.Environment F ℕ} {msg : String} {h h' : Aiur.Heap F} {r : Aiur.SourceValue F},
  Aiur.Generic.SourceSemantics.EvalExpr world types locals (qualifyExprF F (trapE msg)) h r h' → False
-/
#guard_msgs (whitespace := lax) in
#check @Backward.trap_no_derivation

/--
info: @LoweredWorld.ofSource : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {prog : Aiur.Generic.Program ℕ},
  lowerProgram P = Except.ok prog →
    ∀ (s : Aiur.Generic.Source F),
      U64Contracts s.world →
        (∀ g ∈ prog.functions,
            ∃ f,
              s.program.findFunction? (qualified g.name) = some f ∧
                f.typeParams = [] ∧
                  List.map Prod.fst f.params = List.map Prod.fst g.params ∧ f.body = qualifyExprF F g.body) →
          LoweredWorld P prog s.world
-/
#guard_msgs (whitespace := lax) in
#check @Backward.LoweredWorld.ofSource

/--
info: @eval_codeE_sound_N : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {prog : Aiur.Generic.Program ℕ} {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F → LoweredWorld P prog world → ∀ (d : ℕ), CodeSoundAt P world d
-/
#guard_msgs (whitespace := lax) in
#check @Backward.eval_codeE_sound_N

/--
info: @backward_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program} {prog : Aiur.Generic.Program ℕ}
  {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    LoweredWorld P prog world →
      ∀ {f : FunId} {fd : Fun},
        P.fun? f = some fd →
          f < P.size →
            ∀ {vs : List Val} {ws : List (Aiur.SourceValue F)} {h h' : Aiur.Heap F} {r : Aiur.SourceValue F},
              List.Forall₂ (VR P objQName bytesQName h) vs ws →
                Aiur.Generic.SourceSemantics.EvalFn world (qualified (funName f)) ws h r h' →
                  ∃ k v, run P k f vs = Sem.Result.ok v ∧ VR P objQName bytesQName h' v r
-/
#guard_msgs (whitespace := lax) in
#check @Backward.backward_sound

/--
info: @entry_backward_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {prog : Aiur.Generic.Program ℕ} {world : Aiur.Generic.SourceSemantics.World F},
  FieldCompatible F →
    LoweredWorld P prog world →
      ∀ {i : ℕ} {f : FunId},
        P.exports[i]? = some f →
          ∀ {args : List (Aiur.SourceValue F)} {h' : Aiur.Heap F} {r : Aiur.SourceValue F},
            Aiur.Generic.SourceSemantics.EvalFn world (qualified (entryName i)) args [] r h' →
              ∃ ns k v,
                (∀ n ∈ ns, n < natLimit) ∧
                  args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                    run P k f (List.map (fun n => Val.lit (Lit.nat n)) ns) = Sem.Result.ok v ∧
                      VR P objQName bytesQName h' v r
-/
#guard_msgs (whitespace := lax) in
#check @Backward.entry_backward_sound

/--
info: @lowered_circuit_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P : Program}
  {prog : Aiur.Generic.Program ℕ} {moduleProg : Aiur.Modules.Program F} {id : String → Except String ℕ},
  FieldCompatible F →
    ∀ (prepared : Aiur.Modules.Prepared moduleProg),
      LoweredWorld P prog prepared.environment.source.world →
        ∀ (compiled : Aiur.Optimized.ModulesArtifact prepared)
          (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact) {cfg : Aiur.Optimized.Depth.Config},
          Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg →
            cfg.bits ≤ 24 →
            ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
              plan.WellFormedActivation →
                ∀ {external : String}
                  {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances},
                  prepared.find? external = some entry →
                    ∀ {i : ℕ} {f : FunId},
                      entry.resolved.name = qualified (entryName i) →
                        P.exports[i]? = some f →
                          ∀ {rom : Aiur.WidthROM F},
                            rom.Valid →
                              ∀ {args : List (Aiur.SourceValue F)} {result : Aiur.Value F}
                                {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F},
                                Aiur.Circuit.Erasure.Signed compiled.circuit.system
                                    { channel := entry.resolved.name, args := wires, result := output } →
                                  ∀ {root : Aiur.Circuit.Message F},
                                    Aiur.Optimized.Depth.erase cfg root =
                                        Aiur.Circuit.Erasure.message compiled.circuit.system
                                          { channel := entry.resolved.name, args := wires, result := output } →
                                      root.channel ∉ cfg.names →
                                        ∀ {rows : List (Aiur.Circuit.WeightedRow F)},
                                          rows.length ≤ 2 ^ 39 →
                                            (∀ (n : ℕ), 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → ↑n ≠ 0) →
                                              plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows =
                                                  Except.ok () →
                                                Aiur.DecodesValues compiled.specialized.program.enums wires
                                                    (Aiur.entryValues args) →
                                                  Aiur.WireValue.decode compiled.specialized.program.enums output =
                                                      some result →
                                                    ∃ value heap ns k v,
                                                      (∀ n ∈ ns, n < natLimit) ∧
                                                        args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                                                          run P k f (List.map (fun n => Val.lit (Lit.nat n)) ns) =
                                                              Sem.Result.ok v ∧
                                                            VR P objQName bytesQName heap v value ∧
                                                              Aiur.Represents
                                                                (Aiur.WireROM.decode compiled.specialized.program.enums
                                                                  (Aiur.Circuit.Erasure.typedROM compiled.circuit.system
                                                                    rom))
                                                                heap value result
-/
#guard_msgs (whitespace := lax) in
#check @Backward.lowered_circuit_sound

/--
info: @lowered_circuit_sound_goldilocks : ∀ {P : Program} {prog : Aiur.Generic.Program ℕ}
  {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F} {id : String → Except String ℕ}
  (prepared : Aiur.Modules.Prepared moduleProg),
  LoweredWorld P prog prepared.environment.source.world →
    ∀ (compiled : Aiur.Optimized.ModulesArtifact prepared)
      (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact) {cfg : Aiur.Optimized.Depth.Config},
      Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg →
        cfg.bits ≤ 24 →
          ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id),
            plan.WellFormedActivation →
              ∀ {external : String} {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances},
                prepared.find? external = some entry →
                  ∀ {i : ℕ} {f : FunId},
                    entry.resolved.name = qualified (entryName i) →
                      P.exports[i]? = some f →
                        ∀ {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F},
                          rom.Valid →
                            ∀ {args : List (Aiur.SourceValue Aiur.Library.U32.Goldilocks.F)}
                              {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
                              {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
                              {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F},
                              Aiur.Circuit.Erasure.Signed compiled.circuit.system
                                  { channel := entry.resolved.name, args := wires, result := output } →
                                ∀ {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F},
                                  Aiur.Optimized.Depth.erase cfg root =
                                      Aiur.Circuit.Erasure.message compiled.circuit.system
                                        { channel := entry.resolved.name, args := wires, result := output } →
                                    root.channel ∉ cfg.names →
                                      ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)},
                                        rows.length ≤ 2 ^ 39 →
                                          plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                            Aiur.DecodesValues compiled.specialized.program.enums wires
                                                (Aiur.entryValues args) →
                                              Aiur.WireValue.decode compiled.specialized.program.enums output =
                                                  some result →
                                                ∃ value heap ns k v,
                                                  (∀ n ∈ ns, n < natLimit) ∧
                                                    args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                                                      run P k f (List.map (fun n => Val.lit (Lit.nat n)) ns) =
                                                          Sem.Result.ok v ∧
                                                        VR P objQName bytesQName heap v value ∧
                                                          Aiur.Represents
                                                            (Aiur.WireROM.decode compiled.specialized.program.enums
                                                              (Aiur.Circuit.Erasure.typedROM compiled.circuit.system
                                                                rom))
                                                            heap value result
-/
#guard_msgs (whitespace := lax) in
#check @Backward.lowered_circuit_sound_goldilocks

/-- info: 'IxCC.AiurBackend.Backward.VR.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.VR.extend

/-- info: 'IxCC.AiurBackend.Backward.trap_no_derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.trap_no_derivation

/-- info: 'IxCC.AiurBackend.Backward.backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.backward_sound

/-- info: 'IxCC.AiurBackend.Backward.entry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.entry_backward_sound

/-- info: 'IxCC.AiurBackend.Backward.lowered_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.lowered_circuit_sound

/-- info: 'IxCC.AiurBackend.Backward.lowered_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Backward.lowered_circuit_sound_goldilocks

/-! ## 4. Concrete End-to-End Lowering & Execution Fixture -/

private def kNatZero : CtorKey := .src 0
private def kNatSucc : CtorKey := .src 1
private def kBoolFalse : CtorKey := .src 2
private def kBoolTrue : CtorKey := .src 3
private def kCloBox : CtorKey := .clo (.const 42 []) 2

private def cloBoxInfo : CtorInfo :=
  { key := kCloBox, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def demoFun0 : Fir.Fun := {
  key := .const 0 []
  params := [(0, .obj)]
  body :=
    -- Construct a closure holding `(x0, "ix")`, extract field 0 via `.proj`,
    -- enter non-recursive join point `j1`, then run recursive join point `j0`.
    .bind 1 (.ctor cloBoxInfo [.var 0, .lit (.str "ix")]) <|
    .case 1
      [ .mk kCloBox <|
          .bind 2 (.proj 1 kCloBox 0) <|
          .jp 1 [3] false
            (.jp 0 [4, 5] true
              (.bind 6 (.prim .natBeq [.var 4, .lit (.nat 0)]) <|
               .case 6
                 [ .mk kBoolTrue (.ret (.var 5)),
                   .mk kBoolFalse
                     (.bind 7 (.prim .natAdd [.var 5, .var 4]) <|
                      .bind 8 (.prim .natPred [.var 4]) <|
                      .jmp 0 [.var 8, .var 7]) ]
                 (some .trap))
              (.jmp 0 [.var 3, .lit (.nat 0)]))
            (.jmp 1 [.var 2]) ]
      (some .trap)
  vars := 9
  joins := 2
}

/-- Fixture `Fir.Program` exercising:
- `.src` constructors (`Nat.zero`, `Nat.succ`, `Bool.false`, `Bool.true`)
- `.clo` closure constructor (`kCloBox` holding a `Nat` payload and a `Lit.str` tag)
- `Lit.str` literal (`"ix"`)
- non-recursive join point (`j1`) wrapping closure construction + projection
- recursive join point (`j0`) accumulating `sum(n) = 1 + 2 + ... + n` via `natAdd`,
  `natBeq`, `natPred`, and `.case` on `Bool`
- `.trap` on unreachable branch. -/
def demoProgram : Fir.Program :=
  {
    funs := Src.NatMap.empty.insert 0 demoFun0
    size := 1
    exports := [0]
    ctors := [
      { key := kNatZero, tag := 0, arity := 0 },
      { key := kNatSucc, tag := 1, arity := 1 },
      { key := kBoolFalse, tag := 0, arity := 0 },
      { key := kBoolTrue, tag := 1, arity := 0 },
      { key := kCloBox, tag := 0, arity := 2 }
    ]
    known := {
      natZero := some kNatZero
      natSucc := some kNatSucc
      boolFalse := some kBoolFalse
      boolTrue := some kBoolTrue
    }
  }

private theorem natDigits_lt10 {n : Nat} (h : n < 10) : Lower.natDigits n = [Nat.digitChar n] := by
  unfold Lower.natDigits
  simp [h]

/-- `demoProgram` lowers cleanly via `Lower.lowerModule` (kernel-verified, zero `native_decide`). -/
theorem demoProgram_lowers : (Lower.lowerModule demoProgram).isOk = true := by
  have h1 : Lower.allDistinct (demoProgram.ctors.map (·.key)) = true := by decide
  have h2 : Lower.allDistinct (Lower.objCtorNames demoProgram) = true := by
    simp [Lower.objCtorNames, demoProgram, Lower.allDistinct, Lower.ctorNameOf, natDigits_lt10,
      Nat.digitChar, kNatZero, kNatSucc, kBoolFalse, kBoolTrue, kCloBox]
  have hfunList : demoProgram.funList = [(0, demoFun0)] := rfl
  have hfun0 : demoProgram.fun? 0 = some demoFun0 := rfl
  have hexports : demoProgram.exports = [0] := rfl
  have hclo : (Lower.Cx.mk demoProgram).ctorEntry? kCloBox =
      some (4, { key := kCloBox, tag := 0, arity := 2 }) := rfl
  have hbools : (Lower.Cx.mk demoProgram).boolNames.isNone = false := rfl
  have h0lt : 0 < Lower.natLimit := by decide
  have hfunE : ∃ fns, Lower.funE ⟨demoProgram⟩ 0 demoFun0 = .ok fns := by
    refine ⟨?_, ?_⟩
    swap
    simp only [Lower.funE, demoFun0, Lower.freshLocals, Lower.freshLocal, Lower.freshJp,
      Lower.emitLifted, Lower.liftExcept, Lower.bindVm, Lower.codeE, Lower.altsE, Lower.optE,
      Lower.rhsE, Lower.argsE, Lower.argE, Lower.primFun, Lower.isBoolPrim,
      hclo, hbools, h0lt, cloBoxInfo,
      List.mapM, List.mapM.loop, List.lookup, List.find?, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, beq_self_eq_true, Bool.and_self, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure]
    rfl
  have hentry : ∃ efn, Lower.entryE demoProgram 0 0 = .ok efn := by
    refine ⟨?_, ?_⟩
    swap
    simp only [Lower.entryE, hfun0]
    rfl
  rcases hfunE with ⟨fns, hfns⟩
  rcases hentry with ⟨efn, hefn⟩
  unfold Lower.lowerModule Lower.lowerProgram
  rw [h1, h2, hfunList, hexports]
  simp [hfns, hefn, List.mapM, List.mapM.loop,
    bind, pure, Except.bind, Except.pure, Except.isOk, Except.toBool]

/-- `demoProgram` evaluates `sum(4) = 10` under `Fir.run` (kernel-verified, zero `native_decide`). -/
theorem demoProgram_runs :
    Fir.run demoProgram 20 0 [.lit (.nat 4)] = .ok (.lit (.nat 10)) := by
  have hcloAr : cloBoxInfo.arity = 2 := rfl
  have hbf : Fir.boolVal demoProgram false = some (.ctor ⟨kBoolFalse, 0, 0, 0, []⟩ []) := rfl
  have hbt : Fir.boolVal demoProgram true = some (.ctor ⟨kBoolTrue, 1, 0, 0, []⟩ []) := rfl
  rw [Fir.run_eq, Fir.evalCall_of demoProgram 20 (f := 0) (by rfl)]
  simp only [demoFun0, Fir.callFun, Sem.later, Fir.bindAll, List.length_cons, List.length_nil,
    ↓reduceIte, List.map_cons, List.map_nil]
  -- Bind closure `(4, "ix")`, match `kCloBox`, project field 0, enter `j1` and recursive `j0`
  rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
  simp only [Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval, Src.NatMap.get?_insert_self, hcloAr,
    List.length_cons, List.length_nil, ↓reduceIte, Sem.Result.bind_ok]
  rw [Fir.eval_case]
  simp only [Src.NatMap.get?_insert_self, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor,
    cloBoxInfo, Fir.evalAlts_cons, ↓reduceIte]
  rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
  simp only [Fir.evalRhs, Src.NatMap.get?_insert_self, Fir.Val.asCtor, ↓reduceIte,
    List.getElem?_cons_zero, Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.eval_jp, Fir.eval_jmp]
  simp only [Fir.lookupJ, ↓reduceIte, Fir.evalArgs, Fir.Arg.eval, Src.NatMap.get?_insert_self,
    Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, List.length_cons, List.length_nil,
    Bool.false_eq_true, Fir.JEntry.after, Fir.bindAll]
  rw [Fir.eval_jp, Fir.eval_jmp]
  simp only [Fir.lookupJ, ↓reduceIte, Fir.evalArgs, Fir.Arg.eval, Src.NatMap.get?_insert_self,
    Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, List.length_cons, List.length_nil,
    Bool.false_eq_true, Fir.JEntry.after, Fir.bindAll]
  -- 4 recursive iterations of `j0`: (4,0) → (3,4) → (2,7) → (1,9) → (0,10)
  let baseEnv : Fir.Env :=
    Src.NatMap.insert (Src.NatMap.insert (Src.NatMap.insert (Src.NatMap.insert .leaf 0 (.lit (.nat 4)))
      1 (.ctor cloBoxInfo [.lit (.nat 4), .lit (.str "ix")])) 2 (.lit (.nat 4))) 3 (.lit (.nat 4))
  let loopBody : Fir.Code :=
    .bind 6 (.prim .natBeq [.var 4, .lit (.nat 0)]) <|
    .case 6
      [ .mk kBoolTrue (.ret (.var 5)),
        .mk kBoolFalse
          (.bind 7 (.prim .natAdd [.var 5, .var 4]) <|
           .bind 8 (.prim .natPred [.var 4]) <|
           .jmp 0 [.var 8, .var 7]) ]
      (some .trap)
  let loopJ : List Fir.JEntry :=
    [{ id := 0, charged := true, env := baseEnv, params := [4, 5], body := loopBody, isRec := true }]
  have step : ∀ (k a acc : Nat), a ≠ 0 →
      Fir.eval demoProgram (k + 1) ((baseEnv.insert 4 (.lit (.nat a))).insert 5 (.lit (.nat acc)))
        loopJ loopBody =
      Fir.eval demoProgram k ((baseEnv.insert 4 (.lit (.nat (a - 1)))).insert 5 (.lit (.nat (acc + a))))
        loopJ loopBody := by
    intro k a acc ha
    have hbeq : (a == 0) = false := beq_false_of_ne ha
    have hneTF : kBoolTrue ≠ kBoolFalse := by decide
    dsimp only [loopBody]
    rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
    simp only [Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval,
      FirFacts.get?_insert_ne _ _ (by decide : 5 ≠ 4), Src.NatMap.get?_insert_self,
      Fir.primResult, Fir.natArgs, Option.map_some, FirFacts.sem_natBeq, hbeq, hbf,
      Sem.Result.ofOption, Sem.Result.bind_ok]
    rw [Fir.eval_case]
    simp only [Src.NatMap.get?_insert_self, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor,
      Fir.evalAlts_cons, hneTF, ↓reduceIte]
    rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
    simp only [Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval,
      FirFacts.get?_insert_ne _ _ (by decide : 6 ≠ 5),
      FirFacts.get?_insert_ne _ _ (by decide : 6 ≠ 4),
      FirFacts.get?_insert_ne _ _ (by decide : 5 ≠ 4),
      Src.NatMap.get?_insert_self, Fir.primResult, Fir.natArgs, Option.map_some, FirFacts.sem_natAdd,
      Sem.Result.bind_ok]
    rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
    simp only [Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval,
      FirFacts.get?_insert_ne _ _ (by decide : 7 ≠ 4),
      FirFacts.get?_insert_ne _ _ (by decide : 6 ≠ 4),
      FirFacts.get?_insert_ne _ _ (by decide : 5 ≠ 4),
      Src.NatMap.get?_insert_self, Fir.primResult, Fir.natArgs, Option.map_some, FirFacts.sem_natPred,
      Sem.Result.bind_ok]
    rw [Fir.eval_jmp]
    simp only [loopJ, Fir.lookupJ, ↓reduceIte, Fir.evalArgs, Fir.Arg.eval,
      Src.NatMap.get?_insert_self, FirFacts.get?_insert_ne _ _ (by decide : 8 ≠ 7),
      Sem.Result.ofOption, Sem.Result.bind_ok, Fir.jumpTo, List.length_cons, List.length_nil,
      Sem.later, Fir.JEntry.after, Fir.bindAll]
    rfl
  change Fir.eval demoProgram 19 ((baseEnv.insert 4 (.lit (.nat 4))).insert 5 (.lit (.nat 0)))
    loopJ loopBody = .ok (.lit (.nat 10))
  rw [step 18 4 0 (by decide)]
  rw [step 17 3 4 (by decide)]
  rw [step 16 2 7 (by decide)]
  rw [step 15 1 9 (by decide)]
  -- Base case `(0, 10)` returns `10`
  dsimp only [loopBody]
  rw [Fir.eval_bindRhs (hr := by intro _ _ h; cases h)]
  simp only [Fir.evalRhs, Fir.evalArgs, Fir.Arg.eval,
    FirFacts.get?_insert_ne _ _ (by decide : 5 ≠ 4), Src.NatMap.get?_insert_self,
    Fir.primResult, Fir.natArgs, Option.map_some, FirFacts.sem_natBeq, beq_self_eq_true, hbt,
    Sem.Result.ofOption, Sem.Result.bind_ok]
  rw [Fir.eval_case]
  simp only [Src.NatMap.get?_insert_self, Sem.Result.ofOption, Sem.Result.bind_ok, Fir.Val.asCtor,
    Fir.evalAlts_cons, ↓reduceIte]
  rw [Fir.eval_ret]
  simp [Fir.Arg.eval, FirFacts.get?_insert_ne _ _ (by decide : 6 ≠ 5), Src.NatMap.get?_insert_self,
    Sem.Result.ofOption]

/-- info: 'IxCC.AiurBackend.Audit.demoProgram_lowers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms demoProgram_lowers

/-- info: 'IxCC.AiurBackend.Audit.demoProgram_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms demoProgram_runs

/-! ## 5. Composition with the Compiler's Front Half (`IxCCAiur.Compose`)

The lowered program is the Fir program `Recheck.runFir` makes. `Recheck.front_fir`
is the front half's refinement down to Fir; `Compose.entry_source_backward` and
`Compose.circuit_source_backward_goldilocks` read an accepted run at the source
evaluator **with the stuck-source disjunct**; the `…_sound` forms take source
progress on the input (`Compose.NeverStuck`) as a hypothesis. -/

/--
info: @Recheck.front_fir : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f → Sem.RefinesOn (f.Covered c) { p := f.src, ch := f.checked } f.fir
-/
#guard_msgs (whitespace := lax) in
#check @Recheck.front_fir

/--
info: @Recheck.runLir_runFir : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.Front},
  Recheck.runLir cfg P c = Except.ok f →
    Recheck.runFir cfg P c = Except.ok { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir }
-/
#guard_msgs (whitespace := lax) in
#check @Recheck.runLir_runFir

/--
info: @Compose.source_of_fir_run : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {i : ℕ} {g : FunId},
      f.fir.exports[i]? = some g →
        ∀ {ns : List ℕ} {k : ℕ} {w : Val},
          run f.fir k g (List.map (fun n => Val.lit (Lit.nat n)) ns) = Sem.Result.ok w →
            f.Covered c (i, ns) →
              (∃ k' v, Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k' = Sem.Result.ok v ∧ Sem.Lang.ObsEq v w) ∨
                ∃ k', Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k' = Sem.Result.stuck
-/
#guard_msgs (whitespace := lax) in
#check @Compose.source_of_fir_run

/--
info: @Compose.entry_source_backward : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {cfg : Recheck.Config}
  {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ} {world : Aiur.Generic.SourceSemantics.World F},
      FieldCompatible F →
        LoweredWorld f.fir prog world →
          ∀ {i : ℕ} {g : FunId},
            f.fir.exports[i]? = some g →
              ∀ {args : List (Aiur.SourceValue F)} {h' : Aiur.Heap F} {r : Aiur.SourceValue F},
                Aiur.Generic.SourceSemantics.EvalFn world (qualified (entryName i)) args [] r h' →
                  ∃ ns w,
                    (∀ n ∈ ns, n < natLimit) ∧
                      args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                        VR f.fir objQName bytesQName h' w r ∧
                          (f.Covered c (i, ns) →
                            (∃ k v,
                                Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k = Sem.Result.ok v ∧
                                  Sem.Lang.ObsEq v w) ∨
                              ∃ k, Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k = Sem.Result.stuck)
-/
#guard_msgs (whitespace := lax) in
#check @Compose.entry_source_backward

/--
info: @Compose.entry_source_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {cfg : Recheck.Config}
  {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ} {world : Aiur.Generic.SourceSemantics.World F},
      FieldCompatible F →
        LoweredWorld f.fir prog world →
          ∀ {i : ℕ} {g : FunId},
            f.fir.exports[i]? = some g →
              ∀ {args : List (Aiur.SourceValue F)} {h' : Aiur.Heap F} {r : Aiur.SourceValue F},
                Aiur.Generic.SourceSemantics.EvalFn world (qualified (entryName i)) args [] r h' →
                  (∀ (ns : List ℕ),
                      args = List.map (fun n => Aiur.Value.field ↑n) ns →
                        Compose.NeverStuck { p := f.src, ch := f.checked } (i, ns)) →
                    ∃ ns w,
                      (∀ n ∈ ns, n < natLimit) ∧
                        args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                          VR f.fir objQName bytesQName h' w r ∧
                            (f.Covered c (i, ns) →
                              ∃ k v,
                                Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k = Sem.Result.ok v ∧
                                  Sem.Lang.ObsEq v w)
-/
#guard_msgs (whitespace := lax) in
#check @Compose.entry_source_sound

/--
info: @Compose.circuit_source_backward_goldilocks : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ} {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
      {id : String → Except String ℕ} (prepared : Aiur.Modules.Prepared moduleProg),
      LoweredWorld f.fir prog prepared.environment.source.world →
        ∀ (compiled : Aiur.Optimized.ModulesArtifact prepared)
          (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact) {dcfg : Aiur.Optimized.Depth.Config},
          Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg →
            dcfg.bits ≤ 24 →
              ∀ (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id),
                plan.WellFormedActivation →
                  ∀ {external : String}
                    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances},
                    prepared.find? external = some entry →
                      ∀ {i : ℕ} {g : FunId},
                        entry.resolved.name = qualified (entryName i) →
                          f.fir.exports[i]? = some g →
                            ∀ {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F},
                              rom.Valid →
                                ∀ {args : List (Aiur.SourceValue Aiur.Library.U32.Goldilocks.F)}
                                  {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
                                  {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
                                  {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F},
                                  Aiur.Circuit.Erasure.Signed compiled.circuit.system
                                      { channel := entry.resolved.name, args := wires, result := output } →
                                    ∀ {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F},
                                      Aiur.Optimized.Depth.erase dcfg root =
                                          Aiur.Circuit.Erasure.message compiled.circuit.system
                                            { channel := entry.resolved.name, args := wires, result := output } →
                                        root.channel ∉ dcfg.names →
                                          ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)},
                                            rows.length ≤ 2 ^ 39 →
                                              plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows =
                                                  Except.ok () →
                                                Aiur.DecodesValues compiled.specialized.program.enums wires
                                                    (Aiur.entryValues args) →
                                                  Aiur.WireValue.decode compiled.specialized.program.enums output =
                                                      some result →
                                                    ∃ value heap ns w,
                                                      (∀ n ∈ ns, n < natLimit) ∧
                                                        args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                                                          VR f.fir objQName bytesQName heap w value ∧
                                                            Aiur.Represents
                                                                (Aiur.WireROM.decode compiled.specialized.program.enums
                                                                  (Aiur.Circuit.Erasure.typedROM compiled.circuit.system
                                                                    rom))
                                                                heap value result ∧
                                                              (f.Covered c (i, ns) →
                                                                (∃ k v,
                                                                    Sem.Lang.run { p := f.src, ch := f.checked } (i, ns)
                                                                        k =
                                                                      Sem.Result.ok v ∧
                                                                    Sem.Lang.ObsEq v w) ∨
                                                                  ∃ k,
                                                                    Sem.Lang.run { p := f.src, ch := f.checked } (i, ns)
                                                                        k =
                                                                      Sem.Result.stuck)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Compose.circuit_source_backward_goldilocks

/-- info: 'IxCC.Recheck.front_fir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Recheck.front_fir

/-- info: 'IxCC.Recheck.runLir_runFir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Recheck.runLir_runFir

/-- info: 'IxCC.AiurBackend.Compose.lang_run_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.lang_run_of_run

/-- info: 'IxCC.AiurBackend.Compose.source_of_fir_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.source_of_fir_run

/-- info: 'IxCC.AiurBackend.Compose.entry_source_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.entry_source_backward

/-- info: 'IxCC.AiurBackend.Compose.entry_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.entry_source_sound

/-- info: 'IxCC.AiurBackend.Compose.circuit_source_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.circuit_source_backward_goldilocks

/-- info: 'IxCC.AiurBackend.Compose.circuit_source_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Compose.circuit_source_sound_goldilocks

/-! ## 6. The World Check, the Public Result and the `fib` Instance

`World.loweredWorld_of_check` replaces the world hypothesis by a Boolean on
the prepared source; it rests on `==` being equality on `Aiur.Generic.Expr`
(`Aiur.Generic.Expr.eq_of_beq`, in the `aiur` package). `Claim.Accepted` is the
bundle of what the circuit theorems assume about a claim, printed in full
below. `Claim.accepted_nat_backward` reads a `Prog::Obj::N(y)` result at the
source, and `Fib.accepted_backward` and `Fib.accepted_sound` are its instance
for the K1 `fib` closure, on which the kernel evaluates the front half
(`Fib.summary_fib`, by `decide +kernel`: no axiom beyond the three). -/

/--
info: @Aiur.Generic.Expr.eq_of_beq : ∀ {α : Type} [inst : BEq α] [LawfulBEq α] (a b : Aiur.Generic.Expr α),
  a.beq b = true → a = b
-/
#guard_msgs (whitespace := lax) in
#check @Aiur.Generic.Expr.eq_of_beq

/--
info: @World.loweredWorld_of_check : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F],
  FieldCompatible F →
    ∀ {P : Program} {prog : Aiur.Generic.Program ℕ},
      lowerProgram P = Except.ok prog →
        ∀ (s : Aiur.Generic.Source F), World.checkWorld s prog = true → LoweredWorld P prog s.world
-/
#guard_msgs (whitespace := lax) in
#check @World.loweredWorld_of_check

/--
info: def IxCC.AiurBackend.Claim.Accepted : {moduleProg : Aiur.Modules.Program Claim.G} →
  Aiur.Modules.Prepared moduleProg → ℕ → List (Aiur.SourceValue Claim.G) → Aiur.Value Claim.G → Prop :=
fun {moduleProg} prepared i args result =>
  ∃ id compiled physical dcfg plan external entry rom wires output root rows,
    Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
      dcfg.bits ≤ 24 ∧
        plan.WellFormedActivation ∧
          prepared.find? external = some entry ∧
            entry.resolved.name = qualified (entryName i) ∧
              rom.Valid ∧
                Aiur.Circuit.Erasure.Signed compiled.circuit.system
                    { channel := entry.resolved.name, args := wires, result := output } ∧
                  Aiur.Optimized.Depth.erase dcfg root =
                      Aiur.Circuit.Erasure.message compiled.circuit.system
                        { channel := entry.resolved.name, args := wires, result := output } ∧
                    root.channel ∉ dcfg.names ∧
                      rows.length ≤ 2 ^ 39 ∧
                        plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () ∧
                          Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args) ∧
                            Aiur.WireValue.decode compiled.specialized.program.enums output = some result
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#print Claim.Accepted

/--
info: @Claim.accepted_nat_backward : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ},
      lowerProgram f.fir = Except.ok prog →
        ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
          World.checkWorld prepared.environment.source prog = true →
            ∀ {i : ℕ} {g : FunId},
              f.fir.exports[i]? = some g →
                ∀ {as : List Claim.G} {y : Claim.G},
                  Claim.Accepted prepared i (List.map Aiur.Value.field as)
                      (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                    f.Covered c (i, List.map ZMod.val as) →
                      (∃ k v,
                          Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k = Sem.Result.ok v ∧
                            Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))) ∨
                        ∃ k, Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k = Sem.Result.stuck
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Claim.accepted_nat_backward

/--
info: Fib.summary_fib : Fib.summary
    (Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg IxCCTests.Recheck.Artifacts.Fib.program
      IxCCTests.Recheck.Artifacts.Fib.cert) =
  some (some 1, 1)
-/
#guard_msgs (whitespace := lax) in
#check @Fib.summary_fib

/--
info: @Fib.accepted_backward : ∀ {f : Recheck.FrontFir},
  Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg IxCCTests.Recheck.Artifacts.Fib.program
        IxCCTests.Recheck.Artifacts.Fib.cert =
      Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ},
      lowerProgram f.fir = Except.ok prog →
        ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
          World.checkWorld prepared.environment.source prog = true →
            ∀ {x y : Claim.G},
              Claim.Accepted prepared 0 [Aiur.Value.field x]
                  (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                (∃ k v,
                    Sem.Lang.run { p := f.src, ch := f.checked } (0, [ZMod.val x]) k = Sem.Result.ok v ∧
                      Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))) ∨
                  ∃ k, Sem.Lang.run { p := f.src, ch := f.checked } (0, [ZMod.val x]) k = Sem.Result.stuck
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Fib.accepted_backward

/--
info: @Fib.accepted_sound : ∀ {f : Recheck.FrontFir},
  Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg IxCCTests.Recheck.Artifacts.Fib.program
        IxCCTests.Recheck.Artifacts.Fib.cert =
      Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ},
      lowerProgram f.fir = Except.ok prog →
        ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
          World.checkWorld prepared.environment.source prog = true →
            ∀ {x y : Claim.G},
              Claim.Accepted prepared 0 [Aiur.Value.field x]
                  (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                Compose.NeverStuck { p := f.src, ch := f.checked } (0, [ZMod.val x]) →
                  ∃ k v,
                    Sem.Lang.run { p := f.src, ch := f.checked } (0, [ZMod.val x]) k = Sem.Result.ok v ∧
                      Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Fib.accepted_sound

/--
info: 'Aiur.Generic.Pattern.eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Aiur.Generic.Pattern.eq_of_beq

/--
info: 'Aiur.Generic.Expr.eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Aiur.Generic.Expr.eq_of_beq

/--
info: 'IxCC.AiurBackend.World.loweredWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms World.loweredWorld_of_check

/--
info: 'IxCC.AiurBackend.Claim.entry_source_backward_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.entry_source_backward_checked

/--
info: 'IxCC.AiurBackend.Claim.accepted_source_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.accepted_source_backward

/--
info: 'IxCC.AiurBackend.Claim.accepted_nat_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.accepted_nat_backward

/--
info: 'IxCC.AiurBackend.Claim.accepted_nat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.accepted_nat_sound

/--
info: 'IxCC.AiurBackend.Claim.accepted_enum_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.accepted_enum_backward

/--
info: 'IxCC.AiurBackend.Claim.accepted_enum_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Claim.accepted_enum_sound

/--
info: 'IxCC.AiurBackend.Fib.summary_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Fib.summary_fib

/--
info: 'IxCC.AiurBackend.Fib.accepted_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Fib.accepted_backward

/--
info: 'IxCC.AiurBackend.Fib.accepted_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Fib.accepted_sound

/-! ## 7. Without the Escape: Source Progress from the Shape Decision

`Progress.checkShape` is the production shape decision (`SrcShape.certOk` and
the root's instance) as a Boolean on the checked source, and
`Progress.neverStuck_of_checkShape` its soundness for `Compose.NeverStuck`, by
`SrcShape.neverStuck_checked` (`IxCC.Shape.Src.Hook`). `Instance.decision` is
one Boolean per closure on the front half's result, and `Fib.accepted`,
`Gcd.accepted` and the three of `IxCCAiur.Roots` are the statements **with no
disjunct and no progress hypothesis**: the kernel evaluates the decision
(`decide +kernel`). -/

/--
info: @Progress.neverStuck_of_checkShape : ∀ {src : Src.Program} {ch : Src.Relevance.Checked} {cert : SrcShape.Cert}
  {r : ℕ} {ns : List ℕ},
  Progress.checkShape src cert r ns.length = true → Compose.NeverStuck { p := src, ch := ch } (r, ns)
-/
#guard_msgs (whitespace := lax) in
#check @Progress.neverStuck_of_checkShape

/--
info: def IxCC.AiurBackend.Progress.checkShape : Src.Program → SrcShape.Cert → ℕ → ℕ → Bool :=
fun src cert r n =>
  SrcShape.certOk src cert &&
    match src.roots[r]? with
    | some (fst, c) =>
      cert.insts.any fun e => decide (e.1 = c) && decide (e.2.1 = []) && (Progress.resultAfter n e.2.2).isSome
    | none => false
-/
#guard_msgs (whitespace := lax) in
#print Progress.checkShape

/--
info: def IxCC.AiurBackend.Instance.decision : ℕ → Except Recheck.Err Recheck.FrontFir → Bool :=
fun n x =>
  match x with
  | Except.ok f =>
    f.fir.exports[0]?.isSome &&
      match f.src.roots[0]? with
      | some (fst, c) =>
        decide (Recheck.declaredParams f.src c = some n) &&
          Progress.checkShape f.src (SrcShape.Produce.produce f.src c) 0 n
      | none => false
  | Except.error a => false
-/
#guard_msgs (whitespace := lax) in
#print Instance.decision

/--
info: @Instance.accepted_nat : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {n : ℕ} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    Instance.decision n (Recheck.runFir cfg P c) = true →
      ∀ {prog : Aiur.Generic.Program ℕ},
        lowerProgram f.fir = Except.ok prog →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            World.checkWorld prepared.environment.source prog = true →
              ∀ {as : List Claim.G},
                as.length = n →
                  ∀ {y : Claim.G},
                    Claim.Accepted prepared 0 (List.map Aiur.Value.field as)
                        (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                      ∃ k v,
                        Sem.Lang.run { p := f.src, ch := f.checked } (0, List.map ZMod.val as) k = Sem.Result.ok v ∧
                          Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Instance.accepted_nat

/--
info: Fib.decision_fib : Instance.decision 1
    (Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg IxCCTests.Recheck.Artifacts.Fib.program
      IxCCTests.Recheck.Artifacts.Fib.cert) =
  true
-/
#guard_msgs (whitespace := lax) in
#check @Fib.decision_fib

/--
info: @Fib.accepted : ∀ {f : Recheck.FrontFir},
  Recheck.runFir IxCCTests.Recheck.Artifacts.Fib.cfg IxCCTests.Recheck.Artifacts.Fib.program
        IxCCTests.Recheck.Artifacts.Fib.cert =
      Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ},
      lowerProgram f.fir = Except.ok prog →
        ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
          World.checkWorld prepared.environment.source prog = true →
            ∀ {x y : Claim.G},
              Claim.Accepted prepared 0 [Aiur.Value.field x]
                  (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                ∃ k v,
                  Sem.Lang.run { p := f.src, ch := f.checked } (0, [ZMod.val x]) k = Sem.Result.ok v ∧
                    Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Fib.accepted

/--
info: @Gcd.accepted : ∀ {f : Recheck.FrontFir},
  Recheck.runFir IxCCTests.Recheck.Artifacts.Gcd.cfg IxCCTests.Recheck.Artifacts.Gcd.program
        IxCCTests.Recheck.Artifacts.Gcd.cert =
      Except.ok f →
    ∀ {prog : Aiur.Generic.Program ℕ},
      lowerProgram f.fir = Except.ok prog →
        ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
          World.checkWorld prepared.environment.source prog = true →
            ∀ {a b y : Claim.G},
              Claim.Accepted prepared 0 [Aiur.Value.field a, Aiur.Value.field b]
                  (Aiur.Value.construct Claim.G objQName "N" [Aiur.Value.field Claim.G y]) →
                ∃ k v,
                  Sem.Lang.run { p := f.src, ch := f.checked } (0, [ZMod.val a, ZMod.val b]) k = Sem.Result.ok v ∧
                    Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Gcd.accepted

/--
info: 'IxCC.AiurBackend.Progress.neverStuck_of_checkShape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Progress.neverStuck_of_checkShape

/--
info: 'IxCC.AiurBackend.Progress.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Progress.accepted_nat

/--
info: 'IxCC.AiurBackend.Progress.accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Progress.accepted_enum

/--
info: 'IxCC.AiurBackend.Instance.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Instance.accepted_nat

/--
info: 'IxCC.AiurBackend.Fib.decision_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Fib.decision_fib

/--
info: 'IxCC.AiurBackend.Fib.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Fib.accepted

/--
info: 'IxCC.AiurBackend.Gcd.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Gcd.accepted

/--
info: 'IxCC.AiurBackend.EvenOdd.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EvenOdd.accepted

/--
info: 'IxCC.AiurBackend.Sfib.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Sfib.accepted

/--
info: 'IxCC.AiurBackend.Tak.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Tak.accepted

/-! ## 8. Compiled Artifact Certificate (`IxCCAiur.CompiledCert`) -/

/--
info: 'IxCC.AiurBackend.CompiledCert.Cert.accepted_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.Cert.accepted_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.Cert.accepted_nat_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.Cert.accepted_nat_backward

/--
info: 'IxCC.AiurBackend.CompiledCert.Cert.accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.Cert.accepted_nat

/-! ## 9. Typed / Unboxed Lowering, Peephole, and Claim Audit (`TypedWorld`, `TypedGadgets`, `Peephole`, `TypedBackward`, `TypedClaim`) -/

/--
info: 'IxCC.AiurBackend.TypedWorld.u8ByteSpec_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWorld.u8ByteSpec_of_check

/--
info: 'IxCC.AiurBackend.TypedWorld.u32Contracts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWorld.u32Contracts_of_check

/--
info: 'IxCC.AiurBackend.TypedGadgets.U32Contracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.U32Contracts.ofCheck

/--
info: 'IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.fieldCompatible64_goldilocks

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_check_u8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_check_u8

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_check_u16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_check_u16

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_check_u24' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_check_u24

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_check_u56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_check_u56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_sub_borrow_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_sub_borrow_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_mul_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_mul_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_divmod_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_divmod_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_pow_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_pow_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_gcd_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_gcd_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_shl_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_shl_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_shr_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_shr_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_u32_of_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_u32_of_field

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_u32_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_u32_complement

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_u32_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_u32_div

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_u32_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_u32_mod

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_u32_shr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_u32_shr

/--
info: 'IxCC.AiurBackend.Peephole.isPlainExpr_rewriteExpr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.isPlainExpr_rewriteExpr

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_add3_left_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_add3_left_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_add3_right_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_add3_right_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_rotr16_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_rotr16_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_rotr8_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_rotr8_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_xor_rotr12_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_xor_rotr12_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_xor_rotr7_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_xor_rotr7_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_byteShr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_byteShr_sound

/--
info: 'IxCC.AiurBackend.Peephole.evalExpr_byteShl_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.evalExpr_byteShl_sound

/--
info: 'IxCC.AiurBackend.Peephole.u32Rotr8_contract_of_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.u32Rotr8_contract_of_body

/--
info: 'IxCC.AiurBackend.Peephole.u32Rotr16_contract_of_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.u32Rotr16_contract_of_body

/--
info: 'IxCC.AiurBackend.Peephole.u32XorRotr7_contract_of_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.u32XorRotr7_contract_of_body

/--
info: 'IxCC.AiurBackend.Peephole.u32XorRotr12_contract_of_body' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.u32XorRotr12_contract_of_body

/--
info: 'IxCC.AiurBackend.Peephole.u32Add3_check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Peephole.u32Add3_check_sound

/--
info: 'IxCC.AiurBackend.TypedBackward.eval_u32_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.eval_u32_mul

/--
info: 'IxCC.AiurBackend.TypedBackward.eval_u32_shl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.eval_u32_shl

/--
info: 'IxCC.AiurBackend.TypedBackward.typedLoweredWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typedLoweredWorld_of_check

/--
info: 'IxCC.AiurBackend.TypedBackward.typedLoweredWorld_of_check_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typedLoweredWorld_of_check_all

/--
info: 'IxCC.AiurBackend.TypedBackward.typedLoweredWorld_of_natCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typedLoweredWorld_of_natCore

/--
info: 'IxCC.AiurBackend.TypedBackward.evalExprN_of_rewriteExpr_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.evalExprN_of_rewriteExpr_clean

/--
info: 'IxCC.AiurBackend.TypedBackward.eval_tCodeE_sound_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.eval_tCodeE_sound_N

/--
info: 'IxCC.AiurBackend.TypedBackward.typed_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typed_backward_sound

/--
info: 'IxCC.AiurBackend.TypedBackward.typed_entry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typed_entry_backward_sound

/--
info: 'IxCC.AiurBackend.TypedBackward.typed_circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typed_circuit_sound

/--
info: 'IxCC.AiurBackend.TypedBackward.typed_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typed_circuit_sound_goldilocks

/--
info: 'IxCC.AiurBackend.TypedClaim.check_of_inferCheckedShapes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.check_of_inferCheckedShapes

/--
info: 'IxCC.AiurBackend.TypedClaim.shapeSound_of_inferCheckedShapes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.shapeSound_of_inferCheckedShapes

/-- info: 'IxCC.AiurBackend.TypedClaim.result_fieldNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.result_fieldNat

/-- info: 'IxCC.AiurBackend.TypedClaim.result_typed_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.result_typed_enum

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_entry_source_backward_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_entry_source_backward_checked

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_entry_source_sound_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_entry_source_sound_checked

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_circuit_source_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_circuit_source_backward_goldilocks

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_circuit_source_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_circuit_source_sound_goldilocks

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_source_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_source_backward

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_nat_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_nat_backward

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_nat_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_nat_sound

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_nat

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_enum_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_enum_backward

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_enum

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_obj_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_obj_nat

/--
info: 'IxCC.AiurBackend.TypedClaim.typed_accepted_obj_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedClaim.typed_accepted_obj_enum

/-! ## 9. Certified Witness-Stream Ingress (`WitnessIO`) & Compression Intrinsics (`CompressionIntrinsics`) -/

/--
info: 'IxCC.AiurBackend.WitnessIO.byteListDecode_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.byteListDecode_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.byteStreamDecode_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.byteStreamDecode_complete

/--
info: 'IxCC.AiurBackend.WitnessIO.dataByteListDecode_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.dataByteListDecode_complete

/--
info: 'IxCC.AiurBackend.WitnessIO.starkIOWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.starkIOWorld_of_check

/--
info: 'IxCC.AiurBackend.WitnessIO.kzgIOWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.kzgIOWorld_of_check

/--
info: 'IxCC.AiurBackend.WitnessIO.starkIo_read_byte_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.starkIo_read_byte_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.starkIo_read_channel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.starkIo_read_channel_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.kzgIo_sized_channel_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.kzgIo_sized_channel_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.kzgIo_read_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.kzgIo_read_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.witness_stream_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.witness_stream_exists

/--
info: 'IxCC.AiurBackend.WitnessIO.witness_wrapper_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.witness_wrapper_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.witness_wrapper_assertOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.witness_wrapper_assertOk_sound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.bls12381_emulated_product_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.bls12381_emulated_product_bound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.bls12381_emulated_reduction_bound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.bls12381_emulated_reduction_bound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsics.compressionOp_plain' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.compressionOp_plain

/-- info: 'IxCC.AiurBackend.CompressionIntrinsics.compressionOpBody_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.compressionOpBody_plain

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.lowerCompressionOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.lowerCompressionOps_plain

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.isPlainExpr_aliasEntryBody' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.isPlainExpr_aliasEntryBody

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.aliasEntry_passthrough_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.aliasEntry_passthrough_sound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.aliasEntry_assertOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.aliasEntry_assertOk_sound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.aliasEntry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.aliasEntry_sound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsics.aliasEntry_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsics.aliasEntry_sound_of_check

/-! ## 10. IxVM Witness-Stream I/O, Aliased Typed Certificates & End-to-End IxCK Soundness -/

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIOWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIOWorld_of_check

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIOWorld_of_blake3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIOWorld_of_blake3

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_byte_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_byte_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_stream_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_claim_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_claim_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_info_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_info_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_tag_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_tag_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_nil_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_stream_nil_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_cons_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_stream_cons_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_stream_step_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.streamToDataByteList_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.streamToDataByteList_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.dataByteListToStream_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.dataByteListToStream_sound

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.evalFn_alias_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.AliasedTypedCert.evalFn_alias_of_checkMemo

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.accepted_assertOk_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.AliasedTypedCert.accepted_assertOk_nat

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_acceptsRef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.entryCheckSlice_acceptsRef

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_strongModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.entryCheckSlice_strongModel

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_no_proof_of_False' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.entryCheckSlice_no_proof_of_False

/--
info: 'IxCCAiur.IxVM.Soundness.entryCheckSlice_no_proof_of_Empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.entryCheckSlice_no_proof_of_Empty

/--
info: 'IxCCAiur.IxVM.Soundness.typedCert_ixvm_general_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.typedCert_ixvm_general_sound

/--
info: 'IxCCAiur.IxVM.Soundness.typedCert_ixvm_slice_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.typedCert_ixvm_slice_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliased_ixvm_entry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.aliased_ixvm_entry_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_general_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_general_sound

/--
info: 'IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_slice_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.Soundness.aliasedTypedCert_ixvm_slice_sound

/-- info: 'IxCC.AiurBackend.GuessLowerProof.evalRhs_foldWord64Rhs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.evalRhs_foldWord64Rhs

/--
info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64SubStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.eval_foldWord64SubStep

/--
info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64VarSubStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.eval_foldWord64VarSubStep

/--
info: 'IxCC.AiurBackend.GuessLowerProof.eval_foldWord64VarSubStep_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.eval_foldWord64VarSubStep_ofNat

/--
info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FuelErase.evalCall_fuelErase_exact

/--
info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_erased' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FuelErase.evalCall_fuelErase_erased

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_sub_borrow_u8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_sub_borrow_u8

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_sub_borrow_u16' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_sub_borrow_u16

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_divmod_u8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_divmod_u8

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_divmod_256_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_divmod_256_56

/--
info: 'IxCC.AiurBackend.TypedGadgets.eval_divmod_small_56' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedGadgets.eval_divmod_small_56

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase_lit

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_nullary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase_nullary

/--
info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SplitFastpath.evalCall_splitFastpath

/--
info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolyFunSpecialize.evalCall_polyFunSpecialize

/--
info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize_export' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolyFunSpecialize.evalCall_polyFunSpecialize_export

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain_lit

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_of_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain_of_clock

/--
info: 'IxCC.AiurBackend.FirPassCompose.firChain_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.firChain_of_runs

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_backward_sound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.typed_backward_sound_firChain

/--
info: 'IxCC.AiurBackend.InlineFuseProof.checkInlineFuseSideCond_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms InlineFuseProof.checkInlineFuseSideCond_sound

/--
info: 'IxCC.AiurBackend.InlineFuseProof.inlineFuse_backward_checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms InlineFuseProof.inlineFuse_backward_checked

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_info_words_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_info_words_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_read_tag_words_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_read_tag_words_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_cons2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_stream_cons2_sound

/--
info: 'IxCC.AiurBackend.WitnessIO.ixvmIo_stream_cons4_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms WitnessIO.ixvmIo_stream_cons4_sound

/--
info: 'IxCC.AiurBackend.BigNatProof.evalExprN_bigNatLit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.evalExprN_bigNatLit_sound

/--
info: 'IxCC.AiurBackend.BigNatProof.bigNatLower_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.bigNatLower_sound_of_check

/--
info: 'IxCC.AiurBackend.PtrEqReflect.evalCall_refl_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PtrEqReflect.evalCall_refl_of_checkReflEq

/--
info: 'IxCC.AiurBackend.TypedBackward.TVR_heapValueEq_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.TVR_heapValueEq_inj

/--
info: 'IxCC.AiurBackend.TypedBackward.eval_ptrEqWrapperBody_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.eval_ptrEqWrapperBody_sound

/--
info: 'IxCC.AiurBackend.BigNatProof.RepLimbsC_heapValueEq_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.RepLimbsC_heapValueEq_inj

/--
info: 'IxCC.AiurBackend.BigNatProof.eval_bigPtrEq_wrapper_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.eval_bigPtrEq_wrapper_sound

/-! ## 11. Certified Bytes, Fixed-Size BLAKE3, Binary Codec, and Pure Container Precompiles -/

/--
info: 'IxCC.AiurBackend.BytesPrimSpec.bytesPrimFunctions_plain' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimSpec.bytesPrimFunctions_plain

/--
info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimSpec.BytesPrimContracts.ofCheck

/--
info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks

/--
info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimSpec.BytesPrimContracts.ofCheckBN254

/--
info: 'IxCC.AiurBackend.BytesPrimSpec.BytesPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimSpec.BytesPrimContracts.ofCheckBLS12381

/--
info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.lowerBytesPrimOps_plain

/--
info: 'IxCC.AiurBackend.BytesPrimLink.checkBytesPrimLinkedWorld_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.checkBytesPrimLinkedWorld_sound

/--
info: 'IxCC.AiurBackend.BytesPrimLink.evalFn_bytesPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.evalFn_bytesPrimOp_sound

/--
info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.lowerBytesPrimOps_backward

/--
info: 'IxCC.AiurBackend.BytesPrimLink.lowerBytesPrimOps_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.lowerBytesPrimOps_backward_goldilocks

/--
info: 'IxCC.AiurBackend.BytesPrimLink.accepted_bytesPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BytesPrimLink.accepted_bytesPrim_nat

/--
info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.CodecPrimContracts.ofCheck

/--
info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.CodecPrimContracts.ofCheckGoldilocks

/--
info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.CodecPrimContracts.ofCheckBN254

/--
info: 'IxCC.AiurBackend.CodecPrimSpec.CodecPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.CodecPrimContracts.ofCheckBLS12381

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.decodeTagN0_encodeTagN0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.decodeTagN0_encodeTagN0

/-- info: 'IxCC.AiurBackend.CodecPrimSpec.decodeTagN4_encodeTagN4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimSpec.decodeTagN4_encodeTagN4

/--
info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.lowerCodecPrimOps_plain

/--
info: 'IxCC.AiurBackend.CodecPrimLink.evalFn_codecPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.evalFn_codecPrimOp_sound

/--
info: 'IxCC.AiurBackend.CodecPrimLink.lowerCodecPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.lowerCodecPrimOps_backward

/--
info: 'IxCC.AiurBackend.CodecPrimLink.accepted_codecPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.accepted_codecPrim_nat

/--
info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.codecPrimCert_assertOk_goldilocks

/--
info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.codecPrimCert_assertOk_bn254

/--
info: 'IxCC.AiurBackend.CodecPrimLink.codecPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecPrimLink.codecPrimCert_assertOk_bls12381

/--
info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimSpec.ContainerPrimContracts.ofCheck

/--
info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimSpec.ContainerPrimContracts.ofCheckGoldilocks

/--
info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimSpec.ContainerPrimContracts.ofCheckBN254

/--
info: 'IxCC.AiurBackend.ContainerPrimSpec.ContainerPrimContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimSpec.ContainerPrimContracts.ofCheckBLS12381

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_plain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.lowerContainerPrimOps_plain

/-- info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.rewriteContainerTypesProgram_plain

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.evalFn_containerPrimOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.evalFn_containerPrimOp_sound

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.lowerContainerPrimOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.lowerContainerPrimOps_backward

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.rewriteContainerTypesProgram_backward

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.rewriteContainerTypesProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.rewriteContainerTypesProgram_backward_fields

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.accepted_containerPrim_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.accepted_containerPrim_nat

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.containerPrimCert_assertOk_goldilocks

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.containerPrimCert_assertOk_bn254

/--
info: 'IxCC.AiurBackend.ContainerPrimLink.containerPrimCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ContainerPrimLink.containerPrimCert_assertOk_bls12381

end IxCC.AiurBackend.Audit

namespace IxCC.AiurBackend.Audit

open IxCC.AiurBackend

/-! ## 10. Keyed / `derive_key` BLAKE3 (`Blake3KeyedSpec`) & Compression Intrinsics Soundness (`CompressionIntrinsicsProof`) -/

/--
info: @Blake3KeyedSpec.eval_compress_init_keyed_single_block : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Blake3Spec.Blake3Contracts world →
    ∀ {key : Blake3.Pure.CV} {bytes : List UInt8},
      bytes.length ≤ 64 →
        ∀ {r : Aiur.SourceValue F} {h h' : Aiur.Heap F},
          Aiur.Generic.SourceSemantics.EvalFn world "Blake3::compress_init"
              [Blake3Spec.vecV key, Blake3Spec.vecV (Blake3.Pure.blockWords bytes), Blake3Spec.u64v 0,
                Aiur.Value.field ↑bytes.length, Aiur.Value.field 27]
              h r h' →
            r = Blake3Spec.vecV (Blake3KeyedSpec.digestCVKeyed key bytes) ∧ h' = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.eval_compress_init_keyed_single_block
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.eval_compress_init_keyed_single_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.eval_compress_init_keyed_single_block

/--
info: @Blake3KeyedSpec.eval_keyed_single_block_digest : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Blake3Spec.Blake3Contracts world →
    ∀ {key : Blake3.Pure.CV} {bytes : List UInt8},
      bytes.length ≤ 64 →
        ∀ {rCV rDig : Aiur.SourceValue F} {h h1 h2 : Aiur.Heap F},
          Aiur.Generic.SourceSemantics.EvalFn world "Blake3::compress_init"
              [Blake3Spec.vecV key, Blake3Spec.vecV (Blake3.Pure.blockWords bytes), Blake3Spec.u64v 0,
                Aiur.Value.field ↑bytes.length, Aiur.Value.field 27]
              h rCV h1 →
            Aiur.Generic.SourceSemantics.EvalFn world "Blake3::digest_bytes" [rCV] h1 rDig h2 →
              rCV = Blake3Spec.vecV (Blake3KeyedSpec.digestCVKeyed key bytes) ∧
                rDig = Blake3Spec.digestV (Blake3KeyedSpec.digestKeyed key bytes) ∧ h2 = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.eval_keyed_single_block_digest
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.eval_keyed_single_block_digest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.eval_keyed_single_block_digest

/--
info: @Blake3KeyedSpec.eval_two_pass_derive_key_single_block : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Blake3Spec.Blake3Contracts world →
    ∀ {ctx : String} {bytes : List UInt8},
      ctx.toUTF8.data.toList.length ≤ 64 →
        bytes.length ≤ 64 →
          ∀ {rCtx rOut : Aiur.SourceValue F} {h h1 h2 : Aiur.Heap F},
            Aiur.Generic.SourceSemantics.EvalFn world "Blake3::compress_init"
                [Blake3Spec.vecV Blake3.Pure.iv, Blake3Spec.vecV (Blake3.Pure.blockWords ctx.toUTF8.data.toList),
                  Blake3Spec.u64v 0, Aiur.Value.field ↑ctx.toUTF8.data.toList.length, Aiur.Value.field 43]
                h rCtx h1 →
              Aiur.Generic.SourceSemantics.EvalFn world "Blake3::compress_init"
                  [rCtx, Blake3Spec.vecV (Blake3.Pure.blockWords bytes), Blake3Spec.u64v 0,
                    Aiur.Value.field ↑bytes.length, Aiur.Value.field 75]
                  h1 rOut h2 →
                rCtx = Blake3Spec.vecV (Blake3KeyedSpec.deriveKeyContextCV ctx.toUTF8.data.toList) ∧
                  rOut = Blake3Spec.vecV (Blake3KeyedSpec.digestCVDeriveKey ctx bytes) ∧ h2 = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.eval_two_pass_derive_key_single_block
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.eval_two_pass_derive_key_single_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.eval_two_pass_derive_key_single_block

/--
info: @Blake3KeyedSpec.evalMultiChunkKeyed_spec : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Aiur.Library.U32.Compatible F →
    Blake3Spec.Blake3Contracts world →
      ∀ {key : Blake3.Pure.CV} {bytes : List UInt8} {rCV rDig : Aiur.SourceValue F} {h h1 h2 : Aiur.Heap F},
        Blake3KeyedSpec.EvalMultiChunkWith world key Blake3KeyedSpec.flagKeyedHash bytes h rCV h1 →
          Aiur.Generic.SourceSemantics.EvalFn world "Blake3::digest_bytes" [rCV] h1 rDig h2 →
            rCV = Blake3Spec.vecV (Blake3KeyedSpec.digestCVKeyed key bytes) ∧
              rDig = Blake3Spec.digestV (Blake3KeyedSpec.digestKeyed key bytes) ∧ h2 = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.evalMultiChunkKeyed_spec
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.evalMultiChunkKeyed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.evalMultiChunkKeyed_spec

/--
info: @Blake3KeyedSpec.evalTwoPassDeriveKey_multiChunk_spec : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Aiur.Library.U32.Compatible F →
    Blake3Spec.Blake3Contracts world →
      ∀ {ctx : String} {bytes : List UInt8} {ctxCV : Blake3.Pure.CV} {rOut rDig : Aiur.SourceValue F}
        {h h1 h2 h3 : Aiur.Heap F},
        Blake3KeyedSpec.EvalMultiChunkWith world Blake3.Pure.iv Blake3KeyedSpec.flagDeriveKeyContext
            ctx.toUTF8.data.toList h (Blake3Spec.vecV ctxCV) h1 →
          Blake3KeyedSpec.EvalMultiChunkWith world ctxCV Blake3KeyedSpec.flagDeriveKeyMaterial bytes h1 rOut h2 →
            Aiur.Generic.SourceSemantics.EvalFn world "Blake3::digest_bytes" [rOut] h2 rDig h3 →
              ctxCV = Blake3KeyedSpec.deriveKeyContextCV ctx.toUTF8.data.toList ∧
                rOut = Blake3Spec.vecV (Blake3KeyedSpec.digestCVDeriveKey ctx bytes) ∧
                  rDig = Blake3Spec.digestV (Blake3KeyedSpec.digestDeriveKey ctx bytes) ∧ h3 = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.evalTwoPassDeriveKey_multiChunk_spec
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.evalTwoPassDeriveKey_multiChunk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.evalTwoPassDeriveKey_multiChunk_spec

/--
info: @Blake3KeyedSpec.evalProtocolDomain_multiChunk_spec : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Aiur.Library.U32.Compatible F →
    Blake3Spec.Blake3Contracts world →
      ∀ (d : Blake3KeyedSpec.ProtocolDomain) {bytes : List UInt8} {rCV rDig : Aiur.SourceValue F}
        {h h1 h2 : Aiur.Heap F},
        Blake3KeyedSpec.EvalMultiChunkWith world d.pinnedCV d.domainFlags bytes h rCV h1 →
          Aiur.Generic.SourceSemantics.EvalFn world "Blake3::digest_bytes" [rCV] h1 rDig h2 →
            rCV = Blake3Spec.vecV (d.digestCVPure bytes) ∧ rDig = Blake3Spec.digestV (d.digestPure bytes) ∧ h2 = h
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.evalProtocolDomain_multiChunk_spec
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.evalProtocolDomain_multiChunk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.evalProtocolDomain_multiChunk_spec

/--
info: @Blake3KeyedSpec.Blake3KeyedContracts.ofCheck : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F],
  Aiur.Library.U32.Compatible F →
    ∀ {s : Aiur.Generic.Source F}, Blake3Spec.checkBlake3World s = true → Blake3KeyedSpec.Blake3KeyedContracts s.world
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.Blake3KeyedContracts.ofCheck
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.Blake3KeyedContracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.Blake3KeyedContracts.ofCheck

/--
info: @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckGoldilocks : ∀ {s : Aiur.Generic.Source Aiur.Library.U32.Goldilocks.F},
  Blake3Spec.checkBlake3World s = true → Blake3KeyedSpec.Blake3KeyedContracts s.world
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckGoldilocks
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.Blake3KeyedContracts.ofCheckGoldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.Blake3KeyedContracts.ofCheckGoldilocks

/--
info: @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBN254 : ∀ {s : Aiur.Generic.Source Aiur.Library.Field.BN254.F},
  Blake3Spec.checkBlake3World s = true → Blake3KeyedSpec.Blake3KeyedContracts s.world
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBN254
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBN254

/--
info: @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBLS12381 : ∀ {s : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F},
  Blake3Spec.checkBlake3World s = true → Blake3KeyedSpec.Blake3KeyedContracts s.world
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBLS12381
/-- info: 'IxCC.AiurBackend.Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake3KeyedSpec.Blake3KeyedContracts.ofCheckBLS12381

/--
info: @CompressionIntrinsicsProof.lowerCompressionOps_backward : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {wPruned wMid wOrig : Aiur.Generic.SourceSemantics.World F} {cfg : CompressionIntrinsics.CompressionConfig}
  {fns : List Lower.Fn},
  cfg.enums = [] →
    InlineFuseProof.SameAuxWorld wPruned wMid →
      InlineFuseProof.SameAuxWorld wMid wOrig →
        (List.map (fun x => x.name) fns).Nodup →
          (∀ f ∈ fns, (List.map Prod.fst f.params).Nodup) →
            (∀ f ∈ fns, Lower.isPlainExpr f.body = true) →
              InlineFuseProof.WorldHasFns wPruned (CompressionIntrinsics.lowerCompressionOps cfg fns) →
                InlineFuseProof.WorldHasFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                  InlineFuseProof.WorldProvidesFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                    InlineFuseProof.WorldHasFns wOrig fns →
                      InlineFuseProof.WorldProvidesFns wOrig fns →
                        (∀ (nm : String) (args : List (Aiur.SourceValue F))
                            (res : Aiur.Generic.SourceSemantics.Types × Aiur.Environment F ℕ × Aiur.Generic.Expr F),
                            (∀ f ∈ CompressionIntrinsics.lowerCompressionOps cfg fns, Lower.qualified f.name ≠ nm) →
                              wPruned.prepare nm args = Except.ok res → wMid.prepare nm args = Except.ok res) →
                          (∀ (nm : String) (args : List (Aiur.SourceValue F))
                              (res : Aiur.Generic.SourceSemantics.Types × Aiur.Environment F ℕ × Aiur.Generic.Expr F),
                              (∀ f' ∈ CompressionIntrinsics.lowerCompressionOpsCore cfg fns,
                                  Lower.qualified f'.name ≠ nm) →
                                wMid.prepare nm args = Except.ok res → wOrig.prepare nm args = Except.ok res) →
                            CompressionIntrinsicsProof.CompressionIntrinsicWorld wOrig
                                (CompressionIntrinsicsProof.activeCompressionBindings cfg) →
                              ∀ {nm : String} {args : List (Aiur.SourceValue F)} {h h' : Aiur.Heap F}
                                {r : Aiur.SourceValue F},
                                Aiur.Generic.SourceSemantics.EvalFn wPruned nm args h r h' →
                                  Aiur.Generic.SourceSemantics.EvalFn wOrig nm args h r h'
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.lowerCompressionOps_backward
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.lowerCompressionOps_backward

/--
info: @CompressionIntrinsicsProof.lowerCompressionOps_backward_goldilocks : ∀
  {wPruned wMid wOrig : Aiur.Generic.SourceSemantics.World CompressionIntrinsicsProof.GLF}
  {cfg : CompressionIntrinsics.CompressionConfig} {fns : List Lower.Fn},
  cfg.enums = [] →
    InlineFuseProof.SameAuxWorld wPruned wMid →
      InlineFuseProof.SameAuxWorld wMid wOrig →
        (List.map (fun x => x.name) fns).Nodup →
          (∀ f ∈ fns, (List.map Prod.fst f.params).Nodup) →
            (∀ f ∈ fns, Lower.isPlainExpr f.body = true) →
              InlineFuseProof.WorldHasFns wPruned (CompressionIntrinsics.lowerCompressionOps cfg fns) →
                InlineFuseProof.WorldHasFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                  InlineFuseProof.WorldProvidesFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                    InlineFuseProof.WorldHasFns wOrig fns →
                      InlineFuseProof.WorldProvidesFns wOrig fns →
                        (∀ (nm : String) (args : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF))
                            (res :
                              Aiur.Generic.SourceSemantics.Types ×
                                Aiur.Environment CompressionIntrinsicsProof.GLF ℕ ×
                                  Aiur.Generic.Expr CompressionIntrinsicsProof.GLF),
                            (∀ f ∈ CompressionIntrinsics.lowerCompressionOps cfg fns, Lower.qualified f.name ≠ nm) →
                              wPruned.prepare nm args = Except.ok res → wMid.prepare nm args = Except.ok res) →
                          (∀ (nm : String) (args : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF))
                              (res :
                                Aiur.Generic.SourceSemantics.Types ×
                                  Aiur.Environment CompressionIntrinsicsProof.GLF ℕ ×
                                    Aiur.Generic.Expr CompressionIntrinsicsProof.GLF),
                              (∀ f' ∈ CompressionIntrinsics.lowerCompressionOpsCore cfg fns,
                                  Lower.qualified f'.name ≠ nm) →
                                wMid.prepare nm args = Except.ok res → wOrig.prepare nm args = Except.ok res) →
                            CompressionIntrinsicsProof.CompressionIntrinsicWorld wOrig
                                (CompressionIntrinsicsProof.activeCompressionBindings cfg) →
                              ∀ {nm : String} {args : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF)}
                                {h h' : Aiur.Heap CompressionIntrinsicsProof.GLF}
                                {r : Aiur.SourceValue CompressionIntrinsicsProof.GLF},
                                Aiur.Generic.SourceSemantics.EvalFn wPruned nm args h r h' →
                                  Aiur.Generic.SourceSemantics.EvalFn wOrig nm args h r h'
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.lowerCompressionOps_backward_goldilocks
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.lowerCompressionOps_backward_goldilocks

/--
info: @CompressionIntrinsicsProof.lowerCompressionOps_backward_bn254 : ∀
  {wPruned wMid wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BN254.F}
  {cfg : CompressionIntrinsics.CompressionConfig} {fns : List Lower.Fn},
  cfg.enums = [] →
    InlineFuseProof.SameAuxWorld wPruned wMid →
      InlineFuseProof.SameAuxWorld wMid wOrig →
        (List.map (fun x => x.name) fns).Nodup →
          (∀ f ∈ fns, (List.map Prod.fst f.params).Nodup) →
            (∀ f ∈ fns, Lower.isPlainExpr f.body = true) →
              InlineFuseProof.WorldHasFns wPruned (CompressionIntrinsics.lowerCompressionOps cfg fns) →
                InlineFuseProof.WorldHasFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                  InlineFuseProof.WorldProvidesFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                    InlineFuseProof.WorldHasFns wOrig fns →
                      InlineFuseProof.WorldProvidesFns wOrig fns →
                        (∀ (nm : String) (args : List (Aiur.SourceValue Aiur.Library.Field.BN254.F))
                            (res :
                              Aiur.Generic.SourceSemantics.Types ×
                                Aiur.Environment Aiur.Library.Field.BN254.F ℕ ×
                                  Aiur.Generic.Expr Aiur.Library.Field.BN254.F),
                            (∀ f ∈ CompressionIntrinsics.lowerCompressionOps cfg fns, Lower.qualified f.name ≠ nm) →
                              wPruned.prepare nm args = Except.ok res → wMid.prepare nm args = Except.ok res) →
                          (∀ (nm : String) (args : List (Aiur.SourceValue Aiur.Library.Field.BN254.F))
                              (res :
                                Aiur.Generic.SourceSemantics.Types ×
                                  Aiur.Environment Aiur.Library.Field.BN254.F ℕ ×
                                    Aiur.Generic.Expr Aiur.Library.Field.BN254.F),
                              (∀ f' ∈ CompressionIntrinsics.lowerCompressionOpsCore cfg fns,
                                  Lower.qualified f'.name ≠ nm) →
                                wMid.prepare nm args = Except.ok res → wOrig.prepare nm args = Except.ok res) →
                            CompressionIntrinsicsProof.CompressionIntrinsicWorld wOrig
                                (CompressionIntrinsicsProof.activeCompressionBindings cfg) →
                              ∀ {nm : String} {args : List (Aiur.SourceValue Aiur.Library.Field.BN254.F)}
                                {h h' : Aiur.Heap Aiur.Library.Field.BN254.F}
                                {r : Aiur.SourceValue Aiur.Library.Field.BN254.F},
                                Aiur.Generic.SourceSemantics.EvalFn wPruned nm args h r h' →
                                  Aiur.Generic.SourceSemantics.EvalFn wOrig nm args h r h'
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.lowerCompressionOps_backward_bn254
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.lowerCompressionOps_backward_bn254

/--
info: @CompressionIntrinsicsProof.lowerCompressionOps_backward_bls12381 : ∀
  {wPruned wMid wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BLS12381.F}
  {cfg : CompressionIntrinsics.CompressionConfig} {fns : List Lower.Fn},
  cfg.enums = [] →
    InlineFuseProof.SameAuxWorld wPruned wMid →
      InlineFuseProof.SameAuxWorld wMid wOrig →
        (List.map (fun x => x.name) fns).Nodup →
          (∀ f ∈ fns, (List.map Prod.fst f.params).Nodup) →
            (∀ f ∈ fns, Lower.isPlainExpr f.body = true) →
              InlineFuseProof.WorldHasFns wPruned (CompressionIntrinsics.lowerCompressionOps cfg fns) →
                InlineFuseProof.WorldHasFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                  InlineFuseProof.WorldProvidesFns wMid (CompressionIntrinsics.lowerCompressionOpsCore cfg fns) →
                    InlineFuseProof.WorldHasFns wOrig fns →
                      InlineFuseProof.WorldProvidesFns wOrig fns →
                        (∀ (nm : String) (args : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F))
                            (res :
                              Aiur.Generic.SourceSemantics.Types ×
                                Aiur.Environment Aiur.Library.Field.BLS12381.F ℕ ×
                                  Aiur.Generic.Expr Aiur.Library.Field.BLS12381.F),
                            (∀ f ∈ CompressionIntrinsics.lowerCompressionOps cfg fns, Lower.qualified f.name ≠ nm) →
                              wPruned.prepare nm args = Except.ok res → wMid.prepare nm args = Except.ok res) →
                          (∀ (nm : String) (args : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F))
                              (res :
                                Aiur.Generic.SourceSemantics.Types ×
                                  Aiur.Environment Aiur.Library.Field.BLS12381.F ℕ ×
                                    Aiur.Generic.Expr Aiur.Library.Field.BLS12381.F),
                              (∀ f' ∈ CompressionIntrinsics.lowerCompressionOpsCore cfg fns,
                                  Lower.qualified f'.name ≠ nm) →
                                wMid.prepare nm args = Except.ok res → wOrig.prepare nm args = Except.ok res) →
                            CompressionIntrinsicsProof.CompressionIntrinsicWorld wOrig
                                (CompressionIntrinsicsProof.activeCompressionBindings cfg) →
                              ∀ {nm : String} {args : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F)}
                                {h h' : Aiur.Heap Aiur.Library.Field.BLS12381.F}
                                {r : Aiur.SourceValue Aiur.Library.Field.BLS12381.F},
                                Aiur.Generic.SourceSemantics.EvalFn wPruned nm args h r h' →
                                  Aiur.Generic.SourceSemantics.EvalFn wOrig nm args h r h'
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.lowerCompressionOps_backward_bls12381
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.lowerCompressionOps_backward_bls12381

/--
info: @CompressionIntrinsicsProof.CompressionCert.evalFn_target_of_checkMemo : ∀ {F : Type} [inst : Field F]
  [inst_1 : DecidableEq F] {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
  {lp : TypedLower.LoweredProgram} {compCfg : CompressionIntrinsics.CompressionConfig}
  {lpComp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program F}
  {prepared : Aiur.Modules.Prepared moduleProg} {i : ℕ} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  (∀ (n : ℕ), 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → ↑n ≠ 0) →
    ∀ {rom : Aiur.WidthROM F},
      rom.Valid →
        ∀ {args : List (Aiur.SourceValue F)} {result : Aiur.Value F} {wires : List (Aiur.WireValue F)}
          {output : Aiur.WireValue F},
          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
              { channel := cert.entry.resolved.name, args := wires, result := output } →
            ∀ {root : Aiur.Circuit.Message F},
              Aiur.Optimized.Depth.erase cert.dcfg root =
                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                root.channel ∉ cert.dcfg.names →
                  ∀ {rows : List (Aiur.Circuit.WeightedRow F)},
                    rows.length ≤ 2 ^ 39 →
                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires (Aiur.entryValues args) →
                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output = some result →
                            ∃ value heap,
                              Aiur.Represents
                                  (Aiur.WireROM.decode cert.compiled.specialized.program.enums
                                    (Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom))
                                  heap value result ∧
                                if cert.aliasSpec.assertOk = true then
                                  value = Aiur.Value.tuple [] ∧
                                    Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world
                                      (Lower.qualified (Lower.entryName i)) args [] (Aiur.Value.field 1) heap
                                else
                                  Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world
                                    (Lower.qualified (Lower.entryName i)) args [] value heap
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.CompressionCert.evalFn_target_of_checkMemo
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.evalFn_target_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.CompressionCert.evalFn_target_of_checkMemo

/--
info: @CompressionIntrinsicsProof.CompressionCert.accepted_assertOk_source : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)],
  TypedGadgets.FieldCompatible64 (ZMod p) →
    (∀ (n : ℕ), 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → ↑n ≠ 0) →
      Lower.natLimit ≤ p →
        ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
          Recheck.runFir cfg P c = Except.ok f →
            ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
              {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
              {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg} {i : ℕ}
              {g : Fir.FunId} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
              cert.aliasSpec.assertOk = true →
                f.fir.exports[i]? = some g →
                  ∀ {retR : TypedRep.Rep},
                    lp.exportReps[i]? = some retR →
                      retR.isFieldNat = true →
                        ∀ {sOrig : Aiur.Generic.Source (ZMod p)},
                          TypedWorld.checkTypedWorld sOrig lp = true →
                            ∀
                              (bridge :
                                CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world
                                  compCfg lp.program.functions sOrig.world)
                              {as : List (ZMod p)} {rom : Aiur.WidthROM (ZMod p)},
                              rom.Valid →
                                ∀ {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)},
                                  Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                                      { channel := cert.entry.resolved.name, args := wires, result := output } →
                                    ∀ {root : Aiur.Circuit.Message (ZMod p)},
                                      Aiur.Optimized.Depth.erase cert.dcfg root =
                                          Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                            { channel := cert.entry.resolved.name, args := wires, result := output } →
                                        root.channel ∉ cert.dcfg.names →
                                          ∀ {rows : List (Aiur.Circuit.WeightedRow (ZMod p))},
                                            rows.length ≤ 2 ^ 39 →
                                              cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows =
                                                  Except.ok () →
                                                Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                                    (Aiur.entryValues (List.map Aiur.Value.field as)) →
                                                  Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                                      some (Aiur.Value.tuple (ZMod p) []) →
                                                    f.Covered c (i, List.map ZMod.val as) →
                                                      ∀ {shapes : SrcShape.Cert},
                                                        Progress.checkShape f.src shapes i as.length = true →
                                                          ∃ k v,
                                                            Sem.Lang.run { p := f.src, ch := f.checked }
                                                                  (i, List.map ZMod.val as) k =
                                                                Sem.Result.ok v ∧
                                                              Sem.Lang.obs v = some (Sem.Obs.nat 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.CompressionCert.accepted_assertOk_source
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_assertOk_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.CompressionCert.accepted_assertOk_source

/--
info: @CompressionIntrinsicsProof.CompressionCert.accepted_witness_sound : ∀ {F : Type} [inst : Field F]
  [inst_1 : DecidableEq F] {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
  {lp : TypedLower.LoweredProgram} {compCfg : CompressionIntrinsics.CompressionConfig}
  {lpComp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program F}
  {prepared : Aiur.Modules.Prepared moduleProg} {i : ℕ} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  (∀ (n : ℕ), 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → ↑n ≠ 0) →
    cert.aliasSpec.assertOk = false →
      WitnessIO.StarkIOWorld prepared.environment.source.world →
        WitnessIO.KzgIOWorld prepared.environment.source.world →
          ∀ {wOrig : Aiur.Generic.SourceSemantics.World F}
            (bridge :
              CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                lp.program.functions wOrig)
            {checkFnName : String} {pubParams : List String} {channels : List (WitnessIO.WitnessChannelKind × ℕ)},
            Lower.hasDoubleColon checkFnName.toList = true →
              (pubParams ++ List.map WitnessIO.witnessVarName (List.range channels.length)).Nodup →
                Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified (Lower.entryName i)) pubParams
                    (Lower.qualifyExprF F (WitnessIO.witnessWrapperBody pubParams channels checkFnName)) →
                  ∀ {Spec : List (Aiur.SourceValue F) → List (List UInt8) → Prop},
                    (∀ (pubArgs : List (Aiur.SourceValue F)) (h1 h2 : Aiur.Heap F) (wPtrs : List (Aiur.SourceValue F))
                        (ws : List (List UInt8)),
                        List.Forall₂ (WitnessIO.ByteStreamRel h1) ws wPtrs →
                          Aiur.Generic.SourceSemantics.EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1
                              (Aiur.Value.field 1) h2 →
                            Spec pubArgs ws) →
                      ∀ {pub : List (Aiur.SourceValue F)} {rom : Aiur.WidthROM F},
                        rom.Valid →
                          ∀ {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F},
                            Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                                { channel := cert.entry.resolved.name, args := wires, result := output } →
                              ∀ {root : Aiur.Circuit.Message F},
                                Aiur.Optimized.Depth.erase cert.dcfg root =
                                    Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                      { channel := cert.entry.resolved.name, args := wires, result := output } →
                                  root.channel ∉ cert.dcfg.names →
                                    ∀ {rows : List (Aiur.Circuit.WeightedRow F)},
                                      rows.length ≤ 2 ^ 39 →
                                        cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                          Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                              (Aiur.entryValues pub) →
                                            Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                                some (Aiur.Value.field F 1) →
                                              ∃ ws,
                                                ws.length = channels.length ∧
                                                  (∀ b ∈ ws, WitnessIO.isValidByteList (List.map UInt8.toNat b)) ∧
                                                    Spec pub ws
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.CompressionCert.accepted_witness_sound
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_witness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.CompressionCert.accepted_witness_sound

/--
info: @CompressionIntrinsicsProof.CompressionCert.accepted_witness_assertOk_sound : ∀ {F : Type} [inst : Field F]
  [inst_1 : DecidableEq F] {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
  {lp : TypedLower.LoweredProgram} {compCfg : CompressionIntrinsics.CompressionConfig}
  {lpComp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program F}
  {prepared : Aiur.Modules.Prepared moduleProg} {i : ℕ} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  (∀ (n : ℕ), 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → ↑n ≠ 0) →
    cert.aliasSpec.assertOk = true →
      WitnessIO.StarkIOWorld prepared.environment.source.world →
        WitnessIO.KzgIOWorld prepared.environment.source.world →
          ∀ {wOrig : Aiur.Generic.SourceSemantics.World F}
            (bridge :
              CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                lp.program.functions wOrig)
            {checkFnName : String} {pubParams : List String} {channels : List (WitnessIO.WitnessChannelKind × ℕ)},
            Lower.hasDoubleColon checkFnName.toList = true →
              (pubParams ++ List.map WitnessIO.witnessVarName (List.range channels.length)).Nodup →
                Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified (Lower.entryName i)) pubParams
                    (Lower.qualifyExprF F (WitnessIO.witnessWrapperBody pubParams channels checkFnName)) →
                  ∀ {Spec : List (Aiur.SourceValue F) → List (List UInt8) → Prop},
                    (∀ (pubArgs : List (Aiur.SourceValue F)) (h1 h2 : Aiur.Heap F) (wPtrs : List (Aiur.SourceValue F))
                        (ws : List (List UInt8)),
                        List.Forall₂ (WitnessIO.ByteStreamRel h1) ws wPtrs →
                          Aiur.Generic.SourceSemantics.EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1
                              (Aiur.Value.field 1) h2 →
                            Spec pubArgs ws) →
                      ∀ {pub : List (Aiur.SourceValue F)} {rom : Aiur.WidthROM F},
                        rom.Valid →
                          ∀ {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F},
                            Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                                { channel := cert.entry.resolved.name, args := wires, result := output } →
                              ∀ {root : Aiur.Circuit.Message F},
                                Aiur.Optimized.Depth.erase cert.dcfg root =
                                    Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                      { channel := cert.entry.resolved.name, args := wires, result := output } →
                                  root.channel ∉ cert.dcfg.names →
                                    ∀ {rows : List (Aiur.Circuit.WeightedRow F)},
                                      rows.length ≤ 2 ^ 39 →
                                        cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                          Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                              (Aiur.entryValues pub) →
                                            Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                                some (Aiur.Value.tuple F []) →
                                              ∃ ws,
                                                ws.length = channels.length ∧
                                                  (∀ b ∈ ws, WitnessIO.isValidByteList (List.map UInt8.toNat b)) ∧
                                                    Spec pub ws
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.CompressionCert.accepted_witness_assertOk_sound
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_witness_assertOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.CompressionCert.accepted_witness_assertOk_sound

/--
info: @CompressionIntrinsicsProof.accepted_compression_nat : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {compCfg : CompressionIntrinsics.CompressionConfig},
      TypedBackward.natCoreProgram f.fir shapeCert = true →
        TypedLower.lowerProgram f.fir shapeCert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program CompressionIntrinsicsProof.GLF}
            (prepared : Aiur.Modules.Prepared moduleProg) {sOrig : Aiur.Generic.Source CompressionIntrinsicsProof.GLF},
            TypedWorld.checkTypedWorld sOrig lp = true →
              ∀
                (bridge :
                  CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                    lp.program.functions sOrig.world)
                {i : ℕ} {g : Fir.FunId},
                f.fir.exports[i]? = some g →
                  ∀ {retR : TypedRep.Rep},
                    lp.exportReps[i]? = some retR →
                      retR.isFieldNat = true →
                        ∀ {as : List CompressionIntrinsicsProof.GLF} {y : CompressionIntrinsicsProof.GLF},
                          Claim.Accepted prepared i (List.map Aiur.Value.field as) (Aiur.Value.field Claim.G y) →
                            f.Covered c (i, List.map ZMod.val as) →
                              ∀ {shapes : SrcShape.Cert},
                                Progress.checkShape f.src shapes i as.length = true →
                                  ∃ k v,
                                    Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                        Sem.Result.ok v ∧
                                      Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.accepted_compression_nat
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.accepted_compression_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.accepted_compression_nat

/--
info: @CompressionIntrinsicsProof.compressionCert_assertOk_goldilocks : ∀ {cfg : Recheck.Config} {P : Src.Program}
  {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
      {moduleProg : Aiur.Modules.Program CompressionIntrinsicsProof.GLF} {prepared : Aiur.Modules.Prepared moduleProg}
      {i : ℕ} {g : Fir.FunId} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
      cert.aliasSpec.assertOk = true →
        f.fir.exports[i]? = some g →
          ∀ {retR : TypedRep.Rep},
            lp.exportReps[i]? = some retR →
              retR.isFieldNat = true →
                ∀ {sOrig : Aiur.Generic.Source CompressionIntrinsicsProof.GLF},
                  TypedWorld.checkTypedWorld sOrig lp = true →
                    ∀
                      (bridge :
                        CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                          lp.program.functions sOrig.world)
                      {as : List CompressionIntrinsicsProof.GLF} {rom : Aiur.WidthROM CompressionIntrinsicsProof.GLF},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue CompressionIntrinsicsProof.GLF)}
                          {output : Aiur.WireValue CompressionIntrinsicsProof.GLF},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message CompressionIntrinsicsProof.GLF},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow CompressionIntrinsicsProof.GLF)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues (List.map Aiur.Value.field as)) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple CompressionIntrinsicsProof.GLF []) →
                                            f.Covered c (i, List.map ZMod.val as) →
                                              ∀ {shapes : SrcShape.Cert},
                                                Progress.checkShape f.src shapes i as.length = true →
                                                  ∃ k v,
                                                    Sem.Lang.run { p := f.src, ch := f.checked }
                                                          (i, List.map ZMod.val as) k =
                                                        Sem.Result.ok v ∧
                                                      Sem.Lang.obs v = some (Sem.Obs.nat 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_assertOk_goldilocks
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_assertOk_goldilocks

/--
info: @CompressionIntrinsicsProof.compressionCert_witness_goldilocks : ∀ {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
  {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
  {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
  {moduleProg : Aiur.Modules.Program CompressionIntrinsicsProof.GLF} {prepared : Aiur.Modules.Prepared moduleProg}
  {i : ℕ} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  cert.aliasSpec.assertOk = true →
    WitnessIO.StarkIOWorld prepared.environment.source.world →
      WitnessIO.KzgIOWorld prepared.environment.source.world →
        ∀ {wOrig : Aiur.Generic.SourceSemantics.World CompressionIntrinsicsProof.GLF}
          (bridge :
            CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
              lp.program.functions wOrig)
          {checkFnName : String} {pubParams : List String} {channels : List (WitnessIO.WitnessChannelKind × ℕ)},
          Lower.hasDoubleColon checkFnName.toList = true →
            (pubParams ++ List.map WitnessIO.witnessVarName (List.range channels.length)).Nodup →
              Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified (Lower.entryName i)) pubParams
                  (Lower.qualifyExprF CompressionIntrinsicsProof.GLF
                    (WitnessIO.witnessWrapperBody pubParams channels checkFnName)) →
                ∀ {Spec : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF) → List (List UInt8) → Prop},
                  (∀ (pubArgs : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF))
                      (h1 h2 : Aiur.Heap CompressionIntrinsicsProof.GLF)
                      (wPtrs : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF)) (ws : List (List UInt8)),
                      List.Forall₂ (WitnessIO.ByteStreamRel h1) ws wPtrs →
                        Aiur.Generic.SourceSemantics.EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (Aiur.Value.field 1)
                            h2 →
                          Spec pubArgs ws) →
                    ∀ {pub : List (Aiur.SourceValue CompressionIntrinsicsProof.GLF)}
                      {rom : Aiur.WidthROM CompressionIntrinsicsProof.GLF},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue CompressionIntrinsicsProof.GLF)}
                          {output : Aiur.WireValue CompressionIntrinsicsProof.GLF},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message CompressionIntrinsicsProof.GLF},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow CompressionIntrinsicsProof.GLF)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues pub) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple CompressionIntrinsicsProof.GLF []) →
                                            ∃ ws,
                                              ws.length = channels.length ∧
                                                (∀ b ∈ ws, WitnessIO.isValidByteList (List.map UInt8.toNat b)) ∧
                                                  Spec pub ws
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_witness_goldilocks
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_witness_goldilocks

/--
info: @CompressionIntrinsicsProof.compressionCert_assertOk_bn254 : ∀ {cfg : Recheck.Config} {P : Src.Program}
  {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
      {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F} {prepared : Aiur.Modules.Prepared moduleProg}
      {i : ℕ} {g : Fir.FunId} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
      cert.aliasSpec.assertOk = true →
        f.fir.exports[i]? = some g →
          ∀ {retR : TypedRep.Rep},
            lp.exportReps[i]? = some retR →
              retR.isFieldNat = true →
                ∀ {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F},
                  TypedWorld.checkTypedWorld sOrig lp = true →
                    ∀
                      (bridge :
                        CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                          lp.program.functions sOrig.world)
                      {as : List Aiur.Library.Field.BN254.F} {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
                          {output : Aiur.WireValue Aiur.Library.Field.BN254.F},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues (List.map Aiur.Value.field as)) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple Aiur.Library.Field.BN254.F []) →
                                            f.Covered c (i, List.map ZMod.val as) →
                                              ∀ {shapes : SrcShape.Cert},
                                                Progress.checkShape f.src shapes i as.length = true →
                                                  ∃ k v,
                                                    Sem.Lang.run { p := f.src, ch := f.checked }
                                                          (i, List.map ZMod.val as) k =
                                                        Sem.Result.ok v ∧
                                                      Sem.Lang.obs v = some (Sem.Obs.nat 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_assertOk_bn254
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_assertOk_bn254

/--
info: @CompressionIntrinsicsProof.compressionCert_witness_bn254 : ∀ {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
  {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
  {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
  {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F} {prepared : Aiur.Modules.Prepared moduleProg} {i : ℕ}
  (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  cert.aliasSpec.assertOk = true →
    WitnessIO.StarkIOWorld prepared.environment.source.world →
      WitnessIO.KzgIOWorld prepared.environment.source.world →
        ∀ {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BN254.F}
          (bridge :
            CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
              lp.program.functions wOrig)
          {checkFnName : String} {pubParams : List String} {channels : List (WitnessIO.WitnessChannelKind × ℕ)},
          Lower.hasDoubleColon checkFnName.toList = true →
            (pubParams ++ List.map WitnessIO.witnessVarName (List.range channels.length)).Nodup →
              Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified (Lower.entryName i)) pubParams
                  (Lower.qualifyExprF Aiur.Library.Field.BN254.F
                    (WitnessIO.witnessWrapperBody pubParams channels checkFnName)) →
                ∀ {Spec : List (Aiur.SourceValue Aiur.Library.Field.BN254.F) → List (List UInt8) → Prop},
                  (∀ (pubArgs : List (Aiur.SourceValue Aiur.Library.Field.BN254.F))
                      (h1 h2 : Aiur.Heap Aiur.Library.Field.BN254.F)
                      (wPtrs : List (Aiur.SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
                      List.Forall₂ (WitnessIO.ByteStreamRel h1) ws wPtrs →
                        Aiur.Generic.SourceSemantics.EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (Aiur.Value.field 1)
                            h2 →
                          Spec pubArgs ws) →
                    ∀ {pub : List (Aiur.SourceValue Aiur.Library.Field.BN254.F)}
                      {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
                          {output : Aiur.WireValue Aiur.Library.Field.BN254.F},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues pub) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple Aiur.Library.Field.BN254.F []) →
                                            ∃ ws,
                                              ws.length = channels.length ∧
                                                (∀ b ∈ ws, WitnessIO.isValidByteList (List.map UInt8.toNat b)) ∧
                                                  Spec pub ws
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_witness_bn254
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_witness_bn254

/--
info: @CompressionIntrinsicsProof.compressionCert_assertOk_bls12381 : ∀ {cfg : Recheck.Config} {P : Src.Program}
  {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
      {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F} {prepared : Aiur.Modules.Prepared moduleProg}
      {i : ℕ} {g : Fir.FunId} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
      cert.aliasSpec.assertOk = true →
        f.fir.exports[i]? = some g →
          ∀ {retR : TypedRep.Rep},
            lp.exportReps[i]? = some retR →
              retR.isFieldNat = true →
                ∀ {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F},
                  TypedWorld.checkTypedWorld sOrig lp = true →
                    ∀
                      (bridge :
                        CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
                          lp.program.functions sOrig.world)
                      {as : List Aiur.Library.Field.BLS12381.F} {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
                          {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues (List.map Aiur.Value.field as)) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple Aiur.Library.Field.BLS12381.F []) →
                                            f.Covered c (i, List.map ZMod.val as) →
                                              ∀ {shapes : SrcShape.Cert},
                                                Progress.checkShape f.src shapes i as.length = true →
                                                  ∃ k v,
                                                    Sem.Lang.run { p := f.src, ch := f.checked }
                                                          (i, List.map ZMod.val as) k =
                                                        Sem.Result.ok v ∧
                                                      Sem.Lang.obs v = some (Sem.Obs.nat 1)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_assertOk_bls12381
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_assertOk_bls12381

/--
info: @CompressionIntrinsicsProof.compressionCert_witness_bls12381 : ∀ {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
  {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
  {compCfg : CompressionIntrinsics.CompressionConfig} {lpComp : TypedLower.LoweredProgram}
  {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F} {prepared : Aiur.Modules.Prepared moduleProg}
  {i : ℕ} (cert : CompressionIntrinsicsProof.CompressionCert prepared i),
  cert.aliasSpec.assertOk = true →
    WitnessIO.StarkIOWorld prepared.environment.source.world →
      WitnessIO.KzgIOWorld prepared.environment.source.world →
        ∀ {wOrig : Aiur.Generic.SourceSemantics.World Aiur.Library.Field.BLS12381.F}
          (bridge :
            CompressionIntrinsicsProof.CompressionLowerBridge prepared.environment.source.world compCfg
              lp.program.functions wOrig)
          {checkFnName : String} {pubParams : List String} {channels : List (WitnessIO.WitnessChannelKind × ℕ)},
          Lower.hasDoubleColon checkFnName.toList = true →
            (pubParams ++ List.map WitnessIO.witnessVarName (List.range channels.length)).Nodup →
              Gadgets.WorldHasFn prepared.environment.source.world (Lower.qualified (Lower.entryName i)) pubParams
                  (Lower.qualifyExprF Aiur.Library.Field.BLS12381.F
                    (WitnessIO.witnessWrapperBody pubParams channels checkFnName)) →
                ∀ {Spec : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F) → List (List UInt8) → Prop},
                  (∀ (pubArgs : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F))
                      (h1 h2 : Aiur.Heap Aiur.Library.Field.BLS12381.F)
                      (wPtrs : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
                      List.Forall₂ (WitnessIO.ByteStreamRel h1) ws wPtrs →
                        Aiur.Generic.SourceSemantics.EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (Aiur.Value.field 1)
                            h2 →
                          Spec pubArgs ws) →
                    ∀ {pub : List (Aiur.SourceValue Aiur.Library.Field.BLS12381.F)}
                      {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F},
                      rom.Valid →
                        ∀ {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
                          {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F},
                          Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
                              { channel := cert.entry.resolved.name, args := wires, result := output } →
                            ∀ {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F},
                              Aiur.Optimized.Depth.erase cert.dcfg root =
                                  Aiur.Circuit.Erasure.message cert.compiled.circuit.system
                                    { channel := cert.entry.resolved.name, args := wires, result := output } →
                                root.channel ∉ cert.dcfg.names →
                                  ∀ {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)},
                                    rows.length ≤ 2 ^ 39 →
                                      cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = Except.ok () →
                                        Aiur.DecodesValues cert.compiled.specialized.program.enums wires
                                            (Aiur.entryValues pub) →
                                          Aiur.WireValue.decode cert.compiled.specialized.program.enums output =
                                              some (Aiur.Value.tuple Aiur.Library.Field.BLS12381.F []) →
                                            ∃ ws,
                                              ws.length = channels.length ∧
                                                (∀ b ∈ ws, WitnessIO.isValidByteList (List.map UInt8.toNat b)) ∧
                                                  Spec pub ws
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @CompressionIntrinsicsProof.compressionCert_witness_bls12381
/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionIntrinsicsProof.compressionCert_witness_bls12381

/-! ## 11. Canonical `ixonAddrPair` Eval ABI (`EvalAbi`) -/

/--
info: EvalAbi.evalAbi_claim_format : ∀ (F : Type) [inst : Field F] (vkDigest : EvalAbi.Blake3Addr) (entryIdx : UInt64)
  (inAddr outAddr : EvalAbi.Blake3Addr),
  let stmt := EvalAbi.mkIxonAddrPairStatement vkDigest entryIdx inAddr outAddr;
  let claim := EvalAbi.ixonAddrPairClaim entryIdx inAddr outAddr;
  claim.size = 18 ∧
    claim = stmt.expectedMultiStarkClaim ∧
      stmt.codecTag = 1 ∧
        claim[0] = 1 ∧
          claim[1] = entryIdx ∧
            claim.extract 2 10 = EvalAbi.pack32 inAddr ∧
              claim.extract 10 18 = EvalAbi.pack32 outAddr ∧
                (∀ (i : Fin 8), stmt.pubInputs[↑i].toNat < 2 ^ 32) ∧
                  (∀ (i : Fin 8), stmt.pubOutputs[↑i].toNat < 2 ^ 32) ∧
                    (EvalAbi.ixonAddrPairClaimFields F entryIdx inAddr outAddr).length = 18 ∧
                      List.map (fun w => ↑w.toNat) claim.toList =
                        EvalAbi.ixonAddrPairClaimFields F entryIdx inAddr outAddr
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.evalAbi_claim_format
/-- info: 'IxCC.AiurBackend.EvalAbi.evalAbi_claim_format' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.evalAbi_claim_format

/--
info: @EvalAbi.evalAbiWrapper_eval_inv : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F]
  {world : Aiur.Generic.SourceSemantics.World F},
  Aiur.Library.U32.Compatible F →
    WitnessIO.StarkIOWorld world →
      WitnessIO.KzgIOWorld world →
        Blake3Spec.Blake3Contracts world →
          ∀ {wrapperEntry checkFnName : String} {chKind : WitnessIO.WitnessChannelKind} {chIn chOut : ℕ},
            Lower.hasDoubleColon checkFnName.toList = true →
              Gadgets.WorldHasFn world wrapperEntry EvalAbi.inParamNames
                  (Lower.qualifyExprF F (EvalAbi.evalAbiWrapperBody chKind chIn chOut checkFnName)) →
                ∀ {inAddr : EvalAbi.Blake3Addr} {h h' : Aiur.Heap F} {r : Aiur.SourceValue F},
                  Aiur.Generic.SourceSemantics.EvalFn world wrapperEntry
                      (List.map Aiur.Value.field (EvalAbi.pack32Fields F inAddr)) h r h' →
                    ∃ bsIn bsOut ptrIn ptrOut hMid hCheck outAddr,
                      h.Extends hMid ∧
                        hMid.Extends hCheck ∧
                          hCheck.Extends h' ∧
                            WitnessIO.isValidByteList (List.map UInt8.toNat bsIn) ∧
                              WitnessIO.isValidByteList (List.map UInt8.toNat bsOut) ∧
                                WitnessIO.ByteStreamRel hMid bsIn ptrIn ∧
                                  WitnessIO.ByteStreamRel hMid bsOut ptrOut ∧
                                    Aiur.Library.Blake3.hashModel bsIn = EvalAbi.pack32CV inAddr ∧
                                      (Blake3.Pure.NativeInput bsIn →
                                          EvalAbi.Blake3Addr.blake3Pure { data := bsIn.toArray } = inAddr) ∧
                                        Aiur.Generic.SourceSemantics.EvalFn world checkFnName [ptrIn, ptrOut] hMid
                                            (Aiur.Value.field 1) hCheck ∧
                                          outAddr =
                                              EvalAbi.digestToAddress
                                                (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bsOut)) ∧
                                            (Blake3.Pure.NativeInput bsOut →
                                                EvalAbi.Blake3Addr.blake3Pure { data := bsOut.toArray } = outAddr) ∧
                                              r =
                                                Aiur.Value.tuple
                                                  (List.map Aiur.Value.field (EvalAbi.pack32Fields F outAddr))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.evalAbiWrapper_eval_inv
/-- info: 'IxCC.AiurBackend.EvalAbi.evalAbiWrapper_eval_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.evalAbiWrapper_eval_inv

/--
info: @EvalAbi.evalAbi_sound : ∀ {Arg Res : Type} {moduleProg : Aiur.Modules.Program Claim.G}
  {prepared : Aiur.Modules.Prepared moduleProg},
  WitnessIO.StarkIOWorld prepared.environment.source.world →
    WitnessIO.KzgIOWorld prepared.environment.source.world →
      Blake3Spec.checkBlake3World prepared.environment.source = true →
        ∀ {wrapperEntry checkFnName : String} {chKind : WitnessIO.WitnessChannelKind} {chIn chOut : ℕ},
          Lower.hasDoubleColon checkFnName.toList = true →
            Gadgets.WorldHasFn prepared.environment.source.world wrapperEntry EvalAbi.inParamNames
                (Lower.qualifyExprF Claim.G (EvalAbi.evalAbiWrapperBody chKind chIn chOut checkFnName)) →
              ∀ {targetAddr : Ixon.Address} {codec : EvalAbi.ValueCodec Arg Res} {Rel : Arg → Res → Prop},
                EvalAbi.InnerEvalAbiSound prepared.environment.source.world checkFnName targetAddr codec Rel →
                  ∀ {inAddr outAddr : EvalAbi.Blake3Addr},
                    EvalAbi.EvalAbiAccepted prepared wrapperEntry inAddr outAddr →
                      ∀ {bytesInRef : ByteArray},
                        EvalAbi.Blake3Addr.blake3Pure bytesInRef = inAddr →
                          ∃ bsIn bsOut,
                            EvalAbi.EvalAbiWitnessStreams prepared.environment.source.world checkFnName inAddr outAddr
                                bsIn bsOut ∧
                              EvalAbi.Blake3Addr.blake3Pure { data := bsIn.toArray } = inAddr ∧
                                EvalAbi.Blake3Addr.blake3Pure { data := bsOut.toArray } = outAddr ∧
                                  (EvalAbi.Blake3Collision { data := bsIn.toArray } bytesInRef ∨
                                    EvalAbi.WellFormedEvalPair targetAddr codec Rel bytesInRef { data := bsOut.toArray })
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.evalAbi_sound
/-- info: 'IxCC.AiurBackend.EvalAbi.evalAbi_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.evalAbi_sound

/--
info: @EvalAbi.evalAbi_sound_typedCert : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert} {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {innerProg : Aiur.Modules.Program Claim.G} {innerPrepared : Aiur.Modules.Prepared innerProg} {exportIdx : ℕ}
      {g : Fir.FunId} (cert : CompiledCert.TypedCert innerPrepared exportIdx),
      f.fir.exports[exportIdx]? = some g →
        ∀ {retR : TypedRep.Rep},
          lp.exportReps[exportIdx]? = some retR →
            retR.isFieldNat = true →
              ∀ {shapes : SrcShape.Cert} {moduleProg : Aiur.Modules.Program Claim.G}
                {prepared : Aiur.Modules.Prepared moduleProg},
                WitnessIO.StarkIOWorld prepared.environment.source.world →
                  WitnessIO.KzgIOWorld prepared.environment.source.world →
                    Blake3Spec.checkBlake3World prepared.environment.source = true →
                      ∀ {wrapperEntry checkFnName : String} {chKind : WitnessIO.WitnessChannelKind} {chIn chOut : ℕ},
                        Lower.hasDoubleColon checkFnName.toList = true →
                          Gadgets.WorldHasFn prepared.environment.source.world wrapperEntry EvalAbi.inParamNames
                              (Lower.qualifyExprF Claim.G (EvalAbi.evalAbiWrapperBody chKind chIn chOut checkFnName)) →
                            ∀ {targetAddr : Ixon.Address},
                              (∀ (bsIn bsOut : List UInt8) (ptrIn ptrOut : Aiur.SourceValue Claim.G)
                                  (hMid hCheck : Aiur.Heap Claim.G),
                                  WitnessIO.ByteStreamRel hMid bsIn ptrIn →
                                    WitnessIO.ByteStreamRel hMid bsOut ptrOut →
                                      Aiur.Generic.SourceSemantics.EvalFn prepared.environment.source.world checkFnName
                                          [ptrIn, ptrOut] hMid (Aiur.Value.field 1) hCheck →
                                        Blake3.Pure.NativeInput bsIn ∧
                                          Blake3.Pure.NativeInput bsOut ∧
                                            ∃ dec dIn argExprs as y dOut,
                                              Ixon.V3.decodeConstant { data := bsIn.toArray } = Except.ok dec ∧
                                                EvalAbi.EvalCallShape targetAddr dec.value dIn argExprs ∧
                                                  EvalAbi.natValueCodec.decodeArgs dec.value argExprs =
                                                      some (List.map ZMod.val as) ∧
                                                    Claim.Accepted innerPrepared exportIdx
                                                        (List.map Aiur.Value.field as) (Aiur.Value.field Claim.G y) ∧
                                                      f.Covered c (exportIdx, List.map ZMod.val as) ∧
                                                        Progress.checkShape f.src shapes exportIdx as.length = true ∧
                                                          EvalAbi.EvalResultShape dIn
                                                              (EvalAbi.natValueCodec.encodeOutput dIn (ZMod.val y)) dOut
                                                              (EvalAbi.natValueCodec.encodeResultExpr (ZMod.val y)) ∧
                                                            { data := bsOut.toArray } =
                                                              Ixon.V3.constantBytes
                                                                (EvalAbi.natValueCodec.encodeOutput dIn (ZMod.val y))) →
                                ∀ {inAddr outAddr : EvalAbi.Blake3Addr},
                                  EvalAbi.EvalAbiAccepted prepared wrapperEntry inAddr outAddr →
                                    ∀ {bytesInRef : ByteArray},
                                      EvalAbi.Blake3Addr.blake3Pure bytesInRef = inAddr →
                                        ∃ bsIn bsOut,
                                          EvalAbi.EvalAbiWitnessStreams prepared.environment.source.world checkFnName
                                              inAddr outAddr bsIn bsOut ∧
                                            EvalAbi.Blake3Addr.blake3Pure { data := bsIn.toArray } = inAddr ∧
                                              EvalAbi.Blake3Addr.blake3Pure { data := bsOut.toArray } = outAddr ∧
                                                (EvalAbi.Blake3Collision { data := bsIn.toArray } bytesInRef ∨
                                                  EvalAbi.WellFormedEvalPair targetAddr EvalAbi.natValueCodec
                                                    (EvalAbi.SrcEvalNatRel f exportIdx) bytesInRef { data := bsOut.toArray })
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.evalAbi_sound_typedCert
/-- info: 'IxCC.AiurBackend.EvalAbi.evalAbi_sound_typedCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.evalAbi_sound_typedCert

/--
info: @EvalAbi.evalAbi_deterministic_output : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {Arg Res : Type}
  {world : Aiur.Generic.SourceSemantics.World F} {checkFnName : String} {targetAddr : Ixon.Address}
  {codec : EvalAbi.ValueCodec Arg Res} {Rel : Arg → Res → Prop},
  (∀ (a : Arg) (r₁ r₂ : Res), Rel a r₁ → Rel a r₂ → r₁ = r₂) →
    EvalAbi.InnerEvalAbiSound world checkFnName targetAddr codec Rel →
      ∀ {inAddr outAddr₁ outAddr₂ : EvalAbi.Blake3Addr} {bsIn₁ bsOut₁ bsIn₂ bsOut₂ : List UInt8},
        EvalAbi.EvalAbiWitnessStreams world checkFnName inAddr outAddr₁ bsIn₁ bsOut₁ →
          EvalAbi.EvalAbiWitnessStreams world checkFnName inAddr outAddr₂ bsIn₂ bsOut₂ →
            ∀ {bytesInRef : ByteArray},
              EvalAbi.Blake3Addr.blake3Pure bytesInRef = inAddr →
                outAddr₁ = outAddr₂ ∨
                  EvalAbi.Blake3Collision { data := bsIn₁.toArray } bytesInRef ∨
                    EvalAbi.Blake3Collision { data := bsIn₂.toArray } bytesInRef
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.evalAbi_deterministic_output
/-- info: 'IxCC.AiurBackend.EvalAbi.evalAbi_deterministic_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.evalAbi_deterministic_output

/--
info: @EvalAbi.TypedEvalAbiCert.sound : ∀ {targetAddr : Ixon.Address} (C : EvalAbi.TypedEvalAbiCert targetAddr)
  {inAddr outAddr : EvalAbi.Blake3Addr},
  EvalAbi.EvalAbiAccepted C.prepared C.wrapperEntry inAddr outAddr →
    ∀ {bytesInRef : ByteArray},
      EvalAbi.Blake3Addr.blake3Pure bytesInRef = inAddr →
        ∃ bsIn bsOut,
          EvalAbi.EvalAbiWitnessStreams C.prepared.environment.source.world C.checkFnName inAddr outAddr bsIn bsOut ∧
            EvalAbi.Blake3Addr.blake3Pure { data := bsIn.toArray } = inAddr ∧
              EvalAbi.Blake3Addr.blake3Pure { data := bsOut.toArray } = outAddr ∧
                (EvalAbi.Blake3Collision { data := bsIn.toArray } bytesInRef ∨
                  EvalAbi.WellFormedEvalPair targetAddr EvalAbi.natValueCodec (EvalAbi.SrcEvalNatRel C.f C.exportIdx)
                    bytesInRef { data := bsOut.toArray })
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.TypedEvalAbiCert.sound
/-- info: 'IxCC.AiurBackend.EvalAbi.TypedEvalAbiCert.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.TypedEvalAbiCert.sound

/--
info: @EvalAbi.TypedEvalAbiCert.pairConclusion_of_accepted : ∀ {targetAddr : Ixon.Address}
  (C : EvalAbi.TypedEvalAbiCert targetAddr) {inAddr outAddr : EvalAbi.Blake3Addr},
  EvalAbi.EvalAbiAccepted C.prepared C.wrapperEntry inAddr outAddr →
    EvalAbi.EvalAbiPairConclusion C inAddr outAddr
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @EvalAbi.TypedEvalAbiCert.pairConclusion_of_accepted
/-- info: 'IxCC.AiurBackend.EvalAbi.TypedEvalAbiCert.pairConclusion_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms EvalAbi.TypedEvalAbiCert.pairConclusion_of_accepted

end IxCC.AiurBackend.Audit

namespace IxCC.AiurBackend.Audit

open IxCC.Fir IxCC.Key IxCC.AiurBackend.Lower IxCC.AiurBackend.Gadgets
open IxCC.Lam (Lit Prim)
open IxCC.AiurBackend.Backward

/-! ## 12. Certified Polyvariant Container Specialization (`PolySpec`) -/

/--
info: @PolySpec.poly_typed_entry_backward_sound : ∀ {F : Type} [inst : Field F] [inst_1 : DecidableEq F] {P P' : Program}
  {plan : PolyShape.PolyPlan},
  PolyShape.specializeFir P plan = Except.ok P' →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {world : Aiur.Generic.SourceSemantics.World F},
      TypedGadgets.FieldCompatible64 F →
        TypedBackward.TypedLoweredWorld P' cert sched lp world →
          TypedBackward.natCoreProgram P' cert = true →
            ∀ {i : ℕ} {g g' : FunId},
              P.exports[i]? = some g →
                P'.exports[i]? = some g' →
                  ∀ {args : List (Aiur.SourceValue F)} {h' : Aiur.Heap F} {r : Aiur.SourceValue F},
                    Aiur.Generic.SourceSemantics.EvalFn world (qualified (entryName i)) args [] r h' →
                      ∃ ns k w',
                        (∀ n ∈ ns, n < natLimit) ∧
                          args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                            run P k g (List.map (fun n => Val.lit (Lit.nat n)) ns) =
                                Sem.Result.ok (PolyShape.erasePolyVal plan.instMap w') ∧
                              lp.exportReps[i]? =
                                  some (TypedRep.repOf P' cert (TypedRep.scanFeatures P') (cert.fn g').ret) ∧
                                TypedBackward.TVR P' cert (TypedRep.scanFeatures P') h'
                                  (TypedRep.repOf P' cert (TypedRep.scanFeatures P') (cert.fn g').ret) w' r
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_entry_backward_sound
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_entry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_entry_backward_sound

/--
info: @PolySpec.poly_typed_circuit_sound_goldilocks : ∀ {P P' : Program} {plan : PolyShape.PolyPlan},
  PolyShape.specializeFir P plan = Except.ok P' →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
      {moduleProg : Aiur.Modules.Program Claim.G} {id : String → Except String ℕ}
      (prepared : Aiur.Modules.Prepared moduleProg),
      TypedBackward.TypedLoweredWorld P' cert sched lp prepared.environment.source.world →
        TypedBackward.natCoreProgram P' cert = true →
          ∀ (compiled : Aiur.Optimized.ModulesArtifact prepared)
            (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
            {dcfg : Aiur.Optimized.Depth.Config},
            Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg →
              dcfg.bits ≤ 24 →
                ∀ (planGrp : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id),
                  planGrp.WellFormedActivation →
                    ∀ {external : String}
                      {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances},
                      prepared.find? external = some entry →
                        ∀ {i : ℕ} {g g' : FunId},
                          entry.resolved.name = qualified (entryName i) →
                            P.exports[i]? = some g →
                              P'.exports[i]? = some g' →
                                ∀ {rom : Aiur.WidthROM Claim.G},
                                  rom.Valid →
                                    ∀ {args : List (Aiur.SourceValue Claim.G)} {result : Aiur.Value Claim.G}
                                      {wires : List (Aiur.WireValue Claim.G)} {output : Aiur.WireValue Claim.G},
                                      Aiur.Circuit.Erasure.Signed compiled.circuit.system
                                          { channel := entry.resolved.name, args := wires, result := output } →
                                        ∀ {root : Aiur.Circuit.Message Claim.G},
                                          Aiur.Optimized.Depth.erase dcfg root =
                                              Aiur.Circuit.Erasure.message compiled.circuit.system
                                                { channel := entry.resolved.name, args := wires, result := output } →
                                            root.channel ∉ dcfg.names →
                                              ∀ {rows : List (Aiur.Circuit.WeightedRow Claim.G)},
                                                rows.length ≤ 2 ^ 39 →
                                                  planGrp.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows =
                                                      Except.ok () →
                                                    Aiur.DecodesValues compiled.specialized.program.enums wires
                                                        (Aiur.entryValues args) →
                                                      Aiur.WireValue.decode compiled.specialized.program.enums output =
                                                          some result →
                                                        ∃ value heap ns k w',
                                                          (∀ n ∈ ns, n < natLimit) ∧
                                                            args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                                                              run P k g (List.map (fun n => Val.lit (Lit.nat n)) ns) =
                                                                  Sem.Result.ok
                                                                    (PolyShape.erasePolyVal plan.instMap w') ∧
                                                                lp.exportReps[i]? =
                                                                    some
                                                                      (TypedRep.repOf P' cert (TypedRep.scanFeatures P')
                                                                        (cert.fn g').ret) ∧
                                                                  TypedBackward.TVR P' cert (TypedRep.scanFeatures P')
                                                                      heap
                                                                      (TypedRep.repOf P' cert (TypedRep.scanFeatures P')
                                                                        (cert.fn g').ret)
                                                                      w' value ∧
                                                                    Aiur.Represents
                                                                      (Aiur.WireROM.decode
                                                                        compiled.specialized.program.enums
                                                                        (Aiur.Circuit.Erasure.typedROM
                                                                          compiled.circuit.system rom))
                                                                      heap value result
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_circuit_sound_goldilocks
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_circuit_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_circuit_sound_goldilocks

/--
info: @PolySpec.poly_typed_accepted_source_backward : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {plan : PolyShape.PolyPlan} {P' : Program},
      PolyShape.specializeFir f.fir plan = Except.ok P' →
        ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
          TypedBackward.natCoreProgram P' cert = true →
            TypedLower.lowerProgram P' cert sched = Except.ok lp →
              ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
                TypedWorld.checkTypedWorld prepared.environment.source lp = true →
                  ∀ {i : ℕ} {g : FunId},
                    f.fir.exports[i]? = some g →
                      ∀ {args : List (Aiur.SourceValue Claim.G)} {result : Aiur.Value Claim.G},
                        Claim.Accepted prepared i args result →
                          ∃ g' value heap rom ns w',
                            P'.exports[i]? = some g' ∧
                              (∀ n ∈ ns, n < natLimit) ∧
                                args = List.map (fun n => Aiur.Value.field ↑n) ns ∧
                                  lp.exportReps[i]? =
                                      some (TypedRep.repOf P' cert (TypedRep.scanFeatures P') (cert.fn g').ret) ∧
                                    TypedBackward.TVR P' cert (TypedRep.scanFeatures P') heap
                                        (TypedRep.repOf P' cert (TypedRep.scanFeatures P') (cert.fn g').ret) w' value ∧
                                      Aiur.Represents rom heap value result ∧
                                        (f.Covered c (i, ns) →
                                          (∃ k v,
                                              Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k = Sem.Result.ok v ∧
                                                Sem.Lang.ObsEq v (PolyShape.erasePolyVal plan.instMap w')) ∨
                                            ∃ k,
                                              Sem.Lang.run { p := f.src, ch := f.checked } (i, ns) k = Sem.Result.stuck)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_accepted_source_backward
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_accepted_source_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_accepted_source_backward

/--
info: @PolySpec.poly_typed_accepted_nat_backward : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {plan : PolyShape.PolyPlan} {P' : Program},
      PolyShape.specializeFir f.fir plan = Except.ok P' →
        ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
          TypedBackward.natCoreProgram P' cert = true →
            TypedLower.lowerProgram P' cert sched = Except.ok lp →
              ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
                TypedWorld.checkTypedWorld prepared.environment.source lp = true →
                  ∀ {i : ℕ} {g : FunId},
                    f.fir.exports[i]? = some g →
                      ∀ {retR : TypedRep.Rep},
                        lp.exportReps[i]? = some retR →
                          retR.isFieldNat = true →
                            ∀ {as : List Claim.G} {y : Claim.G},
                              Claim.Accepted prepared i (List.map Aiur.Value.field as) (Aiur.Value.field Claim.G y) →
                                f.Covered c (i, List.map ZMod.val as) →
                                  (∃ k v,
                                      Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                          Sem.Result.ok v ∧
                                        Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))) ∨
                                    ∃ k,
                                      Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                        Sem.Result.stuck
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_accepted_nat_backward
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_accepted_nat_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_accepted_nat_backward

/--
info: @PolySpec.poly_typed_accepted_nat : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {plan : PolyShape.PolyPlan} {P' : Program},
      PolyShape.specializeFir f.fir plan = Except.ok P' →
        ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
          TypedBackward.natCoreProgram P' cert = true →
            TypedLower.lowerProgram P' cert sched = Except.ok lp →
              ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
                TypedWorld.checkTypedWorld prepared.environment.source lp = true →
                  ∀ {i : ℕ} {g : FunId},
                    f.fir.exports[i]? = some g →
                      ∀ {retR : TypedRep.Rep},
                        lp.exportReps[i]? = some retR →
                          retR.isFieldNat = true →
                            ∀ {as : List Claim.G} {y : Claim.G},
                              Claim.Accepted prepared i (List.map Aiur.Value.field as) (Aiur.Value.field Claim.G y) →
                                f.Covered c (i, List.map ZMod.val as) →
                                  ∀ {shapes : SrcShape.Cert},
                                    Progress.checkShape f.src shapes i as.length = true →
                                      ∃ k v,
                                        Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                            Sem.Result.ok v ∧
                                          Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_accepted_nat
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_accepted_nat

/--
info: @PolySpec.poly_typed_accepted_enum : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {plan : PolyShape.PolyPlan} {P' : Program},
      PolyShape.specializeFir f.fir plan = Except.ok P' →
        ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
          TypedBackward.natCoreProgram P' cert = true →
            TypedLower.lowerProgram P' cert sched = Except.ok lp →
              ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
                TypedWorld.checkTypedWorld prepared.environment.source lp = true →
                  ∀ {i : ℕ} {g : FunId},
                    f.fir.exports[i]? = some g →
                      ∀ {ind : Src.CId},
                        lp.exportReps[i]? = some (TypedRep.Rep.enum ind) →
                          ∀ {as : List Claim.G} {idx : ℕ} {entry : Lam.CtorInfo} {cid : Src.CId},
                            P'.ctors[idx]? = some entry →
                              plan.instMap.eraseKey entry.key = CtorKey.src cid →
                                Claim.Accepted prepared i (List.map Aiur.Value.field as)
                                    (Aiur.Value.construct Claim.G (TypedRep.enumQName ind) (ctorNameOf idx entry.key)
                                      []) →
                                  f.Covered c (i, List.map ZMod.val as) →
                                    ∀ {shapes : SrcShape.Cert},
                                      Progress.checkShape f.src shapes i as.length = true →
                                        ∃ k v,
                                          Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                              Sem.Result.ok v ∧
                                            Sem.Lang.obs v = some (Sem.Obs.ctor cid [])
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @PolySpec.poly_typed_accepted_enum
/-- info: 'IxCC.AiurBackend.PolySpec.poly_typed_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms PolySpec.poly_typed_accepted_enum

/-! ## 13. Structured, Fixed-Width `Word`, Tuple, `Option`, and `ByteArray` Typed Claims (`TypedClaimExt`) -/

/--
info: @TypedClaimExt.result_typed_word_u8 : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {rom : Aiur.ROM F} {y : F},
  TypedBackward.TVR P cert feat heap TypedRep.Rep.w8 w value →
    Aiur.Represents rom heap value (Aiur.Value.field F y) → ∃ u, w = Val.lit (Lit.nat u.toNat) ∧ ↑u.toNat = y
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_word_u8
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_word_u8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_word_u8

/--
info: @TypedClaimExt.result_typed_word_u16 : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {rom : Aiur.ROM F} {y : F},
  TypedBackward.TVR P cert feat heap TypedRep.Rep.w16 w value →
    Aiur.Represents rom heap value (Aiur.Value.field F y) → ∃ u, w = Val.lit (Lit.nat u.toNat) ∧ ↑u.toNat = y
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_word_u16
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_word_u16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_word_u16

/--
info: @TypedClaimExt.result_typed_word_u32 : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {rom : Aiur.ROM F}
  {b0 b1 b2 b3 : F},
  TypedBackward.TVR P cert feat heap TypedRep.Rep.w32 w value →
    Aiur.Represents rom heap value
        (Aiur.Value.tuple F
          [Aiur.Value.field F b0, Aiur.Value.field F b1, Aiur.Value.field F b2, Aiur.Value.field F b3]) →
      ∃ u,
        w = Val.lit (Lit.nat u.toNat) ∧
          TypedGadgets.isU32Val u.toNat value ∧
            value =
              Aiur.Value.tuple [Aiur.Value.field b0, Aiur.Value.field b1, Aiur.Value.field b2, Aiur.Value.field b3]
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_word_u32
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_word_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_word_u32

/--
info: @TypedClaimExt.result_typed_word_u64 : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {rom : Aiur.ROM F}
  {b0 b1 b2 b3 b4 b5 b6 b7 : F},
  TypedBackward.TVR P cert feat heap TypedRep.Rep.w64 w value →
    Aiur.Represents rom heap value
        (Aiur.Value.tuple F
          [Aiur.Value.field F b0, Aiur.Value.field F b1, Aiur.Value.field F b2, Aiur.Value.field F b3,
            Aiur.Value.field F b4, Aiur.Value.field F b5, Aiur.Value.field F b6, Aiur.Value.field F b7]) →
      ∃ u,
        w = Val.lit (Lit.nat u.toNat) ∧
          isU64Val u.toNat value ∧
            value =
              Aiur.Value.tuple
                [Aiur.Value.field b0, Aiur.Value.field b1, Aiur.Value.field b2, Aiur.Value.field b3,
                  Aiur.Value.field b4, Aiur.Value.field b5, Aiur.Value.field b6, Aiur.Value.field b7]
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_word_u64
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_word_u64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_word_u64

/--
info: @TypedClaimExt.typed_accepted_word : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {retR : TypedRep.Rep} {width : Src.Width},
                    lp.exportReps[i]? = some retR →
                      retR.isFieldNat = true →
                        retR.fieldBound ≤ width.size →
                          ∀ {as : List Claim.G} {y : Claim.G},
                            Claim.Accepted prepared i (List.map Aiur.Value.field as) (Aiur.Value.field Claim.G y) →
                              f.Covered c (i, List.map ZMod.val as) →
                                ∀ {shapes : SrcShape.Cert},
                                  Progress.checkShape f.src shapes i as.length = true →
                                    ZMod.val y < width.size ∧
                                      ∃ k v,
                                        Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                            Sem.Result.ok v ∧
                                          Sem.Lang.obs v = some (Sem.Obs.nat (ZMod.val y))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_word
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_word

/--
info: @TypedClaimExt.result_typed_natTuple : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features},
  (objCtorNames P).Nodup →
    ∀ {idx : ℕ} {entry : Lam.CtorInfo},
      P.ctors[idx]? = some entry →
        ∀ {d : ℕ} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {rom : Aiur.ROM F} {ys : List F},
          TypedBackward.TVR P cert feat heap (TypedRep.Rep.data d) w value →
            Aiur.Represents rom heap value
                (Aiur.Value.construct F (TypedRep.dataQName d) (ctorNameOf idx entry.key)
                  (List.map Aiur.Value.field ys)) →
              ∃ c ns,
                w = Val.ctor c (List.map (fun n => Val.lit (Lit.nat n)) ns) ∧
                  c.key = entry.key ∧ ns.length = ys.length ∧ (∀ n ∈ ns, n < natLimit) ∧ ys = List.map Nat.cast ns
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_natTuple
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_natTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_natTuple

/--
info: @TypedClaimExt.typed_accepted_natTuple : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {d : ℕ},
                    lp.exportReps[i]? = some (TypedRep.Rep.data d) →
                      ∀ {as : List Claim.G} {idx : ℕ} {entry : Lam.CtorInfo} {cid : Src.CId} {ys : List Claim.G},
                        f.fir.ctors[idx]? = some entry →
                          entry.key = CtorKey.src cid →
                            Claim.Accepted prepared i (List.map Aiur.Value.field as)
                                (Aiur.Value.construct Claim.G (TypedRep.dataQName d) (ctorNameOf idx entry.key)
                                  (List.map Aiur.Value.field ys)) →
                              f.Covered c (i, List.map ZMod.val as) →
                                ∀ {shapes : SrcShape.Cert},
                                  Progress.checkShape f.src shapes i as.length = true →
                                    ∃ k v,
                                      Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                          Sem.Result.ok v ∧
                                        Sem.Lang.obs v = some (TypedClaimExt.obsNatTuple cid (List.map ZMod.val ys))
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_natTuple
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_natTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_natTuple

/--
info: @TypedClaimExt.typed_accepted_optionNat : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {dOpt : ℕ},
                    lp.exportReps[i]? = some (TypedRep.Rep.data dOpt) →
                      ∀ {idxNone idxSome : ℕ} {noneEntry someEntry : Lam.CtorInfo} {noneCid someCid : Src.CId},
                        f.fir.ctors[idxNone]? = some noneEntry →
                          noneEntry.key = CtorKey.src noneCid →
                            f.fir.ctors[idxSome]? = some someEntry →
                              someEntry.key = CtorKey.src someCid →
                                ∀ {as : List Claim.G} {res : Option Claim.G}
                                  (acc :
                                    Claim.Accepted prepared i (List.map Aiur.Value.field as)
                                      (match res with
                                      | none =>
                                        Aiur.Value.construct Claim.G (TypedRep.dataQName dOpt)
                                          (ctorNameOf idxNone noneEntry.key) []
                                      | some y =>
                                        Aiur.Value.construct Claim.G (TypedRep.dataQName dOpt)
                                          (ctorNameOf idxSome someEntry.key) [Aiur.Value.field Claim.G y])),
                                  f.Covered c (i, List.map ZMod.val as) →
                                    ∀ {shapes : SrcShape.Cert},
                                      Progress.checkShape f.src shapes i as.length = true →
                                        ∃ k v,
                                          Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                              Sem.Result.ok v ∧
                                            Sem.Lang.obs v =
                                              some
                                                (match res, acc with
                                                | none, acc => Sem.Obs.ctor noneCid []
                                                | some y, acc => Sem.Obs.ctor someCid [Sem.Obs.nat (ZMod.val y)])
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_optionNat
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_optionNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_optionNat

/--
info: @TypedClaimExt.typed_accepted_optionTuple : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {dOpt dTup : ℕ},
                    lp.exportReps[i]? = some (TypedRep.Rep.data dOpt) →
                      ∀ {idxNone idxSome idxTup : ℕ} {noneEntry someEntry tupEntry : Lam.CtorInfo}
                        {noneCid someCid tupCid : Src.CId},
                        f.fir.ctors[idxNone]? = some noneEntry →
                          noneEntry.key = CtorKey.src noneCid →
                            f.fir.ctors[idxSome]? = some someEntry →
                              someEntry.key = CtorKey.src someCid →
                                f.fir.ctors[idxTup]? = some tupEntry →
                                  tupEntry.key = CtorKey.src tupCid →
                                    ∀ {as : List Claim.G} {res : TypedClaimExt.OptionTupleResult Claim.G},
                                      Claim.Accepted prepared i (List.map Aiur.Value.field as)
                                          (TypedClaimExt.OptionTupleResult.toAiurValue dOpt dTup idxNone idxSome idxTup
                                            noneEntry.key someEntry.key tupEntry.key res) →
                                        f.Covered c (i, List.map ZMod.val as) →
                                          ∀ {shapes : SrcShape.Cert},
                                            Progress.checkShape f.src shapes i as.length = true →
                                              ∃ k v,
                                                Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as)
                                                      k =
                                                    Sem.Result.ok v ∧
                                                  Sem.Lang.obs v =
                                                    some
                                                      (TypedClaimExt.OptionTupleResult.toObs noneCid someCid tupCid res)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_optionTuple
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_optionTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_optionTuple

/--
info: @TypedClaimExt.poly_typed_accepted_optionTuple : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {plan : PolyShape.PolyPlan} {P' : Program},
      PolyShape.specializeFir f.fir plan = Except.ok P' →
        ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
          TypedBackward.natCoreProgram P' cert = true →
            TypedLower.lowerProgram P' cert sched = Except.ok lp →
              ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
                TypedWorld.checkTypedWorld prepared.environment.source lp = true →
                  ∀ {i : ℕ} {g : FunId},
                    f.fir.exports[i]? = some g →
                      ∀ {dOpt dTup : ℕ},
                        lp.exportReps[i]? = some (TypedRep.Rep.data dOpt) →
                          ∀ {idxNone idxSome idxTup : ℕ} {noneEntry someEntry tupEntry : Lam.CtorInfo}
                            {noneCid someCid tupCid : Src.CId},
                            P'.ctors[idxNone]? = some noneEntry →
                              plan.instMap.eraseKey noneEntry.key = CtorKey.src noneCid →
                                P'.ctors[idxSome]? = some someEntry →
                                  plan.instMap.eraseKey someEntry.key = CtorKey.src someCid →
                                    P'.ctors[idxTup]? = some tupEntry →
                                      plan.instMap.eraseKey tupEntry.key = CtorKey.src tupCid →
                                        ∀ {as : List Claim.G} {res : TypedClaimExt.OptionTupleResult Claim.G},
                                          Claim.Accepted prepared i (List.map Aiur.Value.field as)
                                              (TypedClaimExt.OptionTupleResult.toAiurValue dOpt dTup idxNone idxSome
                                                idxTup noneEntry.key someEntry.key tupEntry.key res) →
                                            f.Covered c (i, List.map ZMod.val as) →
                                              ∀ {shapes : SrcShape.Cert},
                                                Progress.checkShape f.src shapes i as.length = true →
                                                  ∃ k v,
                                                    Sem.Lang.run { p := f.src, ch := f.checked }
                                                          (i, List.map ZMod.val as) k =
                                                        Sem.Result.ok v ∧
                                                      Sem.Lang.obs v =
                                                        some
                                                          (TypedClaimExt.OptionTupleResult.toObs noneCid someCid tupCid
                                                            res)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.poly_typed_accepted_optionTuple
/-- info: 'IxCC.AiurBackend.TypedClaimExt.poly_typed_accepted_optionTuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.poly_typed_accepted_optionTuple

/--
info: @TypedClaimExt.result_typed_byteList : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features},
  (List.map (fun x => x.key) P.ctors).Nodup →
    ∀ {dList idxNil idxCons : ℕ} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId},
      TypedClaimExt.DataByteListDecl P cert feat dList idxNil idxCons nilEntry consEntry nilCid consCid →
        ∀ {rom : Aiur.ROM F} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {result : Aiur.Value F},
          TypedBackward.TVR P cert feat heap (TypedRep.Rep.data dList) w value →
            Aiur.Represents rom heap value result →
              ∃ bs,
                WitnessIO.DataByteListRel (TypedRep.dataQName dList) (ctorNameOf idxNil nilEntry.key)
                    (ctorNameOf idxCons consEntry.key) heap bs value ∧
                  WitnessIO.isValidByteList (List.map UInt8.toNat bs) ∧
                    TypedClaimExt.DataByteListRomRel (TypedRep.dataQName dList) (ctorNameOf idxNil nilEntry.key)
                        (ctorNameOf idxCons consEntry.key) rom bs result ∧
                      obsV w = some (TypedClaimExt.obsByteList nilCid consCid bs)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_byteList
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_byteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_byteList

/--
info: @TypedClaimExt.result_typed_byteArray : ∀ {F : Type} [inst : Field F] {P : Program} {cert : Shape.ShapeCert}
  {feat : TypedRep.Features},
  (List.map (fun x => x.key) P.ctors).Nodup →
    ∀ {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : ℕ} {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
      {baMkCid arrMkCid nilCid consCid : Src.CId},
      TypedClaimExt.DataByteArrayDecl P cert feat dBA dArr dList idxBaMk idxArrMk idxNil idxCons baMkEntry arrMkEntry
          nilEntry consEntry baMkCid arrMkCid nilCid consCid →
        ∀ {rom : Aiur.ROM F} {heap : Aiur.Heap F} {w : Val} {value : Aiur.SourceValue F} {result : Aiur.Value F},
          TypedBackward.TVR P cert feat heap (TypedRep.Rep.data dBA) w value →
            Aiur.Represents rom heap value result →
              ∃ ba vList rList,
                value =
                    Aiur.Value.construct (TypedRep.dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
                      [Aiur.Value.construct (TypedRep.dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key) [vList]] ∧
                  result =
                      Aiur.Value.construct F (TypedRep.dataQName dBA) (ctorNameOf idxBaMk baMkEntry.key)
                        [Aiur.Value.construct F (TypedRep.dataQName dArr) (ctorNameOf idxArrMk arrMkEntry.key)
                            [rList]] ∧
                    WitnessIO.DataByteListRel (TypedRep.dataQName dList) (ctorNameOf idxNil nilEntry.key)
                        (ctorNameOf idxCons consEntry.key) heap ba.data.toList vList ∧
                      WitnessIO.isValidByteList (List.map UInt8.toNat ba.data.toList) ∧
                        TypedClaimExt.DataByteListRomRel (TypedRep.dataQName dList) (ctorNameOf idxNil nilEntry.key)
                            (ctorNameOf idxCons consEntry.key) rom ba.data.toList rList ∧
                          obsV w = some (TypedClaimExt.obsByteArray baMkCid arrMkCid nilCid consCid ba)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.result_typed_byteArray
/-- info: 'IxCC.AiurBackend.TypedClaimExt.result_typed_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.result_typed_byteArray

/--
info: @TypedClaimExt.typed_accepted_byteList : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {dList idxNil idxCons : ℕ} {nilEntry consEntry : Lam.CtorInfo} {nilCid consCid : Src.CId},
                    lp.exportReps[i]? = some (TypedRep.Rep.data dList) →
                      TypedClaimExt.DataByteListDecl f.fir cert (TypedRep.scanFeatures f.fir) dList idxNil idxCons
                          nilEntry consEntry nilCid consCid →
                        ∀ {as : List Claim.G} {result : Aiur.Value Claim.G},
                          Claim.Accepted prepared i (List.map Aiur.Value.field as) result →
                            f.Covered c (i, List.map ZMod.val as) →
                              ∀ {shapes : SrcShape.Cert},
                                Progress.checkShape f.src shapes i as.length = true →
                                  ∃ bs heap rom value,
                                    WitnessIO.DataByteListRel (TypedRep.dataQName dList)
                                        (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key) heap bs
                                        value ∧
                                      WitnessIO.dataByteListDecode (TypedRep.dataQName dList)
                                            (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key) ZMod.val
                                            heap (bs.length + 1) value =
                                          some bs ∧
                                        WitnessIO.isValidByteList (List.map UInt8.toNat bs) ∧
                                          TypedClaimExt.DataByteListRomRel (TypedRep.dataQName dList)
                                              (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key) rom bs
                                              result ∧
                                            ∃ k v,
                                              Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as) k =
                                                  Sem.Result.ok v ∧
                                                Sem.Lang.obs v = some (TypedClaimExt.obsByteList nilCid consCid bs)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_byteList
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_byteList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_byteList

/--
info: @TypedClaimExt.typed_accepted_byteArray : ∀ {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
  {f : Recheck.FrontFir},
  Recheck.runFir cfg P c = Except.ok f →
    ∀ {cert : Shape.ShapeCert} {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram},
      TypedBackward.natCoreProgram f.fir cert = true →
        TypedLower.lowerProgram f.fir cert sched = Except.ok lp →
          ∀ {moduleProg : Aiur.Modules.Program Claim.G} (prepared : Aiur.Modules.Prepared moduleProg),
            TypedWorld.checkTypedWorld prepared.environment.source lp = true →
              ∀ {i : ℕ} {g : FunId},
                f.fir.exports[i]? = some g →
                  ∀ {dBA dArr dList idxBaMk idxArrMk idxNil idxCons : ℕ}
                    {baMkEntry arrMkEntry nilEntry consEntry : Lam.CtorInfo}
                    {baMkCid arrMkCid nilCid consCid : Src.CId},
                    lp.exportReps[i]? = some (TypedRep.Rep.data dBA) →
                      TypedClaimExt.DataByteArrayDecl f.fir cert (TypedRep.scanFeatures f.fir) dBA dArr dList idxBaMk
                          idxArrMk idxNil idxCons baMkEntry arrMkEntry nilEntry consEntry baMkCid arrMkCid nilCid
                          consCid →
                        ∀ {as : List Claim.G} {result : Aiur.Value Claim.G},
                          Claim.Accepted prepared i (List.map Aiur.Value.field as) result →
                            f.Covered c (i, List.map ZMod.val as) →
                              ∀ {shapes : SrcShape.Cert},
                                Progress.checkShape f.src shapes i as.length = true →
                                  ∃ ba heap rom vList rList,
                                    result =
                                        Aiur.Value.construct Claim.G (TypedRep.dataQName dBA)
                                          (ctorNameOf idxBaMk baMkEntry.key)
                                          [Aiur.Value.construct Claim.G (TypedRep.dataQName dArr)
                                              (ctorNameOf idxArrMk arrMkEntry.key) [rList]] ∧
                                      WitnessIO.DataByteListRel (TypedRep.dataQName dList)
                                          (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key) heap
                                          ba.data.toList vList ∧
                                        WitnessIO.dataByteListDecode (TypedRep.dataQName dList)
                                              (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key)
                                              ZMod.val heap (ba.data.toList.length + 1) vList =
                                            some ba.data.toList ∧
                                          WitnessIO.isValidByteList (List.map UInt8.toNat ba.data.toList) ∧
                                            TypedClaimExt.DataByteListRomRel (TypedRep.dataQName dList)
                                                (ctorNameOf idxNil nilEntry.key) (ctorNameOf idxCons consEntry.key) rom
                                                ba.data.toList rList ∧
                                              ∃ k v,
                                                Sem.Lang.run { p := f.src, ch := f.checked } (i, List.map ZMod.val as)
                                                      k =
                                                    Sem.Result.ok v ∧
                                                  Sem.Lang.obs v =
                                                    some (TypedClaimExt.obsByteArray baMkCid arrMkCid nilCid consCid ba)
-/
#guard_msgs (whitespace := lax) in
set_option pp.deepTerms true in
#check @TypedClaimExt.typed_accepted_byteArray
/-- info: 'IxCC.AiurBackend.TypedClaimExt.typed_accepted_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedClaimExt.typed_accepted_byteArray

/-! ## 14. Empty-Plan BigNat, Word-Primitive Lowering, General Compression Bridge & Run-Relative Oracle Backward Simulation -/

/--
info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.lowerProgramWithBigNat_of_inferredEmpty

/--
info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.lowerProgramWithBigNat_entry_backward_of_inferredEmpty

/--
info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_planEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatProof.lowerProgramWithBigNat_entry_backward_of_planEmpty

/--
info: 'IxCC.AiurBackend.KernelPrimSpec.kernelPrimBaseContracts_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms KernelPrimSpec.kernelPrimBaseContracts_of_check

/--
info: 'IxCC.AiurBackend.TypedWordBackward.eval_tPrimE_w32_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWordBackward.eval_tPrimE_w32_bin

/--
info: 'IxCC.AiurBackend.TypedWordBackward.eval_tPrimE_w64_bin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWordBackward.eval_tPrimE_w64_bin

/--
info: 'IxCC.AiurBackend.TypedWordBackward.typedWordWorld_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWordBackward.typedWordWorld_of_check

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.checkCompressionWorld_ixvmIO_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.checkCompressionWorld_ixvmIO_sound

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOpsCoreWith_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.lowerCompressionOpsCoreWith_backward

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_general' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.lowerCompressionOps_backward_general

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionLowerBridgeGen.backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.CompressionLowerBridgeGen.backward_entry

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.packDigest_eq_expected_implies_blake3PureWords8' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.packDigest_eq_expected_implies_blake3PureWords8

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authChannel_inconsistent_implies_blake3_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.OracleLog.authChannel_inconsistent_implies_blake3_collision

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.OracleLog.exists_authStore

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authConsistent_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.OracleLog.authConsistent_or_collision

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.OracleLog.exists_authStore_or_collision

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.oracleBackwardSim_core

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.oracleBackwardSim_exists_store

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_pruned_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.oracleBackwardSim_pruned_exists_store

/--
info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompressionIntrinsicsProof.oracleBackwardSim_exists_store_or_collision

/-! ## 15. End-to-End Grounded Composition, Extended Typed Claims, Byte-Level Driver, Resource-Mode Bridge, Pin Independence & Guess Completeness (`IxCCAiur.GroundCompose`) -/

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_nat_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_nat_defEq_eq

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_enum

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_enum_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_enum_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_accepted_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_src_to_fir_forward_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_src_to_fir_forward_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_src_to_fir_forward_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_ext_sameDenotation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_ext_sameDenotation

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_word

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_word_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_word_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_natTuple

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_natTuple_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_natTuple_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_optionNat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_optionNat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_optionNat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_byteList

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteList_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_byteList_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_byteArray

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_typed_accepted_byteArray_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_typed_accepted_byteArray_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_driver_frontCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_driver_frontCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_driver_frontAutoCertified_nat

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontAutoCertified_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_driver_frontAutoCertified_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.resourceModeCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.resourceModeCheck_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.driver_frontCertified_resourceMode_sound

/--
info: 'IxCC.AiurBackend.GroundCompose.driver_frontCertified_resourceMode_modeSafe_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.driver_frontCertified_resourceMode_modeSafe_of_reads

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_pins_independent_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_pins_independent_of_source

/--
info: 'IxCC.AiurBackend.GroundCompose.pins_tcb_eliminated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.pins_tcb_eliminated

/--
info: 'IxCC.AiurBackend.GroundCompose.groundCheck_independent_of_pins_source' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.groundCheck_independent_of_pins_source

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_guess_complete_of_cert

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_of_cert_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_guess_complete_of_cert_VSet

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_guess_complete_to_fir

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_guess_complete_to_fir_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_guess_complete_to_fir_VSet

/-! ## 16. Square 3 Pass Forward Completeness, Clocked PtrEq, Certified Guesses & General End-to-End Composition -/

/--
info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_exact_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FuelErase.evalCall_fuelErase_exact_fwd

/--
info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_fwd_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FuelErase.evalCall_fuelErase_fwd_unbounded

/--
info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_rebound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FuelErase.evalCall_fuelErase_rebound

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase_fwd

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_eq_of_exportsDeadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase_eq_of_exportsDeadFree

/--
info: 'IxCC.AiurBackend.DeadFieldErase.evalCall_deadFieldErase_fwd_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms DeadFieldErase.evalCall_deadFieldErase_fwd_eq

/--
info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SplitFastpath.evalCall_splitFastpath_fwd

/--
info: 'IxCC.AiurBackend.SplitFastpath.evalCall_splitFastpath_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SplitFastpath.evalCall_splitFastpath_ok_iff

/--
info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolyFunSpecialize.evalCall_polyFunSpecialize_fwd

/--
info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_polyFunSpecialize_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolyFunSpecialize.evalCall_polyFunSpecialize_export_iff

/--
info: 'IxCC.AiurBackend.PolyFunSpecialize.evalCall_trapDeadArms_export_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolyFunSpecialize.evalCall_trapDeadArms_export_iff

/--
info: 'IxCC.AiurBackend.PtrEqReflect.evalCall_refl_of_checkReflEq_clocked_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PtrEqReflect.evalCall_refl_of_checkReflEq_clocked_exact

/--
info: 'IxCC.AiurBackend.PtrEqReflect.evalCall_wrap_refl_of_buildPtrEqWraps_clocked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PtrEqReflect.evalCall_wrap_refl_of_buildPtrEqWraps_clocked

/--
info: 'IxCC.AiurBackend.TypedBackward.ptrEqClockBudget_of_checkReflEq_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.ptrEqClockBudget_of_checkReflEq_simple

/--
info: 'IxCC.AiurBackend.TypedBackward.evalFn_ptrEqWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.evalFn_ptrEqWrapper_fwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmp_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.evalCall_foldOversizedNatCmp_fwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldOversizedNatCmp_bwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.evalCall_foldOversizedNatCmp_bwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldWord64_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.evalCall_foldWord64_fwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.evalCall_foldWord64_bwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.evalCall_foldWord64_bwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.eval_guessWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.eval_guessWrapper_fwd

/--
info: 'IxCC.AiurBackend.GuessLowerProof.typed_backward_sound_with_guesses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.typed_backward_sound_with_guesses

/--
info: 'IxCC.AiurBackend.GuessLowerProof.typed_backward_sound_with_guesses_runG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GuessLowerProof.typed_backward_sound_with_guesses_runG

/--
info: 'IxCC.AiurBackend.FirPassCompose.firChain_exports_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.firChain_exports_eq

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain_fwd

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_ok_iff_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain_ok_iff_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChain_fwd_unbounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChainWithFold_ok_iff_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.evalCall_firChainWithFold_ok_iff_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_certified_bounded_of_exp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirPassCompose.typed_circuit_sound_firChain_certified_bounded_of_exp0

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.typed_circuit_source_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_source_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.typed_circuit_source_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_input_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.typed_circuit_input_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq_active_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatWholeProof.bigPtrEqClockBudgetRelative_of_checkReflEq_active_simple

/--
info: 'IxCC.AiurBackend.BigNatWholeProof.evalFn_bigPtrEqWrapper_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatWholeProof.evalFn_bigPtrEqWrapper_fwd

/--
info: 'IxCC.AiurBackend.BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatChainBridge.typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq

/--
info: 'IxCC.AiurBackend.BigNatChainBridge.big_circuit_source_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatChainBridge.big_circuit_source_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.CertifiedBuild.checkPtrEqCtorBounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkPtrEqCtorBounded_sound

/--
info: 'IxCC.AiurBackend.CertifiedBuild.checkGuessesComplete_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkGuessesComplete_sound

/--
info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps

/--
info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Driver.linkTypedWithEnv_certified_firChain

/-! ## 17. Square 4 Forward Completeness, Word-Mode Soundness, BigNat Claims, Generic Params Entry & Driver Integration -/

/--
info: 'IxCC.AiurBackend.TypedForward.typed_entry_forward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedForward.typed_entry_forward_sound

/--
info: 'IxCC.AiurBackend.TypedForward.typed_forward_nonvacuous_const_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedForward.typed_forward_nonvacuous_const_add

/--
info: 'IxCC.AiurBackend.BigNatForward.typed_entry_limb_forward_sound_big' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatForward.typed_entry_limb_forward_sound_big

/--
info: 'IxCC.AiurBackend.BigNatForward.ix_to_aiur_forward_sq1_to_sq4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatForward.ix_to_aiur_forward_sq1_to_sq4

/--
info: 'IxCC.AiurBackend.BigNatForward.bignat_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatForward.bignat_forward_nonvacuous

/--
info: 'IxCC.AiurBackend.InlineFuseDriverBridge.u32WorldSpecBounded_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms InlineFuseDriverBridge.u32WorldSpecBounded_of_check

/--
info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatClaim.big_accepted_nat

/--
info: 'IxCC.AiurBackend.BigNatClaim.big_accepted_grounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatClaim.big_accepted_grounded_nat

/--
info: 'IxCC.AiurBackend.ParamsEntry.genParamsEntry_backward_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms ParamsEntry.genParamsEntry_backward_sound

/--
info: 'IxCC.AiurBackend.PolySpec.poly_big_circuit_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PolySpec.poly_big_circuit_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.TypedBackward.typed_backward_sound_word_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedBackward.typed_backward_sound_word_N

/--
info: 'IxCC.AiurBackend.BigNatWordBackward.typed_backward_sound_big_word' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BigNatWordBackward.typed_backward_sound_big_word

/--
info: 'IxCC.AiurBackend.CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks

/-! ## 18. Certified Linker, Non-Vacuity, Depth-Capped Hooks, Adapters & Forward Completeness -/

/--
info: 'IxCC.AiurBackend.LinkPasses.certifiedLinkFns_hRunSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LinkPasses.certifiedLinkFns_hRunSub

/--
info: 'IxCC.AiurBackend.LinkPasses.linkPasses_backward_paramsEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LinkPasses.linkPasses_backward_paramsEntry

/--
info: 'IxCC.AiurBackend.BoundLink.typed_backward_sound_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundLink.typed_backward_sound_bound

/--
info: 'IxCC.AiurBackend.CodecBytesBoundSound.blake3_hash_certified_bigBoundSoundRelativeBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CodecBytesBoundSound.blake3_hash_certified_bigBoundSoundRelativeBelow

/--
info: 'IxCC.AiurBackend.CertifiedBindings23.certifiedBindings23_bigBoundHookBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBindings23.certifiedBindings23_bigBoundHookBelow

/--
info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.certifiedCutoverChecks_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_grouped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkStaticHfuelParametric_grouped_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_inlineFuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkStaticHfuelParametric_inlineFuse_sound

/--
info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_preserves_unbound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Driver.linkTypedWithEnv_certified_preserves_unbound

/--
info: 'IxCC.AiurBackend.FieldLowerProof.lowerFieldOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FieldLowerProof.lowerFieldOps_backward

/--
info: 'IxCC.AiurBackend.FieldLowerProof.fieldLowerSpec_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FieldLowerProof.fieldLowerSpec_nonvacuous

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms InlineFuseNonVac.inlineFuse_driver_except_dynamic_backward

/--
info: 'IxCC.AiurBackend.InlineFuseNonVac.inlineFuseDriver_nonvacuous_with_ixvmio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms InlineFuseNonVac.inlineFuseDriver_nonvacuous_with_ixvmio

/--
info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEvalFns_backward_typed_N' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PartialEvalNonVac.partialEvalFns_backward_typed_N

/--
info: 'IxCC.AiurBackend.PartialEvalNonVac.partialEval_nonvacuous_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PartialEvalNonVac.partialEval_nonvacuous_goldilocks

/--
info: 'IxCC.AiurBackend.BoundAdapters.boundLoweredWorld_nonvacuous_with_main0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundAdapters.boundLoweredWorld_nonvacuous_with_main0

/--
info: 'IxCC.AiurBackend.BoundAdapters.wireByteList_streamInBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundAdapters.wireByteList_streamInBridge

/--
info: 'IxCC.AiurBackend.BoundAdapters.unicodeChar_bigInAdapter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundAdapters.unicodeChar_bigInAdapter

/--
info: 'IxCC.AiurBackend.PrimLinkBridges.KernelPrimLowerBridgeGen.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PrimLinkBridges.KernelPrimLowerBridgeGen.backward

/--
info: 'IxCC.AiurBackend.PrimLinkBridges.CompressionLowerBridgeExt.backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PrimLinkBridges.CompressionLowerBridgeExt.backward

/--
info: 'IxCC.AiurBackend.PrimLinkBridges.primLinks_nonvacuous_with_enums' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms PrimLinkBridges.primLinks_nonvacuous_with_enums

/--
info: 'IxCC.AiurBackend.BoundHookBelow.ixvmC_sound_of_certifiedBindings23' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundHookBelow.ixvmC_sound_of_certifiedBindings23

/--
info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_sound_of_driverCertified_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundHookBelow.h10_ixvmC_sound_of_driverCertified_below

/--
info: 'IxCC.AiurBackend.BoundHookBelow.sq5_boundHookBelow_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms BoundHookBelow.sq5_boundHookBelow_nonvacuous

/--
info: 'IxCC.AiurBackend.SourceForward.evalFn_certifiedLinkFns_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SourceForward.evalFn_certifiedLinkFns_forward

/--
info: 'IxCC.AiurBackend.SourceForward.ix_to_aiur_forward_sq1_to_sq5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SourceForward.ix_to_aiur_forward_sq1_to_sq5

/--
info: 'IxCC.AiurBackend.SourceForward.sq5_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms SourceForward.sq5_forward_nonvacuous

/-! ## 19. Compiled IxVM Driver-Discharged Byte-ROM E2E, Pure 3-Way `no-False`, `FrontTableRefines` & General Certified Driver Headlines -/

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict

/--
info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice

/--
info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice

/--
info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_check_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_check_no_False_runHashed_anyAdvice

/--
info: 'IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_checkEnv_no_False_runHashed_anyAdvice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms IxCCAiur.IxVM.AxiomsTreeSemantics.verify_binding_and_checkEnv_no_False_runHashed_anyAdvice

/--
info: 'IxCC.AiurBackend.Compose.frontTableRefines_of_empty_resolve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.frontTableRefines_of_empty_resolve

/--
info: 'IxCC.AiurBackend.Compose.frontTableRefines_of_validated_tableCert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.frontTableRefines_of_validated_tableCert

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.typed_circuit_input_structured_sound_firChain_validatedTable_goldilocks

/--
info: 'IxCC.AiurBackend.Compose.typed_circuit_checked_table_structured_sound_firChain_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms Compose.typed_circuit_checked_table_structured_sound_firChain_goldilocks

/--
info: 'IxCC.AiurBackend.GroundCompose.grounded_driver_frontGrounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GroundCompose.grounded_driver_frontGrounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_big_accepted_nat

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_big_accepted_nat_firChain

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_big_accepted_grounded_nat_VSet

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain_VSet

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_frontGrounded_big_accepted_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_frontGrounded_big_accepted_nat_firChain_VSet

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_forward_sq1_to_sq5_VSet

/--
info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5_checkRunSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms GeneralDriverSound.generalCertified_forward_sq1_to_sq5_checkRunSub

/-! ## 20. Square 6 Exact Completeness, Typed World Verification & End-to-End Forward Bridge (`S6-01`..`S6-06`, `S7-04`) -/

/--
info: 'IxCC.AiurBackend.World.checkTypedWorldBase_implies_checkWorld' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms World.checkTypedWorldBase_implies_checkWorld

/--
info: 'IxCC.AiurBackend.World.worldHasTypedFn_of_checkTypedFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms World.worldHasTypedFn_of_checkTypedFn

/--
info: 'IxCC.AiurBackend.World.checkEnumDecls_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms World.checkEnumDecls_sound

/--
info: 'IxCC.AiurBackend.World.loweredWorld_of_checkTypedWorldBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms World.loweredWorld_of_checkTypedWorldBase

/--
info: 'IxCC.AiurBackend.TypedWorld.checkTypedWorldFull_implies_checkTypedWorld' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWorld.checkTypedWorldFull_implies_checkTypedWorld

/--
info: 'IxCC.AiurBackend.TypedWorld.u32Contracts_of_checkTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms TypedWorld.u32Contracts_of_checkTyped

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.exactEvalFn_of_evalFn_checkSourcePtrEqFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.exactEvalFn_of_evalFn_checkSourcePtrEqFree

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalFn_certifiedLinkFns_forward_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.evalFn_certifiedLinkFns_forward_exact

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.evalFn_lift_to_exact_with_ptrEqWraps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.evalFn_lift_to_exact_with_ptrEqWraps

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.typedForwardWorld_of_checkTypedWorldFull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.typedForwardWorld_of_checkTypedWorldFull

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_VSet

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_typed

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_checkMemo_limb

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_physical_VSet

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_grouped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_grouped

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_ptrEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.ix_to_aiur_forward_sq1_to_sq6_ptrEq

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.sq6_forward_nonvacuous

/--
info: 'IxCC.AiurBackend.OptimizedForwardBridge.sq6_forward_modules_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms OptimizedForwardBridge.sq6_forward_modules_nonvacuous

/-! ## 21. Square 8 Certified Gates, `rowCap` Pinning & Artifact Binding (`S8-02`, `S8-04`, `S8-05`) -/

/--
info: 'IxCC.AiurBackend.CertifiedBindings23.checkScheduleBindingsAllowlist_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBindings23.checkScheduleBindingsAllowlist_sound

/-- info: 'IxCC.AiurBackend.CertifiedBindings23.checkCertifiedExternalSchedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBindings23.checkCertifiedExternalSchedule_sound

/--
info: 'IxCC.AiurBackend.CertifiedBuild.checkTypedLinkedBindingsAllowlist_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkTypedLinkedBindingsAllowlist_sound

/--
info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_withAllowlist_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.certifiedCutoverChecks_withAllowlist_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_groupedClockBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_groupedClockBound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_inlineFuseClockBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_inlineFuseClockBound

/--
info: 'IxCC.AiurBackend.CertifiedBuild.checkPinJsonRowCap_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CertifiedBuild.checkPinJsonRowCap_sound

/--
info: 'IxCC.AiurBackend.CompiledCert.encodeCheckedPlan_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.encodeCheckedPlan_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.Cert.artifactBytes_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.Cert.artifactBytes_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.artifactBytes_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.TypedCert.artifactBytes_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.artifactBytes_eq_package' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.AliasedTypedCert.artifactBytes_eq_package

/--
info: 'IxCC.AiurBackend.CompiledCert.TypedCert.checkProgramBytes_of_program' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms CompiledCert.TypedCert.checkProgramBytes_of_program

/-! ## 22. Square 7 Bridge: Squares 1 → 7 Forward Completeness & Multi-STARK Stage-2 Soundness (`S7-03`, `S7-05`, `S7-06`, `S7-11`) -/

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.modulesArtifact_depth_grouped_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.modulesArtifact_depth_grouped_checkMemo_complete_exact

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo_VSet

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark_VSet

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks

/--
info: 'IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks

/-! ## 23. Complete Compiled-IxVM `CheckEnv`, True Two-Run `Binding + Check/CheckEnv`, & Parametric `rowCap ≤ 2^39` Headlines -/

/--
info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_below

/--
info: 'IxCC.AiurBackend.BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoundHookBelow.h10_ixvmC_check_no_False_genuine_VSet_of_driverCertified_strict_below

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p30_hfuel_2p55_ok' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p30_hfuel_2p55_ok

/--
info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p39_hfuel_2p61_ok' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_driver_rowCap_2p39_hfuel_2p61_ok


/-! ## 24. Square 8 Ported Modules: Topological Partition Coherence, Grounded Claims, Concrete `fib`/`IxVM` Certs & Bidirectional Claims -/

-- 24a. `PartitionCoherence` (`hCoh`-free topological partition coherence & sharded gluing)

/--
info: 'IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.partitionOrderedCoherent_of_topoOrdered

/--
info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_actually_hashed_byte_tied_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.gluePartition_actually_hashed_byte_tied_of_topoOrdered

/--
info: 'IxCC.AiurBackend.PartitionCoherence.gluePartition_no_False_seed_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.gluePartition_no_False_seed_of_topoOrdered

/--
info: 'IxCC.AiurBackend.PartitionCoherence.compiledPartitionCoherence_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.compiledPartitionCoherence_of_topoOrdered

/--
info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_partition_glued_of_runOk_coherent_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.ixvmC_partition_glued_of_runOk_coherent_VSet

/--
info: 'IxCC.AiurBackend.PartitionCoherence.ixvmC_compiled_partition_glued_sound_coherent_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.ixvmC_compiled_partition_glued_sound_coherent_VSet

/--
info: 'IxCC.AiurBackend.PartitionCoherence.topoExecDAG_n_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PartitionCoherence.topoExecDAG_n_shard_witness

-- 24b. `GroundedClaim` (Ix kernel denotational grounding across `Nat`, enums, words, tuples, bytes & Stage-2)

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_cert_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_cert_accepted_nat_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_cert_accepted_nat_defEq_eq_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_typedCert_accepted_nat_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_typedCert_accepted_byteArray_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_typedCert_accepted_byteArray_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_typed_accepted_stage2_goldilocks_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_typed_accepted_stage2_goldilocks_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_bigNat_firChain_stage2_goldilocks_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_bigNat_firChain_stage2_goldilocks_VSet

/--
info: 'IxCC.AiurBackend.GroundedClaim.grounded_generalCertified_nat_VSet_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms GroundedClaim.grounded_generalCertified_nat_VSet_of_checks

-- 24c. `FibCert` (concrete unconditional `fib` forward/backward `TypedCert` witnesses)

/--
info: 'IxCC.AiurBackend.FibCert.fib_concrete_source_backward_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_concrete_source_backward_eq_K1_fib

/--
info: 'IxCC.AiurBackend.FibCert.fib_source_forward_checkMemo_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_source_forward_checkMemo_of_K1_fib

/--
info: 'IxCC.AiurBackend.FibCert.fib_5_source_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_5_source_checkMemo

/--
info: 'IxCC.AiurBackend.FibCert.fib_concrete_typedCert_backward_eq_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_concrete_typedCert_backward_eq_K1_fib

/--
info: 'IxCC.AiurBackend.FibCert.fib_typed_forward_checkMemo_of_K1_fib' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_typed_forward_checkMemo_of_K1_fib

/--
info: 'IxCC.AiurBackend.FibCert.fib_5_exactEvalFn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_5_exactEvalFn

/--
info: 'IxCC.AiurBackend.FibCert.fib_5_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FibCert.fib_5_checkMemo

-- 24d. `IxVMCert` (parametric `hfuel`/`rowCap` non-vacuity, driver discharge & Stage-2 `no-False`)

/--
info: 'IxCC.AiurBackend.IxVMCert.ixvm_parametric_hfuel_nonvacuous' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.ixvm_parametric_hfuel_nonvacuous

/--
info: 'IxCC.AiurBackend.IxVMCert.certifiedCutoverStrict_extract_allowlist_and_hbud' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.certifiedCutoverStrict_extract_allowlist_and_hbud

/--
info: 'IxCC.AiurBackend.IxVMCert.compileAndExportCertifiedTracePlan_discharge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.compileAndExportCertifiedTracePlan_discharge_five

/--
info: 'IxCC.AiurBackend.IxVMCert.exportCertifiedTraceCore_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.exportCertifiedTraceCore_depthCertified

/--
info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_sound_of_driverCertified_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.h10_ixvmC_sound_of_driverCertified_parametric_below

/--
info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below

/--
info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet

-- 24e. `BidirectionalClaim` (bidirectional `Ix ↔ Aiur` `checkMemo`, Multi-STARK, `S8-05` `TypedCert` & concrete `fib`)

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_VSet

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_defEq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_bidirectional_checkMemo_defEq_VSet

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_multistark_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_bidirectional_multistark_VSet

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_checkMemo_iff_multistark' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_checkMemo_iff_multistark

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_artifact_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_artifact_VSet

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.fib_5_unconditional_forward_and_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.fib_5_unconditional_forward_and_backward

/--
info: 'IxCC.AiurBackend.BidirectionalClaim.fib_5_bidirectional_typedCert_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BidirectionalClaim.fib_5_bidirectional_typedCert_goldilocks

end IxCC.AiurBackend.Audit
