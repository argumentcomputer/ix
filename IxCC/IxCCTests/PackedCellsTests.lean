import IxCC.Own.Plain.Proof.CtorFold
import IxCC.Own.Plain.Proof.UnpackProjJp
import IxCC.Cfg.Rc.Proof.NatCells.BoxRun
import IxCC.Cfg.Rc.Proof.Array.CellsSound
import IxCC.Rt.Rc.Array.Proof.OpsStatic
import IxCC.Rt.Rc.Proof.StreamCells
import IxCC.Recheck.Rc.Proof.CellsStreamSound
import IxCC.Recheck.NatCells
import IxCC.Cli

/-! # Packed Arrays, Scalar Unboxing & DR3 `StreamShell` Tests (`IxCCTests.PackedCellsTests`)

Exercises and formally guards:
1. Certified FIR constructor folding (`Own.Plain.CtorFold`) and join-point unpacking/hoisting
   (`Own.Plain.UnpackProjJp`).
2. Cross-export packed array inference (`Fir.ShapeInfer.inferPackedExportParams` +
   `Cfg.Rc.Raw.arrLayoutOkWith` + `Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith`) keeping
   `.packed .w32` across a 2-root struct producer/consumer boundary (`envBuild` → `envProbe`).
3. DR3 `StreamShell` `.packed .w8` seeding (`Recheck.RcReplay.seedStreamFir`), shape certification
   (`streamInputShapeOk = true`), and wrapper well-formedness (`streamByteArrEntry`).
4. Axiom-purity checks (`⊆ [propext, Classical.choice, Quot.sound]`) for all new and updated
   theorems across `CtorFold`, `UnpackProjJp`, `FirOpt`, `BoxRun`, `RawLower`, `CellsSound`,
   `OpsStatic`, `StreamCells`, and `CellsStreamSound`. -/

set_option autoImplicit false

namespace IxCCTests.PackedCellsTests

open IxCC

/-! ## 1. `CtorFold` & `UnpackProjJp` unit checks -/

private def pairLamCtor : Lam.CtorInfo :=
  { key := .src 0, tag := 0, arity := 2 }

private def pairCtor : Fir.CtorInfo :=
  { key := .src 0, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

private def pairProg : Fir.Program :=
  let fd : Fir.Fun :=
    { key := .const 0 []
      params := [(0, .tobj), (1, .tobj)]
      body :=
        .bind 2 (.ctor pairCtor [.var 0, .var 1])
          (.bind 3 (.proj 2 pairCtor.key 0)
            (.bind 4 (.proj 2 pairCtor.key 1)
              (.bind 5 (.prim .natAdd [.var 3, .var 4])
                (.ret (.var 5)))))
      vars := 6
      joins := 0 }
  { funs := Src.NatMap.leaf.insert 0 fd
    size := 1
    exports := [0]
    ctors := [pairLamCtor]
    known := {} }

#guard
  match (Own.Plain.CtorFold.run pairProg).fun? 0 with
  | some fd =>
    -- After CtorFold, the dead pair allocation and both projections are folded away.
    match fd.body with
    | .bind _ (.prim .natAdd [.var 0, .var 1]) (.ret _) => true
    | _ => false
  | none => false

#guard
  let res1 := Fir.run pairProg 10 0 [.lit (.nat 17), .lit (.nat 25)]
  let res2 := Fir.run (Own.Plain.CtorFold.run pairProg) 10 0 [.lit (.nat 17), .lit (.nat 25)]
  match res1, res2 with
  | .ok (.lit (.nat 42)), .ok (.lit (.nat 42)) => true
  | _, _ => false

/-! ## 2. Multi-root `--packed-exports` (`.packed .w32` across struct export boundary) -/

private def tblLamCtor : Lam.CtorInfo :=
  { key := .src 1, tag := 0, arity := 2 }

private def tblCtor : Fir.CtorInfo :=
  { key := .src 1, tag := 0, nobj := 2, fieldKinds := [.shared, .shared] }

/-- Two-root FIR mirror of `IxCK`'s `DualArena` `EnvX`:
* root 0 (`envBuild(n)`): builds `Table32.mk (Array.replicate n 7) (Array.replicate n 11)`
* root 1 (`envProbe(t, i)`): projects `keys := t.0`, `vals := t.1`, returns `keys[i] + vals[i]`. -/
private def multiRootTblProg : Fir.Program :=
  let buildFn : Fir.Fun :=
    { key := .const 0 []
      params := [(0, .tobj)]
      body :=
        .bind 1 (.prim (.arr .replicate) [.var 0, .lit (.nat 7)])
          (.bind 2 (.prim (.arr .replicate) [.var 0, .lit (.nat 11)])
            (.bind 3 (.ctor tblCtor [.var 1, .var 2])
              (.ret (.var 3))))
      vars := 4
      joins := 0 }
  let probeFn : Fir.Fun :=
    { key := .const 1 []
      params := [(0, .tobj), (1, .tobj)]
      body :=
        .bind 2 (.proj 0 tblCtor.key 0)
          (.bind 3 (.proj 0 tblCtor.key 1)
            (.bind 4 (.prim (.arr .get) [.var 2, .var 1])
              (.bind 5 (.prim (.arr .get) [.var 3, .var 1])
                (.bind 6 (.prim .natAdd [.var 4, .var 5])
                  (.ret (.var 6))))))
      vars := 7
      joins := 0 }
  { funs := (Src.NatMap.leaf.insert 0 buildFn).insert 1 probeFn
    size := 2
    exports := [0, 1]
    ctors := [tblLamCtor]
    known := {} }

-- Without `--packed-exports`, root 1's parameter 0 is `.any` so `keys` & `vals` fall back to `.boxed`.
#guard
  let L0 := Cfg.Rc.ArrayNative.verifiedArrLayoutCells multiRootTblProg
  L0.arrKind 1 2 == .boxed && L0.arrKind 1 3 == .boxed

-- With `inferPackedExportParams`, root 1 receives `Table32`'s packed shape and both `keys` & `vals`
-- stay `.packed .w8` (the tightest packed elemKind for literals 7 & 11) across the export boundary,
-- AND the resulting layout passes `Raw.arrLayoutOkWith`!
#guard
  let (rootParams, seedDynDatas) := Fir.ShapeInfer.inferPackedExportParams multiRootTblProg
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDynDatas
    multiRootTblProg
  Cfg.Rc.Raw.arrLayoutOkWith expParams multiRootTblProg L &&
    L.arrKind 0 1 == .packed .w8 &&
    L.arrKind 1 2 == .packed .w8 &&
    L.arrKind 1 3 == .packed .w8

/-! ## 2b. Adversarial `P0-1` multi-export width & boxing regression tests -/

private def advTblLamCtor : Lam.CtorInfo :=
  { key := .src 2, tag := 0, arity := 1 }

private def advTblCtor : Fir.CtorInfo :=
  { key := .src 2, tag := 0, nobj := 1, fieldKinds := [.shared] }

/-- Carbon `P0-1` exact trigger:
* export 0 (`mkBig`): `Table.mk (Array.replicate 16 (2^40))` (`.packed .w64`)
* export 1 (`mkZero n`): `Table.mk (Array.replicate n 0)` (Pass 1 infers `.packed .w8`)
* export 2 (`writeTbl t i`): projects `arr := t.0`, writes `2^40` at `i`, returns `arr[i]`.
Under first-export-wins, `mkZero` stayed `.packed .w8` while `writeTbl` lowered to 8-byte `.w64`
stores (8× heap OOB write). With global unification + `Raw.exportReturnsAgreeWith`, ALL THREE
exports unify to one global `.packed .w64` `DataId` (zero width confusion). -/
private def adversarialWidthTblProg : Fir.Program :=
  let bigVal : Nat := 2 ^ 40
  let mkBig : Fir.Fun :=
    { key := .const 0 []
      params := []
      body :=
        .bind 0 (.prim (.arr .replicate) [.lit (.nat 16), .lit (.nat bigVal)])
          (.bind 1 (.ctor advTblCtor [.var 0])
            (.ret (.var 1)))
      vars := 2
      joins := 0 }
  let mkZero : Fir.Fun :=
    { key := .const 1 []
      params := [(0, .tobj)]
      body :=
        .bind 1 (.prim (.arr .replicate) [.var 0, .lit (.nat 0)])
          (.bind 2 (.ctor advTblCtor [.var 1])
            (.ret (.var 2)))
      vars := 3
      joins := 0 }
  let writeTbl : Fir.Fun :=
    { key := .const 2 []
      params := [(0, .tobj), (1, .tobj)]
      body :=
        .bind 2 (.proj 0 advTblCtor.key 0)
          (.bind 3 (.prim (.arr .set) [.var 2, .var 1, .lit (.nat bigVal)])
            (.bind 4 (.prim (.arr .get) [.var 3, .var 1])
              (.ret (.var 4))))
      vars := 5
      joins := 0 }
  { funs := ((Src.NatMap.leaf.insert 0 mkBig).insert 1 mkZero).insert 2 writeTbl
    size := 3
    exports := [0, 1, 2]
    ctors := [advTblLamCtor]
    known := {} }

-- `inferPackedExportParams` + `verifiedArrLayoutCellsWith` unify `mkBig`, `mkZero`, and `writeTbl`
-- onto ONE single global `.packed .w64` `DataId` passing `Raw.arrLayoutOkWith`!
#guard
  let (rootParams, seedDynDatas) := Fir.ShapeInfer.inferPackedExportParams adversarialWidthTblProg
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDynDatas
    adversarialWidthTblProg
  Cfg.Rc.Raw.arrLayoutOkWith expParams adversarialWidthTblProg L &&
    (L.cert.fn 0).ret == (L.cert.fn 1).ret &&
    L.arrKind 0 0 == .packed .w64 &&
    L.arrKind 1 1 == .packed .w64 &&
    L.arrKind 2 2 == .packed .w64 &&
    L.arrKind 2 3 == .packed .w64

-- Fail-closed gate check: a forged layout where `mkBig` returns `.w64` and `mkZero` returns `.w8`
-- (different `DataId`s for `Table.mk`) MUST be rejected by `Raw.arrLayoutOkWith`!
#guard
  let (certUnunified, ok) := Fir.ShapeInfer.runCells adversarialWidthTblProg
  let Lforged := Cfg.Rc.Raw.demote adversarialWidthTblProg
    (Cfg.Rc.Raw.layoutOfCert adversarialWidthTblProg certUnunified)
  ok &&
    Lforged.arrKind 0 0 == .packed .w64 &&
    Lforged.arrKind 1 1 == .packed .w8 &&
    !(Cfg.Rc.Raw.arrLayoutOkWith Cfg.Rc.Raw.allAnyExportParams adversarialWidthTblProg Lforged)

/-- Adversarial mixed boxed + packed producer test:
* export 0 (`mkBig`): `Table.mk (Array.replicate 16 (2^40))` (`.packed .w64`)
* export 1 (`mkBoxed n x`): `Table.mk (Array.replicate n x)` (`.boxed` because `x : .any`)
* export 2 (`writeTbl t i`): mutates `t.0` with `2^40`.
Because `mkBoxed` produces a boxed `Table.mk`, `Table.mk` MUST be poisoned (NOT seeded packed) and
ALL exports (including `mkBig`) MUST stay `.boxed` with zero tag confusion! -/
private def adversarialBoxedTblProg : Fir.Program :=
  let bigVal : Nat := 2 ^ 40
  let mkBig : Fir.Fun :=
    { key := .const 0 []
      params := []
      body :=
        .bind 0 (.prim (.arr .replicate) [.lit (.nat 16), .lit (.nat bigVal)])
          (.bind 1 (.ctor advTblCtor [.var 0])
            (.ret (.var 1)))
      vars := 2
      joins := 0 }
  let mkBoxed : Fir.Fun :=
    { key := .const 1 []
      params := [(0, .tobj), (1, .tobj)]
      body :=
        .bind 2 (.prim (.arr .replicate) [.var 0, .var 1])
          (.bind 3 (.ctor advTblCtor [.var 2])
            (.ret (.var 3)))
      vars := 4
      joins := 0 }
  let writeTbl : Fir.Fun :=
    { key := .const 2 []
      params := [(0, .tobj), (1, .tobj)]
      body :=
        .bind 2 (.proj 0 advTblCtor.key 0)
          (.bind 3 (.prim (.arr .set) [.var 2, .var 1, .lit (.nat bigVal)])
            (.bind 4 (.prim (.arr .get) [.var 3, .var 1])
              (.ret (.var 4))))
      vars := 5
      joins := 0 }
  { funs := ((Src.NatMap.leaf.insert 0 mkBig).insert 1 mkBoxed).insert 2 writeTbl
    size := 3
    exports := [0, 1, 2]
    ctors := [advTblLamCtor]
    known := {} }

#guard
  let (rootParams, seedDynDatas) := Fir.ShapeInfer.inferPackedExportParams adversarialBoxedTblProg
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDynDatas
    adversarialBoxedTblProg
  rootParams.toList.isEmpty &&
    seedDynDatas.isEmpty &&
    Cfg.Rc.Raw.arrLayoutOkWith expParams adversarialBoxedTblProg L &&
    L.arrKind 0 0 == .boxed &&
    L.arrKind 1 2 == .boxed &&
    L.arrKind 2 2 == .boxed &&
    L.arrKind 2 3 == .boxed

-- Fail-closed gate check: un-demoted `runCells` layout where `mkBig` still returns `.packed .w64`
-- while `mkBoxed`/`writeTbl` use `.boxed` MUST be rejected by `Raw.arrLayoutOkWith`!
#guard
  let (certRaw, ok) := Fir.ShapeInfer.runCells adversarialBoxedTblProg
  let Lraw := Cfg.Rc.Raw.demote adversarialBoxedTblProg
    (Cfg.Rc.Raw.layoutOfCert adversarialBoxedTblProg certRaw)
  ok &&
    Lraw.arrKind 0 0 == .packed .w64 &&
    !(Cfg.Rc.Raw.arrLayoutOkWith Cfg.Rc.Raw.allAnyExportParams adversarialBoxedTblProg Lraw)

/-! ## 2c. `P0-2` CLI fail-closed validation guards (`--grounded --stream`, `--packed-exports`) -/

private def cliParseIsErr (args : List String) : Bool :=
  match Cli.parse args with
  | .ok _ => false
  | .error _ => true

private def cliParseIsOk (args : List String) : Bool :=
  match Cli.parse args with
  | .ok _ => true
  | .error _ => false

-- `--stream` MUST fail closed under `--grounded`, `--certified`, default (grounded), or `--embed-cert`.
#guard cliParseIsErr ["compile", "foo.ixe", "--grounded", "--stream", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--certified", "--stream", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--stream", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--replay-only", "--stream", "--embed-cert", "--exe", "foo"]
-- `--stream` under explicit `--replay-only` / `--uncertified` succeeds.
#guard cliParseIsOk ["compile", "foo.ixe", "--replay-only", "--stream", "--exe", "foo"]
#guard cliParseIsOk ["compile", "foo.ixe", "--uncertified", "--stream", "--exe", "foo"]
-- `--packed-exports` MUST fail closed whenever it would be ignored (without `--uncertified`/
-- `--replay-only`, or with `--no-opt`, `--stream`, `--stdin`, `--cert`, `--emit-cert`,
-- `--exe` without `--no-embed-cert`, or `check-cert`).
#guard cliParseIsErr ["compile", "foo.ixe", "--packed-exports", "-o", "foo.o"]
#guard cliParseIsErr ["compile", "foo.ixe", "--grounded", "--packed-exports", "-o", "foo.o"]
#guard cliParseIsErr ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--no-opt", "-o", "foo.o"]
#guard cliParseIsErr ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--stream", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--stdin", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--exe", "foo"]
#guard cliParseIsErr ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--emit-cert", "foo.cert", "-o", "foo.o"]
#guard cliParseIsErr ["check-cert", "foo.ixe", "--packed-exports", "--cert", "foo.cert"]
-- `--packed-exports` on the uncertified staging route succeeds.
#guard cliParseIsOk ["compile", "foo.ixe", "--uncertified", "--packed-exports", "-o", "foo.o"]
#guard cliParseIsOk ["compile", "foo.ixe", "--replay-only", "--packed-exports", "-o", "foo.o"]
#guard cliParseIsOk ["compile", "foo.ixe", "--uncertified", "--packed-exports", "--exe", "foo", "--no-embed-cert"]

/-! ## 3. DR3 `StreamShell` seeding (`seedStreamFir` + `streamInputShapeOk`) -/

private def streamEchoProg : Fir.Program :=
  let echoFn : Fir.Fun :=
    { key := .const 0 []
      params := [(0, .tobj)]
      body :=
        .bind 1 (.prim (.arr .size) [.var 0])
          (.bind 2 (.prim (.arr .extract) [.var 0, .lit (.nat 0), .var 1])
            (.ret (.var 2)))
      vars := 3
      joins := 0 }
  { funs := Src.NatMap.leaf.insert 0 echoFn
    size := 1
    exports := [0]
    ctors := []
    known := {} }

#guard
  let seeded := Recheck.RcReplay.seedStreamFir 0 streamEchoProg
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells seeded
  Cfg.Rc.Raw.arrLayoutOk seeded L &&
    Recheck.RcReplay.streamInputShapeOk L 0 0 &&
    L.arrRetKind 0 == .packed .w8

/-! ## 4. Compile-time axiom purity checks (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.Own.Plain.CtorFold.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.CtorFold.run_sim

/-- info: 'IxCC.Own.Plain.UnpackProjJp.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.UnpackProjJp.run_sim

/-- info: 'IxCC.Own.Plain.FirOpt.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Own.Plain.FirOpt.run_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.run_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.run_sim

/-- info: 'IxCC.Cfg.Rc.NatCells.Box.boxProgWith_call_soe_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.NatCells.Box.boxProgWith_call_soe_typed

/-- info: 'IxCC.Cfg.Rc.Proof.Array.arrLayoutOkWith_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.arrLayoutOkWith_parts

/-- info: 'IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim_typed_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim_typed_at

/-- info: 'IxCC.Rt.Rc.Array.extract_static_packed_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_static_packed_step

/-- info: 'IxCC.Rt.Rc.Array.extract_static_packed_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.extract_static_packed_refuses

/-- info: 'IxCC.Rt.Rc.Proof.streamByteArrEntry_sim_fir_cells_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.streamByteArrEntry_sim_fir_cells_out

/-- info: 'IxCC.Rt.Rc.Proof.cellsReturned_streamByteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Proof.cellsReturned_streamByteArray

/-- info: 'IxCC.Recheck.RcReplay.seedStreamFir_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.seedStreamFir_sim

/-- info: 'IxCC.Recheck.RcReplay.boxRun_seeded_stream_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.boxRun_seeded_stream_sim

/-- info: 'IxCC.Recheck.RcReplay.soundCellsStream_object_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundCellsStream_object_sim

/-- info: 'IxCC.Recheck.RcReplay.soundOptCellsStream_object_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundOptCellsStream_object_sim

/-- info: 'IxCC.Recheck.RcReplay.soundCellsStream_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundCellsStream_byteArray

/-- info: 'IxCC.Recheck.RcReplay.soundOptCellsStream_byteArray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundOptCellsStream_byteArray

/-- info: 'IxCC.Recheck.RcReplay.soundCellsStream_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundCellsStream_enum

/-- info: 'IxCC.Recheck.RcReplay.soundOptCellsStream_enum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.soundOptCellsStream_enum

end IxCCTests.PackedCellsTests
