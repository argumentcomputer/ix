import IxCC.Shape.Src.CheckTCore
import IxCC.Shape.Src.ByteCheckCore
import IxCC.Shape.Src.HookCore

/-!
# Executable core of array-aware `ByteArray` shape decision (`IxCC.Shape.Src.ByteCheckTCore`)

Executable definitions (`byteArrayEntryOkArrT`, `byteArrayEntryOkT`, `byteRootShapeOkT`,
`findByteRootShapeT?`, `findByteRootShapeT?_some`, `byteNatRootOkT`, `byteEnumRootOkT`,
`byteRootOkT`), separated from soundness proofs (`IxCC.Shape.Src.ByteCheckT`) so production
binaries (`ixcc`) do not import `IxCC.Exe.Bytes.RcExe`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang)
open IxCC.Shape (Shape arrows)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-- Arrayified `ByteArray` entry (`Produce.produceAllT`): `ByteArray.mk` carries an array
`.arr (.word .w8) none` or `.arr (.data dU8) none`, and `p.known.{arrayMk,listNil,listCons}`
match `ids`. -/
def byteArrayEntryOkArrT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds) (dBa : Nat) : Bool :=
  match cert.words.lookup .w8, cert.datas[dBa]? with
  | some (dU8, _, _), some DBa =>
    let arrFieldOk :=
      decide (DBa.ctors = [(ids.baMk, [.arr (.word .w8) none])]) ||
      decide (DBa.ctors = [(ids.baMk, [.arr (.data dU8) none])])
    arrFieldOk &&
    decide (DBa.params.length = 0) && decide (DBa.ls = []) &&
    decide (p.known.arrayMk = some ids.arrMk) &&
    decide (p.known.listNil = some ids.listNil) &&
    decide (p.known.listCons = some ids.listCons) &&
    (p.wordCtor? .w8).isSome && p.known.bitVecOfFin.isSome && p.known.finMk.isSome
  | _, _ => false

/-- Check that `cert`'s data table contains a valid `ByteArray` entry at `dBa` — either arrayified
(`byteArrayEntryOkArrT`, from `Produce.produceAllT`) or an explicit `ByteArray → Array → List → UInt8`
tower (`byteArrayEntryOk`, from `Produce.produceAll`). -/
def byteArrayEntryOkT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds) (dBa : Nat) : Bool :=
  byteArrayEntryOkArrT p cert ids dBa ||
  match cert.datas[dBa]? with
  | some DBa =>
    match DBa.ctors with
    | [(cBa, [.data dArr])] =>
      if cBa == ids.baMk then
        match cert.datas[dArr]? with
        | some DArr =>
          match DArr.ctors with
          | [(cArr, [.data dList])] =>
            if cArr == ids.arrMk then byteArrayEntryOk p cert ids dBa dArr dList else false
          | _ => false
        | none => false
      else false
    | _ => false
  | none => false

/-- Check whether `cert` witnesses a `ByteArray → ρ` root shape for `root` at data index `dBa`. -/
def byteRootShapeOkT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa : Nat) (ρ : Shape) : Bool :=
  byteArrayEntryOkT p cert ids dBa &&
  decide ((root, ([] : Levels), arrows [.data dBa] ρ) ∈ cert.insts)

/-- Search `cert.datas` for a data index `dBa` witnessing `byteRootShapeOkT`. -/
def findByteRootShapeT? (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (ρ : Shape) : Option Nat :=
  (List.range cert.datas.length).find? fun dBa => byteRootShapeOkT p cert ids root dBa ρ

theorem findByteRootShapeT?_some {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {root : CId} {ρ : Shape} {dBa : Nat}
    (h : findByteRootShapeT? p cert ids root ρ = some dBa) :
    byteRootShapeOkT p cert ids root dBa ρ = true := by
  unfold findByteRootShapeT? at h
  exact List.find?_some (p := fun dBa => byteRootShapeOkT p cert ids root dBa ρ) h

/-- Check whether root 0 of `f` has a `ByteArray → Nat` shape in `sc`. -/
def byteNatRootOkT (src : Program) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  match src.roots[0]? with
  | some (_, root) =>
    (findByteRootShapeT? src sc ids root .nat).isSome &&
    decide (Recheck.resultTy src root = some .nat)
  | none => false

/-- Check whether root 0 of `f` has a `ByteArray → Enum B` shape in `sc` whose constructors are
all level-monomorphic and accepted by `f.view 0`. -/
def byteEnumRootOkT (f : Recheck.Front) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  match f.src.roots[0]? with
  | some (_, root) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      (findByteRootShapeT? f.src sc ids root (.enum e.1)).isSome &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view 0 (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- **A standard-input `ByteArray → Nat | Enum` root of `sc` under `certOkT`** (mirror of
`SrcShape.rootOk`). -/
def byteRootOkT (f : Recheck.Front) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  byteNatRootOkT f.src sc ids || byteEnumRootOkT f sc ids

end IxCC.SrcShape
