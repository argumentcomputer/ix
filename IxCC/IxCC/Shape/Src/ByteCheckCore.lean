import IxCC.Shape.Src.CheckCore
import IxCC.Exe

/-!
# Executable core of standard-input `ByteArray` shape decision (`IxCC.Shape.Src.ByteCheckCore`)

Executable definitions (`byteArrayEntryOk`, `byteRootShapeOk`), separated from soundness proofs
(`IxCC.Shape.Src.ByteCheck`) so production binaries do not import `IxCC.Exe.Bytes.Exe`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-- Check that `cert`'s data table contains the `ByteArray → Array → List → UInt8`
entries at indices `(dBa, dArr, dList)`, matching `ids : Exe.ByteArrayIds` and
accepting either `.word .w8` or `.data dU8` as the `List` element shape. -/
def byteArrayEntryOk (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (dBa dArr dList : Nat) : Bool :=
  match cert.words.lookup .w8, cert.datas[dBa]?, cert.datas[dArr]?, cert.datas[dList]? with
  | some (dU8, _, _), some DBa, some DArr, some DList =>
    let elemOk :=
      decide (DList.ctors = [(ids.listNil, []), (ids.listCons, [.word .w8, .data dList])]) ||
      decide (DList.ctors = [(ids.listNil, []), (ids.listCons, [.data dU8, .data dList])])
    elemOk &&
    decide (DList.params.length = 1) && decide (DList.ls = [0]) &&
    decide (DArr.ctors = [(ids.arrMk, [.data dList])]) &&
    decide (DArr.params.length = 1) && decide (DArr.ls = [0]) &&
    decide (DBa.ctors = [(ids.baMk, [.data dArr])]) &&
    decide (DBa.params.length = 0) && decide (DBa.ls = []) &&
    (p.wordCtor? .w8).isSome && p.known.bitVecOfFin.isSome && p.known.finMk.isSome
  | _, _, _, _ => false

/-- Check whether `cert` witnesses a `ByteArray → ρ` root shape for `root` via
some data-entry triple `(dBa, dArr, dList)`. -/
def byteRootShapeOk (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa dArr dList : Nat) (ρ : Shape) : Bool :=
  byteArrayEntryOk p cert ids dBa dArr dList &&
  decide ((root, ([] : Levels), arrows [.data dBa] ρ) ∈ cert.insts)

end IxCC.SrcShape
