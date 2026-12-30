import IxCC.Ground.StrRes
import IxCC.Shape.Src.TreeCore

/-!
# Reading a `String` result's observation (`IxCC.Ground.StrRead`)

The `String`-result gate (`groundCheckAStrRes`) relates SrcEval's value to the kernel through its
byte field. `strReadOkB` decides, on the object's erasure input and constructor table, what makes
the object's observation of that value read back at `ByteArray` as the byte field's kernel term:
a readback type at root 0, the string pins erasure reads (`SrcShape.strPinsOk`), and the reading
facts of `ByteArray` (`extReadFactsB`). `groundCheckAStrResR` is the gate with that decision
added. Its soundness is `IxCCCorrect.StrView`.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (Program)

/-- **The observation of a `String` result reads back at `ByteArray`**, decided on the erasure
input `I` and constructor table `T` of the object and root 0's readback type `ty0`: a readback
type exists; the string pins are erasure's (`SrcShape.strPinsOk`: `String.ofByteArray` and
`ByteArray.mk` unbox at field 0 and a string literal erases to the native array of its UTF-8
bytes); and the reading facts of `ByteArray` (`extReadFactsB`) hold under the schema of
`String.ofByteArray`'s field 0. So a `String` erases to its byte field's erasure and its
observation reads back as that field's kernel term (`IxCCCorrect.StrView`). -/
def strReadOkB (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (src : Program)
    (ty0 : Option (Rt.Sig × Rt.FoTy)) : Bool :=
  ty0.isSome && SrcShape.strPinsOk src I &&
  match src.roots.head? with
  | some (_, root) =>
    match strResIds? src root with
    | some (_, _, baTy) =>
      match extSchemaOf? src baTy with
      | some sch => extReadFactsB I T src sch .byteArray
      | none => false
    | none => false
  | none => false

/-- `groundCheckAStrRes` with the reading of the result's observation (`strReadOkB`) at the
object's erasure input, constructor table and root 0's readback type; its refusal is a
`strRead:` one. -/
def groundCheckAStrResR (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) (I : Lam.Erase.Input) (T : List Lam.CtorInfo)
    (ty0 : Option (Rt.Sig × Rt.FoTy)) : Except String Unit :=
  match groundCheckAStrRes k src ann n target with
  | .ok () =>
    if strReadOkB I T src ty0 then .ok ()
    else .error "strRead: the result's observation does not read back at ByteArray (readback \
      type, string pins or ByteArray erasure layout)"
  | .error e => .error e

end IxCC.Correct
