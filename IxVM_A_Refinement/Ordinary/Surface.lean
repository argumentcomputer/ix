import IxVM_A.Source
import IxCK.Kernel.Audit.Axioms

namespace IxVM_A.Ordinary

open Aiur.Generic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private def stream (owner : String) : Bool :=
  owner == "IxByteStream::read_byte_stream" || owner == "IxByteStream::read_finite_byte_stream"

private def input (owner : String) : Bool :=
  owner == "IxVMCompat::io_get_info" || stream owner

private def known : Expr F → Bool
  | .literal f => [0, 1, 2, 3, 4, 6].contains f.val
  | _ => false

private def forwarded : Expr F → Bool
  | .var x => x == "channel"
  | _ => false

private def noShadow (owner : String) (p : Pattern F) : Bool :=
  !input owner || !(p.bindingNames.contains "channel")

private def checkHint (owner name : String) (ty : Ty) (key : Expr F) : Bool :=
  if name == "ixvm.io.info" || name == "ixvm.io.read" then
    ((name == "ixvm.io.info" && owner == "IxVMCompat::io_get_info") ||
      (name == "ixvm.io.read" && owner == "IxByteStream::read_byte_stream")) &&
    match key with
    | .tuple [ch, _] => forwarded ch
    | _ => false
  else if name == "ixvm.io.tag" then
    match key with
    | .tuple [ch, _] => known ch
    | _ => false
  else if name == "ixvm.io.family" then
    owner == "KernelModeled::family_locator" && ty == .array .field 32
  else name == "ixvm.io.claim" || !name.startsWith "ixvm.io."

private def checkCall (owner callee : String) (args : List (Expr F)) : Bool :=
  if input callee then
    match args with
    | ch :: _ => known ch ||
        (stream owner && callee == "IxByteStream::read_byte_stream" && forwarded ch)
    | _ => false
  else callee != "KernelModeled::read_payload"

mutual
  private def clean (owner : String) : Expr F → Bool
    | .literal _ | .var _ | .global .. => true
    | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
    | .record _ xs | .update _ xs | .builtin _ xs => cleanList owner xs
    | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
    | .store x | .load x | .neg x | .control _ x => clean owner x
    | .hint ty key name => checkHint owner name ty key && clean owner key
    | .letValue p v b => noShadow owner p && clean owner v && clean owner b
    | .binary _ x y => clean owner x && clean owner y
    | .call name _ xs => checkCall owner name xs && cleanList owner xs
    | .matchValue x arms => clean owner x && cleanArms owner arms
  private def cleanList (owner : String) : List (Expr F) → Bool
    | [] => true
    | x :: xs => clean owner x && cleanList owner xs
  private def cleanArms (owner : String) : List (Pattern F × Expr F) → Bool
    | [] => true
    | (p, x) :: rest => noShadow owner p && clean owner x && cleanArms owner rest
end

def ordinaryIO (f : Function F) : Bool :=
  !(["KernelModeled::read_payload", "KernelModeled::check_witnesses", "KernelModeled::member_val",
    "KernelModeled::check_iota_rule", "KernelModeled::check_projs",
    "KernelModeled::check_advice_records"].contains f.name) &&
  (!input f.name || f.params.head?.map Prod.fst == some "channel") && clean f.name f.body

theorem ordinaryIO_checked : IxVM_A.program.functions.all ordinaryIO = true := by
  decide +kernel

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryIO_checked [propext, Classical.choice, Quot.sound]
