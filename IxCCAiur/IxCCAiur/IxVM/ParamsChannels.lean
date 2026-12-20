import IxCCAiur.ParamsEntrySound
import IxCK.Kernel.Audit.Axioms

/-! # Channel use of the generated parameter readers

The outer let-bindings fetch lengths and counts through hints. Their calls
pass the same channels to the byte-stream and keyed-list readers. The reserved
constructor field must introduce neither a hint nor a call.
-/

namespace IxCCAiur.IxVM.ParamsChannels

open IxCC.AiurBackend IxCC.AiurBackend.ParamsEntry

def hintChannels : Lower.Expr → List Nat
  | .letValue _ (.hint _ (.literal key) _) e => key :: hintChannels e
  | .letValue _ _ e => hintChannels e
  | _ => []

def callChannels : Lower.Expr → List Nat
  | .letValue _ (.call _ _ (.literal key :: _)) e => key :: callChannels e
  | .letValue _ _ e => callChannels e
  | _ => []

theorem readParams_channels (d : ParamsDesc) :
    hintChannels (readParamsBody d) = [0, 2, 4, 6, 1, 3] ∧
    callChannels (readParamsBody d) = [0, 2, 4, 6, 1, 3] := by
  unfold readParamsBody emptyKeyedBytes wrapStore
  cases d.params.isPtr <;> cases d.bytesList.isPtr <;> exact ⟨rfl, rfl⟩

theorem readParamsStream_channels (d : ParamsDesc) :
    hintChannels (readParamsStreamBody d) = [0, 2, 4, 6, 1, 3] ∧
    callChannels (readParamsStreamBody d) = [0, 2, 4, 6, 1, 3] := by
  unfold readParamsStreamBody emptyKeyedBytes wrapStore
  cases d.params.isPtr <;> cases d.bytesList.isPtr <;> exact ⟨rfl, rfl⟩

end IxCCAiur.IxVM.ParamsChannels

#guard_kernel_axioms IxCCAiur.IxVM.ParamsChannels.readParams_channels [propext, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ParamsChannels.readParamsStream_channels [propext, Quot.sound]
