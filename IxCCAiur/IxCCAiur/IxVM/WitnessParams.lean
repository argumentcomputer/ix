import Ix.IxVM.ClaimHarness
import IxCCAiur.IxVM.PureVerify
import IxCK.Kernel.Audit.Axioms

/-! # The compiled witness as pure verifier parameters

The producer supplies the six streams consumed by the parameter readers.
The in-memory adapter uses the witness's actual digest words and the same
verifier as the compiled entry.
-/

namespace IxCCAiur.IxVM.WitnessParams

open Wire

/-- The bytes of a channel entry (each element a byte-valued field element). -/
def bytesOfGs (xs : Array Aiur.G) : ByteList :=
  byteListOfNatList (xs.toList.map (·.val.toNat))

/-- A 32-element address key as digest words. -/
def wordsOfKey (key : Array Aiur.G) : DigestWords :=
  digestWordsOfByteList (bytesOfGs key)

/-- The entries of channel `ch` of `io`, as `(key, value)` arrays. -/
def channelEntries (io : Aiur.IOBuffer) (ch : Nat) : List (Array Aiur.G × Array Aiur.G) :=
  let arena := io.data.getD (.ofNat ch) #[]
  io.map.fold (init := []) fun acc (c, key) info =>
    if c.val.toNat == ch then (key, arena.extract info.idx (info.idx + info.len)) :: acc else acc

/-- The `VerifyParams` a witness's channels carry, and the claim digest words of its public
input (eight packed little-endian words). -/
def paramsOfWitness (w : _root_.IxVM.ClaimHarness.ClaimWitness) :
    VerifyParams × List Nat :=
  let io := w.inputIOBuffer
  let blobCh (ch : Nat) := (channelEntries io ch).map fun (k, v) => (wordsOfKey k, bytesOfGs v)
  let claim := match (channelEntries io 0).head? with
    | some (_, v) => bytesOfGs v
    | none => .nil
  ({ claim
     trees := blobCh 1
     consts := blobCh 2
     hints := (channelEntries io 3).map fun (k, v) => (wordsOfKey k, (v.getD 0 (.ofNat 0)).val.toNat)
     blobs := blobCh 4
     roles := blobCh 6 },
   w.input.toList.map (·.val.toNat))

/-- A malformed public digest cannot select a claim. -/
def runVerify (p : VerifyParams) : List Nat → Nat
  | [d0, d1, d2, d3, d4, d5, d6, d7] => verify p d0 d1 d2 d3 d4 d5 d6 d7
  | _ => 0

theorem accepted {p : VerifyParams} {d : List Nat} (h : runVerify p d = 1) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7, d = [d0, d1, d2, d3, d4, d5, d6, d7] ∧
      verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1 := by
  unfold runVerify at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

theorem advice_empty (w : _root_.IxVM.ClaimHarness.ClaimWitness) :
    (paramsOfWitness w).1.advice = [] := rfl

end IxCCAiur.IxVM.WitnessParams

#guard_kernel_axioms IxCCAiur.IxVM.WitnessParams.accepted [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.WitnessParams.advice_empty [propext, Classical.choice, Quot.sound]
