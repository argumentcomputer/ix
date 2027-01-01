import Ix.Cert.Whir.SingleDigestWhirCore

/-! # Replay of the AIR polynomial and LogUp challenge loops

Include every sumcheck degree and the top binary layer when present.
In the hiding verifier the offset and extra blinding variable are read
and checked at each layer before continuing.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

open Cryptix.CertiWHIR.Hop4Air

namespace Recorded

variable {α β ι : Type} {H : Oracle} {n : Nat}

theorem guard {p : Prop} [Decidable p] {x : α} {f : Oracle → α} (a : Recorded H n f) :
    Recorded H n (fun G => if p then x else f G) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]
    exact const _ _ _
  · simpa only [h, ↓reduceIte] using a

theorem branch {p : Prop} [Decidable p] {f g : Oracle → α}
    (a : Recorded H n f) (b : Recorded H n g) :
    Recorded H n (fun G => if p then f G else g G) := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using a
  · simpa only [h, ↓reduceIte] using b

theorem readChoice {p : Prop} [Decidable p] {a b : Option α}
    {g : Oracle → α → Option β} (r : ∀ v, Recorded H n (fun G => g G v)) :
    Recorded H n (fun G => if p then a >>= g G else b >>= g G) :=
  branch (read r) (read r)

theorem check {p : Prop} [Decidable p] {g : Oracle → Unit → Option β}
    (ok : Recorded H n (fun G => g G ())) :
    Recorded H n (fun G => if p then (failure : Option Unit) >>= g G else g G ()) :=
  branch (show Recorded H n (fun _ => (none : Option β)) from const _ _ _) ok

theorem array (xs : Array ι) {start : Oracle → α} {g : Oracle → ι → α → Option (ForInStep α)}
    (cost : ι → Nat) (a : Recorded H n start)
    (b : ∀ i s, Recorded H (cost i) (fun G => g G i s)) :
    Recorded H (n + (xs.toList.map cost).sum) (fun G => forIn xs (start G) (g G)) := by
  apply step (g := fun G s => forIn xs s (g G)) a
  simp only [← Array.forIn_toList]
  exact loop _ _ cost (fun i _ => b i)

theorem starting (count : Nat) {start : Oracle → α}
    {g : Oracle → Nat → α → Option (ForInStep α)} (cost : Nat)
    (a : Recorded H n start) (b : ∀ i s, Recorded H cost (fun G => g G i s)) :
    Recorded H (n + count * cost) (fun G => forIn [0:count] (start G) (g G)) := by
  apply step (g := fun G s => forIn [0:count] s (g G)) a
  exact rounds _ _ cost (fun i _ => b i)

theorem fst {f : Oracle → α} {b : β} (a : Recorded H n f) :
    Recorded H n (fun G => (f G, b)) := a.map fun x => (x, b)

theorem snd {f : Oracle → β} {a : α} (b : Recorded H n f) :
    Recorded H n (fun G => (a, f G)) := b.map fun x => (a, x)

end Recorded

def polyCost := 1 + extBudget

def polyProgram (degree : Nat) (cl : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Program polyCost (fun G => recvSumcheckPolyWith (whir G) degree cl c t) := by
  unfold recvSumcheckPolyWith
  apply Program.guard
  apply Program.read
  rintro ⟨c', coeffs, payload, hi⟩
  apply Program.bind (m := 0) (taggedDrawProgram t .whirSumcheck payload)
  intro _
  exact Program.const _ _

theorem poly (H : Oracle) (degree : Nat) (cl : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Recorded H polyCost (fun G => recvSumcheckPolyWith (whir G) degree cl c t) :=
  (polyProgram degree cl c t).recorded H

def sliceDrawProgram (t : V7Challenger) (xs : Array GoldilocksExt5) :
    Program polyCost (fun G => sampleChallengeExt5With (whir G)
      (observeExt5SliceWith (whir G) t xs)) :=
  taggedDrawProgram t .whirSumcheck _

theorem slice_draw (H : Oracle) (t : V7Challenger) (xs : Array GoldilocksExt5) :
    Recorded H polyCost (fun G => sampleChallengeExt5With (whir G)
      (observeExt5SliceWith (whir G) t xs)) :=
  (sliceDrawProgram t xs).recorded H

def layerCost (spec : GkrLayerSpec) :=
  extBudget + (spec.bitDepth * polyCost + (polyCost + extBudget))

def layersCost (bits : Nat) := 1 + ((gkrLayerSchedule bits).toList.map layerCost).sum

def layersProgram (bits : Nat) (rat : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Program (layersCost bits) (fun G => verifyGkrLogupTransparentWith (whir G) bits rat c t) := by
  unfold verifyGkrLogupTransparentWith
  apply Program.read
  rintro ⟨c₁, den⟩
  apply Program.guard
  apply Program.bind (n := layersCost bits) (m := 0)
  · unfold layersCost
    apply Program.array
    · apply Program.snd
      apply Program.fst
      apply taggedProgram
    intro spec state
    unfold layerCost
    apply Program.bind (drawProgram _)
    rintro ⟨t₁, lam⟩
    apply Program.bind
    · apply Program.rounds
      intro _ _ _
      apply Program.bind (m := 0) (polyProgram _ _ _ _)
      intro _
      exact Program.const _ _
    · intro step
      apply Program.readChoice
      intro eqV
      apply Program.branch
      · apply Program.read
        intro values
        apply Program.check
        apply Program.bind (sliceDrawProgram _ _)
        intro _
        exact Program.const _ _
      · apply Program.read
        intro values
        apply Program.check
        apply Program.bind (sliceDrawProgram _ _)
        intro _
        apply Program.bind (m := 0) (drawProgram _)
        intro _
        exact Program.const _ _
  · intro _
    exact Program.const _ _

theorem layers (H : Oracle) (bits : Nat) (rat : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Recorded H (layersCost bits) (fun G => verifyGkrLogupTransparentWith (whir G) bits rat c t) :=
  (layersProgram bits rat c t).recorded H

def layerZkCost (spec : GkrLayerSpec) :=
  extBudget + ((1 + spec.bitDepth * polyCost) + (polyCost + (polyCost + extBudget)))

def layersZkCost (bits : Nat) :=
  extBudget + (1 + ((gkrLayerSchedule bits).toList.map layerZkCost).sum)

def layersZkProgram (bits : Nat) (alpha rat : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Program (layersZkCost bits)
      (fun G => verifyGkrLogupZkWith (whir G) bits alpha rat c t) := by
  unfold verifyGkrLogupZkWith layersZkCost
  apply Program.guard
  apply Program.bind (drawProgram _)
  rintro ⟨t₀, y₀⟩
  apply Program.guard
  apply Program.read
  rintro ⟨c₀, den⟩
  apply Program.bind (n := 1 + ((gkrLayerSchedule bits).toList.map layerZkCost).sum) (m := 0)
  · apply Program.array
    · apply Program.snd
      apply Program.fst
      apply taggedProgram
    intro spec state
    unfold layerZkCost
    apply Program.bind (drawProgram _)
    rintro ⟨t₁, lam⟩
    apply Program.read
    rintro ⟨c₁, offset⟩
    apply Program.bind
    · apply Program.starting
      · apply Program.snd
        apply Program.fst
        apply taggedProgram
      intro _ _
      apply Program.bind (m := 0) (polyProgram _ _ _ _)
      intro _
      exact Program.const _ _
    · intro step
      apply Program.bind (polyProgram _ _ _ _)
      intro endStep
      apply Program.guard
      apply Program.readChoice
      intro eqV
      apply Program.branch
      · apply Program.read
        intro values
        apply Program.bind (sliceDrawProgram _ _)
        intro _
        exact Program.const _ _
      · apply Program.read
        intro values
        apply Program.bind (sliceDrawProgram _ _)
        intro _
        apply Program.bind (m := 0) (drawProgram _)
        intro _
        exact Program.const _ _
  · intro _
    exact Program.const _ _

theorem layers_zk (H : Oracle) (bits : Nat) (alpha rat : GoldilocksExt5) (c : TwoCursor)
    (t : V7Challenger) :
    Recorded H (layersZkCost bits)
      (fun G => verifyGkrLogupZkWith (whir G) bits alpha rat c t) :=
  (layersZkProgram bits alpha rat c t).recorded H

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.poly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms poly

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.layers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layers

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.layers_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms layers_zk

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
