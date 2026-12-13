import IxCCAiur.CertifiedEntryLimbs
import IxCCAiur.CertifiedBlake3MmcsBinding

/-! # Guarded Goldilocks and Blake3 bindings in the final linked world -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedGuardedBlake3

open Aiur Aiur.Generic
open Fir (FunId)
open Lower (Fn qualified funName)
open CertifiedBlake3MmcsBinding
open CertifiedEntryGate
open CertifiedPassChain (EntryAbi CertifiedEntryLinked CertifiedBuildOptions)
open BigNatChainBridge (BigBoundSoundRelative)

/-- Install the scheduled guarded bodies after unfused lowering so that each slow branch is
the exact original arbitrary-precision body. The gate independently checks the returned sites. -/
def install (src : Src.Program) (l : Driver.TypedLinked) (compression : Driver.CompressionOptions) (i : Nat) :
    Except String (Driver.TypedLinked × List (FunId × String)) := do
  let P := StructuredEntry.functionsOnly l.firWork
  let tagged (op : String) (id : FunId) (f : Fir.Fun) :=
    (l.resolvedSched.forFun id (Driver.funAddress? src f)).intrinsic == some op
  let lowered := GoldilocksLimbMul.lowerProgram P
    (fun id f => compression.fastGoldilocksLimbs && tagged "field.mul" id f) l.lowered
    (fun id f => compression.fastGoldilocksAdd && tagged "field.add" id f)
  let names := lowered.program.functions.foldl (fun out f => out.insert f.name) ({} : Std.HashSet String)
  let sites := P.funList.filterMap fun (id, f) => Id.run do
    let name := funName id
    if (compression.fastGoldilocksLimbs && tagged "field.mul" id f &&
        names.contains (name ++ "_goldilocks_limb_fallback")) ||
        (compression.fastGoldilocksAdd && tagged "field.add" id f &&
        names.contains (name ++ "_goldilocks_limb_add_fallback")) then
      return some (id, qualified name)
    return none
  if sites.isEmpty then throw "no scheduled guarded Goldilocks operation matched its limb signature and source body"
  let aliasSpec? ← match l.aliasSpec? with
    | none => pure none
    | some spec => some <$> CompressionIntrinsics.aliasEntry lowered.program i (some spec.entry) spec.assertOk
  let program := Driver.linkedProgramWithAllPrims Driver.F (compression.toLinkConfig aliasSpec?) lowered
  let prepared ← Aiur.Modules.prepare program [l.entry]
  return ({l with lowered, program, prepared, aliasSpec?}, sites)

/-- The binding proof only needs the functions whose bodies implement Blake3 witnesses. -/
def blakeFns (l : Driver.TypedLinked) (wits : List B3WitM) : List Fn :=
  l.lowered.program.functions.filter fun f => wits.any fun w => f.name == funName w.g

def checkBlake (l : Driver.TypedLinked) (wits : List B3WitM) : Bool :=
  match entryBigLowering l with
  | .error _ => false
  | .ok (_, plan) =>
    let s := l.prepared.environment.source
    let fs := blakeFns l wits
    Blake3Spec.checkBlake3World s &&
      (!wits.any B3WitM.needsU32FromField || CertifiedBlake3FieldChip.checkU32FromField s) &&
      fs.all (World.checkFunction s) &&
      wits.all (checkB3WitM (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan fs)

theorem blakeSound {l : Driver.TypedLinked} {wits : List B3WitM} (checked : checkBlake l wits = true) :
    ∀ lp plan, entryBigLowering l = .ok (lp, plan) →
      ∀ g chip, (g, chip) ∈ b3MAllBindings wits →
        BigBoundSoundRelative (StructuredEntry.functionsOnly l.firWork) l.lowered.cert plan
          l.prepared.environment.source.world g chip 0 (b3MAllSlack wits) := by
  intro lp plan lowering g chip member
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp member
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  simp only [checkBlake, lowering, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at checked
  obtain ⟨⟨⟨b3, fromField⟩, fns⟩, all⟩ := checked
  let s := l.prepared.environment.source
  have hasFns : InlineFuseProof.WorldHasFns s.world (blakeFns l wits) := by
    intro f member
    exact World.worldHasFn_of_check s (InlineFuseDriverBridge.head?_ne_dollar_of_qualified f.name)
      (List.all_eq_true.mp fns f member)
  have lib := Blake3Spec.blake3LibraryWorld_of_check b3
  have wit := List.all_eq_true.mp all w hw
  cases w with
  | mmcs w =>
    exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
      (boundSound_of_checkB3MmcsWit Gadgets.goldilocks_fieldCompatible lib.toCompress hasFns wit 0)
  | compress w =>
    cases w with
    | u32 w =>
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
        (CertifiedBlake3Binding.boundSound_of_checkB3CompressWit
          Aiur.Library.U32.Goldilocks.compatible lib hasFns wit 0)
    | field w =>
      have needed : wits.any B3WitM.needsU32FromField = true :=
        List.any_eq_true.mpr ⟨_, hw, by simp [B3WitM.needsU32FromField, CertifiedBlake3FieldBinding.B3Wit.isU32]⟩
      have validated := fromField.resolve_left (by simp [needed])
      exact BigBoundSoundRelative.mono (Nat.le_refl _) (le_b3MAllSlack hw)
        (CertifiedBlake3FieldBinding.boundSound_of_checkB3CompressFieldWit
          Gadgets.goldilocks_fieldCompatible lib (CertifiedBlake3FieldChip.u32FromFieldSpec_of_check lib validated)
          hasFns wit 0)

/-- Check every unbound function against BigNat lowering and each exceptional body against its
own source semantics. All checks refer to the same executable world. -/
def evaluate (abi : EntryAbi) (l : Driver.TypedLinked) (front : Driver.Front) (i : Nat)
    (opts : CertifiedBuildOptions) (srcWit : abi.SrcWit) (fuelEraseMin : Nat)
    (limbs : List (FunId × String)) (wits : List B3WitM) : Except String Unit := do
  unless CertifiedEntryLimbs.checkGuardedLimbBindings l l.prepared.environment.source limbs 2 do
    throw "guarded Goldilocks inputs, fallback, decoder, or wrapper failed their checks"
  unless checkBlake l wits do throw "final-world Blake3 bindings failed their checks"
  evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin l.prepared.environment.source
    (limbs ++ b3MAllBindings wits)

theorem evaluate_implies_linked_source {abi : EntryAbi} {l : Driver.TypedLinked} {front : Driver.Front}
    {i : Nat} {opts : CertifiedBuildOptions} {srcWit : abi.SrcWit} {fuelEraseMin : Nat}
    {limbs : List (FunId × String)} {wits : List B3WitM}
    (rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (passed : evaluate abi l front i opts srcWit fuelEraseMin limbs wits = .ok ()) :
    ∃ c : CertifiedEntryLinked abi front i,
      c.P1 = l.fuelErase.program ∧ c.srcWit = srcWit ∧ c.levels = front.levels ∧
      c.P4 = l.firWork ∧ c.linked.lowered = l.lowered ∧
      c.linked.prepared.environment.source.world = l.prepared.environment.source.world := by
  cases guards : CertifiedEntryLimbs.checkGuardedLimbBindings l l.prepared.environment.source limbs 2 with
  | false => simp [evaluate, guards] at passed
  | true =>
    cases hashes : checkBlake l wits with
    | false => simp [evaluate, guards, hashes] at passed
    | true =>
      have checked : evaluateEntryCertifiedChecks abi l front i opts srcWit fuelEraseMin
          l.prepared.environment.source (limbs ++ b3MAllBindings wits) = .ok () := by
        simpa [evaluate, guards, hashes] using passed
      apply entryChecks_implies_linked_source rechecked
        (EntryGateObligations.unfused l i _ 0 (b3MAllSlack wits) ?_) checked
      intro lp plan lowering g chip member
      rcases List.mem_append.mp member with h | h
      · exact CertifiedEntryLimbs.boundSound_of_checkGuardedLimbBindings guards 0 _ lp plan lowering g chip h
      · exact blakeSound hashes lp plan lowering g chip h

/-- info: 'IxCC.AiurBackend.CertifiedGuardedBlake3.evaluate_implies_linked_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evaluate_implies_linked_source

end IxCC.AiurBackend.CertifiedGuardedBlake3
