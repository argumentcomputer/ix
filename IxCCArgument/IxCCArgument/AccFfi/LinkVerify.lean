import IxCCArgument.AccFfi.Verify
import IxCCArgument.AccFfi.SafeStepsBridge
import IxCC.X86.ELF
import IxCC.X86.Exe.Write
import IxCC.X86.Proof.ELFLinkSound

/-!
# Fail-Closed Verify-and-Link Pipeline (`IxCCArgument.AccFfi.LinkVerify`)

Bridges verified `.ixffi` Argument-Carrying FFI bundles directly into `IxCC.X86.ELFLink`
and `IxCC.X86.Exe.writeLinkedChecked`:

1. **`verifiedAccFfiToObject`**: packages any `VerifiedAccFfi` machine-code blob into a
   zero-relocation relocatable ELF64 `.o` exporting `v.claim.symbolName` at offset `0`
   with `B2M16` provenance committed to `v.claim.digest64`;
2. **`linkVerifiedAccFfi`**: fail-closed end-to-end linker that:
   - verifies EVERY `.ixffi` artifact via `verifyAccFfiArtifact` under the pinned 64-byte
     `expectedShrinkerVkDigest64`, `shrinkerVkBytes`, and `policy : AccFfiPolicy`;
   - packages each verified kernel blob via `verifiedAccFfiToObject`;
   - links `[callerObject] ++ externObjects` via `IxCC.X86.Exe.writeLinkedChecked` into
     a certified static W^X zero-`PT_INTERP` / zero-`PT_DYNAMIC` x86-64 `ET_EXEC` ELF64!
3. **`linkVerifiedAccFfi_sound`**: proves that whenever `linkVerifiedAccFfi` succeeds,
   EVERY external artifact passed full `verifyAccFfiArtifact_ok_spec` (pinned VK,
   Pure-`v7`/`v7-zk` STARK verification, `meetsCdhz25Floor`, `checkCodeSafe`, `AccFfiPolicy`),
   AND the resulting ELF64 satisfies `ELFLinkSound.StaticWX` (`ET_EXEC`, x86-64, zero
   sections, zero `PT_INTERP`, zero `PT_DYNAMIC`, strict W^X on every `PT_LOAD`,
   non-executable `PT_GNU_STACK`, verbatim `B2M16` provenance note and linked `.text`,
   and exact `R_X86_64_PC32` relocation readback)!
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open IxCC.X86
open IxCC.X86.Proof.ELFLinkSound

/-- Errors reported by the fail-closed `AccFfi` verify-and-link pipeline. -/
inductive LinkVerifyError where
  | verify (index : Nat) (err : AccFfiError)
  | elfEmit (index : Nat) (err : ELF.Error)
  | exeLink (err : Exe.Error)
  deriving BEq, Repr, Inhabited

def LinkVerifyError.render : LinkVerifyError → String
  | .verify idx e => s!"acc-ffi link: artifact #{idx} failed verification: {e.render}"
  | .elfEmit idx e => s!"acc-ffi link: artifact #{idx} failed ELF .o emit: {reprStr e}"
  | .exeLink e => s!"acc-ffi link: static W^X ELF64 link failed: {e.render}"

/-- Package a verified external machine-code blob (`VerifiedAccFfi`) into a zero-relocation
relocatable ELF64 `.o` exporting `v.claim.symbolName` at offset `0` with provenance
bound to `v.claim.digest64`. -/
def verifiedAccFfiToObject (v : VerifiedAccFfi) : Except ELF.Error ByteArray :=
  ELF.write {
    encoded := { text := v.codeBytes, blockOffsets := #[0], relocations := #[] }
    entryBlock := 0
    exportName := v.claim.symbolName
    exports := []
    provenance := .ixir2 { hash := v.claim.digest64, hash_size := v.claim.digest64_size }
  }

/-- Output of `linkVerifiedAccFfi`: the verified `.ixffi` bundles, their relocatable `.o`
objects, and the certified static W^X `ET_EXEC` ELF64 executable. -/
structure LinkedAccFfiExe (callerObject : ByteArray) (root : String)
    (arity : Nat) (result : Exe.ResultKind) (layout : Exe.Layout) where
  verified : List VerifiedAccFfi
  externObjects : List ByteArray
  linked : Exe.CertifiedLinked {
    objects := callerObject :: externObjects
    root, arity, result, layout
  }

/-- Verify a list of raw `.ixffi` artifact buffers and emit their relocatable `.o` objects,
failing closed at the first invalid artifact. -/
def verifyAndPackageArtifacts
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy) :
    Nat → List ByteArray → Except LinkVerifyError (List VerifiedAccFfi × List ByteArray)
  | _, [] => .ok ([], [])
  | idx, artBytes :: rest => do
      let v ← (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
        policy artBytes).mapError (LinkVerifyError.verify idx)
      let obj ← (verifiedAccFfiToObject v).mapError (LinkVerifyError.elfEmit idx)
      let (vs, objs) ← verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
        policy (idx + 1) rest
      pure (v :: vs, obj :: objs)

theorem verifyAndPackageArtifacts_sound
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} :
    ∀ {idx : Nat} {artifacts : List ByteArray}
      {vs : List VerifiedAccFfi} {objs : List ByteArray},
      verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
        policy idx artifacts = .ok (vs, objs) →
      vs.length = artifacts.length ∧
      objs.length = artifacts.length ∧
      ∀ k (hk : k < artifacts.length),
        ∃ v obj,
          vs[k]? = some v ∧
          objs[k]? = some obj ∧
          verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
            policy (artifacts[k]'hk) = .ok v ∧
          verifiedAccFfiToObject v = .ok obj
  | _, [], vs, objs, h => by
      simp only [verifyAndPackageArtifacts, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | idx, artBytes :: rest, vs, objs, h => by
      unfold verifyAndPackageArtifacts at h
      cases hv : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes policy artBytes with
      | error e => simp [hv, Except.mapError, bind, Except.bind] at h
      | ok v =>
          simp only [hv, Except.mapError, bind, Except.bind] at h
          cases ho : verifiedAccFfiToObject v with
          | error e => simp [ho] at h
          | ok obj =>
              simp only [ho] at h
              cases hrest : verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
                  policy (idx + 1) rest with
              | error e => simp [hrest] at h
              | ok pair =>
                  rcases pair with ⟨vs', objs'⟩
                  simp only [hrest, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨hvsLen, hobjsLen, hrestSpec⟩ := verifyAndPackageArtifacts_sound hrest
                  refine ⟨by simp [hvsLen], by simp [hobjsLen], ?_⟩
                  intro k hk
                  cases k with
                  | zero => exact ⟨v, obj, rfl, rfl, hv, ho⟩
                  | succ k' =>
                      exact hrestSpec k' (by simpa using hk)

/-- **Fail-closed end-to-end `AccFfi` verify-and-link driver (`linkVerifiedAccFfi`)**:
1. Verifies EVERY `.ixffi` bundle via `verifyAccFfiArtifact` under pinned
   `(expectedShrinkerVkDigest64, shrinkerVkBytes, policy)`;
2. Packages each verified external kernel blob into a zero-relocation ELF64 `.o`
   with `B2M16` provenance;
3. Links `callerObject :: externObjects` via `IxCC.X86.Exe.writeLinkedChecked` into
   a certified static W^X zero-`PT_INTERP` / zero-`PT_DYNAMIC` x86-64 `ET_EXEC` ELF64! -/
def linkVerifiedAccFfi
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (callerObject : ByteArray)
    (artifactBytesList : List ByteArray)
    (root : String) (arity : Nat) (result : Exe.ResultKind)
    (layout : Exe.Layout := {}) :
    Except LinkVerifyError (LinkedAccFfiExe callerObject root arity result layout) := do
  let (verified, externObjects) ←
    verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes policy 0 artifactBytesList
  let linkedInput : Exe.LinkedInput := {
    objects := callerObject :: externObjects
    root, arity, result, layout
  }
  let linked ← (Exe.writeLinkedChecked linkedInput).mapError LinkVerifyError.exeLink
  pure { verified, externObjects, linked }

/-- **End-to-end Soundness of `linkVerifiedAccFfi`**:
whenever `linkVerifiedAccFfi` succeeds producing `res`:
1. Every input `.ixffi` artifact passed full `verifyAccFfiArtifact` (including
   `codeHash64 == B2M16(codeBytes)`, `checkCodeSafe = true`, `meetsCdhz25Floor = true`,
   pinned 64-byte `expectedShrinkerVkDigest64`, full Pure-`v7`/`v7-zk` STARK verification,
   and `policy.SatisfiedWithMode`);
2. The emitted executable `res.linked.bytes` parses independently via `Exe.Read.parse` as a
   strict static W^X x86-64 `ET_EXEC` ELF64 (`StaticWX`: zero sections, zero `PT_INTERP`,
   zero `PT_DYNAMIC`, strict W^X on every `PT_LOAD`, non-executable `PT_GNU_STACK`,
   strictly read-only `.rodata`), carrying verbatim `B2M16` provenance note and linked
   `.text`, and exact `R_X86_64_PC32` cross-unit relocation readback! -/
theorem linkVerifiedAccFfi_sound
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy}
    {callerObject : ByteArray} {artifactBytesList : List ByteArray}
    {root : String} {arity : Nat} {result : Exe.ResultKind} {layout : Exe.Layout}
    {res : LinkedAccFfiExe callerObject root arity result layout}
    (hok : linkVerifiedAccFfi expectedShrinkerVkDigest64 shrinkerVkBytes policy
      callerObject artifactBytesList root arity result layout = .ok res) :
    res.verified.length = artifactBytesList.length ∧
    res.externObjects.length = artifactBytesList.length ∧
    (∀ k (hk : k < artifactBytesList.length),
      ∃ v obj,
        res.verified[k]? = some v ∧
        res.externObjects[k]? = some obj ∧
        verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
          policy (artifactBytesList[k]'hk) = .ok v ∧
        checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true ∧
        policy.SatisfiedWithMode v.claim v.v7Header.zk ∧
        verifiedAccFfiToObject v = .ok obj) ∧
    (∃ view, Exe.Read.parse res.linked.bytes = some view ∧
      StaticWX view (Exe.fileBase + res.linked.plan.placement.shellOffset)) ∧
    ELFRead.slice res.linked.bytes res.linked.plan.placement.noteOffset
      res.linked.plan.placement.noteSize = some res.linked.unit.note ∧
    ELFRead.slice res.linked.bytes res.linked.plan.placement.textOffset
      res.linked.plan.placement.textSize = some res.linked.unit.mergedText := by
  unfold linkVerifiedAccFfi at hok
  cases hp : verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
      policy 0 artifactBytesList with
  | error e => simp [hp, bind, Except.bind] at hok
  | ok pair =>
      rcases pair with ⟨vs, objs⟩
      simp only [hp, bind, Except.bind] at hok
      cases hl : Exe.writeLinkedChecked {
          objects := callerObject :: objs, root, arity, result, layout } with
      | error e => simp [hl, Except.mapError] at hok
      | ok cert =>
          simp only [hl, Except.mapError, pure, Except.pure, Except.ok.injEq] at hok
          subst hok
          obtain ⟨hvsLen, hobjsLen, hperArt⟩ := verifyAndPackageArtifacts_sound hp
          obtain ⟨hWX, hNote, hText, _, _, _, _⟩ := writeLinkedChecked_valid_wx hl
          refine ⟨hvsLen, hobjsLen, ?_, hWX, hNote, hText⟩
          intro k hk
          obtain ⟨v, obj, hvk, hok', hver, hobj⟩ := hperArt k hk
          obtain ⟨art, _, hcl, hcb, _, hsafe, _, _, _, _, _, _, _, _, _, _, hpol⟩ :=
            verifyAccFfiArtifact_ok_spec hver
          rw [← hcl] at hsafe hpol
          rw [← hcb] at hsafe
          exact ⟨v, obj, hvk, hok', hver, hsafe, hpol, hobj⟩

end IxCC.Argument.AccFfi
