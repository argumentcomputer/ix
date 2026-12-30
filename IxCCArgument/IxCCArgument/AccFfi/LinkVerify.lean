import IxCCArgument.AccFfi.Verify
import IxCCArgument.AccFfi.SafeStepsBridge
import IxCC.X86.ELF
import IxCC.X86.Exe.Write
import IxCC.X86.Proof.ELFLinkSound

/-!
# Fail-Closed Verify-and-Link Pipeline (`IxCCArgument.AccFfi.LinkVerify`)

Bridges verified `.ixffi` Argument-Carrying FFI bundles directly into `IxCC.X86.ELFLink`
and `IxCC.X86.Exe.writeLinkedChecked`:

1. **`padCodeBytesWithTrap` & `verifiedAccFfiToObject` (`P2-2`)**: appends `1..16` bytes of
   `0xCC` (`int3` trap) padding to every external machine-code blob (guaranteeing non-zero
   `0xCC` trap separation even on 16-byte-aligned blobs!) and packages it into a
   zero-relocation relocatable ELF64 `.o` exporting `v.claim.symbolName` at offset `0`
   with `B2M16` provenance committed to `v.claim.digest64`;
2. **`isReservedLinkSymbol` (`P2-3`)**: refuses fail-closed if ANY external `.ixffi` artifact
   attempts to define or shadow `root`, `cx_init`, `_start`, `main`, `ixos_slab_alloc`,
   `ixos_yield`, or any `ixcc_rt_*` runtime intrinsic;
3. **`linkVerifiedAccFfi`**: fail-closed end-to-end linker that verifies EVERY `.ixffi`
   artifact via `verifyAccFfiArtifact`, rejects reserved symbol shadowing, packages each
   verified kernel via `verifiedAccFfiToObject`, links `[callerObject] ++ externObjects` via
   `IxCC.X86.Exe.writeLinkedChecked`, and verifies that every external symbol resolves in
   `linked.unit.symbols` with verbatim `v.codeBytes` slice in `linked.unit.mergedText`;
4. **`linkVerifiedAccFfi_sound`**: proves that whenever `linkVerifiedAccFfi` succeeds,
   EVERY external artifact passed full `verifyAccFfiArtifact_ok_spec`, exports non-reserved
   `v.claim.symbolName ↦ targetOff` with verbatim `ELFRead.slice mergedText targetOff
   v.codeBytes.size = some v.codeBytes` (feeding directly into `linked_extern_elf_sound`!),
   AND the resulting ELF64 satisfies `ELFLinkSound.StaticWX`!
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open IxCC.X86
open IxCC.X86.Proof.ELFLinkSound

/-- Errors reported by the fail-closed `AccFfi` verify-and-link pipeline. -/
inductive LinkVerifyError where
  | verify (index : Nat) (err : AccFfiError)
  | reservedSymbolShadow (index : Nat) (symbol : String)
  | elfEmit (index : Nat) (err : ELF.Error)
  | exeLink (err : Exe.Error)
  | linkedSliceMismatch (symbol : String)
  deriving BEq, Repr, Inhabited

def LinkVerifyError.render : LinkVerifyError → String
  | .verify idx e => s!"acc-ffi link: artifact #{idx} failed verification: {e.render}"
  | .reservedSymbolShadow idx sym =>
      s!"acc-ffi link: artifact #{idx} attempts to shadow reserved entry/runtime symbol `{sym}`"
  | .elfEmit idx e => s!"acc-ffi link: artifact #{idx} failed ELF .o emit: {reprStr e}"
  | .exeLink e => s!"acc-ffi link: static W^X ELF64 link failed: {e.render}"
  | .linkedSliceMismatch sym =>
      s!"acc-ffi link: linked mergedText slice/lookup check failed for `{sym}`"

/-- Reserved entry and runtime intrinsic symbols that an external `.ixffi` artifact must
NEVER define or shadow (`P2-3`). -/
def isReservedLinkSymbol (root sym : String) : Bool :=
  sym == root ||
  sym == Exe.initSymbol ||
  sym == "_start" ||
  sym == "main" ||
  sym == "ixos_slab_alloc" ||
  sym == "ixos_yield" ||
  sym.startsWith "ixcc_rt_"

/-- Append `1..16` bytes of `0xCC` (`int3` trap) padding to `codeBytes` so the emitted `.text`
unit is 16-byte aligned and ALWAYS terminates with at least one `0xCC` trap byte — even when
`codeBytes.size % 16 == 0` (`P2-2`)! -/
def padCodeBytesWithTrap (codeBytes : ByteArray) : ByteArray :=
  let rem := codeBytes.size % 16
  let pad := if rem == 0 then 16 else 16 - rem
  codeBytes ++ ByteArray.mk (Array.replicate pad 0xCC)

theorem padCodeBytesWithTrap_size_gt (codeBytes : ByteArray) :
    codeBytes.size < (padCodeBytesWithTrap codeBytes).size ∧
    (padCodeBytesWithTrap codeBytes).size % 16 = 0 := by
  unfold padCodeBytesWithTrap
  dsimp only
  rw [ByteArray.size_append]
  simp only [ByteArray.size, Array.size_replicate]
  by_cases hrem : codeBytes.data.size % 16 = 0
  · simp only [hrem, beq_self_eq_true, ↓reduceIte]; omega
  · have hne : (codeBytes.data.size % 16 == 0) = false := beq_false_of_ne hrem
    simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega

/-- Package a verified external machine-code blob (`VerifiedAccFfi`) into a zero-relocation
relocatable ELF64 `.o` exporting `v.claim.symbolName` at offset `0` with non-zero `0xCC`
trap tail padding and `B2M16` provenance bound to `v.claim.digest64`. -/
def verifiedAccFfiToObject (v : VerifiedAccFfi) : Except ELF.Error ByteArray :=
  ELF.write {
    encoded := { text := padCodeBytesWithTrap v.codeBytes, blockOffsets := #[0], relocations := #[] }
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

/-- Verify a list of raw `.ixffi` artifact buffers, reject reserved symbol shadowing, and emit
their relocatable `.o` objects, failing closed at the first invalid artifact. -/
def verifyAndPackageArtifacts
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (root : String) :
    Nat → List ByteArray → Except LinkVerifyError (List VerifiedAccFfi × List ByteArray)
  | _, [] => .ok ([], [])
  | idx, artBytes :: rest => do
      let v ← (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
        policy artBytes).mapError (LinkVerifyError.verify idx)
      if isReservedLinkSymbol root v.claim.symbolName then
        throw (.reservedSymbolShadow idx v.claim.symbolName)
      let obj ← (verifiedAccFfiToObject v).mapError (LinkVerifyError.elfEmit idx)
      let (vs, objs) ← verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
        policy root (idx + 1) rest
      pure (v :: vs, obj :: objs)

theorem verifyAndPackageArtifacts_sound
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {root : String} :
    ∀ {idx : Nat} {artifacts : List ByteArray}
      {vs : List VerifiedAccFfi} {objs : List ByteArray},
      verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
        policy root idx artifacts = .ok (vs, objs) →
      vs.length = artifacts.length ∧
      objs.length = artifacts.length ∧
      ∀ k (hk : k < artifacts.length),
        ∃ v obj,
          vs[k]? = some v ∧
          objs[k]? = some obj ∧
          verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
            policy (artifacts[k]'hk) = .ok v ∧
          isReservedLinkSymbol root v.claim.symbolName = false ∧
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
          cases hres : isReservedLinkSymbol root v.claim.symbolName with
          | true => simp [hres, throw, throwThe, MonadExceptOf.throw] at h
          | false =>
              simp only [hres, Bool.false_eq_true, ↓reduceIte] at h
              cases ho : verifiedAccFfiToObject v with
              | error e => simp [ho] at h
              | ok obj =>
                  simp only [ho] at h
                  cases hrest : verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
                      policy root (idx + 1) rest with
                  | error e => simp [hrest] at h
                  | ok pair =>
                      rcases pair with ⟨vs', objs'⟩
                      simp only [hrest, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      obtain ⟨hvsLen, hobjsLen, hrestSpec⟩ := verifyAndPackageArtifacts_sound hrest
                      refine ⟨by simp [hvsLen], by simp [hobjsLen], ?_⟩
                      intro k hk
                      cases k with
                      | zero => exact ⟨v, obj, rfl, rfl, hv, hres, ho⟩
                      | succ k' =>
                          exact hrestSpec k' (by simpa using hk)

/-- Post-link check verifying every verified external artifact's symbol resolves in
`unit.symbols` and its exact `v.codeBytes` sits verbatim in `unit.mergedText` with `< 2^64`
bounds, providing the exact hypotheses needed by `linked_extern_elf_sound`. -/
def checkLinkedExternSlices (unit : ELFLink.LinkedUnit) : List VerifiedAccFfi → Except LinkVerifyError Unit
  | [] => .ok ()
  | v :: rest => do
      match unit.symbols.lookup v.claim.symbolName with
      | none => throw (.linkedSliceMismatch v.claim.symbolName)
      | some targetOff =>
          if ELFRead.slice unit.mergedText targetOff v.codeBytes.size ≠ some v.codeBytes ∨
              ¬(targetOff + v.codeBytes.size < 2 ^ 64) then
            throw (.linkedSliceMismatch v.claim.symbolName)
          checkLinkedExternSlices unit rest

theorem checkLinkedExternSlices_sound {unit : ELFLink.LinkedUnit} :
    ∀ {vs : List VerifiedAccFfi},
      checkLinkedExternSlices unit vs = .ok () →
      ∀ v ∈ vs, ∃ targetOff,
        unit.symbols.lookup v.claim.symbolName = some targetOff ∧
        ELFRead.slice unit.mergedText targetOff v.codeBytes.size = some v.codeBytes ∧
        targetOff + v.codeBytes.size < 2 ^ 64
  | [], _, _, hmem => nomatch hmem
  | v0 :: rest, h, v, hmem => by
      unfold checkLinkedExternSlices at h
      cases hlu : unit.symbols.lookup v0.claim.symbolName with
      | none => simp [hlu, throw, throwThe, MonadExceptOf.throw] at h
      | some targetOff =>
          simp only [hlu] at h
          split at h
          · cases h
          · rename_i hnot
            simp only [not_or, not_not] at hnot
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact ⟨targetOff, hlu, hnot.1, hnot.2⟩
            · exact checkLinkedExternSlices_sound h v hrest

/-- **Fail-closed end-to-end `AccFfi` verify-and-link driver (`linkVerifiedAccFfi`)**:
1. Verifies EVERY `.ixffi` bundle via `verifyAccFfiArtifact` under pinned
   `(expectedShrinkerVkDigest64, shrinkerVkBytes, policy)`;
2. Rejects any external artifact shadowing `root` or reserved runtime intrinsics;
3. Packages each verified external kernel blob into a zero-relocation 16B `0xCC`-padded
   ELF64 `.o` with `B2M16` provenance;
4. Links `callerObject :: externObjects` via `IxCC.X86.Exe.writeLinkedChecked` into
   a certified static W^X zero-`PT_INTERP` / zero-`PT_DYNAMIC` x86-64 `ET_EXEC` ELF64;
5. Verifies exact symbol lookup & verbatim `mergedText` slice for every external kernel! -/
def linkVerifiedAccFfi
    (expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (callerObject : ByteArray)
    (artifactBytesList : List ByteArray)
    (root : String) (arity : Nat) (result : Exe.ResultKind)
    (layout : Exe.Layout := {}) :
    Except LinkVerifyError (LinkedAccFfiExe callerObject root arity result layout) := do
  let (verified, externObjects) ←
    verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes policy root 0 artifactBytesList
  let linkedInput : Exe.LinkedInput := {
    objects := callerObject :: externObjects
    root, arity, result, layout
  }
  let linked ← (Exe.writeLinkedChecked linkedInput).mapError LinkVerifyError.exeLink
  checkLinkedExternSlices linked.unit verified
  pure { verified, externObjects, linked }

/-- **End-to-end Soundness of `linkVerifiedAccFfi`**:
whenever `linkVerifiedAccFfi` succeeds producing `res`:
1. Every input `.ixffi` artifact passed full `verifyAccFfiArtifact`, does not shadow `root`
   or any runtime intrinsic, and resolves to `targetOff` in `res.linked.unit.symbols` with
   verbatim `ELFRead.slice res.linked.unit.mergedText targetOff v.codeBytes.size = some v.codeBytes`
   and `targetOff + v.codeBytes.size < 2^64` (feeding directly into `linked_extern_elf_sound`!);
2. The emitted executable `res.linked.bytes` parses independently via `Exe.Read.parse` as a
   strict static W^X x86-64 `ET_EXEC` ELF64 (`StaticWX`) carrying verbatim `B2M16`
   provenance note and linked `.text`! -/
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
      ∃ v obj targetOff,
        res.verified[k]? = some v ∧
        res.externObjects[k]? = some obj ∧
        verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
          policy (artifactBytesList[k]'hk) = .ok v ∧
        isReservedLinkSymbol root v.claim.symbolName = false ∧
        checkCodeSafe v.claim.abi v.claim.retOffset v.codeBytes = true ∧
        policy.SatisfiedWithMode v.claim v.v7Header.zk ∧
        verifiedAccFfiToObject v = .ok obj ∧
        res.linked.unit.symbols.lookup v.claim.symbolName = some targetOff ∧
        ELFRead.slice res.linked.unit.mergedText targetOff v.codeBytes.size = some v.codeBytes ∧
        targetOff + v.codeBytes.size < 2 ^ 64) ∧
    (∃ view, Exe.Read.parse res.linked.bytes = some view ∧
      StaticWX view (Exe.fileBase + res.linked.plan.placement.shellOffset)) ∧
    ELFRead.slice res.linked.bytes res.linked.plan.placement.noteOffset
      res.linked.plan.placement.noteSize = some res.linked.unit.note ∧
    ELFRead.slice res.linked.bytes res.linked.plan.placement.textOffset
      res.linked.plan.placement.textSize = some res.linked.unit.mergedText := by
  unfold linkVerifiedAccFfi at hok
  cases hp : verifyAndPackageArtifacts expectedShrinkerVkDigest64 shrinkerVkBytes
      policy root 0 artifactBytesList with
  | error e => simp [hp, bind, Except.bind] at hok
  | ok pair =>
      rcases pair with ⟨vs, objs⟩
      simp only [hp, bind, Except.bind] at hok
      cases hl : Exe.writeLinkedChecked {
          objects := callerObject :: objs, root, arity, result, layout } with
      | error e => simp [hl, Except.mapError] at hok
      | ok cert =>
          simp only [hl, Except.mapError] at hok
          cases hsl : checkLinkedExternSlices cert.unit vs with
          | error e => simp [hsl] at hok
          | ok u =>
              cases u
              simp only [hsl, pure, Except.pure, Except.ok.injEq] at hok
              subst hok
              obtain ⟨hvsLen, hobjsLen, hperArt⟩ := verifyAndPackageArtifacts_sound hp
              have hSlices := checkLinkedExternSlices_sound hsl
              obtain ⟨hWX, hNote, hText, _, _, _, _⟩ := writeLinkedChecked_valid_wx hl
              refine ⟨hvsLen, hobjsLen, ?_, hWX, hNote, hText⟩
              intro k hk
              obtain ⟨v, obj, hvk, hok', hver, hnonRes, hobj⟩ := hperArt k hk
              obtain ⟨art, _, hcl, hcb, _, hsafe, _, _, _, _, _, _, _, _, _, _, hpol⟩ :=
                verifyAccFfiArtifact_ok_spec hver
              rw [← hcl] at hsafe hpol
              rw [← hcb] at hsafe
              have hvMem : v ∈ vs := List.mem_of_getElem? hvk
              obtain ⟨targetOff, hlu, hslice, hbound⟩ := hSlices v hvMem
              exact ⟨v, obj, targetOff, hvk, hok', hver, hnonRes, hsafe, hpol, hobj, hlu, hslice, hbound⟩

/-- Fail-closed: `linkVerifiedAccFfi` rejects any artifact list containing a verified external
artifact whose `symbolName` shadows `root`, `cx_init`, or any runtime intrinsic (`P2-3`)! -/
theorem linkVerifiedAccFfi_rejects_reserved_symbol
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy}
    {callerObject : ByteArray} {artifactBytesList : List ByteArray}
    {root : String} {arity : Nat} {result : Exe.ResultKind} {layout : Exe.Layout}
    {k : Nat} (hk : k < artifactBytesList.length) {v : VerifiedAccFfi}
    (hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy (artifactBytesList[k]'hk) = .ok v)
    (hres : isReservedLinkSymbol root v.claim.symbolName = true) :
    (linkVerifiedAccFfi expectedShrinkerVkDigest64 shrinkerVkBytes policy
      callerObject artifactBytesList root arity result layout).isOk = false := by
  cases hlink : linkVerifiedAccFfi expectedShrinkerVkDigest64 shrinkerVkBytes policy
      callerObject artifactBytesList root arity result layout with
  | error _ => rfl
  | ok res =>
      obtain ⟨_, _, hall, _, _, _⟩ := linkVerifiedAccFfi_sound hlink
      obtain ⟨v', _, _, _, _, hver', hnonRes, _⟩ := hall k hk
      rw [hver] at hver'; cases hver'
      rw [hres] at hnonRes
      cases hnonRes

end IxCC.Argument.AccFfi
