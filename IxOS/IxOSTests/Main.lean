import IxOS

/-!
# IxOS Axiom Fences, Non-Vacuity & Multi-SIP Execution Suite (`IxOSTests.Main`)

1. **Exact `#print axioms` fences** verifying that every headline theorem in `IxOS.Proof`
   depends solely on Lean's standard axioms (zero `sorry`, zero `native_decide`, zero custom
   axioms).
2. **Concrete end-to-end positive and adversarial tests** exercising the executed
   `MonitorState.step` function:
   - Fail-closed rejection of unadmitted code (`ring0Admitted = false`) + `elfHash` deduplication;
   - Cross-class and cross-SIP slab reuse without a tracing GC (SIP 0 class 4 → free → SIP 1
     class 50 gets the exact same physical slab!);
   - Zero-copy frozen immutable arena (`rc < 0`) sharing across SIPs + adversarial rejection of
     mismatched 256-bit Ixon type addresses and unauthorized senders;
   - Zero-copy unique (`!`) exchange-slab ownership transfer (`sendOwned` → `.inTransit` →
     `recvMsg`) verifying sender immediately loses write access and receiver gains exclusive
     write access;
   - Cooperative M:N round-robin fuel-safepoint scheduling (`dispatch` / `yieldFuel`);
   - Forcible SIP kill reclaiming 100% of private slabs, in-flight channel exchange slabs, and
     frozen-arena references without disturbing peer SIPs.
-/

set_option autoImplicit false

namespace IxOSTests

open IxOS

/-! ## 1. Standard-Axiom Fences -/

/-- info: 'IxOS.step_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.step_preserves_wellFormed

/-- info: 'IxOS.steps_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.steps_preserves_wellFormed

/-- info: 'IxOS.step_conserves_slabs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.step_conserves_slabs

/-- info: 'IxOS.unadmitted_code_refused' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.unadmitted_code_refused

/-- info: 'IxOS.ipc_type_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.ipc_type_soundness

/-- info: 'IxOS.sendOwned_transfers_exclusive_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.sendOwned_transfers_exclusive_write

/-- info: 'IxOS.sendFrozen_preserves_readonly' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.sendFrozen_preserves_readonly

/-- info: 'IxOS.cross_sip_slab_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.cross_sip_slab_reuse

/-- info: 'IxOS.killSip_reclaims_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.killSip_reclaims_all

/-- info: 'IxOS.init_mkUniform_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.init_mkUniform_wellFormed

/-- info: 'IxOS.Format.decodeImage_encodeImage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.decodeImage_encodeImage

/-- info: 'IxOS.Format.patchImageText_preserves_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_preserves_length

/-- info: 'IxOS.Format.patchImageText_only_writes_disp_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.patchImageText_only_writes_disp_slots

/-- info: 'IxOS.Format.admitImage_prod_rejects_devUnsigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_prod_rejects_devUnsigned

/-- info: 'IxOS.Format.admitImage_rejects_wrong_vkHash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_rejects_wrong_vkHash

/-- info: 'IxOS.Format.admitImage_cache_hit_skips_verifier' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_cache_hit_skips_verifier

/-- info: 'IxOS.Format.admitImage_stark_caches_for_reuse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxOS.Format.admitImage_stark_caches_for_reuse

/-! ## 2. Concrete Non-Vacuity Witness -/

/-- Concrete upper-half Ring-0 pool: 4 slabs of 64 KiB starting at `0xFFFF888000000000`. -/
def demoPool : MemPool :=
  MemPool.mkUniform (UInt64.ofNat 0xFFFF888000000000) 65536 4 2

/-- Concrete initial living runtime on 2 worker cores. -/
def demoInit : MonitorState :=
  MonitorState.init 2 demoPool

theorem demoInit_wellFormed : demoInit.WellFormed :=
  init_mkUniform_wellFormed (by decide) (by
    have hb : (UInt64.ofNat 0xFFFF888000000000).toNat = 0xFFFF888000000000 := by decide
    rw [hb]; decide)

/-! ## 3. Multi-SIP Positive & Adversarial Scenario Runner -/

def typePacket : Digest := Digest.ofNats 0xA1 0xB2 0xC3 0xD4
def typeWrong  : Digest := Digest.ofNats 0xFF 0xEE 0xDD 0xCC

def modProducer : CodeModule :=
  { id := 0
    elfHash := Digest.ofNats 1 2 3 4
    envRoot := Digest.ofNats 10 20 30 40
    targetAddr := Digest.ofNats 100 200 300 400
    codeBase := UInt64.ofNat 0xFFFFFFFFC0000000
    textSize := 4096
    ring0Admitted := true
    boundaryTypes := [{ typeAddr := typePacket }] }

def modConsumer : CodeModule :=
  { id := 0
    elfHash := Digest.ofNats 5 6 7 8
    envRoot := Digest.ofNats 10 20 30 40
    targetAddr := Digest.ofNats 500 600 700 800
    codeBase := UInt64.ofNat 0xFFFFFFFFC0010000
    textSize := 4096
    ring0Admitted := true
    boundaryTypes := [{ typeAddr := typePacket }] }

def modUnadmitted : CodeModule :=
  { modProducer with elfHash := Digest.ofNats 9 9 9 9, ring0Admitted := false }

def check (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

def runAll : IO Unit := do
  let mut st := demoInit
  let mut resp : MonitorResp := .ok

  -- 1. Adversarial: unadmitted code must be refused with zero state change.
  (st, resp) := st.step (.admitCode modUnadmitted)
  check "reject unadmitted code module" (resp == .rejected "ring0 admission failed" && st == demoInit)

  -- 2. Admit producer & consumer modules, plus deduplicate repeated elfHash.
  (st, resp) := st.step (.admitCode modProducer)
  check "admit producer module" (resp == .codeAdmitted 0 false)
  (st, resp) := st.step (.admitCode modProducer)
  check "deduplicate identical elfHash" (resp == .codeAdmitted 0 true && st.codeModules.length == 1)
  (st, resp) := st.step (.admitCode modConsumer)
  check "admit consumer module" (resp == .codeAdmitted 1 false)

  -- 3. Adversarial: spawning an unknown codeId must fail.
  (st, resp) := st.step (.spawnSip 99 1000 (UInt64.ofNat 0xFFFF888010000000) 65536)
  check "reject unknown codeId" (resp == .rejected "unknown or unadmitted codeId")

  -- 4. Spawn SIP 0 (producer) and SIP 1 (consumer).
  (st, resp) := st.step (.spawnSip 0 1000 (UInt64.ofNat 0xFFFF888010000000) 65536)
  check "spawn SIP 0" (resp == .sipSpawned 0)
  (st, resp) := st.step (.spawnSip 1 1000 (UInt64.ofNat 0xFFFF888010020000) 65536)
  check "spawn SIP 1" (resp == .sipSpawned 1)

  -- 5. Cooperative M:N round-robin scheduling on 2 cores + fuel yield.
  (st, resp) := st.step (.dispatch 0)
  check "dispatch SIP 0 onto core 0" (resp == .dispatched 0)
  (st, resp) := st.step (.dispatch 1)
  check "dispatch SIP 1 onto core 1" (resp == .dispatched 1)
  (st, resp) := st.step (.dispatch 0)
  check "reject double-dispatch on busy core 0" (resp == .rejected "core busy, out of range, or empty runQueue")
  (st, resp) := st.step (.yieldFuel 0 0)
  check "SIP 0 yields on fuel safepoint" (resp == .ok && st.sched.runQueue == [0])
  (st, resp) := st.step (.dispatch 0)
  check "re-dispatch SIP 0 onto core 0" (resp == .dispatched 0)

  -- 6. Cross-class & cross-SIP defragmentation: SIP 0 allocates slab 0 for class 4 (32B),
  --    releases it when empty, and SIP 1 immediately gets slab 0 for class 50 (4 KiB)!
  (st, resp) := st.step (.allocSlab 0 4)
  check "SIP 0 allocates slab 0 for class 4" (resp == .slabAllocated 0)
  (st, resp) := st.step (.setSlabUsed 0 0 12)
  check "SIP 0 updates usedCells=12" (resp == .ok)
  (st, resp) := st.step (.freeSlab 0 0)
  check "refuse freeing non-empty slab" (resp == .rejected "slab not empty or not owned by sip")
  (st, resp) := st.step (.setSlabUsed 0 0 0)
  check "SIP 0 empties slab 0" (resp == .ok)
  (st, resp) := st.step (.freeSlab 0 0)
  check "SIP 0 releases empty slab 0 back to global pool" (resp == .ok)
  (st, resp) := st.step (.allocSlab 1 50)
  check "SIP 1 reuses exact slab 0 for class 50 (zero stranding)" (resp == .slabAllocated 0)

  -- 7. Open content-addressed typed channel Chan(typePacket) from SIP 0 -> SIP 1.
  (st, resp) := st.step (.openChannel 0 1 typePacket 4)
  check "open typed channel 0 (typePacket)" (resp == .chanOpened 0)

  -- 8. Zero-copy frozen immutable arena (`rc < 0`, `PF_R`) sharing + type safety negative controls.
  (st, resp) := st.step (.allocSlab 0 8)
  check "SIP 0 allocates slab 1 for frozen payload" (resp == .slabAllocated 1)
  (st, resp) := st.step (.freezeSlab 0 1 typePacket)
  check "SIP 0 seals slab 1 into frozen arena 0" (resp == .arenaFrozen 0)
  (st, resp) := st.step (.sendFrozen 0 0 0 64 typeWrong)
  check "reject frozen send with mismatched typeAddr" (resp == .rejected "arena capability or typeAddr mismatch")
  (st, resp) := st.step (.sendFrozen 1 0 0 64 typePacket)
  check "reject frozen send by non-holder SIP 1" (resp == .rejected "arena capability or typeAddr mismatch")
  (st, resp) := st.step (.sendFrozen 0 0 0 64 typePacket)
  check "SIP 0 zero-copy sends frozen arena 0 over channel 0" (resp == .ok)
  -- SIP 0 drops its own handle BEFORE SIP 1 receives; channel ref keeps arena 0 alive!
  (st, resp) := st.step (.dropArena 0 0)
  check "SIP 0 drops arena 0 while in-channel ref keeps it alive" (resp == .ok && (st.mem.findArena? 0).isSome)
  (st, resp) := st.step (.recvMsg 1 0 8)
  check "SIP 1 receives zero-copy frozen pointer" (resp == .msgReceived (.frozen 0 64 typePacket))
  -- Now SIP 1 drops the final handle -> slab 1 automatically returns to `.free`!
  (st, resp) := st.step (.dropArena 1 0)
  check "final drop reclaims frozen arena 0 and frees slab 1"
    (resp == .ok && (st.mem.findArena? 0).isNone &&
      (st.mem.findSlab? 1).map (·.owner) == some .free)

  -- 9. Zero-copy unique (`!`) exchange-slab ownership transfer.
  (st, resp) := st.step (.allocSlab 0 12)
  check "SIP 0 allocates slab 1 for unique transfer" (resp == .slabAllocated 1)
  (st, resp) := st.step (.sendOwned 0 0 1 0 typeWrong)
  check "reject owned send with wrong typeAddr"
    (resp == .rejected "channel closed, full, wrong sender, or typeAddr mismatch")
  (st, resp) := st.step (.sendOwned 0 0 1 0 typePacket)
  check "SIP 0 detaches slab 1 into channel 0 (.inTransit 0)"
    (resp == .ok && (st.mem.findSlab? 1).map (·.owner) == some (.inTransit 0))
  (st, resp) := st.step (.freeSlab 0 1)
  check "sender immediately cannot free in-transit slab 1"
    (resp == .rejected "slab not empty or not owned by sip")
  (st, resp) := st.step (.recvMsg 1 0 12)
  check "SIP 1 attaches slab 1 exclusively with zero copy"
    (resp == .msgReceived (.owned 1 0 typePacket) &&
      (st.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 12))

  -- 10. Crash/kill isolation & complete reclamation (including in-transit slabs!).
  (st, resp) := st.step (.allocSlab 0 6)
  check "SIP 0 allocates slab 2" (resp == .slabAllocated 2)
  (st, resp) := st.step (.sendOwned 0 0 2 0 typePacket)
  check "SIP 0 puts slab 2 in transit on channel 0" (resp == .ok)
  (st, resp) := st.step (.killSip 0 .fuelPolicy)
  check "kill SIP 0 reclaims slab 2 (in-transit) and keeps SIP 1's slabs 0 & 1 intact"
    (resp == .ok &&
      (st.mem.findSlab? 2).map (·.owner) == some .free &&
      (st.mem.findSlab? 0).map (·.owner) == some (.sipPrivate 1 50) &&
      (st.mem.findSlab? 1).map (·.owner) == some (.sipPrivate 1 12))
  (st, resp) := st.step (.exitSip 1 0)
  check "exit SIP 1 returns all 4 slabs to global .free pool (0 leaks)"
    (resp == .ok && st.mem.freeSlabCount == 4 && st.mem.slabs.length == 4 && st.mem.arenas.isEmpty)

  -- 11. `.ixsip` binary codec roundtrip, load-time `rel32` patching, and content-addressed cache.
  let vkPinned : Digest := Digest.ofNats 0x51 0x52 0x53 0x54
  let vkWrong  : Digest := Digest.ofNats 0x99 0x98 0x97 0x96
  let imgCodeHash : Digest := Digest.ofNats 0x71 0x72 0x73 0x74
  -- Synthetic `.text`: `nop` (0x90), `call rel32` placeholder at off 1, `nop`, `call rel32` at off 7, `ret` (0xC3)
  let sampleText : List UInt8 :=
    [0x90, 0xE8, 0, 0, 0, 0, 0x90, 0xE8, 0, 0, 0, 0, 0xC3]
  let sampleImg : Format.IxSipImage :=
    { version := Format.currentVersion
      isa := .x86_64_base
      policy := .plainRc
      entryOffset := 0
      minStackBytes := 4096
      envRoot := Digest.ofNats 10 20 30 40
      targetAddr := Digest.ofNats 50 60 70 80
      text := sampleText
      rodata := [0xDE, 0xAD, 0xBE, 0xEF]
      relocs :=
        [ { textOffset := 1, stub := .slabAlloc }
        , { textOffset := 7, stub := .ipcSend } ]
      boundaryTypes := [{ typeAddr := typePacket, firstOrder := true, abiVersion := 1 }]
      proof := .starkProof [1, 2, 3] vkPinned [9, 8, 7, 6] }
  let encoded := Format.encodeImage sampleImg
  check ".ixsip encode/decode exact roundtrip" (Format.decodeImage encoded == some sampleImg)
  check ".ixsip rejects trailing bytes" (Format.decodeImage (encoded ++ [0]) == none)
  check ".ixsip rejects corrupted magic" (Format.decodeImage (0x00 :: encoded.tail) == none)
  check ".ixsip structural validation succeeds" (Format.validateImage sampleImg == true)

  -- Load-time `call rel32` patching into a 2 GiB code window (stubs BEFORE loadBase -> negative rel32!)
  let windowBase : UInt64 := UInt64.ofNat 0xFFFFFFFFC0000000
  let loadBase : UInt64 := windowBase + UInt64.ofNat 0x1000
  let stubTable : Format.StubId → UInt64 := fun s =>
    windowBase + UInt64.ofNat (16 * s.toUInt8.toNat)
  let patched? := Format.patchImageText loadBase stubTable sampleImg
  check ".ixsip load-time rel32 patch succeeds inside 2 GiB window" patched?.isSome
  match patched? with
  | none => throw <| IO.userError "unreachable"
  | some patched =>
    check ".ixsip patch preserves length and non-disp bytes (nop, 0xE8, ret)"
      (patched.length == sampleText.length &&
       patched[0]? == some 0x90 && patched[1]? == some 0xE8 &&
       patched[6]? == some 0x90 && patched[7]? == some 0xE8 &&
       patched[12]? == some 0xC3)
    -- Off 1 (`slabAlloc` = stub 1 -> windowBase + 16), nextRip = windowBase + 0x1006 -> delta = -0xFF6 = 0xFFFFF00A
    check ".ixsip patch writes exact negative two's-complement rel32 for slabAlloc"
      (patched[2]? == some 0x0A && patched[3]? == some 0xF0 &&
       patched[4]? == some 0xFF && patched[5]? == some 0xFF)
  -- Adversarial: stub > 2 GiB away must fail closed
  let farStubTable : Format.StubId → UInt64 := fun _ => UInt64.ofNat 0x1000
  check ".ixsip patch rejects out-of-range (>2 GiB) stub displacement"
    (Format.patchImageText loadBase farStubTable sampleImg == none)
  -- Adversarial: non-zero pre-relocation displacement must fail validation
  let dirtyImg := { sampleImg with text := sampleText.set 2 0x01 }
  check ".ixsip rejects non-zero pre-relocation displacement bytes"
    (Format.validateImage dirtyImg == false)

  -- Content-addressed admission cache + fail-closed prod vs dev policy
  let prodPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := false, pinnedVkHash := vkPinned, hostIsa := .x86_64_avx2 }
  let devPol : Format.AdmissionPolicy :=
    { allowDevUnsigned := true, pinnedVkHash := vkPinned, hostIsa := .x86_64_avx2 }
  let acceptStark : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun h _ vk _ => h == imgCodeHash && vk == vkPinned }
  let rejectAll : Format.AdmissionVerifiers :=
    { verifyRecheck := fun _ _ _ => false
      verifyStark := fun _ _ _ _ => false }
  let devImg := { sampleImg with proof := .devUnsigned }
  let wrongVkImg := { sampleImg with proof := .starkProof [1, 2, 3] vkWrong [9, 8, 7, 6] }
  let cache0 := Format.AdmissionCache.empty

  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase devImg with
  | .rejected _ => check "prod policy rejects .devUnsigned .ixsip" true
  | _ => check "prod policy rejects .devUnsigned .ixsip" false
  match Format.admitImage devPol rejectAll cache0 imgCodeHash loadBase devImg with
  | .admittedVerified _ cacheDev =>
    check "dev policy accepts .devUnsigned without polluting verified cache"
      (cacheDev == cache0)
  | _ => check "dev policy accepts .devUnsigned without polluting verified cache" false
  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase wrongVkImg with
  | .rejected _ => check "prod policy rejects mismatched STARK vkHash" true
  | _ => check "prod policy rejects mismatched STARK vkHash" false
  match Format.admitImage prodPol acceptStark cache0 imgCodeHash loadBase sampleImg with
  | .admittedVerified mod1 cache1 =>
    check "first STARK admission succeeds and populates cache"
      (mod1.ring0Admitted && mod1.elfHash == imgCodeHash)
    -- Second admission with REJECT-ALL verifiers hits cache without re-checking STARK!
    match Format.admitImage prodPol rejectAll cache1 imgCodeHash (loadBase + 0x2000) sampleImg with
    | .admittedFromCache mod2 _ =>
      check "repeat admission hits cache and skips STARK verifier"
        (mod2.elfHash == imgCodeHash && mod2.codeBase == loadBase + 0x2000)
    | _ => check "repeat admission hits cache and skips STARK verifier" false
  | _ => check "first STARK admission succeeds and populates cache" false

  IO.println "ALL IXOS LIVING-RUNTIME TESTS PASSED!"

end IxOSTests

def main : IO Unit := IxOSTests.runAll
