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

  IO.println "ALL IXOS LIVING-RUNTIME TESTS PASSED!"

end IxOSTests

def main : IO Unit := IxOSTests.runAll
