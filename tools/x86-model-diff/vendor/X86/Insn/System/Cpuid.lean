-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Msr.MsrSwitch
public import X86.Msr.XsaveOffsets

/-! What CPUID returns in the current state. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The leaves that ignore ECX, which are read at subleaf 0. SDM 1 21.3, APM 3 Appendix E. -/
def wholeLeaves : List Nat :=
  [0, 1, 2, 3, 5, 6, 9, 0xA, 0x15, 0x16, 0x19, 0x1C] ++
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 0xA, 0x19, 0x1A, 0x1B, 0x1C, 0x1E, 0x1F, 0x21, 0x22, 0x23, 0x25].map
      fun i => 0x80000000 + i

def subleafFor (leaf ecx : Nat) : Nat := if wholeLeaves.contains leaf then 0 else ecx

/-- Three feature bits and the sizes of save areas follow the current state. -/
def cpuidDynamic (c : CpuModel) (r : Regs) (leaf subleaf : Nat) : CpuidResult :=
  let x := c.cpuid leaf subleaf
  if leaf == Feature.osxsave.leaf then
    { x with ecx := x.ecx.setBit Feature.osxsave.bit r.cr4.osxsave }
  else if leaf == Feature.ospke.leaf && subleaf == Feature.ospke.subleaf then
    { x with ecx := x.ecx.setBit Feature.ospke.bit r.cr4.pke }
  else if leaf == Feature.aesKeyLocker.leaf && !r.cr4.kl then x.without .aesKeyLocker
  else if leaf == saveLeaf && subleaf == 0 && c.has .xsave then
    { x with ebx := Bits.ofNat 32 (XsaveFormat.standard.extent c r.xcr0.toBits) }
  else if leaf == saveLeaf && subleaf == 1 && (c.reports .xsavec || c.reports .xsaves) then
    let enabled := r.xcr0.toBits ||| r.xss
    { x with ebx := Bits.ofNat 32 ((XsaveFormat.compacted enabled).extent c enabled) }
  else x

def hiddenIn (leaf subleaf : Nat) (x : MsrSwitch × List Feature) : Sem (List Feature) := do
  let here := x.2.filter fun f => f.leaf == leaf && f.subleaf == subleaf
  let hides ← if here.any (← cpu).reports then x.1.applies else pure false
  pure (if hides then here else [])

/-- A hypervisor may report SYSCALL in any mode. -/
def hiddenByMode (leaf : Nat) : Sem (List Feature) := do
  let c ← cpu
  let hides :=
    leaf == Feature.syscall.leaf && c.hasQuirk .syscallBitNeeds64 && !(← regs).in64BitMode
  if !hides then pure [] else if c.has .hypervisor then anyOf [] [[.syscall]] else pure [.syscall]

def shownLeaf (leaf ecx : Nat) : Sem CpuidResult := do
  let subleaf := subleafFor leaf ecx
  let hidden := (← hiddenByMode leaf) :: (← Sem.mapM (hiddenIn leaf subleaf) MsrSwitch.hidden)
  pure (hidden.flatten.foldl CpuidResult.without (cpuidDynamic (← cpu) (← regs) leaf subleaf))

/-- The answer may depend on the last basic leaf, `top`. SDM 1 21.1.3. -/
def missingLeaf (leaf ecx top : Nat) (removed : Bool) : Sem CpuidResult := do
  let c ← cpu
  let last ← shownLeaf top ecx
  let native := !removed && !c.has .hypervisor
  let part := fun (k : Nat) (x : Bits 32) => do
    return ((← undefinedResult .leafBeyond 32) [native.toNat, x.toNat, leaf, ecx, k, top])
  pure ⟨← part 0 last.eax, ← part 1 last.ebx, ← part 2 last.ecx, ← part 3 last.edx⟩

/-- MSR switches can end the basic leaves at 2, remove leaf 5 with MONITOR, and hide features. -/
def cpuidLeaf (leaf ecx : Nat) : Sem CpuidResult := do
  let c ← cpu
  let extended := c.lastLeaf 0 <ᵇ leaf && leaf ≤ᵇ c.lastLeaf leaf
  let limited ← if extended then pure false else MsrSwitch.fewLeaves.applies
  let last := if limited then 2 else c.lastLeaf leaf
  let absent ← if leaf == 5 then MsrSwitch.noMonitor.applies else pure false
  if absent || last <ᵇ leaf then
    missingLeaf leaf ecx (if limited then 2 else c.lastLeaf 0) absent
  else if leaf == 0 then pure { c.vendorLeaf with eax := Bits.ofNat 32 last }
  else shownLeaf leaf ecx

end X86.Insn
