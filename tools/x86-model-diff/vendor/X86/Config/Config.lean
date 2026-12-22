-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Address
public import X86.Config.Feature
public import X86.Config.Profile
public import X86.Config.Vmx

/-! What is fixed when the machine starts. Theorems quantify over it. A logical processor is one
hardware thread; several may share a physical core, and several cores a socket. Behaviours a theorem
may assume away are in `profile`; rules that follow the vendor are `Quirk`s.
`Chip/Claim` says which configurations describe real systems. -/

@[expose] public section
namespace X86

inductive Vendor
  | intel
  | amd
  deriving DecidableEq

/-- The first four letters of the vendor's name, as CPUID reports them. -/
def Vendor.signature : Vendor → Bits 32
  | .intel => 0x756E6547#32
  | .amd => 0x68747541#32

/-- The other eight letters of the vendor's name. -/
def Vendor.signatureEnd : Vendor → Bits 64
  | .intel => 0x6C65746E49656E69#64
  | .amd => 0x444D416369746E65#64

/-- What is fixed about one logical processor. -/
structure CpuModel where
  vendor : Vendor
  /-- What CPUID reports to 64-bit code when none of the switches in `Msr/MsrSwitch` applies.
  Absent leaves are zero. -/
  cpuid : (leaf subleaf : Nat) → CpuidResult
  /-- The processor's value for a `ChipResult`, given the operands and control bits. Where the
  manual gives a bound, an answer outside it is replaced by the exact result. -/
  result : ChipResult → (width : Nat) → (inputs : List Nat) → Bits width
  /-- Numbers that name no model-specific register here, whatever the platform stores. -/
  lacksMsr : Bits 32 → Bool
  /-- The features that work. CPUID may list fewer, as when a hypervisor hides some. -/
  features : Feature → Bool
  vmx : VmxSupport

def CpuModel.reports (c : CpuModel) (f : Feature) : Bool :=
  ((c.cpuid f.leaf f.subleaf).get f.reg).bit f.bit

def CpuModel.has (c : CpuModel) (f : Feature) : Bool := c.features f

/-- The processor with just the features it reports. Switches for the others may be refused. -/
def CpuModel.asReported (c : CpuModel) : CpuModel := { c with features := c.reports }

def CpuModel.vendorLeaf (c : CpuModel) : CpuidResult := c.cpuid 0 0
def CpuModel.modelLeaf (c : CpuModel) : CpuidResult := c.cpuid 1 0
def CpuModel.topologyLeaf (c : CpuModel) : CpuidResult := c.cpuid 0xB 0
def CpuModel.addressLeaf (c : CpuModel) : CpuidResult := c.cpuid 0x80000008 0

/-- The last leaf in the range of `leaf`. Leaves 0, 40000000H and 80000000H give the last basic,
hypervisor and extended leaf. SDM 1 21.1.3, APM 3 CPUID. -/
def CpuModel.lastLeaf (c : CpuModel) (leaf : Nat) : Nat :=
  (c.cpuid (leaf / 2 ^ 30 * 2 ^ 30) 0).eax.toNat

/-- Zero without AVX10. New instructions start at version 2, which may be hidden. SDM 1 16.2. -/
def CpuModel.avx10Version (c : CpuModel) : Nat :=
  if c.has .avx10 then max ((c.cpuid 0x24 0).ebx.field 0 8) (if c.has .avx10v2 then 2 else 0) else 0

/-- AVX10 after version 2, whose encodings are not known. -/
def CpuModel.hasLaterAvx10 (c : CpuModel) : Bool := 2 <ᵇ c.avx10Version

/-- The address other processors send interrupts to. If the topology leaf counts no processors,
leaf 1 gives it in 8 bits. SDM 3A 13.12.8, APM 3 E.3.2. -/
def CpuModel.apicId (c : CpuModel) : Bits 32 :=
  if c.topologyLeaf.ebx.field 0 16 == 0 then c.modelLeaf.ebx >>> 24 else c.topologyLeaf.edx

/-- The width of physical addresses. If none is reported, 36 with PAE or else 32. SDM 3A 5.1.4. -/
def CpuModel.physBits (c : CpuModel) : Nat :=
  let reported := c.addressLeaf.eax.field 0 8
  max 32 (if reported == 0 && c.has .pae then 36 else reported)

/-- The address bits that AMD's memory encryption leaves alone. APM 2 7.10.1. -/
def CpuModel.plainBits (c : CpuModel) : Nat := c.physBits - (c.cpuid 0x8000001F 0).ebx.field 6 6

def CpuModel.encryptionBit (c : CpuModel) : Nat := (c.cpuid 0x8000001F 0).ebx.field 0 6

/-- The width of linear addresses in the widest paging mode, active or not. -/
def CpuModel.linearBits (c : CpuModel) : Nat := if c.has .la57 then 57 else 48

/-- Repeat the top bit of the widest linear address. -/
def CpuModel.signExtend (c : CpuModel) (la : Bits 64) : Bits 64 :=
  Bits.sext 64 (la.slice 0 c.linearBits)

/-- The address fits the widest paging mode. SDM 3A 4.5, APM 2 1.1.3. -/
def CpuModel.canonical (c : CpuModel) (la : Bits 64) : Bool := canonicalAt c.linearBits la

/-- The core of each of `n` logical processors, and the socket of each core, numbered
system-wide. It decides who shares a register, whatever CPUID tells a virtual machine. -/
structure Topology (n : Nat) where
  core : Fin n → Nat
  socket : (core : Nat) → Nat

/-- Which processors share a model-specific register. -/
inductive MsrScope
  | processor
  | core
  | socket

structure Config (n : Nat) where
  cpu : Fin n → CpuModel
  topology : Topology n
  /-- Which registers outside `Regs` the platform holds, and who shares each. One not held has no
  fixed value. -/
  msrScope : Bits 32 → Option MsrScope
  /-- The page numbers of ordinary cached memory, which keeps what is stored. That excludes holes,
  ROM, the APIC's page, ranges kept for enclaves, trust domains or system management mode,
  addresses whose key ID is not zero, and memory written through them. Pages that software maps
  with another type at any time may be left out, for the whole run. -/
  ramPage : Nat → Bool
  /-- In a valid configuration it admits whatever any processor may do. -/
  profile : Profile

def Config.isRam {n : Nat} (cfg : Config n) (a : PAddr) : Bool := cfg.ramPage (a / pageBytes)

end X86
