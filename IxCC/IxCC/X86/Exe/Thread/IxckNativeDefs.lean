/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxCC.X86.ELF
import IxCC.X86.Exe.Thread.IxckShellDefs

/-!
# Shared `IxckNativeElf` Constants & Configurations (`IxCC.X86.Exe.Thread.IxckNativeDefs`)

Factored out of `IxCC.X86.Exe.Thread.IxckNativeElf` (keeping the exact
`IxCC.X86.Exe.Thread.IxckNativeElf` namespace) so `ConIxNativeElf` does not serialize behind
`IxckNativeElf`'s assembler and ELF certification proofs.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.IxckNativeElf

open IxCC.Crypto.B2M16
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.IxckShell

/-! ## Section 1: `CFKA` 64 B `B2M16`-Authenticated Container & `IxckNativeElf` Configs -/

/-- Authenticated `CFKA` container magic (`"CFKA"` little-endian). -/
def cfkaMagic : UInt32 := 0x414B4643
/-- Standard multi-chunk `CFKC` magic (`"CFKC"` little-endian). -/
def cfkcMagic : UInt32 := 0x434B4643
/-- Standard single-chunk `CFK1` magic (`"CFK1"` little-endian). -/
def cfk1Magic : UInt32 := 0x314B4643
/-- Exact byte length of the `CFKA` header: `magic[4] || flags[4] || payload_len[8] || b2m16_root[64]`. -/
def cfkaHeaderBytes : Nat := 80
/-- Immortal boxed `Array UInt32` header matching `IxCC.Rt.Rc.Array.ElemKind.staticHeader`. -/
def hdrImmortalBoxedArr : UInt64 := 0x800000007F0100FF
/-- Default checking fuel passed to `cx_native_check_batch_cached.placed` when CLI fuel is `0`. -/
def defaultCheckFuel : Nat := 100000
/-- Free 64-bit per-worker cache-word slot offset inside each 64 B `ixckSlotAddr` entry (`+40`). -/
def workerCacheSlotOff : Nat := 40
/-- Free 64-bit control-page slot recording `1` once AVX-512 `B2M16` auth succeeded (`ctrlBase + 96`). -/
def ctrlAuthOkOff : Nat := 96
/-- Exact AVX2 + AVX-512F ISA feature mask recorded in `E9 09` certificates. -/
def ixckNativeIsaMask : UInt64 := 0x0000_0000_0000_0003

/-- Wrap any `CFKC` or `CFK1` payload in a 64 B `B2M16`-authenticated `CFKA` container:
`magic("CFKA") || flags(1) || u64_le(payload.size) || B2M16(payload)[64] || payload`. -/
def wrapCfka (payload : ByteArray) : ByteArray :=
  let digest := (IxCC.Crypto.B2M16.root payload).toBytes
  let hdr := pushWord32 (ByteArray.emptyWithCapacity cfkaHeaderBytes) cfkaMagic
  let hdr := pushWord32 hdr 1
  let hdr := pushWord64 hdr payload.size.toUInt64
  (hdr ++ digest) ++ payload

theorem wrapCfka_size (payload : ByteArray) :
    (wrapCfka payload).size = cfkaHeaderBytes + payload.size := by
  have h1 : (pushWord32 (ByteArray.emptyWithCapacity cfkaHeaderBytes) cfkaMagic).size = 4 := by decide
  have h2 : (pushWord32 (pushWord32 (ByteArray.emptyWithCapacity cfkaHeaderBytes) cfkaMagic) 1).size = 8 := by decide
  have h3 : (pushWord64 (pushWord32 (pushWord32 (ByteArray.emptyWithCapacity cfkaHeaderBytes) cfkaMagic) 1)
      payload.size.toUInt64).size = 16 := by
    simp only [pushWord64, ByteArray.size_push, h2]
  unfold wrapCfka
  simp only [ByteArray.size_append, h3, Digest64.toBytes_size]
  unfold cfkaHeaderBytes
  omega

/-- Production `32T` configuration for real `IxCK.Native` checking up to `Init` / `Init+Std` (`57k–118k` decls):
- `32` threads × (`128 MiB` stack + `512 MiB` worker heap) = `20 GiB` virtual (`0` RSS for untouched pages),
- `8 GiB` hardware-sealed `PROT_READ` `env_region` at `0x0180_0000_0000`,
- Pre-seccomp zero-copy `argv[1]` `mmap` at `0x0200_0000_0000` (`mmapArgv1 := true`),
- `defaultBatchSize = 16`, zero-`malloc` RC-immortalizer enabled. -/
def prodConfig32 : IxckShellConfig :=
  { layout := { maxThreads := 32, stack := 128 * 2 ^ 20, region := 512 * 2 ^ 20 }
    envRegionBytes := 8 * 2 ^ 30
    defaultBatchSize := 16
    immortalizeEnv := true
    tagNatArgs := false
    mmapArgv1 := true }

theorem prodConfig32_check : prodConfig32.check = true := by decide

/-- Compact `32T` configuration (`4 MiB` stack, `16 MiB` worker heap, `64 MiB` `env_region`)
for fast unit tests and `32T` AVX-512 `B2M16` throughput benchmarks. -/
def compactConfig32 : IxckShellConfig :=
  { layout := { maxThreads := 32, stack := 4 * 2 ^ 20, region := 16 * 2 ^ 20 }
    envRegionBytes := 64 * 2 ^ 20
    defaultBatchSize := 16
    immortalizeEnv := true
    tagNatArgs := false
    mmapArgv1 := true }

theorem compactConfig32_check : compactConfig32.check = true := by decide

/-- Compact `4T` configuration (`64 KiB` stack, `256 KiB` worker heap, `64 KiB` `env_region`)
for static certification & negative-control verification (`≤ 16` PHDRs). -/
def refConfig4 : IxckShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 262144 }
    envRegionBytes := 65536
    defaultBatchSize := 4
    immortalizeEnv := true
    tagNatArgs := false
    mmapArgv1 := true }

theorem refConfig4_check : refConfig4.check = true := by decide

/-- Exact base `BLAKE2b-512` init state for `B2M16` leaves (`ix/b2m/leaf/v1\0\0`, zero salt). -/
def b2mLeafBaseH : Digest64 := initState512 ByteArray.empty ixB2mLeafPersonal

/-- Exact base `BLAKE2b-512` init state for `B2M16` internal nodes (`ix/b2m/node/v1\0\0`, zero salt). -/
def b2mNodeBaseH : Digest64 := initState512 ByteArray.empty ixB2mNodePersonal

/-- Domain-separated claim descriptor for `IxckNativeElf` `E9 09 [0x00, 0x06]` certificates. -/
def ixckNativeClaimDescriptor : ByteArray :=
  "ixcc/ixck-native-elf/v0.6/ixckshell/b2m16-avx512-leaf/mprotect-seal/seccomp=1/fpContract=0x00".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for `IxckNativeElf`. -/
def ixckNativeClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure ixckNativeClaimDescriptor

theorem ixckNativeClaimRoot_size : ixckNativeClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size ixckNativeClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note for `IxckNativeElf` combined objects. -/
def ixckNativeProvenance : ELF.Provenance :=
  .ixir2 ⟨ixckNativeClaimRoot.hash, ixckNativeClaimRoot_size⟩

def align16 (n : Nat) : Nat := ((n + 15) / 16) * 16

/-- NOP (`0x90`) alignment padding list from `n` to `align16 n`. -/
def nopPadTo16 (n : Nat) : List UInt8 :=
  List.replicate (align16 n - n) 0x90

theorem nopPadTo16_length (n : Nat) : n + (nopPadTo16 n).length = align16 n := by
  unfold nopPadTo16 align16
  rw [List.length_replicate]
  omega

end IxCC.X86.Exe.Thread.IxckNativeElf
