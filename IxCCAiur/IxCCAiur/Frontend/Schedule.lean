import Ix.Compile.CircuitContract
import Ix.Frontend.Circuit.Schedule
import IxCCAiur.Frontend.Entry

/-! # Sidecar `Ix.Circuit` Schedule for `IxCCAiur.Frontend.{verifyParsePure, verifyElabPure, verifyElabStxPure, verifyElabIxonLitePure}`

Applies certified `Ix.Circuit` intrinsic bindings (`blake3.hash_words` on
`IxCCAiur.IxVM.blake3PureWords`, `ixvm.bytes.digest_words_eq` on `IxCCAiur.IxVM.Wire.digestWordsEq`,
`ixvm.codec.read_addr32` on `IxCCAiur.IxVM.Wire.parseAddrWords`), `VerifyParams`/`Store` inlining,
and inherits all 35 `@[circuit_fuel]` (`2^55`) parser loops and hot singleton groups from
`Ix.Frontend.Circuit.Schedule`, with **0 Ixon content-address mutation**.

## Compilation (from root workspace with `IxCCAiur/.lake/build/lib/lean` on `LEAN_PATH`):
```sh
LEAN_PATH=IxCCAiur/.lake/build/lib/lean:$LEAN_PATH \
  .lake/build/bin/ix compile --no-build IxCCAiur/IxCCAiur/Frontend/Schedule.lean \
  --consts IxCCAiur.Frontend.verifyParsePure \
  --out /tmp/ixfe-parse.ixe \
  --circuit-schedule-out /tmp/ixfe-parse.schedule.json
``` -/

set_option autoImplicit false

open scoped Ix.Circuit

/-! ## Certified `Blake3` & `IxVM` Wire Intrinsics (Zero IO Placeholders) -/

attribute [circuit_intrinsic "blake3.hash_words"]
  IxCCAiur.IxVM.blake3PureWords

attribute [circuit_intrinsic "ixvm.bytes.digest_words_eq"]
  IxCCAiur.IxVM.Wire.digestWordsEq

attribute [circuit_intrinsic "ixvm.codec.read_addr32"]
  IxCCAiur.IxVM.Wire.parseAddrWords

/-! ## `VerifyParams` / `Store` & Frontend Bridge Inlining -/

attribute [circuit_inline]
  IxCCAiur.IxVM.VerifyParams.index
  IxCCAiur.IxVM.Store.readClaim
  IxCCAiur.IxVM.Store.readBlob
  IxCCAiur.IxVM.Wire.quadVal
  IxCCAiur.IxVM.Wire.quadVal4
  IxCCAiur.IxVM.Wire.quadVal16
  IxCCAiur.IxVM.Wire.quadVal64
  IxCCAiur.IxVM.Wire.quadVal256
  IxCCAiur.IxVM.Wire.quadVal1024
  IxCCAiur.IxVM.Wire.bitVal1
  IxCCAiur.IxVM.Wire.bitVal2
  IxCCAiur.IxVM.Wire.bitVal4
  IxCCAiur.IxVM.Wire.bitVal8
  IxCCAiur.IxVM.Wire.bitVal16
  IxCCAiur.IxVM.Wire.bitVal32
  IxCCAiur.IxVM.Wire.bitVal64
  IxCCAiur.IxVM.Wire.bitVal128
  IxCCAiur.IxVM.Wire.bitVal256
  IxCCAiur.IxVM.Wire.quadOfNatMod4
  IxCCAiur.IxVM.Wire.bitOfNatMod2
  IxCCAiur.Frontend.ofFeDigest
  IxCCAiur.Frontend.toFeDigest

/-! ## Keep `blake3.hash_words` & Blob-Trie Boundaries Outlined (Matches `IxVM/Schedule.lean`) -/

attribute [circuit_noinline]
  IxCCAiur.IxVM.blake3PureWords
  IxCCAiur.IxVM.Blake3Linear.takeWord4
  IxCCAiur.IxVM.Blake3Linear.mergeLoop
  IxCCAiur.IxVM.Blake3Linear.finalizeStack
  IxCCAiur.IxVM.Blake3Linear.hashBlockFast
  IxCCAiur.IxVM.Blake3Linear.hashByteLoop
  IxCCAiur.IxVM.Blake3Linear.compressNat
  IxCCAiur.IxVM.Blake3Linear.roundNat
  IxCCAiur.IxVM.Store.readAuth
  IxCCAiur.IxVM.blobTrieOfList
  IxCCAiur.IxVM.IxonWire.blobTriePick
  IxCCAiur.IxVM.IxonWire.blobTrieLookupAux
  IxCCAiur.IxVM.IxonWire.blobTrieLookupLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieLookup
  IxCCAiur.IxVM.IxonWire.blobBucketLookup
  IxCCAiur.IxVM.IxonWire.blobTrieSplitLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertAux
  IxCCAiur.Frontend.toIxvmByteList
  IxCCAiur.Frontend.blake3FeWords
  IxCCAiur.Frontend.blake3FeDigest

/-! ## Hot Singleton Groups for Frontend Bridge Loops -/

attribute [circuit_group "ixfe_bridge_bytelist"]
  IxCCAiur.Frontend.toIxvmByteList
  IxCCAiur.Frontend.ofIxvmByteList

attribute [circuit_group "ixfe_bridge_to_sym"]    IxCCAiur.Frontend.ixvmWireToSym
attribute [circuit_group "ixfe_bridge_exports"]   IxCCAiur.Frontend.encodeExportsListPure?
