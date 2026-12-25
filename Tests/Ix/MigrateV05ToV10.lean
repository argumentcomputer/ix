/-
  # Tests for `Ix.Migrate.V05ToV10`, `Ix.ClaimV1`, `Ix.PrimAddrsV1`, & Side-by-Side `Store`

  Verifies:
  1. Deterministic `E9 11` `MigrationManifest` round-trip over 512 declarations
     (order-independent byte equality, rejects unsorted/duplicate/dev/trailing bytes).
  2. `ClaimV1` `[tag][0x00, 0x06][validator: TagN(0)]` round-trip across all 8
     variants, rejection of legacy `0x04`, dev `0xFF.*`, and retired validators.
  3. `CommV05 -> CommV1` and `ClaimV05 -> ClaimV1` strict lookup migration.
  4. `PrimAddrsV1` strict rejection of missing names, duplicates, and zero digests.
  5. Side-by-side `Store` (`v05/` read-only archive + `v10/` RW `E9 00..03` containers)
     with digest-corruption rejection.
-/

module

public import Ix.Migrate.V05ToV10
public import Ix.PrimAddrs
public import LSpec

set_option autoImplicit false

public section

namespace Tests.Ix.MigrateV05ToV10

open LSpec
open Ix.Migrate.V05ToV10

private def makeItems (count : Nat) : Array (MigratedKind × ByteArray) :=
  (Array.range count).map fun i => (.const, s!"decl-{i}".toUTF8)

private def claimV1Units : LSpec.Spec := do
  itBool "ClaimV1 all 8 variants round-trip with [tag][0x00,0x06][validator:TagN(0)]" (Id.run do
    let a (s : String) : AddressV1 := AddressV1.b2m16Pure s.toUTF8
    let ctx : Ix.ClaimV1.ClaimContextV1 := {
      spec := a "spec", binding := a "binding", axioms := some (a "ax")
    }
    let cases : Array Ix.ClaimV1.ClaimV1 := #[
      .eval ctx (a "in") (a "out") none,
      .check { ctx with bindingAssumed := true } (a "c") (some (a "asm")),
      .checkEnv { ctx with literalClass := true } (a "root") none,
      .reveal (a "comm") (.defn (some .defn) (some .safe) (some 1) (some (a "ty")) none none) (some (a "b")),
      .contains (a "tree") (a "leaf"),
      .catalog (a "members"),
      .binding (a "spec") (a "binding"),
      .compile {
        env := a "env", roleTable := some (a "rt"), target := a "t",
        policy := .zeroRc, abiArity := 3, elfHash := a "elf"
      }
    ]
    for c in cases do
      let bytes := Ix.ClaimV1.ser c
      let .ok decoded := Ix.ClaimV1.de bytes (maxMinor? := some Ix.IxVersion.current.minor) | return false
      if decoded != c then return false
      if (Ix.ClaimV1.de (bytes.push 0)).isOk then return false
    let catBytes := Ix.ClaimV1.ser (.catalog (a "m"))
    if catBytes.extract 0 5 != ByteArray.mk #[0xE8, 0x00, 0x00, 0x06, 0x03] then
      return false
    -- Legacy 0x04 scope and wrong epochs/minors rejected by v1 decoder.
    if (Ix.ClaimV1.de (catBytes.set! 2 0x04)).isOk then return false
    if (Ix.ClaimV1.de (catBytes.set! 2 0x01)).isOk then return false
    if (Ix.ClaimV1.de (catBytes.set! 3 0x05)).isOk then return false
    if (Ix.ClaimV1.de (catBytes.set! 3 0x07)).isOk then return false
    -- Dev 0xFF.* scope rejected.
    if (Ix.ClaimV1.de (catBytes.set! 2 0xFF)).isOk then return false
    -- Retired validators 1, 2, 6, 8, 9 rejected.
    for v in #[1, 2, 6, 8, 9] do
      if (Ix.ClaimV1.de (catBytes.set! 4 v.toUInt8)).isOk then return false
    return true)

private def manifestUnits : LSpec.Spec := do
  itBool "E9 11 MigrationManifest deterministic over 512 declarations & rejects invalid" (Id.run do
    let items := makeItems 512
    let .ok (m1, w1) := migrateBatch items | return false
    let .ok (m2, w2) := migrateBatch items.reverse | return false
    if w1 != w2 || m1 != m2 then return false
    if w1.extract 0 4 != ByteArray.mk #[0xE9, 0x11, 0x00, 0x06] then return false
    if m1.entries.size != 512 then return false
    let .ok decoded := decode w1 (maxMinor? := some Ix.IxVersion.current.minor) | return false
    if decoded != m1 then return false
    -- Reject trailing byte, dev version, wrong tag, and duplicate entries.
    let badTrail := !(decode (w1.push 0)).isOk
    let badDev := !(decode (w1.set! 2 0xFF)).isOk
    let badTag := !(decode (w1.set! 1 0x00)).isOk
    let dupBad := !(fromEntries #[m1.entries[0]!, m1.entries[0]!]).isOk
    -- Reject unsorted manifest on encode.
    let swapped := m1.entries.swapIfInBounds 0 1
    let badSort := !(encode { m1 with entries := swapped }).isOk
    return badTrail && badDev && badTag && dupBad && badSort)

  itBool "CommV05 -> CommV1 & ClaimV05 -> ClaimV1 strict migration" (Id.run do
    let s05 := Address.blake3Pure "sec".toUTF8
    let p05 := Address.blake3Pure "pay".toUTF8
    let s10 := AddressV1.b2m16Pure "sec".toUTF8
    let p10 := AddressV1.b2m16Pure "pay".toUTF8
    let lookup (a : Address) : Option AddressV1 :=
      if a == s05 then some s10 else if a == p05 then some p10 else none
    let .ok comm1 := migrateCommV05ToV10 ⟨s05, p05⟩ lookup | return false
    if comm1 != ⟨s10, p10⟩ then return false
    let .ok claim1 := migrateClaimV05ToV10 (.binding s05 p05) lookup | return false
    if claim1 != .binding s10 p10 then return false
    let missingBad := !(migrateCommV05ToV10 ⟨s05, Address.blake3Pure "missing".toUTF8⟩ lookup).isOk
    return missingBad)

  itBool "PrimAddrsV1 refuses missing names, duplicates, and zero digests" (Id.run do
    let badEmpty := !(Ix.PrimAddrsV1.ofPairs #[]).isOk
    let pairs := Ix.PrimAddrsV1.requiredNames.map fun nm =>
      (nm, AddressV1.b2m16Pure nm.toUTF8)
    let .ok full := Ix.PrimAddrsV1.ofPairs pairs | return false
    let hasNat := (full.get? "Nat").isSome
    let badZero := !(Ix.PrimAddrsV1.ofPairs (pairs.set! 0 (pairs[0]!.1, AddressV1.zero))).isOk
    let badDup := !(Ix.PrimAddrsV1.ofPairs (pairs.push pairs[0]!)).isOk
    return badEmpty && hasNat && badZero && badDup)

public def storeSideBySideTest : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let dir : System.FilePath := s!"/tmp/ix-w2a-store-test-{pid}-{stamp}"
  let prevOverride ← Store.getStoreDirOverride
  Store.setStoreDirOverride (some dir)
  try
    -- Seed read-only v0.5 archive object directly.
    let v05Bytes := "legacy-v05-archive-object".toUTF8
    let v05Addr := AddressV05.blake3Pure v05Bytes
    let v05Path ← StoreIO.toIO (Store.storePathV05Archive v05Addr)
    if let some parent := v05Path.parent then IO.FS.createDirAll parent
    IO.FS.writeBinFile v05Path v05Bytes
    let read05 ← StoreIO.toIO (Store.readV05ArchiveVerified v05Addr)
    unless read05 == v05Bytes do
      throw (IO.userError "v0.5 archive read mismatch")

    -- Persist & verify E9 00..03 containers in v10/.
    for kind in #[Store.StoreObjectKind.ixeEnv, .ixsSlab, .ixspSlabIndex, .gitPointer] do
      let payload := s!"container-{repr kind}".toUTF8
      let addr10 ← StoreIO.toIO (Store.writeV10Container kind payload)
      let (ver, got) ← StoreIO.toIO (Store.readV10Container kind addr10 (maxMinor? := some Ix.IxVersion.current.minor))
      unless ver == Ix.IxVersion.current && got == payload do
        throw (IO.userError s!"v10 container round-trip mismatch for {repr kind}")

    -- Migrate 512 declarations into v10/ and verify manifest.
    let items := makeItems 512
    let (manifest, manifestAddr) ← StoreIO.toIO (migrateIntoStore items)
    let rawManifest ← StoreIO.toIO (Store.readV10Verified manifestAddr)
    let decoded ← IO.ofExcept (decode rawManifest (maxMinor? := some Ix.IxVersion.current.minor))
    unless decoded == manifest && decoded.entries.size == 512 do
      throw (IO.userError "persisted E9 11 migration manifest mismatch")

    -- Tamper check: flip 1 byte in v10/ manifest and ensure verified read rejects.
    let mPath ← StoreIO.toIO (Store.storePathV10 manifestAddr)
    IO.FS.writeBinFile mPath (rawManifest.set! 0 (rawManifest[0]! ^^^ 0x01))
    match ← (Store.readV10Verified manifestAddr).toBaseIO with
    | .error _ => pure ()
    | .ok _ => throw (IO.userError "readV10Verified accepted corrupted v10 object!")
  finally
    Store.setStoreDirOverride prevOverride
    if ← dir.pathExists then IO.FS.removeDirAll dir

public def suite : LSpec.Spec := do
  claimV1Units
  manifestUnits

end Tests.Ix.MigrateV05ToV10

end
