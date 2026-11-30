import IxCC.Link.Image

/-! # A unit's identity (`IxCC.Link.UnitId`)

Design note: `plans/ONE-PIPELINE.md`, section 4.4; decision D10 (a): the identity of the library
unit is a **constant of the compiler**, not an input named in the claim.

`UnitId` binds

* `env`: the root of the committed environment the library's source is in;
* `entries`: for each `Nat` primitive, the address of its entry's constant in that environment
  (`IxCC.BigNat.NatEntry.add`, …);
* `compiler`: the compiler that made the image, as the BLAKE3 digest of its producer descriptor
  (`producerDescriptor`: the image format, the Lean toolchain and the front half's configuration);
* `image`: the BLAKE3 digest of the image's canonical bytes (`UnitImage.bytes`).

`compile` refuses an image whose bytes do not have the pinned digest (`UnitId.Binds`, decided by
`UnitId.check`), so `compile` stays a function of its inputs: the image is part of the compiler
(no environment variable, no `ix` on `$PATH`, no `/tmp`; compare `loadBigNatLib`, `Cli.lean`,
which this replaces). `Binds` is a proposition about the bytes; nothing here assumes the hash is
collision free. What the hypotheses `NatLib.Spec` and `NatLib.TotalBig` are about is the image the
compiler links, which is one closed term.
-/

set_option autoImplicit false

namespace IxCC.Link

/-- **A unit's identity.** -/
structure UnitId where
  env : Ixon.Address
  entries : List (Lam.Prim × Ixon.Address)
  compiler : Ixon.Address
  image : Ixon.Address
  deriving DecidableEq

namespace UnitId

/-- **The bytes have the identity's digest.** -/
def Binds (id : UnitId) (bytes : ByteArray) : Prop :=
  Ixon.Address.blake3 bytes = id.image

instance (id : UnitId) (bytes : ByteArray) : Decidable (id.Binds bytes) := by
  unfold Binds; infer_instance

/-- The check `compile` runs. -/
def check (id : UnitId) (bytes : ByteArray) : Bool := decide (id.Binds bytes)

theorem check_iff (id : UnitId) (bytes : ByteArray) : id.check bytes = true ↔ id.Binds bytes := by
  simp [check]

/-- An image is bound by an identity exactly when its digest is the pinned one. -/
theorem binds_image_iff (id : UnitId) (u : UnitImage) : id.Binds u.bytes ↔ u.digest = id.image :=
  Iff.rfl

end UnitId

/-- What `UnitId.compiler` digests: the image format, the toolchain, and a description of the
front half's configuration (the producer of the image). A change to any of them is a new compiler
for the unit, and `nat-unit --check` (to come) regenerates the image and compares digests. -/
def producerDescriptor (toolchain front : String) : ByteArray :=
  (Image.formatTag ++ "\n" ++ toolchain ++ "\n" ++ front).toUTF8

def compilerAddress (toolchain front : String) : Ixon.Address :=
  Ixon.Address.blake3 (producerDescriptor toolchain front)

end IxCC.Link
