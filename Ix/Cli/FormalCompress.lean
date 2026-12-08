module

/-! Compression inputs: only formal aggregate roots (`IXAGGR2`) compress. -/
public section
namespace Ix.Cli.FormalCompress

private def magic : ByteArray := "IXAGGR2\x00".toUTF8

/-- Whether `proof` (an `Ixon.Proof` payload) is a formal aggregate root. -/
def isFormalRoot (proof : ByteArray) : Bool :=
  proof.extract 0 magic.size == magic

end Ix.Cli.FormalCompress
end
