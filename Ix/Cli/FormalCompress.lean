module

/-! Compression inputs: only Pure Protocol `v7` aggregate roots (`IXV7AG0\0` or `F9 00 00 06`)
compress. Legacy Protocol `v6` (`IXAGGR2\0`) roots were retired in Ix 0.6.0. -/
public section
namespace Ix.Cli.FormalCompress

private def v7AggrMagic : ByteArray := "IXV7AG0\x00".toUTF8
private def v7EnvelopePrefix : ByteArray := ByteArray.mk #[0xF9, 0x00, 0x00, 0x06]
private def v7ZkEnvelopePrefix : ByteArray := ByteArray.mk #[0xF9, 0x02, 0x00, 0x06]
private def retiredV6AggrMagic : ByteArray := "IXAGGR2\x00".toUTF8

/-- Whether `proof` (an `Ixon.Proof` payload) is a transparent Pure Protocol `v7` aggregate root
(`IXV7AG0\0` or `F9 00 00 06`) admissible for Option D2 `CertiWHIR` compression. Rejects `F9 02`
(`v7-zk`) and retired Protocol `v6` (`IXAGGR2\0`) fail-closed. -/
def isCompressibleRoot (proof : ByteArray) : Bool :=
  proof.extract 0 v7AggrMagic.size == v7AggrMagic ||
  proof.extract 0 v7EnvelopePrefix.size == v7EnvelopePrefix

/-- Whether `proof` (an `Ixon.Proof` payload) is a Pure Protocol `v7` aggregate root
(`IXV7AG0\0`, `F9 00 00 06`, or `F9 02 00 06`). Legacy Protocol `v6` (`IXAGGR2\0`) returns `false`. -/
def isFormalRoot (proof : ByteArray) : Bool :=
  isCompressibleRoot proof ||
  proof.extract 0 v7ZkEnvelopePrefix.size == v7ZkEnvelopePrefix

/-- Whether `proof` carries the retired Protocol `v6` (`IXAGGR2\0`) aggregate prefix. -/
def isRetiredV6Root (proof : ByteArray) : Bool :=
  proof.extract 0 retiredV6AggrMagic.size == retiredV6AggrMagic

end Ix.Cli.FormalCompress
end
