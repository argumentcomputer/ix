/-
  Thin re-export of `Cryptix.CertiBlake2b` (unified `Cryptix` library).
  Retires duplicate RFC 7693 `BLAKE2b-512` implementation while preserving every
  existing `Ix.Crypto.Blake2b512.*` qualified name and aliasing
  `all_46_personal_pairwise_disjoint` to `all_56_personal_pairwise_disjoint`.
-/

module

public import Cryptix.CertiBlake2b

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.Blake2b512

export Cryptix.CertiBlake2b (
  byteOrZero word64 pushWord64 pushWord32 Digest64 iv Block State rotR64 mix
  sigmaBlock roundCol roundDiag round roundsFrom rounds12 initCompressState
  finalizeCompress compress bytesBlock pair64Block initState initState512
  initState512Plain addCounter chainBlocks hashBlocksFrom hashWithInit
  hashWithPersonal hashWithSaltPersonal hashChecked hashKeyedWithSaltPersonal
  hashKeyed hash hashPair64WithInit hashPair64WithSaltPersonal DomainTag
  certifriV7PersonalLists certiwhirPersonalLists domain_tag_counts
  all_personal_exact_16_bytes all_56_personal_pairwise_disjoint endsWithV1
  all_31_tags_bind_v1_major_only initState_salt_and_personal_orthogonal
  katDigestEmpty katDigestAbc kat_empty kat_empty_hex katBytesAbc kat_abc
  kat_abc_hex
)

namespace Block
export Cryptix.CertiBlake2b.Block (zero)
end Block

namespace Digest64
export Cryptix.CertiBlake2b.Digest64 (
  zero toBytes ofBytes? ofBytesAt? hexDigit hexValue? hexBytes? toHex ofHex?
  toBytes_size
)
end Digest64

namespace DomainTag
export Cryptix.CertiBlake2b.DomainTag (
  ixB2mLeaf ixB2mNode ixMrkLeaf ixMrkNode ixComm ixNsName ixNsSegKey ixNsNode
  ixNsChildLeaf ixNsChildBranch ixNsPkHash ixNsAuthMsg ixNsDelegMsg ixNsUpdateMsg
  ixNsForcedAcc ixKemComb ixKemCtx ixKemCt1 ixKemCt2 ixLetoC2s ixLetoS2c
  ixAeadKdf ixAeadMac slhDsaF slhDsaH slhDsaTl slhDsaHmsg slhDsaPrf
  slhDsaPrfMsg ixHachCom ixHachTrn
  personalList personal all initState
)
end DomainTag

/-- Backwards-compatible alias for callers expecting the legacy 46-tag theorem name. -/
abbrev all_46_personal_pairwise_disjoint := Cryptix.CertiBlake2b.all_56_personal_pairwise_disjoint

end Ix.Crypto.Blake2b512
