/-
  Thin re-export of `Cryptix.BlackQuartz.Params`.
-/

module

public import Cryptix.BlackQuartz.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz

export Cryptix.BlackQuartz (
  nBytes treeH treeD treeHp forsA forsK lgW wParam wotsLen1 wotsLen2 wotsLen
  mdLen idxTreeLen idxLeafLen mBytes pkBytes skBytes sigWotsBytes sigForsBytes
  sigXmssBytes sigHtBytes sigBytes maxContextBytes params_consistent Algorithm
  SignError KeyPair byteAt pushU32BE pushU64BE readU32BE toIntBE setU32BE
  setU64BE base2b encodePureMessage hexVal? hexToBytesAux hexToBytes? hexChar
  bytesToHex flipByte adrsWotsHash adrsWotsPk adrsTree adrsForsTree adrsForsRoots
  adrsWotsPrf adrsForsPrf Adrs SlhHash chain wotsMessageDigits wotsPkGen
  wotsSign wotsPkFromSig xmssNode xmssSign xmssPkFromSig htSign htVerify
  forsSkGen forsNode forsSign forsPkFromSig keygenInternal signInternal
  verifyInternal signPureWithOptRand signPureDeterministic verifyPure
)

namespace Algorithm
export Cryptix.BlackQuartz.Algorithm (blake2b256s shake256s)
end Algorithm

namespace SignError
export Cryptix.BlackQuartz.SignError (
  contextTooLong invalidKeyLength invalidOptRandLength faultDetected
)
end SignError

namespace Adrs
export Cryptix.BlackQuartz.Adrs (
  zero setLayerAddress setTreeAddress setTypeAndClear setKeyPairAddress
  getKeyPairAddress setChainAddress setTreeHeight setHashAddress setTreeIndex
  getTreeIndex
)
end Adrs

end Ix.Crypto.BlackQuartz
