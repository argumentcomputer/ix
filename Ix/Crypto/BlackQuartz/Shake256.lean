/-
  Thin re-export of `Cryptix.BlackQuartz.Shake256`.
-/

module

public import Cryptix.BlackQuartz.Shake256

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Shake256

export Cryptix.BlackQuartz.Shake256 (
  rateBytes State rotL roundConst keccakRound roundsFrom keccakF1600
  byteOrZero readU64LE absorbBlock absorbFullBlocks pushU64LE squeezeBlock
  squeezeLoop shake256 shake256_32
)

namespace State
export Cryptix.BlackQuartz.Shake256.State (zero)
end State

end Ix.Crypto.BlackQuartz.Shake256
