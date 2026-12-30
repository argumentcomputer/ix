/-
  Thin re-export of `Cryptix.BlackQuartz.Shake256s`.
-/

module

public import Cryptix.BlackQuartz.Shake256s
public import Ix.Crypto.BlackQuartz.Params
public import Ix.Crypto.BlackQuartz.Shake256

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Shake256s

export Cryptix.BlackQuartz.Shake256s (
  hashSuite keygenFromSeeds signWithOptRand signDeterministic signWithFault
  verify signInternal' verifyInternal'
)

end Ix.Crypto.BlackQuartz.Shake256s
