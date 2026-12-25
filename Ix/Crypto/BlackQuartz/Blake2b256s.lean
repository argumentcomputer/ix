/-
  Thin re-export of `Cryptix.BlackQuartz.Blake2b256s`.
-/

module

public import Cryptix.BlackQuartz.Blake2b256s
public import Ix.Crypto.Blake2b512
public import Ix.Crypto.BlackQuartz.Params

set_option autoImplicit false

@[expose] public section

namespace Ix.Crypto.BlackQuartz.Blake2b256s

export Cryptix.BlackQuartz.Blake2b256s (
  initF initH initTl initHmsg persPrf persPrfMsg truncN truncM hashSuite
  hMsg prfMsg keygenFromSeeds signWithOptRand signDeterministic signWithFault
  verify signInternal' verifyInternal'
)

end Ix.Crypto.BlackQuartz.Blake2b256s
