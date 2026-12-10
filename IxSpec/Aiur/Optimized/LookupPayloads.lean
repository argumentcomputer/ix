import Aiur.Optimized.Basic

namespace Aiur.Optimized.LookupMerging

variable {F : Type} [Field F] [DecidableEq F]

def wireZip (f : Polynomial F → Polynomial F → Polynomial F)
    (left right : WireValue (Polynomial F)) : WireValue (Polynomial F) :=
  ⟨left.type, List.zipWith f left.words right.words⟩

def wiresZip (f : Polynomial F → Polynomial F → Polynomial F)
    (left right : List (WireValue (Polynomial F))) : List (WireValue (Polynomial F)) :=
  List.zipWith (wireZip f) left right

def mix (leftGuard rightGuard left right : Polynomial F) : Polynomial F :=
  Polynomial.simplify (.add (.mul leftGuard left) (.mul rightGuard right))

end Aiur.Optimized.LookupMerging
