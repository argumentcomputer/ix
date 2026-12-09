import IxCC.Ground.Pipeline
import IxCC.Ground.StrictCheck
import IxCC.Ground.TrapFreeCheck

/-!
# The trap-free array grounding check (`IxCC.Ground.PipelineT`)

`groundShapeCheckSrcAT` is `groundShapeCheckSrcA` with the decisions under which SrcEval never
traps on the root's closure: the strict `let` check on Route M's walk (`strictLetsLB`), an in-range
theorem at every `Array.getInternal` entry (`arrayLtAllB`, at the key the certificate `ltKeys`
gives the entry), and the empty-eliminator shape at every eliminator of an empty kind
(`emptyRecsAllB`, `emptyCasesAllB`). It is not on any default route.
-/

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Src (CId Program)
open IxCC.Grounding

/-- The constants of `Sl` a per-constant decision refuses, for the refusal message. -/
def refusedIn (Sl : List CId) (ok : CId → Bool) : List CId :=
  Sl.filter fun c => !ok c

/-- **The array grounding check with the trap-allowing shape check, trap-free**:
`groundShapeCheckSrcA`, and on `selEnv` of the root's closure `Sl` (as `groundCheckA` builds it)
the strict `let` check, the in-range theorem at every `getInternal` entry, and the empty shape at
every empty eliminator. `ltKeys` maps a `getInternal` entry to the address of its in-range
theorem; an entry it does not map is refused. A refusal names the part and the constants. -/
def groundShapeCheckSrcAT (k : Src.KernelFront.Kernel) (src : Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (sc : SrcShape.Cert) (ltKeys : List (CId × Ixon.Address)) (target : Ixon.Address) :
    Except String Abi :=
  match groundShapeCheckSrcA k src checked ann view sc target with
  | .error e => .error e
  | .ok abi =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      let κ := keyMap k.rd
      let Sl := slWithArraysP src (closureOf src root)
      let env' := selEnv src k.acc.env κ Sl
      let key : Ixon.Address → Option KKey :=
        fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption
      let aux := (arrayAuxOfEnv? k.acc.env key).getD arrayAuxDummy
      let lt : CId → Option KKey := fun c => (ltKeys.lookup c).bind key
      if Sl.all (strictLetsLB src env' κ) then
        if arrayLtAllB src env' κ aux.ak aux.lo lt Sl then
          if emptyRecsAllB src env' κ Sl then
            if emptyCasesAllB src env' κ Sl then .ok abi
            else .error s!"trapFree.emptyCases: a case entry of an empty kind lacks the empty \
              shape at {refusedIn Sl (emptyCasesAtB src env' κ)}"
          else .error s!"trapFree.emptyRec: a recursor of an empty kind lacks the empty shape at \
            {refusedIn Sl (emptyRecAtB src env' κ)}"
        else .error s!"trapFree.arrayLt: no checked in-range theorem for the getInternal entries \
          {refusedIn Sl (arrayLtAtB src env' κ aux.ak aux.lo lt)}"
      else .error s!"trapFree.lets: a relevant dead let with a non-inert value or a closure-capture \
        let without a witnessed domain at {refusedIn Sl (strictLetsLB src env' κ)}"

end IxCC.Correct
