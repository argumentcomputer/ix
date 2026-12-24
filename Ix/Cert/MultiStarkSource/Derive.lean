import Ix.Cert.MultiStarkSource.Source
import Aiur.Generic.Derive.Elab
import Aiur.Generic.Derive.MirrorOverrides

set_option autoImplicit false

/-! # The MultiStark aggregator's semantic helpers

The commands that declare the helpers the refinement proofs are written against, derived
from `MultiStarkSource.Aggregate.source` where the command is elaborated
(`Aiur.Generic.Derive.Elab`), as `IxVM_A.Derive`'s commands derive IxVM's:

* `#multistark_lookup (i/n)`: the lookup facts (`MultiStarkSource.Aggregate`);
* `#multistark_mirrors roots [prior]`: defined in `Ix.Cert.MultiStarkSource.Roots`,
  declaring the mirrors of the functions reachable from `roots` and their lemmas in
  `MultiStarkSource.Aggregate.Mirrors` (excluding those reachable from `prior`);
* `#multistark_obs_shared`: what the path lemmas share;
* `#multistark_obs G…`: the path inductives and inversion theorems of the functions of the
  Aiur modules `G…`, in `MultiStarkSource.Aggregate.Obs`.

`aggregateTarget` says how the declarations name the program. It is passed to the
derivers explicitly rather than declared an instance: the field is IxVM's, whose program
has an instance of its own. The library functions the two programs share are written the
same way: the hand-written library mirrors (`Aiur.Generic.Derive.mirrorOverrides`)
are the aggregator's too, and `UInt64::mul`'s mirror sequences with `bindPair` in both, as does the aggregator's
extension-field product `Goldilocks::eg_mul`. -/

namespace MultiStarkSource.Derive
open Lean Elab Command
open Aiur.Generic

/-- How the derived declarations name the aggregator. -/
@[instance_reducible]
def aggregateTarget : Derive.Target MultiStark.F where
  toNat x := x.val
  fieldNamespace := "MultiStark"
  program := "MultiStarkSource.Aggregate"
  source := "MultiStarkSource.Aggregate.source"
  functionName symbol := (MultiStarkSource.Elab.functionName .anonymous symbol).toString
  mirrors := "MultiStarkSource.Aggregate.Mirrors"
  obs := "MultiStarkSource.Aggregate.Obs"
  mirrorOverrides := Aiur.Generic.Derive.mirrorOverrides
  mirrorPairBind := ["UInt64::mul", "Goldilocks::eg_mul"]

/-- A part of a derivation: `(i/n)` is the `i`-th of `n`, from 1. -/
syntax multistarkPart := "(" num "/" num ")"

private def partOf? : Option (TSyntax ``multistarkPart) → Option (Nat × Nat)
  | some stx => match stx with
    | `(multistarkPart| ($i / $n)) => some (i.getNat, n.getNat)
    | _ => none
  | none => none

/-- `#multistark_lookup` declares the aggregator's lookup facts; `#multistark_lookup (i/n)`
the `i`-th of `n` parts of them, the first declaring the certificate that the names are
distinct. -/
syntax "#multistark_lookup" (ppSpace multistarkPart)? : command

elab_rules : command
  | `(#multistark_lookup $[$part]?) =>
    letI := aggregateTarget
    Derive.deriveLookup MultiStarkSource.Aggregate.program (partOf? part)

/-- `#multistark_obs_shared` declares what the path lemmas share: the world and the
instance names. -/
syntax "#multistark_obs_shared" (ppSpace multistarkPart)? : command

elab_rules : command
  | `(#multistark_obs_shared $[$part]?) =>
    letI := aggregateTarget
    Derive.deriveObsShared MultiStarkSource.Aggregate.source (partOf? part)

/-- `#multistark_obs G…` declares `«f».Path` and `«f».obs` for every function `G::f` of the
Aiur modules `G…` that the deriver handles; `#multistark_obs G… (i/n)` the `i`-th of `n`
parts of them. -/
syntax "#multistark_obs" (ppSpace ident)+ (ppSpace multistarkPart)? : command

elab_rules : command
  | `(#multistark_obs $groups* $[$part]?) => do
    let groups := groups.toList.map (·.getId.toString)
    letI := aggregateTarget
    Derive.deriveObs MultiStarkSource.Aggregate.source
      (fun name => groups.contains (Derive.Obs.group name)) (partOf? part)

end MultiStarkSource.Derive
