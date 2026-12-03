import Ix.Cert.MultiStarkSource.Obs.Sampling
import Ix.Cert.MultiStarkSource.Obs.StarkHash

set_option autoImplicit false

/-! # Path lemmas of whole modules

`#multistark_obs_rest G… (i/n)` declares `«f».Path` and `«f».obs`
(`MultiStarkSource.Aggregate.Obs`) for every function of the Aiur modules `G…` that the deriver
handles, except those `Obs.Gadgets`, `Obs.Sampling` and `Obs.StarkHash` already declare, so that
the modules declaring them can be imported together. `(i/n)` restricts to the `i`-th of `n`
parts. -/

namespace MultiStarkSource.Derive
open Lean Elab Command

/-- The functions whose path lemmas `Obs.Gadgets` and `Obs.Sampling` declare. -/
def obsDeclared : List String :=
  ["Transcript::ch_sample8", "StarkVerifier::rev_onto", "StarkVerifier::two_adic_gen",
    "Pcs::exp_by_bits", "Pcs::glist_rev", "Pcs::rows_pop", "Pcs::eg3_add", "Pcs::eg3_mul",
    "Transcript::ch_sample_field", "Transcript::ch_sample_ext", "Pcs::select_rows",
    "Pcs::leaf_hash_at"]

syntax "#multistark_obs_rest" (ppSpace ident)+ (ppSpace multistarkPart)? : command

elab_rules : command
  | `(#multistark_obs_rest $groups* $[$part]?) => do
    let groups := groups.toList.map (·.getId.toString)
    let part : Option (Nat × Nat) := match part with
      | some stx => match stx with
        | `(multistarkPart| ($i / $n)) => some (i.getNat, n.getNat)
        | _ => none
      | none => none
    letI := aggregateTarget
    Aiur.Generic.Derive.deriveObs MultiStarkSource.Aggregate.source
      (fun name => groups.contains (Aiur.Generic.Derive.Obs.group name) &&
        !(obsDeclared.contains name) && Aiur.Generic.Derive.Obs.group name != "StarkHash")
      part

end MultiStarkSource.Derive
