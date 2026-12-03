import Ix.Cert.MultiStarkSource.Obs.Gadgets

set_option autoImplicit false

/-! The path lemmas of `StarkVerifier::ood_loop` and `StarkVerifier::logup_steps_fold`:
`«f».Path` and `«f».obs` (`MultiStarkSource.Aggregate.Obs`). Both read many variables, so they
are derived under the deriver's larger caps (`Target.obsGenerous`). `ood_loop` compares a byte
with the constant `UInt8::BYTE_32`, whose lookup fact the shared names do not declare; it is
declared here under the name the deriver gives it. -/

namespace MultiStarkSource.Aggregate.Obs.Names

open Aiur Aiur.Generic
open MultiStark (F)

/-- The constant `UInt8::BYTE_32` is the literal `32`. -/
theorem c6664954207033374015 :
    W.constant "UInt8::BYTE_32" (Generic.Ty.subst [] Generic.Ty.field) = .ok (.literal (32 : F)) :=
  Aiur.Generic.SourceSemantics.eq_of_isLiteral (by decide +kernel)

end MultiStarkSource.Aggregate.Obs.Names

namespace MultiStarkSource.Derive

open Lean Elab Command

/-- `#multistark_obs_ood` declares the path lemmas of `StarkVerifier::ood_loop` and
`StarkVerifier::logup_steps_fold` under the larger caps. -/
elab "#multistark_obs_ood" : command => do
  letI : Aiur.Generic.Derive.Target MultiStark.F :=
    { aggregateTarget with
      obsGenerous := ["StarkVerifier::ood_loop", "StarkVerifier::logup_steps_fold"] }
  Aiur.Generic.Derive.deriveObs MultiStarkSource.Aggregate.source
    (fun n => n == "StarkVerifier::ood_loop" || n == "StarkVerifier::logup_steps_fold")

end MultiStarkSource.Derive

#multistark_obs_ood
