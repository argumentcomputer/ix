import Lean

/-!
# Simp attribute for generated `FormName.encoding` equation lemmas (`IxCCSdm.FormSimp`)

Adapted from AeneasVerif/kraken `bugfinders/KrakenSDM/FormSimp.lean` (MIT License).
-/

/-- `FormName.encoding` of each generated SDM form, by `rfl`. -/
register_simp_attr form_encoding
