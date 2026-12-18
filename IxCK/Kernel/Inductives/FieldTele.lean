module

public import IxCK.Kernel.Inductives.NativeParts
public import IxCK.Kernel.Inductives.NativeInstall

@[expose] public section

/-!
# Constructor fields: their kinds and their telescopes

The field-level vocabulary the uniform installer (`BlockParts`, `BlockRec`,
`BlockInstall`) and the model share, re-exported under one module:

* `RecFieldKind`, a field's kind (`Inductives/NativeParts.lean`);
* a field's own telescope and index expressions off the constructor's type
  (`structFieldTeleOf`, `structFieldIdxOf`), the positions with an inductive
  hypothesis (`recIdxOf`), those telescopes and indices moved to a rule's frame
  (`structIdxAt`, `structTeleAt`, `structTeleVars`, `Expr.mkPisOf`) and the
  binder reader `Expr.piBinders` (`Inductives/NativeParts.lean`);
* the memoised variable-occurrence test `Expr.mentionsFvar`, with its
  `@[csimp]` fast form `Expr.mentionsFvarFast` (`Inductives/NativeInstall.lean`).
-/
