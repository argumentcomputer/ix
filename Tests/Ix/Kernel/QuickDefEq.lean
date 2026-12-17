import IxCK.Kernel.Core

/-! # The binder-data comparison of `quickDefEq`

`quickDefEq` decides two ∀s or two λs by their domains and bodies and then,
at the verified mode, compares the binders' sort data (`BinderMeta.pw`): a
mismatch is a decline (`notImplemented`), never a verdict. Through the knot,
inference validates every binder it walks before a comparison, so the cases
here call `quickDefEq` on a stub `CoreFns` whose `infer` does not walk and
whose `defeq` is syntactic, to hand it binders that differ only in their data.
Checked when this module is built. -/

namespace Tests.Ix.Kernel.QuickDefEq

open _root_.Ix.Kernel

private def stubFns : CoreFns .anon (CheckM .anon) where
  whnfCore _ _ e := pure e
  whnf _ e := pure e
  infer _ _ := pure (.sort (.succ .zero))
  defeq _ a b := pure (a == b)
  annotate _ e := pure e
  inferIO _ _ := pure (.sort (.succ .zero))

private def pwForall (pw : PropWhen) : Expr .anon :=
  .forallE (.sort .zero) (.sort .zero) { pw }

private def pwLam (pw : PropWhen) : Expr .anon :=
  .lam (.sort .zero) (.sort .zero) { pw }

-- ∀s equal but for inequivalent binder data: a decline at the verified mode …
#guard quickDefEq .verified stubFns 0 (pwForall (.ifAllZero [])) (pwForall .never)
  matches .error (.notImplemented _)
-- … and no comparison at the trusted mode.
#guard quickDefEq .trusted stubFns 0 (pwForall (.ifAllZero [])) (pwForall .never)
  matches .ok (some true)
-- Equivalent data written differently are equal: `PropWhen`'s `==` is the
-- agreement of the zero-ness conditions, not list equality.
#guard quickDefEq .verified stubFns 0 (pwForall (.ifAllZero [0, 0])) (pwForall (.ifAllZero [0]))
  matches .ok (some true)

-- The same for λs.
#guard quickDefEq .verified stubFns 0 (pwLam (.ifAllZero [])) (pwLam .never)
  matches .error (.notImplemented _)
#guard quickDefEq .trusted stubFns 0 (pwLam (.ifAllZero [])) (pwLam .never)
  matches .ok (some true)
#guard quickDefEq .verified stubFns 0 (pwLam (.ifAllZero [0, 0])) (pwLam (.ifAllZero [0]))
  matches .ok (some true)

-- Unequal domains are a `false` verdict before the data are compared.
#guard quickDefEq .verified stubFns 0
    (.forallE (.sort (.succ .zero)) (.sort .zero) { pw := .never }) (pwForall (.ifAllZero []))
  matches .ok (some false)

end Tests.Ix.Kernel.QuickDefEq
