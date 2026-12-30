import LSpec
import IxCK.Kernel.Ixon.Shape

namespace Tests.Ix.Kernel.ReaderShape

open _root_.Ix.Kernel _root_.Ix.Kernel.Reader.Shape

private def ty : Ixon.Expr := .sort 0

private def recursor (body : Ixon.Expr) : Ixon.Recursor :=
  { k := false, isUnsafe := false, lvls := 1, params := 0, indices := 0,
    motives := 1, minors := 0,
    typ := .all (.all (.ref 0 #[]) (.sort 1)) (.all (.ref 0 #[]) body), rules := #[] }

private def record (r : Ixon.Recursor) (entries : Array Ixon.Expr := #[]) : Ixon.Constant :=
  ⟨.recr r, entries, #[], #[], #[]⟩

private def plain := recursor (.app (.var 1) (.var 0))
private def wrapped := recursor
  (.leanLet true (.ref 1 #[]) (.ref 2 #[]) (.app (.var 2) (.var 1)))
private def shared := recursor (.share 2)

private def indexedMotive (wrapped : Bool) : Ixon.Recursor :=
  let tail : Ixon.Expr := if wrapped then
    .leanLet true (.ref 1 #[]) (.ref 2 #[])
      (.all (.app (.ref 0 #[]) (.var 1)) (.sort 1))
    else .all (.app (.ref 0 #[]) (.var 0)) (.sort 1)
  { plain with
    indices := 1
    typ := .all (.all (.ref 1 #[]) tail)
      (.all (.ref 1 #[]) (.all (.app (.ref 0 #[]) (.var 0))
        (.app (.app (.var 2) (.var 1)) (.var 0)))) }

def suite : LSpec.Spec := do
  -- A free variable substituted under a binder must be lifted.
  itBool "free variable substituted under binder is lifted"
    (convert #[] (.leanLet false ty (.var 0) (.all ty (.var 1))) ==
      some (.forallE (.sort .zero) (.bvar 1) BinderMeta.leanNever))
  -- The inserted value must not be captured by a different, inner let.
  itBool "inserted value is not captured by inner let"
    (convert #[] (.leanLet false ty (.var 0)
      (.leanLet false ty (.var 0) (.app (.var 1) (.var 2)))) ==
      some (.app (.bvar 0) (.bvar 0)))
  -- A bound variable above the removed let is decremented.
  itBool "bound variable above removed let is decremented"
    (convert #[] (.leanLet true ty (.nat 0) (.app (.var 2) (.var 1))) ==
      some (.app (.bvar 1) (.bvar 0)))
  -- Reference and recursive-member markers remain disjoint.
  itBool "head recognizes refKey"
    (head 20 (.const (refKey 7) []) == some (.ref 7))
  itBool "head recognizes recurKey"
    (head 20 (.const (recurKey 7) []) == some (.recur 7))
  -- Entries can refer only to earlier entries, with the same raw binder context.
  itBool "sharing resolves earlier entries"
    (sharing #[.var 0, .share 0, .leanLet false ty (.share 1) (.var 0)] ==
      #[some (.bvar 0), some (.bvar 0), some (.bvar 0)])
  itBool "sharing rejects forward share reference"
    (sharing #[.share 1, .var 0] == #[none, some (.bvar 0)])
  itBool "sharing rejects self share reference"
    (sharing #[.share 0] == #[none])
  itBool "convert resolves valid sharing entry after invalid one"
    (convert (sharing #[.share 0, .ref 3 #[]]) (.share 1) ==
      some (.const (refKey 3) []))
  itBool "analyse plain recursor"
    (analyse 20 (record plain) plain == some (0, #[.ref 0], .ref 0))
  itBool "analyse let-wrapped recursor"
    (analyse 20 (record wrapped) wrapped == some (0, #[.ref 0], .ref 0))
  itBool "analyse shared recursor"
    (analyse 20 (record shared
      #[.app (.var 2) (.var 1), .leanLet true ty (.nat 0) (.share 0), .share 1]) shared ==
      some (0, #[.ref 0], .ref 0))
  -- The general shape view also exposes a carrier hidden under a motive let.
  itBool "analyse indexedMotive unwrapped"
    (analyse 20 (record (indexedMotive false)) (indexedMotive false) ==
      some (0, #[.ref 0], .ref 0))
  itBool "analyse indexedMotive wrapped"
    (analyse 20 (record (indexedMotive true)) (indexedMotive true) ==
      some (0, #[.ref 0], .ref 0))

end Tests.Ix.Kernel.ReaderShape
