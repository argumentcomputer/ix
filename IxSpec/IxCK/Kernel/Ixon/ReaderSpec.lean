import IxCK.Kernel.Ixon.Reader
import IxCK.Kernel.Ingress.Records

/-! # Ixon reader specification relations (`StreamRead`, `SingletonRead`)

Extracted from `IxCK/Kernel/Ixon/ReaderSpec.lean` (definitions only). -/

namespace Ix.Kernel.Reader

open Ix.Kernel (ConstRef)

/-- The declarations `readRecords` produces, record by record: each record is
read against the state the records before it left (`State.commit`), and the
output is the records' declarations in order. -/
inductive StreamRead (cx : Ctx md) : State md → List (Address × Ixon.Constant) → State md → Array (CDecl md) → Prop where
  | nil {st : State md} : StreamRead cx st [] st #[]
  | cons {st st' : State md} {a : Address} {c : Ixon.Constant} {r : Read md}
      {rest : List (Address × Ixon.Constant)} {out : Array (CDecl md)}
      (read : readRecord cx st a c = .ok r)
      (tail : StreamRead cx (st.commit r) rest st' out) :
      StreamRead cx st ((a, c) :: rest) st' (r.decls ++ out)

/-- The level parameters of a singleton record's member, as `readRecord`
assigns them: one per universe variable, `[0, …, lvls - 1]`. -/
def singletonLps (lvls : UInt64) : List LevelParam :=
  List.range lvls.toNat

/-- The expression reader of a singleton definition record, as `readRecord`
builds it: `recur 0` is the record itself, and universe variable `i` is the
level parameter `i` (the definition's header does not enter). -/
def definitionReader (cx : Ctx md) (owner : Address) (c : Ixon.Constant) (_d : Ixon.Definition) :
    MemberReader md :=
  .mk' cx c id
    (fun i => if i == 0 then some (cx.memberKey (.member owner 0)) else none)

/-- The expression reader of a singleton axiom or quotient record, as
`readRecord` builds it (no `recur`). -/
def headerReader (cx : Ctx md) (c : Ixon.Constant) : MemberReader md :=
  .mk' cx c id (fun _ => none)

/-- The declaration a definition record's kind makes of its header `cv`, the
reading of its value `value`, and the projection rewrite's result
`rewritten`: a definition and a theorem carry the rewritten value where the
rewrite applies, an opaque the value as read. A definition's reducibility
hint is the host's or the height rule's; it is not part of the reading. -/
inductive DefinitionDecl (cv : CVal md) (value : CExpr md) (rewritten : Option (CExpr md)) :
    Ix.DefKind → CDecl md → Prop where
  | defn (hint : Ix.Kernel.ReducibilityHint) :
      DefinitionDecl cv value rewritten .defn (.defnDecl cv (rewritten.getD value) hint)
  | thm : DefinitionDecl cv value rewritten .thm (.thmDecl cv (rewritten.getD value))
  | opaq : DefinitionDecl cv value rewritten .opaq (.opaqueDecl cv value)

/-- Con-leche's quotient kind of an Ixon quotient record. -/
def quotKind : Ix.QuotKind → Ix.Kernel.QuotKind
  | .type => .type
  | .ctor => .ctor
  | .lift => .lift
  | .ind => .ind

/-- **The reading of a singleton record**: the declaration a `defn`, `axio`
or `quot` record contributes. It is stored under the record's key `key`
(`Ctx.memberKey (.member owner 0)`: its role's key, otherwise the input key
of its own address), with the record's level parameters and the reading of
its type; a definition or theorem also carries the reading of its value (or
its projection rewrite), an opaque its value as read. Unsafe axioms and
unsafe or partial definitions are never read (they decline). -/
inductive SingletonRead (cx : Ctx md) (st : State md) (owner : Address) (c : Ixon.Constant) :
    CDecl md → Prop where
  | defn {d : Ixon.Definition} {key : CName md} {ty value : CExpr md} {decl : CDecl md}
      (info : c.info = .defn d)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (definitionReader cx owner c d).read d.typ = .ok ty)
      (body : (definitionReader cx owner c d).read d.value = .ok value)
      (kind : DefinitionDecl ⟨key, singletonLps d.lvls, ty⟩ value
        (projRewrite st ⟨key, singletonLps d.lvls, ty⟩ value)
        d.kind decl) :
      SingletonRead cx st owner c decl
  | axio {ax : Ixon.Axiom} {key : CName md} {ty : CExpr md}
      (info : c.info = .axio ax) (safe : ax.isUnsafe = false)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (headerReader cx c).read ax.typ = .ok ty) :
      SingletonRead cx st owner c (.axiomDecl ⟨key, singletonLps ax.lvls, ty⟩)
  | quot {q : Ixon.Quotient} {key : CName md} {ty : CExpr md}
      (info : c.info = .quot q)
      (keyed : cx.memberKey (.member owner 0) = .ok key)
      (type : (headerReader cx c).read q.typ = .ok ty) :
      SingletonRead cx st owner c
        (.quotDecl (quotKind q.kind) ⟨key, singletonLps q.lvls, ty⟩)

/-- The singleton record kinds. -/
def isSingleton : Ixon.ConstantInfo → Bool
  | .defn _ | .axio _ | .quot _ => true
  | _ => false

end Ix.Kernel.Reader
