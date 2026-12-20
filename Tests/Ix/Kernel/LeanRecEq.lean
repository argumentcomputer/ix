import IxCK.Kernel.Inductives.LeanRecEq
import IxCK.Kernel.Ixon.Prelude
import IxCK.Kernel.Admission
import Blake3.Pure

/-! # The stored-recursor comparison, unit fixtures

`Ix.Kernel.Semantics.leanRecEq` on hand-built recursors, in an address mode (`.anon`: keys are
content addresses, a wrapper is identified by its binding, each layer may be kept or
consumed) and in Source mode (`.source`: keys are Lean names, consumption by name is
mandatory). Each fixture names the Lean declaration it stands for; Lean v4.34.1's verdict on
that declaration, or on its block with the stated recursor, is in the fixture's comment.

The wrapper addresses are recomputed from the Lean-to-Ixon encoding at one
level parameter, with the identity as value and every binder datum `never`.
The `autoParam` record also references the export's `Lean.Syntax` record.
-/

namespace LeanRecEqTest

open Ix.Kernel (Expr Key Level ConstantInfo ConstantVal BinderMeta Mode Env)
open Ix.Kernel.Semantics
open Ix.Kernel (Role RoleTable specVersion)
open Ix.Kernel.Reader (defaultTable bindingsOf keyOfAddress Store)

/-! ## Wrapper addresses -/

def wrapperRecord (typ value : Ixon.Expr) (refs : Array Address := #[]) : Ixon.Constant :=
  let blk := fun (i : UInt64) (n : Nat) =>
    (⟨false, i, 0, Array.replicate n (.never {})⟩ : Ixon.BinderBlock)
  ⟨.defn ⟨.defn, .safe, {}, 1, typ, value⟩, #[], refs, #[.var 0],
    #[blk 0 (piDepth typ), blk 1 (piDepth typ)]⟩
where
  piDepth : Ixon.Expr → Nat
    | .all _ b => piDepth b + 1
    | _ => 0

private def wrapperAddress (c : Ixon.Constant) : Address :=
  ⟨(Blake3.Pure.hash (Ixon.serConstant c)).val⟩

private def defaultKey (r : Role) := defaultTable.toOption.bind (·.addressOf? r)

-- `outParam.{u} (α : Sort u) : Sort u := α`
#guard some (wrapperAddress (wrapperRecord (.all (.sort 0) (.sort 0)) (.lam (.sort 0) (.var 0)))) ==
  defaultKey .outParam
-- `optParam.{u} (α : Sort u) (default : α) : Sort u := α`
#guard some (wrapperAddress (wrapperRecord (.all (.sort 0) (.all (.var 0) (.sort 0)))
  (.lam (.sort 0) (.lam (.var 0) (.var 1))))) == defaultKey .optParam

private def syntaxAddress (syntaxBlock : String) : Option Address := do
  let block ← Address.fromString syntaxBlock
  let proj : Ixon.Constant := ⟨.iPrj ⟨0, block⟩, #[], #[], #[], #[]⟩
  return ⟨(Blake3.Pure.hash (Ixon.serConstant proj)).val⟩

private def autoParamRecord (syntaxBlock : String) : Option Ixon.Constant := do
  let ref ← syntaxAddress syntaxBlock
  return wrapperRecord (.all (.sort 0) (.all (.ref 0 #[]) (.sort 0)))
    (.lam (.sort 0) (.lam (.ref 0 #[]) (.var 1))) #[ref]

private def syntax434 := "754809de8fcd3566154b6e8efdecafd946109e34b75b4ef9c57a848648699696"
private def syntax435 := "25e75c8c41e77b393ff8abebb81877f1eb84873637e7637c599c5d87b515c5a7"

#guard (autoParamRecord syntax434).map wrapperAddress == defaultKey .autoParam
#guard (autoParamRecord syntax435).map wrapperAddress ==
  Address.fromString "71ebe5448c1ddba0b67657116513824604425dadc8f5585812fc6af7e6189191"

/-! ## Builders -/

/-- The keys a fixture names. -/
structure Keys (md : Mode) where
  opt : Key md
  out : Key md
  /-- a user identity `def W (α : Type) : Type := α` -/
  user : Key md
  /-- a user `def MyOut (α : Sort u) : Sort u := α`: `outParam`'s content -/
  myOut : Key md
  nat : Key md
  zero : Key md
  S : Key md
  Smk : Key md
  Srec : Key md

def addr (t : UInt8) : Address := ⟨⟨Array.replicate 32 t⟩⟩

def anonKeys : Keys .anon :=
  { opt := .role .optParam, out := .role .outParam, user := .id (addr 1),
    myOut := .role .outParam, nat := .id (addr 2), zero := .id (addr 3), S := .id (addr 4),
    Smk := .id (addr 5), Srec := .id (addr 6) }

def nm (s : String) : Key .source := .id (Ix.Kernel.Role.topName s)

def srcKeys : Keys .source :=
  { opt := nm "optParam", out := nm "outParam", user := nm "W", myOut := nm "MyOut",
    nat := nm "Nat", zero := nm "Nat.zero", S := nm "S", Smk := nm "S.mk", Srec := nm "S.rec" }

section
variable {md : Mode} (K : Keys md)

def bm : BinderMeta := BinderMeta.leanNever
def pi (t b : Expr md) : Expr md := .forallE t b bm
def lam (t b : Expr md) : Expr md := .lam t b bm
def l1 : Level := .succ .zero
def u : Level := .param 0
def nat : Expr md := .const K.nat []
def zero : Expr md := .const K.zero []
def S : Expr md := .const K.S []
def Smk : Expr md := .const K.Smk []
/-- `optParam Nat 0` -/
def optNat : Expr md := .app (.app (.const K.opt [l1]) (nat K)) (zero K)
/-- `outParam Nat` -/
def outNat : Expr md := .app (.const K.out [l1]) (nat K)

/-- The identity wrappers at their keys, and the user's identity `W`; `badOpt` stores
`optParam` as `λ α d, d`, not the identity. -/
def env (badOpt : Bool := false) : Env md :=
  let s0 : Expr md := .sort u
  ⟨[.defnInfo ⟨K.out, [0], pi s0 s0⟩ (lam s0 (.bvar 0)) .abbrev,
    .defnInfo ⟨K.opt, [0], pi s0 (pi (.bvar 0) s0)⟩
      (if badOpt then lam s0 (lam (.bvar 0) (.bvar 0)) else lam s0 (lam (.bvar 0) (.bvar 1)))
      .abbrev,
    .defnInfo ⟨K.user, [], pi (.sort l1) (.sort l1)⟩ (lam (.sort l1) (.bvar 0)) .abbrev]⟩

/-- `S | mk (x : fd)`: the recursor type, with the field's domain `fd` in the minor premise,
and the rule `λ motive mk x, mk x` with `fdR` at `x`. -/
def fieldTy (fd : Expr md) (s : Level := u) : Expr md :=
  let motTy := pi (S K) (.sort s)
  let mkTy := pi fd (.app (.bvar 1) (.app (Smk K) (.bvar 0)))
  pi motTy (pi mkTy (pi (S K) (.app (.bvar 2) (.bvar 0))))

def fieldRule (fd fdR : Expr md) : Expr md :=
  let motTy := pi (S K) (.sort u)
  let mkTy := pi fd (.app (.bvar 1) (.app (Smk K) (.bvar 0)))
  lam motTy (lam mkTy (lam fdR (.app (.bvar 1) (.bvar 0))))

def fieldShape : LeanRecShape := { nP := 0, slots := [none, some 0], rules := [(1, 1)] }

/-- `class C (α : pd) where x : α`, with `S` as `C`: the recursor type and rule, the
parameter's domain `pd` in the type and `pdR` in the rule. -/
def paramTy (pd : Expr md) : Expr md :=
  let motTy := pi (.app (S K) (.bvar 0)) (.sort u)
  let mkTy := pi (.bvar 1) (.app (.bvar 1) (.app (.app (Smk K) (.bvar 2)) (.bvar 0)))
  pi pd (pi motTy (pi mkTy (pi (.app (S K) (.bvar 2)) (.app (.bvar 2) (.bvar 0)))))

def paramRule (pdR : Expr md) : Expr md :=
  let motTy := pi (.app (S K) (.bvar 0)) (.sort u)
  let mkTy := pi (.bvar 1) (.app (.bvar 1) (.app (.app (Smk K) (.bvar 2)) (.bvar 0)))
  lam pdR (lam motTy (lam mkTy (lam (.bvar 2) (.app (.bvar 1) (.bvar 0)))))

def paramShape : LeanRecShape := { nP := 1, slots := [none, some 0], rules := [(1, 1)] }

/-- `S | mk (f : fd → S)`: the minor premise's inductive hypothesis has the binder `x : xd`. -/
def reflTy (fd xd : Expr md) : Expr md :=
  let motTy := pi (S K) (.sort u)
  let mkTy := pi (pi fd (S K))
    (pi (pi xd (.app (.bvar 2) (.app (.bvar 1) (.bvar 0))))
      (.app (.bvar 2) (.app (Smk K) (.bvar 1))))
  pi motTy (pi mkTy (pi (S K) (.app (.bvar 2) (.bvar 0))))

def reflRule (fd xd : Expr md) (xdM : Expr md := xd) : Expr md :=
  let motTy := pi (S K) (.sort u)
  let mkTy := pi (pi fd (S K))
    (pi (pi xdM (.app (.bvar 2) (.app (.bvar 1) (.bvar 0))))
      (.app (.bvar 2) (.app (Smk K) (.bvar 1))))
  let call := Expr.app (.app (.app (.const K.Srec [u]) (.bvar 3)) (.bvar 2))
    (.app (.bvar 1) (.bvar 0))
  lam motTy (lam mkTy (lam (pi fd (S K)) (.app (.app (.bvar 1) (.bvar 0)) (lam xd call))))

def reflShape : LeanRecShape := { nP := 0, slots := [none, some 1], rules := [(1, 1)] }

/-- The verdict: `none` when accepted, the failure otherwise. -/
def run (e : Env md) (sh : LeanRecShape) (gTy gR dTy dR : Expr md) : Option LeanRecFail :=
  match leanRecEq e.find? [0] sh gTy [gR] dTy [dR] with
  | .ok _ => none
  | .error f => some f

/-- A field fixture: generated domain `g`, stored domains `d` (type) and `dR` (rule). -/
def field (g d dR : Expr md) (e : Env md := env K) : Option LeanRecFail :=
  run e fieldShape (fieldTy K g) (fieldRule K g g) (fieldTy K d) (fieldRule K d dR)

def param (g d dR : Expr md) : Option LeanRecFail :=
  run (env K) paramShape (paramTy K g) (paramRule K g) (paramTy K d) (paramRule K dR)

end

abbrev A := anonKeys
abbrev N := srcKeys

/-! ## Address mode -/

/-- The generated domain uses the two-argument wrapper. The stored
recursor consumes it in both the minor premise and its corresponding rule. -/
private def autoField (syntaxBlock : String) (bad := false)
    (bindAs : Option Role := some .autoParam) : Option (Option LeanRecFail) := do
  let record ← autoParamRecord syntaxBlock
  let address := wrapperAddress record
  let table : RoleTable := ⟨specVersion, (bindAs.toList.map (·, address)).toArray, #[]⟩
  let bytes := table.toBytes
  let hash := fun bs => (⟨(Blake3.Pure.hash bs).val⟩ : Address)
  let admitted ← (Ix.Kernel.Admission.admitBinding hash ⟨hash bytes, bytes⟩).toOption
  let store : Store := fun a => if a == address then some record else none
  let key ← keyOfAddress (md := .anon) store (bindingsOf store admitted) address
  let ref ← syntaxAddress syntaxBlock
  let syn : Expr .anon := .const (.id ref) []
  let decl : ConstantInfo .anon :=
    .defnInfo ⟨key, [0], pi (.sort u) (pi syn (.sort u))⟩
      (lam (.sort u) (lam syn (.bvar (if bad then 0 else 1)))) .abbrev
  let dom := Expr.app (.app (.const key [l1]) (nat A)) (.const (.id (addr 7)) [])
  return field A dom (nat A) (nat A) ⟨[decl]⟩

#guard autoField syntax434 == some none
#guard autoField syntax434 true == some (some .shape)
#guard autoField syntax435 == some none
#guard autoField syntax435 true == some (some .shape)
#guard autoField syntax435 (bindAs := none) == some (some .differ)
#guard autoField syntax434 (bindAs := none) == some (some .differ)
#guard autoField syntax435 (bindAs := some .outParam) == some (some .differ)

-- `wrap/field_opt` (`structure S where mk (n : optParam Nat 0)`; Lean accepts, its recursor
-- consumes): the consumed form is accepted
#guard field A (optNat A) (nat A) (nat A) == none
-- `wrap/flatorder_kept` (`mk (x : Lean.Order.FlatOrder 0)`, `optParam`'s address; Lean
-- accepts and keeps it): the kept form is accepted
#guard field A (optNat A) (optNat A) (optNat A) == none
-- `wrap/alias_out_kept` (`def MyOut (α : Sort u) : Sort u := α`, `class C (α : MyOut Type)`;
-- Lean accepts and keeps `MyOut`, which has `outParam`'s address)
#guard param A (.app (.const A.myOut [.succ l1]) (.sort l1)) (.app (.const A.myOut [.succ l1]) (.sort l1))
  (.app (.const A.myOut [.succ l1]) (.sort l1)) == none
-- `wrap/param_out` (`class C (α : outParam Type)`; Lean accepts, consumed)
#guard param A (.app (.const A.out [.succ l1]) (.sort l1)) (.sort l1) (.sort l1) == none
-- `wrap/nested_layers` (`mk (x : optParam (outParam Nat) 0)`; Lean consumes both): every
-- depth is some source's bytes at these addresses
#guard field A (.app (.app (.const A.opt [l1]) (outNat A)) (zero A)) (nat A) (nat A) == none
#guard field A (.app (.app (.const A.opt [l1]) (outNat A)) (zero A)) (outNat A) (outNat A) == none
-- `wrap/user_identity_consumed` (`def W (α : Type) : Type := α`, `mk (x : W Nat)`, recursor
-- with `W` consumed; Lean rejects): `W` is not at a pinned address
#guard field A (.app (.const A.user []) (nat A)) (nat A) (nat A) == some .differ
#guard field A (.app (.const A.user []) (nat A)) (.app (.const A.user []) (nat A))
  (.app (.const A.user []) (nat A)) == none
-- `wrap/below_head` (`mk (f : Nat → optParam Nat 0)`, recursor with the inner `optParam`
-- consumed; Lean rejects)
#guard field A (pi (nat A) (optNat A)) (pi (nat A) (nat A)) (pi (nat A) (nat A)) == some .differ
-- `wrap/rule_mismatch` (`wrap/field_opt`'s recursor, its type consumed and its rule's `λ` over
-- `n` kept; Lean rejects), and the reverse
#guard field A (optNat A) (nat A) (optNat A) == some .differ
#guard field A (optNat A) (optNat A) (nat A) == some .differ
-- `wrap/arity` (a wrapper applied past its arity is not consumed, as `isAppOfArity`)
#guard field A (.app (optNat A) (zero A)) (.app (nat A) (zero A)) (.app (nat A) (zero A))
  == some .differ
-- `wrap/not_identity` (`optParam` stored as `λ α d, d`): a consumption declines; the kept
-- form needs no consumption
#guard field A (optNat A) (nat A) (nat A) (env A (badOpt := true)) == some .shape
#guard field A (optNat A) (optNat A) (optNat A) (env A (badOpt := true)) == none
-- `wrap/reflexive_binder` (`mk : ((x : optParam Nat 0) → S) → S`; Lean accepts: the field is
-- kept, a Π, and the hypothesis's binder is consumed)
#guard run (env A) reflShape (reflTy A (optNat A) (optNat A)) (reflRule A (optNat A) (optNat A))
  (reflTy A (optNat A) (nat A)) (reflRule A (optNat A) (nat A)) == none
-- the field's own Π binder is not a consumption position
#guard run (env A) reflShape (reflTy A (optNat A) (optNat A)) (reflRule A (optNat A) (optNat A))
  (reflTy A (nat A) (nat A)) (reflRule A (nat A) (nat A)) == some .differ
-- the hypothesis consumed in the type and kept in the rule's `λ`
#guard run (env A) reflShape (reflTy A (optNat A) (optNat A)) (reflRule A (optNat A) (optNat A))
  (reflTy A (optNat A) (nat A)) (reflRule A (optNat A) (optNat A)) == some .differ

-- the hypothesis consumed in the type and kept in the rule's minor premise binder
#guard run (env A) reflShape (reflTy A (optNat A) (optNat A)) (reflRule A (optNat A) (optNat A))
  (reflTy A (optNat A) (nat A)) (reflRule A (optNat A) (nat A) (optNat A)) == some .differ
-- `wrap/nested_kept_outer` (`wrap/nested_layers`'s recursor with `optParam` kept and the
-- `outParam` below it consumed; Lean consumes from the head only, so it rejects)
#guard field A (.app (.app (.const A.opt [l1]) (outNat A)) (zero A)) (optNat A) (optNat A)
  == some .differ

/-! ## Source mode -/

-- `wrap/field_opt`: consumed, accepted
#guard field N (optNat N) (nat N) (nat N) == none
-- `wrap/kept_where_consumed` (`wrap/param_out`'s recursor with `outParam` kept; Lean rejects:
-- consumption by name is mandatory)
#guard param N (.app (.const N.out [.succ l1]) (.sort l1)) (.app (.const N.out [.succ l1]) (.sort l1))
  (.app (.const N.out [.succ l1]) (.sort l1)) == some .differ
#guard param N (.app (.const N.out [.succ l1]) (.sort l1)) (.sort l1) (.sort l1) == none
-- `MyOut` is not one of Lean's names: kept, and only kept
#guard param N (.app (.const N.myOut [.succ l1]) (.sort l1)) (.app (.const N.myOut [.succ l1]) (.sort l1))
  (.app (.const N.myOut [.succ l1]) (.sort l1)) == none
#guard param N (.app (.const N.myOut [.succ l1]) (.sort l1)) (.sort l1) (.sort l1) == some .differ
-- `wrap/nested_layers`: only the full consumption
#guard field N (.app (.app (.const N.opt [l1]) (outNat N)) (zero N)) (nat N) (nat N) == none
#guard field N (.app (.app (.const N.opt [l1]) (outNat N)) (zero N)) (outNat N) (outNat N)
  == some .differ
-- `wrap/user_identity_consumed`
#guard field N (.app (.const N.user []) (nat N)) (nat N) (nat N) == some .differ
-- `wrap/not_identity`: Lean consumes by name; IxCK cannot read it, so it declines
#guard field N (optNat N) (nat N) (nat N) (env N (badOpt := true)) == some .shape
#guard field N (optNat N) (optNat N) (optNat N) (env N (badOpt := true)) == some .shape
-- `wrap/reflexive_binder`
#guard run (env N) reflShape (reflTy N (optNat N) (optNat N)) (reflRule N (optNat N) (optNat N))
  (reflTy N (optNat N) (nat N)) (reflRule N (optNat N) (nat N)) == none

/-! ## What is built -/

/-- The generated recursor with its motive binder's datum `ifAllZero []`. -/
def gZ : Expr .anon :=
  match fieldTy A (optNat A) with
  | .forallE t b _ => .forallE t b { pw := .ifAllZero [] }
  | e => e

-- the built type: the stored terms (the field consumed), the generated binder data
#guard match leanRecEq (env A).find? [0] fieldShape gZ [fieldRule A (optNat A) (optNat A)]
    (fieldTy A (nat A)) [fieldRule A (nat A) (nat A)] with
  | .ok (.forallE t b m, [r]) =>
    m.pw == .ifAllZero [] && Expr.forallE t b bm == fieldTy A (nat A) && r == fieldRule A (nat A) (nat A)
  | _ => false
-- levels: an equivalent spelling is accepted and kept as stored; a level naming a parameter the
-- recursor does not have declines
#guard match leanRecEq (env A).find? [0] fieldShape (fieldTy A (nat A)) [fieldRule A (nat A) (nat A)]
    (fieldTy A (nat A) (.max u u)) [fieldRule A (nat A) (nat A)] with
  | .ok (ty, _) => ty == fieldTy A (nat A) (.max u u)
  | _ => false
#guard run (env A) fieldShape (fieldTy A (nat A)) (fieldRule A (nat A) (nat A))
  (fieldTy A (nat A) (.max u (.imax (.param 5) .zero))) (fieldRule A (nat A) (nat A)) == some .undecided
-- a stored `let` differs
#guard run (env A) fieldShape (fieldTy A (nat A)) (fieldRule A (nat A) (nat A))
  (fieldTy A (nat A)) (.letE (nat A) (zero A) (fieldRule A (nat A) (nat A)) { nonDep := false }) == some .differ

end LeanRecEqTest
