import Tests.Ix.Kernel.Reader
import IxCK.Kernel.Admission.UniformTier

/-! # Uniform byte admission and installed terms

The input order names members by their physical projection positions. The
logical fold visits dependencies first. Each edit to a record is made before
BLAKE3 readdressing, including all its consumers. -/

open Ix.Kernel
open Tests.Ix.Kernel.Authentic (Rekeyed rekey)
open Tests.Ix.Kernel.Reader

namespace Tests.Ix.Kernel.UniformFidelity

private abbrev Records := List (Address × Ixon.Constant)

private def input (records : Records) : Rekeyed :=
  rekey Address.blake3Pure records []

private def keyAt (r : Rekeyed) (id : UInt8) : Key .anon := .id (r.rename (address id))

private def binding (r : Rekeyed) : Admission.Binding :=
  let bytes := (renameTable r builtinTable).toBytes
  ⟨Address.blake3Pure bytes, bytes⟩

private def logical (r : Rekeyed) : Except Admission.Error (Env .anon) :=
  Admission.checkUniformWith Address.blake3Pure (binding r) builtinPre limits
    r.encoded r.blobs (fun _ => none)

private def tiered (r : Rekeyed) : Except Admission.TierError Admission.UniformTierResult :=
  Admission.checkUniformTieredUsing (fun t =>
      if t.toBytes == (binding r).bytes then .ok builtinPre else .error "unexpected binding")
    Address.blake3Pure (binding r) limits r.encoded r.blobs (fun _ => none)

private def natType : Expr .anon := .const (.role .nat) []
private def zero : Expr .anon := .const (.role .natZero) []

private def ab (v : Ixon.Expr := lam (ref 0) (var 0)) : Rekeyed :=
  input (abFixture (abBlock v))

private def withRec (rc : Ixon.Constant) : Records :=
  twoFixture.map fun (k, c) => (k, if k == address 24 then rc else c)

private def swappedRules : Ixon.Constant :=
  match twoRec.info with
  | .recr r => { twoRec with info := .recr { r with rules := r.rules.reverse } }
  | _ => twoRec

private def swappedRefs : Ixon.Constant :=
  { twoRec with refs := #[address 21, address 23, address 22] }

private def tierRecord (value : Ixon.Expr) : Ixon.Constant :=
  defn .defn (ref 0) value [nat, address 101] (safety := .part)

/-- Physical slot zero is b, whose value depends on a at slot one.
The final environment stores the most recently installed declaration first. -/
private def hasDefinitions (r : Rekeyed) (env : Env .anon) (body : Expr .anon) : Bool :=
  let a := keyAt r 102
  let b := keyAt r 101
  let eqn := keyAt r 103
  let ar : ConstantInfo .anon := .defnInfo
    ⟨a, [], .forallE natType natType .leanNever⟩ (.lam natType body .leanNever) (.regular 1)
  let br : ConstantInfo .anon := .defnInfo
    ⟨b, [], natType⟩ (.app (.const a []) zero) (.regular 2)
  let ty := Expr.mkAppN (.const (.role .eq) [.succ .zero]) [natType, .const b [], zero]
  let proof := Expr.mkAppN (.const (.role .eqRefl) [.succ .zero]) [natType, zero]
  let th : ConstantInfo .anon := .thmInfo ⟨eqn, [], ty⟩ proof
  env.find? a == some ar && env.find? b == some br && env.find? eqn == some th &&
    env.consts.take 3 == [th, br, ar]

#guard
  let r := ab
  match logical r with
  | .ok env => hasDefinitions r env (.bvar 0)
  | .error _ => false

-- The replacement still computes zero on zero. The proof is unchanged at
-- source, but all three authenticated addresses must follow the new value.
#guard
  let changed := ab (lam (ref 0) (ref 1))
  match logical changed with
  | .ok env =>
    [101, 102, 103].all (fun i => keyAt changed i != keyAt ab i) &&
    hasDefinitions changed env zero
  | .error _ => false

#guard
  let bad := ab (lam (ref 0) (ref 0))
  match logical bad with
  | .error (.kernel (.invalid msg) i) =>
    i == builtinPre.ix.decls.size &&
    msg.render toString == s!"type mismatch in definition {keyAt bad 102}"
  | _ => false

private def twoRule (r : Rekeyed) (which : UInt8) (j : Nat) : RecRule .anon :=
  let two : Expr .anon := .const (keyAt r 21) []
  let motive : Expr .anon := .forallE two (.sort (.param 0)) .leanNever
  let m : BinderMeta := { pw := Level.zeronessOf (.param 0) }
  let left : Expr .anon := .app (.bvar 0) (.const (keyAt r 22) [])
  let right : Expr .anon := .app (.bvar 1) (.const (keyAt r 23) [])
  { ctor := keyAt r which, nfields := 0, ctorParams := 0, fire := .plain, paramsBlind := true
    rhs := .lam motive (.lam left (.lam right (.bvar j) m) m) m }

private def hasTwo (r : Rekeyed) (env : Env .anon) : Bool :=
  let two : Expr .anon := .const (keyAt r 21) []
  let left := keyAt r 22
  let right := keyAt r 23
  let recKey := keyAt r 24
  let motive : Expr .anon := .forallE two (.sort (.param 0)) .leanNever
  let m : BinderMeta := { pw := Level.zeronessOf (.param 0) }
  let recTy : Expr .anon := .forallE motive
    (.forallE (.app (.bvar 0) (.const left []))
      (.forallE (.app (.bvar 1) (.const right []))
        (.forallE two (.app (.bvar 3) (.bvar 0)) m) m) m) m
  let sz : Expr .anon := .app (.const (.role .natSucc) []) zero
  let val : Expr .anon := Expr.mkAppN (.const recKey [.succ .zero])
    [.lam two natType .leanNever, zero, sz, .const right []]
  let eqTy := Expr.mkAppN (.const (.role .eq) [.succ .zero]) [natType, val, sz]
  let proof := Expr.mkAppN (.const (.role .eqRefl) [.succ .zero]) [natType, sz]
  let th := keyAt r 25
  let head : ConstantVal .anon := ⟨keyAt r 21, [], .sort (.succ (.succ .zero))⟩
  (env.find? head.name).any (fun | .indInfo cv _ => cv == head | _ => false) &&
    env.find? left == some (.ctorInfo ⟨left, [], two⟩ 0 0) &&
    env.find? right == some (.ctorInfo ⟨right, [], two⟩ 0 0) &&
    env.find? recKey == some (.recInfo ⟨recKey, [0], recTy⟩ 3 3
      [twoRule r 22 1, twoRule r 23 0]) &&
    env.find? th == some (.thmInfo ⟨th, [], eqTy⟩ proof)

#guard
  let r := input twoFixture
  match logical r with
  | .ok env => hasTwo r env
  | .error _ => false

/-- The wire stores only field counts and bodies. Swapping the derived keys
after decoding isolates the check at the declaration boundary. -/
private def swapKeys (key : Key .anon) : ConstantInfo .anon → ConstantInfo .anon
  | .recInfo cv i p [l, r] =>
    if cv.name == key then .recInfo cv i p [{ l with ctor := r.ctor }, { r with ctor := l.ctor }]
    else .recInfo cv i p [l, r]
  | ci => ci

#guard Id.run do
  let r := input twoFixture
  let .ok (ev, ds) := Admission.prepareUniformWith Address.blake3Pure (binding r)
    builtinPre limits r.encoded r.blobs (fun _ => none) | return false
  let .ok env := Cached.checkDeclsStored .verified .strict ev ds limits.fold | return false
  let changed := ds.map fun (d, rs) => match d with
    | .indDecl block n => (Declaration.indDecl (block.map (swapKeys (keyAt r 24))) n, rs)
    | _ => (d, rs)
  let .error (.invalid msg, pos) :=
    Cached.checkDeclsStored .verified .strict ev changed limits.fold | return false
  return hasTwo r env && pos == builtinPre.ix.decls.size &&
    msg.render toString == "recursor: the stored recursor's rule count, constructor key or field count is not the generated one"

/- A second, byte-distinct recursor for the same motive is lowered separately.
Neither host entry can discard its recursor-only declaration. -/
#guard
  let r := input (twoFixture.take 5 ++ [(address 26, twoRecTwin)])
  keyAt r 24 != keyAt r 26 &&
  match logical r, tiered r with
  | .error (.kernel (.notImplemented _) i), .error (.entry (.kernel (.notImplemented _) j)) =>
    i == builtinPre.ix.decls.size + 1 && j == i
  | _, _ => false

/- With no earlier recursors, the shared record supplies both families.
Adding one or both earlier recursors makes the corresponding members twins.
A mixed record also supplies a third family before its twin declarations. -/
#guard [true, false].all fun pureRec =>
  [0, 1, 2].all fun earlier =>
    let cs := (Tests.Ix.Kernel.ReaderTwinFamilies.records pureRec earlier).toList
    let binding : Admission.Binding :=
      ⟨Address.blake3Pure builtinTable.toBytes, builtinTable.toBytes⟩
    match Admission.checkUniformWith Address.blake3Pure binding builtinPre limits
        (encode cs) [] (fun _ => none) with
    | .ok _ => earlier == 0
    | .error (.kernel (.notImplemented msg) i) =>
      earlier != 0 && i == builtinPre.ix.decls.size + (if pureRec then 2 else 3) &&
        (msg.render toString).endsWith "shape not recognised"
    | _ => false

private def recursorRefusal : Admission.Error → Bool
  | .kernel (.invalid msg) i =>
    i == builtinPre.ix.decls.size &&
    msg.render toString == "recursor: the stored recursor is not Lean's for the generated one"
  | _ => false

private def rejectsRecursor (rc : Ixon.Constant) : Bool :=
  let changed := input (withRec rc)
  keyAt changed 24 != keyAt (input twoFixture) 24 &&
  keyAt changed 25 != keyAt (input twoFixture) 25 &&
  match logical changed with
  | .error err => recursorRefusal err
  | .ok _ => false

#guard rejectsRecursor swappedRules
#guard rejectsRecursor swappedRefs

/-- The tier declaration uses the logical b as its value and remains
absent from the logical environment. Its position is in the unpartitioned input. -/
private def tierInput (value : Ixon.Expr) : Rekeyed :=
  input (abFixture ++ [(address 104, tierRecord value)])

#guard
  let r := tierInput (ref 1)
  match tiered r with
  | .ok (env, [t]) =>
    hasDefinitions r env (.bvar 0) && (env.find? (keyAt r 104)).isNone &&
    t.cv == ⟨keyAt r 104, [], natType⟩ && t.safety == .part
  | _ => false

#guard match tiered (tierInput (ref 2)) with
  | .error (.read i (.malformed msg)) => i == abFixture.length && msg == "reference index is out of bounds"
  | _ => false

-- A logical definition cannot use a typing-only declaration.
#guard
  let dependent := defn .defn (ref 0) (ref 1) [nat, address 104]
  let r := input (abFixture ++ [(address 104, tierRecord (ref 1)), (address 105, dependent)])
  match tiered r with
  | .error (.fence a b) => a == r.rename (address 105) && b == r.rename (address 104)
  | _ => false

/-- A tier sibling before the family keeps its physical position while
the recursor comparison uses the logical fold's position. -/
private def twoTier (rc : Ixon.Constant) : Rekeyed :=
  let sibling := defn .defn (ref 0) (ref 1) [address 21, address 23] (safety := .part)
  input ((address 26, sibling) :: withRec rc)

#guard
  let r := twoTier twoRec
  match tiered r with
  | .ok (env, [t]) =>
    hasTwo r env && (env.find? (keyAt r 26)).isNone && t.safety == .part &&
    t.cv == ⟨keyAt r 26, [], .const (keyAt r 21) []⟩
  | _ => false

#guard [swappedRules, swappedRefs].all fun rc =>
  match tiered (twoTier rc) with
  | .error (.entry err) => recursorRefusal err
  | _ => false

end Tests.Ix.Kernel.UniformFidelity
