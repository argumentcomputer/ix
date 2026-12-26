import LSpec
import IxCK.Kernel.Admission.Theorems
import IxCK.Fixtures.Authentic
import Ix.Address.Admission
import Tests.Ix.Kernel.ReaderTwinFamilies
import Tests.Ix.Kernel.ReaderShape
import Tests.Ix.Kernel.ReaderResultLet
import Tests.Ix.Kernel.ReaderMotiveLet

/-! # Ixon records through the verified checker

End-to-end fixtures for `Ix.Kernel.Admission.checkBytes` at the admission
hash (BLAKE3): the fixtures are written with stand-in keys and re-keyed to
their BLAKE3 addresses before admission (`Tests.Ix.Kernel.Authentic.rekey`),
with role tables renamed and installed names spelled back in the stand-in
keys, so the expectations below are stated in the stand-ins. Canonical
record bytes are preflighted, authenticated, decoded, read by `Ix.Kernel.Reader`,
prepared with the Ixon prelude (`Eq`, `Nat`, `PUnit`, `Empty`, `False`, the
quotient package, `And`, `Bool`, from the compiled Init's own records) and
checked by `Ix.Kernel.Cached.checkDecls .verified`.

Positive: a definition and a definition over it with a theorem by delta, a
definition block stored out of dependency order with a theorem by delta
through both members, an
inductive with its separately stored recursor and an ι-reduction, a
structure with a projection function and a projection reduction, the
quotient's lift reduction, a Nat literal against its constructors, a String
literal against its `String.ofList` expansion (over test constants bound as
the string-literal support), a compiled block nested through a container
that is itself nested, whose auxiliary motives come with the container
family's instance before its head, and a compiled theorem
whose universe levels Ix's compiler stored in canonical form, which only the
Géran fallback of the level comparison equates (the `RatFunc.liftOn_def`
shape).

Negative: a block of another shape stored under the real `Eq`'s address is
refused, because the address is not its hash; a definition
block with an ill-typed member is rejected by the checker; a `partial` block
whose members call each other (the shape of Lean's `_unsafe_rec` companions)
declines with its safety, as a partial singleton does, and the same block
marked safe declines as mutually recursive; a definition of
the wrong shape bound to `Nat.add` is not accepted under that name (and is
accepted unbound); a copy of `Nat`'s contents at another address is not
named `Nat`; malformed tables, duplicate records (byte stage and reader)
and unsafe declarations; the role table's refusals (`RoleTable.check`, the
binding section's decoder, the admission of an unauthentic section). -/

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader
open Ix.Kernel.Admission
open Tests.Ix.Kernel.Authentic (rekey Rekeyed)

namespace Tests.Ix.Kernel.Reader

/-! ## Fixture builders -/

def address (tag : UInt8) : Address := ⟨⟨Array.replicate 64 tag⟩⟩

abbrev E := Ixon.Expr

def all (t b : E) : E := .leanAll t b
def lam (t b : E) : E := .leanLam t b
def apps (f : E) (as : List E) : E := as.foldl .app f
def ref (i : Nat) (us : List Nat := []) : E := .ref i.toUInt64 (us.toArray.map (·.toUInt64))
def recur (i : Nat) (us : List Nat := []) : E := .recur i.toUInt64 (us.toArray.map (·.toUInt64))
def var (i : Nat) : E := .var i.toUInt64
def sort (i : Nat) : E := .sort i.toUInt64

def one : Ixon.Univ := .succ .zero

def const (info : Ixon.ConstantInfo) (refs : List Address) (univs : List Ixon.Univ) : Ixon.Constant :=
  ⟨info, #[], refs.toArray, univs.toArray, #[]⟩

def defn (kind : Ix.DefKind) (typ value : E) (refs : List Address) (univs : List Ixon.Univ := [])
    (lvls : Nat := 0) (safety : Ix.DefinitionSafety := .safe) : Ixon.Constant :=
  const (.defn ⟨kind, safety, {}, lvls.toUInt64, typ, value⟩) refs univs

def iPrj (block : Address) (i : Nat := 0) : Ixon.Constant := const (.iPrj ⟨i.toUInt64, block⟩) [] []
def cPrj (block : Address) (c : Nat) (i : Nat := 0) : Ixon.Constant :=
  const (.cPrj ⟨i.toUInt64, c.toUInt64, block⟩) [] []

def limits : Ix.Kernel.Admission.Limits :=
  { maxRecords := 1024, maxBlobs := 1024, maxTotalBytes := 1 <<< 24,
    maxRecordBytes := 1 <<< 20, maxRecordUnivNodes := 1 <<< 16 }

def encode (cs : List (Address × Ixon.Constant)) : Ix.Kernel.Admission.Records :=
  cs.map fun (a, c) => (a, Ixon.serConstant c)

def builtinTable : Ix.Kernel.RoleTable := match defaultTable with | .ok t => t | .error _ => default
def builtinPre : Prelude .anon := match builtinPrelude with | .ok p => p | .error _ => default

/-- The admission hash: BLAKE3 (the Rust backend executes it). -/
def hash : ByteArray → Address := Address.admissionHash

/-- A fixture under its BLAKE3 keys. -/
def rekeyed (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) : Rekeyed :=
  rekey hash cs blobs

/-- A table's section, authenticated under the admission hash. -/
def bindingOf (t : Ix.Kernel.RoleTable) : Binding := ⟨hash t.toBytes, t.toBytes⟩

def builtinBinding : Binding := bindingOf builtinTable

/-- A role table over a fixture's stand-in keys, on its BLAKE3 keys. -/
def renameTable (r : Rekeyed) (t : Ix.Kernel.RoleTable) : Ix.Kernel.RoleTable :=
  { t with bound := t.bound.map fun (role, a) => (role, r.rename a) }

/-- The default table with some roles bound to other addresses. -/
def rebind (pairs : List (Ix.Kernel.Role × Address)) : Ix.Kernel.RoleTable :=
  { builtinTable with bound := builtinTable.bound.map fun (role, a) =>
      match pairs.find? (·.1 == role) with
      | some (_, a') => (role, a')
      | none => (role, a) }

/-- A key with a fixture's stand-in keys in place of its BLAKE3 keys. -/
def unrename (r : Rekeyed) : CName .anon → CName .anon
  | .id a => .id (r.original a)
  | .role ro => .role ro
  | .aux k d => .aux (unrename r k) d

def run (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := [])
    (table : Ix.Kernel.RoleTable := builtinTable) : Except Error (Ix.Kernel.Env .anon) :=
  let r := rekeyed cs blobs
  checkBytesWith hash (bindingOf (renameTable r table)) builtinPre limits r.encoded r.blobs

def accepts (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := [])
    (table : Ix.Kernel.RoleTable := builtinTable) : Bool :=
  (run cs blobs table).isOk

def namesOf (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := [])
    (table : Ix.Kernel.RoleTable := builtinTable) : List String :=
  match run cs blobs table with
  | .ok env => env.consts.map fun c => toString (unrename (rekeyed cs blobs) c.name)
  | .error _ => []

/-- How the input key of the record at `a` prints. -/
def idString (a : Address) : String := toString (Ix.Kernel.Key.id (md := .anon) a)

/-- The address the default table binds a role to (a prelude record). -/
def bound (r : Ix.Kernel.Role) : Address := (builtinTable.addressOf? r).getD (address 0)

/-- The reference a role's bound address denotes. -/
def boundRef (r : Ix.Kernel.Role) : Option (ConstRef Address) :=
  resolve (storeOf builtinPre.records) (bound r)

def eq := bound .eq
def eqRefl := bound .eqRefl
def nat := bound .nat
def natZero := bound .natZero
def natSucc := bound .natSucc
def quotMk := bound .quotMk
def quotLift := bound .quotLift

/-! ## The prelude and the tables -/

/-- **The committed prelude holds one recursor per block and motive** (as `buildIndex`
files them: the block of the first motive's carrier, and the motive the recursor
eliminates), and every recursor a role of the default table binds is one of them, at
the bound address (its record's, or its projection's). -/
def preludeRecursorsUnique : Except String Unit := do
  let recs ← preludeRecords
  let t ← defaultTable
  let store : Store := fun a => (recs.find? (·.1 == a)).map (·.2)
  let mut filed : Array (Address × Nat × Address) := #[]
  for (owner, c) in recs do
    for (j, r) in recursorMembers c do
      let some (m, carriers, _) := analyseRecursor store owner c r | continue
      let some (ConstRef.member b _) := carriers[0]? | continue
      if filed.any (fun (b', m', _) => b' == b && m' == m) then
        throw s!"two prelude recursors for block {b} at motive {m}"
      let prj : Ixon.Constant := ⟨.rPrj ⟨j.toUInt64, owner⟩, #[], #[], #[], #[]⟩
      let at_ := match c.info with
        | .recr _ => owner
        | _ => hash (Ixon.ser prj)
      filed := filed.push (b, m, at_)
  for (r, a) in t.bound do
    match store a with
    | some { info := .recr _, .. } | some { info := .rPrj _, .. } =>
      unless filed.any (·.2.2 == a) do
        throw s!"the recursor role {repr r} is bound to {a}, which is no filed prelude recursor"
    | _ => pure ()
  pure ()

/-! ## A definition, and one over it -/

def idNat : Ixon.Constant := defn .defn (all (ref 0) (ref 0)) (lam (ref 0) (var 0)) [nat]
def twoDef : Ixon.Constant :=
  defn .defn (ref 0) (.app (ref 1) (.app (ref 2) (.app (ref 2) (ref 3)))) [nat, address 10, natSucc, natZero]
/-- `two = Nat.succ (Nat.succ Nat.zero)`, by delta through `two` and `idNat`. -/
def twoEq : Ixon.Constant :=
  defn .thm (apps (ref 0 [0]) [ref 1, ref 2, .app (ref 3) (.app (ref 3) (ref 4))])
    (apps (ref 5 [0]) [ref 1, .app (ref 3) (.app (ref 3) (ref 4))])
    [eq, nat, address 11, natSucc, natZero, eqRefl] [one]

def definitions : List (Address × Ixon.Constant) :=
  [(address 10, idNat), (address 11, twoDef), (address 12, twoEq)]

/-! ## Definition blocks

A definition `muts` block is one `defnDecl` per member, each checked against
the environment that holds what it names, in an order where every member
follows the members it names by `recur`. Here the block stores
`b : Nat := a zero` before `a : Nat → Nat := fun n => n`: the reader puts
`a` first, and `b = zero` checks by delta through both. -/

def dPrj (block : Address) (i : Nat) : Ixon.Constant := const (.dPrj ⟨i.toUInt64, block⟩) [] []

def member (typ value : E) (safety : Ix.DefinitionSafety := .safe) : Ixon.MutConst :=
  .defn ⟨.defn, safety, {}, 0, typ, value⟩

def natToNat : E := all (ref 0) (ref 0)

/-- `[b := a zero, a := fun n => n]`, refs `[Nat, Nat.zero]`. -/
def abBlock (aValue : E := lam (ref 0) (var 0)) : Ixon.Constant :=
  const (.muts #[member (ref 0) (.app (recur 1) (ref 1)), member natToNat aValue]) [nat, natZero] []

/-- `b = Nat.zero`, by delta through `b` and `a`. -/
def bEq : Ixon.Constant :=
  defn .thm (apps (ref 0 [0]) [ref 1, ref 2, ref 3]) (apps (ref 4 [0]) [ref 1, ref 3])
    [eq, nat, address 101, natZero, eqRefl] [one]

def abFixture (block : Ixon.Constant := abBlock) : List (Address × Ixon.Constant) :=
  [(address 100, block), (address 101, dPrj (address 100) 0), (address 102, dPrj (address 100) 1),
   (address 103, bEq)]

/-- `f := fun n => g n`, `g := fun n => f n` at a safety: the shape of the
compiler's `_unsafe_rec` companions when `partial`
(`addAndCompilePartialRec` adds one block per mutual group, its members
calling each other). -/
def fgBlock (safety : Ix.DefinitionSafety) : Ixon.Constant :=
  const (.muts #[member natToNat (lam (ref 0) (.app (recur 1) (var 0))) safety,
    member natToNat (lam (ref 0) (.app (recur 0) (var 0))) safety]) [nat] []

def declineReason (cs : List (Address × Ixon.Constant)) : Option String :=
  match run cs with
  | .error (.read _ (.declined r)) => some r
  | _ => none

/-! ## An inductive with its separately stored recursor

`inductive Two : Type 1 | a | b` and `Two.rec.{u}`, as the compiler lays
them out: the block, its projection records, the recursor as its own record.
(In `Type` its block would be `Bool`'s, byte for byte, and so would be the
prelude's `Bool` under its content address.) -/

def twoBlock : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 0, 0, 0, sort 0,
    #[⟨false, 0, 0, 0, 0, .inherited, recur 0⟩, ⟨false, 0, 1, 0, 0, .inherited, recur 0⟩]⟩]) [] [.succ one]

def twoMotive : E := all (ref 0) (sort 0)
def twoRec : Ixon.Constant :=
  let typ := all twoMotive (all (.app (var 0) (ref 1)) (all (.app (var 1) (ref 2))
    (all (ref 0) (.app (var 3) (var 0)))))
  let pre (body : E) : E := lam twoMotive (lam (.app (var 0) (ref 1)) (lam (.app (var 1) (ref 2)) body))
  const (.recr ⟨false, false, 1, 0, 0, 1, 2, typ, #[⟨0, pre (var 1)⟩, ⟨0, pre (var 0)⟩]⟩)
    [address 21, address 22, address 23] [.var 0]

/-- `Two.rec (motive := fun _ => Nat) zero (succ zero) Two.b = succ zero`, by ι. -/
def twoIota : Ixon.Constant :=
  let sz := Ixon.Expr.app (ref 4) (ref 3)
  defn .thm
    (apps (ref 0 [0]) [ref 1, apps (ref 2 [0]) [lam (ref 6) (ref 1), ref 3, sz, ref 5], sz])
    (apps (ref 7 [0]) [ref 1, sz])
    [eq, nat, address 24, natZero, natSucc, address 23, address 21, eqRefl] [one]

def twoFixture : List (Address × Ixon.Constant) :=
  [(address 20, twoBlock), (address 21, iPrj (address 20)), (address 22, cPrj (address 20) 0),
   (address 23, cPrj (address 20) 1), (address 24, twoRec), (address 25, twoIota)]

/-- A second recursor record for `Two`, byte-distinct from `twoRec` (an unused
entry in its universe table gives it its own content address): `buildIndex`
files it in `RecIndex.twins`, and `readRecord` emits `indDecl [twin] 0`. -/
def twoRecTwin : Ixon.Constant := { twoRec with univs := #[.var 0, .zero] }

def twoRecTwinBadK : Ixon.Constant :=
  match twoRecTwin.info with
  | .recr r => { twoRecTwin with info := .recr { r with k := true } }
  | _ => twoRecTwin

/-! A mixed record has its own checked family and a second recursor aimed at another family.
Omitting that other family must not silently omit the second payload. Supplying it keeps the
existing safe cross-family reading and exposes the declaration's safety check. -/

def emptyFamily : Ixon.Inductive :=
  { isUnsafe := false, lvls := 0, params := 0, indices := 0, typ := sort 0, ctors := #[] }

def crossFamilyRec (carrier : E) (unsafeFlag : Bool) : Ixon.Recursor :=
  { k := false, isUnsafe := unsafeFlag, lvls := 1, params := 0, indices := 0,
    motives := 1, minors := 0,
    typ := all (all carrier (sort 1)) (all carrier (.app (var 1) (var 0))), rules := #[] }

def crossFamilyFixture (unsafeFlag : Bool) : List (Address × Ixon.Constant) :=
  [(address 150, const (.muts #[.indc emptyFamily]) [] [.succ (.succ one)]),
   (address 151, iPrj (address 150)),
   (address 152, const (.muts #[.indc emptyFamily,
      .recr (crossFamilyRec (recur 0) false), .recr (crossFamilyRec (ref 0) unsafeFlag)])
      [address 151] [one, .var 0])]

def crossFamilyRead (unsafeFlag includeFamily : Bool) : Bool :=
  let r := rekeyed (crossFamilyFixture unsafeFlag)
  let records := if includeFamily then r.records
    else r.records.filter fun (a, _) => a == r.rename (address 152)
  (readStream hash (renameTable r builtinTable) builtinPre records r.blobs).isOk

/-! ## A structure with a projection function

`structure P where x : Nat; y : Nat`, `P.x := fun self => self.1` (an Ixon
`prj`), and `P.x (P.mk zero (succ zero)) = zero` by the projection's
reduction. -/

def pBlock : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 0, 0, 0, sort 0,
    #[⟨false, 0, 0, 0, 2, .inherited, all (ref 0) (all (ref 0) (recur 0))⟩]⟩]) [nat] [one]

def pMotive : E := all (ref 0) (sort 0)
def pMinor : E := all (ref 1) (all (ref 1) (.app (var 2) (apps (ref 2) [var 1, var 0])))
def pRec : Ixon.Constant :=
  let typ := all pMotive (all pMinor (all (ref 0) (.app (var 2) (var 0))))
  let rhs := lam pMotive (lam pMinor (lam (ref 1) (lam (ref 1) (apps (var 2) [var 1, var 0]))))
  const (.recr ⟨false, false, 1, 0, 0, 1, 1, typ, #[⟨2, rhs⟩]⟩) [address 31, nat, address 32] [.var 0]

def pX : Ixon.Constant := defn .defn (all (ref 0) (ref 1)) (lam (ref 0) (.prj 0 0 (var 0))) [address 31, nat]

def pIota : Ixon.Constant :=
  defn .thm (apps (ref 0 [0]) [ref 1, .app (ref 2) (apps (ref 3) [ref 4, .app (ref 5) (ref 4)]), ref 4])
    (apps (ref 6 [0]) [ref 1, ref 4])
    [eq, nat, address 34, address 32, natZero, natSucc, eqRefl] [one]

def pFixture : List (Address × Ixon.Constant) :=
  [(address 30, pBlock), (address 31, iPrj (address 30)), (address 32, cPrj (address 30) 0),
   (address 33, pRec), (address 34, pX), (address 35, pIota)]

/-! ## The quotient

`∀ h, Quot.lift (fun n => n) h (Quot.mk Eq zero) = zero`, over the prelude's
pinned quotient package. -/

def eqNat : E := .app (ref 0 [0]) (ref 1)
def quotIota : Ixon.Constant :=
  let hTy := all (ref 1) (all (ref 1) (all (apps eqNat [var 1, var 0]) (apps eqNat [var 2, var 1])))
  let lifted := apps (ref 2 [0, 0])
    [ref 1, eqNat, ref 1, lam (ref 1) (var 0), var 0, apps (ref 3 [0]) [ref 1, eqNat, ref 4]]
  defn .thm (all hTy (apps eqNat [lifted, ref 4])) (lam hTy (apps (ref 5 [0]) [ref 1, ref 4]))
    [eq, nat, quotLift, quotMk, natZero, eqRefl] [one]

/-! ## A Nat literal -/

def litEq : Ixon.Constant :=
  defn .thm (apps (ref 0 [0]) [ref 1, .nat 2, .app (ref 3) (.app (ref 3) (ref 4))])
    (apps (ref 5 [0]) [ref 1, .nat 2]) [eq, nat, address 41, natSucc, natZero, eqRefl] [one]

/-! ## A String literal

Test constants with the string-literal support's exact types — `List` with
its recursor, `Char` and `String` one-constructor types with theirs,
`Char.ofNat` and `String.ofList` definitions — pinned under those names in
place of the committed table's Init entries. Then `"ab"` is its
`String.ofList [Char.ofNat 97, Char.ofNat 98]` expansion. -/

def listBlock : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 1, 1, 0, all (sort 0) (sort 0),
    #[⟨false, 1, 0, 1, 0, .inherited, all (sort 0) (.app (recur 0 [1]) (var 0))⟩,
      ⟨false, 1, 1, 1, 2, .inherited, all (sort 0) (all (var 0) (all (.app (recur 0 [1]) (var 1))
        (.app (recur 0 [1]) (var 2))))⟩]⟩]) [] [.succ (.var 0), .var 0]

/-- `List.rec.{u_1, u}`: universe table `[Type u, u_1, u]`, refs `[List, nil, cons]`. -/
def listMotive : E := all (.app (ref 0 [2]) (var 0)) (sort 1)
def listNil : E := .app (var 0) (.app (ref 1 [2]) (var 1))
def listCons : E := all (var 2) (all (.app (ref 0 [2]) (var 3)) (all (.app (var 3) (var 0))
  (.app (var 4) (apps (ref 2 [2]) [var 5, var 2, var 1]))))
def listRec : Ixon.Constant :=
  let typ := all (sort 0) (all listMotive (all listNil (all listCons
    (all (.app (ref 0 [2]) (var 3)) (.app (var 3) (var 0))))))
  let pre (body : E) : E := lam (sort 0) (lam listMotive (lam listNil (lam listCons body)))
  let consRhs := pre (lam (var 3) (lam (.app (ref 0 [2]) (var 4))
    (apps (var 2) [var 1, var 0, apps (recur 0 [1, 2]) [var 5, var 4, var 3, var 2, var 0]])))
  const (.recr ⟨false, false, 2, 1, 0, 1, 2, typ, #[⟨0, pre (var 1)⟩, ⟨2, consRhs⟩]⟩)
    [address 51, address 52, address 53] [.succ (.var 1), .var 0, .var 1]

def unitBlock : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 0, 0, 0, sort 0, #[⟨false, 0, 0, 0, 0, .inherited, recur 0⟩]⟩]) [] [one]

/-- The recursor of a one-constructor, no-field type at `refs = [T, mk]`. -/
def unitRec (t mk : Address) : Ixon.Constant :=
  let motive := all (ref 0) (sort 0)
  let typ := all motive (all (.app (var 0) (ref 1)) (all (ref 0) (.app (var 2) (var 0))))
  const (.recr ⟨false, false, 1, 0, 0, 1, 1, typ,
    #[⟨0, lam motive (lam (.app (var 0) (ref 1)) (var 0))⟩]⟩) [t, mk] [.var 0]

def charOfNat : Ixon.Constant :=
  defn .defn (all (ref 0) (ref 1)) (lam (ref 0) (ref 2)) [nat, address 61, address 62]

/-- `String : Type`, `String.mk : List.{0} Char → String`. -/
def stringBlock : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 0, 0, 0, sort 0,
    #[⟨false, 0, 0, 0, 1, .inherited, all (.app (ref 0 [1]) (ref 1)) (recur 0)⟩]⟩])
    [address 51, address 61] [one, .zero]

def stringRec : Ixon.Constant :=
  let motive := all (ref 0) (sort 0)
  let minor := all (.app (ref 1 [1]) (ref 2)) (.app (var 1) (.app (ref 3) (var 0)))
  let typ := all motive (all minor (all (ref 0) (.app (var 2) (var 0))))
  let rhs := lam motive (lam minor (lam (.app (ref 1 [1]) (ref 2)) (.app (var 1) (var 0))))
  const (.recr ⟨false, false, 1, 0, 0, 1, 1, typ, #[⟨1, rhs⟩]⟩)
    [address 71, address 51, address 61, address 72] [.var 0, .zero]

def stringOfList : Ixon.Constant :=
  defn .defn (all (.app (ref 0 [0]) (ref 1)) (ref 2)) (lam (.app (ref 0 [0]) (ref 1)) (.app (ref 3) (var 0)))
    [address 51, address 61, address 71, address 72] [.zero]

/-- `"ab" = String.ofList [Char.ofNat 97, Char.ofNat 98]`. -/
def strEq : Ixon.Constant :=
  let ch (blob : Nat) : E := .app (ref 6) (.nat blob.toUInt64)
  let list := apps (ref 4 [1]) [ref 5, ch 7, apps (ref 4 [1]) [ref 5, ch 8, .app (ref 9 [1]) (ref 5)]]
  defn .thm (apps (ref 0 [0]) [ref 1, .str 2, .app (ref 3) list]) (apps (ref 10 [0]) [ref 1, .str 2])
    [eq, address 71, address 80, address 74, address 53, address 61, address 64, address 81, address 82,
     address 52, eqRefl] [one, .zero]

def strings : List (Address × Ixon.Constant) :=
  [(address 50, listBlock), (address 51, iPrj (address 50)), (address 52, cPrj (address 50) 0),
   (address 53, cPrj (address 50) 1), (address 54, listRec),
   (address 60, unitBlock), (address 61, iPrj (address 60)), (address 62, cPrj (address 60) 0),
   (address 63, unitRec (address 61) (address 62)), (address 64, charOfNat),
   (address 70, stringBlock), (address 71, iPrj (address 70)), (address 72, cPrj (address 70) 0),
   (address 73, stringRec), (address 74, stringOfList), (address 75, strEq)]

def strBlobs : List (Address × ByteArray) :=
  [(address 80, "ab".toUTF8), (address 81, ⟨#[97]⟩), (address 82, ⟨#[98]⟩)]

def stringNames : List String := ["String", "String.ofList", "List", "List.nil", "List.cons", "Char", "Char.ofNat"]

/-- The committed table with the string-literal support moved to the test constants. -/
def stringTable : Ix.Kernel.RoleTable :=
  rebind [(.string, address 71), (.stringOfList, address 74), (.list, address 51),
    (.listNil, address 52), (.listCons, address 53), (.char, address 61), (.charOfNat, address 64)]

/-- The role keys a table binds over fixture records backed by the prelude. -/
def namesUnder (t : Ix.Kernel.RoleTable) (cs : List (Address × Ixon.Constant)) :
    Std.HashMap (ConstRef Address) (CName .anon) :=
  (bindingsOf (storeOf cs.toArray (storeOf builtinPre.records)) t).names

/-! ## The constants a literal references -/

def natBlock : Address := match boundRef .nat with
  | some r => r.block
  | none => address 0

/-! ## A block nested through a container that is itself nested

The records Ix's compiler produces for `Tests.Ix.Kernel.EntryCaseDefs.LTree`
(with `LTree`, its recursors, `LNode`'s recursors and `List.rec`), in the
environment check order with the projections last: the records
`kernel-entry-cases` submits for its `nested-through-nested` case, as
`lake exe kernel-entry-cases --records nested-through-nested` prints them
(Ixon v5):

    inductive LNode (α : Type) where
      | node : List (LNode α) → LNode α
      | leaf : α → LNode α
    inductive LTree where
      | node : List (LNode LTree) → LTree

`LTree.rec`'s auxiliary motives are `[List (LNode LTree), LNode LTree]`: an
instance of the container family before the family's head. The compiler keeps
Lean's recursor, so this is the order in which Lean's kernel discovers the
nested occurrences (`LTree.node`'s field, then that auxiliary's `cons`), and it
does not depend on addresses; a block nested through the head itself
(`node : LNode LTree → LTree`) has the head first. Container groups formed in motive order would
both claim motive 1 here (`List`'s singleton group and `LNode`'s family), and
the block would be rejected with `duplicate declaration
ix.<LTree>.0._model._impl.pack_0`, as Mathlib's `Lean.Elab.InfoTree` would
be (with `pack_1`). The modeller forms the groups largest family first
(`IxCK/Kernel/Frontend/InModel/Nested.lean`, an adapted file). -/

/-- (address, canonical record bytes) -/
def lTreeRecords : List (String × String) := [
  ("d9d748148db80789dc907f579f73a16d1f8967e39ee7de15b39ba53fedfb0552ec01850abe336bc4d0eabcb1682e6d7384405c51f67154e93847c8a97d71b7c1",
    "c10100010100910000020001000100910071310001100001010102930010713100011171" ++
    "3100011200000201c0c0030000000100000100010000020003000000"),
  ("74b832760547f906cb026c7595df486f44180f68a38894d2df5266e44df786c834aa8d1ce860a417c7d42eb8f7006851093b7af7e975c93d5d272f77e93f3fc1",
    "c1010000010091010102000000010192017121000071300010b00000010101920110b001" ++
    "7130001101082deaaf9c2459b48965c30918dd80e66929bcaf25cb1228f98f03bdcd0735" ++
    "cf72cc4d7485bf503fea19b8f0c303626873297196676f6225cc7beb2a8683b664020001" ++
    "00030000000100000100020000000200020000"),
  ("350714fd11638593b5f90e42a812daa24f87e508f1d7baa9d1bbfa0d756f7fc05462ad2109711c09719390cf3e016d1cd7ecd76e7c99544ce0b1b5ddb0b2a63c",
    "c10100000000010100000000019171210000712001300030000002082deaaf9c2459b489" ++
    "65c30918dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c3" ++
    "03626873297196676f6225cc7beb2a8683b6646b5306e73f40e9cac42e5a4c7f8cf5e41e" ++
    "e72676dd9ca96c34c377146185f2db9d1b51b352ede4d6d03031e369cdda8f2118bfe4dc" ++
    "1f5143a174a1e1d01d3e3c02000100010001000100"),
  ("42d7036d675ec2b790e688468466b36756c545a75bab1ddfd3bd04ddeb93385b8e0989b832427cdda5359dd0b82743d9845d8be127925bf38e5b562148e5cbec",
    "c3020001000003059801b0b3b4b6b7b801b803b80520017118001001018801b0b3b4b6b7" ++
    "b801b803b805b271b802b806020001000003059801b0b3b4b6b7b801b803b805b2b80402" ++
    "008800b0b3b4b6b7b801b803b80513028802b0b3b4b6b7b801b803b805b1b273b8001078" ++
    "013102011801180017161514131211780131010118011800171615141312100200010000" ++
    "03059801b0b3b4b6b7b801b803b805b171161002018801b0b3b4b6b7b801b803b805b271" ++
    "b5b806018801b0b3b4b6b7b801b803b80520017211107801310001180017161514131211" ++
    "100f91200101712003200171210000b191b20191b10171121092b2b57114712004117112" ++
    "71210600b171141194b1b2b800711611711773210700b1131271151092b2b80271157220" ++
    "05200111711710922001b804711672200220011178013101011800171615141312111008" ++
    "082deaaf9c2459b48965c30918dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d74" ++
    "85bf503fea19b8f0c303626873297196676f6225cc7beb2a8683b66421f9d97ce59ae833" ++
    "c7acf6670930617dbee7b434856799ce0ed75856395dbb501d41851291245530aa476768" ++
    "8972809dca2377ede905456cc86a307e05dafe4c5d23c1dcc79aa43b88426ae6e6fe864d" ++
    "f70a3918a6871abed52fadc88618cc8f2421c85b3435572dc887f0d0187306fe8290203b" ++
    "9739d739758ad9fc800762916b5306e73f40e9cac42e5a4c7f8cf5e41ee72676dd9ca96c" ++
    "34c377146185f2db9d1b51b352ede4d6d03031e369cdda8f2118bfe4dc1f5143a174a1e1" ++
    "d01d3e3c71621c1f2a87ce2bc5c7243e177692cc0437ff0e192f1b7896e5cb9b8ab1c76d" ++
    "72da70071d19708040b48906c3d1f2731b00c53e76dcf80ea5b2c929bd79dacba204dd6c" ++
    "52e266cb3db686d2d835fe0689785a64d99f66f5b03fc35f8580fbc456a9268b24578b8f" ++
    "503e0587e39817391514a0a6b647b5216bdb1949af6db703e5e1a5847bc46e0c3fe237af" ++
    "235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd6f5340b5" ++
    "40c061305829b69effe1a42e34d36a9df8d0f1f511e15e10731870746486960378c624d2" ++
    "218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8daad6dda26" ++
    "511d133a57e88c800200c00f000000100201000300020100030002010003000201000300" ++
    "020100020100030002010003000201000300020100000100100201000300020100030002" ++
    "010003000201000300020100020100030002010003000201000300020100000200100201" ++
    "000300020100030002010003000201000300020100020100030002010003000201000300" ++
    "0201000003000f0201000300020100030002010003000201000300020100020100030002" ++
    "010003000201000300000400110201000300020100030002010003000201000300020100" ++
    "020100030002010003000201000300020100020100000500100201000300020100030002" ++
    "010003000201000300020100020100030002010003000201000300020100000600100201" ++
    "000300020100030002010003000201000300020100020100030002010003000201000300" ++
    "020100000700100201000300020100030002010003000201000300020100020100030002" ++
    "010003000201000300020100010000010001030001000104000100010600020201000201" ++
    "0001090004020100020100020100020100010b0002020100020100010d00020201000201" ++
    "00"),
  ("3724fee5c5475aa634d7adb7c96c441bbce07c5d27f514df31830a8deed54b85cc194eeaed67f36c9ce860679f5a862c5c4b1e5a36915227f383d8ddc3516836",
    "c202000101000204980001b0b1b2b3b4b800b57116100201880001b0b1b2b3b4b800b672" ++
    "14107800310102171615141312111001880001b0b1b2b3b4b80016711310020001010002" ++
    "04980001b0b1b2b3b4b800b671151002008701b0b1b2b3b4b8001102880101b0b1b2b3b4" ++
    "b800b5712100007120021774121110780031000218001716151413121178003101021800" ++
    "171615141312100991712002100291712100007120021102927121000071200212711110" ++
    "71137220031411911371137220011410711271210400712002147120021671210000b571" ++
    "16119471200215b6b7b77117732105007120021801131206082deaaf9c2459b48965c309" ++
    "18dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c3036268" ++
    "73297196676f6225cc7beb2a8683b6645d23c1dcc79aa43b88426ae6e6fe864df70a3918" ++
    "a6871abed52fadc88618cc8f2421c85b3435572dc887f0d0187306fe8290203b9739d739" ++
    "758ad9fc800762916b5306e73f40e9cac42e5a4c7f8cf5e41ee72676dd9ca96c34c37714" ++
    "6185f2db9d1b51b352ede4d6d03031e369cdda8f2118bfe4dc1f5143a174a1e1d01d3e3c" ++
    "a204dd6c52e266cb3db686d2d835fe0689785a64d99f66f5b03fc35f8580fbc456a9268b" ++
    "24578b8f503e0587e39817391514a0a6b647b5216bdb1949af6db703e5e1a5847bc46e0c" ++
    "3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd" ++
    "6f5340b540c061305829b69effe1a42e34d36a9df8d0f1f511e15e107318707464869603" ++
    "78c624d2218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8da" ++
    "ad6dda26511d133a57e88c8003000100c00b0000000d0201000201000300020100030002" ++
    "01000300020100030002010002010003000201000001000d020100020100030002010003" ++
    "000201000300020100030002010002010003000201000002000d02010002010003000201" ++
    "0003000201000300020100030002010002010003000201000003000d0201000201000300" ++
    "02010003000201000300020100030002010002010003000201000004000c020100020100" ++
    "030002010003000201000300020100030002010002010003000005000e02010002010003" ++
    "000201000300020100030002010003000201000201000300020100020100010000010001" ++
    "010001000102000202010002010001030001020100010800040201000201000201000201" ++
    "00"),
  ("4555751ab189ae48e0ef666a51a731d15089bbc2fa7fc0378562f1f9a4c1257ff2ace47e6d28e56b320d579a1b05f8cd9b55ebbebb9d11875d0711948b9d3156",
    "d10002010001029500b0b1b4b2b302008400b0b1b411028600b0b1b41371210002147312" ++
    "111075320001021514131210059171210002100171107121010211712100021371131093" ++
    "12b2b371147321020215121103082deaaf9c2459b48965c30918dd80e66929bcaf25cb12" ++
    "28f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c303626873297196676f6225cc7beb" ++
    "2a8683b664e5e1a5847bc46e0c3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe" ++
    "3582e3caab7265efa6b6ff49fd6f5340b540c061305829b69effe1a42e34d36a9df8d0f1" ++
    "f511e15e10731870746486960378c624d2218b3180a388e071fd5b8a35f1428f385b9da4" ++
    "64e5bb7f3ca681e416f2fae8daad6dda26511d133a57e88c800301c1c0c1050000000702" ++
    "010002010003000201000201000300020100000100060201000201000300020100020100" ++
    "030000020008020100020100030002010002010003000201000201000100000100010400" ++
    "03020100020100020100"),
  ("082deaaf9c2459b48965c30918dd80e66929bcaf25cb1228f98f03bdcd0735cf72cc4d7485bf503fea19b8f0c303626873297196676f6225cc7beb2a8683b664",
    "d600d9d748148db80789dc907f579f73a16d1f8967e39ee7de15b39ba53fedfb0552ec01" ++
    "850abe336bc4d0eabcb1682e6d7384405c51f67154e93847c8a97d71b7c100000000"),
  ("21f9d97ce59ae833c7acf6670930617dbee7b434856799ce0ed75856395dbb501d41851291245530aa4767688972809dca2377ede905456cc86a307e05dafe4c",
    "d600350714fd11638593b5f90e42a812daa24f87e508f1d7baa9d1bbfa0d756f7fc05462" ++
    "ad2109711c09719390cf3e016d1cd7ecd76e7c99544ce0b1b5ddb0b2a63c00000000"),
  ("25af064d02f33e7a48c48804426941b7fc5d3553065b80f5f8601c2d1a2b57544464d04f10ee584d568eedf4abc2edb70f76c8b7d4583ab9374cabde7ff675e6",
    "d50242d7036d675ec2b790e688468466b36756c545a75bab1ddfd3bd04ddeb93385b8e09" ++
    "89b832427cdda5359dd0b82743d9845d8be127925bf38e5b562148e5cbec00000000"),
  ("5d23c1dcc79aa43b88426ae6e6fe864df70a3918a6871abed52fadc88618cc8f2421c85b3435572dc887f0d0187306fe8290203b9739d739758ad9fc80076291",
    "d4000174b832760547f906cb026c7595df486f44180f68a38894d2df5266e44df786c834" ++
    "aa8d1ce860a417c7d42eb8f7006851093b7af7e975c93d5d272f77e93f3fc100000000"),
  ("6b5306e73f40e9cac42e5a4c7f8cf5e41ee72676dd9ca96c34c377146185f2db9d1b51b352ede4d6d03031e369cdda8f2118bfe4dc1f5143a174a1e1d01d3e3c",
    "d60074b832760547f906cb026c7595df486f44180f68a38894d2df5266e44df786c834aa" ++
    "8d1ce860a417c7d42eb8f7006851093b7af7e975c93d5d272f77e93f3fc100000000"),
  ("71621c1f2a87ce2bc5c7243e177692cc0437ff0e192f1b7896e5cb9b8ab1c76d72da70071d19708040b48906c3d1f2731b00c53e76dcf80ea5b2c929bd79dacb",
    "d40000350714fd11638593b5f90e42a812daa24f87e508f1d7baa9d1bbfa0d756f7fc054" ++
    "62ad2109711c09719390cf3e016d1cd7ecd76e7c99544ce0b1b5ddb0b2a63c00000000"),
  ("85c66f544eb01ce197acaa6878cb73c5486ce13548c4b4e535152afd43cd88d19f1faf98107750f15fbc41033b9b2f0fa8455ff9a31ad4986276b7f1779d61ee",
    "d50042d7036d675ec2b790e688468466b36756c545a75bab1ddfd3bd04ddeb93385b8e09" ++
    "89b832427cdda5359dd0b82743d9845d8be127925bf38e5b562148e5cbec00000000"),
  ("a204dd6c52e266cb3db686d2d835fe0689785a64d99f66f5b03fc35f8580fbc456a9268b24578b8f503e0587e39817391514a0a6b647b5216bdb1949af6db703",
    "d4000074b832760547f906cb026c7595df486f44180f68a38894d2df5266e44df786c834" ++
    "aa8d1ce860a417c7d42eb8f7006851093b7af7e975c93d5d272f77e93f3fc100000000"),
  ("e5e1a5847bc46e0c3fe237af235765ceb34c4f3ea931eae5dabb2b690844fe3582e3caab7265efa6b6ff49fd6f5340b540c061305829b69effe1a42e34d36a9d",
    "d40000d9d748148db80789dc907f579f73a16d1f8967e39ee7de15b39ba53fedfb0552ec" ++
    "01850abe336bc4d0eabcb1682e6d7384405c51f67154e93847c8a97d71b7c100000000"),
  ("ea2b176f6ceb76226ff3455705dabc84953908e094ec3a728dda7136059a854e300b070b3f627d3a7bcf94092d4d4672c567580b049ccaebd7dffc7f4036709f",
    "d5003724fee5c5475aa634d7adb7c96c441bbce07c5d27f514df31830a8deed54b85cc19" ++
    "4eeaed67f36c9ce860679f5a862c5c4b1e5a36915227f383d8ddc351683600000000"),
  ("f480319435fae836738eb4cc417ad2593b3e29b6d1f21d95c8dfcac3f14ce1d8da57784c5633271ef05b94d28ab16a0d04d1be99216400bc5276015e39937dfa",
    "d50142d7036d675ec2b790e688468466b36756c545a75bab1ddfd3bd04ddeb93385b8e09" ++
    "89b832427cdda5359dd0b82743d9845d8be127925bf38e5b562148e5cbec00000000"),
  ("f79fb9be869d9d47d911ddf62ebddd8ed07ba4d9f9fe27d99caa40be7de1aeabd402411da041db7b1016fc5986d6f9b24ab64507a6e95eefe5691ab015a14d88",
    "d5013724fee5c5475aa634d7adb7c96c441bbce07c5d27f514df31830a8deed54b85cc19" ++
    "4eeaed67f36c9ce860679f5a862c5c4b1e5a36915227f383d8ddc351683600000000"),
  ("f8d0f1f511e15e10731870746486960378c624d2218b3180a388e071fd5b8a35f1428f385b9da464e5bb7f3ca681e416f2fae8daad6dda26511d133a57e88c80",
    "d40001d9d748148db80789dc907f579f73a16d1f8967e39ee7de15b39ba53fedfb0552ec" ++
    "01850abe336bc4d0eabcb1682e6d7384405c51f67154e93847c8a97d71b7c100000000")]

def lTreeStream : Ix.Kernel.Admission.Records :=
  lTreeRecords.filterMap fun (a, b) => do pure (← addressOfHex a, ← bytesOfHex b)

def lTreeBlock : Address := (addressOfHex "350714fd11638593b5f90e42a812daa24f87e508f1d7baa9d1bbfa0d756f7fc05462ad2109711c09719390cf3e016d1cd7ecd76e7c99544ce0b1b5ddb0b2a63c").getD (address 0)
def lNodeBlock : Address := (addressOfHex "74b832760547f906cb026c7595df486f44180f68a38894d2df5266e44df786c834aa8d1ce860a417c7d42eb8f7006851093b7af7e975c93d5d272f77e93f3fc1").getD (address 0)

/-- The stream's records and its reading context, as the entry builds them. -/
def lTreeContext : Option (List (Address × Ixon.Constant) × Ctx .anon) := do
  let constants ← (Ix.Kernel.Admission.decodeRecords limits lTreeStream).toOption
  pure (constants, streamContext hash builtinTable builtinPre constants [] (fun _ => none))

/-- The key the stream's reading gives the constant at `r`. -/
def lTreeKey (r : ConstRef Address) : Option (CName .anon) := do
  let (_, cx) ← lTreeContext
  (cx.memberKey r).toOption

/-- The keys of the recursors that eliminate `LTree`'s block, in motive order. -/
def lTreeRecKeys : List (CName .anon) := Id.run do
  let some (_, cx) := lTreeContext | return []
  let some shape := cx.index.blocks[lTreeBlock]? | return []
  return shape.recs.toList.filterMap fun r => (cx.memberKey r).toOption

/-- The reader's state and declarations after the stream. -/
def lTreeRead : Option (State .anon × Array (Ix.Kernel.Declaration .anon)) := do
  let (constants, cx) ← lTreeContext
  (readRecords cx builtinPre.state constants.toArray).toOption

/-- The carriers' heads of `LTree.rec`'s motives, in motive order, as the
modeller reads them. -/
def lTreeMotiveHeads : Option (List String) := do
  let (st, _) ← lTreeRead
  let b ← st.indBlocks[← lTreeKey (.member lTreeBlock 0)]?
  let t0 ← b.types.head?
  -- the recursor of the first motive
  let r0 ← b.recs.head?
  let (_, afterP) ← r0.cv.type.stripPis t0.nP
  let (motives, _) ← afterP.stripPis r0.nM
  let mems ← (Ix.Kernel.Frontend.InModel.readMems t0.cv.levelParams t0.nP b.types
    (motives.map (·.1))).toOption
  pure (mems.map (toString ·.I))

/-- Every name the reader's declarations of the stream introduce. -/
def lTreeNames : List String :=
  match lTreeRead with
  | some (_, decls) => decls.toList.flatMap fun
    | .indDecl block _ => block.map (toString ·.toConstantVal.name)
    | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv | .quotDecl _ cv =>
      [toString cv.name]
    | .basisDecl k => (k.decls (md := .anon)).map (toString ·.toConstantVal.name)
  | none => []

/-! ## Universe levels in canonical form

The records Ix's compiler produces for
`Tests.Ix.Kernel.EntryCaseDefs.levelCanon` (with `Subtype.rec` and `True.rec`),
in the check order with the projections last, without the prelude's `Eq`
records: `lake exe kernel-entry-cases --records level-comparison` (Ixon v5):

    theorem levelCanon.{w, x} {a b : {_f : (K : Type w) → (P : Sort x) → P // True}}
        (h : a = b) : a = b := h

Lean elaborates `Subtype.{W}` and `Eq.{max 1 W}`, `W = imax (w+2) (imax (x+1)
x)`. Ixon stores each level as the canonical form of its semantic class
(`Ix/IxonUniv.lean`): `Subtype.{imax (max (w+2) (x+1)) x}` and
`Eq.{max (x+1) (imax (w+2) x)}`. The checker infers the `Subtype`'s type,
`Sort (max (imax (max (w+2) (x+1)) x) 1)`, where the `Eq` expects
`Sort (max (x+1) (imax (w+2) x))`. The two levels are equal at every
valuation. Nanoda's comparison (the official kernel's `leq`, which the
kernel's `Level.leqCore` implements) establishes only `≤`: the converse
`x+1 ≤ max (imax … x) 1` splits the `max`, and each branch fails on its own
(at `x = 0` and at `x = 1`); without a fallback the theorem is refused with
`application type mismatch`, as Mathlib's `RatFunc.liftOn_def` and
`RatFunc.liftOn'_def` (unfolding lemmas of `irreducible_def`) would be.
That case of the comparison falls back on Géran's sublevels
(`IxCK/Kernel/LevelGeran.lean`, a decision procedure,
`Ix.Kernel.Level.Geran.leq_iff`), and the theorem is accepted. The reader
converts levels as stored. -/

/-- (address, canonical record bytes) -/
def levelRecords : List (String × String) := [
  ("e384b61594c6e4393716ae8d0b010bdef3dfc4354767a385929a06a80f4983a5968584bd4ac6ad7193d8daacf7ef0d6e64fa25c4c341833b5ee1da060bc3e2e4",
    "c101000102009202b0010100010002029402b01171111072310002131201911000000300" ++
    "40c00100c0030000000300000300000100050000030000000100000100"),
  ("358d4540e3313d786b6a6dded008af12949c7d420759d72c7923e1c4c0a4bc9cbe1094dc241e2e9d626fa30d6755657a35369848039e8d1b069728120a72886a",
    "c101000000000001000000000030000000010000"),
  ("2dc386963771dee627b11e1a2acb5bf9c333cc86c0ee4928939f1270fb76e58e13d1ffcc3246fa7f5e85891561240f4abe4bca2c54c475690e9f71b36eac8e3f",
    "d101010000010193b0b12000711210010082b0b110029120000071102001020e7bab37ba" ++
    "e98139891f08164610f8b0e41683b22a94c93edd8f1a125fd1748bb1d9e48cf58cf18521" ++
    "48058f683b38f9a834618048c2c5023ffb3b2b0bcc53fda83200dc23f8677f0da239a950" ++
    "dcfe50fb445b9a7298769d892e6afcdb16355e0d65fedec6341afdd438a63dc3cc7442f2" ++
    "8272a4c340605ae03f6fd973e2403301c003000000040201000300020100020100000100" ++
    "0302010003000201000100000100"),
  ("c880a5476a289137b36cce5066938ddb65a41121947a4b06a6a80d4290d9718b67b79affc6b5f236a29dbd88309b60799f0029ad656b52e917e38b5ca5608e7c",
    "d0090293b1b1b372b2121183b1b1b310049200031072210202b081b0200071210101b172" ++
    "b21110030e7bab37bae98139891f08164610f8b0e41683b22a94c93edd8f1a125fd1748b" ++
    "b1d9e48cf58cf1852148058f683b38f9a834618048c2c5023ffb3b2b0bcc53fd0f4227fb" ++
    "b0a9783d420a3abe25a5529e4b507f3b7ec58de07e99c1f291fdfee8e3ea8b63d1b53f59" ++
    "9b986dd3828c13885dd5e037b95f5f74ce8cefc0835be7836d42335d47c5c6dcf6c5385e" ++
    "51b032d9c6e44a0de65d33f5cda5345b0c1ed63632b091bfe4d2730db9606f1421a99df4" ++
    "89bd7fccf39b8131e8f4554dc69fe4080401c04001c18002c0c1804002c001c1c1c10600" ++
    "000007010300010300010300030000010006010300010300010300010000020201010201" ++
    "01010100030300000300010200010300010300010300"),
  ("f413497b728cde9a4e9a977f2078081e73dd6056689ae2080051bbd27729f269df17a55173f81559409413e0a4ead826fc144d26b0a723b59eb23ff6cc5bbaaa",
    "d10002020001019502b0b1b3722101021312b201028602b0b1b313711310721211100491" ++
    "100091722101021110017112109212b2711274210002141311100206ea9d4594c1ebc802" ++
    "a9597c765d989f4a6f80fd67a509f0a62b0e06e83739fddec793e8e1a938bf7efb744f70" ++
    "794d1e5bf05bbb3d757a098dbbe302ad991eec6d42335d47c5c6dcf6c5385e51b032d9c6" ++
    "e44a0de65d33f5cda5345b0c1ed63632b091bfe4d2730db9606f1421a99df489bd7fccf3" ++
    "9b8131e8f4554dc69fe4080300c0c1050000000802010002010003000201000300020100" ++
    "030002010000010009020100020100030002010003000201000300020100020100010000" ++
    "0100010100010001030002020100020100"),
  ("06ea9d4594c1ebc802a9597c765d989f4a6f80fd67a509f0a62b0e06e83739fddec793e8e1a938bf7efb744f70794d1e5bf05bbb3d757a098dbbe302ad991eec",
    "d40000e384b61594c6e4393716ae8d0b010bdef3dfc4354767a385929a06a80f4983a596" ++
    "8584bd4ac6ad7193d8daacf7ef0d6e64fa25c4c341833b5ee1da060bc3e2e400000000"),
  ("0e7bab37bae98139891f08164610f8b0e41683b22a94c93edd8f1a125fd1748bb1d9e48cf58cf1852148058f683b38f9a834618048c2c5023ffb3b2b0bcc53fd",
    "d600358d4540e3313d786b6a6dded008af12949c7d420759d72c7923e1c4c0a4bc9cbe10" ++
    "94dc241e2e9d626fa30d6755657a35369848039e8d1b069728120a72886a00000000"),
  ("6d42335d47c5c6dcf6c5385e51b032d9c6e44a0de65d33f5cda5345b0c1ed63632b091bfe4d2730db9606f1421a99df489bd7fccf39b8131e8f4554dc69fe408",
    "d600e384b61594c6e4393716ae8d0b010bdef3dfc4354767a385929a06a80f4983a59685" ++
    "84bd4ac6ad7193d8daacf7ef0d6e64fa25c4c341833b5ee1da060bc3e2e400000000"),
  ("a83200dc23f8677f0da239a950dcfe50fb445b9a7298769d892e6afcdb16355e0d65fedec6341afdd438a63dc3cc7442f28272a4c340605ae03f6fd973e24033",
    "d40000358d4540e3313d786b6a6dded008af12949c7d420759d72c7923e1c4c0a4bc9cbe" ++
    "1094dc241e2e9d626fa30d6755657a35369848039e8d1b069728120a72886a00000000")]

/-- The theorem's record. -/
def levelTheorem : String := "c880a5476a289137b36cce5066938ddb65a41121947a4b06a6a80d4290d9718b67b79affc6b5f236a29dbd88309b60799f0029ad656b52e917e38b5ca5608e7c"

def levelStream : Ix.Kernel.Admission.Records :=
  levelRecords.filterMap fun (a, b) => do pure (← addressOfHex a, ← bytesOfHex b)

/-- The theorem's level parameters as the reader numbers them. -/
def lw : Ix.Kernel.Level := .param 0
def lx : Ix.Kernel.Level := .param 1
def lsucc (l : Ix.Kernel.Level) : Nat → Ix.Kernel.Level
  | 0 => l
  | k + 1 => .succ (lsucc l k)

/-- The `Subtype`'s inferred type level and the `Eq`'s domain level. -/
def subtypeLevel : Ix.Kernel.Level :=
  .max (.imax (.max (lsucc lw 2) (lsucc lx 1)) lx) (lsucc .zero 1)
def eqLevel : Ix.Kernel.Level := .max (lsucc lx 1) (.imax (lsucc lw 2) lx)

/-! ## Negative: pinned names on constants of another shape -/

/-- A one-constructor `Type` stored under the real `Eq` block's address, with
its recursor over the real `Eq`/`Eq.refl` projection records: the address is
not the block's hash, so the entry refuses it before the reader names it
`Eq` (by address). -/
def eqBlock : Address := match boundRef .eq with
  | some r => r.block
  | none => address 0

def fakeEq : List (Address × Ixon.Constant) :=
  [(eqBlock, unitBlock), (address 90, unitRec eq eqRefl)]

/-- The same block under its own address, with its projection records and
recursor, and a pin table that names it `Eq` in place of Init's: its reading
changes the prelude's entries at `Eq`, so the prelude-copy check declines it
before the kernel's reserved-name check. -/
def ownEq : List (Address × Ixon.Constant) :=
  [(address 89, unitBlock), (address 88, iPrj (address 89)), (address 87, cPrj (address 89) 0),
   (address 90, unitRec (address 88) (address 87))]

def eqTable : Ix.Kernel.RoleTable :=
  rebind [(.eq, address 88), (.eqRefl, address 87), (.eqRec, address 90)]

/-- `fun n m => n` pinned as `Nat.add` is not certified, so not accepted under
that name; unpinned, it is an ordinary definition. -/
def fakeAdd : Ixon.Constant :=
  defn .defn (all (ref 0) (all (ref 0) (ref 0))) (lam (ref 0) (lam (ref 0) (var 1))) [nat]

def addTable : Ix.Kernel.RoleTable := rebind [(.natAdd, address 91)]

/-- Keys attach to addresses, not to contents: `Nat`'s block stored at another
address is not keyed as `Nat`. -/
def natBlockRecord : Ixon.Constant := Id.run do
  let some r := boundRef .nat | return default
  let some (_, c) := builtinPre.records.find? (·.1 == r.block) | return default
  return c

/-- The prelude's record at `a`, if it has one. -/
def preludeRecord (a : Address) : List (Address × Ixon.Constant) :=
  (builtinPre.records.find? (·.1 == a)).toList

/-- `Nat`'s family copied from the prelude byte for byte, at the prelude's own addresses: its
block, its projection records and, `withRec`, its recursor. -/
def natCopy (withRec : Bool) : List (Address × Ixon.Constant) :=
  match boundRef .nat with
  | some r => ([r.block, nat, natZero, natSucc] ++ (if withRec then [bound .natRec] else [])).flatMap preludeRecord
  | none => []

/-! ## A recursor of a block only the fallback supplies -/

/-- The prelude's `Nat.rec` record. -/
def natRecRecord : Option Ixon.Constant := (preludeRecord (bound .natRec)).head?.map (·.2)

/-- `Nat.rec`'s record with the right-hand sides of its two rules swapped: its type, and so its
analysis, is the prelude's, and its rules are ill-typed. -/
def swappedNatRec : Option Ixon.Constant := do
  let c ← natRecRecord
  let .recr r := c.info | none
  let (some r0, some r1) := (r.rules[0]?, r.rules[1]?) | none
  pure { c with info := .recr { r with rules := #[{ r0 with rhs := r1.rhs }, { r1 with rhs := r0.rhs }] } }

/-! ## The role table's own refusals -/

def drop (t : Ix.Kernel.RoleTable) (rs : List Ix.Kernel.Role) : Ix.Kernel.RoleTable :=
  { t with bound := t.bound.filter (!rs.contains ·.1),
           evidence := t.evidence.filter (!rs.contains ·.1) }

def refuses (t : Ix.Kernel.RoleTable) (why : String) : Bool :=
  match t.check with
  | .error e => (e.splitOn why).length > 1
  | .ok () => false

/-! ## Compiled LSpec Suite (111 Reader checks + 48 sub-module checks = 159 total) -/

def suite : LSpec.Spec := do
  LSpec.describe "ReaderTwinFamilies" _root_.Tests.Ix.Kernel.ReaderTwinFamilies.suite
  LSpec.describe "ReaderShape" _root_.Tests.Ix.Kernel.ReaderShape.suite
  LSpec.describe "ReaderResultLet" _root_.Tests.Ix.Kernel.ReaderResultLet.suite
  LSpec.describe "ReaderMotiveLet" _root_.Tests.Ix.Kernel.ReaderMotiveLet.suite

  LSpec.describe "prelude and tables" do
    itBool "defaultTable, builtinPrelude, defaultBinding all ok"
      (defaultTable.isOk && (builtinPrelude (md := .anon)).isOk && defaultBinding.isOk)
    itBool "builtinTable has 103 bound roles and checks ok"
      (builtinTable.bound.size == 103 && builtinTable.check.isOk)
    itBool "builtinTable round-trips via ofBytes"
      ((Ix.Kernel.RoleTable.ofBytes builtinTable.toBytes).isSome)
    itBool "preludeRecursorsUnique ok" (preludeRecursorsUnique.isOk)
    itBool "defaultBinding hash and bytes match builtinTable" (
      match defaultBinding with
      | .ok b => hash b.bytes == b.address && b.bytes == builtinTable.toBytes
      | .error _ => false)
    itBool "all 44 evidence entries match allowed kinds"
      (builtinTable.evidence.size == 44 && builtinTable.evidence.all fun (r, es) =>
        let allowed := (Ix.Kernel.Role.spec (md := .anon) r).evidenceAllowed
        es.size == allowed.length &&
          (es.toList.zip allowed).all fun (e, kind) => kind.all e.isDefeqKind)
    itBool "15 ops evidence entries match fixed kinds" (
      let operations := builtinTable.evidence.filter fun (r, _) =>
        r.spec (md := .anon) matches .ops ..
      operations.size == 15 && operations.all fun (r, es) =>
        let kinds := (r.spec (md := .anon)).evidenceKinds
        es.size == kinds.length && (es.toList.zip kinds).all fun (e, kind) => e.isDefeqKind kind)
    itBool "evidenceOf over prelude resolves only definitional rows" (
      let ev := evidenceOf (contextOf builtinTable #[] [] (builtinPre.records ++ builtinPre.evidence) builtinPre.blobs)
        builtinPre.state builtinTable
      ev.length == 44 && ev.all fun (r, es) =>
        let declared := ((builtinTable.evidence.find? (·.1 == r)).map (·.2)).getD #[]
        let onlyDefinitional := declared.all fun | .defeq => true | .proof _ => false
        es.length == (if onlyDefinitional then declared.size else 0) &&
          es.all fun | .defeq => true | .proof _ => false)
    itBool "builtinPre declaration keys match expected 12 prelude keys"
      ((builtinPre.ix.decls.toList.map (fun d => toString <$> Ix.Kernel.Frontend.preludeKey d)) ==
        ["Eq", "Nat", "PUnit", "Empty", "False", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound",
         "And", "Bool"].map some)
    itBool "core prelude role addresses are non-zero"
      ([eq, eqRefl, nat, natZero, natSucc, quotMk, quotLift].all (· != address 0))
    itBool "prelude records stream passes readStream" (
      match readStream hash builtinTable builtinPre builtinPre.records.toList [] with
      | .ok _ => true
      | .error _ => false)
    itBool "tampered Nat constType declines with .preludeCopy" (
      let tampered : Prelude .anon := { builtinPre with state := { builtinPre.state with
        constTypes := builtinPre.state.constTypes.insert (.role .nat) ([], .sort .zero) } }
      match readStream hash builtinTable tampered builtinPre.records.toList [] with
      | .error .preludeCopy => true
      | _ => false)
    itBool "tampered Nat indBlock nIdx declines with .preludeCopy" (
      let natKey : Ix.Kernel.Key .anon := .role .nat
      let tampered : Prelude .anon := { builtinPre with state := { builtinPre.state with
        indBlocks := match builtinPre.state.indBlocks[natKey]? with
          | some b => builtinPre.state.indBlocks.insert natKey
              { b with types := b.types.map fun t => { t with nIdx := t.nIdx + 1 } }
          | none => builtinPre.state.indBlocks } }
      match readStream hash builtinTable tampered builtinPre.records.toList [] with
      | .error .preludeCopy => true
      | _ => false)
    itBool "empty stream installs 27 prelude constants including Eq.rec and Bool.true"
      ((namesOf []).length == 27 && (namesOf []).contains "Eq.rec" && (namesOf []).contains "Bool.true")

  LSpec.describe "definitions and definition blocks" do
    itBool "accepts definitions" (accepts definitions)
    itBool "definitions contains idNat" ((namesOf definitions).contains (idString (address 10)))
    itBool "definitions contains twoEq" ((namesOf definitions).contains (idString (address 12)))
    itBool "false equation rejected"
      (!accepts [(address 10, idNat), (address 11, twoDef),
        (address 12, defn .thm (apps (ref 0 [0]) [ref 1, ref 2, ref 4]) (apps (ref 5 [0]) [ref 1, ref 4])
          [eq, nat, address 11, natSucc, natZero, eqRefl] [one])])
    itBool "recurDeps of b is [1]"
      ((recurDeps abBlock ⟨.defn, .safe, {}, 0, ref 0, .app (recur 1) (ref 1)⟩).toList == [1])
    itBool "defOrder [{1}, {}] == some #[1, 0]" (defOrder #[Std.HashSet.ofList [1], {}] == some #[1, 0])
    itBool "defOrder [{0}, {}] == some #[0, 1]" (defOrder #[Std.HashSet.ofList [0], {}] == some #[0, 1])
    itBool "defOrder mutual cycle == none" (defOrder #[Std.HashSet.ofList [1], Std.HashSet.ofList [0]] == none)
    itBool "accepts abFixture" (accepts abFixture)
    itBool "abFixture members keyed by projection records"
      ((namesOf abFixture).contains (idString (address 101)) &&
        (namesOf abFixture).contains (idString (address 102)))
    itBool "abFixture false theorem rejected"
      (!accepts ((abFixture.take 3) ++ [(address 103,
        defn .thm (apps (ref 0 [0]) [ref 1, ref 2, .app (ref 5) (ref 3)]) (apps (ref 4 [0]) [ref 1, ref 3])
          [eq, nat, address 101, natZero, eqRefl, natSucc] [one])]))
    itBool "abFixture ill-typed member rejected by kernel" (
      match run (abFixture (abBlock (lam (ref 0) (ref 0)))) with
      | .error (.kernel _ _) => true
      | _ => false)
    itBool "partial mutual block declines with partial reason"
      (declineReason [(address 110, fgBlock .part)] == some "definition with safety 'partial'")
    itBool "partial mutual block matches partial singleton decline reason"
      (declineReason [(address 110, fgBlock .part)] ==
        declineReason [(address 10, defn .defn natToNat (lam (ref 0) (var 0)) [nat] (safety := .part))])
    itBool "unsafe mutual block declines with unsafe reason"
      (declineReason [(address 110, fgBlock .unsaf)] == some "definition with safety 'unsafe'")
    itBool "safe mutual block declines as mutually recursive"
      (declineReason [(address 110, fgBlock .safe)] == some "mutually recursive definition block")
    itBool "mixed safe+partial block declines as partial"
      (declineReason [(address 111, const (.muts #[member (ref 0) (ref 1),
        member (ref 0) (ref 1) .part]) [nat, natZero] [])] == some "definition with safety 'partial'")

  LSpec.describe "inductive, twin recursors, cross-family, projection, quotient, and literals" do
    itBool "accepts twoFixture" (accepts twoFixture)
    itBool "twoFixture contains recursor key" ((namesOf twoFixture).contains (idString (address 24)))
    itBool "twoFixture contains constructor key" ((namesOf twoFixture).contains (idString (address 23)))
    itBool "twoFixture accepted when recursor precedes block"
      (accepts [(address 24, twoRec), (address 20, twoBlock), (address 21, iPrj (address 20)),
        (address 22, cPrj (address 20) 0), (address 23, cPrj (address 20) 1), (address 25, twoIota)])
    itBool "twoFixture wrong ι branch rejected"
      (!accepts (twoFixture.take 5 ++ [(address 25,
        let sz := Ixon.Expr.app (ref 4) (ref 3)
        defn .thm
          (apps (ref 0 [0]) [ref 1, apps (ref 2 [0]) [lam (ref 6) (ref 1), ref 3, sz, ref 5], ref 3])
          (apps (ref 7 [0]) [ref 1, ref 3])
          [eq, nat, address 24, natZero, natSucc, address 23, address 21, eqRefl] [one])]))
    itBool "inductive without recursor fails at kernel" (
      match run (twoFixture.take 4) with
      | .error (.kernel _ _) => true
      | _ => false)
    itBool "twoRecTwin emitted as standalone twin indDecl" (
      let r := rekeyed (twoFixture.take 5 ++ [(address 26, twoRecTwin)])
      match readStream hash (renameTable r builtinTable) builtinPre r.records r.blobs with
      | .ok (_, decls) =>
        let twinKey : Ix.Kernel.Key .anon := .id (r.rename (address 26))
        decls.any fun
          | .indDecl [.recInfo cv 3 3 [_, _]] 0 => cv.name == twinKey
          | _ => false
      | .error _ => false)
    itBool "twoRecTwin fails at kernel" (
      match run (twoFixture.take 5 ++ [(address 26, twoRecTwin)]) with
      | .error (.kernel _ _) => true
      | _ => false)
    itBool "twoRecTwinBadK fails at reader malformed" (
      match run (twoFixture.take 5 ++ [(address 26, twoRecTwinBadK)]) with
      | .error (.read _ (.malformed _)) => true
      | _ => false)
    itBool "crossFamilyRead false false fails" (!crossFamilyRead false false)
    itBool "crossFamilyRead true false fails" (!crossFamilyRead true false)
    itBool "crossFamilyRead false true succeeds" (crossFamilyRead false true)
    itBool "crossFamilyRead true true fails" (!crossFamilyRead true true)
    itBool "accepts crossFamilyFixture false" (accepts (crossFamilyFixture false))
    itBool "accepts pFixture" (accepts pFixture)
    itBool "pFixture wrong projection field rejected"
      (!accepts (pFixture.take 5 ++ [(address 35,
        defn .thm (apps (ref 0 [0]) [ref 1, .app (ref 2) (apps (ref 3) [ref 4, .app (ref 5) (ref 4)]),
          .app (ref 5) (ref 4)])
          (apps (ref 6 [0]) [ref 1, .app (ref 5) (ref 4)])
          [eq, nat, address 34, address 32, natZero, natSucc, eqRefl] [one])]))
    itBool "accepts quotIota" (accepts [(address 40, quotIota)])
    itBool "accepts litEq with blob 2" (accepts [(address 42, litEq)] [(address 41, ⟨#[2]⟩)])
    itBool "rejects litEq with blob 3" (!accepts [(address 42, litEq)] [(address 41, ⟨#[3]⟩)])
    itBool "missing literal blob fails at reader malformed" (
      match run [(address 42, litEq)] with
      | .error (.read _ (.malformed _)) => true
      | _ => false)
    itBool "accepts strings with stringTable" (accepts strings strBlobs stringTable)
    itBool "rejects strings with wrong length blob"
      (!accepts strings [(address 80, "abc".toUTF8), (address 81, ⟨#[97]⟩), (address 82, ⟨#[98]⟩)] stringTable)
    itBool "rejects strings without stringTable" (!accepts strings strBlobs)
    itBool "literalKinds detects nat and string literals"
      (literalKinds strEq == (true, true) && literalKinds litEq == (true, false) &&
        literalKinds charOfNat == (false, false))
    itBool "literalEdges for strEq lists nat and string support blocks"
      ((literalEdges (namesUnder stringTable strings) strings.toArray)[address 75]? ==
        some #[natBlock, address 70, address 74, address 50, address 60, address 64])
    itBool "literalEdges for stringOfList is none"
      (((literalEdges (namesUnder stringTable strings) strings.toArray)[address 74]?).isNone)
    itBool "literalEdges for litEq lists natBlock"
      ((literalEdges (namesUnder builtinTable []) #[(address 42, litEq)])[address 42]? == some #[natBlock])

  LSpec.describe "nested-through-nested LTree and canonical universe levels" do
    itBool "lTreeStream length == 19" (lTreeStream.length == lTreeRecords.length && lTreeRecords.length == 19)
    itBool "lTreeMotiveHeads order is [LTree, List, LNode]"
      (lTreeMotiveHeads ==
        some [toString (lTreeKey (.member lTreeBlock 0)).get!, "List",
          toString (lTreeKey (.member lNodeBlock 0)).get!])
    itBool "lTreeNames non-empty and unique"
      (!lTreeNames.isEmpty && lTreeNames.eraseDups.length == lTreeNames.length)
    itBool "lTree pack_0 emitted once"
      ((lTreeNames.filter
        (· == toString (lTreeKey (.member lTreeBlock 0)).get! ++ "._model._impl.pack_0")).length == 1)
    itBool "lTreeStream installs LTree, 3 recursors, and LNode" (
      match checkBytesWith hash builtinBinding builtinPre limits lTreeStream [] with
      | .ok env =>
        let names := env.consts.map (·.name)
        (lTreeKey (.member lTreeBlock 0)).any names.contains && lTreeRecKeys.length == 3 &&
          lTreeRecKeys.all names.contains && (lTreeKey (.member lNodeBlock 0)).any names.contains
      | .error _ => false)
    itBool "levelStream length == 9" (levelStream.length == levelRecords.length && levelRecords.length == 9)
    itBool "subtypeLevel and eqLevel agree on all valuations in 0..5"
      ((List.range 6).all fun i => (List.range 6).all fun j =>
        let φ : Ix.Kernel.LevelParam → Nat := fun n => if n == 0 then i else if n == 1 then j else 0
        Ix.Kernel.Level.eval φ subtypeLevel == Ix.Kernel.Level.eval φ eqLevel)
    itBool "Level.leq subtypeLevel eqLevel == some true" (Ix.Kernel.Level.leq subtypeLevel eqLevel == some true)
    itBool "Level.leq eqLevel subtypeLevel == some true" (Ix.Kernel.Level.leq eqLevel subtypeLevel == some true)
    itBool "Level.isEquiv subtypeLevel eqLevel == some true" (Ix.Kernel.Level.isEquiv subtypeLevel eqLevel == some true)
    itBool "Level.Geran.leq lx subtypeLevel (-1)" (Ix.Kernel.Level.Geran.leq lx (subtypeLevel) (-1))
    itBool "levelStream theorem accepted" (
      match checkBytesWith hash builtinBinding builtinPre limits levelStream [] with
      | .ok env => (env.consts.map (toString ·.name)).contains
          (idString ((addressOfHex levelTheorem).getD (address 0)))
      | .error _ => false)

  LSpec.describe "negative: pinned names, fallback recursors, malformed records, role table, and binding" do
    itBool "fakeEq under Eq block address rejected with mismatch" (
      match checkBytesWith hash builtinBinding builtinPre limits (encode fakeEq) [] with
      | .error e@(.mismatch .records 0 a) => a == eqBlock && e.outcome == .rejected
      | _ => false)
    itBool "ownEq pinned as Eq declines with preludeCopy" (
      match run ownEq (table := eqTable) with
      | .error e@.preludeCopy => e.outcome == .declined
      | _ => false)
    itBool "fakeAdd rejected when pinned as Nat.add" (!accepts [(address 91, fakeAdd)] (table := addTable))
    itBool "fakeAdd accepted when unpinned" (accepts [(address 91, fakeAdd)])
    itBool "copied Nat block keyed by reconstructed projection address" (
      let cx := contextOf (md := .anon) builtinTable #[(address 92, natBlockRecord)] [] builtinPre.records
        (reconstruct := Ix.Kernel.Admission.projectionAddress hash)
      let projection := Ix.Kernel.Admission.projectionAddress hash cx.store (.member (address 92) 0)
      match cx.memberKey (.member (address 92) 0) with
      | .ok (.id a) => projection == some a && a != address 92
      | _ => false)
    itBool "copied Nat block without reconstruction declines memberKey" (
      let cx := contextOf (md := .anon) builtinTable #[(address 92, natBlockRecord)] [] builtinPre.records
      match cx.memberKey (.member (address 92) 0) with
      | .error (.declined _) => true
      | _ => false)
    itBool "natCopy true/false lengths" ((natCopy true).length == 5 && (natCopy false).length == 4)
    itBool "natCopy true passes readStream" (
      match readStream hash builtinTable builtinPre (natCopy true) [] with
      | .ok _ => true
      | .error _ => false)
    itBool "natCopy false leaves prelude Nat recursor out of index" (
      let cx := contextOf (md := .anon) builtinTable (natCopy false).toArray [] builtinPre.records
      match boundRef .nat with
      | some r => (buildIndex cx.store builtinPre.records).blocks.contains r.block && !cx.index.blocks.contains r.block
      | none => false)
    itBool "natCopy false declines with preludeCopy" (
      match readStream hash builtinTable builtinPre (natCopy false) [] with
      | .error .preludeCopy => true
      | _ => false)
    itBool "natRecRecord and swappedNatRec are distinct"
      (natRecRecord.isSome && swappedNatRec.isSome && swappedNatRec != natRecRecord)
    itBool "prelude Nat.rec alone accepted" (natRecRecord.any fun c => accepts [(address 71, c)])
    itBool "swappedNatRec alone declines" (
      swappedNatRec.any fun c =>
        declineReason [(address 71, c)] == some "recursor whose inductive block is not in the input")
    itBool "swappedNatRec in muts block declines" (
      swappedNatRec.any fun c => match c.info with
        | .recr r => declineReason [(address 71, { c with info := .muts #[.recr r] })] ==
            some "recursor whose inductive block is not in the input"
        | _ => false)
    itBool "swappedNatRec beside Nat block fails kernel check (not declined)" (
      swappedNatRec.any fun c =>
        match boundRef .nat with
        | some r =>
          let cs := ([r.block, nat, natZero, natSucc].flatMap preludeRecord) ++ [(address 71, c)]
          !accepts cs && (declineReason cs).isNone
        | none => false)
    itBool "Ctx.keys maps record addresses and prelude roles" (
      let cx := contextOf (md := .anon) builtinTable #[(address 93, idNat)] [] builtinPre.records
      let natRef := boundRef .nat
      cx.keys.byAddress[address 93]? == some (.id (address 93)) &&
        cx.keys.address[ConstRef.member (address 93) 0]? == some (address 93) &&
        (cx.memberKey (.member (address 93) 0)).toOption == some (.id (address 93)) &&
        natRef.isSome && natRef.all fun r => (cx.memberKey r).toOption == some (.role .nat))
    itBool "duplicate record rejected at byte stage" (
      match run [(address 10, idNat), (address 10, idNat)] with
      | .error (.duplicate .records 1 a) => a == (rekeyed [(address 10, idNat)]).rename (address 10)
      | _ => false)
    itBool "duplicate decoded record rejected by reader" (
      match checkConstantsWith hash builtinTable builtinPre
          [(address 10, idNat), (address 10, idNat)] [] with
      | .error (.read 1 (.malformed _)) => true
      | _ => false)
    itBool "dangling projection rejected as malformed" (
      match run [(address 21, iPrj (address 99))] with
      | .error (.read 0 (.malformed _)) => true
      | _ => false)
    itBool "dangling reference rejected as malformed" (
      match run [(address 11, twoDef)] with
      | .error (.read 0 (.malformed _)) => true
      | _ => false)
    itBool "unsafe definition declines" (
      match run [(address 10, defn .defn (all (ref 0) (ref 0)) (lam (ref 0) (var 0)) [nat] (safety := .unsaf))] with
      | .error (.read 0 (.declined _)) => true
      | _ => false)
    itBool "partial definition declines" (
      match run [(address 10, defn .defn (all (ref 0) (ref 0)) (lam (ref 0) (var 0)) [nat] (safety := .part))] with
      | .error (.read 0 (.declined _)) => true
      | _ => false)
    itBool "non-canonical record under own hash fails at decode" (
      match checkBytesWith hash builtinBinding builtinPre limits [(hash ⟨#[0xff]⟩, ⟨#[0xff]⟩)] [] with
      | .error (.decode 0 _ _) => true
      | _ => false)
    itBool "non-canonical record under wrong key fails at authentication" (
      match checkBytesWith hash builtinBinding builtinPre limits [(address 10, ⟨#[0xff]⟩)] [] with
      | .error (.mismatch .records 0 a) => a == address 10
      | _ => false)
    itBool "RoleTable.check refuses bumped version"
      (refuses { builtinTable with version := Ix.Kernel.specVersion + 1 } s!"version {Ix.Kernel.specVersion + 1}")
    itBool "RoleTable.check refuses role bound twice"
      (refuses { builtinTable with bound := builtinTable.bound.push (.nat, address 1) } "bound twice")
    itBool "RoleTable.check refuses address bound to two roles"
      (refuses (rebind [(.natAdd, bound .natSub)]) "bound to two roles")
    itBool "RoleTable.check refuses incomplete block"
      (refuses (drop builtinTable [.eqRefl]) "its block's")
    itBool "RoleTable.check refuses missing dependency"
      (refuses (drop builtinTable [.natPred]) "a dependency")
    itBool "RoleTable.check refuses bound op without evidence"
      (refuses { builtinTable with evidence := builtinTable.evidence.filter (·.1 != .natDiv) } "without evidence")
    itBool "RoleTable.check refuses evidence for role with no equations"
      (refuses { builtinTable with evidence := builtinTable.evidence.push (.nat, #[]) } "has no equations")
    itBool "RoleTable.check refuses mismatched evidence kind"
      (refuses { builtinTable with evidence := builtinTable.evidence.map fun (r, es) =>
          (r, if r == .natDiv then es.map fun _ => .defeq else es) } "does not match")
    itBool "RoleTable.check refuses truncated evidence"
      (refuses { builtinTable with evidence := builtinTable.evidence.map fun (r, es) =>
          (r, if r == .natAdd then es.pop else es) } "does not match")
    itBool "RoleTable.check refuses dropping string literal support alone"
      (refuses (drop builtinTable [.string, .stringOfList]) "a dependency")
    itBool "RoleTable.check accepts dropping string support together with string ops"
      ((drop builtinTable [.string, .stringOfList, .stringDecEq,
        .stringToByteArray, .stringAppend, .stringUtf8ByteSize, .stringBack]).check.isOk)
    itBool "RoleTable.ofBytes rejects trailing byte"
      ((Ix.Kernel.RoleTable.ofBytes (builtinTable.toBytes.push 0)).isNone)
    itBool "RoleTable.ofBytes rejects wrong tag byte"
      ((Ix.Kernel.RoleTable.ofBytes ⟨builtinTable.toBytes.data.set! 1 0x02⟩).isNone)
    itBool "RoleTable.ofBytes rejects out-of-order bound roles"
      ((Ix.Kernel.RoleTable.ofBytes { builtinTable with bound := builtinTable.bound.reverse }.toBytes).isNone)
    itBool "checkBytesWith rejects binding hash mismatch" (
      match checkBytesWith hash ⟨address 1, builtinTable.toBytes⟩ builtinPre limits [] [] with
      | .error (.binding (.mismatch a)) => a == address 1
      | _ => false)
    itBool "checkBytesWith rejects malformed binding table" (
      match checkBytesWith hash (bindingOf { builtinTable with version := Ix.Kernel.specVersion + 1 })
          builtinPre limits [] [] with
      | .error (.binding (.malformed _)) => true
      | _ => false)
    itBool "checkBytesWith rejects truncated binding decode" (
      match checkBytesWith hash ⟨hash ⟨#[0xe8]⟩, ⟨#[0xe8]⟩⟩ builtinPre limits [] [] with
      | .error (.binding .decode) => true
      | _ => false)

/-! ## The keys a reading gives -/

example {cx : Ctx .anon} {a : Address} {k : CName .anon} (h : cx.keyAt a = .ok k) :
    keyOfAddress cx.store cx.roles a = some k :=
  Ctx.keyAt_eq_ok.mp h

/-- info: 'Ix.Kernel.Reader.Ctx.keyAt_eq_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ctx.keyAt_eq_ok

/-! ## Model existence -/

example (V : Type) [Ix.Kernel.SetTheory V] {binding : Binding} {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : checkBytes hash binding limits records blobs = .ok env) : Nonempty (Ix.Kernel.Model V env) :=
  checkBytes_has_model V h

example (V : Type) [Ix.Kernel.SetTheory V] {env : Ix.Kernel.Env .anon}
    (h : run strings strBlobs stringTable = .ok env) : Nonempty (Ix.Kernel.Model V env) :=
  checkBytesWith_has_model V h

end Tests.Ix.Kernel.Reader
