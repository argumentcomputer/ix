import IxCK.Kernel.Admission.PrepareStored
import IxCK.Fixtures.Authentic
import IxCK.Kernel.CheckDecl

/-! # A recursor's stored level count

The reader decides whether a recursor eliminates into every universe from its stored level
count (`buildIndex`: `large := r.lvls = n + 1`, for a block of `n` level parameters) and
gives it `n + 1` level parameters when large, `n` otherwise (`recLps`). It declines any other
count (`readRecursor`), which would otherwise read as small and be invisible downstream.

The fixture: `TwoP : Prop | a | b`, whose recursor eliminates into `Prop` only, with its
stored level count `0` (Lean's) and forged to `2`. The reader reads Lean's and declines the
forged one. The installer is handed the block's stored records as the reader produces them
from the decoded records (`readStreamWithStored`): it accepts Lean's block, and refuses a
block whose inductive record's index count is forged (a hashed field the lowered declaration
does not carry, so neither the reader nor the shipped checker sees it; G1 pins it to Lean's
index count). The records are hashed here with a stand-in function
(`standInHash`); nothing in this file authenticates them.
-/

open Ix.Kernel.Reader
open Tests.Ix.Kernel.Authentic (rekey Rekeyed)

namespace Tests.Ix.Kernel.RecursorLevelCount

def address (tag : UInt8) : Address := ⟨⟨Array.replicate 32 tag⟩⟩

abbrev E := Ixon.Expr

def all (t b : E) : E := .leanAll t b
def lam (t b : E) : E := .leanLam t b
def ref (i : Nat) (us : List Nat := []) : E := .ref i.toUInt64 (us.toArray.map (·.toUInt64))
def recur (i : Nat) (us : List Nat := []) : E := .recur i.toUInt64 (us.toArray.map (·.toUInt64))
def var (i : Nat) : E := .var i.toUInt64
def sort (i : Nat) : E := .sort i.toUInt64

def const (info : Ixon.ConstantInfo) (refs : List Address) (univs : List Ixon.Univ) : Ixon.Constant :=
  ⟨info, #[], refs.toArray, univs.toArray, #[]⟩

def iPrj (block : Address) (i : Nat := 0) : Ixon.Constant := const (.iPrj ⟨i.toUInt64, block⟩) [] []
def cPrj (block : Address) (c : Nat) (i : Nat := 0) : Ixon.Constant :=
  const (.cPrj ⟨i.toUInt64, c.toUInt64, block⟩) [] []

/-- A stand-in for the admission hash: four FNV-1a passes with distinct offsets. -/
def standInHash (bytes : ByteArray) : Address := Id.run do
  let mut out : Array UInt8 := #[]
  for seed in [0:4] do
    let mut h : UInt64 := 14695981039346656037 + seed.toUInt64
    for b in bytes.data do
      h := (h ^^^ b.toUInt64) * 1099511628211
    for i in [0:8] do
      out := out.push ((h >>> (8 * i).toUInt64) &&& 0xff).toUInt8
  return ⟨⟨out⟩⟩

def builtinTable : Ix.Kernel.RoleTable := match defaultTable with | .ok t => t | .error _ => default
def builtinPre : Prelude .anon := match builtinPrelude with | .ok p => p | .error _ => default

/-- `TwoP : Prop | a | b`, with its inductive record's index count `indices` (Lean's: `0`). -/
def twoPBlock (indices : Nat := 0) : Ixon.Constant :=
  const (.muts #[.indc ⟨false, 0, 0, indices.toUInt64, sort 0,
    #[⟨false, 0, 0, 0, 0, .inherited, recur 0⟩, ⟨false, 0, 1, 0, 0, .inherited, recur 0⟩]⟩]) [] [.zero]

/-- `TwoP.rec : (motive : TwoP → Prop) → motive a → motive b → (t : TwoP) → motive t`, with
the stored level count `lvls`. -/
def twoPRec (lvls : Nat) : Ixon.Constant :=
  let motive : E := all (ref 0) (sort 0)
  let typ := all motive (all (.app (var 0) (ref 1)) (all (.app (var 1) (ref 2))
    (all (ref 0) (.app (var 3) (var 0)))))
  let pre (body : E) : E := lam motive (lam (.app (var 0) (ref 1)) (lam (.app (var 1) (ref 2)) body))
  const (.recr ⟨false, false, lvls.toUInt64, 0, 0, 1, 2, typ, #[⟨0, pre (var 1)⟩, ⟨0, pre (var 0)⟩]⟩)
    [address 21, address 22, address 23] [.zero]

def fixture (lvls : Nat) (indices : Nat := 0) : Rekeyed :=
  rekey standInHash
    [(address 20, twoPBlock indices), (address 21, iPrj (address 20)), (address 22, cPrj (address 20) 0),
     (address 23, cPrj (address 20) 1), (address 24, twoPRec lvls)]

/-- The fixture's own inductive declaration (the last one read) and the declarations
before it. -/
def split (ds : Array (Ix.Kernel.Declaration .anon)) :
    Option (Array (Ix.Kernel.Declaration .anon) × Ix.Kernel.Declaration .anon) :=
  match (ds.toList.zipIdx.filter fun (d, _) => d matches .indDecl ..).getLast? with
  | some (d, i) => some (ds.extract 0 i, d)
  | none => none

/-- The read declarations of the fixture, after the prelude's, and the stored records the
reader produced for each inductive block. -/
def readOf (lvls : Nat) (indices : Nat := 0) :
    Except Ix.Kernel.Admission.Error (Ix.Kernel.Evidences .anon ×
      Array (Ix.Kernel.Declaration .anon) ×
      List (Ix.Kernel.Key .anon × Ix.Kernel.BlockRecords .anon)) := do
  let r := fixture lvls indices
  let (ev, decls, stored) ←
    Ix.Kernel.Admission.readStreamWithStored standInHash builtinTable builtinPre r.records r.blobs
  pure (ev, Ix.Kernel.Frontend.preparePrelude builtinPre.ix decls, stored)

/-- The reader's refusal of the fixture, if any. -/
def readError (lvls : Nat) : Option String :=
  match readOf lvls with
  | .ok _ => none
  | .error (.read _ e) => some (toString e)
  | .error _ => some ""

/-- The stored records the reader produced for the block keyed by its first member `TwoP`. -/
def storedOf (lvls : Nat) (indices : Nat := 0) : Option (Ix.Kernel.BlockRecords .anon) :=
  match readOf lvls indices with
  | .ok (_, ds, stored) => match split ds with
    | some (_, .indDecl (.indInfo cv _ :: _) _) => (stored.find? (·.1 == cv.name)).map (·.2)
    | _ => none
  | .error _ => none

/-- The record fields of `storedOf`, without the constructor types. -/
def storedFields (lvls : Nat) (indices : Nat := 0) :
    Option (List Ix.Kernel.Inductives.Gate.IndRecord ×
      List (List (Bool × Nat × Nat × Nat × Nat)) × List Ix.Kernel.Inductives.Gate.RecRecord) :=
  (storedOf lvls indices).map fun b =>
    (b.inds, b.ctors.map (·.map fun c => (c.isUnsafe, c.lvls, c.cidx, c.params, c.fields)), b.recs)

/-- The level parameters of the fixture's read recursors. -/
def readRecs (lvls : Nat) : List (List Nat) :=
  match readOf lvls with
  | .ok (_, ds, _) => match split ds with
    | some (_, .indDecl block _) => block.filterMap fun
      | .recInfo cv _ _ _ => some cv.levelParams
      | _ => none
    | _ => []
  | .error _ => []

/-- The fixture through the shipped checker. -/
def accepts (lvls : Nat) (indices : Nat := 0) : Bool :=
  match readOf lvls indices with
  | .ok (ev, ds, _) => (Ix.Kernel.Cached.checkDecls .verified ev ds).isOk
  | .error _ => false

/-- The fixture through the installer's entry, every declaration but the block through the
shipped step's environment: the prelude's declarations are installed by `checkDecls`, then
the block by `checkDeclU` with the stored records the reader produced for it. -/
def installerAccepts (lvls : Nat) (indices : Nat := 0) : Bool :=
  match readOf lvls indices with
  | .ok (ev, ds, _) =>
    match split ds with
    | some (pre, d@(.indDecl _ _)) =>
      match Ix.Kernel.Cached.checkDecls .verified ev pre with
      | .ok env =>
        (Ix.Kernel.checkDeclU .verified (Ix.Kernel.pureOps .verified) ev env d
          (storedOf lvls indices)).isOk
      | .error _ => false
    | _ => false
  | .error _ => false

-- Lean's count reads to a recursor at no level parameter; the forged count is declined
#guard readRecs 0 == [[]]
#guard readError 0 == none
#guard ((readError 2).map fun m => m.startsWith "declined: recursor" &&
  m.endsWith "2 universe parameters for a block of 0").getD false
-- the shipped checker accepts Lean's; the forged one never reaches it
#guard accepts 0
#guard !accepts 2
-- the stored records are the decoded records' fields
#guard storedFields 0 == some ([⟨false, 0, 0, 0⟩], [[(false, 0, 0, 0, 0), (false, 0, 1, 0, 0)]],
  [⟨false, false, 0, 0, 0, 1, 2, [0, 0]⟩])
#guard storedFields 0 1 == some ([⟨false, 0, 0, 1⟩], [[(false, 0, 0, 0, 0), (false, 0, 1, 0, 0)]],
  [⟨false, false, 0, 0, 0, 1, 2, [0, 0]⟩])
-- the shipped checker accepts the forged index count, which it never sees; the installer,
-- handed the reader's records, accepts Lean's block and refuses the forged one
#guard accepts 0 1
#guard installerAccepts 0
#guard !installerAccepts 0 1

open Ix.Kernel.Frontend (preparePreludeWithStored)

/-- Run the uniform fold over both the checked prelude and the fixture, without
providing any records by hand. -/
def uniformResult (lvls indices : Nat) : Except String Unit := do
  let r := fixture lvls indices
  let (ev, pairs) ← (Ix.Kernel.Admission.prepareStoredStream
    standInHash builtinTable r.records r.blobs).mapError fun
      | .inl err => toString err
      | .inr key => s!"duplicate block records for {key}"
  discard <| (Ix.Kernel.checkDeclsU .verified (Ix.Kernel.pureOps .verified) ev pairs.toList).mapError toString

/-- The prelude supplies seven inductive families. When the stream supplies the same
declarations with no records, it must not inherit those seven fallback records. -/
def preludeSources : Except String (Nat × Nat × Bool) := do
  let (pre, pinned) ← preludeForWithStored (md := .anon) builtinTable
  let supplied ← (preparePreludeWithStored pre.ix pinned pre.ix.decls []).mapError toString
  let synthesized ← (preparePreludeWithStored pre.ix pinned #[] []).mapError toString
  let duplicate := preparePreludeWithStored pre.ix pinned pre.ix.decls (pinned ++ pinned)
  return ((supplied.filter (·.2.isSome)).size, (synthesized.filter (·.2.isSome)).size,
    duplicate.isOk)

#guard (uniformResult 0 0).isOk
#guard match uniformResult 0 1 with
  | .error e => e == "invalid: G1: inductive record: index count differs from Lean's"
  | .ok _ => false
#guard match uniformResult 2 0 with
  | .error e => e.endsWith "2 universe parameters for a block of 0"
  | .ok _ => false
#guard preludeSources.toOption == some (0, 7, false)

end Tests.Ix.Kernel.RecursorLevelCount
