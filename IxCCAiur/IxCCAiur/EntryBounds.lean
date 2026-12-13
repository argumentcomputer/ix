import IxCCAiur.StructuredEntry
import IxCC.Src.AutoHints

/-! # Entry-field bound report

A structured entry seeds shape inference with the bounds its readers rely on: a `ByteList`
byte below `256`, a digest word below `2^32 + 1`. Inference is monovariant per FIR inductive,
and Ixon addresses inductives by content, so every Lean type with the same constructor shapes
(`nil | cons Nat self` is shared by byte, bit and `Nat` lists) becomes one inductive with one
field shape. A producer of the merged type that builds an unbounded field widens the seeded
field too, and every byte-level product in the readers then needs 56-bit range checks.

The report is untrusted: it reads the checked certificate and changes nothing. It lists each
seeded field whose final shape exceeds its seed, the Lean constructors that share the
constructor's address, and the functions that construct it with an argument above the seed.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.EntryBounds

open IxCC.Fir (Program Code Alt Arg)
open IxCC.Shape (Shape)

/-- A seeded field: the Lean constructor, the field's index among the FIR fields, and the
exclusive bound the entry seed gives it. -/
structure Seeded where
  ctor : String
  field : Nat
  bound : Nat
  deriving Repr, Inhabited

/-- Whether every value of shape `s` is below `bound`. -/
def shapeWithin (bound : Nat) : Shape → Bool
  | .natLt b => b ≤ bound
  | .word w => 2 ^ w.bits ≤ bound
  | .irr => true
  | _ => false

mutual
/-- Argument lists of every constructor application of `key` in a code tree. -/
def ctorArgs (key : Key.CtorKey) : Code → List (List Arg)
  | .bind _ (.ctor c args) k => (if c.key == key then [args] else []) ++ ctorArgs key k
  | .bind _ _ k => ctorArgs key k
  | .jp _ _ _ body k => ctorArgs key body ++ ctorArgs key k
  | .case _ alts dflt => altsArgs key alts ++ optArgs key dflt
  | _ => []
def altsArgs (key : Key.CtorKey) : List Alt → List (List Arg)
  | [] => []
  | .mk _ b :: rest => ctorArgs key b ++ altsArgs key rest
def optArgs (key : Key.CtorKey) : Option Code → List (List Arg)
  | none => []
  | some c => ctorArgs key c
end

/-- Source constructor ids to their Lean names; constructors merged by address keep all names. -/
def namesByCid (names : Std.HashMap String Ixon.Address) (src : Src.Program) :
    Std.HashMap Src.CId (List String) :=
  names.fold (init := {}) fun m n a =>
    match src.lookup a with
    | some c => m.insert c (n :: m.getD c [])
    | none => m

/-- One line per seeded field widened past its seed; empty when every seed holds. -/
def report (names : Std.HashMap String Ixon.Address) (src : Src.Program) (P : Program)
    (cert : Fir.Shape.ShapeCert) (seeded : List Seeded) : List String :=
  let byCid := namesByCid names src
  let label (fid : Fir.FunId) (f : Fir.Fun) : String :=
    match f.key with
    | .const c _ => ((byCid.getD c []).toArray.qsort (· < ·)).toList.headD s!"f{fid}"
    | _ => s!"f{fid}"
  seeded.filterMap fun s => do
    let addr ← names[s.ctor]?
    let cid ← src.lookup addr
    let key : Key.CtorKey := .src cid
    let shapes := cert.datas.filterMap fun D =>
      (D.ctors.find? (·.1 == key)).bind fun (_, fs) => fs[s.field]?
    guard (shapes.isEmpty || shapes.any (!shapeWithin s.bound ·))
    let shared := ((byCid.getD cid []).filter (· != s.ctor)).toArray.qsort (· < ·)
    let widening := P.funList.filterMap fun (fid, f) =>
      let fs := cert.fn fid
      if (ctorArgs key f.body).any (fun args =>
          match args[s.field]? with
          | some a => !shapeWithin s.bound (Fir.Shape.argShape fs a)
          | none => false)
      then some (label fid f) else none
    let shown := (widening.toArray.qsort (· < ·)).toList
    pure s!"{s.ctor} field {s.field}: seeded below {s.bound}, inferred \
      {(shapes.map fun sh => (repr sh).pretty 120)}; same address as {shared.toList}; \
      widened by {shown.take 12}{if shown.length > 12 then s!" (+{shown.length - 12})" else ""}"

/-- The fields the StarkWire entry seed bounds. -/
def starkWireSeeded : List Seeded :=
  { ctor := "StarkWire.ByteList.cons", field := 0, bound := 256 } ::
  (List.range 8).map fun i => { ctor := "StarkWire.Digest32Words.mk", field := i, bound := 2 ^ 32 + 1 }

/-- Marker the driver's `--require-entry-bounds` looks for in the shape diagnostic. -/
def widenedMarker : String := "entry-bounds: widened"

/-- Diagnostic suffix for `report`. -/
def diagSuffix (lines : List String) : String :=
  if lines.isEmpty then "; entry-bounds: ok"
  else s!"; {widenedMarker} [{"; ".intercalate lines}]"

end IxCC.AiurBackend.EntryBounds
