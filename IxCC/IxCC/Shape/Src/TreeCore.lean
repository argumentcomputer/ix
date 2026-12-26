import IxCC.Shape.Src.HookCore
import IxCC.Recheck.Rc.Types

/-!
# Executable core of first-order tree-root shape checks (`IxCC.Shape.Src.TreeCore`)

Executable definitions for `IxCC.Shape.Src.Tree` (`arrPinsOk`, `wordPinsOk`, `readsOkBase`,
`notStrCtor`, `wrapperField?`, `strPinsOk`, `strReads`, `readsOk`, `fieldsRead`, `ctorReads`,
`mapReads`, `treeRootOkOn`, `treeRootOk`, `rcEnumRootOk`, `rcRootOk`, `rcRootsOk`, `rcCheckShaped`,
`rcRunShapedTree`, `pairsOf`, `treeMap`, `natParamsOf`, `treeMapsFor`, `aritiesFor`, `treeMapOn`,
`rcDataRootOk`, `artTys`, `artEnumRootOk`, `artDataRootOk`), separated from soundness proofs
(`IxCC.Shape.Src.Tree`) so production binaries do not import `IxCC.Shape.Src.JudgmentT`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Shape (Shape arrows)

/-! ## The decision -/

/-- The pinned array constructors the source reads (`asArray?`, `asList?`) are the ones erasure
reads, and erasure emits arrays: an `Array.mk` over a `List` spine erases to an array value. -/
def arrPinsOk (p : Program) (I : IxCC.Lam.Erase.Input) : Bool :=
  I.hasArray && I.arrayPinsOkB && p.known.arrayMk == I.known.arrayMk &&
    p.known.listNil == I.known.listNil && p.known.listCons == I.known.listCons

/-- The pinned word constructors of width `w` the source reads (`asWord?`) are the ones erasure
reads, and they unbox, so a word of width `w` erases to its number. -/
def wordPinsOk (p : Program) (I : IxCC.Lam.Erase.Input) (w : Width) : Bool :=
  I.wordUnboxAtB w && p.known.wordCtors.lookup w == I.known.wordCtors.lookup w &&
    p.known.bitVecOfFin == I.known.bitVecOfFin && p.known.finMk == I.known.finMk

/-- A shape read at a readback type, structurally, under a map from data entries to the
signature's inductives: `nat` and a word at `.nat`; a data entry at an inductive it is paired
with in `m`; an array at an array type when its elements are read at the element type. -/
def readsOkBase (p : Program) (I : IxCC.Lam.Erase.Input) (m : List (Nat × Nat)) :
    Shape → Rt.FoTy → Bool
  | .nat, .nat => true
  | .word w, .nat => wordPinsOk p I w
  | .data d, .ind i => decide ((d, i) ∈ m)
  | .arr e _, .arr t => arrPinsOk p I && readsOkBase p I m e t
  | _, _ => false

/-- Not the pinned `String.ofByteArray`: a string literal's value (E9) is read as that
constructor but erases to the literal's own image, so no entry of it is read. -/
def notStrCtor (p : Program) (c : CId) : Bool := !(p.known.stringOfByteArray == some c)

/-- The field shape a data entry erases to: the entry has one constructor, whose inductive
erasure unboxes at field `j`, and the constructor's field `j` has this shape. Not the `String` entry (`notStrCtor`). -/
def wrapperField? (p : Program) (I : IxCC.Lam.Erase.Input) (datas : List DataDecl) (d : Nat) :
    Option Shape :=
  match datas[d]? with
  | some D =>
    match D.ctors with
    | [k] =>
      if notStrCtor p k.1 then
        match I.decl? k.1 with
        | some (.ctor _ _ ind _ _ _ _) => (I.unbox? ind []).bind fun j => k.2[j]?
        | _ => none
      else none
    | _ => none
  | none => none

/-- The string pins the source reads (`Program.strExpand?`: `String.ofByteArray`, `ByteArray.mk`,
`UInt8`, the word tower, `Array.mk` and the list spine) are the ones erasure reads, and erasure
reads a string through its byte field (`Input.strArrB`): `String.ofByteArray` and `ByteArray.mk`
unbox at field 0, and a string literal erases to the native array of its UTF-8 bytes. -/
def strPinsOk (p : Program) (I : IxCC.Lam.Erase.Input) : Bool :=
  I.strArrB && p.known.stringOfByteArray == I.known.stringOfByteArray &&
    p.known.byteArrayMk == I.known.byteArrayMk && p.known.uint8 == I.known.uint8 &&
    decide (p.known.wordCtors = I.known.wordCtors) &&
    p.known.bitVecOfFin == I.known.bitVecOfFin && p.known.finMk == I.known.finMk &&
    p.known.arrayMk == I.known.arrayMk && p.known.listNil == I.known.listNil &&
    p.known.listCons == I.known.listCons

/-- **The `String` entry `d` read at `ty`, through its byte field.** The entry's only
constructor is the pinned `String.ofByteArray`; its field 0 is a data entry erasure unboxes
(`ByteArray`), whose field is read at `ty` structurally; `ty` is an array of numbers. A `String`'s
only data field is `bytes`: the other field is the validity proof, which has no image. A built
`String` erases to its byte field (the constructor unboxes at field 0) and a string literal to
the array of its UTF-8 bytes (`Input.strImage`), so both are read as their bytes. -/
def strReads (p : Program) (I : IxCC.Lam.Erase.Input) (datas : List DataDecl)
    (m : List (Nat × Nat)) (d : Nat) (ty : Rt.FoTy) : Bool :=
  strPinsOk p I && decide (ty = .arr .nat) &&
    match datas[d]? with
    | some D =>
      match D.ctors with
      | [(c, .data d' :: _)] =>
        p.known.stringOfByteArray == some c &&
          match wrapperField? p I datas d' with
          | some σ' => readsOkBase p I m σ' ty
          | none => false
      | _ => false
    | none => false

/-- **A shape read at a readback type**, under a map from data entries to the signature's
inductives (a finite map, part of the certificate, untrusted): structurally (`readsOkBase`), a
data entry that erasure unboxes (`wrapperField?`, such as `ByteArray` around its `Array UInt8`)
read as its field's shape is read structurally, or the `String` entry read through its byte field
(`strReads`). One wrapper level per position besides the `String` entry's: the field's shape
comes from the table, not from the shape, so it is not read through a further wrapper. -/
def readsOk (p : Program) (I : IxCC.Lam.Erase.Input) (datas : List DataDecl)
    (m : List (Nat × Nat)) (σ : Shape) (ty : Rt.FoTy) : Bool :=
  readsOkBase p I m σ ty ||
    match σ with
    | .data d =>
      (match wrapperField? p I datas d with
        | some σ' => readsOkBase p I m σ' ty
        | none => false) || strReads p I datas m d ty
    | _ => false

/-- The kept fields' shapes, from field `i` on, are read at the field types in order. -/
def fieldsRead (p : Program) (I : IxCC.Lam.Erase.Input) (datas : List DataDecl)
    (kept : Nat → Bool) (m : List (Nat × Nat)) :
    Nat → List Shape → List Rt.FoTy → Bool
  | _, [], tys => tys.isEmpty
  | i, σ :: fl, tys =>
    if kept i then
      match tys with
      | ty :: tys' => readsOk p I datas m σ ty && fieldsRead p I datas kept m (i + 1) fl tys'
      | [] => false
    else fieldsRead p I datas kept m (i + 1) fl tys

/-- One constructor `c` (field shapes `fl`) of an entry at levels `ls`, read at
inductive `i` of the signature `G`. -/
def ctorReads (p : Program) (I : IxCC.Lam.Erase.Input) (T : List Lam.CtorInfo) (G : Rt.Sig)
    (datas : List DataDecl) (m : List (Nat × Nat)) (ls : Levels) (i : Nat) (c : CId)
    (fl : List Shape) : Bool :=
  match I.decl? c with
  | some (.ctor _ _ ind _ _ _ _) =>
    (I.unbox? ind (Profile.normalize (profileOf ls) (I.lvls c))).isNone &&
      !(I.hasArray && I.known.arrayMk == some c) &&
      match Fir.CtorInfo.ofKey T (.src (I.alias c)) with
      | some info =>
        match G.ctor? i info.tag with
        | some tys =>
          fieldsRead p I datas (I.kept c (Profile.normalize (profileOf ls) (I.lvls c))) m 0 fl
            tys
        | none => false
      | none => false
  | _ => false

/-- Every pair of the map passes at every constructor of its entry. -/
def mapReads (p : Program) (I : IxCC.Lam.Erase.Input) (T : List Lam.CtorInfo) (G : Rt.Sig)
    (datas : List DataDecl) (m : List (Nat × Nat)) : Bool :=
  m.all fun e =>
    match datas[e.1]? with
    | some D => D.ctors.all fun k => notStrCtor p k.1 && ctorReads p I T G datas m D.ls e.2 k.1 k.2
    | none => false

/-! ## Roots and hooks -/

/-- `treeRootOk` on its inputs: the checked source, the constructor table and the roots'
readback types. -/
def treeRootOkOn (src : Src.Program) (checked : Src.Relevance.Checked) (T : List Lam.CtorInfo)
    (tys : Nat → Option (Rt.Sig × Rt.FoTy)) (sc : Cert) (m : List (Nat × Nat)) (r n : Nat) :
    Bool :=
  match src.roots[r]?, tys r with
  | some (_, c), some (G, ty) =>
    sc.insts.any fun e =>
      decide (e.1 = c) && decide (e.2.1 = ([] : Levels)) &&
      decide (e.2.2 = arrows (List.replicate n .nat) (resAfter n e.2.2)) &&
      readsOk src (IxCC.Lam.Erase.Input.ofProgram src checked) sc.datas m (resAfter n e.2.2) ty &&
      mapReads src (IxCC.Lam.Erase.Input.ofProgram src checked) T G sc.datas m
  | _, _ => false

/-- **A tree root of the certificate, on the reference-counted front**: root `r` has an
instance of `n` `Nat` parameters whose result shape is read at the root's readback
type, under an entry map `m` that passes. -/
def treeRootOk (f : Recheck.RcReplay.Front) (sc : Cert) (m : List (Nat × Nat)) (r n : Nat) :
    Bool :=
  treeRootOkOn f.src f.checked f.anf.ctors f.tys sc m r n

/-- **An enumeration root on the reference-counted front** (`enumRootOk` there): the
instance of `n` `Nat` parameters and an enumeration result, none of whose constructors
has a universe parameter and each of which the tree view reads back. -/
def rcEnumRootOk (f : Recheck.RcReplay.Front) (sc : Cert) (r n : Nat) : Bool :=
  match f.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (List.replicate n .nat) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- A root the reference-counted corollaries read: a `Nat` root, an enumeration root, or
a tree root under the entry map `m`. -/
def rcRootOk (f : Recheck.RcReplay.Front) (sc : Cert) (m : List (Nat × Nat)) (r n : Nat) :
    Bool :=
  natRootOk f.src sc r n || rcEnumRootOk f sc r n || treeRootOk f sc m r n

/-- Each root from `r` on is read at its stated parameter count, root `r` under the entry
map `ms[r]` (a root's readback signature is its own, so each root has its own map). -/
def rcRootsOk (f : Recheck.RcReplay.Front) (sc : Cert) (ms : List (List (Nat × Nat))) :
    Nat → List Nat → Bool
  | _, [] => true
  | r, n :: rest => rcRootOk f sc (ms.getD r []) r n && rcRootsOk f sc ms (r + 1) rest

/-- **The shape check on a reference-counted artifact**: the certificate checks on the
checked source the replay made, and each root is read at its stated parameter count. -/
def rcCheckShaped (a : Recheck.RcReplay.Artifact) (sc : Cert) (ms : List (List (Nat × Nat)))
    (arities : List Nat) : Bool :=
  certOk a.front.src sc && rcRootsOk a.front sc ms 0 arities

/-- **The reference-counted recheck path with the shape check.** `arities` states, root
by root from root 0, how many `Nat` parameters the root takes; each must be a `Nat`, an
enumeration or a tree root (`rcRootOk`), root `r` under the entry map `ms[r]`. The shape
certificate `sc` and the maps are only checked. -/
def rcRunShapedTree (cfg : Recheck.Config) (P : Src.Program) (c : Recheck.RcReplay.Cert) (sc : Cert)
    (ms : List (List (Nat × Nat))) (arities : List Nat) :
    Except Refusal Recheck.RcReplay.Artifact :=
  match Recheck.RcReplay.runUnified cfg P c with
  | .error e => .error (.recheck e)
  | .ok a => if rcCheckShaped a sc ms arities then .ok a else .error .shape

/-! ## The entry map, proposed (untrusted) -/

/-- The pairs the kept fields of a constructor need. -/
def pairsOf (kept : Nat → Bool) : Nat → List Shape → List Rt.FoTy → List (Nat × Nat)
  | _, [], _ => []
  | i, σ :: fl, tys =>
    if kept i then
      match tys with
      | ty :: tys' =>
        (match σ, ty with
          | .data d, .ind j => [(d, j)]
          | _, _ => []) ++ pairsOf kept (i + 1) fl tys'
      | [] => []
    else pairsOf kept (i + 1) fl tys

/-- **A proposed entry map** from the pairs in `todo`: each pair's constructors add the
pairs their kept fields need. Nothing is proved about it; `mapReads` decides. -/
def treeMap (I : IxCC.Lam.Erase.Input) (T : List Lam.CtorInfo) (G : Rt.Sig)
    (datas : List DataDecl) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, e :: todo, acc =>
    if acc.contains e then treeMap I T G datas fuel todo acc
    else
      let new := match datas[e.1]? with
        | some D => D.ctors.flatMap fun k =>
            match Fir.CtorInfo.ofKey T (.src (I.alias k.1)) with
            | some info =>
              match G.ctor? e.2 info.tag with
              | some tys =>
                pairsOf (I.kept k.1 (Profile.normalize (profileOf D.ls) (I.lvls k.1))) 0 k.2 tys
              | none => []
            | none => []
        | none => []
      treeMap I T G datas fuel (todo ++ new) (acc ++ [e])

/-- How many `Nat` parameters a root shape starts with. -/
def natParamsOf : Shape → Nat
  | .fn .nat τ => natParamsOf τ + 1
  | _ => 0

/-- **The proposed entry maps of a front's roots** (untrusted, as `treeMap`), root by
root: for a root whose instance in `sc` has, after its `arities[r]` parameters, a data
entry as result and whose readback type is an inductive, the map from that pair; `[]`
otherwise (a `Nat` or enumeration root needs none). -/
def treeMapsFor (f : Recheck.RcReplay.Front) (sc : Cert) (arities : List Nat) :
    List (List (Nat × Nat)) :=
  let I := IxCC.Lam.Erase.Input.ofProgram f.src f.checked
  (f.src.roots.zipIdx).map fun (e, r) =>
    match sc.insts.find? (fun x => x.1 == e.2 && x.2.1 == ([] : Levels)), f.tys r with
    | some x, some (G, .ind i) =>
      match resAfter (arities.getD r 0) x.2.2 with
      | .data d => treeMap I f.anf.ctors G sc.datas 10000 [(d, i)] []
      | _ => []
    | _, _ => []

/-- **The roots' parameter counts as the certificate states them** (untrusted): root `r`'s
instance at no levels, its leading `Nat` parameters. A caller with a fixed calling
convention (an executable's arity) passes that instead. -/
def aritiesFor (src : Src.Program) (sc : Cert) : List Nat :=
  src.roots.map fun e =>
    match sc.insts.find? (fun x => x.1 == e.2 && x.2.1 == ([] : Levels)) with
    | some x => natParamsOf x.2.2
    | none => 0

/-! ## The plain-RC root check of the production checkers -/

/-- **The proposed entry map of root `r` at `n` parameters** (untrusted, as `treeMap`), on the
inputs of `treeRootOkOn`: from the root's first instance at no levels, its result after `n`
parameters paired with the root's readback inductive; `[]` otherwise. -/
def treeMapOn (src : Src.Program) (checked : Src.Relevance.Checked) (T : List Lam.CtorInfo)
    (tys : Nat → Option (Rt.Sig × Rt.FoTy)) (sc : Cert) (r n : Nat) : List (Nat × Nat) :=
  match src.roots[r]? with
  | some (_, c) =>
    match sc.insts.find? (fun x => x.1 == c && x.2.1 == ([] : Levels)), tys r with
    | some x, some (G, .ind i) =>
      match resAfter n x.2.2 with
      | .data d =>
        treeMap (IxCC.Lam.Erase.Input.ofProgram src checked) T G sc.datas 10000 [(d, i)] []
      | _ => []
    | _, _ => []
  | none => []

/-- **A root of the plain-RC shape checkers**: `rcRootOk` (a `Nat` root, an enumeration root,
or a tree root: a first-order constructor tree of `Nat`s such as a pair, a list, a tree of
them) under the proposed entry map. -/
def rcDataRootOk (f : Recheck.RcReplay.Front) (sc : Cert) (r n : Nat) : Bool :=
  rcRootOk f sc (treeMapOn f.src f.checked f.anf.ctors f.tys sc r n) r n

/-- The readback types of a replayed artifact's roots, as the reference-counted front whose
projection it is computes them (`Recheck.RcReplay.Front.tys`). -/
def artTys (a : Recheck.Artifact) (r : Nat) : Option (Rt.Sig × Rt.FoTy) :=
  (a.src.roots[r]?).bind fun entry => Recheck.rootTy a.src a.cfg entry.2

/-- `rcEnumRootOk` on a replayed `Recheck.Artifact`, reading through the view its front would
have (`Recheck.RcReplay.treeViewOf` over the Anf constructors and `artTys`). -/
def artEnumRootOk (a : Recheck.Artifact) (sc : Cert) (r n : Nat) : Bool :=
  match a.src.roots[r]? with
  | some (_, c) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      decide ((c, ([] : Levels), arrows (List.replicate n .nat) (.enum e.1)) ∈ sc.insts) &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram a.src a.checked).lvls c' = 0) &&
        (Recheck.RcReplay.treeViewOf a.anf.ctors (artTys a) r (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram a.src a.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- `rcDataRootOk` on a replayed `Recheck.Artifact` (`RcReplay.Artifact.toRecheckArtifact`,
`OptReplay.RcOptArtifact.toRecheckArtifact` keep the front's source, annotation, Anf program and
base Cfg program). -/
def artDataRootOk (a : Recheck.Artifact) (sc : Cert) (r n : Nat) : Bool :=
  natRootOk a.src sc r n || artEnumRootOk a sc r n ||
    treeRootOkOn a.src a.checked a.anf.ctors (artTys a) sc
      (treeMapOn a.src a.checked a.anf.ctors (artTys a) sc r n) r n

end IxCC.SrcShape
