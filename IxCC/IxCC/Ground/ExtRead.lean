import IxCC.Ground.ExtRes
import IxCC.Lam.Erase.Val
import IxCC.Rt.Rc.View

/-!
# Reading a data result back as a kernel term (`IxCC.Ground.ExtRead`)

The object of a data root returns an observation (`Sem.Obs`): the RC front's tree view of the
erased SrcEval value. `kreadExt` reads a kernel term off that observation alone, at the grounded
result type: a `Nat` leaf is its literal, a constructor node is the schema constructor whose
runtime tag it carries, a byte array is `ByteArray.mk (Array.mk UInt8 [UInt8.ofNat b, …])`.

`extReadFactsB` decides what makes that reading agree with the source-side result reading
`foValExtRPB` (`IxCCCorrect.ExtRead.kreadExt_of_view`): under the erasure input, each schema
constructor the result is built from erases to a node of its own key with every field kept (or,
for `ByteArray` and the word tower, unboxes at field 0 at every level list; `Array.mk` erases to
an array of its list's elements), and the constructors of one inductive carry distinct tags in
the constructor table.
`groundCheckExtResR` / `groundCheckAExtResR` are the data-result gates with that decision added;
their refusal is a `resultCanon:` one.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding
open IxCC.Sem (Obs)

/-- The runtime tag of source constructor `c` under erasure input `I` and constructor table
`T`: the tag of its erased key. -/
def tagOf (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (c : CId) : Option Nat :=
  (Fir.CtorInfo.ofKey T (I.ctorKey c)).map (·.tag)

/-- The erasure profile of constructor `c` at levels `ls`, as `eraseVal` computes it. -/
def ctorProfile (I : Lam.Erase.Input) (c : CId) (ls : Levels) : Src.Profile :=
  Src.Profile.normalize (Src.profileOf ls) (I.lvls c)

/-- Constructor `c` at levels `ls` erases to a node of its own key keeping its first `nf`
fields: a constructor whose inductive does not unbox, which is not the array constructor. -/
def plainCtorB (I : Lam.Erase.Input) (c : CId) (ls : Levels) (nf : Nat) : Bool :=
  match I.decl? c with
  | some (.ctor _ _ ind _ _ _ _) =>
    (I.unbox? ind (ctorProfile I c ls)).isNone &&
      !(I.hasArray && I.known.arrayMk == some c) &&
      (List.range nf).all (I.kept c (ctorProfile I c ls))
  | _ => false

/-- Constructor `c` at levels `ls` erases to its field 0 (its inductive unboxes there). -/
def unbox0B (I : Lam.Erase.Input) (c : CId) (ls : Levels) : Bool :=
  match I.decl? c with
  | some (.ctor _ _ ind _ _ _ _) => I.unbox? ind (ctorProfile I c ls) == some 0
  | _ => false

/-- Constructor `c` has no universe parameters and erases to its field 0, so it does at every
level list. -/
def unbox0AnyB (I : Lam.Erase.Input) (c : CId) : Bool :=
  I.lvls c == 0 && unbox0B I c []

/-- Every constructor of the word tower of width `w` erases to its field 0 at every level list:
a word value erases to its number, whatever its level lists, parameter slots and proof field. -/
def wordReadB (I : Lam.Erase.Input) (p : Program) (w : Src.Width) : Bool :=
  match p.wordCtor? w, p.known.bitVecOfFin, p.known.finMk with
  | some u, some bv, some fin => unbox0AnyB I u && unbox0AnyB I bv && unbox0AnyB I fin
  | _, _, _ => false

/-- Constructor `c` at levels `[0]` erases as the array constructor over the list constructors
`nil` / `cons`. -/
def arrayCtorB (I : Lam.Erase.Input) (c nil cons : CId) : Bool :=
  (match I.decl? c with
   | some (.ctor _ _ ind _ _ _ _) => (I.unbox? ind (ctorProfile I c [0])).isNone
   | _ => false) &&
  I.hasArray && I.known.arrayMk == some c &&
  I.known.listNil == some nil && I.known.listCons == some cons

/-- No two constructors of `cs` carry the same tag. -/
def tagsApartB (I : Lam.Erase.Input) (T : List Lam.CtorInfo) : List CId → Bool
  | [] => true
  | c :: cs => cs.all (fun c' => tagOf I T c' != tagOf I T c) && tagsApartB I T cs

/-- **The reading facts at a result type, decided**: what `kreadExt` needs to read back, from an
object's observation, the kernel term `foValExtPB` assigns to the source value. -/
def extReadFactsB (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (p : Program) (sch : ExtSchemaP) :
    FoTyExtP → Bool
  | .nat => true
  | .word w => wordReadB I p w
  | .enum D =>
    match enumCtors p D with
    | some cs => tagsApartB I T cs
    | none => false
  | .pair a b =>
    plainCtorB I sch.pair.mkCtor [0, 0] 2 &&
      extReadFactsB I T p sch a && extReadFactsB I T p sch b
  | .list t =>
    plainCtorB I sch.list.nilCtor [0] 0 && plainCtorB I sch.list.consCtor [0] 2 &&
      extReadFactsB I T p sch t
  | .byteArray =>
    unbox0B I sch.byteArray.mkCtor [] &&
      arrayCtorB I sch.byteArray.arrayMkCtor sch.list.nilCtor sch.list.consCtor &&
      plainCtorB I sch.list.nilCtor [0] 0 && plainCtorB I sch.list.consCtor [0] 2 &&
      I.ctorKey sch.list.nilCtor == .src sch.list.nilCtor &&
      I.ctorKey sch.list.consCtor == .src sch.list.consCtor &&
      wordReadB I p .w8
  | .array t =>
    arrayCtorB I sch.byteArray.arrayMkCtor sch.list.nilCtor sch.list.consCtor &&
      plainCtorB I sch.list.nilCtor [0] 0 && plainCtorB I sch.list.consCtor [0] 2 &&
      I.ctorKey sch.list.nilCtor == .src sch.list.nilCtor &&
      I.ctorKey sch.list.consCtor == .src sch.list.consCtor &&
      extReadFactsB I T p sch t
  | _ => false

/-- The kernel term of a list of byte observations: the `List UInt8` of their `UInt8.ofNat`s. -/
def kreadBytes (sch : ExtSchemaP) (κ : CId → KKey) : List Obs → Option KExpr
  | [] => some (.app (.const (κ sch.list.nilCtor) [.zero]) ((FoTyExtP.word .w8).kexpr sch κ))
  | .nat n :: ws => (kreadBytes sch κ ws).map fun et =>
    .app (.app (.app (.const (κ sch.list.consCtor) [.zero]) ((FoTyExtP.word .w8).kexpr sch κ))
      (.app (.const (κ (sch.word .w8).ofNat) []) (.lit (.natVal n)))) et
  | _ :: _ => none

mutual
/-- **The kernel reading of an object's observation** at an extended first-order result type,
under erasure input `I` and constructor table `T` (for the tags) and the program `p` (for the
enumerations' constructors). -/
def kreadExt (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (p : Program) (sch : ExtSchemaP)
    (κ : CId → KKey) : FoTyExtP → Obs → Option KExpr
  | .nat, .nat n => some (litE n)
  | .word w, .nat n => some (.app (.const (κ (sch.word w).ofNat) []) (.lit (.natVal n)))
  | .enum D, .ctor g [] =>
    match enumCtors p D with
    | some cs => (cs.find? fun c => tagOf I T c == some g).map fun c => .const (κ c) []
    | none => none
  | .pair a b, .ctor g [wa, wb] =>
    if tagOf I T sch.pair.mkCtor == some g then
      match kreadExt I T p sch κ a wa, kreadExt I T p sch κ b wb with
      | some ea, some eb =>
        some (.app (.app (.app (.app (.const (κ sch.pair.mkCtor) [.zero, .zero])
          (a.kexpr sch κ)) (b.kexpr sch κ)) ea) eb)
      | _, _ => none
    else none
  | .list t, .ctor g [] =>
    if tagOf I T sch.list.nilCtor == some g then
      some (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
    else none
  | .list t, .ctor g [wh, wt] =>
    if tagOf I T sch.list.consCtor == some g then
      match kreadExt I T p sch κ t wh, kreadExt I T p sch κ (.list t) wt with
      | some eh, some et =>
        some (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et)
      | _, _ => none
    else none
  | .byteArray, .arr ws =>
    (kreadBytes sch κ ws).map fun eList =>
      .app (.const (κ sch.byteArray.mkCtor) [])
        (.app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero])
          (.const (κ (sch.word .w8).ind) [])) eList)
  | .array t, .arr ws =>
    (kreadElems I T p sch κ t ws).map fun eList =>
      .app (.app (.const (κ sch.byteArray.arrayMkCtor) [.zero]) (t.kexpr sch κ)) eList
  | _, _ => none
termination_by structural _ o => o

/-- The kernel term of a list of element observations at element type `t`: the `List t` of
their `kreadExt` readings. -/
def kreadElems (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (p : Program) (sch : ExtSchemaP)
    (κ : CId → KKey) (t : FoTyExtP) : List Obs → Option KExpr
  | [] => some (.app (.const (κ sch.list.nilCtor) [.zero]) (t.kexpr sch κ))
  | w :: ws =>
    match kreadExt I T p sch κ t w, kreadElems I T p sch κ t ws with
    | some eh, some et =>
      some (.app (.app (.app (.const (κ sch.list.consCtor) [.zero]) (t.kexpr sch κ)) eh) et)
    | _, _ => none
termination_by structural ws => ws
end

/-- `extReadFactsB` at root 0's schema (`extSchemaOf?` at its declared result), with root 0's
readback type present (`ty0`). -/
def extReadOkB (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (src : Program)
    (ty0 : Option (Rt.Sig × Rt.FoTy)) (res : FoTyExtP) : Bool :=
  ty0.isSome &&
  match src.roots.head? with
  | some (_, root) =>
    match extSchemaOf? src (resTermOf src root) with
    | some sch => extReadFactsB I T src sch res
    | none => false
  | none => false

/-- `groundCheckExtRes` with the reading facts at the result type it returns. -/
def groundCheckExtResR (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) (I : Lam.Erase.Input) (T : List Lam.CtorInfo)
    (ty0 : Option (Rt.Sig × Rt.FoTy)) : Except String (List FoTyExtP × FoTyExtP) :=
  match groundCheckExtRes k src ann n target with
  | .ok sig =>
    if extReadOkB I T src ty0 sig.2 then .ok sig
    else .error "resultCanon: the result's constructors do not read back from the object's \
      observation (erasure layout or runtime tags)"
  | .error e => .error e

/-- `groundCheckAExtRes` with the reading facts at the result type it returns. -/
def groundCheckAExtResR (k : Src.KernelFront.Kernel) (src : Program) (ann : Src.Relevance.Ann)
    (n : Nat) (target : Ixon.Address) (I : Lam.Erase.Input) (T : List Lam.CtorInfo)
    (ty0 : Option (Rt.Sig × Rt.FoTy)) : Except String FoTyExtP :=
  match groundCheckAExtRes k src ann n target with
  | .ok res =>
    if extReadOkB I T src ty0 res then .ok res
    else .error "resultCanon: the result's constructors do not read back from the object's \
      observation (erasure layout or runtime tags)"
  | .error e => .error e

theorem groundCheckExtResR_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {I : Lam.Erase.Input}
    {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtResR k src ann n target I T ty0 = .ok sig) :
    groundCheckExtRes k src ann n target = .ok sig ∧ extReadOkB I T src ty0 sig.2 = true := by
  unfold groundCheckExtResR at h
  split at h
  · rename_i s hs
    split at h
    · cases h; exact ⟨hs, by assumption⟩
    · cases h
  · cases h

theorem groundCheckAExtResR_ok {k : Src.KernelFront.Kernel} {src : Program}
    {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address} {I : Lam.Erase.Input}
    {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)} {res : FoTyExtP}
    (h : groundCheckAExtResR k src ann n target I T ty0 = .ok res) :
    groundCheckAExtRes k src ann n target = .ok res ∧ extReadOkB I T src ty0 res = true := by
  unfold groundCheckAExtResR at h
  split at h
  · rename_i s hs
    split at h
    · cases h; exact ⟨hs, by assumption⟩
    · cases h
  · cases h

end IxCC.Correct
