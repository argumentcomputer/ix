import IxCC.Shape.Src.SynthTCore

/-!
# Executable core of the trap-allowing shape decision (`IxCC.Shape.Src.CheckTCore`)

Executable definitions for `IxCC.Shape.Src.CheckT` (`wordOkT`, `arrayOk`, `natRepOk`,
`arityShapeOk`, `entryExtOk`, `entryOkT`, `strEntryOkT`, `arrListOk`, `instsOkT`, `certOkT`,
and the pure monotonicity lemma `certOkT_of_certOk`), separated from soundness proofs
(`IxCC.Shape.Src.CheckT`) so production binaries (`ixcc`) do not import `IxCC.Shape.Src.JudgmentT`
or `IxCC.Exe.Plain.Exe`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-! ## The new instances -/

/-- F6w at a word operation of `wordArgsT`. -/
def wordOkT (cert : Cert) (w : Width) (op : WordOp) (σ : Shape) : Bool :=
  match wordArgsT w op with
  | some (σs, τ) => decide (σ = arrows σs τ) && wordResOk cert.sig τ
  | none => false

/-- The pinned constructors of an array value are present. -/
def arrKnownB (p : Program) : Bool :=
  p.known.arrayMk.isSome && p.known.listNil.isSome && p.known.listCons.isSome

/-- Entry `d` of the certificate is a `List` of elements of shape `e` (`ListEntry`, decided). -/
def listEntryB (p : Program) (cert : Cert) (d : Nat) (e : Shape) : Bool :=
  match cert.datas[d]?, p.known.listNil, p.known.listCons with
  | some D, some nil, some cons =>
    decide (D.params.length = 1) && decide (D.ls = [0]) &&
      decide (D.ctors = [(nil, []), (cons, [e, .data d])])
  | _, _, _ => false

/-- The element shape of an array shape (`any` otherwise: the comparison then fails). -/
def elemOf : Shape → Shape
  | .arr e _ => e
  | _ => .any

/-- The entry of a data shape (`0` otherwise: the comparison then fails). -/
def dataIdx : Shape → Nat
  | .data d => d
  | _ => 0

/-- **An array primitive at an instance** (`HeadOkT`'s array rules, decided): the shape is read
apart with `argAt`/`resAfter` and compared with the rule's. The element type and a proof may have
any shape. -/
def arrayOk (p : Program) (cert : Cert) (op : ArrayOp) (σ : Shape) : Bool :=
  match op with
  | .emptyWithCapacity =>
    arrKnownB p && decide (σ = arrows [argAt 0 σ, .nat] (.arr (elemOf (resAfter 2 σ)) none))
  | .size => decide (σ = arrows [argAt 0 σ, .arr (elemOf (argAt 1 σ)) none] .nat)
  | .push =>
    arrKnownB p &&
      decide (σ = arrows [argAt 0 σ, .arr (argAt 2 σ) none, argAt 2 σ] (.arr (argAt 2 σ) none))
  | .pop =>
    arrKnownB p && decide (σ = arrows [argAt 0 σ, .arr (elemOf (argAt 1 σ)) none]
      (.arr (elemOf (argAt 1 σ)) none))
  | .getInternal =>
    decide (σ = arrows [argAt 0 σ, .arr (resAfter 4 σ) none, .nat, argAt 3 σ] (resAfter 4 σ))
  | .getD =>
    decide (σ = arrows [argAt 0 σ, .arr (argAt 3 σ) none, .nat, argAt 3 σ] (argAt 3 σ))
  | .set =>
    arrKnownB p && decide (σ = arrows [argAt 0 σ, .arr (argAt 3 σ) none, .nat, argAt 3 σ,
      argAt 4 σ] (.arr (argAt 3 σ) none))
  | .setIfInBounds =>
    arrKnownB p && decide (σ = arrows [argAt 0 σ, .arr (argAt 3 σ) none, .nat, argAt 3 σ]
      (.arr (argAt 3 σ) none))
  | .mk =>
    arrKnownB p && listEntryB p cert (dataIdx (argAt 1 σ)) (elemOf (resAfter 2 σ)) &&
      decide (σ = arrows [argAt 0 σ, .data (dataIdx (argAt 1 σ))] (.arr (elemOf (resAfter 2 σ)) none))
  | .extract | .copySlice | .swap | .toLimbs | .ofLimbs => false

/-- **A representation primitive at an instance** (`HeadOkT`'s rules `natToLimbs`, `natOfLimbs`,
decided). -/
def natRepOk (p : Program) (cert : Cert) (op : ArrayOp) (σ : Shape) : Bool :=
  match op with
  | .toLimbs =>
    arrKnownB p && p.known.uint64.isSome && (cert.sig.words .w64).isSome &&
      decide (σ = arrows [.nat] (.arr (.word .w64) none))
  | .ofLimbs => decide (σ = arrows [.arr (.word .w64) none] .nat)
  | _ => false

/-- The instance has exactly `n` arguments, of any shapes, and any result (a head that traps). -/
def arityShapeOk (n : Nat) (σ : Shape) : Bool :=
  decide ((argsUpTo n σ).length = n) && decide (σ = arrows (argsUpTo n σ) (resAfter n σ))

def isEmptyKind : Option RecKind → Bool
  | some .empty => true
  | _ => false

/-- **The instances beyond `entryOk`**: an array primitive at levels `[0]` (a representation
primitive at `[]`), a word operation of
`wordArgsT`, an empty recursor or a `case` entry over one (any arguments, any result: F4 traps),
and a body, an ordinary or a subsingleton recursor checked with `synthT`. -/
def entryExtOk (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  match p.table.resolveOf c with
  | some (.array op _) =>
    (decide (ls = [0]) && arrayOk p cert op σ) || (decide (ls = []) && natRepOk p cert op σ)
  | some (.word w op _) => wordOkT cert w op σ
  | some (.eqn _ body) => chkT cert ls [] body σ
  | some (.case r) =>
    match p.decl? r with
    | some (.recr _ _ _ np _ nmin ni _ _ _) =>
      isEmptyKind ((p.table.recKindOf r).map (fun (x : RecKind) => x.atLevels ls)) &&
        arityShapeOk (np + 1 + ni + 1 + nmin) σ
    | _ => false
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) => chkT cert ls [] v σ
    | some (.defn .opaq .safe _ _ v) => p.table.isOpaqueByValue c && chkT cert ls [] v σ
    | some (.recr _ _ _ np nmot nmin ni ind rules _) =>
      (isEmptyKind ((p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls)) &&
          arityShapeOk (np + nmot + nmin + ni + 1) σ) ||
        (isOrdinary ((p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls)) &&
          recrOkT p cert ls σ ind np nmot nmin ni rules) ||
        (match (p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls) with
          | some (RecKind.subsingleton _ srcs) => recrSubOkT cert ls σ np nmot nmin ni rules srcs
          | _ => false)
    | _ => false
  | _ => false

/-- **One instance resolves in the program as its shape says** (`ConstOkT`, decided). -/
def entryOkT (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  entryOk p cert c ls σ || entryExtOk p cert c ls σ

/-- `entryOkT` through the index of `cert`'s instances. -/
theorem entryOkTIdx_eq (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) :
    (entryOkL (instsAt (instIndex cert.insts)) p cert c ls σ || entryExtOk p cert c ls σ) =
      entryOkT p cert c ls σ := by
  rw [entryOkIdx_eq]; rfl

/-! ## The `String` entry, with arrays -/

/-- **A `String` entry over an array of bytes** `(d, dB)`: the pinned `String.ofByteArray` the one
constructor of entry `d`, with no parameter and fields of entry `dB` and `irr`; `ByteArray.mk`
that of `dB`, no parameter, a field of the array shape of `UInt8` words; the pins E9 reads present
and the width of `UInt8` with entries. -/
def strEntryArrAt (p : Program) (cert : Cert) (d dB : Nat) : Bool :=
  match p.known.stringOfByteArray, p.known.byteArrayMk, p.known.uint8, cert.datas[d]?,
      cert.datas[dB]? with
  | some cs, some cb, some _, some D, some B =>
    decide (D.ctors = [(cs, [.data dB, .irr])]) && decide (D.params.length = 0) &&
      decide (D.ls = []) && decide (B.ctors = [(cb, [.arr (.word .w8) none])]) &&
      decide (B.params.length = 0) && decide (B.ls = []) && arrKnownB p &&
      (cert.words.lookup .w8).isSome
  | _, _, _, _, _ => false

/-- **The certificate's `String` entry**, where it names one: a `String` entry over a `List` of
bytes (`strEntryAt`) or over an array of bytes (`strEntryArrAt`). -/
def strEntryOkT (p : Program) (cert : Cert) : Bool :=
  match cert.str with
  | some d =>
    strEntryAt p cert d (strIdx cert d).1 (strIdx cert d).2.1 (strIdx cert d).2.2 ||
      strEntryArrAt p cert d (strIdx cert d).1
  | none => true

theorem strEntryOkT_of_strEntryOk {p : Program} {cert : Cert} (h : strEntryOk p cert = true) :
    strEntryOkT p cert = true := by
  unfold strEntryOk at h
  unfold strEntryOkT
  cases hs : cert.str with
  | none => rfl
  | some d => rw [hs] at h; simp [h]

/-! ## Array lists -/

/-- **An array list**: `s` is the structure whose one constructor is the pinned `Array.mk`, and `d`
is a `List` entry of elements of shape `e` (`listEntryB`). -/
def arrListOk (p : Program) (cert : Cert) (a : CId × Shape × Nat) : Bool :=
  match p.decl? a.1, p.known.arrayMk with
  | some (.induct _ _ _ _ _ [m]), some am => m == am && listEntryB p cert a.2.2 a.2.1
  | _, _ => false

/-! ## The certificate -/

/-- `entryOkT` on every instance, through the index of the instances (`entryOkTIdx_eq`). -/
def instsOkT (p : Program) (cert : Cert) : Bool :=
  let idx := instIndex cert.insts
  cert.insts.all fun e =>
    entryOkL (instsAt idx) p cert e.1 e.2.1 e.2.2 || entryExtOk p cert e.1 e.2.1 e.2.2

theorem instsOkT_eq (p : Program) (cert : Cert) :
    instsOkT p cert = cert.insts.all fun e => entryOkT p cert e.1 e.2.1 e.2.2 := by
  simp only [instsOkT, entryOkTIdx_eq]

/-- **The check**: `certOk` with every instance checked by `entryOkT`, and every array list checked
by `arrListOk`. -/
def certOkT (p : Program) (cert : Cert) : Bool :=
  instsOkT p cert &&
    (cert.enums.all fun e => enumOk p e.1 0 e.2) &&
    (cert.datas.all fun D => ctorsOk p D 0 D.ctors && structOk p D) &&
    cert.words.all (wordEntryOk p cert) &&
    (strEntryOkT p cert && cert.arrLists.all (arrListOk p cert))

/-- `certOk` implies `certOkT`. -/
theorem certOkT_of_certOk {p : Program} {cert : Cert} (h : certOk p cert = true) :
    certOkT p cert = true := by
  unfold certOk at h
  unfold certOkT
  rw [instsOkT_eq]
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨hi, he⟩, hdt⟩, hwd⟩, hstr⟩ := h
  refine ⟨⟨⟨⟨?_, he⟩, hdt⟩, hwd⟩, strEntryOkT_of_strEntryOk hstr.1,
    by rw [List.isEmpty_iff.1 hstr.2]; rfl⟩
  rw [List.all_eq_true] at hi ⊢
  intro e he'
  simp [entryOkT, hi e he']

end IxCC.SrcShape
