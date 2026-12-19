import IxCC.Shape.Src.Hook
import IxCC.Shape.Src.JudgmentT
import IxCC.Lam.Erase.Proof.Word
import IxCC.Lam.Erase.Proof.Array

/-!
# Results with fields on the reference-counted path (`IxCC.Shape.Src.Tree`; was `IxCCCorrect.ShapeTree`)

The reference-counted front's view reads first-order constructor trees
(`Recheck.RcReplay.treeViewOf`), so a root may return a list or a tree.
`rc_sound_of_shape` (`IxCCCorrect.ShapeHook`) left one hypothesis: the view accepts
every value of the root's result shape. This module decides it.

The observation of a constructor value is three functions deep: erasure
(`Lam.Erase.eraseVal`: the constructor's declaration, unboxing of its inductive at the
profile of the levels the value carries, the fields kept at that profile), the
observation of the erased value (`obsV`), and the tree view (`treeView`: the
constructor's table tag, the signature's field types at that tag). The decision reads
each of them **at a data entry**, once per constructor, on the same inputs:

* `readsOk p I datas m σ ty`: `nat` and a word at `.nat`; a data entry at an inductive of
  the signature it is paired with in `m` (a finite map, part of the certificate,
  untrusted); an array at `.arr t` when its element shape is read at `t`; a data entry
  erasure unboxes (`ByteArray`) as its field's shape; the `String` entry at `.arr .nat`, read
  through its byte field (`strReads`). The program `p` and the erasure input `I` are read for
  their pinned array, word and string constructors, `datas` for the unboxed entry's field.
* `ctorReads`: for one constructor of an entry paired with inductive `i`: it is a
  constructor declaration whose inductive is not unboxed at the entry's levels, its
  alias has a table tag, the signature lists field types at that tag, and the kept
  fields' shapes are read at them one by one (`fieldsRead`). Fields not kept are not
  looked at.
* `mapReads`: every pair of `m` passes at every constructor of its entry.

`reads_val` (by induction on a bound on the value's size, `reads_lt`, with
`reads_fields` for a constructor's fields): a value of a shape read at
`ty` erases, has an observation, and the tree view accepts it. `rc_view_tree_ok` is the
view's statement; `treeRootOk` the Boolean for a root. `rcEnumRootOk` is the
enumeration root of the immortal path restated for the tree view (`view_enum_ok_any`).
`rcCheckShaped` and `rcCheckShaped_sound` are the check on an artifact the replay made
(what `compile` calls, having run the replay); `rcRunShapedTree` and `rcRunShapedTree_sound` the
reference-counted hook, for `Nat`, enumeration and tree results. A root's readback
signature is its own (`Front.tys r`), so the entry maps are per root (`ms[r]`).

The entry's levels matter: erasure reads the profile of the levels a constructor value
carries, so a data entry states them (`DataDecl.ls`) and the value judgment fixes them
(`ValOk.data`).
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Lang Obs Result)
open IxCC.Lam.Erase (eraseVal eraseKept eraseVal_eq_lit eraseVal_eq_str eraseKept_eq_nil eraseKept_eq_cons)
open IxCC.Lam.Erase.Proof (CheckedProgram obsV obsList)
open IxCC.Rt.Rc.Procs.Readback (treeView fieldsView)
open IxCC.Progress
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

/-! ## What "read" means -/

/-- A value is read at `ty`: it erases, the erased value has an observation, and the
tree view accepts the observation. -/
def Reads (I : IxCC.Lam.Erase.Input) (T : List Lam.CtorInfo) (G : Rt.Sig) (v : Value)
    (ty : Rt.FoTy) : Prop :=
  ∃ w o, eraseVal I v = some w ∧ obsV w = some o ∧ (treeView T G ty o).isSome = true

/-- The fields of a constructor are read at `tys`: the kept ones erase, have
observations, and the field view accepts them. -/
def ReadsAll (I : IxCC.Lam.Erase.Input) (T : List Lam.CtorInfo) (G : Rt.Sig) (c : CId)
    (q : Profile) (i : Nat) (fs : List Value) (tys : List Rt.FoTy) : Prop :=
  ∃ ws os, eraseKept I c q i fs = some ws ∧ obsList ws = some os ∧
    (fieldsView T G tys os).isSome = true

/-! ## One step of each function -/

theorem treeView_ctor {T : List Lam.CtorInfo} {G : Rt.Sig} {i cid : Nat} {os : List Obs}
    {info : Fir.CtorInfo} {tys : List Rt.FoTy}
    (hi : Fir.CtorInfo.ofKey T (.src cid) = some info) (ht : G.ctor? i info.tag = some tys)
    (hf : (fieldsView T G tys os).isSome = true) :
    (treeView T G (.ind i) (.ctor cid os)).isSome = true := by
  obtain ⟨vals, hv⟩ := Option.isSome_iff_exists.1 hf
  simp [treeView, hi, ht, hv]

theorem fieldsView_cons {T : List Lam.CtorInfo} {G : Rt.Sig} {ty : Rt.FoTy}
    {tys : List Rt.FoTy} {o : Obs} {os : List Obs} (h1 : (treeView T G ty o).isSome = true)
    (h2 : (fieldsView T G tys os).isSome = true) :
    (fieldsView T G (ty :: tys) (o :: os)).isSome = true := by
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨os', hos'⟩ := Option.isSome_iff_exists.1 h2
  simp [fieldsView, ho', hos']

theorem eraseVal_con {I : IxCC.Lam.Erase.Input} {c : CId} {ls : Levels} {ps : List Src.Slot}
    {fs : List Value} {s : Bool} {lv : Nat} {ind : CId} {cidx np nf : Nat} {ty : Term}
    (hd : I.decl? c = some (.ctor s lv ind cidx np nf ty))
    (hu : I.unbox? ind (Profile.normalize (profileOf ls) (I.lvls c)) = none)
    (hna : (I.hasArray && I.known.arrayMk == some c) = false) :
    eraseVal I (.con c ls ps fs) =
      (eraseKept I c (Profile.normalize (profileOf ls) (I.lvls c)) 0 fs).map
        (.con (I.ctorKey c)) := by
  rw [IxCC.Lam.Erase.Proof.eraseVal_con, hd]
  dsimp only
  rw [hu]
  dsimp only
  rw [hna]
  rfl

/-! ## Words, arrays and unboxed entries under erasure -/

/-- A constructor whose inductive erasure unboxes at field `j` erases to that field. -/
theorem eraseVal_unboxed {I : IxCC.Lam.Erase.Input} {c : CId} {ls : Levels} {ps : List Src.Slot}
    {fs : List Value} {s : Bool} {lv : Nat} {ind : CId} {cidx np nf : Nat} {ty : Term} {j : Nat}
    {a : Value} (hd : I.decl? c = some (.ctor s lv ind cidx np nf ty))
    (hu : I.unbox? ind [] = some j) (ha : fs[j]? = some a) :
    eraseVal I (.con c ls ps fs) = eraseVal I a := by
  rw [IxCC.Lam.Erase.Proof.eraseVal_con, hd]
  dsimp only
  rw [IxCC.Lam.Erase.Input.unbox?_prof, hu]
  exact IxCC.Lam.Erase.Proof.eraseNth_of_getElem? ha

/-- A word erases to its number. -/
theorem eraseVal_word {p : Program} {I : IxCC.Lam.Erase.Input} {w : Width} {x : Value} {n : Nat}
    (hw : wordPinsOk p I w = true) (hx : p.asWord? w x = some n) :
    eraseVal I x = some (.lit (.nat n)) := by
  simp only [wordPinsOk, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨hu, e₁⟩, e₂⟩, e₃⟩ := hw
  obtain ⟨⟨c₁, h₁, u₁⟩, ⟨c₂, h₂, u₂⟩, ⟨c₃, h₃, u₃⟩⟩ := IxCC.Lam.Erase.Proof.wordUnboxAt_of_B hu
  obtain ⟨-, c, ls, c', ls', s', c'', ls'', s'', f, rfl, k₁, k₂, k₃⟩ :=
    IxCC.Lam.Erase.Proof.asWord?_some hx
  rw [e₁, h₁, Option.some.injEq] at k₁
  rw [e₂, h₂, Option.some.injEq] at k₂
  rw [e₃, h₃, Option.some.injEq] at k₃
  subst k₁ k₂ k₃
  obtain ⟨_, _, _, _, _, _, d₁, v₁⟩ := u₁
  obtain ⟨_, _, _, _, _, _, d₂, v₂⟩ := u₂
  obtain ⟨_, _, _, _, _, _, d₃, v₃⟩ := u₃
  rw [eraseVal_unboxed d₁ v₁ rfl, eraseVal_unboxed d₂ v₂ rfl, eraseVal_unboxed d₃ v₃ rfl]
  simp [eraseVal_eq_lit]

theorem asList?_inv {p : Program} {l : Value} {xs : List Value} (h : p.asList? l = some xs) :
    (∃ c s, l = .con c [0] [s] [] ∧ p.known.listNil = some c ∧ xs = []) ∨
    ∃ c s x tl ys, l = .con c [0] [s] [x, tl] ∧ p.known.listCons = some c ∧
      p.asList? tl = some ys ∧ xs = x :: ys := by
  unfold Program.asList? at h
  split at h
  · split at h
    · rename_i _ c ls s hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp only [Option.some.injEq] at h
      exact .inl ⟨c, s, by rw [hc.2], hc.1.symm, h.symm⟩
    · cases h
  · split at h
    · rename_i _ c ls s x tl hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.1 h
      exact .inr ⟨c, s, x, tl, ys, by rw [hc.2], hc.1.symm, hys, rfl⟩
    · cases h
  · cases h

theorem asArray?_inv {p : Program} {v : Value} {xs : List Value} (h : p.asArray? v = some xs) :
    ∃ c s l, v = .con c [0] [s] [l] ∧ p.known.arrayMk = some c ∧ p.asList? l = some xs := by
  unfold Program.asArray? at h
  split at h
  · split at h
    · rename_i _ c ls s l hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨c, s, l, by rw [hc.2], hc.1.symm, h⟩
    · cases h
  · cases h

/-- The elements of a list spine are smaller than the spine. -/
theorem asList?_sizeOf {p : Program} {xs : List Value} :
    ∀ {l : Value}, p.asList? l = some xs → ∀ x ∈ xs, sizeOf x < sizeOf l := by
  induction xs with
  | nil => intro l _ x hx; cases hx
  | cons y ys ih =>
    intro l h x hx
    rcases asList?_inv h with ⟨c, s, rfl, -, he⟩ | ⟨c, s, y', tl, ys', rfl, -, htl, he⟩
    · cases he
    · simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := ih htl x hx
        omega

/-- A list spine of elements read at `t` erases to a spine erasure reads as the elements'
erasures, which observe as a list the view accepts at `t` element by element. -/
theorem reads_asList {p : Program} {I : IxCC.Lam.Erase.Input} {T : List Lam.CtorInfo}
    {G : Rt.Sig} (hk : arrPinsOk p I = true) {t : Rt.FoTy} {xs : List Value} :
    (∀ x ∈ xs, Reads I T G x t) → ∀ {l : Value}, p.asList? l = some xs →
      ∃ L ws os, eraseVal I l = some L ∧
        IxCC.Lam.Val.asList (.src (I.known.listNil.getD 0)) (.src (I.known.listCons.getD 0)) L =
          some ws ∧ obsList ws = some os ∧
        (fieldsView T G (List.replicate os.length t) os).isSome = true := by
  simp only [arrPinsOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨ha, hpB⟩, -⟩, eNil⟩, eCons⟩ := hk
  have hp := IxCC.Lam.Erase.Proof.arrayPinsOk_of_B hpB
  have hna : ∀ c, c ≠ I.known.arrayMk.getD 0 → (I.hasArray && I.known.arrayMk == some c) = false :=
    fun c hc => by
      rw [hp.hMk]
      simp only [ha, Bool.true_and]
      exact decide_eq_false (Ne.symm hc)
  obtain ⟨sfN, lvN, tyN, hdN⟩ := hp.dNil
  obtain ⟨sfC, lvC, tyC, hdC⟩ := hp.dCons
  have huL := hp.noUnboxList
  induction xs with
  | nil =>
    intro _ l hl
    rcases asList?_inv hl with ⟨c, s, rfl, hc, -⟩ | ⟨c, s, x, tl, ys, -, -, -, he⟩
    · rw [eNil, hp.hNil, Option.some.injEq] at hc
      subst hc
      refine ⟨.con (.src (I.known.listNil.getD 0)) [], [], [], ?_, ?_, rfl, by simp [fieldsView]⟩
      · rw [eraseVal_con hdN (by rw [IxCC.Lam.Erase.Input.unbox?_prof]; exact huL)
          (hna _ (Ne.symm hp.neMkNil))]
        simp [eraseKept_eq_nil, IxCC.Lam.Erase.Input.ctorKey, hp.aliasNil]
      · simp [IxCC.Lam.Val.asList]
    · cases he
  | cons y ys ih =>
    intro hr l hl
    rcases asList?_inv hl with ⟨c, s, rfl, -, he⟩ | ⟨c, s, x, tl, ys', rfl, hc, htl, he⟩
    · cases he
    · simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [eCons, hp.hCons, Option.some.injEq] at hc
      subst hc
      obtain ⟨w, o, hw, ho, hv⟩ := hr _ (List.mem_cons_self ..)
      obtain ⟨L, ws, os, hL, hws, hos, hfv⟩ :=
        ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) htl
      refine ⟨.con (.src (I.known.listCons.getD 0)) [w, L], w :: ws, o :: os, ?_, ?_, ?_, ?_⟩
      · rw [eraseVal_con hdC (by rw [IxCC.Lam.Erase.Input.unbox?_prof]; exact huL)
          (hna _ (Ne.symm hp.neMkCons))]
        simp [eraseKept_eq_nil, eraseKept_eq_cons, IxCC.Lam.Erase.Input.ctorKey, hp.aliasCons,
          IxCC.Lam.Erase.Input.kept_prof, hp.keptCons0, hp.keptCons1, hw, hL]
      · simp [IxCC.Lam.Val.asList, hws]
      · simp [obsList, ho, hos]
      · rw [List.length_cons, List.replicate_succ]
        exact fieldsView_cons hv hfv

/-- **An array of elements read at `t` is read at `.arr t`.** -/
theorem reads_asArray {p : Program} {I : IxCC.Lam.Erase.Input} {T : List Lam.CtorInfo}
    {G : Rt.Sig} (hk : arrPinsOk p I = true) {t : Rt.FoTy} {v : Value} {xs : List Value}
    (hv : p.asArray? v = some xs) (hr : ∀ x ∈ xs, Reads I T G x t) : Reads I T G v (.arr t) := by
  obtain ⟨c, s, l, rfl, hc, hl⟩ := asArray?_inv hv
  obtain ⟨L, ws, os, hL, hws, hos, hfv⟩ := reads_asList hk hr hl
  have hk' := hk
  simp only [arrPinsOk, Bool.and_eq_true, beq_iff_eq] at hk'
  obtain ⟨⟨⟨⟨ha, hpB⟩, eMk⟩, -⟩, -⟩ := hk'
  have hp := IxCC.Lam.Erase.Proof.arrayPinsOk_of_B hpB
  rw [eMk, hp.hMk, Option.some.injEq] at hc
  subst hc
  obtain ⟨sf, lv, ty, hd⟩ := hp.dMk
  refine ⟨.con .arr ws, .arr os, ?_, by simp [obsV, hos], ?_⟩
  · rw [IxCC.Lam.Erase.Proof.eraseVal_con, hd]
    dsimp only
    rw [IxCC.Lam.Erase.Input.unbox?_prof, hp.noUnboxArr]
    dsimp only
    rw [hp.hNil, hp.hCons]
    have hm : (I.known.arrayMk == some (I.known.arrayMk.getD 0)) = true := by
      rw [hp.hMk]; simp
    simp [ha, hm, IxCC.Lam.Erase.eraseNth_eq_zero, hL, hws]
  · obtain ⟨vals, hvals⟩ := Option.isSome_iff_exists.1 hfv
    simp [treeView, hvals]

/-- The field shape `wrapperField?` returns, and where it comes from. -/
theorem wrapperField?_some {p : Program} {I : IxCC.Lam.Erase.Input} {datas : List DataDecl}
    {d : Nat} {σ : Shape} (h : wrapperField? p I datas d = some σ) :
    ∃ D c fl s lv ind cidx np nf ty j, datas[d]? = some D ∧ D.ctors = [(c, fl)] ∧
      I.decl? c = some (.ctor s lv ind cidx np nf ty) ∧ I.unbox? ind [] = some j ∧
      fl[j]? = some σ ∧ notStrCtor p c = true := by
  unfold wrapperField? at h
  split at h
  · rename_i D hD
    split at h
    · rename_i k hk
      split at h
      · rename_i hns
        split at h
        · rename_i s lv ind cidx np nf ty hd
          obtain ⟨j, hj, hσ⟩ := Option.bind_eq_some_iff.1 h
          exact ⟨D, k.1, k.2, s, lv, ind, cidx, np, nf, ty, j, hD, hk, hd, hj, hσ, hns⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- A value read as a constructor other than the pinned `String.ofByteArray` is that constructor. -/
theorem con_of_notStr {p : Program} {v : Value} {c : CId} {ls : Levels} {ps : List Slot}
    {fs : List Value} (h : p.ctorForm v = .con c ls ps fs) (hn : notStrCtor p c = true) :
    v = .con c ls ps fs := by
  rcases ctorForm_eq_con h with h | ⟨t, -, ht⟩
  · exact h
  · have hs := (strExpand?_form ht).1
    simp [notStrCtor, hs] at hn

/-! ## The lemma

By induction on a bound on the value's size: a constructor's fields, an array's elements and
an unboxed entry's field are smaller than the value, and `reads_fieldsT` takes the bound's
induction hypothesis, so there is no well-founded recursion through `cases`. The trap-allowing
judgment `ValOkT` is the general one (`ValOk.toT`); `reads_lt` is its instance. -/

/-- The fields of a constructor value, from field `i` on, are read at the field types
their kept shapes are read at, given that every value below the bound is read. -/
theorem reads_fieldsT {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)} (n : Nat)
    (ih : ∀ (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOkT p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty)
    (c : CId) (q : Profile) :
    ∀ (fs : List Value) (fl : List Shape) (i : Nat) (tys : List Rt.FoTy), sizeOf fs < n →
      ValsOkT p cert.sig fs fl → fieldsRead p I cert.datas (I.kept c q) m i fl tys = true →
      ReadsAll I T G c q i fs tys
  | [], fl, i, tys, _, hfs, hr => by
    cases hfs
    simp only [fieldsRead, List.isEmpty_iff] at hr
    subst hr
    exact ⟨[], [], by simp [eraseKept_eq_nil], by simp [obsList], by simp [fieldsView]⟩
  | v :: vs, fl, i, tys, hn, hfs, hr => by
    cases hfs with
    | cons hv hvs =>
      have hn' : sizeOf v < n ∧ sizeOf vs < n := by
        simp only [List.cons.sizeOf_spec] at hn
        omega
      simp only [fieldsRead] at hr
      by_cases hk : I.kept c q i = true
      · simp only [hk, ↓reduceIte] at hr
        cases tys with
        | nil => simp at hr
        | cons ty tys' =>
          simp only [Bool.and_eq_true] at hr
          obtain ⟨w, o, hw, ho, ht⟩ := ih v _ ty hn'.1 hv hr.1
          obtain ⟨ws, os, hks, hos, hfv⟩ :=
            reads_fieldsT n ih c q vs _ (i + 1) tys' hn'.2 hvs hr.2
          exact ⟨w :: ws, o :: os, by simp [eraseKept_eq_cons, hks, hk, hw],
            by simp [obsList, ho, hos], fieldsView_cons ht hfv⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨ws, os, hks, hos, hfv⟩ := reads_fieldsT n ih c q vs _ (i + 1) tys hn'.2 hvs hr
        exact ⟨ws, os, by simp [eraseKept_eq_cons, hks, hk], hos, hfv⟩

theorem readsOk_of_base {p : Program} {I : IxCC.Lam.Erase.Input} {datas : List DataDecl}
    {m : List (Nat × Nat)} {σ : Shape} {ty : Rt.FoTy} (h : readsOkBase p I m σ ty = true) :
    readsOk p I datas m σ ty = true := by
  simp [readsOk, h]

/-- One step of `reads_ltT` at a shape read structurally. -/
theorem reads_baseT {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) (n : Nat)
    (ih : ∀ (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOkT p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty)
    (v : Value) (σ : Shape) (ty : Rt.FoTy) (hn : sizeOf v < n + 1)
    (hv : ValOkT p cert.sig v σ) (hr : readsOkBase p I m σ ty = true) : Reads I T G v ty := by
  cases σ with
  | nat =>
    cases ty with
    | nat =>
      obtain ⟨k, rfl⟩ := hv.nat_inv
      exact ⟨.lit (.nat k), .nat k, by simp [eraseVal_eq_lit], by simp [obsV], by simp [treeView]⟩
    | ind _ | arr _ => simp [readsOkBase] at hr
  | word w =>
    cases ty with
    | nat =>
      obtain ⟨k, -, hk, -, -⟩ := hv.word_inv
      exact ⟨.lit (.nat k), .nat k, eraseVal_word hr hk, by simp [obsV], by simp [treeView]⟩
    | ind _ | arr _ => simp [readsOkBase] at hr
  | arr e k =>
    cases ty with
    | arr t =>
      simp only [readsOkBase, Bool.and_eq_true] at hr
      obtain ⟨-, xs, hxs, hel⟩ := hv.arr_inv
      obtain ⟨c, s, l, rfl, -, hl⟩ := asArray?_inv hxs
      refine reads_asArray hr.1 hxs fun x hx => ih x e t ?_ (hel x hx) (readsOk_of_base hr.2)
      have := asList?_sizeOf hl x hx
      simp only [Value.con.sizeOf_spec, List.cons.sizeOf_spec] at hn
      omega
    | nat | ind _ => simp [readsOkBase] at hr
  | data d =>
    cases ty with
    | nat => simp [readsOkBase] at hr
    | arr _ => simp [readsOkBase] at hr
    | ind i =>
      simp only [readsOkBase, decide_eq_true_eq] at hr
      obtain ⟨c, ls, ps, fs, D, j, fl, hcf, hD, hc, -, hls, hfs⟩ := hv.data_inv_all
      have he := List.all_eq_true.1 hm (d, i) hr
      have hD' : cert.datas[d]? = some D := hD
      simp only [hD'] at he
      have hcr0 := List.all_eq_true.1 he (c, fl) (List.mem_of_getElem? hc)
      simp only [Bool.and_eq_true] at hcr0
      obtain ⟨hns, hcr⟩ := hcr0
      obtain rfl := con_of_notStr hcf hns
      have hfn : sizeOf fs < n := by
        simp only [Value.con.sizeOf_spec] at hn
        omega
      have hcr' : ctorReads p I T G cert.datas m D.ls i c fl = true := hcr
      unfold ctorReads at hcr'
      cases hd : I.decl? c with
      | none => simp [hd] at hcr'
      | some decl =>
        cases decl with
        | ctor s lv ind cidx np nf ty' =>
          simp only [hd, Bool.and_eq_true, Bool.not_eq_true'] at hcr'
          obtain ⟨⟨hu, hna⟩, hrest⟩ := hcr'
          cases hinfo : Fir.CtorInfo.ofKey T (.src (I.alias c)) with
          | none => simp [hinfo] at hrest
          | some info =>
            cases htys : G.ctor? i info.tag with
            | none => simp [hinfo, htys] at hrest
            | some tys =>
              simp only [hinfo, htys] at hrest
              subst hls
              obtain ⟨ws, os, hk, ho, hfv⟩ :=
                reads_fieldsT n ih c _ fs fl 0 tys hfn hfs hrest
              refine ⟨.con (I.ctorKey c) ws, .ctor (I.alias c) os, ?_, ?_,
                treeView_ctor hinfo htys hfv⟩
              · rw [eraseVal_con hd (Option.isNone_iff_eq_none.1 hu) hna, hk]
                rfl
              · simp [obsV, IxCC.Lam.Erase.Input.ctorKey, ho]
        | _ => simp [hd] at hcr'
  | enum _ => cases ty <;> simp [readsOkBase] at hr
  | irr => cases ty <;> simp [readsOkBase] at hr
  | fn _ _ => cases ty <;> simp [readsOkBase] at hr
  | inter _ _ => cases ty <;> simp [readsOkBase] at hr
  | any => cases ty <;> simp [readsOkBase] at hr
  | natLt _ => cases ty <;> simp [readsOkBase] at hr

/-- One step of `reads_ltT` at a data entry that erasure unboxes, read as its field. -/
theorem reads_wrapT {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) (n : Nat)
    (ih : ∀ (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOkT p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty)
    (v : Value) (d : Nat) (σ' : Shape) (ty : Rt.FoTy) (hn : sizeOf v < n + 1)
    (hv : ValOkT p cert.sig v (.data d)) (hf : wrapperField? p I cert.datas d = some σ')
    (hw : readsOkBase p I m σ' ty = true) : Reads I T G v ty := by
  obtain ⟨D, c, fl, s, lv, ind, cidx, np, nf, ty', j, hD, hct, hd, hu, hσ, hns⟩ :=
    wrapperField?_some hf
  obtain ⟨c', ls, ps, fs, D', j', fl', hcf, hD', hc', -, -, hfs⟩ := hv.data_inv_all
  have hD'' : cert.datas[d]? = some D' := hD'
  rw [hD] at hD''
  cases hD''
  rw [hct] at hc'
  cases j' with
  | succ _ => simp at hc'
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc'
    obtain ⟨rfl, rfl⟩ := hc'
    obtain rfl := con_of_notStr hcf hns
    obtain ⟨a, ha, hva⟩ := hfs.get _ _ j σ' hσ
    have hsz : sizeOf a < n := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? ha)
      simp only [Value.con.sizeOf_spec] at hn
      omega
    obtain ⟨w, o, hw', ho, ht⟩ :=
      reads_baseT hm n ih a σ' ty (Nat.lt_succ_of_lt hsz) hva hw
    exact ⟨w, o, by rw [eraseVal_unboxed hd hu ha]; exact hw', ho, ht⟩

theorem strPinsOk_spec {p : Program} {I : IxCC.Lam.Erase.Input} (h : strPinsOk p I = true) :
    I.strArrB = true ∧ p.known.stringOfByteArray = I.known.stringOfByteArray ∧
      ∀ s, I.pinProg.strExpand? s = p.strExpand? s := by
  simp only [strPinsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨hA, h1, fun s => ?_⟩
  unfold Program.strExpand? Program.strBytes?
  rw [Program.mkWord?_congr (p := I.pinProg) (q := p) h4.symm h5.symm h6.symm,
    Program.mkArray?_congr (p := I.pinProg) (q := p) h7.symm h8.symm h9.symm]
  dsimp only [IxCC.Lam.Erase.Input.pinProg]
  rw [← h1, ← h2, ← h3]

/-- The bytes of a string as numbers have observations, one number each. -/
theorem obsList_bytes : ∀ (l : List UInt8),
    obsList (l.map fun b => IxCC.Lam.Val.lit (.nat b.toNat)) = some (l.map fun b => .nat b.toNat)
  | [] => by simp [obsList]
  | b :: l => by simp [obsList, obsV, obsList_bytes l]

/-- The view accepts numbers at `nat`, one per position. -/
theorem fieldsView_bytes {T : List Lam.CtorInfo} {G : Rt.Sig} : ∀ (l : List UInt8),
    (fieldsView T G (List.replicate l.length .nat) (l.map fun b => Obs.nat b.toNat)).isSome = true
  | [] => by simp [fieldsView]
  | b :: l => by
    rw [List.length_cons, List.replicate_succ, List.map_cons]
    exact fieldsView_cons (by simp [treeView]) (fieldsView_bytes l)

/-- **A string literal is read at `.arr .nat`**, as the array of its UTF-8 bytes, where its
constructor form exists and erasure reads it through its byte field. -/
theorem reads_strLit {p : Program} {I : IxCC.Lam.Erase.Input} {T : List Lam.CtorInfo}
    {G : Rt.Sig} (hk : strPinsOk p I = true) {t : String} (ht : (p.strExpand? t).isSome = true) :
    Reads I T G (.str t) (.arr .nat) := by
  obtain ⟨hA, -, hE⟩ := strPinsOk_spec hk
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨vals, hvals⟩ := Option.isSome_iff_exists.1 (fieldsView_bytes (T := T) (G := G)
    t.toUTF8.toList)
  refine ⟨.con .arr (t.toUTF8.toList.map fun b => .lit (.nat b.toNat)),
    .arr (t.toUTF8.toList.map fun b => .nat b.toNat), ?_, ?_, ?_⟩
  · simp [eraseVal_eq_str, IxCC.Lam.Erase.Input.strImage, hE, he, hA]
  · simp [obsV, obsList_bytes]
  · rw [String.toUTF8_eq_toByteArray] at hvals
    simp [treeView, hvals]

/-- One step of `reads_ltT` at the `String` entry, read through its byte field (`strReads`). -/
theorem reads_strT {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) (n : Nat)
    (ih : ∀ (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOkT p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty)
    (v : Value) (d : Nat) (ty : Rt.FoTy) (hn : sizeOf v < n + 1)
    (hv : ValOkT p cert.sig v (.data d)) (hs : strReads p I cert.datas m d ty = true) :
    Reads I T G v ty := by
  unfold strReads at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hk, rfl⟩, hs⟩ := hs
  split at hs
  · rename_i D hD
    split at hs
    · rename_i c d' rest hct
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨hc, hw⟩ := hs
      obtain ⟨c', ls, ps, fs, D', j', fl', hcf, hD', hc', -, -, hfs⟩ := hv.data_inv_all
      have hD'' : cert.datas[d]? = some D' := hD'
      rw [hD] at hD''
      cases hD''
      rw [hct] at hc'
      cases j' with
      | succ _ => simp at hc'
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hc'
        obtain ⟨hcc, rfl⟩ := hc'
        subst hcc
        rcases ctorForm_eq_con hcf with rfl | ⟨t, rfl, ht⟩
        · obtain ⟨hA, h1, -⟩ := strPinsOk_spec hk
          have hub : I.unboxesAt0B c 2 = true := by
            simp only [IxCC.Lam.Erase.Input.strArrB, Bool.and_eq_true] at hA
            have hs := hA.1.2
            rw [← h1, hc] at hs
            simpa using hs
          obtain ⟨sf, lv, ind, cidx, np, tyc, hdc, hu⟩ :=
            IxCC.Lam.Erase.Proof.unboxesAt0_of_B hub
          cases hf : wrapperField? p I cert.datas d' with
          | none => simp [hf] at hw
          | some σ' =>
            simp only [hf] at hw
            obtain ⟨b, hb0, hb⟩ := hfs.get _ _ 0 (.data d') (by simp)
            have hsz : sizeOf b < n + 1 := by
              have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hb0)
              simp only [Value.con.sizeOf_spec] at hn
              omega
            obtain ⟨w, o, hw', ho, ht⟩ := reads_wrapT hm n ih b d' σ' (.arr .nat) hsz hb hf hw
            exact ⟨w, o, by rw [eraseVal_unboxed hdc hu hb0]; exact hw', ho, ht⟩
        · exact reads_strLit hk (by rw [ht]; rfl)
    · simp at hs
  · simp at hs

/-- `reads_val` below a size bound, under the trap-allowing judgment. -/
theorem reads_ltT {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) :
    ∀ (n : Nat) (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOkT p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty
  | 0, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, v, σ, ty, hn, hv, hr => by
    have ih := fun v σ ty h hv hr => reads_ltT hm n v σ ty h hv hr
    unfold readsOk at hr
    simp only [Bool.or_eq_true] at hr
    rcases hr with hb | hw
    · exact reads_baseT hm n ih v σ ty hn hv hb
    · cases σ with
      | data d =>
        simp only [Bool.or_eq_true] at hw
        rcases hw with hw | hs
        · cases hf : wrapperField? p I cert.datas d with
          | none => simp [hf] at hw
          | some σ' =>
            simp only [hf] at hw
            exact reads_wrapT hm n ih v d σ' ty hn hv hf hw
        · exact reads_strT hm n ih v d ty hn hv hs
      | _ => simp at hw

/-- The fields of a constructor value, from field `i` on, are read at the field types
their kept shapes are read at, given that every value below the bound is read. -/
theorem reads_fields {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)} (n : Nat)
    (ih : ∀ (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOk p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty)
    (c : CId) (q : Profile) :
    ∀ (fs : List Value) (fl : List Shape) (i : Nat) (tys : List Rt.FoTy), sizeOf fs < n →
      ValsOk p cert.sig fs fl → fieldsRead p I cert.datas (I.kept c q) m i fl tys = true →
      ReadsAll I T G c q i fs tys
  | [], fl, i, tys, _, hfs, hr => by
    cases hfs
    simp only [fieldsRead, List.isEmpty_iff] at hr
    subst hr
    exact ⟨[], [], by simp [eraseKept_eq_nil], by simp [obsList], by simp [fieldsView]⟩
  | v :: vs, fl, i, tys, hn, hfs, hr => by
    cases hfs with
    | cons hv hvs =>
      have hn' : sizeOf v < n ∧ sizeOf vs < n := by
        simp only [List.cons.sizeOf_spec] at hn
        omega
      simp only [fieldsRead] at hr
      by_cases hk : I.kept c q i = true
      · simp only [hk, ↓reduceIte] at hr
        cases tys with
        | nil => simp at hr
        | cons ty tys' =>
          simp only [Bool.and_eq_true] at hr
          obtain ⟨w, o, hw, ho, ht⟩ := ih v _ ty hn'.1 hv hr.1
          obtain ⟨ws, os, hks, hos, hfv⟩ :=
            reads_fields n ih c q vs _ (i + 1) tys' hn'.2 hvs hr.2
          exact ⟨w :: ws, o :: os, by simp [eraseKept_eq_cons, hks, hk, hw],
            by simp [obsList, ho, hos], fieldsView_cons ht hfv⟩
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨ws, os, hks, hos, hfv⟩ := reads_fields n ih c q vs _ (i + 1) tys hn'.2 hvs hr
        exact ⟨ws, os, by simp [eraseKept_eq_cons, hks, hk], hos, hfv⟩


/-- `reads_val` below a size bound. -/
theorem reads_lt {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) :
    ∀ (n : Nat) (v : Value) (σ : Shape) (ty : Rt.FoTy), sizeOf v < n →
      ValOk p cert.sig v σ → readsOk p I cert.datas m σ ty = true → Reads I T G v ty :=
  fun n v σ ty hn hv hr => reads_ltT hm n v σ ty hn hv.toT hr

/-- **A value of a shape read at `ty` is read at `ty`.** -/
theorem reads_val {p : Src.Program} {cert : Cert} {I : IxCC.Lam.Erase.Input}
    {T : List Lam.CtorInfo} {G : Rt.Sig} {m : List (Nat × Nat)}
    (hm : mapReads p I T G cert.datas m = true) (v : Value) (σ : Shape) (ty : Rt.FoTy)
    (hv : ValOk p cert.sig v σ) (hr : readsOk p I cert.datas m σ ty = true) : Reads I T G v ty :=
  reads_lt hm (sizeOf v + 1) v σ ty (Nat.lt_succ_self _) hv hr

/-! ## The view, a root, and the hook -/

/-- **The tree view accepts every value of a shape read at the root's readback type.**
This is the hypothesis `hview` of `rc_sound_of_shape`. -/
theorem rc_view_tree_ok {f : Recheck.RcReplay.Front} {cert : Cert} {r : Nat} {G : Rt.Sig}
    {ty : Rt.FoTy} {m : List (Nat × Nat)} {ρ : Shape} (hty : f.tys r = some (G, ty))
    (hm : mapReads f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) f.anf.ctors G
      cert.datas m = true)
    (hρ : readsOk f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) cert.datas m ρ ty =
      true) (v : Value) (hv : ValOk f.src cert.sig v ρ) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨w, o, hw, ho, ht⟩ := reads_val hm v ρ ty hv hρ
  have hobs : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram) = some o := by
    show (eraseVal _ v).bind obsV = some o
    rw [hw]
    exact ho
  rw [hobs]
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 ht
  simp [Recheck.RcReplay.Front.view, Recheck.RcReplay.treeViewOf, hty, ho']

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

/-- **Functional progress at a tree root, from the checks.** -/
theorem rc_neverWrong_of_treeRoot {f : Recheck.RcReplay.Front} {sc : Cert}
    {m : List (Nat × Nat)} (h : certOk f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : treeRootOk f sc m r ns.length = true) : NeverWrong f.source (r, ns) := by
  unfold treeRootOk treeRootOkOn at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    cases hty : f.tys r with
    | none => simp [hroot, hty] at hn
    | some gt =>
      obtain ⟨G, ty⟩ := gt
      simp only [hroot, hty] at hn
      obtain ⟨⟨c', ls', σ⟩, hmem, he⟩ := List.any_eq_true.1 hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨⟨⟨hc, hls⟩, hσ⟩, hread⟩, hmap⟩ := he
      subst hc
      subst hls
      have hc' : (c', ([] : Levels),
          arrows (List.replicate ns.length .nat) (resAfter ns.length σ)) ∈ sc.insts := by
        rw [← hσ]
        exact hmem
      exact neverWrong_of_shape_view (sig := sc.sig) (view := f.view) (sigOk_of_cert h) hroot ns
        hc' (rc_view_tree_ok hty hmap hread)

/-- **Any view accepts every value of an enumeration's shape** if it accepts each listed
constructor, none of which has a universe parameter (`view_enum_ok` for any view). -/
theorem view_enum_ok_any {src : Src.Program} {ch : Src.Relevance.Checked} {sig : Sig}
    {view : Nat → Option Obs → Option (Option Obs)} {r : Nat} {B : CId} {cs : List CId}
    (hB : sig.enums B = some cs)
    (hcs : ∀ c, c ∈ cs → (IxCC.Lam.Erase.Input.ofProgram src ch).lvls c = 0 ∧
      view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c [] [] []) :
          Lang.Val CheckedProgram)) ≠ none)
    (v : Value) (hv : ValOk src sig v (.enum B)) :
    view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨c, ls, cs', rfl, hB', hc⟩ := hv.enum_inv
  rw [hB] at hB'
  cases hB'
  obtain ⟨hl, hne⟩ := hcs c hc
  have e : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c ls [] []) :
        Lang.Val CheckedProgram) =
      Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram src ch, Value.con c [] [] []) :
          Lang.Val CheckedProgram) := by
    show (eraseVal _ (Value.con c ls [] [])).bind obsV =
      (eraseVal _ (Value.con c [] [] [])).bind obsV
    rw [eraseVal_enum_levels _ hl]
  rw [e]
  exact hne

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

/-- **Functional progress at an enumeration root of the reference-counted front.** -/
theorem rc_neverWrong_of_enumRoot {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOk f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : rcEnumRootOk f sc r ns.length = true) : NeverWrong f.source (r, ns) := by
  unfold rcEnumRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot] at hn
    obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hB, hc⟩, hall⟩ := he
    refine neverWrong_of_shape_view (sig := sc.sig) (view := f.view) (sigOk_of_cert h) hroot ns
      hc (view_enum_ok_any (sig := sc.sig) hB ?_)
    intro c' hc'
    have hc2 := List.all_eq_true.1 hall c' hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    refine ⟨hc2.1, ?_⟩
    intro hnone
    have h2 := hc2.2
    rw [hnone] at h2
    exact Bool.noConfusion h2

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

theorem rcRootsOk_get {f : Recheck.RcReplay.Front} {sc : Cert} {ms : List (List (Nat × Nat))} :
    ∀ (arities : List Nat) (r0 : Nat), rcRootsOk f sc ms r0 arities = true →
    ∀ (i n : Nat), arities[i]? = some n → rcRootOk f sc (ms.getD (r0 + i) []) (r0 + i) n = true
  | [], _, _, i, n, hi => by simp at hi
  | k :: rest, r0, h, i, n, hi => by
    simp only [rcRootsOk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact h.1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      have := rcRootsOk_get rest (r0 + 1) h.2 i n hi
      have e : r0 + (i + 1) = r0 + 1 + i := by omega
      rw [e]
      exact this

/-- **The shape check on a reference-counted artifact**: the certificate checks on the
checked source the replay made, and each root is read at its stated parameter count. -/
def rcCheckShaped (a : Recheck.RcReplay.Artifact) (sc : Cert) (ms : List (List (Nat × Nat)))
    (arities : List Nat) : Bool :=
  certOk a.front.src sc && rcRootsOk a.front sc ms 0 arities

/-- **`RcReplay.soundUnified` with no escape, from the replay and the shape check.** For a
caller that has run the replay already (`compile`'s plain-RC checker). -/
theorem rcCheckShaped_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : Recheck.RcReplay.Cert} {a : Recheck.RcReplay.Artifact} (hrun : Recheck.RcReplay.runUnified cfg P c = .ok a)
    {sc : Cert} {ms : List (List (Nat × Nat))} {arities : List Nat}
    (h : rcCheckShaped a sc ms arities = true) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (r : Nat) (ns : List Nat)
    (hr : arities[r]? = some ns.length) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) := by
  simp only [rcCheckShaped, Bool.and_eq_true] at h
  have hn := rcRootsOk_get arities 0 h.2 r ns.length hr
  rw [Nat.zero_add] at hn
  refine rc_sound_of_neverWrong hrun D hD (r, ns) hi ?_
  unfold rcRootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with (hn | hn) | hn
  · exact rc_neverWrong_of_check h.1 ns hn
  · exact rc_neverWrong_of_enumRoot h.1 ns hn
  · exact rc_neverWrong_of_treeRoot h.1 ns hn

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

/-- **`RcReplay.soundUnified` with no escape, from the checker's acceptance alone**, for roots
with a `Nat` or enumeration result and for roots whose result is a first-order
constructor tree (a list, a pair, a tree of them). -/
theorem rcRunShapedTree_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.RcReplay.Cert}
    {sc : Cert} {ms : List (List (Nat × Nat))} {arities : List Nat}
    {a : Recheck.RcReplay.Artifact}
    (h : rcRunShapedTree cfg P c sc ms arities = .ok a) (D : X86.Driver)
    (hD : D.Ok a.backend.encoded.text.size) (r : Nat) (ns : List Nat)
    (hr : arities[r]? = some ns.length) (hi : a.front.Covered c (r, ns)) :
    (∀ k w, Lang.run (a.linked D) (r, ns) k = .ok w →
      ∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (r, ns) k' = .ok v ∧
        a.front.view r (Lang.obs v) = some w) ∧
    (∀ k, ¬ (Lang.run (a.linked D) (r, ns) k).GoesWrong) := by
  unfold rcRunShapedTree at h
  cases hrun : Recheck.RcReplay.runUnified cfg P c with
  | error e => simp [hrun] at h
  | ok a' =>
    simp only [hrun] at h
    split at h
    · rename_i hc
      cases h
      exact rcCheckShaped_sound hrun hc D hD r ns hr hi
    · cases h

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

/-- **Functional progress at a root of the plain-RC shape checkers, from the checks.** -/
theorem rc_neverWrong_of_dataRoot {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOk f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : rcDataRootOk f sc r ns.length = true) : NeverWrong f.source (r, ns) := by
  unfold rcDataRootOk rcRootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with (hn | hn) | hn
  · exact rc_neverWrong_of_check h ns hn
  · exact rc_neverWrong_of_enumRoot h ns hn
  · exact rc_neverWrong_of_treeRoot h ns hn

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

/-- On a front the artifact agrees with, `artDataRootOk` is `rcDataRootOk`. -/
theorem rcDataRootOk_of_art {f : Recheck.RcReplay.Front} {a : Recheck.Artifact}
    (hs : f.src = a.src) (hc : f.checked = a.checked) (ha : f.anf = a.anf)
    (hcfg : f.cfg.base = a.cfg) {sc : Cert} {r n : Nat} (h : artDataRootOk a sc r n = true) :
    rcDataRootOk f sc r n = true := by
  have e : f.tys = artTys a := by
    funext r
    simp only [Recheck.RcReplay.Front.tys, artTys, hs, hcfg]
  unfold rcDataRootOk rcRootOk treeRootOk rcEnumRootOk Recheck.RcReplay.Front.view
  unfold artDataRootOk artEnumRootOk at h
  rw [e, hs, hc, ha]
  exact h

end IxCC.SrcShape
