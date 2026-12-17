import IxCC.Shape.Src.JudgmentT
import IxCC.Shape.Src.SynthT
import IxCC.Shape.Src.Tree

/-!
# The shape decision with arrays: never stuck (`IxCC.Shape.Src.CheckT`)

`IxCC.Shape.Src.JudgmentT`'s judgment decided from the same untrusted certificate as `certOk`
(`Cert`): `certOkT` is `certOk` with each instance checked by `entryOkT`, which accepts what
`entryOk` accepts and, beyond it (`entryExtOk`), an instance of an array primitive (`arrayOk`, at
levels `[0]`), of a word operation of `wordArgsT` (`wordOkT`), of an empty recursor or a `case`
entry over one (`arityShapeOk`: F4 traps), or a body or recursor checked with `synthT` (which reads a
word as its tower entry, so a word decision's reference body checks). `sigOkT_of_certT`: `SigOkT`.
Every per-kind check of `IxCC.Shape.Src.Check` is reused unchanged through `entryOk_sound` and
`ConstOk.toT`.

What the decision gives (`neverStuck_of_checkT` and the root corollaries): the viewed source is
**never stuck** at a root whose instance the certificate lists. It may trap (an array access out of
range), which the trap-reporting outcomes of `IxCC.Exe.Plain.Trap` report. `certOk` and its
`NeverWrong` theorems are unchanged; a program `certOk` accepts, `certOkT` accepts.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang Obs)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Progress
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

theorem arrKnown_of {p : Program} (h : arrKnownB p = true) : ArrKnown p := by
  simp only [arrKnownB, Bool.and_eq_true] at h
  obtain ⟨⟨hm, hn⟩, hc⟩ := h
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  exact ⟨m, n, c, hm, hn, hc⟩

/-- Entry `d` of the certificate is a `List` of elements of shape `e` (`ListEntry`, decided). -/
def listEntryB (p : Program) (cert : Cert) (d : Nat) (e : Shape) : Bool :=
  match cert.datas[d]?, p.known.listNil, p.known.listCons with
  | some D, some nil, some cons =>
    decide (D.params.length = 1) && decide (D.ls = [0]) &&
      decide (D.ctors = [(nil, []), (cons, [e, .data d])])
  | _, _, _ => false

theorem listEntry_of {p : Program} {cert : Cert} {d : Nat} {e : Shape}
    (h : listEntryB p cert d e = true) : ListEntry p cert.sig d e := by
  unfold listEntryB at h
  cases hD : cert.datas[d]? with
  | none => simp [hD] at h
  | some D =>
  cases hn : p.known.listNil with
  | none => simp [hD, hn] at h
  | some nil =>
  cases hc : p.known.listCons with
  | none => simp [hD, hn, hc] at h
  | some cons =>
  simp only [hD, hn, hc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpl, hls⟩, hct⟩ := h
  exact ⟨D, nil, cons, hD, hpl, hls, hn, hc, hct⟩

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

theorem arrayOk_sound {p : Program} {cert : Cert} {op : ArrayOp} {σ : Shape}
    (h : arrayOk p cert op σ = true) :
    ∃ σs τ, HeadOkT p cert.sig (.array op) [0] σs τ ∧ σ = arrows σs τ := by
  cases op <;> simp only [arrayOk, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · -- mk
    obtain ⟨⟨hk, hL⟩, hσ⟩ := h
    exact ⟨_, _, .arrMk (argAt 0 σ) (elemOf (resAfter 2 σ)) (dataIdx (argAt 1 σ))
      (arrKnown_of hk) (listEntry_of hL), hσ⟩
  · -- emptyWithCapacity
    exact ⟨_, _, .arrEmpty (argAt 0 σ) (elemOf (resAfter 2 σ)) (arrKnown_of h.1), h.2⟩
  · -- size
    exact ⟨_, _, .arrSize (argAt 0 σ) (elemOf (argAt 1 σ)), h⟩
  · -- getInternal
    exact ⟨_, _, .arrGet (argAt 0 σ) (resAfter 4 σ) (argAt 3 σ), h⟩
  · -- getD
    exact ⟨_, _, .arrGetD (argAt 0 σ) (argAt 3 σ), h⟩
  · -- set
    exact ⟨_, _, .arrSet (argAt 0 σ) (argAt 3 σ) (argAt 4 σ) (arrKnown_of h.1), h.2⟩
  · -- setIfInBounds
    exact ⟨_, _, .arrSetIf (argAt 0 σ) (argAt 3 σ) (arrKnown_of h.1), h.2⟩
  · -- push
    exact ⟨_, _, .arrPush (argAt 0 σ) (argAt 2 σ) (arrKnown_of h.1), h.2⟩
  · -- pop
    exact ⟨_, _, .arrPop (argAt 0 σ) (elemOf (argAt 1 σ)) (arrKnown_of h.1), h.2⟩

/-- **A representation primitive at an instance** (`HeadOkT`'s rules `natToLimbs`, `natOfLimbs`,
decided). -/
def natRepOk (p : Program) (cert : Cert) (op : ArrayOp) (σ : Shape) : Bool :=
  match op with
  | .toLimbs =>
    arrKnownB p && p.known.uint64.isSome && (cert.sig.words .w64).isSome &&
      decide (σ = arrows [.nat] (.arr (.word .w64) none))
  | .ofLimbs => decide (σ = arrows [.arr (.word .w64) none] .nat)
  | _ => false

theorem natRepOk_sound {p : Program} {cert : Cert} {op : ArrayOp} {σ : Shape}
    (h : natRepOk p cert op σ = true) :
    ∃ σs τ, HeadOkT p cert.sig (.array op) [] σs τ ∧ σ = arrows σs τ := by
  cases op <;> simp only [natRepOk, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · -- toLimbs
    obtain ⟨⟨⟨hk, hu⟩, hw⟩, hσ⟩ := h
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨_, _, .natToLimbs d (arrKnown_of hk) hu hd, hσ⟩
  · -- ofLimbs
    exact ⟨_, _, .natOfLimbs, h⟩

/-- The instance has exactly `n` arguments, of any shapes, and any result (a head that traps). -/
def arityShapeOk (n : Nat) (σ : Shape) : Bool :=
  decide ((argsUpTo n σ).length = n) && decide (σ = arrows (argsUpTo n σ) (resAfter n σ))

theorem arityShapeOk_sound {n : Nat} {σ : Shape} (h : arityShapeOk n σ = true) :
    ∃ σs τ, σs.length = n ∧ σ = arrows σs τ := by
  simp only [arityShapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, h.1, h.2⟩

def isEmptyKind : Option RecKind → Bool
  | some .empty => true
  | _ => false

theorem isEmptyKind_sound {k : Option RecKind} (h : isEmptyKind k = true) : k = some .empty := by
  cases k with
  | none => simp [isEmptyKind] at h
  | some kind =>
    cases kind with
    | empty => rfl
    | ordinary => simp [isEmptyKind] at h
    | subsingleton _ _ => simp [isEmptyKind] at h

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

theorem entryOkT_sound {p : Program} {cert : Cert} {c : CId} {ls : Levels} {σ : Shape}
    (h : entryOkT p cert c ls σ = true) : ConstOkT p cert.sig c ls σ := by
  simp only [entryOkT, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (entryOk_sound h).toT
  · unfold entryExtOk at h
    cases hres : p.table.resolveOf c with
    | none =>
      simp only [hres] at h
      cases hd : p.decl? c with
      | none => simp [hd] at h
      | some d =>
        cases d with
        | defn kind safety lvls ty v =>
          cases kind <;> cases safety <;> simp only [hd, Bool.false_eq_true] at h
          · exact .body (.defn hres hd) (chkT_sound h)
          · simp only [Bool.and_eq_true] at h
            exact .body (.opaq hres hd h.1) (chkT_sound h.2)
        | recr s kk lv np nmot nmin ni ind rules ty =>
          simp only [hd, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with (⟨hk, ha⟩ | ⟨hk, hr⟩) | hsub
          · obtain ⟨σs, τ, hlen, rfl⟩ := arityShapeOk_sound ha
            exact .head (.old (.recr hres hd))
              (.recrEmpty c ls σs τ s kk lv np nmot nmin ni ind rules ty hd (isEmptyKind_sound hk)
                hlen)
          · obtain ⟨σs, τ, hh, rfl⟩ := recrOkAtT_sound (ls := ls) hd (isOrdinary_sound hk) hr
            exact .head (.old (.recr hres hd)) (.old hh)
          · cases hkind : (p.table.recKindOf c).map (·.atLevels ls) with
            | none => simp [hkind] at hsub
            | some kind =>
              cases kind with
              | subsingleton w srcs =>
                rw [hkind] at hsub
                have hsub' : recrSubOkAtT cert ls σ np nmot nmin ni rules srcs _ _ _ _ = true :=
                  hsub
                obtain ⟨σs, τ, hh, rfl⟩ := recrSubOkAtT_sound (p := p) hd hkind hsub'
                exact .head (.old (.recr hres hd)) (.old hh)
              | ordinary =>
                rw [hkind] at hsub
                exact Bool.noConfusion hsub
              | empty =>
                rw [hkind] at hsub
                exact Bool.noConfusion hsub
        | _ => simp [hd] at h
    | some res =>
      cases res with
      | array op thm =>
        simp only [hres, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · obtain ⟨σs, τ, hh, rfl⟩ := arrayOk_sound h
          exact .head (.array hres) hh
        · obtain ⟨σs, τ, hh, rfl⟩ := natRepOk_sound h
          exact .head (.array hres) hh
      | word w op thm =>
        simp only [hres] at h
        unfold wordOkT at h
        cases ha : wordArgsT w op with
        | none => simp [ha] at h
        | some st =>
          obtain ⟨σs, τ⟩ := st
          simp only [ha, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, hτ⟩ := h
          exact .head (.old (.word hres)) (.word w op ls σs τ ha hτ)
      | eqn thm body =>
        simp only [hres] at h
        exact .body (.eqn hres) (chkT_sound h)
      | case r =>
        simp only [hres] at h
        cases hd : p.decl? r with
        | none => simp [hd] at h
        | some d =>
          cases d with
          | recr s kk lv np nmot nmin ni ind rules ty =>
            simp only [hd, Bool.and_eq_true] at h
            obtain ⟨hk, ha⟩ := h
            obtain ⟨σs, τ, hlen, rfl⟩ := arityShapeOk_sound ha
            exact .head (.old (.cases hres))
              (.casesEmpty c r ls σs τ s kk lv np nmot nmin ni ind rules ty hres hd
                (isEmptyKind_sound hk) hlen)
          | _ => simp [hd] at h
      | _ => simp [hres] at h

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

theorem strEntryArrAt_sound {p : Program} {cert : Cert} {d dB : Nat}
    (hw : cert.words.all (wordEntryOk p cert) = true)
    (h : strEntryArrAt p cert d dB = true) (s : String) :
    ∃ e, p.strExpand? s = some e ∧ ValOkT p cert.sig e (.data d) := by
  unfold strEntryArrAt at h
  cases hcs : p.known.stringOfByteArray with
  | none => simp [hcs] at h
  | some cs =>
  cases hcb : p.known.byteArrayMk with
  | none => simp [hcs, hcb] at h
  | some cb =>
  cases hu : p.known.uint8 with
  | none => simp [hcs, hcb, hu] at h
  | some u8 =>
  cases hD : cert.datas[d]? with
  | none => simp [hcs, hcb, hu, hD] at h
  | some D =>
  cases hB : cert.datas[dB]? with
  | none => simp [hcs, hcb, hu, hD, hB] at h
  | some B =>
  simp only [hcs, hcb, hu, hD, hB, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hDc, hDp⟩, hDl⟩, hBc⟩, hBp⟩, hBl⟩, hk⟩, e8, he8⟩ := h
  let sα : Slot := .val (.irr (some (.const u8 [])) [] [])
  obtain ⟨xs, hxs, hall⟩ := mapM_mkWord (words_w8 hw he8) s.toUTF8.toList
  obtain ⟨a, ha, haa⟩ := mkArray_ok (arrKnown_of hk) sα xs
  have hav : ValOkT p cert.sig a (.arr (.word .w8) none) :=
    .arr haa fun x hx => (hall x hx).toT
  have hBv : ValOkT p cert.sig (.con cb [] [] [a]) (.data dB) :=
    .data (j := 0) hB (by simp [hBc]) (by simp [hBp]) (.cons hav .nil) hBl.symm
  refine ⟨.con cs [] [] [.con cb [] [] [a], .irr none [] []], ?_, ?_⟩
  · simp only [Program.strExpand?, Program.strBytes?, hcs, hcb, hu, hxs]
    simp [ha, sα]
  · exact .data (j := 0) hD (by simp [hDc]) (by simp [hDp]) (.cons hBv (.cons .irr .nil))
      hDl.symm

theorem strEntryOkT_sound {p : Program} {cert : Cert}
    (hw : cert.words.all (wordEntryOk p cert) = true) (h : strEntryOkT p cert = true) :
    ∀ d, cert.sig.str = some d → ∀ s,
      ∃ e, p.strExpand? s = some e ∧ ValOkT p cert.sig e (.data d) := by
  intro d hd s
  have hd' : cert.str = some d := hd
  unfold strEntryOkT at h
  rw [hd', Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨e, he, hv⟩ := strEntryAt_sound hw h s
    exact ⟨e, he, hv.toT⟩
  · exact strEntryArrAt_sound hw h s

/-! ## Array lists -/

/-- **An array list**: `s` is the structure whose one constructor is the pinned `Array.mk`, and `d`
is a `List` entry of elements of shape `e` (`listEntryB`). -/
def arrListOk (p : Program) (cert : Cert) (a : CId × Shape × Nat) : Bool :=
  match p.decl? a.1, p.known.arrayMk with
  | some (.induct _ _ _ _ _ [m]), some am => m == am && listEntryB p cert a.2.2 a.2.1
  | _, _ => false

/-- Field 0 of an array read through an accepted array list is the array's list, a value of the
list entry. -/
theorem arrListOk_sound {p : Program} {cert : Cert} {s : CId} {e : Shape} {d : Nat}
    (h : arrListOk p cert (s, e, d) = true) (v : Value) (xs : List Value)
    (hv : p.asArray? v = some xs) (hall : ∀ x, x ∈ xs → ValOkT p cert.sig x e) :
    ∃ l, p.projectField s 0 v = .ok l ∧ ValOkT p cert.sig l (.data d) := by
  unfold arrListOk at h
  cases hd : p.decl? s with
  | none => simp [hd] at h
  | some D =>
  cases ham : p.known.arrayMk with
  | none => cases D <;> simp_all
  | some am =>
  obtain ⟨sf, lv, np, ni, ty, rfl, hL⟩ : ∃ sf lv np ni ty, D = .induct sf lv np ni ty [am] ∧
      listEntryB p cert d e = true := by
    cases D with
    | induct sf lv np ni ty cs =>
      match cs, h with
      | [m], h =>
        simp only [hd, ham, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, hL⟩ := h
        exact ⟨sf, lv, np, ni, ty, rfl, hL⟩
      | [], h => simp [hd, ham] at h
      | _ :: _ :: _, h => simp [hd, ham] at h
    | _ => simp [hd, ham] at h
  unfold Program.asArray? at hv
  split at hv
  · rename_i c ls sl l
    split at hv
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hc, rfl⟩ := hc
      rw [ham] at hc
      cases hc
      refine ⟨l, ?_, valOkT_of_asList (listEntry_of hL) xs l hv hall⟩
      simp [Program.projectField, hd, Result.ofOption]
    · cases hv
  · cases hv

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

/-- One value of an entry with a single constructor of the listed fields. -/
theorem valOkT_single {p : Program} {cert : Cert} {d : Nat} {D : DataDecl} {c : CId}
    {fl : List Shape} {v : Value} (hD : cert.datas[d]? = some D) (hct : D.ctors = [(c, fl)])
    (hv : ValOkT p cert.sig v (.data d)) :
    ∃ ls ps fs, p.ctorForm v = .con c ls ps fs ∧ ps.length = D.params.length ∧
      ValsOkT p cert.sig fs fl := by
  obtain ⟨c1, ls1, ps1, fs1, D1, j1, fl1, hcf, hD1, hc1, hps1, hfs1⟩ := hv.data_inv
  have e1 : some D1 = some D := hD1.symm.trans hD
  cases e1
  rw [hct] at hc1
  obtain ⟨-, he⟩ := getElem?_singleton_some hc1
  cases he
  exact ⟨_, _, _, hcf, hps1, hfs1⟩

/-- **Every value of a width's entry is a word of the width** (`wordEntryOk_range` at `ValOkT`). -/
theorem wordEntryOk_rangeT {p : Program} {cert : Cert} {w : Width} {d dB dF : Nat}
    (h : wordEntryOk p cert (w, d, dB, dF) = true) (v : Value)
    (hv : ValOkT p cert.sig v (.data d)) : ∃ n, p.asWord? w v = some n := by
  unfold wordEntryOk at h
  cases hc : p.wordCtor? w with
  | none => simp [hc] at h
  | some c =>
  cases hb : p.known.bitVecOfFin with
  | none => simp [hc, hb] at h
  | some bv =>
  cases hf : p.known.finMk with
  | none => simp [hc, hb, hf] at h
  | some fin =>
  cases hD : cert.datas[d]? with
  | none => simp [hc, hb, hf, hD] at h
  | some D =>
  cases hDB : cert.datas[dB]? with
  | none => simp [hc, hb, hf, hD, hDB] at h
  | some DB =>
  cases hDF : cert.datas[dF]? with
  | none => simp [hc, hb, hf, hD, hDB, hDF] at h
  | some DF =>
  simp only [hc, hb, hf, hD, hDB, hDF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hct, hp⟩, -⟩, hbt⟩, hpb⟩, -⟩, hft⟩, hpf⟩, -⟩ := h
  obtain ⟨ls1, ps1, fs1, hcf1, hps1, hfs1⟩ := valOkT_single hD hct hv
  obtain ⟨u, rfl, hu⟩ := hfs1.one_inv
  obtain rfl := con_of_ctorForm hcf1 (by simp)
  obtain ⟨ls2, ps2, fs2, hcf2, hps2, hfs2⟩ := valOkT_single hDB hbt hu
  obtain ⟨x, rfl, hx⟩ := hfs2.one_inv
  obtain rfl := con_of_ctorForm hcf2 (by simp)
  obtain ⟨ls3, ps3, fs3, hcf3, hps3, hfs3⟩ := valOkT_single hDF hft hx
  rw [hp] at hps1
  rw [hpb] at hps2
  rw [hpf] at hps3
  obtain rfl := con_of_ctorForm hcf3 (fun h => by rw [h.1] at hps3; simp at hps3)
  obtain ⟨a, b, rfl, ha, -⟩ := hfs3.two_inv
  obtain ⟨n, rfl, hn⟩ := ha.natLt_inv
  cases ps1 with
  | cons _ _ => simp at hps1
  | nil =>
  cases ps2 with
  | nil => simp at hps2
  | cons s2 t2 =>
  cases t2 with
  | cons _ _ => simp at hps2
  | nil =>
  cases ps3 with
  | nil => simp at hps3
  | cons s3 t3 =>
  cases t3 with
  | cons _ _ => simp at hps3
  | nil => exact ⟨n, by simp [Program.asWord?, hc, hb, hf, hn]⟩

/-- **The decision is sound**: a certificate that passes `certOkT` states a signature the
program agrees with (`SigOkT`). -/
theorem sigOkT_of_certT {p : Program} {cert : Cert} (h : certOkT p cert = true) :
    SigOkT p cert.sig := by
  unfold certOkT at h
  rw [instsOkT_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hi, he⟩, hdt⟩, hwd⟩, hstr⟩ := h
  have hW : ∀ w d, cert.sig.words w = some d → ∀ n, n < w.size →
      ∃ v, p.mkWord? w n = some v ∧ p.asWord? w v = some n ∧ ValOkT p cert.sig v (.data d) := by
    intro w d hw n hn
    have hw' : (cert.words.lookup w).map (·.1) = some d := hw
    cases hl : cert.words.lookup w with
    | none => simp [hl] at hw'
    | some e =>
      obtain ⟨d', dB, dF⟩ := e
      simp only [hl, Option.map_some, Option.some.injEq] at hw'
      subst hw'
      obtain ⟨v, hmk, has, hvd⟩ :=
        wordEntryOk_sound (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) n hn
      exact ⟨v, hmk, has, hvd.toT⟩
  have hR : ∀ w d v, cert.sig.words w = some d → ValOkT p cert.sig v (.data d) →
      ∃ n, p.asWord? w v = some n := by
    intro w d v hw hv
    have hw' : (cert.words.lookup w).map (·.1) = some d := hw
    cases hl : cert.words.lookup w with
    | none => simp [hl] at hw'
    | some e =>
      obtain ⟨d', dB, dF⟩ := e
      simp only [hl, Option.map_some, Option.some.injEq] at hw'
      subst hw'
      exact wordEntryOk_rangeT (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) v hv
  have hD : ∀ (d : Nat) (D : DataDecl), cert.datas[d]? = some D →
      ctorsOk p D 0 D.ctors = true ∧ structOk p D = true := by
    intro d D hd
    have := List.all_eq_true.1 hdt D (List.mem_iff_getElem?.2 ⟨d, hd⟩)
    simpa using this
  refine ⟨fun c ls σ hc => entryOkT_sound (List.all_eq_true.1 hi (c, ls, σ) hc),
    fun I cs hI i c hic => ?_, fun d D hd j c fl hj => ?_,
    fun d D hd hst c fl hct => structOk_sound (hD d D hd).2 hst c fl hct, hW, hR,
    strEntryOkT_sound hwd hstr.1,
    fun s e d hd => arrListOk_sound (List.all_eq_true.1 hstr.2 _ (mem_of_arrListOf hd))⟩
  · have hmem := mem_of_lookupEnum _ _ _ hI
    obtain ⟨s, lv, ty, hd, hz, hs⟩ :=
      enumOk_sound cs 0 (List.all_eq_true.1 he (I, cs) hmem) i c hic
    rw [Nat.zero_add] at hd
    exact ⟨s, lv, ty, hd, hz, hs⟩
  · obtain ⟨s, lv, ty, hdc, hz, hs⟩ := ctorsOk_sound D.ctors 0 (hD d D hd).1 j c fl hj
    rw [Nat.zero_add] at hdc
    exact ⟨s, lv, ty, hdc, hz, hs⟩

/-! ## The discharge, from the decision: never stuck -/

/-- **E4: never stuck, from the decision, at a root the certificate lists, whatever the view.** If
`certOkT` accepts the certificate on the checked source, root `r`'s constant has the instance
`Nat → … → Nat → ρ` (as many parameters as the input), and the view reads every value of shape `ρ`,
then the viewed source is stuck at no clock on that input (it may trap). -/
theorem neverStuck_of_checkT {src : Src.Program} {ch : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)} {sc : Cert} (h : certOkT src sc = true)
    {r : Nat} {addr : Ixon.Address} {c : CId} (hroot : src.roots[r]? = some (addr, c))
    (ns : List Nat) {ρ : Shape}
    (hc : (c, ([] : Levels), arrows (List.replicate ns.length .nat) ρ) ∈ sc.insts)
    (hview : ∀ v, ValOkT src sc.sig v ρ → view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram src ch, v) : Lang.Val CheckedProgram)) ≠ none) :
    NeverStuck (⟨⟨src, ch⟩, view⟩ : Source) (r, ns) :=
  neverStuck_of_shape_viewT (sigOkT_of_certT h) hroot ns hc hview

/-- **Never stuck at a `Nat` root, from the two checks** (immortal and zero-RC front). -/
theorem neverStuck_of_checkT_nat {f : Recheck.Front} {sc : Cert} (h : certOkT f.src sc = true)
    {r : Nat} (ns : List Nat) (hn : natRootOk f.src sc r ns.length = true) :
    NeverStuck f.source (r, ns) := by
  unfold natRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact neverStuck_of_checkT (view := f.view) h hroot ns hn.1
      (view_nat_okT (.inr (tys_nat_of_resultTy hroot hn.2)))

/-- **Never stuck at a `Nat` root, from the two checks** (reference-counted front). -/
theorem rc_neverStuck_of_checkT_nat {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOkT f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : natRootOk f.src sc r ns.length = true) : NeverStuck f.source (r, ns) := by
  unfold natRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
    refine neverStuck_of_checkT (view := f.view) h hroot ns hn.1 fun v hv => ?_
    obtain ⟨n, rfl⟩ := hv.nat_inv
    exact rc_view_nat_ok (sig := sc.sig) (rc_tys_nat_of_resultTy hroot hn.2) (.lit n) .lit

/-- **Never stuck at an enumeration root, from the two checks** (immortal and zero-RC front). -/
theorem neverStuck_of_checkT_enum {f : Recheck.Front} {sc : Cert} (h : certOkT f.src sc = true)
    {r : Nat} (ns : List Nat) (hn : enumRootOk f sc r ns.length = true) :
    NeverStuck f.source (r, ns) := by
  unfold enumRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot] at hn
    obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hB, hc⟩, hall⟩ := he
    refine neverStuck_of_checkT (view := f.view) h hroot ns hc
      (view_enum_okT (sig := sc.sig) hB ?_)
    intro c' hc'
    have hc2 := List.all_eq_true.1 hall c' hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    refine ⟨hc2.1, ?_⟩
    intro hnone
    have h2 := hc2.2
    rw [hnone] at h2
    exact Bool.noConfusion h2

/-- **Never stuck at an enumeration root, from the two checks** (reference-counted front). -/
theorem rc_neverStuck_of_checkT_enum {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOkT f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : rcEnumRootOk f sc r ns.length = true) : NeverStuck f.source (r, ns) := by
  unfold rcEnumRootOk at hn
  cases hroot : f.src.roots[r]? with
  | none => simp [hroot] at hn
  | some e =>
    obtain ⟨addr, c⟩ := e
    simp only [hroot] at hn
    obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hB, hc⟩, hall⟩ := he
    refine neverStuck_of_checkT (view := f.view) h hroot ns hc
      (view_enum_okT (sig := sc.sig) hB ?_)
    intro c' hc'
    have hc2 := List.all_eq_true.1 hall c' hc'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
    refine ⟨hc2.1, ?_⟩
    intro hnone
    have h2 := hc2.2
    rw [hnone] at h2
    exact Bool.noConfusion h2

/-- **Never stuck, unviewed**, from the decision: the checked source itself, at a root of any
result shape the certificate gives it. -/
theorem neverStuck_checked_of_certT {src : Src.Program} {ch : Src.Relevance.Checked} {sc : Cert}
    (h : certOkT src sc = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : src.roots[r]? = some (addr, c)) (ns : List Nat) {ρ : Shape}
    (hc : (c, ([] : Levels), arrows (List.replicate ns.length .nat) ρ) ∈ sc.insts) (k : Nat) :
    Lang.run (⟨src, ch⟩ : CheckedProgram) (r, ns) k ≠ .stuck :=
  neverStuck_checkedT (sigOkT_of_certT h) hroot ns hc k

section TreeT

open IxCC.Lam.Erase (eraseVal eraseKept)
open IxCC.Lam.Erase.Proof (obsV obsList)
open IxCC.Rt.Rc.Procs.Readback (treeView fieldsView)

/-! ## Tree roots under the trap-allowing judgment

`rc_view_tree_ok` for `ValOkT`: a value of a shape read at a readback type is read at that
type (`reads_ltT`, `Tree.lean`), so the tree view accepts it. -/

/-- **The tree view accepts every value of a shape read at the root's readback type**, under
the trap-allowing judgment. -/
theorem rc_view_tree_okT {f : Recheck.RcReplay.Front} {cert : Cert} {r : Nat} {G : Rt.Sig}
    {ty : Rt.FoTy} {m : List (Nat × Nat)} {ρ : Shape} (hty : f.tys r = some (G, ty))
    (hm : mapReads f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) f.anf.ctors G
      cert.datas m = true)
    (hρ : readsOk f.src (IxCC.Lam.Erase.Input.ofProgram f.src f.checked) cert.datas m ρ ty =
      true) (v : Value) (hv : ValOkT f.src cert.sig v ρ) :
    f.view r (Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨w, o, hw, ho, ht⟩ := reads_ltT hm (sizeOf v + 1) v ρ ty (Nat.lt_succ_self _) hv hρ
  have hobs : Lang.obs (S := CheckedProgram)
      ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, v) : Lang.Val CheckedProgram) = some o := by
    show (eraseVal _ v).bind obsV = some o
    rw [hw]
    exact ho
  rw [hobs]
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 ht
  simp [Recheck.RcReplay.Front.view, Recheck.RcReplay.treeViewOf, hty, ho']

/-- **Never stuck at a tree root, from the two checks** (reference-counted front). -/
theorem rc_neverStuck_of_treeRootT {f : Recheck.RcReplay.Front} {sc : Cert}
    {m : List (Nat × Nat)} (h : certOkT f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : treeRootOk f sc m r ns.length = true) : NeverStuck f.source (r, ns) := by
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
      exact neverStuck_of_checkT (view := f.view) h hroot ns hc'
        (rc_view_tree_okT hty hmap hread)

/-- **Never stuck at a root of the plain-RC shape checkers** (`rcDataRootOk`: a `Nat` root, an
enumeration root or a first-order data root), under the trap-allowing certificate check. -/
theorem rc_neverStuck_of_dataRootT {f : Recheck.RcReplay.Front} {sc : Cert}
    (h : certOkT f.src sc = true) {r : Nat} (ns : List Nat)
    (hn : rcDataRootOk f sc r ns.length = true) : NeverStuck f.source (r, ns) := by
  unfold rcDataRootOk rcRootOk at hn
  simp only [Bool.or_eq_true] at hn
  rcases hn with (hn | hn) | hn
  · exact rc_neverStuck_of_checkT_nat h ns hn
  · exact rc_neverStuck_of_checkT_enum h ns hn
  · exact rc_neverStuck_of_treeRootT h ns hn

end TreeT

end IxCC.SrcShape
