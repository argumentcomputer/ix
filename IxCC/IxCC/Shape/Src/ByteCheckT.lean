import IxCC.Shape.Src.CheckT
import IxCC.Shape.Src.ByteCheck
import IxCC.Shape.Src.Hook
import IxCC.Exe.Bytes.RcExe

/-! # Shape decision with arrays for standard-input `ByteArray` roots (`IxCC.Shape.Src.ByteCheckT`)

Extends `IxCC.SrcShape.CheckT` (the trap-allowing, never-stuck shape decision with arrays,
`certOkT`) to standard-input `ByteArray → Nat | Enum B` roots:

* `byteArrayEntryOkT`: accepts BOTH:
  - arrayified `ByteArray` entries produced by `Produce.produceAllT`
    (`DBa.ctors = [(ids.baMk, [.arr (.word .w8) none])]` or
     `[(ids.baMk, [.arr (.data dU8) none])]`, with `p.known.{arrayMk,listNil,listCons}` matching `ids`),
    via `ValOkT.arr`, AND
  - un-arrayified `ByteArray → Array → List → UInt8` towers (`byteArrayEntryOk`), directly under
    `certOkT`.
* `byteArrayEntryOkT_sound`: every canonical `Recheck.srcByteArray? p ids pArr pList bs` satisfies
  `ValOkT p cert.sig vBa (.data dBa)`.
* `byteRun_okT_of_certT`: composes `run_okT_vals` with `byteArrayEntryOkT_sound`, proving
  `ResOkT p cert.sig ρ (Src.run p k root [vBa])` (timeout, trap, or value of shape `ρ`).
* `byteNotStuck_of_certT_{nat,enum}`, `byteRootOkT`, and `byteNotStuck_of_byteRootOkT`:
  discharges `¬ Exe.Bytes.ByteSourceStuck f.src f.checked f.view ids pArr pList bs` for all
  `bs : List UInt8` (traps are reported by `ByteExeOutcomeT`). -/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Obs Lang)
open IxCC.Shape (Shape arrows)
open IxCC.Lam.Erase.Proof (CheckedProgram)

/-! ## Decidable `ByteArray` entry and root checks under `certOkT` -/

/-- Arrayified `ByteArray` entry (`Produce.produceAllT`): `ByteArray.mk` carries an array
`.arr (.word .w8) none` or `.arr (.data dU8) none`, and `p.known.{arrayMk,listNil,listCons}`
match `ids`. -/
def byteArrayEntryOkArrT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds) (dBa : Nat) : Bool :=
  match cert.words.lookup .w8, cert.datas[dBa]? with
  | some (dU8, _, _), some DBa =>
    let arrFieldOk :=
      decide (DBa.ctors = [(ids.baMk, [.arr (.word .w8) none])]) ||
      decide (DBa.ctors = [(ids.baMk, [.arr (.data dU8) none])])
    arrFieldOk &&
    decide (DBa.params.length = 0) && decide (DBa.ls = []) &&
    decide (p.known.arrayMk = some ids.arrMk) &&
    decide (p.known.listNil = some ids.listNil) &&
    decide (p.known.listCons = some ids.listCons) &&
    (p.wordCtor? .w8).isSome && p.known.bitVecOfFin.isSome && p.known.finMk.isSome
  | _, _ => false

/-- Check that `cert`'s data table contains a valid `ByteArray` entry at `dBa` — either arrayified
(`byteArrayEntryOkArrT`, from `Produce.produceAllT`) or an explicit `ByteArray → Array → List → UInt8`
tower (`byteArrayEntryOk`, from `Produce.produceAll`). -/
def byteArrayEntryOkT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds) (dBa : Nat) : Bool :=
  byteArrayEntryOkArrT p cert ids dBa ||
  match cert.datas[dBa]? with
  | some DBa =>
    match DBa.ctors with
    | [(cBa, [.data dArr])] =>
      if cBa == ids.baMk then
        match cert.datas[dArr]? with
        | some DArr =>
          match DArr.ctors with
          | [(cArr, [.data dList])] =>
            if cArr == ids.arrMk then byteArrayEntryOk p cert ids dBa dArr dList else false
          | _ => false
        | none => false
      else false
    | _ => false
  | none => false

/-- Check whether `cert` witnesses a `ByteArray → ρ` root shape for `root` at data index `dBa`. -/
def byteRootShapeOkT (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (dBa : Nat) (ρ : Shape) : Bool :=
  byteArrayEntryOkT p cert ids dBa &&
  decide ((root, ([] : Levels), arrows [.data dBa] ρ) ∈ cert.insts)

/-- Search `cert.datas` for a data index `dBa` witnessing `byteRootShapeOkT`. -/
def findByteRootShapeT? (p : Program) (cert : Cert) (ids : Exe.ByteArrayIds)
    (root : CId) (ρ : Shape) : Option Nat :=
  (List.range cert.datas.length).find? fun dBa => byteRootShapeOkT p cert ids root dBa ρ

theorem findByteRootShapeT?_some {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {root : CId} {ρ : Shape} {dBa : Nat}
    (h : findByteRootShapeT? p cert ids root ρ = some dBa) :
    byteRootShapeOkT p cert ids root dBa ρ = true := by
  unfold findByteRootShapeT? at h
  exact List.find?_some (p := fun dBa => byteRootShapeOkT p cert ids root dBa ρ) h

/-- Check whether root 0 of `f` has a `ByteArray → Nat` shape in `sc`. -/
def byteNatRootOkT (src : Program) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  match src.roots[0]? with
  | some (_, root) =>
    (findByteRootShapeT? src sc ids root .nat).isSome &&
    decide (Recheck.resultTy src root = some .nat)
  | none => false

/-- Check whether root 0 of `f` has a `ByteArray → Enum B` shape in `sc` whose constructors are
all level-monomorphic and accepted by `f.view 0`. -/
def byteEnumRootOkT (f : Recheck.Front) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  match f.src.roots[0]? with
  | some (_, root) =>
    sc.enums.any fun e =>
      decide (lookupEnum sc.enums e.1 = some e.2) &&
      (findByteRootShapeT? f.src sc ids root (.enum e.1)).isSome &&
      e.2.all fun c' =>
        decide ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0) &&
        (f.view 0 (Lang.obs (S := CheckedProgram)
          ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
            Lang.Val CheckedProgram))).isSome
  | none => false

/-- **A standard-input `ByteArray → Nat | Enum` root of `sc` under `certOkT`** (mirror of
`SrcShape.rootOk`). -/
def byteRootOkT (f : Recheck.Front) (sc : Cert) (ids : Exe.ByteArrayIds) : Bool :=
  byteNatRootOkT f.src sc ids || byteEnumRootOkT f sc ids

/-! ## Soundness proofs under `certOkT` -/

private theorem wordValOkT_of_certT {p : Program} {cert : Cert}
    (hc : certOkT p cert = true) {dU8 dB dF : Nat}
    (hl : cert.words.lookup .w8 = some (dU8, dB, dF)) (b : UInt8) :
    ∃ vb, p.mkWord? .w8 b.toNat = some vb ∧
      ValOkT p cert.sig vb (.data dU8) ∧ ValOkT p cert.sig vb (.word .w8) := by
  have hwd : cert.words.all (wordEntryOk p cert) = true := by
    unfold certOkT at hc; simp only [Bool.and_eq_true] at hc; exact hc.1.2
  have hw : cert.sig.words .w8 = some dU8 := by simp [Cert.sig, hl]
  have hlt : b.toNat < Width.w8.size := by
    have := b.toNat_lt
    simpa [Width.size, Width.bits] using this
  obtain ⟨vb, hmk, has, hvd⟩ :=
    wordEntryOk_sound (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) b.toNat hlt
  have hvdT := hvd.toT
  exact ⟨vb, hmk, hvdT, .word has hw hvdT⟩

private theorem srcByteList?_asList_valOkT {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dU8 dB dF : Nat}
    (hc : certOkT p cert = true)
    (hl : cert.words.lookup .w8 = some (dU8, dB, dF))
    (hNil : p.known.listNil = some ids.listNil)
    (hCons : p.known.listCons = some ids.listCons) (pList : Slot) :
    ∀ bs : List UInt8,
      ∃ vl xs, Recheck.srcByteList? p ids pList bs = some vl ∧
        p.asList? vl = some xs ∧
        (∀ x, x ∈ xs → ValOkT p cert.sig x (.data dU8) ∧ ValOkT p cert.sig x (.word .w8))
  | [] =>
    ⟨.con ids.listNil [0] [pList] [], [], rfl, by simp [Program.asList?, hNil],
      fun _ hx => by cases hx⟩
  | b :: bs => by
    obtain ⟨vb, hmk, hvd, hvw⟩ := wordValOkT_of_certT hc hl b
    obtain ⟨vt, xs, hvt, hasT, hxs⟩ := srcByteList?_asList_valOkT hc hl hNil hCons pList bs
    refine ⟨.con ids.listCons [0] [pList] [vb, vt], vb :: xs,
      by simp [Recheck.srcByteList?, hmk, hvt],
      by simp [Program.asList?, hCons, hasT], ?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hvd, hvw⟩
    · exact hxs x hx

private theorem srcByteList?_valOkT {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dU8 dB dF dList : Nat} {DList : DataDecl}
    (hc : certOkT p cert = true)
    (hl : cert.words.lookup .w8 = some (dU8, dB, dF))
    (hDL : cert.datas[dList]? = some DList)
    (hct : DList.ctors = [(ids.listNil, []), (ids.listCons, [.word .w8, .data dList])] ∨
           DList.ctors = [(ids.listNil, []), (ids.listCons, [.data dU8, .data dList])])
    (hpL : DList.params.length = 1) (hlsL : DList.ls = [0]) (pList : Slot) :
    ∀ bs : List UInt8,
      ∃ vl, Recheck.srcByteList? p ids pList bs = some vl ∧ ValOkT p cert.sig vl (.data dList)
  | [] => by
    refine ⟨.con ids.listNil [0] [pList] [], rfl, ?_⟩
    rcases hct with h1 | h2
    · exact .data (j := 0) hDL (by simp [h1]) (by simp [hpL]) .nil hlsL.symm
    · exact .data (j := 0) hDL (by simp [h2]) (by simp [hpL]) .nil hlsL.symm
  | b :: bs => by
    obtain ⟨vb, hmk, hvd, hvw⟩ := wordValOkT_of_certT hc hl b
    obtain ⟨vt, hvt, hvtl⟩ := srcByteList?_valOkT hc hl hDL hct hpL hlsL pList bs
    refine ⟨.con ids.listCons [0] [pList] [vb, vt], by simp [Recheck.srcByteList?, hmk, hvt], ?_⟩
    rcases hct with h1 | h2
    · exact .data (j := 1) hDL (by simp [h1]) (by simp [hpL]) (.cons hvw (.cons hvtl .nil)) hlsL.symm
    · exact .data (j := 1) hDL (by simp [h2]) (by simp [hpL]) (.cons hvd (.cons hvtl .nil)) hlsL.symm

theorem byteArrayEntryOkArrT_sound {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dBa : Nat} (hc : certOkT p cert = true)
    (hba : byteArrayEntryOkArrT p cert ids dBa = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ∃ vBa, Recheck.srcByteArray? p ids pArr pList bs = some vBa ∧
      ValOkT p cert.sig vBa (.data dBa) := by
  unfold byteArrayEntryOkArrT at hba
  cases hl : cert.words.lookup .w8 with
  | none => simp [hl] at hba
  | some w =>
    obtain ⟨dU8, dB, dF⟩ := w
    cases hDBa : cert.datas[dBa]? with
    | none => simp [hl, hDBa] at hba
    | some DBa =>
      simp only [hl, hDBa, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hba
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hctB, hpB⟩, hlsB⟩, hArr⟩, hNil⟩, hCons⟩, -⟩, -⟩, -⟩ := hba
      obtain ⟨vl, xs, hvl, hasL, hxs⟩ := srcByteList?_asList_valOkT hc hl hNil hCons pList bs
      have hasA : p.asArray? (.con ids.arrMk [0] [pArr] [vl]) = some xs := by
        simp [Program.asArray?, hArr, hasL]
      refine ⟨.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]],
        by simp [Recheck.srcByteArray?, hvl], ?_⟩
      rcases hctB with h1 | h2
      · have hvA : ValOkT p cert.sig (.con ids.arrMk [0] [pArr] [vl]) (.arr (.word .w8) none) :=
          .arr hasA (fun x hx => (hxs x hx).2)
        exact .data (j := 0) hDBa (by simp [h1]) (by simp [hpB]) (.cons hvA .nil) hlsB.symm
      · have hvA : ValOkT p cert.sig (.con ids.arrMk [0] [pArr] [vl]) (.arr (.data dU8) none) :=
          .arr hasA (fun x hx => (hxs x hx).1)
        exact .data (j := 0) hDBa (by simp [h2]) (by simp [hpB]) (.cons hvA .nil) hlsB.symm

theorem byteArrayEntryOk_soundT {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dBa dArr dList : Nat} (hc : certOkT p cert = true)
    (hba : byteArrayEntryOk p cert ids dBa dArr dList = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ∃ vBa, Recheck.srcByteArray? p ids pArr pList bs = some vBa ∧
      ValOkT p cert.sig vBa (.data dBa) := by
  unfold byteArrayEntryOk at hba
  cases hl : cert.words.lookup .w8 with
  | none => simp [hl] at hba
  | some w =>
    obtain ⟨dU8, dB, dF⟩ := w
    cases hDBa : cert.datas[dBa]? with
    | none => simp [hl, hDBa] at hba
    | some DBa =>
      cases hDArr : cert.datas[dArr]? with
      | none => simp [hl, hDBa, hDArr] at hba
      | some DArr =>
        cases hDList : cert.datas[dList]? with
        | none => simp [hl, hDBa, hDArr, hDList] at hba
        | some DList =>
          simp only [hl, hDBa, hDArr, hDList, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq] at hba
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hctL, hpL⟩, hlsL⟩, hctA⟩, hpA⟩, hlsA⟩, hctB⟩, hpB⟩, hlsB⟩, -⟩, -⟩, -⟩ := hba
          obtain ⟨vl, hvl, hvL⟩ := srcByteList?_valOkT hc hl hDList hctL hpL hlsL pList bs
          refine ⟨.con ids.baMk [] [] [.con ids.arrMk [0] [pArr] [vl]],
            by simp [Recheck.srcByteArray?, hvl], ?_⟩
          have hvA : ValOkT p cert.sig (.con ids.arrMk [0] [pArr] [vl]) (.data dArr) :=
            .data (j := 0) hDArr (by simp [hctA]) (by simp [hpA]) (.cons hvL .nil) hlsA.symm
          exact .data (j := 0) hDBa (by simp [hctB]) (by simp [hpB]) (.cons hvA .nil) hlsB.symm

/-- **Soundness of `byteArrayEntryOkT`**: every canonical byte-array value
`Recheck.srcByteArray? p ids pArr pList bs` exists and satisfies `ValOkT p cert.sig vBa (.data dBa)`
(whether `cert` was arrayified by `produceAllT` or not). -/
theorem byteArrayEntryOkT_sound {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {dBa : Nat} (hc : certOkT p cert = true)
    (hba : byteArrayEntryOkT p cert ids dBa = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ∃ vBa, Recheck.srcByteArray? p ids pArr pList bs = some vBa ∧
      ValOkT p cert.sig vBa (.data dBa) := by
  unfold byteArrayEntryOkT at hba
  simp only [Bool.or_eq_true] at hba
  rcases hba with harr | hdata
  · exact byteArrayEntryOkArrT_sound hc harr pArr pList bs
  · cases hDBa : cert.datas[dBa]? with
    | none => simp [hDBa] at hdata
    | some DBa =>
      simp only [hDBa] at hdata
      cases hctB : DBa.ctors with
      | nil => simp [hctB] at hdata
      | cons c1 rest1 =>
        cases rest1 with
        | cons _ _ => simp [hctB] at hdata
        | nil =>
          obtain ⟨cBa, flB⟩ := c1
          simp only [hctB] at hdata
          cases flB with
          | nil => simp at hdata
          | cons s1 restS1 =>
            cases restS1 with
            | cons _ _ => simp at hdata
            | nil =>
              cases s1 with
              | data dArr =>
                simp only at hdata
                split at hdata
                · cases hDArr : cert.datas[dArr]? with
                  | none => simp [hDArr] at hdata
                  | some DArr =>
                    simp only [hDArr] at hdata
                    cases hctA : DArr.ctors with
                    | nil => simp [hctA] at hdata
                    | cons c2 rest2 =>
                      cases rest2 with
                      | cons _ _ => simp [hctA] at hdata
                      | nil =>
                        obtain ⟨cArr, flA⟩ := c2
                        simp only [hctA] at hdata
                        cases flA with
                        | nil => simp at hdata
                        | cons s2 restS2 =>
                          cases restS2 with
                          | cons _ _ => simp at hdata
                          | nil =>
                            cases s2 with
                            | data dList =>
                              simp only at hdata
                              split at hdata
                              · exact byteArrayEntryOk_soundT hc hdata pArr pList bs
                              · cases hdata
                            | _ => simp at hdata
                · cases hdata
              | _ => simp at hdata

/-- **Shaped execution for a `ByteArray → ρ` root under `certOkT`**: on every canonical byte
array value, `Src.run` times out, traps, or returns a value of shape `ρ` (never stuck). -/
theorem byteRun_okT_of_certT {p : Program} {cert : Cert} {ids : Exe.ByteArrayIds}
    {root : CId} {dBa : Nat} {ρ : Shape}
    (hc : certOkT p cert = true)
    (hbr : byteRootShapeOkT p cert ids root dBa ρ = true)
    (pArr pList : Slot) (bs : List UInt8) {vBa : Value}
    (hv : Recheck.srcByteArray? p ids pArr pList bs = some vBa) (k : Nat) :
    ResOkT p cert.sig ρ (Src.run p k root [vBa]) := by
  unfold byteRootShapeOkT at hbr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbr
  obtain ⟨hba, hinst⟩ := hbr
  obtain ⟨vBa', hv', hok⟩ := byteArrayEntryOkT_sound hc hba pArr pList bs
  rw [hv, Option.some.injEq] at hv'
  subst hv'
  exact run_okT_vals (sigOkT_of_certT hc) [vBa] [.data dBa] (.cons hok .nil) hinst k

/-- Generic `¬ ByteSourceStuck` discharge for a shaped `ByteArray → ρ` root under `certOkT`
whose view accepts every value of shape `ρ`. -/
theorem byteNotStuck_of_certT {src : Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    {cert : Cert} {ids : Exe.ByteArrayIds} {addr : Ixon.Address} {root : CId} {dBa : Nat} {ρ : Shape}
    (hc : certOkT src cert = true)
    (hroot0 : src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOkT src cert ids root dBa ρ = true)
    (hview : ∀ v, ValOkT src cert.sig v ρ → view 0 (Exe.Bytes.srcObsOf src checked v) ≠ none)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteSourceStuck src checked view ids pArr pList bs := by
  rintro ⟨root', vBa, k, hsrc0, hvBa, hst⟩
  rw [hroot0, Option.map_some, Option.some.injEq] at hsrc0
  subst hsrc0
  rcases byteRun_okT_of_certT hc hbr pArr pList bs hvBa k with hto | htr | ⟨v, hr, hvv⟩
  · rw [hto] at hst; simp [Result.bind] at hst
  · rw [htr] at hst; simp [Result.bind] at hst
  · rw [hr, Result.bind_ok] at hst
    have hne := hview v hvv
    unfold Sem.viewResult at hst
    cases hv0 : view 0 (Exe.Bytes.srcObsOf src checked v) with
    | none => exact hne hv0
    | some o => rw [hv0] at hst; cases hst

/-- **`¬ ByteSourceStuck` for a `ByteArray → Nat` root under `certOkT`.** -/
theorem byteNotStuck_of_certT_nat {f : Recheck.Front} {cert : Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root : CId} {dBa : Nat}
    (hc : certOkT f.src cert = true)
    (hroot0 : f.src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOkT f.src cert ids root dBa .nat = true)
    (hty : f.tys 0 = none ∨ f.tys 0 = some ({}, .nat))
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteSourceStuck f.src f.checked f.view ids pArr pList bs :=
  byteNotStuck_of_certT hc hroot0 hbr
    (fun v hv => view_nat_okT (f := f) (r := 0) hty v hv) pArr pList bs

/-- **`¬ ByteSourceStuck` for a `ByteArray → Enum B` root under `certOkT`.** -/
theorem byteNotStuck_of_certT_enum {f : Recheck.Front} {cert : Cert} {ids : Exe.ByteArrayIds}
    {addr : Ixon.Address} {root B : CId} {cs : List CId} {dBa : Nat}
    (hc : certOkT f.src cert = true)
    (hroot0 : f.src.roots[0]? = some (addr, root))
    (hbr : byteRootShapeOkT f.src cert ids root dBa (.enum B) = true)
    (hB : lookupEnum cert.enums B = some cs)
    (hcs : ∀ c', c' ∈ cs → (Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0 ∧
      f.view 0 (Exe.Bytes.srcObsOf f.src f.checked (.con c' [] [] [])) ≠ none)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteSourceStuck f.src f.checked f.view ids pArr pList bs :=
  byteNotStuck_of_certT hc hroot0 hbr
    (fun v hv => view_enum_okT (src := f.src) (ch := f.checked) (view := f.view) (r := 0)
      (sig := cert.sig) hB hcs v hv) pArr pList bs

/-- **`¬ ByteSourceStuck` directly from `certOkT` and `byteRootOkT`** (for `CertShaped`). -/
theorem byteNotStuck_of_byteRootOkT {f : Recheck.Front} {sc : Cert} {ids : Exe.ByteArrayIds}
    (hc : certOkT f.src sc = true) (hbr : byteRootOkT f sc ids = true)
    (pArr pList : Slot) (bs : List UInt8) :
    ¬ Exe.Bytes.ByteSourceStuck f.src f.checked f.view ids pArr pList bs := by
  unfold byteRootOkT at hbr
  simp only [Bool.or_eq_true] at hbr
  rcases hbr with hnat | henum
  · unfold byteNatRootOkT at hnat
    cases hroot0 : f.src.roots[0]? with
    | none => simp [hroot0] at hnat
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      simp only [hroot0, Bool.and_eq_true, decide_eq_true_eq] at hnat
      obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hnat.1
      exact byteNotStuck_of_certT_nat hc hroot0 (findByteRootShapeT?_some hdBa)
        (.inr (tys_nat_of_resultTy hroot0 hnat.2)) pArr pList bs
  · unfold byteEnumRootOkT at henum
    cases hroot0 : f.src.roots[0]? with
    | none => simp [hroot0] at henum
    | some ar =>
      obtain ⟨addr, root⟩ := ar
      simp only [hroot0] at henum
      obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 henum
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hB, hfind⟩, hall⟩ := he
      obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hfind
      refine byteNotStuck_of_certT_enum hc hroot0 (findByteRootShapeT?_some hdBa) hB ?_ pArr pList bs
      intro c' hc'
      have hc2 := List.all_eq_true.1 hall c' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine ⟨hc2.1, ?_⟩
      intro hnone
      have h2 := hc2.2
      change f.view 0 (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
          Lang.Val CheckedProgram)) = none at hnone
      rw [hnone] at h2
      exact Bool.noConfusion h2

end IxCC.SrcShape
