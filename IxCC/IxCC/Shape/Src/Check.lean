import IxCC.Shape.Src.Judgment
import IxCC.Src.Proof.NatMap

/-!
# The shape decision (`IxCC.Shape.Src.Check`; was `IxCCCorrect.Shape2Check`, which re-exports it)

`IxCCCorrect.Shape2`'s judgments, decided from an untrusted certificate
(`Cert`): the instances `(constant, levels, shape)` the program uses, the
constructor list of each enumeration, and the table of data entries. Beyond
`IxCCCorrect.Shape1Check`: `projRes` in `synth` (E6), `dataCtorOk` (a constructor of a
data entry), `casesOk` with the inductive's parameters, and `ctorsOk`/`structOk` on
each entry of the table.

* `synth`: the shapes a term can have in a context, as a list (a constant may have
  several instances); a λ needs the expected shape. `synth_sound`: each is a
  derivation.
* `entryOk`: one instance resolves in the program as its shape says, by kind of
  constant (primitive, equation hint, `csimp`, `case` entry, definition, constructor,
  recursor). `entryOk_sound`: `ConstOk`.
* `certOk`: every instance and every enumeration. `sigOk_of_cert`: `SigOk`.
* `neverWrong_of_cert_nat`, `neverWrong_of_cert_enum`: `NeverWrong` from the
  decision, at a root that returns a `Nat` or a value of an enumeration.

The checks read a shape apart with total, unproved helpers (`argAt`, `resAfter`,
`unarrowD`) and then compare the shape with the one the rule builds (`decide`), so
soundness rests on the comparison only.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Sem (Result Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Progress
open IxCC.Shape (Shape arrows)

/-- The certificate (the vocabulary's `SrcCert`): the instances, each enumeration's
constructors in index order, the data entries, the `let` shapes, the word entries. -/
abbrev Cert := IxCC.Shape.SrcCert

/-- The constructors a certificate lists for an enumeration: its first entry's. -/
def lookupEnum : List (CId × List CId) → CId → Option (List CId)
  | [], _ => none
  | (I', cs) :: l, I => if I = I' then some cs else lookupEnum l I

theorem mem_of_lookupEnum : ∀ (l : List (CId × List CId)) (I : CId) (cs : List CId),
    lookupEnum l I = some cs → (I, cs) ∈ l
  | [], I, cs, h => by simp [lookupEnum] at h
  | (I', cs') :: l, I, cs, h => by
    simp only [lookupEnum] at h
    split at h
    · rename_i hI
      simp only [Option.some.injEq] at h
      subst hI
      subst h
      exact List.mem_cons.2 (.inl rfl)
    · exact List.mem_cons.2 (.inr (mem_of_lookupEnum l I cs h))

/-- The entry of the first array list for structure `s` at element shape `e`. -/
def arrListOf (arrs : List (CId × Shape × Nat)) (s : CId) (e : Shape) : Option Nat :=
  (arrs.find? fun a => a.1 == s && decide (a.2.1 = e)).map (·.2.2)

theorem mem_of_arrListOf {arrs : List (CId × Shape × Nat)} {s : CId} {e : Shape} {d : Nat}
    (h : arrListOf arrs s e = some d) : (s, e, d) ∈ arrs := by
  unfold arrListOf at h
  cases hf : arrs.find? (fun a => a.1 == s && decide (a.2.1 = e)) with
  | none => simp [hf] at h
  | some a =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨s', e', d'⟩ := a
    obtain ⟨rfl, rfl⟩ := hp
    subst h
    exact List.mem_of_find?_eq_some hf

/-- The signature a certificate states. -/
def Cert.sig (cert : Cert) : Sig where
  inst c ls σ := (c, ls, σ) ∈ cert.insts
  enums := lookupEnum cert.enums
  datas d := cert.datas[d]?
  words w := (cert.words.lookup w).map (·.1)
  str := cert.str
  arrList := arrListOf cert.arrLists

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      have ha : a = a' := by simpa using heq
      subst ha
      exact List.mem_cons.2 (.inl rfl)
    · exact List.mem_cons.2 (.inr (mem_of_lookup l a b h))

/-- **A width's tower entries** `(w, d, dB, dF)`: `UIntN.ofBitVec` the one constructor of
entry `d`, with no parameter and a field of entry `dB`; `BitVec.ofFin` that of `dB`, one
parameter, a field of `dF`; `Fin.mk` that of `dF`, one parameter, fields `nat` and `irr`;
none at universe levels. Then the tower F6w builds is a value of `d` (`wordEntryOk_sound`). -/
def wordEntryOk (p : Program) (cert : Cert) (e : Width × Nat × Nat × Nat) : Bool :=
  match p.wordCtor? e.1, p.known.bitVecOfFin, p.known.finMk, cert.datas[e.2.1]?,
      cert.datas[e.2.2.1]?, cert.datas[e.2.2.2]? with
  | some c, some bv, some fin, some D, some DB, some DF =>
    decide (D.ctors = [(c, [.data e.2.2.1])]) && decide (D.params.length = 0) &&
      decide (D.ls = []) && decide (DB.ctors = [(bv, [.data e.2.2.2])]) &&
      decide (DB.params.length = 1) && decide (DB.ls = []) &&
      decide (DF.ctors = [(fin, [.natLt e.1.size, .irr])]) && decide (DF.params.length = 1) &&
      decide (DF.ls = [])
  | _, _, _, _, _, _ => false

theorem wordEntryOk_sound {p : Program} {cert : Cert} {w : Width} {d dB dF : Nat}
    (h : wordEntryOk p cert (w, d, dB, dF) = true) (n : Nat) (hn : n < w.size) :
    ∃ v, p.mkWord? w n = some v ∧ p.asWord? w v = some n ∧ ValOk p cert.sig v (.data d) := by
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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hct, hp⟩, hl⟩, hbt⟩, hpb⟩, hlb⟩, hft⟩, hpf⟩, hlf⟩ := h
  refine ⟨.con c [] [] [.con bv [] [.val (.lit w.bits)]
    [.con fin [] [.val (.lit w.size)] [.lit n, .irr none [] []]]], ?_, ?_, ?_⟩
  · simp [Program.mkWord?, hc, hb, hf]
  · simp [Program.asWord?, hc, hb, hf, hn]
  · have hF : ValOk p cert.sig (.con fin [] [.val (.lit w.size)] [.lit n, .irr none [] []])
        (.data dF) :=
      .data (j := 0) hDF (by simp [hft]) (by simp [hpf]) (.cons (.natLt hn) (.cons .irr .nil)) hlf.symm
    have hB : ValOk p cert.sig (.con bv [] [.val (.lit w.bits)]
        [.con fin [] [.val (.lit w.size)] [.lit n, .irr none [] []]]) (.data dB) :=
      .data (j := 0) hDB (by simp [hbt]) (by simp [hpb]) (.cons hF .nil) hlb.symm
    exact .data (j := 0) hD (by simp [hct]) (by simp [hp]) (.cons hB .nil) hl.symm


theorem getElem?_singleton_some {α : Type} {x y : α} {j : Nat} (h : [x][j]? = some y) :
    j = 0 ∧ x = y := by
  cases j with
  | zero => simpa using h
  | succ j => simp at h

/-- One value of an entry with a single constructor of the listed fields. -/
theorem valOk_single {p : Program} {cert : Cert} {d : Nat} {D : DataDecl} {c : CId}
    {fl : List Shape} {v : Value} (hD : cert.datas[d]? = some D) (hct : D.ctors = [(c, fl)])
    (hv : ValOk p cert.sig v (.data d)) :
    ∃ ls ps fs, p.ctorForm v = .con c ls ps fs ∧ ps.length = D.params.length ∧
      ValsOk p cert.sig fs fl := by
  obtain ⟨c1, ls1, ps1, fs1, D1, j1, fl1, hcf, hD1, hc1, hps1, hfs1⟩ := hv.data_inv
  have e1 : some D1 = some D := hD1.symm.trans hD
  cases e1
  rw [hct] at hc1
  obtain ⟨-, he⟩ := getElem?_singleton_some hc1
  cases he
  exact ⟨_, _, _, hcf, hps1, hfs1⟩

/-- **Every value of a width's entry is a word of the width**: the chain of entries checked by
`wordEntryOk` ends in a `Fin` field below the size. -/
theorem wordEntryOk_range {p : Program} {cert : Cert} {w : Width} {d dB dF : Nat}
    (h : wordEntryOk p cert (w, d, dB, dF) = true) (v : Value)
    (hv : ValOk p cert.sig v (.data d)) : ∃ n, p.asWord? w v = some n := by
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
  obtain ⟨ls1, ps1, fs1, hcf1, hps1, hfs1⟩ := valOk_single hD hct hv
  obtain ⟨u, rfl, hu⟩ := hfs1.one_inv
  obtain rfl := con_of_ctorForm hcf1 (by simp)
  obtain ⟨ls2, ps2, fs2, hcf2, hps2, hfs2⟩ := valOk_single hDB hbt hu
  obtain ⟨x, rfl, hx⟩ := hfs2.one_inv
  obtain rfl := con_of_ctorForm hcf2 (by simp)
  obtain ⟨ls3, ps3, fs3, hcf3, hps3, hfs3⟩ := valOk_single hDF hft hx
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

/-! ## The `String` entry (E9) -/

/-- The entries a `String` entry's chain names, read off the certificate (unproved; the check
compares them): its byte array's entry and, where that is a data entry, the `Array`'s and the
`List`'s. -/
def strIdx (cert : Cert) (d : Nat) : Nat × Nat × Nat :=
  let dB := match cert.datas[d]? with
    | some D => match D.ctors with
      | [(_, .data dB :: _)] => dB
      | _ => 0
    | none => 0
  let dA := match cert.datas[dB]? with
    | some B => match B.ctors with
      | [(_, [.data dA])] => dA
      | _ => 0
    | none => 0
  let dL := match cert.datas[dA]? with
    | some A => match A.ctors with
      | [(_, [.data dL])] => dL
      | _ => 0
    | none => 0
  (dB, dA, dL)

/-- **A `String` entry over a `List` of bytes** `(d, dB, dA, dL)`: the pinned
`String.ofByteArray` the one constructor of entry `d`, with no parameter and fields of entry `dB`
and `irr`; `ByteArray.mk` that of `dB`, no parameter, a field of `dA`; `Array.mk` that of `dA`
at universe `0`, one parameter, a field of `dL`; `dL` the `List` of `UInt8` words at universe
`0`; the pins E9 reads present and the width of `UInt8` with entries. Then a string literal's
constructor form is a value of `d` (`strEntryAt_sound`). -/
def strEntryAt (p : Program) (cert : Cert) (d dB dA dL : Nat) : Bool :=
  match p.known.stringOfByteArray, p.known.byteArrayMk, p.known.uint8, p.known.arrayMk,
      p.known.listNil, p.known.listCons, cert.datas[d]?, cert.datas[dB]?, cert.datas[dA]?,
      cert.datas[dL]? with
  | some cs, some cb, some _, some am, some nil, some cons, some D, some B, some A, some L =>
    decide (D.ctors = [(cs, [.data dB, .irr])]) && decide (D.params.length = 0) &&
      decide (D.ls = []) && decide (B.ctors = [(cb, [.data dA])]) &&
      decide (B.params.length = 0) && decide (B.ls = []) &&
      decide (A.ctors = [(am, [.data dL])]) && decide (A.params.length = 1) &&
      decide (A.ls = [0]) && decide (L.ctors = [(nil, []), (cons, [.word .w8, .data dL])]) &&
      decide (L.params.length = 1) && decide (L.ls = [0]) && (cert.words.lookup .w8).isSome
  | _, _, _, _, _, _, _, _, _, _ => false

/-- **The certificate's `String` entry**, where it names one, is a `String` entry over a `List`
of bytes. -/
def strEntryOk (p : Program) (cert : Cert) : Bool :=
  match cert.str with
  | some d => strEntryAt p cert d (strIdx cert d).1 (strIdx cert d).2.1 (strIdx cert d).2.2
  | none => true

/-- The towers of the bytes, each a value of a property every tower below `256` has. -/
theorem mapM_mkWord {p : Program} {P : Value → Prop}
    (hw : ∀ n, n < 256 → ∃ v, p.mkWord? .w8 n = some v ∧ P v) :
    ∀ l : List UInt8, ∃ xs, l.mapM (fun b => p.mkWord? .w8 b.toNat) = some xs ∧ ∀ x ∈ xs, P x
  | [] => ⟨[], rfl, by simp⟩
  | b :: l => by
    obtain ⟨v, hv, hP⟩ := hw b.toNat b.toNat_lt
    obtain ⟨xs, hxs, hall⟩ := mapM_mkWord hw l
    refine ⟨v :: xs, ?_, ?_⟩
    · simp [List.mapM_cons, hv, hxs]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hP
      · exact hall x hx

/-- A `List` entry of bytes `dL` (at universe `0`, one parameter, the pinned `List.nil` and
`List.cons`) holds the spine `mkList?` builds of words. -/
theorem mkList_bytes {p : Program} {cert : Cert} {dL : Nat} {L : DataDecl} {nil cons : CId}
    (hn : p.known.listNil = some nil) (hc : p.known.listCons = some cons)
    (hL : cert.datas[dL]? = some L) (hct : L.ctors = [(nil, []), (cons, [.word .w8, .data dL])])
    (hpl : L.params.length = 1) (hls : L.ls = [0]) (sα : Slot) :
    ∀ xs : List Value, (∀ x ∈ xs, ValOk p cert.sig x (.word .w8)) →
      ∃ l, p.mkList? sα xs = some l ∧ ValOk p cert.sig l (.data dL)
  | [], _ =>
    ⟨.con nil [0] [sα] [], by simp [Program.mkList?, hn],
      .data (j := 0) hL (by simp [hct]) (by simp [hpl]) .nil hls.symm⟩
  | x :: xs, hall => by
    obtain ⟨l, hl, hlv⟩ := mkList_bytes hn hc hL hct hpl hls sα xs
      (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    exact ⟨.con cons [0] [sα] [x, l], by simp [Program.mkList?, hc, hl],
      .data (j := 1) hL (by simp [hct]) (by simp [hpl])
        (.cons (hall x List.mem_cons_self) (.cons hlv .nil)) hls.symm⟩

/-- The towers of a width with entries are words of the width. -/
theorem words_w8 {p : Program} {cert : Cert}
    (hw : cert.words.all (wordEntryOk p cert) = true) {e : Nat × Nat × Nat}
    (he : cert.words.lookup .w8 = some e) :
    ∀ n, n < 256 → ∃ v, p.mkWord? .w8 n = some v ∧ ValOk p cert.sig v (.word .w8) := by
  intro n hn
  obtain ⟨d, dB, dF⟩ := e
  obtain ⟨v, hv, ha, hvd⟩ :=
    wordEntryOk_sound (List.all_eq_true.1 hw _ (mem_of_lookup _ _ _ he)) n hn
  have hsw : cert.sig.words .w8 = some d := by simp [Cert.sig, he]
  exact ⟨v, hv, .word ha hsw hvd⟩

/-- **A string literal's constructor form is a value of a `String` entry** that
`strEntryAt` accepts. -/
theorem strEntryAt_sound {p : Program} {cert : Cert} {d dB dA dL : Nat}
    (hw : cert.words.all (wordEntryOk p cert) = true)
    (h : strEntryAt p cert d dB dA dL = true) (s : String) :
    ∃ e, p.strExpand? s = some e ∧ ValOk p cert.sig e (.data d) := by
  unfold strEntryAt at h
  cases hcs : p.known.stringOfByteArray with
  | none => simp [hcs] at h
  | some cs =>
  cases hcb : p.known.byteArrayMk with
  | none => simp [hcs, hcb] at h
  | some cb =>
  cases hu : p.known.uint8 with
  | none => simp [hcs, hcb, hu] at h
  | some u8 =>
  cases ham : p.known.arrayMk with
  | none => simp [hcs, hcb, hu, ham] at h
  | some am =>
  cases hn : p.known.listNil with
  | none => simp [hcs, hcb, hu, ham, hn] at h
  | some nil =>
  cases hc : p.known.listCons with
  | none => simp [hcs, hcb, hu, ham, hn, hc] at h
  | some cons =>
  cases hD : cert.datas[d]? with
  | none => simp [hcs, hcb, hu, ham, hn, hc, hD] at h
  | some D =>
  cases hB : cert.datas[dB]? with
  | none => simp [hcs, hcb, hu, ham, hn, hc, hD, hB] at h
  | some B =>
  cases hA : cert.datas[dA]? with
  | none => simp [hcs, hcb, hu, ham, hn, hc, hD, hB, hA] at h
  | some A =>
  cases hL : cert.datas[dL]? with
  | none => simp [hcs, hcb, hu, ham, hn, hc, hD, hB, hA, hL] at h
  | some L =>
  simp only [hcs, hcb, hu, ham, hn, hc, hD, hB, hA, hL, Bool.and_eq_true, decide_eq_true_eq,
    Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDc, hDp⟩, hDl⟩, hBc⟩, hBp⟩, hBl⟩, hAc⟩, hAp⟩, hAl⟩, hLc⟩, hLp⟩, hLl⟩,
    e8, he8⟩ := h
  let sα : Slot := .val (.irr (some (.const u8 [])) [] [])
  obtain ⟨xs, hxs, hall⟩ := mapM_mkWord (words_w8 hw he8) s.toUTF8.toList
  obtain ⟨l, hl, hlv⟩ := mkList_bytes hn hc hL hLc hLp hLl sα xs hall
  have hAv : ValOk p cert.sig (.con am [0] [sα] [l]) (.data dA) :=
    .data (j := 0) hA (by simp [hAc]) (by simp [hAp]) (.cons hlv .nil) hAl.symm
  have hBv : ValOk p cert.sig (.con cb [] [] [.con am [0] [sα] [l]]) (.data dB) :=
    .data (j := 0) hB (by simp [hBc]) (by simp [hBp]) (.cons hAv .nil) hBl.symm
  refine ⟨.con cs [] [] [.con cb [] [] [.con am [0] [sα] [l]], .irr none [] []], ?_, ?_⟩
  · simp only [Program.strExpand?, Program.strBytes?, hcs, hcb, hu, hxs]
    simp [Program.mkArray?, ham, hl, sα]
  · exact .data (j := 0) hD (by simp [hDc]) (by simp [hDp]) (.cons hBv (.cons .irr .nil))
      hDl.symm

theorem strEntryOk_sound {p : Program} {cert : Cert}
    (hw : cert.words.all (wordEntryOk p cert) = true) (h : strEntryOk p cert = true) :
    ∀ d, cert.sig.str = some d → ∀ s,
      ∃ e, p.strExpand? s = some e ∧ ValOk p cert.sig e (.data d) := by
  intro d hd s
  have hd' : cert.str = some d := hd
  unfold strEntryOk at h
  rw [hd'] at h
  exact strEntryAt_sound hw h s

/-- F6w at a word operation: the instance is its operand and result shapes, and a word
result's width has entries. -/
def wordOk (cert : Cert) (w : Width) (op : WordOp) (σ : Shape) : Bool :=
  match wordArgs w op with
  | some (σs, τ) => decide (σ = arrows σs τ) && wordResOk cert.sig τ
  | none => false

/-- The shapes the certificate lists for a constant at given levels. -/
def instsOf : List (CId × Levels × Shape) → CId → Levels → List Shape
  | [], _, _ => []
  | (c', ls', σ) :: l, c, ls =>
    if c' = c ∧ ls' = ls then σ :: instsOf l c ls else instsOf l c ls

theorem mem_instsOf : ∀ (l : List (CId × Levels × Shape)) (c : CId) (ls : Levels) (σ : Shape),
    σ ∈ instsOf l c ls → (c, ls, σ) ∈ l
  | [], _, _, _, h => by simp [instsOf] at h
  | (c', ls', σ') :: l, c, ls, σ, h => by
    simp only [instsOf] at h
    split at h
    · rename_i hcond
      obtain ⟨h1, h2⟩ := hcond
      subst h1
      subst h2
      rcases List.mem_cons.1 h with h' | h'
      · subst h'
        exact List.mem_cons.2 (.inl rfl)
      · exact List.mem_cons.2 (.inr (mem_instsOf l _ _ σ h'))
    · exact List.mem_cons.2 (.inr (mem_instsOf l c ls σ h))

/-! ## Shape synthesis -/

/-- What an application returns, per shape of the function: at an irrelevant argument
the domain must be `irr`; at a relevant one the argument must check against it. -/
def appRes (irrArg : Bool) (argOk : Shape → Bool) : Shape → List Shape
  | .fn σ τ => if irrArg then (if σ = .irr then [τ] else []) else (if argOk σ then [τ] else [])
  | _ => []

theorem mem_appRes {irrArg : Bool} {argOk : Shape → Bool} {s τ : Shape}
    (h : τ ∈ appRes irrArg argOk s) :
    ∃ σ, s = .fn σ τ ∧ ((irrArg = true ∧ σ = .irr) ∨ (irrArg = false ∧ argOk σ = true)) := by
  cases s with
  | fn σ τ' =>
    cases irrArg with
    | true =>
      by_cases hσ : σ = .irr
      · simp [appRes, hσ] at h
        exact ⟨σ, by rw [h], .inl ⟨rfl, hσ⟩⟩
      · simp [appRes, hσ] at h
    | false =>
      by_cases ha : argOk σ = true
      · simp [appRes, ha] at h
        exact ⟨σ, by rw [h], .inr ⟨rfl, ha⟩⟩
      · simp [appRes, ha] at h
  | nat => simp [appRes] at h
  | enum _ => simp [appRes] at h
  | data _ => simp [appRes] at h
  | irr => simp [appRes] at h
  | inter _ _ => simp [appRes] at h
  | any => simp [appRes] at h
  | word _ => simp [appRes] at h
  | natLt _ => simp [appRes] at h
  | arr _ _ => simp [appRes] at h

/-- What a projection returns, per shape of its subject: field `i` of a structure's
entry of the projected inductive. -/
def projRes (datas : List DataDecl) (s : CId) (i : Nat) : Shape → List Shape
  | .data d =>
    match datas[d]? with
    | some D =>
      if D.struct = true ∧ D.ind = s then
        match D.ctors with
        | [e] => (e.2[i]?).toList
        | _ => []
      else []
    | none => []
  | _ => []

theorem mem_projRes {datas : List DataDecl} {s : CId} {i : Nat} {σ τ : Shape}
    (h : τ ∈ projRes datas s i σ) :
    ∃ (d : Nat) (D : DataDecl) (c : CId) (fl : List Shape), σ = .data d ∧ datas[d]? = some D ∧
      D.struct = true ∧ D.ind = s ∧ D.ctors = [(c, fl)] ∧ fl[i]? = some τ := by
  cases σ with
  | data d =>
    simp only [projRes] at h
    cases hD : datas[d]? with
    | none => simp [hD] at h
    | some D =>
      simp only [hD] at h
      split at h
      · rename_i hc
        cases hct : D.ctors with
        | nil => simp [hct] at h
        | cons e rest =>
          cases rest with
          | cons _ _ => simp [hct] at h
          | nil =>
            obtain ⟨c, fl⟩ := e
            simp [hct] at h
            exact ⟨d, D, c, fl, rfl, by first | exact hD | rfl, hc.1, hc.2, by first | exact hct | rfl, h⟩
      · simp at h
  | nat => simp [projRes] at h
  | enum _ => simp [projRes] at h
  | irr => simp [projRes] at h
  | fn _ _ => simp [projRes] at h
  | inter _ _ => simp [projRes] at h
  | any => simp [projRes] at h
  | word _ => simp [projRes] at h
  | natLt _ => simp [projRes] at h
  | arr _ _ => simp [projRes] at h

/-- What is known of the shape of a term being synthesized: nothing, all of it, or
(for a λ or multi-argument λ beta-redex in function position) its domain and the
expectation for its body. -/
inductive Exp where
  | none
  | full (σ : Shape)
  | dom (σ : Shape) (rest : Exp)
  /-- the term is the function of an application spine with `n + 1` arguments still to
  come, whose result is expected to be `ρ` (read only to prune a head's candidates) -/
  | after (n : Nat) (ρ : Shape)

/-- A shape and, at an intersection, its parts. -/
def parts : Shape → List Shape
  | .inter a b => .inter a b :: (parts a ++ parts b)
  | .natLt b => [.natLt b, .nat]
  | σ => [σ]

theorem hasShape_parts {sig : Sig} {ls : Levels} {Γ : List Shape} {e : Term} :
    ∀ (σ τ : Shape), τ ∈ parts σ → HasShape sig ls Γ e σ → HasShape sig ls Γ e τ
  | .inter a b, τ, h, he => by
    simp only [parts, List.mem_cons, List.mem_append] at h
    rcases h with h | h | h
    · subst h
      exact he
    · exact hasShape_parts a τ h (.interL he)
    · exact hasShape_parts b τ h (.interR he)
  | .nat, τ, h, he => by simp [parts] at h; subst h; exact he
  | .enum _, τ, h, he => by simp [parts] at h; subst h; exact he
  | .data _, τ, h, he => by simp [parts] at h; subst h; exact he
  | .irr, τ, h, he => by simp [parts] at h; subst h; exact he
  | .fn _ _, τ, h, he => by simp [parts] at h; subst h; exact he
  | .any, τ, h, he => by simp [parts] at h; subst h; exact he
  | .word _, τ, h, he => by simp [parts] at h; subst h; exact he
  | .natLt _, τ, h, he => by
    simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · subst h
      exact he
    · subst h
      exact .natLtNat he
  | .arr _ _, τ, h, he => by simp [parts] at h; subst h; exact he

/-- Is the term a λ? -/
def isLam : Term → Bool
  | .lam _ _ _ => true
  | _ => false

/-- Is the term a λ or a multi-argument application spine headed by a λ (a beta-redex)? -/
def isBetaLam : Term → Bool
  | .lam _ _ _ => true
  | .app f _ _ _ => isBetaLam f
  | _ => false

theorem isLam_eq {t : Term} (h : isLam t = true) : ∃ b d body, t = .lam b d body := by
  cases t with
  | lam b d body => exact ⟨b, d, body, rfl⟩
  | _ => simp [isLam] at h

/-- **Checking a term against a shape**, from its synthesis `f`: at an intersection,
against both parts; at `any`, a λ (nothing to check) or a term with some shape;
otherwise the shape is among those synthesized when it is expected. -/
def chkWith (f : Exp → List Shape) (lam : Bool) : Shape → Bool
  | .inter a b => chkWith f lam a && chkWith f lam b
  | .any => lam || !(f .none).isEmpty
  | .nat => decide (Shape.nat ∈ f (.full .nat))
  | .enum I => decide (Shape.enum I ∈ f (.full (.enum I)))
  | .data d => decide (Shape.data d ∈ f (.full (.data d)))
  | .irr => decide (Shape.irr ∈ f (.full .irr))
  | .fn σ τ => decide (Shape.fn σ τ ∈ f (.full (.fn σ τ)))
  | .word w => decide (Shape.word w ∈ f (.full (.word w)))
  | .natLt b => (f (.full (.natLt b))).any fun σ =>
      match σ with
      | .natLt a => decide (a ≤ b)
      | _ => false
  | .arr e n => decide (Shape.arr e n ∈ f (.full (.arr e n)))

theorem chkWith_sound {sig : Sig} {ls : Levels} {Γ : List Shape} {t : Term}
    (f : Exp → List Shape) (hf : ∀ e σ, σ ∈ f e → HasShape sig ls Γ t σ) (lam : Bool)
    (hl : lam = true → ∃ b d body, t = .lam b d body) :
    ∀ σ, chkWith f lam σ = true → HasShape sig ls Γ t σ
  | .inter a b, h => by
    simp only [chkWith, Bool.and_eq_true] at h
    exact .inter (chkWith_sound f hf lam hl a h.1) (chkWith_sound f hf lam hl b h.2)
  | .any, h => by
    simp only [chkWith, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨b, d, body, rfl⟩ := hl h
      exact .lamAny
    · cases hfn : f .none with
      | nil => simp [hfn] at h
      | cons σ rest => exact .toAny (hf .none σ (by rw [hfn]; exact List.mem_cons_self))
  | .nat, h => hf _ _ (of_decide_eq_true h)
  | .enum _, h => hf _ _ (of_decide_eq_true h)
  | .data _, h => hf _ _ (of_decide_eq_true h)
  | .irr, h => hf _ _ (of_decide_eq_true h)
  | .fn _ _, h => hf _ _ (of_decide_eq_true h)
  | .word _, h => hf _ _ (of_decide_eq_true h)
  | .natLt b, h => by
    simp only [chkWith, List.any_eq_true] at h
    obtain ⟨σ, hσ, hle⟩ := h
    cases σ with
    | natLt a => exact .natLtLe (hf _ _ hσ) (of_decide_eq_true hle)
    | _ => simp at hle
  | .arr _ _, h => hf _ _ (of_decide_eq_true h)

/-- Remove duplicates from a list of shapes, preserving membership subset. -/
def dedupShapes : List Shape → List Shape
  | [] => []
  | a :: as =>
    let r := dedupShapes as
    if r.contains a then r else a :: r

theorem mem_of_mem_dedupShapes : ∀ {l : List Shape} {x : Shape}, x ∈ dedupShapes l → x ∈ l
  | [], _, h => by cases h
  | a :: as, x, h => by
    simp only [dedupShapes] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupShapes h)
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupShapes h)

/-- Whether a term contains a `let`-bound lambda (`let jp := fun ...`). When the value `v` of
an outer `let x := v; body` itself contains nested `let`-bound lambdas (e.g., Lean's `do`/`match`
join-point chains), checking `body` before `v` filters `lets` to the unique shape `body` uses,
avoiding `|lets|^depth` exponential blowup. -/
def hasLetLam : Term → Bool
  | .letE _ _ _ _ v b => isLam v || hasLetLam v || hasLetLam b
  | .lam _ _ b => hasLetLam b
  | .app f a _ _ => hasLetLam f || hasLetLam a
  | .proj _ _ e => hasLetLam e
  | _ => false

/-- Deduplicate and drop shapes already subsumed by another entry via `parts`
(e.g. `.nat` when `.natLt b` is present), avoiding exponential branching on `let`-chains. -/
def letShapes (xs : List Shape) : List Shape :=
  let u := dedupShapes xs
  u.filter fun σ => !(u.any fun τ => τ != σ && (parts τ).contains σ)

theorem mem_letShapes {xs : List Shape} {σ : Shape} (h : σ ∈ letShapes xs) : σ ∈ xs :=
  mem_of_mem_dedupShapes (List.mem_filter.1 h).1

/-- Does synthesis of the term read what is expected of it? A λ, `let`, application spine,
or literal reads its expectation (for applications, `wants` prunes the head's candidates
before checking arguments, avoiding exponential blowup on nested `ite`/`Bind.bind` chains). -/
def readsExp : Term → Bool
  | .lam _ _ _ => true
  | .letE _ _ _ _ _ _ => true
  | .app _ _ _ _ => true
  | .natLit _ => true
  | _ => false

/-- Is a candidate shape of a function worth an argument check, given what is expected of
the application? With the whole shape `ρ` expected, every consumer of the result only
asks whether `ρ` is among it (`chkWith`, `rulesOk`), so a candidate `σ → τ` with `ρ` not
among `τ`'s parts is dropped before its argument is checked. Soundness is untouched (the
result only shrinks). -/
def wants : Exp → Shape → Bool
  | .full ρ, .fn _ τ => reach 0 ρ τ
  | .after n ρ, .fn _ τ => reach (n + 1) ρ τ
  | .full _, _ => false
  | .after _ _, _ => false
  | _, _ => true
where
  /-- `τ`, applied to `n` more arguments (through the parts each application keeps), can
  have `ρ` among its parts -/
  reach : Nat → Shape → Shape → Bool
    | 0, ρ, τ => decide (ρ ∈ parts τ)
    | n + 1, ρ, τ => (parts τ).any fun τ' =>
      match τ' with
      | .fn _ τ'' => reach n ρ τ''
      | _ => false

/-- What the function of an application is expected to be, from what the application is:
a spine's expected result travels to its head, so the head's candidates are pruned before
any argument is checked (a λ argument in the middle of a spine is then checked against
the one candidate that can give the result, not against every instance of the head). -/
def fnExp : Exp → Exp
  | .full ρ => .after 0 ρ
  | .after n ρ => .after (n + 1) ρ
  | _ => .none

/-- **One application step of `synth`**: the function's candidates `fs`, pruned by the
expectation `e`, each applied to the argument. `asN` is the argument's synthesis at no
expectation, used for every candidate when the argument does not read its expectation;
`full` re-synthesizes it at an expectation (a λ). A function of its own, so that `asN`
is an argument evaluated once before the call, never a binding moved into the closure
that runs once per candidate. -/
@[noinline] def appStep (irrArg readsE lamA : Bool) (full : Exp → List Shape)
    (asN : List Shape) (e : Exp) (fs : List Shape) : List Shape :=
  dedupShapes (((dedupShapes (fs.filter (wants e))).flatMap fun s =>
    appRes irrArg (fun σ => if readsE then chkWith full lamA σ else chkWith (fun _ => asN) false σ)
      s).flatMap parts)

/-- **Shape synthesis at levels `ls`**: the shapes of a term in a context, an
intersection with its parts. Only a λ reads what is expected: the whole shape (a λ
passed as an argument, a body checked against an instance), or the domain (a λ applied
on the spot: the domain is the argument's shape). An argument and a body are checked
against the shape they must have (`chkWith`).

**Running time.** An argument that does not read its expectation (`readsExp`) is
synthesized once per application (`asN`), and the function's candidates are first
pruned by the expected result (`wants`). What remains super-linear: a constant's
candidates are found by a scan of the instance list (`instsOf`, linear in the
certificate), and a λ argument is checked once per surviving candidate of its function,
so the work at a body is at most the product, along a chain of λ arguments nested in λ
arguments, of the candidates surviving at each; exponential only in that nesting depth,
and only at constants with several instances of the same argument and result shapes. -/
def synth (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap parts
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (instsOf insts c (us.map (evalUniv ls))).flatMap parts
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synth insts datas lets str ls Γ a .none
    appStep irr re (isLam a) (fun e => synth insts datas lets str ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synth insts datas lets str ls Γ f (.dom σ e)
      else synth insts datas lets str ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synth insts datas lets str ls (σ :: Γ) body e) (isLam body) τ then [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synth insts datas lets str ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synth insts datas lets str ls (.irr :: Γ) body e
    else
      let direct := (letShapes (synth insts datas lets str ls Γ v .none)).flatMap fun σ =>
        synth insts datas lets str ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synth insts datas lets str ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synth insts datas lets str ls Γ v e) true σ then bs
              else []
          else
            (letShapes (lets.filter fun σ =>
              chkWith (fun e => synth insts datas lets str ls Γ v e) true σ)).flatMap fun σ =>
              synth insts datas lets str ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synth insts datas lets str ls Γ e' .none).flatMap fun σ => projRes datas s i σ).flatMap parts)

/-- A synthesized shape is a derivation. -/
theorem synth_sound (cert : Cert) (ls : Levels) : ∀ (t : Term) (Γ : List Shape)
    (e : Exp) (σ : Shape), σ ∈ synth cert.insts cert.datas cert.lets cert.str ls Γ t e → HasShape cert.sig ls Γ t σ := by
  intro t
  induction t with
  | var i =>
    intro Γ e σ h
    simp only [synth] at h
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.1 h
    exact hasShape_parts _ _ hp (.var (by simpa using hs))
  | sort u =>
    intro Γ e σ h
    simp [synth] at h
    subst h
    exact .sort
  | const c us =>
    intro Γ e σ h
    simp only [synth] at h
    obtain ⟨s, hs, hp⟩ := List.mem_flatMap.1 h
    exact hasShape_parts _ _ hp (.const (mem_instsOf _ _ _ _ hs))
  | app f a m r ihf iha =>
    intro Γ e σ h
    simp only [synth, appStep] at h
    have h := mem_of_mem_dedupShapes h
    obtain ⟨τ₀, h, hp⟩ := List.mem_flatMap.1 h
    refine hasShape_parts _ _ hp ?_
    obtain ⟨s, hs, hτ⟩ := List.mem_flatMap.1 h
    have hs := (List.mem_filter.1 (mem_of_mem_dedupShapes hs)).1
    have hf : HasShape cert.sig ls Γ f s := by
      split at hs
      · obtain ⟨σ₀, -, hs'⟩ := List.mem_flatMap.1 hs
        exact ihf _ _ _ hs'
      · exact ihf _ _ _ hs
    obtain ⟨σ', rfl, hc⟩ := mem_appRes hτ
    rcases hc with ⟨hr, rfl⟩ | ⟨hr, ha⟩
    · exact .appIrr hr hf
    · split at ha
      · exact .app hr hf (chkWith_sound _ (fun e σ h => iha _ _ _ h) _ isLam_eq _ ha)
      · rename_i hre
        have hreF : readsExp a = false := by cases h' : readsExp a <;> simp_all
        simp only [hr, hreF, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at ha
        exact .app hr hf (chkWith_sound _ (fun _ σ h => iha _ _ _ h) false
          (fun h => absurd h Bool.false_ne_true) _ ha)
  | lam b d body _ ihb =>
    intro Γ e σ h
    cases e with
    | none => simp [synth] at h
    | after _ _ => simp [synth] at h
    | dom σ' rest =>
      simp only [synth] at h
      split at h
      · rename_i hb
        obtain ⟨τ', hbody, rfl⟩ := List.mem_map.1 h
        exact .lam hb (ihb _ _ _ hbody)
      · simp at h
    | full s =>
      cases s with
      | fn σ' τ' =>
        simp only [synth] at h
        split at h
        · rename_i hb
          split at h
          · rename_i hbody
            simp only [List.mem_singleton] at h
            subst h
            exact .lam hb (chkWith_sound _ (fun e σ h => ihb _ _ _ h) _ isLam_eq _ hbody)
          · simp at h
        · simp at h
      | nat => simp [synth] at h
      | data _ => simp [synth] at h
      | enum _ => simp [synth] at h
      | irr => simp [synth] at h
      | inter _ _ => simp [synth] at h
      | any => simp [synth] at h
      | word _ => simp [synth] at h
      | natLt _ => simp [synth] at h
      | arr _ _ => simp [synth] at h
  | pi b d c _ _ =>
    intro Γ e σ h
    simp [synth] at h
    subst h
    exact .pi
  | letE nonDep lm r ty v body _ ihv ihb =>
    intro Γ e σ h
    simp only [synth] at h
    split at h
    · rename_i hr
      exact .letIrr hr (ihb _ _ _ h)
    · rename_i hr
      have h := mem_of_mem_dedupShapes h
      rcases List.mem_append.1 h with hdir | hlet
      · obtain ⟨σ', hv, hb⟩ := List.mem_flatMap.1 hdir
        exact .letE (by simpa using hr) (ihv _ _ _ (mem_letShapes hv)) (ihb _ _ _ hb)
      · split at hlet
        · rename_i hl
          split at hlet
          · obtain ⟨σ', -, hbr⟩ := List.mem_flatMap.1 hlet
            split at hbr
            · cases hbr
            · split at hbr
              · rename_i hchk
                exact .letE (by simpa using hr)
                  (chkWith_sound _ (fun e σ h => ihv _ _ _ h) true (fun _ => isLam_eq hl) _ hchk)
                  (ihb _ _ _ hbr)
              · cases hbr
          · obtain ⟨σ', hv, hb⟩ := List.mem_flatMap.1 hlet
            have hv := (List.mem_filter.1 (mem_letShapes hv)).2
            exact .letE (by simpa using hr)
              (chkWith_sound _ (fun e σ h => ihv _ _ _ h) true (fun _ => isLam_eq hl) _ hv)
              (ihb _ _ _ hb)
        · cases hlet
  | proj s i e' ihe =>
    intro Γ e σ h
    simp only [synth] at h
    have h := mem_of_mem_dedupShapes h
    obtain ⟨τ₀, h, hp⟩ := List.mem_flatMap.1 h
    refine hasShape_parts _ _ hp ?_
    obtain ⟨σ', hs, hτ⟩ := List.mem_flatMap.1 h
    obtain ⟨d, D, c, fl, rfl, hD, hst, hind, hct, hi⟩ := mem_projRes hτ
    exact .proj (ihe _ _ _ hs) hD hst hind hct hi
  | natLit n =>
    intro Γ e σ h
    simp only [synth, List.mem_cons] at h
    rcases h with h | h
    · subst h
      exact .natLit
    · split at h
      · rename_i b
        split at h
        · rename_i hlt
          simp only [List.mem_singleton] at h
          subst h
          exact .natLitLt hlt
        · simp at h
      · simp at h
  | strLit s =>
    intro Γ e σ h
    simp only [synth, List.mem_cons, List.mem_map, Option.mem_toList] at h
    rcases h with rfl | ⟨d, hd, rfl⟩
    · cases hc : cert.str with
      | none => exact .strLit hc
      | some d => exact .toAny (.strData hc)
    · exact .strData hd

/-! ## Reading a shape apart (unproved helpers; the checks compare afterwards) -/

/-- The `n`-th argument shape, or `irr`. -/
def argAt : Nat → Shape → Shape
  | 0, .fn a _ => a
  | n + 1, .fn _ b => argAt n b
  | _, _ => .irr

/-- What is left after `n` arrows. -/
def resAfter : Nat → Shape → Shape
  | n + 1, .fn _ b => resAfter n b
  | _, τ => τ

/-- The first `n` argument shapes. -/
def argsUpTo : Nat → Shape → List Shape
  | n + 1, .fn a b => a :: argsUpTo n b
  | _, _ => []

/-! ## Special heads -/

/-- The parameter count and the field shapes of the constructors of what a recursor of
`ind` scrutinises at shape `σ`. -/
def fldsOf (p : Program) (cert : Cert) (ind : CId) : Shape → Option (Nat × List (List Shape))
  | .nat => if (some ind == p.known.nat) then some (0, [[], [.nat]]) else none
  | .enum I =>
    if I = ind then (lookupEnum cert.enums I).map fun cs => (0, cs.map fun _ => []) else none
  | .data d =>
    match cert.datas[d]? with
    | some D => if D.ind = ind then some (D.params.length, D.ctors.map fun e => e.2) else none
    | none => none
  | .word w =>
    match cert.words.lookup w with
    | some e =>
      match cert.datas[e.1]? with
      | some D => if D.ind = ind then some (D.params.length, D.ctors.map fun e => e.2) else none
      | none => none
    | none => none
  | _ => none

theorem fldsOf_sound {p : Program} {cert : Cert} {ind : CId} {σ : Shape} {np : Nat}
    {flds : List (List Shape)} (h : fldsOf p cert ind σ = some (np, flds)) :
    ScrutOk p cert.sig σ ind np flds := by
  cases σ with
  | nat =>
    simp only [fldsOf] at h
    split at h
    · rename_i hN
      cases h
      exact .nat hN
    · cases h
  | enum I =>
    simp only [fldsOf] at h
    split at h
    · rename_i hI
      subst hI
      cases he : lookupEnum cert.enums I with
      | none =>
        rw [he] at h
        cases h
      | some cs =>
        rw [he] at h
        cases h
        exact .enum (sig := cert.sig) he
    · cases h
  | data d =>
    simp only [fldsOf] at h
    cases hD : cert.datas[d]? with
    | none => simp [hD] at h
    | some D =>
      simp only [hD] at h
      split at h
      · rename_i hI
        subst hI
        cases h
        exact .data (sig := cert.sig) hD
      · cases h
  | irr => simp [fldsOf] at h
  | fn _ _ => simp [fldsOf] at h
  | inter _ _ => simp [fldsOf] at h
  | any => simp [fldsOf] at h
  | natLt _ => simp [fldsOf] at h
  | arr _ _ => simp [fldsOf] at h
  | word w =>
    simp only [fldsOf] at h
    cases hw : cert.words.lookup w with
    | none => simp [hw] at h
    | some e =>
      cases hD : cert.datas[e.1]? with
      | none => simp [hw, hD] at h
      | some D =>
        simp only [hw, hD] at h
        split at h
        · rename_i hI
          subst hI
          cases h
          exact .word (sig := cert.sig) (d := e.1) (by simp [Cert.sig, hw]) hD
        · cases h

def isOrdinary : Option RecKind → Bool
  | some .ordinary => true
  | _ => false

theorem isOrdinary_sound {k : Option RecKind} (h : isOrdinary k = true) : k = some .ordinary := by
  cases k with
  | none => simp [isOrdinary] at h
  | some kind =>
    cases kind with
    | ordinary => rfl
    | subsingleton _ _ => simp [isOrdinary] at h
    | empty => simp [isOrdinary] at h

/-- A `Bool`-valued primitive: its result is an enumeration of the certificate that
lists both pinned `Bool` constructors. -/
def predOk (p : Program) (cert : Cert) (op : PrimOp) (σ : Shape) : Bool :=
  cert.enums.any fun e =>
    decide (lookupEnum cert.enums e.1 = some e.2) &&
      decide (σ = arrows (List.replicate op.arity .nat) (.enum e.1)) &&
      decide (p.known.boolTrue ∈ e.2.map some) && decide (p.known.boolFalse ∈ e.2.map some)

theorem predOk_sound {p : Program} {cert : Cert} {op : PrimOp} {σ : Shape} {ls : Levels}
    (hp : op.isPredicate = true) (h : predOk p cert op σ = true) :
    ∃ σs τ, HeadOk p cert.sig (.prim op) ls σs τ ∧ σ = arrows σs τ := by
  obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hB, hσ⟩, ht⟩, hf⟩ := he
  obtain ⟨t, htm, ht'⟩ := List.mem_map.1 ht
  obtain ⟨f, hfm, hf'⟩ := List.mem_map.1 hf
  exact ⟨_, _, .pred op ls B t f cs hp ht'.symm hf'.symm hB htm hfm, hσ⟩

/-- A `case` entry at an instance `params → irr → σ₁ → minors → τ`. -/
def casesOk (p : Program) (cert : Cert) (σ : Shape) (ind : CId) (np nmin ni : Nat) : Bool :=
  match fldsOf p cert ind (argAt (np + 1) σ) with
  | some (np', flds) =>
    decide (np' = (argsUpTo np σ).length) && decide ((argsUpTo np σ).length = np) &&
      decide (ni = 0) && decide (nmin = flds.length) &&
      decide (σ = arrows (argsUpTo np σ ++ (.irr :: argAt (np + 1) σ :: flds.map fun fl =>
        arrows fl (resAfter (np + 2 + flds.length) σ))) (resAfter (np + 2 + flds.length) σ))
  | none => false

theorem casesOk_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {c r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hres : p.table.resolveOf c = some (.case r))
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary)
    (h : casesOk p cert σ ind np nmin ni = true) :
    ∃ σs τ, HeadOk p cert.sig (.cases c) ls σs τ ∧ σ = arrows σs τ := by
  unfold casesOk at h
  cases hf : fldsOf p cert ind (argAt (np + 1) σ) with
  | none => simp [hf] at h
  | some pr =>
    obtain ⟨np', flds⟩ := pr
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hnp', hlen⟩, hni⟩, hnm⟩, hσ⟩ := h
    have hsc := fldsOf_sound hf
    rw [hnp'] at hsc
    rw [hni, hnm, ← hlen] at hdecl
    exact ⟨_, _, .cases c r ls (argsUpTo np σ) _ ind flds _ s kk lv nmot rules ty hres hdecl
      hkind hsc, hσ⟩

/-- A `case` entry over a subsingleton recursor at
`params → irr → indices → major → minor → τ`, the pieces given. -/
def casesSubOkAt (σ : Shape) (np nmin ni : Nat) (srcs : List FieldSrc) (ps idx : List Shape)
    (maj τ : Shape) : Bool :=
  decide (ps.length = np) && decide (idx.length = ni) && decide (nmin = 1) &&
    (srcs.all fun x =>
      match x with
      | .index i => decide (i < idx.length)
      | .proof => true) &&
    decide (σ = arrows (ps ++ (.irr :: (idx ++ [maj, arrows (srcs.map (srcShape idx)) τ]))) τ)

/-- A `case` entry over a subsingleton recursor, at an instance. -/
def casesSubOk (σ : Shape) (np nmin ni : Nat) (srcs : List FieldSrc) : Bool :=
  casesSubOkAt σ np nmin ni srcs (argsUpTo np σ) (argsUpTo ni (resAfter (np + 1) σ))
    (argAt (np + 1 + ni) σ) (resAfter (np + 1 + ni + 2) σ)

theorem casesSubOkAt_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {c r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {w : PropWhen} {srcs : List FieldSrc} {ps idx : List Shape} {maj τ : Shape}
    (hres : p.table.resolveOf c = some (.case r))
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs))
    (h : casesSubOkAt σ np nmin ni srcs ps idx maj τ = true) :
    ∃ σs τ, HeadOk p cert.sig (.cases c) ls σs τ ∧ σ = arrows σs τ := by
  unfold casesSubOkAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hps, hidx⟩, hnm⟩, hall⟩, hσ⟩ := h
  rw [← hps, ← hidx, hnm] at hdecl
  refine ⟨_, _, .casesSub c r ls ps idx maj τ s kk lv nmot ind rules ty w srcs hres hdecl hkind
    ?_, hσ⟩
  intro i hi
  have := List.all_eq_true.1 hall _ hi
  simpa using this

/-- Each rule of a recursor peels its λs and its body has the result shape in the
environment F2 builds (`pre`: the parameters, the motive and the minors; then the
fields), from rule `j` on. -/
def rulesOk (insts : List (CId × Levels × Shape)) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels)
    (rules : List Rule)
    (pre : List Shape) (τ : Shape) : Nat → List (List Shape) → Bool
  | _, [] => true
  | j, fl :: rest =>
    (match rules[j]? with
      | some rule =>
        match peelLams (pre.length + fl.length) rule.rhs with
        | some body =>
          decide (τ ∈ synth insts datas lets str ls (fl.reverse ++ pre.reverse) body (.full τ))
        | none => false
      | none => false) && rulesOk insts datas lets str ls rules pre τ (j + 1) rest

theorem rulesOk_sound {cert : Cert} {ls : Levels} {rules : List Rule} {pre : List Shape}
    {τ : Shape} : ∀ (flds : List (List Shape)) (j0 : Nat),
    rulesOk cert.insts cert.datas cert.lets cert.str ls rules pre τ j0 flds = true →
    ∀ (i : Nat) (fl : List Shape), flds[i]? = some fl → ∃ (rule : Rule) (body : Term),
      rules[j0 + i]? = some rule ∧ peelLams (pre.length + fl.length) rule.rhs = some body ∧
      HasShape cert.sig ls (fl.reverse ++ pre.reverse) body τ
  | [], _, _, i, fl, hi => by simp at hi
  | fl0 :: rest, j0, h, i, fl, hi => by
    simp only [rulesOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases hr : rules[j0]? with
      | none => simp [hr] at h1
      | some rule =>
        cases hp : peelLams (pre.length + fl0.length) rule.rhs with
        | none => simp [hr, hp] at h1
        | some body =>
          simp only [hr, hp, decide_eq_true_eq] at h1
          exact ⟨rule, body, rfl, hp, synth_sound cert ls _ _ _ _ h1⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨rule, body, hr, hp, hb⟩ := rulesOk_sound rest (j0 + 1) h2 i fl hi
      have e : j0 + (i + 1) = j0 + 1 + i := by omega
      rw [e]
      exact ⟨rule, body, hr, hp, hb⟩

/-- An ordinary recursor at `params → irr → minors → major → τ`, the pieces given. -/
def recrOkAt (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) (ps ms : List Shape) (maj τ : Shape) : Bool :=
  match fldsOf p cert ind maj with
  | some (np', flds) =>
    decide (np' = np) && decide (nmot = 1) && decide (ni = 0) && decide (ps.length = np) &&
      decide (ms.length = nmin) && decide (σ = arrows ((ps ++ .irr :: ms) ++ [maj]) τ) &&
      rulesOk cert.insts cert.datas cert.lets cert.str ls rules (ps ++ .irr :: ms) τ 0 flds
  | none => false

/-- An ordinary recursor at an instance `params → irr → minors → major → τ`. -/
def recrOk (p : Program) (cert : Cert) (ls : Levels) (σ : Shape) (ind : CId)
    (np nmot nmin ni : Nat) (rules : List Rule) : Bool :=
  recrOkAt p cert ls σ ind np nmot nmin ni rules (argsUpTo np σ)
    (argsUpTo nmin (resAfter (np + 1) σ)) (argAt (np + 1 + nmin) σ) (resAfter (np + 2 + nmin) σ)

theorem recrOkAt_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {ps ms : List Shape} {maj τ : Shape}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary)
    (h : recrOkAt p cert ls σ ind np nmot nmin ni rules ps ms maj τ = true) :
    ∃ σs τ, HeadOk p cert.sig (.recr r) ls σs τ ∧ σ = arrows σs τ := by
  unfold recrOkAt at h
  cases hf : fldsOf p cert ind maj with
  | none => simp [hf] at h
  | some pr =>
    obtain ⟨np', flds⟩ := pr
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hnp', hnm⟩, hni⟩, hps⟩, hms⟩, hσ⟩, hrules⟩ := h
    have hsc := fldsOf_sound hf
    rw [hnp', ← hps] at hsc
    rw [hnm, hni, ← hps, ← hms] at hdecl
    refine ⟨_, _, .recr r ls ps maj ind flds ms τ s kk lv rules ty hdecl hkind hsc ?_, hσ⟩
    intro j fl hfl
    obtain ⟨rule, body, hr, hp, hb⟩ := rulesOk_sound flds 0 hrules j fl hfl
    rw [Nat.zero_add] at hr
    exact ⟨rule, body, hr, hp, hb⟩

theorem recrOk_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some .ordinary)
    (h : recrOk p cert ls σ ind np nmot nmin ni rules = true) :
    ∃ σs τ, HeadOk p cert.sig (.recr r) ls σs τ ∧ σ = arrows σs τ :=
  recrOkAt_sound hdecl hkind h

/-- A subsingleton recursor at `pre → indices → major → τ`, the pieces given: rule 0's
body has the result shape on `pre` and the fields F3 takes from the index slots. -/
def recrSubOkAt (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) (pre idx : List Shape) (maj τ : Shape) : Bool :=
  decide (pre.length = np + nmot + nmin) && decide (idx.length = ni) &&
    decide (σ = arrows (pre ++ (idx ++ [maj])) τ) &&
    match rules[0]? with
    | some rule =>
      match peelLams (pre.length + srcs.length) rule.rhs with
      | some body =>
        chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls
          ((srcs.map (srcShape idx)).reverse ++ pre.reverse) body e) (isLam body) τ
      | none => false
    | none => false

/-- A subsingleton recursor at an instance. -/
def recrSubOk (cert : Cert) (ls : Levels) (σ : Shape) (np nmot nmin ni : Nat)
    (rules : List Rule) (srcs : List FieldSrc) : Bool :=
  recrSubOkAt cert ls σ np nmot nmin ni rules srcs (argsUpTo (np + nmot + nmin) σ)
    (argsUpTo ni (resAfter (np + nmot + nmin) σ)) (argAt (np + nmot + nmin + ni) σ)
    (resAfter (np + nmot + nmin + ni + 1) σ)

theorem recrSubOkAt_sound {p : Program} {cert : Cert} {ls : Levels} {σ : Shape} {r : CId}
    {s kk : Bool} {lv np nmot nmin ni : Nat} {ind : CId} {rules : List Rule} {ty : Term}
    {w : PropWhen} {srcs : List FieldSrc} {pre idx : List Shape} {maj τ : Shape}
    (hdecl : p.decl? r = some (.recr s kk lv np nmot nmin ni ind rules ty))
    (hkind : (p.table.recKindOf r).map (·.atLevels ls) = some (.subsingleton w srcs))
    (h : recrSubOkAt cert ls σ np nmot nmin ni rules srcs pre idx maj τ = true) :
    ∃ σs τ, HeadOk p cert.sig (.recr r) ls σs τ ∧ σ = arrows σs τ := by
  unfold recrSubOkAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hpre, hidx⟩, hσ⟩, hrule⟩ := h
  cases hr : rules[0]? with
  | none => simp [hr] at hrule
  | some rule =>
    cases hp : peelLams (pre.length + srcs.length) rule.rhs with
    | none => simp [hr, hp] at hrule
    | some body =>
      simp only [hr, hp] at hrule
      rw [← hidx] at hdecl
      exact ⟨_, _, .recrSub r ls pre idx maj τ s kk lv np nmot nmin ind rules ty w srcs rule body
        hdecl hkind hpre hr hp
        (chkWith_sound _ (fun e σ h => synth_sound cert ls _ _ _ _ h) _ isLam_eq _ hrule), hσ⟩

/-! ## Constructors -/

def zeroOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  decide (np = 0) && decide (nf = 0) && (some c == p.known.natZero) && decide (σ = .nat)

def succOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  decide (np = 0) && decide (nf = 1) && (some c == p.known.natSucc) &&
    !(some c == p.known.natZero) && decide (σ = .fn .nat .nat)

def enumCtorOk (cert : Cert) (c : CId) (σ : Shape) : Bool :=
  cert.enums.any fun e =>
    decide (lookupEnum cert.enums e.1 = some e.2) && decide (c ∈ e.2) && decide (σ = .enum e.1)

/-- Constructor `c` of entry `D`, numbered `d`, at the instance `params → fields → data d`. -/
def dataCtorAt (c : CId) (ls : Levels) (σ : Shape) (d : Nat) (D : DataDecl) : Bool :=
  D.ctors.any fun e =>
    decide (e.1 = c) && decide ((argsUpTo D.params.length σ).length = D.params.length) &&
      decide (ls = D.ls) && decide (σ = arrows (argsUpTo D.params.length σ ++ e.2) (.data d))

/-- The entries from number `d` on, in one pass (an indexed scan would read the list
quadratically: `cert.datas[d]?` is linear in `d`, and a program with polymorphic
recursion has as many entries as instances). -/
def dataCtorScan (c : CId) (ls : Levels) (σ : Shape) : Nat → List DataDecl → Bool
  | _, [] => false
  | d, D :: rest => dataCtorAt c ls σ d D || dataCtorScan c ls σ (d + 1) rest

theorem dataCtorScan_sound {c : CId} {ls : Levels} {σ : Shape} :
    ∀ (l : List DataDecl) (d0 : Nat), dataCtorScan c ls σ d0 l = true →
      ∃ i D, l[i]? = some D ∧ dataCtorAt c ls σ (d0 + i) D = true
  | [], _, h => by simp [dataCtorScan] at h
  | D :: rest, d0, h => by
    simp only [dataCtorScan, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, D, by simp, by simpa using h⟩
    · obtain ⟨i, D', hi, hD'⟩ := dataCtorScan_sound rest (d0 + 1) h
      refine ⟨i + 1, D', by simpa using hi, ?_⟩
      rw [show d0 + (i + 1) = d0 + 1 + i by omega]
      exact hD'

/-- A constructor whose value nobody inspects: the instance `params → fields → any`, at a
constructor that is not one of `Nat`'s. -/
def ctorAnyOk (p : Program) (c : CId) (np nf : Nat) (σ : Shape) : Bool :=
  !(some c == p.known.natZero) && !(some c == p.known.natSucc) &&
    decide ((argsUpTo (np + nf) σ).length = np + nf) &&
    decide (σ = arrows (argsUpTo (np + nf) σ) .any)

/-- A constructor of a data entry, at the instance `params → fields → data d`. -/
def dataCtorOk (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  dataCtorScan c ls σ 0 cert.datas

theorem dataCtorOk_sound {p : Program} {cert : Cert} {c : CId} {σ : Shape} {ls : Levels}
    (h : dataCtorOk cert c ls σ = true) :
    ∃ σs τ, HeadOk p cert.sig (.ctor c) ls σs τ ∧ σ = arrows σs τ := by
  obtain ⟨d, D, hD, hd⟩ := dataCtorScan_sound cert.datas 0 h
  rw [Nat.zero_add] at hd
  unfold dataCtorAt at hd
  obtain ⟨⟨c', fl⟩, hmem, he⟩ := List.any_eq_true.1 hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hc, hlen⟩, hls⟩, hσ⟩ := he
  subst hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
  exact ⟨_, _, .ctor c' ls d D j _ fl hD hj hlen hls, hσ⟩

theorem arrows_data_inj : ∀ (A B : List Shape) (d d' : Nat),
    arrows A (.data d) = arrows B (.data d') → A = B ∧ d = d'
  | [], [], _, _, h => by simp only [arrows, Shape.data.injEq] at h; exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by simp [arrows] at h
  | _ :: _, [], _, _, h => by simp [arrows] at h
  | a :: A, b :: B, d, d', h => by
    simp only [arrows, Shape.fn.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, hd⟩ := arrows_data_inj A B d d' h2
    exact ⟨rfl, hd⟩

/-- The argument shapes of `σ₁ → … → σₙ → τ`, `τ` not a function. -/
def argsAll : Shape → List Shape
  | .fn a b => a :: argsAll b
  | _ => []

/-- **The tower constructor of a width at the width's entry**, at the instance
`params → fields → word w`: the same instance with `data d` for `word w` is one of the
entry's constructors (`dataCtorAt`). -/
def wordCtorOk (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  cert.words.any fun e =>
    decide (cert.words.lookup e.1 = some e.2) && decide (σ = arrows (argsAll σ) (.word e.1)) &&
      match cert.datas[e.2.1]? with
      | some D => dataCtorAt c ls (arrows (argsAll σ) (.data e.2.1)) e.2.1 D
      | none => false

theorem wordCtorOk_sound {p : Program} {cert : Cert} {c : CId} {σ : Shape} {ls : Levels}
    (h : wordCtorOk cert c ls σ = true) :
    ∃ σs τ, HeadOk p cert.sig (.ctor c) ls σs τ ∧ σ = arrows σs τ := by
  obtain ⟨⟨w, d, dB, dF⟩, -, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hl, hσ⟩, hD⟩ := he
  cases hDd : cert.datas[d]? with
  | none => simp [hDd] at hD
  | some D =>
    simp only [hDd] at hD
    unfold dataCtorAt at hD
    obtain ⟨⟨c', fl⟩, hmem, hc⟩ := List.any_eq_true.1 hD
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hcc, hlen⟩, hls⟩, hσ'⟩ := hc
    subst hcc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem
    have hw : cert.sig.words w = some d := by simp [Cert.sig, hl]
    obtain ⟨hargs, -⟩ := arrows_data_inj _ _ _ _ hσ'
    exact ⟨_, _, .ctorWord c' ls d D j _ fl w hDd hj hlen hls hw,
      hσ.trans (congrArg (fun A => arrows A (.word w)) hargs)⟩

/-- A data entry's constructors are constructors of its inductive, from index `j`
on, with the entry's parameter count and their own field counts. -/
def ctorsOk (p : Program) (D : DataDecl) : Nat → List (CId × List Shape) → Bool
  | _, [] => true
  | j, e :: rest =>
    (match p.decl? e.1 with
      | some (.ctor _ _ ind cidx np nf _) =>
        decide (ind = D.ind) && decide (cidx = j) && decide (np = D.params.length) &&
          decide (nf = e.2.length) && !(some e.1 == p.known.natZero) &&
          !(some e.1 == p.known.natSucc)
      | _ => false) && ctorsOk p D (j + 1) rest

theorem ctorsOk_sound {p : Program} {D : DataDecl} : ∀ (cs : List (CId × List Shape)) (j0 : Nat),
    ctorsOk p D j0 cs = true → ∀ (j : Nat) (c : CId) (fl : List Shape), cs[j]? = some (c, fl) →
    ∃ s lv ty, p.decl? c = some (.ctor s lv D.ind (j0 + j) D.params.length fl.length ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  | [], _, _, j, c, fl, hj => by simp at hj
  | e0 :: cs, j0, h, j, c, fl, hj => by
    simp only [ctorsOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      cases hd : p.decl? c with
      | none => simp [hd] at h1
      | some d =>
        cases d with
        | ctor s lv ind cidx np nf ty =>
          simp only [hd, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          obtain ⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, hz⟩, hs⟩ := h1
          exact ⟨s, lv, ty, by rw [h1a, h1b, h1c, h1d, Nat.add_zero], hz, hs⟩
        | _ => simp [hd] at h1
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      obtain ⟨s, lv, ty, hd, hz, hs⟩ := ctorsOk_sound cs (j0 + 1) h2 j c fl hj
      have e : j0 + 1 + j = j0 + (j + 1) := by omega
      rw [e] at hd
      exact ⟨s, lv, ty, hd, hz, hs⟩

/-- An entry E6 may project is of an inductive with exactly its one constructor. -/
def structOk (p : Program) (D : DataDecl) : Bool :=
  !D.struct ||
    (match D.ctors, p.decl? D.ind with
      | [e], some (.induct _ _ _ _ _ [c']) => decide (c' = e.1)
      | _, _ => false)

theorem structOk_sound {p : Program} {D : DataDecl} (h : structOk p D = true)
    (hst : D.struct = true) (c : CId) (fl : List Shape) (hct : D.ctors = [(c, fl)]) :
    ∃ s lv np ni ty, p.decl? D.ind = some (.induct s lv np ni ty [c]) := by
  unfold structOk at h
  rw [hst, hct] at h
  cases hd : p.decl? D.ind with
  | none => simp [hd] at h
  | some dd =>
    cases dd with
    | induct s lv np ni ty ctors =>
      cases ctors with
      | nil => simp [hd] at h
      | cons c' rest =>
        cases rest with
        | cons _ _ => simp [hd] at h
        | nil =>
          simp [hd] at h
          subst h
          exact ⟨s, lv, np, ni, ty, by first | exact hd | rfl⟩
    | _ => simp [hd] at h

/-- An enumeration's listed constructors are its constructors, from index `i` on. -/
def enumOk (p : Program) (I : CId) : Nat → List CId → Bool
  | _, [] => true
  | i, c :: cs =>
    (match p.decl? c with
      | some (.ctor _ _ ind cidx np nf _) =>
        decide (ind = I) && decide (cidx = i) && decide (np = 0) && decide (nf = 0) &&
          !(some c == p.known.natZero) && !(some c == p.known.natSucc)
      | _ => false) && enumOk p I (i + 1) cs

theorem enumOk_sound {p : Program} {I : CId} : ∀ (cs : List CId) (i0 : Nat),
    enumOk p I i0 cs = true → ∀ (i : Nat) (c : CId), cs[i]? = some c →
    ∃ s lv ty, p.decl? c = some (.ctor s lv I (i0 + i) 0 0 ty) ∧
      (some c == p.known.natZero) = false ∧ (some c == p.known.natSucc) = false
  | [], _, _, i, c, hi => by simp at hi
  | c0 :: cs, i0, h, i, c, hi => by
    simp only [enumOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      cases hd : p.decl? c0 with
      | none => simp [hd] at h1
      | some d =>
        cases d with
        | ctor s lv ind cidx np nf ty =>
          simp only [hd, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          obtain ⟨⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, hz⟩, hs⟩ := h1
          exact ⟨s, lv, ty, by rw [h1a, h1b, h1c, h1d, Nat.add_zero], hz, hs⟩
        | _ => simp [hd] at h1
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨s, lv, ty, hd, hz, hs⟩ := enumOk_sound cs (i0 + 1) h2 i c hi
      have e : i0 + 1 + i = i0 + (i + 1) := by omega
      rw [e] at hd
      exact ⟨s, lv, ty, hd, hz, hs⟩

/-! ## One instance, and the certificate -/

/-- **One instance resolves in the program as its shape says** (`ConstOk`, decided). -/
def entryOk (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) : Bool :=
  match p.table.resolveOf c with
  | some (.prim op) =>
    if op.isPredicate then predOk p cert op σ
    else decide (σ = arrows (List.replicate op.arity .nat) .nat)
  | some (.eqn _ body) =>
    chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] body e) (isLam body) σ
  | some (.csimp g us _) => decide ((g, us.map (evalUniv ls), σ) ∈ cert.insts)
  | some (.case r) =>
    match p.decl? r with
    | some (.recr _ _ _ np _ nmin ni ind _ _) =>
      (isOrdinary ((p.table.recKindOf r).map (fun (x : RecKind) => x.atLevels ls)) && casesOk p cert σ ind np nmin ni) ||
        (match (p.table.recKindOf r).map (fun (x : RecKind) => x.atLevels ls) with
          | some (RecKind.subsingleton _ srcs) => casesSubOk σ np nmin ni srcs
          | _ => false)
    | _ => false
  | some (.word w op _) => wordOk cert w op σ
  | some (.array ..) | some (.limb ..) => false
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) =>
      chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.defn .opaq .safe _ _ v) =>
      p.table.isOpaqueByValue c &&
        chkWith (fun e => synth cert.insts cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.ctor _ _ _ _ np nf _) =>
      zeroOk p c np nf σ || succOk p c np nf σ || enumCtorOk cert c σ || dataCtorOk cert c ls σ ||
        ctorAnyOk p c np nf σ || wordCtorOk cert c ls σ
    | some (.recr _ _ _ np nmot nmin ni ind rules _) =>
      (isOrdinary ((p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls)) && recrOk p cert ls σ ind np nmot nmin ni rules) ||
        (match (p.table.recKindOf c).map (fun (x : RecKind) => x.atLevels ls) with
          | some (RecKind.subsingleton _ srcs) => recrSubOk cert ls σ np nmot nmin ni rules srcs
          | _ => false)
    | _ => false

theorem entryOk_sound {p : Program} {cert : Cert} {c : CId} {ls : Levels} {σ : Shape}
    (h : entryOk p cert c ls σ = true) : ConstOk p cert.sig c ls σ := by
  unfold entryOk at h
  cases hres : p.table.resolveOf c with
  | some res =>
    cases res with
    | prim op =>
      simp only [hres] at h
      by_cases hp : op.isPredicate = true
      · simp only [hp, ↓reduceIte] at h
        obtain ⟨σs, τ, hh, rfl⟩ := predOk_sound (ls := ls) hp h
        exact .head (.prim hres) hh
      · have hp' : op.isPredicate = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        subst h
        exact .head (.prim hres) (.prim op ls hp')
    | csimp g us thm =>
      simp only [hres, decide_eq_true_eq] at h
      exact .body (.csimp hres) (.const h)
    | eqn thm body =>
      simp only [hres] at h
      exact .body (.eqn hres)
        (chkWith_sound _ (fun e σ h => synth_sound cert ls _ _ _ _ h) _ isLam_eq _ h)
    | case r =>
      simp only [hres] at h
      cases hd : p.decl? r with
      | none => simp [hd] at h
      | some d =>
        cases d with
        | recr s kk lv np nmot nmin ni ind rules ty =>
          simp only [hd, Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with ⟨hk, hc⟩ | hsub
          · obtain ⟨σs, τ, hh, rfl⟩ :=
              casesOk_sound (ls := ls) hres hd (isOrdinary_sound hk) hc
            exact .head (.cases hres) hh
          · cases hkind : (p.table.recKindOf r).map (·.atLevels ls) with
            | none => simp [hkind] at hsub
            | some kind =>
              cases kind with
              | subsingleton w srcs =>
                rw [hkind] at hsub
                have hsub' : casesSubOkAt σ np nmin ni srcs _ _ _ _ = true := hsub
                obtain ⟨σs, τ, hh, rfl⟩ :=
                  casesSubOkAt_sound (p := p) (cert := cert) hres hd hkind hsub'
                exact .head (.cases hres) hh
              | ordinary =>
                rw [hkind] at hsub
                exact Bool.noConfusion hsub
              | empty =>
                rw [hkind] at hsub
                exact Bool.noConfusion hsub
        | _ => simp [hd] at h
    | word w op thm =>
      simp only [hres] at h
      unfold wordOk at h
      cases ha : wordArgs w op with
      | none => simp [ha] at h
      | some st =>
        obtain ⟨σs, τ⟩ := st
        simp only [ha, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, hτ⟩ := h
        exact .head (.word hres) (.word w op ls σs τ ha hτ)
    | array _ _ => simp [hres] at h
    | limb _ _ => simp [hres] at h
  | none =>
    simp only [hres] at h
    cases hd : p.decl? c with
    | none => simp [hd] at h
    | some d =>
      cases d with
      | defn kind safety lvls ty v =>
        cases kind <;> cases safety <;>
          simp only [hd, Bool.false_eq_true] at h
        · exact .body (.defn hres hd)
            (chkWith_sound _ (fun e σ h => synth_sound cert ls _ _ _ _ h) _ isLam_eq _ h)
        · simp only [Bool.and_eq_true] at h
          exact .body (.opaq hres hd h.1)
            (chkWith_sound _ (fun e σ h => synth_sound cert ls _ _ _ _ h) _ isLam_eq _ h.2)
      | ctor s lv ind cidx np nf ty =>
        simp only [hd, Bool.or_eq_true] at h
        rcases h with ((((hz | hs) | he) | hdt) | hany) | hwc
        · simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq] at hz
          obtain ⟨⟨⟨h1, h2⟩, hz'⟩, h3⟩ := hz
          rw [h1, h2] at hd
          subst h3
          exact .zero hres hd hz'
        · simp only [succOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hs
          obtain ⟨⟨⟨⟨h1, h2⟩, hs'⟩, hz'⟩, h3⟩ := hs
          rw [h1, h2] at hd
          subst h3
          exact .head (.ctor hres hd) (.succ c ls s lv ind cidx ty hd hz' hs')
        · obtain ⟨⟨I, cs⟩, -, he'⟩ := List.any_eq_true.1 he
          simp only [Bool.and_eq_true, decide_eq_true_eq] at he'
          obtain ⟨⟨hI, hc⟩, h3⟩ := he'
          subst h3
          exact .enumCtor hres hI hc
        · obtain ⟨σs, τ, hh, rfl⟩ := dataCtorOk_sound (p := p) (ls := ls) hdt
          exact .head (.ctor hres hd) hh
        · simp only [ctorAnyOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hany
          obtain ⟨⟨⟨hz', hs'⟩, hl⟩, hσ⟩ := hany
          rw [hσ]
          exact .head (.ctor hres hd) (.ctorAny c ls s lv ind cidx np nf ty _ hd hz' hs' hl)
        · obtain ⟨σs, τ, hh, rfl⟩ := wordCtorOk_sound (p := p) (ls := ls) hwc
          exact .head (.ctor hres hd) hh
      | recr s kk lv np nmot nmin ni ind rules ty =>
        simp only [hd, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨hk, hr⟩ | hsub
        · obtain ⟨σs, τ, hh, rfl⟩ := recrOk_sound (ls := ls) hd (isOrdinary_sound hk) hr
          exact .head (.recr hres hd) hh
        · cases hkind : (p.table.recKindOf c).map (·.atLevels ls) with
          | none => simp [hkind] at hsub
          | some kind =>
            cases kind with
            | subsingleton w srcs =>
              rw [hkind] at hsub
              have hsub' : recrSubOkAt cert ls σ np nmot nmin ni rules srcs _ _ _ _ = true := hsub
              obtain ⟨σs, τ, hh, rfl⟩ := recrSubOkAt_sound (p := p) hd hkind hsub'
              exact .head (.recr hres hd) hh
            | ordinary =>
              rw [hkind] at hsub
              exact Bool.noConfusion hsub
            | empty =>
              rw [hkind] at hsub
              exact Bool.noConfusion hsub
      | _ => simp [hd] at h

/-- **The check**: every instance resolves as its shape says, and every enumeration's
constructors are as listed. A certificate with array lists is refused: no value has an array
shape here. -/
def certOk (p : Program) (cert : Cert) : Bool :=
  (cert.insts.all fun e => entryOk p cert e.1 e.2.1 e.2.2) &&
    (cert.enums.all fun e => enumOk p e.1 0 e.2) &&
    (cert.datas.all fun D => ctorsOk p D 0 D.ctors && structOk p D) &&
    cert.words.all (wordEntryOk p cert) && (strEntryOk p cert && cert.arrLists.isEmpty)

theorem sigOk_of_cert {p : Program} {cert : Cert} (h : certOk p cert = true) :
    SigOk p cert.sig := by
  unfold certOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hi, he⟩, hdt⟩, hwd⟩, hstr⟩ := h
  have hW : ∀ w d, cert.sig.words w = some d → ∀ n, n < w.size →
      ∃ v, p.mkWord? w n = some v ∧ p.asWord? w v = some n ∧ ValOk p cert.sig v (.data d) := by
    intro w d hw n hn
    have hw' : (cert.words.lookup w).map (·.1) = some d := hw
    cases hl : cert.words.lookup w with
    | none => simp [hl] at hw'
    | some e =>
      obtain ⟨d', dB, dF⟩ := e
      simp only [hl, Option.map_some, Option.some.injEq] at hw'
      subst hw'
      exact wordEntryOk_sound (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) n hn
  have hR : ∀ w d v, cert.sig.words w = some d → ValOk p cert.sig v (.data d) →
      ∃ n, p.asWord? w v = some n := by
    intro w d v hw hv
    have hw' : (cert.words.lookup w).map (·.1) = some d := hw
    cases hl : cert.words.lookup w with
    | none => simp [hl] at hw'
    | some e =>
      obtain ⟨d', dB, dF⟩ := e
      simp only [hl, Option.map_some, Option.some.injEq] at hw'
      subst hw'
      exact wordEntryOk_range (List.all_eq_true.1 hwd _ (mem_of_lookup _ _ _ hl)) v hv
  have hD : ∀ (d : Nat) (D : DataDecl), cert.datas[d]? = some D →
      ctorsOk p D 0 D.ctors = true ∧ structOk p D = true := by
    intro d D hd
    have := List.all_eq_true.1 hdt D (List.mem_iff_getElem?.2 ⟨d, hd⟩)
    simpa using this
  refine ⟨fun c ls σ hc => entryOk_sound (List.all_eq_true.1 hi (c, ls, σ) hc),
    fun I cs hI i c hic => ?_, fun d D hd j c fl hj => ?_,
    fun d D hd hst c fl hct => structOk_sound (hD d D hd).2 hst c fl hct, hW, hR,
    strEntryOk_sound hwd hstr.1⟩
  · have hmem := mem_of_lookupEnum _ _ _ hI
    obtain ⟨s, lv, ty, hd, hz, hs⟩ :=
      enumOk_sound cs 0 (List.all_eq_true.1 he (I, cs) hmem) i c hic
    rw [Nat.zero_add] at hd
    exact ⟨s, lv, ty, hd, hz, hs⟩
  · obtain ⟨s, lv, ty, hdc, hz, hs⟩ := ctorsOk_sound D.ctors 0 (hD d D hd).1 j c fl hj
    rw [Nat.zero_add] at hdc
    exact ⟨s, lv, ty, hdc, hz, hs⟩

/-! ## The discharge, from the decision -/

/-- **M1 as a decision, at a `Nat` root.** A certificate that passes `certOk` on the
checked source and lists the instance `Nat → … → Nat → Nat` for root `r`'s constant,
at a root read back as `Nat` (or not read back): the viewed source goes wrong at no
clock on the root's inputs. -/
theorem neverWrong_of_cert_nat {f : Recheck.Front} {cert : Cert}
    (h : certOk f.src cert = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : f.src.roots[r]? = some (addr, c)) (ns : List Nat)
    (hc : (c, ([] : Levels), arrows (List.replicate ns.length .nat) .nat) ∈ cert.insts)
    (hty : f.tys r = none ∨ f.tys r = some ({}, .nat)) :
    NeverWrong f.source (r, ns) :=
  neverWrong_of_shape (sig := cert.sig) (ρ := .nat) (sigOk_of_cert h) hroot ns hc (view_nat_ok hty)

/-- **M1 as a decision, at an enumeration root.** As `neverWrong_of_cert_nat`, with
the root's result an enumeration of the certificate each of whose constructors the
root's view reads back (finitely many evaluations of the view). -/
theorem neverWrong_of_cert_enum {f : Recheck.Front} {cert : Cert}
    (h : certOk f.src cert = true) {r : Nat} {addr : Ixon.Address} {c : CId}
    (hroot : f.src.roots[r]? = some (addr, c)) (ns : List Nat) {B : CId} {cs : List CId}
    (hc : (c, ([] : Levels), arrows (List.replicate ns.length .nat) (.enum B)) ∈ cert.insts)
    (hB : lookupEnum cert.enums B = some cs)
    (hcs : ∀ c', c' ∈ cs → (IxCC.Lam.Erase.Input.ofProgram f.src f.checked).lvls c' = 0 ∧
      f.view r (Lang.obs (S := CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram f.src f.checked, Value.con c' [] [] []) :
          Lang.Val CheckedProgram)) ≠ none) :
    NeverWrong f.source (r, ns) :=
  neverWrong_of_shape (sig := cert.sig) (ρ := .enum B) (sigOk_of_cert h) hroot ns hc
    (view_enum_ok (sig := cert.sig) hB hcs)

/-! ## `entryOk` with an indexed instance lookup

`synth` finds a constant's candidates by a scan of the instance list (`instsOf`), once per
constant node it visits, and every instance of a certificate is checked by `entryOk`. The
functions below are `synth` and `entryOk` with the lookup a parameter, read from the instance
list grouped by constant (`instIndex`) built once per certificate; `entryOkIdx_eq` proves the
result equal to `entryOk`'s. -/

/-- `NatMap.get?_setF` with a proof free of `Classical.choice` (the shape fences pin the
axioms of `certOkT_of_certOk`). -/
private theorem get?_setF_cf {α : Type} : ∀ (fuel : Nat) (m : NatMap α) (k : Nat)
    (x : Option α) (k' : Nat),
    k < fuel → (NatMap.setF fuel m k x).get? k' = if k' = k then x else m.get? k'
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, m, k, x, k', h => by
    rw [NatMap.get?_parts m k', NatMap.setF_succ_eq]
    obtain ⟨v, z, o⟩ := m.parts
    dsimp only
    have hz : ((0 : Nat) == 0) = true := rfl
    by_cases hk' : k' = 0
    · subst hk'
      by_cases hk : k = 0
      · subst hk
        simp only [hz, ↓reduceIte, NatMap.get?_node_eq]
      · have hk0 : (k == 0) = false := by simpa using hk
        rw [ite_eq_right (Ne.symm hk)]
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq, hz]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq, hz]
    · have h0 : (k' == 0) = false := by simpa using hk'
      by_cases hk : k = 0
      · subst hk
        simp only [hz, ↓reduceIte, NatMap.get?_node_eq, h0, Bool.false_eq_true]
        rw [ite_eq_right hk']
      · have hk0 : (k == 0) = false := by simpa using hk
        by_cases he : k % 2 = 0
        · have he' : (k % 2 == 0) = true := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            simp only [he2', ↓reduceIte]
            rw [get?_setF_cf fuel z (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [ite_eq_right hne]
        · have he' : (k % 2 == 0) = false := by simpa using he
          simp only [hk0, he', h0, Bool.false_eq_true, ↓reduceIte, NatMap.get?_node_eq]
          by_cases he2 : k' % 2 = 0
          · have he2' : (k' % 2 == 0) = true := by simpa using he2
            have hne : k' ≠ k := by omega
            simp only [he2', ↓reduceIte]
            rw [ite_eq_right hne]
          · have he2' : (k' % 2 == 0) = false := by simpa using he2
            simp only [he2', Bool.false_eq_true, ↓reduceIte]
            rw [get?_setF_cf fuel o (k / 2) x (k' / 2) (by omega)]
            by_cases heq : k' = k
            · subst heq
              rw [ite_eq_left rfl, ite_eq_left rfl]
            · have hne : k' / 2 ≠ k / 2 := by omega
              rw [ite_eq_right hne, ite_eq_right heq]


/-- The instances grouped by constant, each group in list order. -/
def instIndex (l : List (CId × Levels × Shape)) : NatMap (List (Levels × Shape)) :=
  l.foldr (fun e m => m.insert e.1 ((e.2.1, e.2.2) :: m.getD e.1 [])) .empty

/-- `instsOf`, read from an index. -/
def instsAt (m : NatMap (List (Levels × Shape))) (c : CId) (ls : Levels) : List Shape :=
  (m.getD c []).filterMap fun e => if e.1 = ls then some e.2 else none

theorem instsAt_instIndex :
    ∀ (l : List (CId × Levels × Shape)) (c : CId) (ls : Levels),
      instsAt (instIndex l) c ls = instsOf l c ls
  | [], c, ls => by simp [instsAt, instIndex, NatMap.getD, NatMap.empty, NatMap.get?, instsOf]
  | (c', ls', σ) :: l, c, ls => by
    have ih := instsAt_instIndex l c ls
    have hidx : instIndex ((c', ls', σ) :: l)
        = (instIndex l).insert c' ((ls', σ) :: (instIndex l).getD c' []) := rfl
    unfold instsAt NatMap.getD at ih ⊢
    rw [hidx, NatMap.insert, get?_setF_cf _ _ _ _ _ (Nat.lt_succ_self _)]
    unfold instsOf
    by_cases hc : c = c'
    · subst hc
      rw [ite_eq_left rfl, Option.getD_some, List.filterMap_cons]
      by_cases hl : ls' = ls
      · rw [ite_eq_left hl, ite_eq_left ⟨rfl, hl⟩]
        exact congrArg _ ih
      · rw [ite_eq_right hl, ite_eq_right (fun h => hl h.2)]
        exact ih
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1.symm)]
      exact ih

/-- `synth` with the instance lookup `look`. -/
def synthL (look : CId → Levels → List Shape) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    List Shape → Term → Exp → List Shape
  | Γ, .var i, _ => ((Γ[i]?).toList).flatMap parts
  | _, .natLit n, e =>
    .nat :: (match e with
      | .full (.natLt b) => if n < b then [.natLt b] else []
      | _ => [])
  | _, .strLit _, _ => .any :: str.toList.map .data
  | _, .sort _, _ => [.irr]
  | _, .pi _ _ _, _ => [.irr]
  | _, .const c us, _ => (look c (us.map (evalUniv ls))).flatMap parts
  | Γ, .app f a _ r, e =>
    let irr := r.irrAt ls
    let re := readsExp a
    let beta := isBetaLam f
    let asN := if irr || (re && !beta) then [] else synthL look datas lets str ls Γ a .none
    appStep irr re (isLam a) (fun e => synthL look datas lets str ls Γ a e) asN e
      (if beta then
        (if irr then [Shape.irr] else asN).flatMap fun σ =>
          synthL look datas lets str ls Γ f (.dom σ e)
      else synthL look datas lets str ls Γ f (fnExp e))
  | Γ, .lam b _ body, e =>
    match e with
    | .full (.fn σ τ) =>
      if b.propWhen.allowsBeta ls then
        if chkWith (fun e => synthL look datas lets str ls (σ :: Γ) body e) (isLam body) τ then
          [.fn σ τ]
        else []
      else []
    | .dom σ rest =>
      if b.propWhen.allowsBeta ls then
        (synthL look datas lets str ls (σ :: Γ) body rest).map fun τ => .fn σ τ
      else []
    | _ => []
  | Γ, .letE _ _ r _ v body, e =>
    if r.irrAt ls then synthL look datas lets str ls (.irr :: Γ) body e
    else
      let direct := (letShapes (synthL look datas lets str ls Γ v .none)).flatMap fun σ =>
        synthL look datas lets str ls (σ :: Γ) body e
      let fromLets := if isLam v then
          if hasLetLam v then
            lets.flatMap fun σ =>
              let bs := synthL look datas lets str ls (σ :: Γ) body e
              if bs.isEmpty then []
              else if chkWith (fun e => synthL look datas lets str ls Γ v e) true σ then bs
              else []
          else
            (letShapes (lets.filter fun σ =>
              chkWith (fun e => synthL look datas lets str ls Γ v e) true σ)).flatMap fun σ =>
              synthL look datas lets str ls (σ :: Γ) body e
        else []
      dedupShapes (direct ++ fromLets)
  | Γ, .proj s i e', _ =>
    dedupShapes (((synthL look datas lets str ls Γ e' .none).flatMap fun σ => projRes datas s i σ).flatMap parts)

theorem synthL_eq {look : CId → Levels → List Shape} {insts : List (CId × Levels × Shape)}
    (hl : ∀ c ls, look c ls = instsOf insts c ls) (datas : List DataDecl) (lets : List Shape)
    (str : Option Nat) (ls : Levels) :
    ∀ (t : Term) (Γ : List Shape) (e : Exp),
      synthL look datas lets str ls Γ t e = synth insts datas lets str ls Γ t e := by
  intro t
  induction t with
  | const c us => intro Γ e; simp [synthL, synth, hl]
  | app f a m r ihf iha =>
    intro Γ e
    rw [synthL.eq_def, synth.eq_def]
    simp only [ihf, iha]
  | lam b d body ihd ihb =>
    intro Γ e
    cases e with
    | full σ => cases σ <;> simp only [synthL, synth, ihb]
    | _ => simp only [synthL, synth, ihb]
  | letE nonDep m r ty v body _ ihv ihb => intro Γ e; simp only [synthL, synth, ihv, ihb]
  | natLit n =>
    intro Γ e
    cases e with
    | full σ => cases σ <;> rfl
    | _ => rfl
  | proj s i e' ih => intro Γ e; simp only [synthL, synth, ih]
  | _ => intro Γ e; simp only [synthL, synth]

/-- `entryOk` with `synth` read through the lookup `look` where it synthesizes a body. -/
def entryOkL (look : CId → Levels → List Shape) (p : Program) (cert : Cert) (c : CId)
    (ls : Levels) (σ : Shape) : Bool :=
  match p.table.resolveOf c with
  | some (.eqn _ body) =>
    chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] body e) (isLam body) σ
  | none =>
    match p.decl? c with
    | some (.defn .defn .safe _ _ v) =>
      chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | some (.defn .opaq .safe _ _ v) =>
      p.table.isOpaqueByValue c &&
        chkWith (fun e => synthL look cert.datas cert.lets cert.str ls [] v e) (isLam v) σ
    | _ => entryOk p cert c ls σ
  | _ => entryOk p cert c ls σ

theorem entryOkL_eq {look : CId → Levels → List Shape} {p : Program} {cert : Cert}
    (hl : ∀ c ls, look c ls = instsOf cert.insts c ls) (c : CId) (ls : Levels) (σ : Shape) :
    entryOkL look p cert c ls σ = entryOk p cert c ls σ := by
  have hs := synthL_eq hl cert.datas cert.lets cert.str ls
  unfold entryOkL
  split
  · rename_i body hres
    simp only [entryOk, hres, hs]
  · rename_i hres
    split
    · rename_i v hd
      simp only [entryOk, hres, hd, hs]
    · rename_i v hd
      simp only [entryOk, hres, hd, hs]
    · rfl
  · rfl

/-- `entryOk` through the index of `cert`'s instances. -/
theorem entryOkIdx_eq (p : Program) (cert : Cert) (c : CId) (ls : Levels) (σ : Shape) :
    entryOkL (instsAt (instIndex cert.insts)) p cert c ls σ = entryOk p cert c ls σ :=
  entryOkL_eq (instsAt_instIndex cert.insts) c ls σ

end IxCC.SrcShape
