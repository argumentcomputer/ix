import IxCC.Shape.Src.Judgment
import IxCC.Shape.Src.CheckCore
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

theorem isLam_eq {t : Term} (h : isLam t = true) : ∃ b d body, t = .lam b d body := by
  cases t with
  | lam b d body => exact ⟨b, d, body, rfl⟩
  | _ => simp [isLam] at h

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

theorem mem_letShapes {xs : List Shape} {σ : Shape} (h : σ ∈ letShapes xs) : σ ∈ xs :=
  mem_of_mem_dedupShapes (List.mem_filter.1 h).1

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

/-! ## Special heads -/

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

theorem isOrdinary_sound {k : Option RecKind} (h : isOrdinary k = true) : k = some .ordinary := by
  cases k with
  | none => simp [isOrdinary] at h
  | some kind =>
    cases kind with
    | ordinary => rfl
    | subsingleton _ _ => simp [isOrdinary] at h
    | empty => simp [isOrdinary] at h

theorem predOk_sound {p : Program} {cert : Cert} {op : PrimOp} {σ : Shape} {ls : Levels}
    (hp : op.isPredicate = true) (h : predOk p cert op σ = true) :
    ∃ σs τ, HeadOk p cert.sig (.prim op) ls σs τ ∧ σ = arrows σs τ := by
  obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hB, hσ⟩, ht⟩, hf⟩ := he
  obtain ⟨t, htm, ht'⟩ := List.mem_map.1 ht
  obtain ⟨f, hfm, hf'⟩ := List.mem_map.1 hf
  exact ⟨_, _, .pred op ls B t f cs hp ht'.symm hf'.symm hB htm hfm, hσ⟩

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

end IxCC.SrcShape
