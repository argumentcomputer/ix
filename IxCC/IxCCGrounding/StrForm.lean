import IxCCGrounding.StrConv
import IxCCGrounding.WordBridge
import IxCCGrounding.GradedHead
import IxCCGrounding.Apply
import IxCCGrounding.Subst
import IxCCGrounding.Tele

/-! # A checked literal is related to its constructor form (E9)

`strFormB env ks s` (`IxCC.Ground.StrLitB`) checks the cached kernel core's normal form `t` of
the literal `s`: it is `strK ks bs q`, the byte form of exactly `s`'s UTF-8 bytes, its proofs are
proofs, and it is convertible with the literal. In every model of a stored, well-formed
environment the literal and `t` then denote the same graded element (`strConvB_den`), and a
graded constructor application fits its constructor's telescope (`relV_node`), so SrcEval's
constructor form of the literal (`Program.strExpand?`) is related to what the literal denotes
(`strExpand_relV`). -/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width)

universe w

/-! ## The decisions, read -/

theorem coreInferIsB_sound {env : KEnv} (hwf : EnvWF env) {e T : KExpr}
    (he : e.hasFvar = false) (h : coreInferIsB (litCore env) e T = true) :
    Rules.Infer env .full 0 e T := by
  unfold coreInferIsB at h
  split at h
  · rename_i r hrun
    obtain ⟨-, v, hv, F, hF⟩ := (Cached.ssimC rfl env hwf checkFuel).infer
      (Cached.CSOK.empty env) (Cached.RelC.refl e) (Expr.WScoped.of_not_hasFvar he) r.1 r.2 hrun
    have hT : r.1 = T := beq_iff_eq.mp h
    rw [← hT, show r.1 = v from hv.1]
    exact Rules.inferTypeCore_bridge hF
  · cases h

theorem strShapeB_sound {core : Cached.CoreFnsI .anon} {ks : StrKeys} {s : String} {t : KExpr}
    (h : strShapeB core ks s t = true) :
    ∃ bs q, t = strK ks bs q ∧ bs.map (·.1) = s.toUTF8.toList.map (·.toNat) ∧
      ∀ z ∈ q :: bs.map (·.2), coreProofB core z = true := by
  unfold strShapeB at h
  split at h
  · cases h
  · rename_i bs q _
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨bs, q, h1, h2, h3⟩

theorem strFormB_sound {env : KEnv} {ks : StrKeys} {s : String} (h : strFormB env ks s = true) :
    ∃ t, strShapeB (litCore env) ks s t = true ∧ strConvB env s t = true := by
  unfold strFormB at h
  split at h
  · cases h
  · rename_i t _
    simp only [Bool.and_eq_true] at h
    exact ⟨t, h⟩

theorem neverTeleB_sound : ∀ (n : Nat) (T : KExpr), neverTeleB n T = true →
    ∃ bs C, T = piTele bs C ∧ (∀ bm ∈ bs, bm.2.pw = .never) ∧ bs.length = n
  | 0, T, _ => ⟨[], T, rfl, by simp, rfl⟩
  | n + 1, T, h => by
    cases T with
    | forallE A b m =>
      simp only [neverTeleB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨bs, C, rfl, hn, hl⟩ := neverTeleB_sound n b h.2
      refine ⟨(A, m) :: bs, C, rfl, ?_, by simp [hl]⟩
      intro bm hbm
      simp only [List.mem_cons] at hbm
      rcases hbm with rfl | hbm
      · exact h.1
      · exact hn bm hbm
    | _ => simp [neverTeleB] at h

theorem ctorTeleB_sound {env : KEnv} {k : KKey} {np nf : Nat} {lps : List LevelParam}
    (h : ctorTeleB env k np nf lps = true) :
    ∃ cv, env.find? k = some (.ctorInfo cv np nf) ∧ cv.levelParams = lps ∧
      ∃ bs C, cv.type = piTele bs C ∧ (∀ bm ∈ bs, bm.2.pw = .never) ∧ bs.length = np + nf := by
  unfold ctorTeleB at h
  split at h
  · rename_i cv np' nf' hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hl⟩, ht⟩ := h
    exact ⟨cv, hf, hl, neverTeleB_sound _ _ ht⟩
  · cases h

/-- **A pin of E9's constructor form, stored**: in `S`, at the level parameters `lpsOf` gives it
(none, or one), a constructor of `np` parameters and `nf` fields with a `never` telescope. -/
def PinStored (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat) (S : CId → Prop) (c : CId)
    (np nf : Nat) : Prop :=
  S c ∧ ∃ cv, env.find? (κ c) = some (.ctorInfo cv np nf) ∧ cv.levelParams = lpsOf c ∧
    ∃ bs C, cv.type = piTele bs C ∧ (∀ bm ∈ bs, bm.2.pw = .never) ∧ bs.length = np + nf

/-- **The pins of E9's constructor form**, where all are present: the monomorphic ones without
level parameters, `Array.mk`, `List.nil` and `List.cons` with one. -/
def StrPinsOk (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) : Prop :=
  ∀ cs cb cU cB cF ca cn cc, p.known.stringOfByteArray = some cs → p.known.byteArrayMk = some cb →
    p.wordCtor? .w8 = some cU → p.known.bitVecOfFin = some cB → p.known.finMk = some cF →
    p.known.arrayMk = some ca → p.known.listNil = some cn → p.known.listCons = some cc →
    (lpsOf cs = [] ∧ PinStored env κ lpsOf S cs 0 2) ∧
    (lpsOf cb = [] ∧ PinStored env κ lpsOf S cb 0 1) ∧
    (lpsOf cU = [] ∧ PinStored env κ lpsOf S cU 0 1) ∧
    (lpsOf cB = [] ∧ PinStored env κ lpsOf S cB 1 1) ∧
    (lpsOf cF = [] ∧ PinStored env κ lpsOf S cF 1 2) ∧
    ((lpsOf ca).length = 1 ∧ PinStored env κ lpsOf S ca 1 1) ∧
    ((lpsOf cn).length = 1 ∧ PinStored env κ lpsOf S cn 1 0) ∧
    ((lpsOf cc).length = 1 ∧ PinStored env κ lpsOf S cc 1 2)

theorem strPinsB_sound {p : Program} {env : KEnv} {κ : CId → KKey} {lpsOf : CId → List Nat}
    {Sl : List CId} (h : strPinsB p env κ lpsOf Sl = true) : StrPinsOk p env κ lpsOf (· ∈ Sl) := by
  intro cs cb cU cB cF ca cn cc h1 h2 h3 h4 h5 h6 h7 h8
  simp only [strPinsB, h1, h2, h3, h4, h5, h6, h7, h8, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have mono : ∀ {c np nf}, ((c ∈ Sl ∧ lpsOf c = []) ∧ ctorTeleB env (κ c) np nf [] = true) →
      lpsOf c = [] ∧ PinStored env κ lpsOf (· ∈ Sl) c np nf := by
    intro c np nf ⟨⟨hS, hl⟩, ht⟩
    obtain ⟨cv, hf, hlp, hte⟩ := ctorTeleB_sound ht
    exact ⟨hl, hS, cv, hf, by rw [hlp, hl], hte⟩
  have poly : ∀ {c np nf}, ((c ∈ Sl ∧ (lpsOf c).length = 1) ∧
      ctorTeleB env (κ c) np nf (lpsOf c) = true) →
      (lpsOf c).length = 1 ∧ PinStored env κ lpsOf (· ∈ Sl) c np nf := by
    intro c np nf ⟨⟨hS, hl⟩, ht⟩
    obtain ⟨cv, hf, hlp, hte⟩ := ctorTeleB_sound ht
    exact ⟨hl, hS, cv, hf, hlp, hte⟩
  obtain ⟨⟨g1, g2, g3, g4, g5⟩, k1, k2, k3⟩ := h
  exact ⟨mono g1, mono g2, mono g3, mono g4, mono g5, poly k1, poly k2, poly k3⟩

section Model

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A closed graded open reading is a graded reading. -/
theorem gradedBy_den_of_O {cval : KKey → (LevelParam → Nat) → V} {φ : LevelParam → Nat}
    {σ : Nat → V} : ∀ {e : KExpr} {ρ : BVarIdx → V}, e.hasFvar = false →
      GradedBy (DenotesO cval env φ σ) ρ e → GradedBy (Denotes cval env φ) ρ e := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro ρ hf h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [GradedBy] at h ⊢
    obtain ⟨hgf, hga, r, A, F, X, B, hF, hX, hm, hx, h0⟩ := h
    exact ⟨ihf hf.1 hgf, iha hf.2 hga, r, A, F, X, B, hF.to_denotes hf.1, hX.to_denotes hf.2, hm,
      hx, h0⟩
  | lam ty b m ihty ihb =>
    intro ρ hf h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [GradedBy] at h ⊢
    exact ⟨ihty hf.1 h.1, fun A hA x hx => ihb hf.2 (h.2 A (DenotesO.of_denotes hA) x hx)⟩
  | forallE ty b m ihty ihb =>
    intro ρ hf h
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hf
    simp only [GradedBy] at h ⊢
    exact ⟨ihty hf.1 h.1, fun A hA x hx => ihb hf.2 (h.2 A (DenotesO.of_denotes hA) x hx)⟩
  | proj s i e ih =>
    intro ρ hf h
    simp only [GradedBy] at h ⊢
    exact ih hf h
  | bvar _ => intro _ _ _; exact True.intro
  | fvar _ _ => intro _ _ _; exact True.intro
  | sort _ => intro _ _ _; exact True.intro
  | const _ _ => intro _ _ _; exact True.intro
  | letE _ _ _ _ _ => intro _ _ _; exact True.intro
  | lit _ => intro _ _ _; exact True.intro

/-- **A checked proof denotes the proof point**: its type is inferred, and has type `Prop`. -/
theorem coreProofB_pt (hse : Open.StoredEnv env) (hwf : EnvWF env) {z : KExpr}
    (h : coreProofB (litCore env) z = true) (M : Model V env) (φ : LevelParam → Nat)
    (σ : Nat → V) {v : V} (hv : Open.Den M φ σ z v) : v = pt := by
  unfold coreProofB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hz, hzb⟩, h⟩ := h
  split at h
  · rename_i r hrun
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hP, hPb⟩, hPs⟩ := h
    obtain ⟨-, v', hv', F, hF⟩ := (Cached.ssimC rfl env hwf checkFuel).infer
      (Cached.CSOK.empty env) (Cached.RelC.refl z) (Expr.WScoped.of_not_hasFvar hz) r.1 r.2 hrun
    have hi : Rules.Infer env .full 0 z r.1 := by
      rw [show r.1 = v' from hv'.1]
      exact Rules.inferTypeCore_bridge hF
    have hi2 := coreInferIsB_sound hwf hP hPs
    obtain ⟨-, -, k1⟩ := Open.infer_sound (M := M) hse (φ := φ) hi (frame_of_closed hz hzb)
    obtain ⟨-, -, k2⟩ := Open.infer_sound (M := M) hse (φ := φ) hi2 (frame_of_closed hP hPb)
    obtain ⟨v1, T1, hv1, -, hT1, -, hm1⟩ := k1 σ (ctx_of_closed hz)
    obtain ⟨w', U, hw, -, hU, -, hm2⟩ := k2 σ (ctx_of_closed hP)
    cases hU
    obtain rfl := DenotesO.functional hw hT1
    obtain rfl := DenotesO.functional hv hv1
    exact mem_univ_zero hm2 hm1
  · cases h

variable {md : Bool} {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

/-- **A graded constructor application is related to its constructor value**: the arguments fit
the constructor's `never` telescope (`fits_of_spineMem`, the spine's memberships from the
grading), its parameters related to the value's parameter slots and its fields to its fields. -/
theorem relV_node {c : CId} {cv : ConstantVal .anon} {np nf : Nat} {us : List Level}
    {ls : Levels} {ps : List Slot} {fs : List Value} {args : List KExpr} {X : V}
    {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    (hS : S c) (hf : env.find? (κ c) = some (.ctorInfo cv np nf))
    (hus : us.length = cv.levelParams.length)
    (hlv : LvAt (Level.substFn φ cv.levelParams us) (lpsOf c) ls)
    (hok : lpsOf c = [] ∨ Ok c ls)
    (htele : ∃ bs C, cv.type = piTele bs C ∧ (∀ bm ∈ bs, bm.2.pw = .never) ∧ bs.length = np + nf)
    (hlen : args.length = np + nf)
    (hg : GradedBy (Denotes M.cval env φ) ρ (Expr.mkAppN (.const (κ c) us) args))
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ c) us) args) X)
    (hrel : ∀ xs, DenotesList M.cval env φ ρ args xs →
      RelSlotsS md M p κ lpsOf S Ok ps (xs.take np) ∧ RelVsS md M p κ lpsOf S Ok fs (xs.drop np)) :
    RelVS md M p κ lpsOf S Ok (.con c ls ps fs) X := by
  obtain ⟨F, xs, hF, hxs, rfl⟩ := (den_mkAppN args).mp hX
  have hk : Denotes M.cval env φ ρ (.const (κ c) us)
      (M.cval (κ c) (Level.substFn φ cv.levelParams us)) := .const hf hus
  obtain rfl := Denotes_functional hF hk
  have hsp := spineMem_of_graded M args hg hk hxs
  obtain ⟨T, hT, hm⟩ := mem_key M hf (Level.substFn φ cv.levelParams us) (fun _ => empty)
  obtain ⟨bs, C, hty, hnv, hbl⟩ := htele
  have hxl := denotesList_length hxs
  change Denotes M.cval env _ _ cv.type T at hT
  rw [hty] at hT
  obtain ⟨hfit, -⟩ := fits_of_spineMem M bs C hT hm hsp (by omega)
    (fun bm hbm => never_regime (hnv bm hbm))
  rw [← hty, ← List.take_append_drop np xs] at hfit
  obtain ⟨hps, hfs⟩ := hrel xs hxs
  have h := RelVS.con (strict := md) (M := M) (p := p) (κ := κ) (lpsOf := lpsOf) (S := S)
    (Ok := Ok)
    (ls := ls) (ps := ps) (fs := fs) hS hlv hf
    (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega) hps hfs
    hfit hok
  rwa [List.take_append_drop] at h

/-- `relV_node` at a constructor without level parameters. -/
theorem relV_mono {c : CId} {np nf : Nat} {ps : List Slot} {fs : List Value} {args : List KExpr}
    {X : V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    (hc : lpsOf c = [] ∧ PinStored env κ lpsOf S c np nf) (hlen : args.length = np + nf)
    (hg : GradedBy (Denotes M.cval env φ) ρ (Expr.mkAppN (.const (κ c) []) args))
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ c) []) args) X)
    (hrel : ∀ xs, DenotesList M.cval env φ ρ args xs →
      RelSlotsS md M p κ lpsOf S Ok ps (xs.take np) ∧ RelVsS md M p κ lpsOf S Ok fs (xs.drop np)) :
    RelVS md M p κ lpsOf S Ok (.con c [] ps fs) X := by
  obtain ⟨hl, hS, cv, hf, hlp, htele⟩ := hc
  refine relV_node hS hf (by rw [hlp, hl]; rfl) ?_ (.inl hl) htele hlen hg hX hrel
  rw [hl]
  intro i q h
  simp at h

/-- `relV_node` at a constructor of one level parameter, applied at level `0`. -/
theorem relV_poly {c : CId} {np nf : Nat} {ps : List Slot} {fs : List Value} {args : List KExpr}
    {X : V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    (hc : (lpsOf c).length = 1 ∧ PinStored env κ lpsOf S c np nf) (hok : Ok c [0])
    (hlen : args.length = np + nf)
    (hg : GradedBy (Denotes M.cval env φ) ρ (Expr.mkAppN (.const (κ c) [.zero]) args))
    (hX : Denotes M.cval env φ ρ (Expr.mkAppN (.const (κ c) [.zero]) args) X)
    (hrel : ∀ xs, DenotesList M.cval env φ ρ args xs →
      RelSlotsS md M p κ lpsOf S Ok ps (xs.take np) ∧ RelVsS md M p κ lpsOf S Ok fs (xs.drop np)) :
    RelVS md M p κ lpsOf S Ok (.con c [0] ps fs) X := by
  obtain ⟨hl, hS, cv, hf, hlp, htele⟩ := hc
  refine relV_node hS hf (by rw [hlp, hl]; rfl) ?_ (.inr hok) htele hlen hg hX hrel
  rw [hlp]
  match lpsOf c, hl with
  | [u], _ =>
    intro i q h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [Level.substFn] <;> rfl
    | succ i => simp at h

/-- A byte of a literal's constructor form (E9's `mkWord? .w8`). -/
def byteV (cU cB cF : CId) (n : Nat) : Value :=
  .con cU [] [] [.con cB [] [.val (.lit 8)]
    [.con cF [] [.val (.lit 256)] [.lit n, .irr none [] []]]]

/-- **A byte's tower is related to what its kernel tower denotes**, its proof denoting the proof
point. -/
theorem relV_byte {ks : StrKeys} {cU cB cF : CId}
    (hU : lpsOf cU = [] ∧ PinStored env κ lpsOf S cU 0 1)
    (hB : lpsOf cB = [] ∧ PinStored env κ lpsOf S cB 1 1)
    (hF : lpsOf cF = [] ∧ PinStored env κ lpsOf S cF 1 2)
    (hku : ks.wu = κ cU) (hkb : ks.wb = κ cB) (hkf : ks.wf = κ cF)
    {n : Nat} {z : KExpr} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {X : V}
    (hg : GradedBy (Denotes M.cval env φ) ρ (byteK ks n z))
    (hX : Denotes M.cval env φ ρ (byteK ks n z) X)
    (hz : ∀ Z, Denotes M.cval env φ ρ z Z → Z = pt) :
    RelVS md M p κ lpsOf S Ok (byteV cU cB cF n) X := by
  simp only [byteK, hku, hkb, hkf] at hg hX
  refine relV_mono hU (args := [_]) rfl hg hX fun xs hxs => ?_
  cases hxs with
  | cons hA hnil =>
    cases hnil
    refine ⟨.nil, .cons ?_ .nil⟩
    have hg1 := (gradedBy_app hg).2
    refine relV_mono hB (args := [_, _]) rfl hg1 hA fun ys hys => ?_
    cases hys with
    | cons h8 hys =>
      cases hys with
      | cons hA2 hnil2 =>
        cases hnil2
        refine ⟨.cons (.val (.lit h8)) .nil, .cons ?_ .nil⟩
        have hg2 := (gradedBy_app hg1).2
        refine relV_mono hF (args := [_, _, _]) rfl hg2 hA2 fun zs hzs => ?_
        cases hzs with
        | cons h256 hzs =>
          cases hzs with
          | cons hn hzs =>
            cases hzs with
            | cons hZ hnil3 =>
              cases hnil3
              rw [hz _ hZ]
              exact ⟨.cons (.val (.lit h256)) .nil, .cons (.lit hn) (.cons .irrNone .nil)⟩

/-- **A literal's byte list is related to what its kernel list denotes.** -/
theorem relV_byteList {ks : StrKeys} {cU cB cF cn cc : CId} {u8 : CId}
    (hU : lpsOf cU = [] ∧ PinStored env κ lpsOf S cU 0 1)
    (hB : lpsOf cB = [] ∧ PinStored env κ lpsOf S cB 1 1)
    (hF : lpsOf cF = [] ∧ PinStored env κ lpsOf S cF 1 2)
    (hN : (lpsOf cn).length = 1 ∧ PinStored env κ lpsOf S cn 1 0)
    (hC : (lpsOf cc).length = 1 ∧ PinStored env κ lpsOf S cc 1 2)
    (hokn : Ok cn [0]) (hokc : Ok cc [0])
    (hku : ks.wu = κ cU) (hkb : ks.wb = κ cB) (hkf : ks.wf = κ cF)
    (hkn : ks.nil = κ cn) (hkc : ks.cons = κ cc)
    (hpn : p.known.listNil = some cn) (hpc : p.known.listCons = some cc)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
    ∀ (bs : List (Nat × KExpr)) {X : V} {l : Value},
      (∀ b ∈ bs, ∀ Z, Denotes M.cval env φ ρ b.2 Z → Z = pt) →
      GradedBy (Denotes M.cval env φ) ρ (byteListK ks (bs.map fun b => byteK ks b.1 b.2)) →
      Denotes M.cval env φ ρ (byteListK ks (bs.map fun b => byteK ks b.1 b.2)) X →
      p.mkList? (.val (.irr (some (.const u8 [])) [] [])) (bs.map fun b => byteV cU cB cF b.1) =
        some l →
      RelVS md M p κ lpsOf S Ok l X
  | [], X, l, _, hg, hX, hl => by
    simp only [List.map_nil, byteListK, hkn] at hg hX
    simp [Program.mkList?, hpn] at hl
    subst hl
    refine relV_poly hN hokn (args := [_]) rfl hg hX fun xs hxs => ?_
    cases hxs with
    | cons hA hnil =>
      cases hnil
      exact ⟨.cons (.val (.irrDen hA)) .nil, .nil⟩
  | b :: bs, X, l, hz, hg, hX, hl => by
    simp only [List.map_cons, byteListK, hkc] at hg hX
    simp only [List.map_cons, Program.mkList?, hpc, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hl
    obtain ⟨tl, htl, rfl⟩ := hl
    refine relV_poly hC hokc (args := [_, _, _]) rfl hg hX fun xs hxs => ?_
    cases hxs with
    | cons hA hxs =>
      cases hxs with
      | cons hb hxs =>
        cases hxs with
        | cons htlX hnil =>
          cases hnil
          refine ⟨.cons (.val (.irrDen hA)) .nil, .cons ?_ (.cons ?_ .nil)⟩
          · exact relV_byte hU hB hF hku hkb hkf (gradedBy_app (gradedBy_app hg).1).2 hb
              (hz b (by simp))
          · exact relV_byteList hU hB hF hN hC hokn hokc hku hkb hkf hkn hkc hpn hpc bs
              (fun b' hb' => hz b' (by simp [hb'])) (gradedBy_app hg).2 htlX htl

theorem mapM_some_eq {α β : Type} (f : α → Option β) (g : α → β) (h : ∀ a, f a = some (g a)) :
    ∀ l : List α, l.mapM f = some (l.map g)
  | [] => by simp
  | a :: l => by simp [h, mapM_some_eq f g h l]

theorem mkList?_some {cn cc : CId} (hpn : p.known.listNil = some cn)
    (hpc : p.known.listCons = some cc) (sα : Slot) : ∀ vs, ∃ l, p.mkList? sα vs = some l
  | [] => ⟨.con cn [0] [sα] [], by simp [Program.mkList?, hpn]⟩
  | v :: vs => by
    obtain ⟨tl, htl⟩ := mkList?_some hpn hpc sα vs
    exact ⟨.con cc [0] [sα] [v, tl], by simp [Program.mkList?, hpc, htl]⟩

theorem mkWord?_w8 {cU cB cF : CId} (hU : p.wordCtor? .w8 = some cU)
    (hB : p.known.bitVecOfFin = some cB) (hF : p.known.finMk = some cF) (n : Nat) :
    p.mkWord? .w8 n = some (byteV cU cB cF n) := by
  simp [Program.mkWord?, hU, hB, hF, byteV, Width.bits, Width.size]

theorem strKeys?_some {ks : StrKeys} (h : strKeys? p κ = some ks) :
    ∃ cs cb ca cn cc cu8 cU cB cF,
      p.known.stringOfByteArray = some cs ∧ p.known.byteArrayMk = some cb ∧
      p.known.arrayMk = some ca ∧ p.known.listNil = some cn ∧ p.known.listCons = some cc ∧
      p.known.uint8 = some cu8 ∧ p.wordCtor? .w8 = some cU ∧ p.known.bitVecOfFin = some cB ∧
      p.known.finMk = some cF ∧
      ks = ⟨κ cs, κ cb, κ ca, κ cn, κ cc, κ cu8, κ cU, κ cB, κ cF⟩ := by
  simp only [strKeys?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨cs, h1, cb, h2, ca, h3, cn, h4, cc, h5, cu8, h6, cU, h7, cB, h8, cF, h9, rfl⟩ := h
  exact ⟨cs, cb, ca, cn, cc, cu8, cU, cB, cF, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩

/-- **E9 at a checked literal**: where the program's pins of its constructor form are stored
(`StrPinsOk`) and the polymorphic ones admitted at level `0`, a literal whose byte form the
cached core checked (`strFormB`) has a constructor form related to what the literal denotes. -/
theorem strExpand_relV (hse : Open.StoredEnv env) (hwf : EnvWF env)
    (hpins : StrPinsOk p env κ lpsOf S) {ks : StrKeys} (hks : strKeys? p κ = some ks)
    (hok : ∀ c, p.known.arrayMk = some c ∨ p.known.listNil = some c ∨
      p.known.listCons = some c → Ok c [0])
    {s : String} (h : strFormB env ks s = true) {φ : LevelParam → Nat} {ρ : BVarIdx → V} {X : V}
    (hX : Denotes M.cval env φ ρ (.lit (.strVal s)) X) {e : Value}
    (he : p.strExpand? s = some e) : RelVS md M p κ lpsOf S Ok e X := by
  obtain ⟨cs, cb, ca, cn, cc, cu8, cU, cB, cF, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩ :=
    strKeys?_some hks
  obtain ⟨PS, PB, PU, PBv, PF, PA, PN, PC⟩ := hpins cs cb cU cB cF ca cn cc h1 h2 h7 h8 h9 h3 h4 h5
  obtain ⟨t, hshape, hconv⟩ := strFormB_sound h
  obtain ⟨bs, q, rfl, hbytes, hproofs⟩ := strShapeB_sound hshape
  obtain ⟨ht, -, -, -, -⟩ := strConvB_sound hwf hconv
  obtain ⟨v, hlv, htv, hgt⟩ := strConvB_den hse hwf hconv M φ (fun _ => empty)
  have hX0 : Denotes M.cval env φ Open.ρ₀ (.lit (.strVal s)) X := den_closed rfl hX
  obtain rfl := Denotes_functional hX0 (hlv.to_denotes rfl)
  have htd := htv.to_denotes ht
  have hgd := gradedBy_den_of_O ht hgt
  have hpt : ∀ z ∈ q :: bs.map (·.2), ∀ Z, Denotes M.cval env φ Open.ρ₀ z Z → Z = pt :=
    fun z hz Z hZ => coreProofB_pt hse hwf (hproofs z hz) M φ (fun _ => empty)
      (DenotesO.of_denotes hZ)
  let sα : Slot := .val (.irr (some (.const cu8 [])) [] [])
  obtain ⟨l, hl⟩ := mkList?_some h4 h5 sα (bs.map fun b => byteV cU cB cF b.1)
  have hmap : s.toUTF8.toList.mapM (fun b => p.mkWord? .w8 b.toNat) =
      some (bs.map fun b => byteV cU cB cF b.1) := by
    rw [mapM_some_eq _ (fun b => byteV cU cB cF b.toNat) (fun b => mkWord?_w8 h7 h8 h9 b.toNat)]
    congr 1
    calc s.toUTF8.toList.map (fun b => byteV cU cB cF b.toNat)
        = (s.toUTF8.toList.map (·.toNat)).map (byteV cU cB cF) := by rw [List.map_map]; rfl
      _ = (bs.map (·.1)).map (byteV cU cB cF) := by rw [hbytes]
      _ = bs.map (fun b => byteV cU cB cF b.1) := by rw [List.map_map]; rfl
  have hE : p.strExpand? s =
      some (.con cs [] [] [.con cb [] [] [.con ca [0] [sα] [l]], .irr none [] []]) := by
    rw [Program.strExpand?, Program.strBytes?, h1, h2, h6, hmap]
    simp [Program.mkArray?, h3, hl, sα]
  rw [hE, Option.some.injEq] at he
  subst he
  simp only [strK] at hgd htd
  refine relV_mono PS (args := [_, _]) rfl hgd htd fun xs hxs => ?_
  cases hxs with
  | cons hba hxs =>
    cases hxs with
    | cons hq hnil =>
      cases hnil
      rw [hpt q (by simp) _ hq]
      refine ⟨.nil, .cons ?_ (.cons .irrNone .nil)⟩
      have hg1 := (gradedBy_app (gradedBy_app hgd).1).2
      refine relV_mono PB (args := [_]) rfl hg1 hba fun ys hys => ?_
      cases hys with
      | cons harr hnil2 =>
        cases hnil2
        refine ⟨.nil, .cons ?_ .nil⟩
        have hg2 := (gradedBy_app hg1).2
        refine relV_poly PA (hok ca (.inl h3)) (args := [_, _]) rfl hg2 harr fun zs hzs => ?_
        cases hzs with
        | cons hA hzs =>
          cases hzs with
          | cons hL hnil3 =>
            cases hnil3
            exact ⟨.cons (.val (.irrDen hA)) .nil,
              .cons (relV_byteList PU PBv PF PN PC (hok cn (.inr (.inl h4)))
                (hok cc (.inr (.inr h5))) rfl rfl rfl rfl rfl h4 h5 bs
                (fun b hb => hpt b.2 (List.mem_cons_of_mem _ (List.mem_map_of_mem hb)))
                (gradedBy_app hg2).2 hL hl) .nil⟩

/-- **A closure's literals, checked**: E9's meaning at each, where the polymorphic pins of its
constructor form are admitted at level `0`. -/
theorem strLitsB_sound {Sl : List CId} (h : strLitsB p env κ lpsOf Sl = true)
    (hok : closureStrs p Sl ≠ [] → ∀ c, p.known.arrayMk = some c ∨ p.known.listNil = some c ∨
      p.known.listCons = some c → Ok c [0]) :
    ∀ s, ClosureLit p (· ∈ Sl) s → StrFactS md M p κ lpsOf (· ∈ Sl) Ok s := by
  intro s hs φ ρ X hX e he
  have hmem : s ∈ closureStrs p Sl := mem_closureStrs hs
  have hne : closureStrs p Sl ≠ [] := List.ne_nil_of_mem hmem
  unfold strLitsB at h
  rcases hc : closureStrs p Sl with _ | ⟨l0, ls0⟩
  · exact absurd hc hne
  rcases hk : strKeys? p κ with _ | ks
  · rw [hc, hk] at h
    have hn : p.known.stringOfByteArray = none := by simpa using h
    rw [Program.strExpand?_none hn] at he
    cases he
  · rw [hc, hk] at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨hse, hwf⟩, hp⟩, hall⟩ := h
    exact strExpand_relV (storedEnvB_sound hse) (envWFB_sound hwf) (strPinsB_sound hp) hk
      (hok hne) (hall s (hc ▸ hmem)) hX he

end Model

end IxCC.Grounding
