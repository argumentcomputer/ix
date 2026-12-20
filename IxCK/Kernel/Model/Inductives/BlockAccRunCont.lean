module

public import IxCK.Kernel.Model.Inductives.PosDerivAcc
import IxCK.Kernel.Model.Inductives.PosDerivShape
import IxCK.Kernel.Model.Inductives.LfpCover
public import IxCK.Kernel.Model.Inductives.BlockPosRun
public import IxCK.Kernel.Model.Cover
import IxCK.Kernel.Verify.Denote.IndFrame
import IxCK.Kernel.Model.Rules.Inputs

public import IxCK.Kernel.Model.Annot.EnvModelM

public section

/-!
# Accessibility from the install's positivity derivation

The block step of (W) by accessibility, read off the positivity run's
declarative derivation: at a uniform block's install every
member constructor's field telescope is accessible along the
accessibility relation at the hole frame (`blockCtorAcc_of_walk`, from
the constructor's DERIVATION, `memberCtorD_acc`), which
`LfpDatum.fitAcc_holeOp` turns into the hole fit's accessibility with
one bound, of the level at a `Type`-valued block (`blockAccTuple_of_run`,
`blockAcc_of_run`, the form the constructors' stage reads).  At every
level.
The container rules read coverage at the walk's carrier and the walk
context's sort (`ContOk`).
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal CheckM NestCtx NestHole NestFieldKind BlockParts
  BlockShape instPisWith nestHoles openPisAtFvars NestCtorNf MemberCtorD NestFieldKind PosTree)

universe w

variable {V : Type w} [SetTheory V]

/-! ## One constructor -/

/-- **A member constructor's field telescope is accessible along the
accessibility relation at the hole frame**, at every level, with
bounds reading only the agreeing positions, its ordinary fields' readings
likewise, and its result indices alike at any two hole frames — the
premises `LfpDatum.fitAcc_holeOp` asks of one constructor.  From the
derivation (`memberCtorD_acc`, the container rules under `hcovk`), its
U2 typing, the datum's reading facts and grading, and U4. -/
theorem blockCtorAcc_of_walk {env : (Env md)} {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env)
    {ψ : LevelParam → Nat} (hin : ∀ ψ, Rules.RulesInputs V mp.base2 ψ) {O : RulesOps md}
    {Rc : NestCtorNf md → Prop}
    {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mp.base2 d lps cvTas p₁ isRec)
    {p : BlockParts md} (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hnIdxs : p.nIdxs = d.nIdxs) (hk : d.k = d.memberNames.length)
    {cvTa0 : (ConstantVal md)} {fvsP : List (Expr md)} {rest : (Expr md)} {holes : List (Expr md)}
    (hcv0 : cvTas.head? = some cvTa0)
    (hop0 : openPisAtFvars p.nP cvTa0.type 0 = some (fvsP, rest))
    (hholes : nestHoles (p.nestCtx fvsP env.find?) = some holes)
    {c j : Nat} {cA : (ConstantVal md) × Nat} (hcj : (d.ctorsM c)[j]? = some cA)
    (hCf : cA.1.type.hasFvar = false) (hCb : cA.1.type.looseBVarsBounded 0 = true)
    {crest : (Expr md)}
    (hcrest : Ix.Kernel.nestCrest (p.nestCtx fvsP env.find?).names (p.lps.map .param) fvsP holes
      cA.1.type = some crest)
    {tyN : (Expr md)}
    {ksD : List NestFieldKind} {ts : List (PosTree md)}
    (hd : MemberCtorD (Ix.Kernel.opsJ O.ops) env (p.nestCtx fvsP env.find?) Rc cA.2 crest
      ksD tyN ts)
    (hcovk : (∃ k ∈ ksD, k.flat = false) →
      ContOk mp ψ (d.w ψ) (p.nestCtx fvsP env.find?))
    {ty : (Expr md)} (hinf : O.ops.inferType env
      ((p.nestCtx fvsP env.find?).hiAt 0) crest = .ok ty)
    (hnf : d.nfFF c j = tyN)
    {ρp : Nat → V} (hs : Sat V (d.params ψ).reverse ρp)
    (hG : ∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
      FieldsOkB (d.w ψ) (d.toLfp.frame ψ ρp X) (d.absF ψ c j)) :
    ∃ (ord : Nat → Bool) (Af : Nat → (Nat → V) → V),
      TeleAccP (d.w ψ) Af 0 (d.toLfp.MemberQ ψ) (d.toLfp.accRel ψ ρp) (d.absF ψ c j) ∧
      (∀ l τ τ', TAgr d.k ord l τ τ' → Af l τ = Af l τ') ∧
      (∀ (i : Nat) (G : AnnotTerm), (d.absF ψ c j)[i]? = some G → ord i = true →
        ∀ τ τ', TAgr d.k ord i τ τ' → interp V τ G = interp V τ' G) ∧
      (∀ X X', InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
        InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X' →
        ∀ fs, SpineFit (d.toLfp.frame ψ ρp X) (d.absF ψ c j) fs →
          SpineFit (d.toLfp.frame ψ ρp X') (d.absF ψ c j) fs →
          ∀ e ∈ d.absE ψ c j, interp V (consList fs (d.toLfp.frame ψ ρp X)) e
            = interp V (consList fs (d.toLfp.frame ψ ρp X')) e) := by
  obtain ⟨ab, abN, hhi, hca, hNr, hab, habLen, hlabN, hfr, hCP, hgr, hfrN, -, -, hEq,
    hsatFrame⟩ := blockCtorHoleCtx (O := O) hin hN hcore hnames hlps hnP hk hcv0 hop0 hholes hcj
      hCf hCb hcrest hinf hd hnf
  generalize hL : d.holeCtx ψ = L at hCP hgr hEq hsatFrame
  have hcN : (p.nestCtx fvsP env.find?).names = d.memberNames := hnames
  have hcP : (p.nestCtx fvsP env.find?).nP = d.nP := hnP
  have hcI : (p.nestCtx fvsP env.find?).nIdxs = d.nIdxs := hnIdxs
  rw [← hhi] at hca hfr hCP hfrN hNr
  generalize hctx : p.nestCtx fvsP env.find? = ctx at *
  have hcNl : ctx.names.length = d.k := by rw [hcN, hk]
  -- the members' arities
  have har : ∀ t, t < d.k → (d.toLfp.ids t ψ).length = ctx.nIdxs.getD t 0 := by
    intro t ht
    obtain ⟨cvTb, hcvb⟩ : ∃ cvTb, cvTas[t]? = some cvTb :=
      ⟨_, List.getElem?_eq_getElem (by rw [hN.2.2]; exact ht)⟩
    have hFDt := (hcore.1 t cvTb hcvb).2.1
    show (((d.ppsM t ψ).drop d.nP).map (·.2.2)).length = _
    simp only [List.length_map, List.length_drop, hFDt.len ψ, hcI]
    show _ = d.nIdxAt t
    omega
  -- the relation, and the fields' values small
  have hR := holeRelA_accRel (m := mp.base2) hhi hcNl hcP har (hsatFrame ρp hs)
  have hG' : ∀ ρ ρ₀, d.toLfp.accRel ψ ρp ρ ρ₀ → FieldsOkB (d.w ψ) ρ (abN.map (·.2.2)) := by
    rintro _ _ ⟨X, Y, hX, -, rfl, -⟩
    rw [hab]
    exact hG X hX
  have hsm : TeleSmall (d.w ψ) ab.length (d.toLfp.accRel ψ ρp)
      (mkPisAV ab (AnnotTerm.mkAppN (.bvar (cA.2 + (d.k - 1 - c))) (d.absE ψ c j))) := by
    by_cases hw : d.w ψ = 0
    · rw [hw]; exact teleSmall_zero _ _ _
    exact teleSmall_mkPisAV hw ab abN _ L.reverse _ hEq hR.dom fun ρ ρ₀ h => (hG' ρ ρ₀ h).toBound hw
  rw [habLen] at hsm
  -- the derivation
  obtain ⟨nds, cur, hteleD, htyN, hU4, hhead, hok⟩ := hd
  have hPi := memberCtorD_acc (O := O) mp hin hteleD hhead hok hcovk hfr hCP hca hgr hR hsm
  rw [← habLen] at hPi
  obtain ⟨Af, htele, hinv, hQf⟩ := teleAccP_of_piAccThen ab abN _ (ctx.hiAt 0) 0
    (nds.map (·.1)) L.reverse _ (d.toLfp.MemberQ ψ) hEq hR.dom
    (fun ρ ρ₀ h hw => (hG' ρ ρ₀ h).toBound hw)
    (holeQ_top_iff hhi hcNl hcP har) (Nat.le_refl _) hPi
  -- the syntax: the opened normal form, U4
  obtain ⟨xs, rest', hopN, hkl, hnl, hxs⟩ := memberCtorD_open (O := O) mp.base2.wf hfr.2.1 hteleD htyN
  have hU4' : ∀ i, i < cA.2 → (ksD.getD i .ordinary != .ordinary) = true →
      Ix.Kernel.structUsedLater tyN 0 i = false := by
    intro i hi hg
    cases hu : Ix.Kernel.structUsedLater tyN 0 i
    · rfl
    · have := List.any_eq_false.mp hU4 i (List.mem_range.mpr hi)
      simp [hu, -List.getD_eq_getElem?_getD, hg] at this
  obtain ⟨pps, b, hst, -, hppl, hdoms⟩ := denoteMeta_openPis cA.2 hopN hNr
  rw [← hlabN, stripPisAV_mkPisAV] at hst
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hst).symm
  have hxl : xs.length = cA.2 := Ix.Kernel.Verify.openPisAtFvars_length cA.2 hopN
  classical
  let ord : Nat → Bool := fun l => !(ksD.getD l .ordinary != .ordinary)
  refine ⟨ord, fun l => if l < cA.2 then Af l else fun _ => empty, ?_, ?_, ?_, ?_⟩
  · -- the telescope
    rw [← hab]
    refine TeleAccP.congr _ 0 _ _ (fun l' _ hl' => ?_) htele
    have : l' < cA.2 := by simpa [hlabN] using hl'
    simp only [if_pos this]
  · -- the fields' bounds read the agreeing positions
    intro l τ τ' hag
    by_cases hl : l < cA.2
    · simp only [if_pos hl]
      obtain ⟨x, hx⟩ : ∃ x, xs[l]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨k, nd, hkk, hnd, hE, -, -⟩ := hxs l x hx
      have hnd' : (nds.map (·.1))[l]? = some nd := by
        rw [List.getElem?_map]; exact hnd
      have hinvl := hinv l nd (by omega) hnd'
      rw [Nat.zero_add] at hinvl
      refine hinvl τ τ' fun i hi => ?_
      rcases hi with hi | ⟨hlt, hpar⟩
      rotate_left
      · refine (hag i).2 ?_
        rw [hhi, hcP] at hpar
        omega
      obtain ⟨hlt, hocc, hnh⟩ := hi
      by_cases hil : i < l
      · by_cases hoj : ord (l - 1 - i) = true
        · exact (hag i).1 hil hoj
        · exfalso
          have hno : (ksD.getD (l - 1 - i) .ordinary != .ordinary) = true := by
            simpa [ord] using hoj
          have hU := hU4' (l - 1 - i) (by omega) hno
          have hfree := u4_nestOcc hopN hfrN.1 hU (by omega) (by omega) hx
          rw [erasedEq_nestOcc _ _ hE] at hfree
          rw [show ctx.hiAt 0 + l - 1 - i = ctx.hiAt 0 + (l - 1 - i) by omega,
            show ctx.hiAt 0 + l - i = ctx.hiAt 0 + (l - 1 - i) + 1 by omega, hfree] at hocc
          exact Bool.false_ne_true hocc
      · refine (hag i).2 ?_
        refine Nat.le_of_not_lt fun hlk => hnh ?_
        simp only [holeP, List.length_nil, hhi]
        omega
    · simp only [if_neg hl]
  · -- the ordinary fields read the agreeing positions
    intro i G hGi hoi τ τ' hag
    rw [← hab] at hGi
    have hi : i < cA.2 := by
      have := (List.getElem?_eq_some_iff.mp hGi).1
      simpa [hlabN] using this
    obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨k, nd, hkk, -, hE, hord, hnip⟩ := hxs i x hx
    obtain ⟨p', hp', -, hread⟩ := hdoms i x hx
    rw [List.getElem?_map, hp', Option.map_some, Option.some.injEq] at hGi
    subst hGi
    have hkD : ksD.getD i .ordinary = k := by rw [List.getD_eq_getElem?_getD, hkk]; rfl
    have hkord : k = .ordinary := by
      have h' : (!(ksD.getD i .ordinary != .ordinary)) = true := hoi
      rw [hkD] at h'
      simpa using h'
    have hwx := openPisAtFvars_typeWScoped cA.2 hopN hfrN.1 i x hx
    have hholes' : NoBVar (holeP (ctx.hiAt 0 + i) ctx.nP (ctx.hiAt 0)) p'.2.2 := by
      refine denoteMeta_noBVar_of_nestOcc (m := mp.base2) (names := ctx.names) _ _ hwx
        (by simp [NestCtx.hiAt]) ?_ hread
      rw [erasedEq_nestOcc _ _ hE]
      exact hord hkord
    have hslots : NoBVar (fun q => ∃ jj, jj < i ∧ ord jj = false ∧ LfpDatum.fieldSlot jj i q)
        p'.2.2 := by
      refine noBVar_exists' (P := fun jj q => jj < i ∧ ord jj = false ∧ LfpDatum.fieldSlot jj i q)
        fun jj => ?_
      by_cases hjj : jj < i ∧ ord jj = false
      · have h' : (!(ksD.getD jj .ordinary != .ordinary)) = false := hjj.2
        have hno : (ksD.getD jj .ordinary != .ordinary) = true := by simpa using h'
        exact NoBVar.mono (fun q hq => hq.2.2)
          (u4_fieldSlot (m := mp.base2) hopN hfrN.1 (hU4' jj (by omega) hno) (by omega) hjj.1 hx
            hread)
      · exact NoBVar.mono (fun q hq => absurd ⟨hq.1, hq.2.1⟩ hjj) hholes'
    refine interp_congr_noBVar _ (noBVar_or hholes' hslots) fun q hq => ?_
    by_cases hqi : q < i
    · refine (hag q).1 hqi (Classical.byContradiction fun hqo => ?_)
      exact hq (Or.inr ⟨i - 1 - q, by omega, by simpa using hqo, by
        simp only [LfpDatum.fieldSlot]; omega⟩)
    · refine (hag q).2 (Nat.le_of_not_lt fun hlt => hq (Or.inl ?_))
      simp only [holeP, hhi]
      omega
  · -- the result indices
    intro X X' hX hX' fs hf hf' e he
    rw [← hab] at hf hf'
    exact resC_of_resultIdxConst hQf _ _
      ⟨X, X', hX, hX', rfl, rfl⟩ fs hf hf' e he


omit [SetTheory V] in
/-- **The walk context's sort is the block's level**: the caller's side
of the container case's level link (`n2_sort`) — `NestCtx.sort` is the
block's result sort. -/
theorem nestCtx_sort_eval {d : BlockData md V} {p : BlockParts md} (hR : p.resSort = d.resSort)
    (fvsP : List (Expr md)) (find? : Key md → Option (Ix.Kernel.ConstantInfo md)) (ψ : LevelParam → Nat) :
    (p.nestCtx fvsP find?).sort.eval ψ = d.w ψ := by
  show p.resSort.eval ψ = d.resSort.eval ψ
  rw [hR]

/-! ## The block -/

/-- **The hole fit of a uniform block is accessible, with one bound
(of the level at a `Type`-valued block)**, from the positivity stage's derivation of every member
constructor (the container rules read `hcovk`). -/
theorem blockAccTuple_of_run {env : (Env md)} {μ : Ix.Kernel.CheckMode} (mp : EnvModelM V μ env)
    {O : RulesOps md}
    {d : BlockData md V} {lps : List LevelParam} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    {isRec : Bool}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mp.base2 d lps cvTas p₁ isRec)
    {p : BlockParts md} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List (Expr md))}
    {nodes : (Ix.Kernel.NestState md)}
    {eqLvl : Level → Level → CheckM md Bool} (heq : Ix.Kernel.EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat}
    (hrun : Ix.Kernel.checkBlockPositivityAt (m := CheckM md) eqLvl rootFuel O.ops env env.find? p cvTas ctorsAs
      = .ok (kinds, nfs, nodes))
    (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps)
    (hnP : p.nP = d.nP) (hnIdxs : p.nIdxs = d.nIdxs) (hk : d.k = d.memberNames.length)
    (hinst : d.nInst = 0) (hlenCA : ctorsAs.length = d.k)
    (hctorsAs : ∀ c, c < d.k → ctorsAs[c]? = some (d.ctorsM c))
    (hclosed : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      cA.1.type.hasFvar = false ∧ cA.1.type.looseBVarsBounded 0 = true)
    (hnfs : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      d.nfFF c j = (nfs.getD c []).getD j default)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hs : Sat V (d.params ψ).reverse ρp)
    (hcovk : ∀ fvsP, ContOk mp ψ (d.w ψ) (p.nestCtx fvsP env.find?))
    (hG : ∀ c, c < d.N → ∀ j, j < (d.ctorsM c).length →
      ∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
      FieldsOkB (d.w ψ) (d.toLfp.frame ψ ρp X) (d.absF ψ c j)) :
    ∃ A, (d.toLfp.w ψ ≠ 0 → A ∈ˢ (univ (d.toLfp.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ρp A := by
  obtain ⟨cvTa0, fvsP, rest, holes, hcv0, hop0, hholes, hder, -⟩ :=
    checkBlockPositivityAt_derivM (O := O) mp.base2.wf heq hrun
      (fun cv h => (mp.base2.wf _ (List.mem_of_find?_eq_some
        (hcore.1 0 cv (by rwa [List.head?_eq_getElem?] at h)).1)).1)
      (fun c cs hc j cA hj => by
        have hck : c < d.k := by rw [← hlenCA]; exact (List.getElem?_eq_some_iff.mp hc).1
        rw [hctorsAs c hck] at hc
        obtain rfl := Option.some.inj hc
        exact (hclosed c j cA hj).1)
      (hcore.nestArity hN hnames hnP hnIdxs hk) (hcore.ctorLps hlps hlenCA hctorsAs)
  have hin := fun ψ => Rules.RulesInputs.ofSem mp ψ
  have hkN : d.toLfp.k ≤ d.toLfp.N := Nat.le_add_right _ _
  -- every constructor's telescope, accessible
  have hper : ∀ c j, ∃ oa : (Nat → Bool) × (Nat → (Nat → V) → V),
      c < d.toLfp.N → j < d.toLfp.nctors c →
        TeleAccP (d.w ψ) oa.2 0 (d.toLfp.MemberQ ψ) (d.toLfp.accRel ψ ρp) (d.absF ψ c j) ∧
        (∀ l τ τ', TAgr d.k oa.1 l τ τ' → oa.2 l τ = oa.2 l τ') ∧
        (∀ (i : Nat) (G : AnnotTerm), (d.absF ψ c j)[i]? = some G → oa.1 i = true →
          ∀ τ τ', TAgr d.k oa.1 i τ τ' → interp V τ G = interp V τ' G) ∧
        (∀ X X', InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
          InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X' →
          ∀ fs, SpineFit (d.toLfp.frame ψ ρp X) (d.absF ψ c j) fs →
            SpineFit (d.toLfp.frame ψ ρp X') (d.absF ψ c j) fs →
            ∀ e ∈ d.absE ψ c j, interp V (consList fs (d.toLfp.frame ψ ρp X)) e
              = interp V (consList fs (d.toLfp.frame ψ ρp X')) e) := by
    intro c j
    by_cases hcj' : c < d.toLfp.N ∧ j < d.toLfp.nctors c
    · obtain ⟨hc, hj⟩ := hcj'
      have hck : c < d.k := by
        have : c < d.k + d.nInst := hc
        omega
      have hcj : (d.ctorsM c)[j]? = some (d.ctorsM c)[j] := List.getElem?_eq_getElem hj
      obtain ⟨crest, ksr, tsr, hcrest, hd, -, ⟨ty, hty⟩, -⟩ :=
        hder c (d.ctorsM c) (hctorsAs c hck) j _ hcj
      obtain ⟨hCf, hCb⟩ := hclosed c j _ hcj
      obtain ⟨ord, Af, h1, h2, h3, h4⟩ := blockCtorAcc_of_walk (O := O) mp hin hN hcore hnames hlps hnP
        hnIdxs hk hcv0 hop0 hholes hcj hCf hCb hcrest hd (fun _ => hcovk fvsP) hty
        (hnfs c j _ hcj) hs (hG c hc j hj)
      exact ⟨(ord, Af), fun _ _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨(fun _ => true, fun _ _ => empty), fun hc hj => absurd ⟨hc, hj⟩ hcj'⟩
  let oa : Nat → Nat → (Nat → Bool) × (Nat → (Nat → V) → V) :=
    fun c j => Classical.choose (hper c j)
  have hoa : ∀ c j, c < d.toLfp.N → j < d.toLfp.nctors c → _ :=
    fun c j => Classical.choose_spec (hper c j)
  exact LfpDatum.fitAcc_holeOp hkN (fun c j => (oa c j).1)
    (fun c j => (oa c j).2) (fun c hc j hj => (hoa c j hc hj).2.1)
    (fun c hc j hj => (hoa c j hc hj).2.2.1) (fun c hc j hj => (hoa c j hc hj).1)
    (fun c hc j hj => (hoa c j hc hj).2.2.2)

/-- **The hole fit of a uniform block is accessible at every parameter
frame**, with a bound that is a set of the level at a `Type`-valued one
— whence the operator's accessibility, (W) and monotonicity: the block theorem with the
container rules read at the walk's carrier (coverage) and the walk
context's sort (the block's level). -/
theorem blockAccO {μ : Ix.Kernel.CheckMode} {O : RulesOps md}
    {env : (Env md)} (mp : EnvModelM V μ env) {d : BlockData md V} {lps : List LevelParam}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md} {isRec : Bool} {p : BlockParts md}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {posKs : List (List (List Ix.Kernel.NestFieldKind)) × List (List (Expr md)) × (Ix.Kernel.NestState md)}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mp.base2 d lps cvTas p₁ isRec)
    {eqLvl : Level → Level → CheckM md Bool} (heq : Ix.Kernel.EqLvlSound eqLvl)
    {rootFuel : Expr md → Nat}
    (hrun : Ix.Kernel.checkBlockPositivityAt (m := CheckM md) eqLvl rootFuel O.ops env env.find?
      p cvTas ctorsAs = .ok posKs)
    (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps) (hnP : p.nP = d.nP)
    (hnIdxs : p.nIdxs = d.nIdxs) (hresS : p.resSort = d.resSort)
    (hk : d.k = d.memberNames.length) (hinst : d.nInst = 0) (hlenCA : ctorsAs.length = d.k)
    (hctorsAs : ∀ c, c < d.k → ctorsAs[c]? = some (d.ctorsM c))
    (hclosed : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      cA.1.type.hasFvar = false ∧ cA.1.type.looseBVarsBounded 0 = true)
    (hnfs : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      d.nfFF c j = (posKs.2.1.getD c []).getD j default)
    -- coverage at the walk's carrier (the containers' clauses are recorded)
    (hcov : ∃ mk : EnvModelM V μ env, mk.base2 = mp.base2 ∧ LfpCover mk p.memberNames)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hs : Sat V (d.params ψ).reverse ρp)
    (hG : ∀ c, c < d.N → ∀ j, j < (d.ctorsM c).length →
      ∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
      FieldsOkB (d.w ψ) (d.toLfp.frame ψ ρp X) (d.absF ψ c j)) :
    ∃ A, (d.toLfp.w ψ ≠ 0 → A ∈ˢ (univ (d.toLfp.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ρp A := by
  obtain ⟨mk, hbk, hcovk⟩ := hcov
  have hcore' : BlockHoleCtxFacts mk.base2 d lps cvTas p₁ isRec := by rw [hbk]; exact hcore
  exact blockAccTuple_of_run (O := O) mk hN hcore' heq hrun hnames hlps hnP hnIdxs hk hinst hlenCA hctorsAs
    hclosed hnfs ψ ρp hs (fun fvsP => ⟨contCover_of hcovk (fun _ => rfl),
      nestCtx_sort_eval hresS fvsP env.find? ψ⟩) hG

/-- `blockAccO` at the kernel's verified runs. -/
theorem blockAcc_of_run {μ : Ix.Kernel.CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat}
    {env : (Env md)} (mp : EnvModelM V μ env) {d : BlockData md V} {lps : List LevelParam}
    {cvTas : List (ConstantVal md)} {p₁ : BlockShape md} {isRec : Bool} {p : BlockParts md}
    {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {posKs : List (List (List Ix.Kernel.NestFieldKind)) × List (List (Expr md)) × (Ix.Kernel.NestState md)}
    (hN : BlockNamesOk (V := V) d cvTas) (hcore : BlockHoleCtxFacts mp.base2 d lps cvTas p₁ isRec)
    (hrun : Ix.Kernel.checkBlockPositivity (m := CheckM md) (fueledOps μ F) env env.find?
      p cvTas ctorsAs = .ok posKs)
    (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps) (hnP : p.nP = d.nP)
    (hnIdxs : p.nIdxs = d.nIdxs) (hresS : p.resSort = d.resSort)
    (hk : d.k = d.memberNames.length) (hinst : d.nInst = 0) (hlenCA : ctorsAs.length = d.k)
    (hctorsAs : ∀ c, c < d.k → ctorsAs[c]? = some (d.ctorsM c))
    (hclosed : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      cA.1.type.hasFvar = false ∧ cA.1.type.looseBVarsBounded 0 = true)
    (hnfs : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      d.nfFF c j = (posKs.2.1.getD c []).getD j default)
    -- coverage at the walk's carrier (the containers' clauses are recorded)
    (hcov : ∃ mk : EnvModelM V μ env, mk.base2 = mp.base2 ∧ LfpCover mk p.memberNames)
    (ψ : LevelParam → Nat) (ρp : Nat → V) (hs : Sat V (d.params ψ).reverse ρp)
    (hG : ∀ c, c < d.N → ∀ j, j < (d.ctorsM c).length →
      ∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ρp) X →
      FieldsOkB (d.w ψ) (d.toLfp.frame ψ ρp X) (d.absF ψ c j)) :
    ∃ A, (d.toLfp.w ψ ≠ 0 → A ∈ˢ (univ (d.toLfp.w ψ) : V)) ∧ d.toLfp.FitAcc ψ ρp A := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact blockAccO (O := runOps F) mp hN hcore Ix.Kernel.defaultEqLvl_sound
    (by rwa [Ix.Kernel.checkBlockPositivity_eq_at] at hrun) hnames hlps hnP hnIdxs hresS hk hinst hlenCA
    hctorsAs hclosed hnfs hcov ψ ρp hs hG

end Ix.Kernel.Model
