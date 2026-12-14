import IxCC.Ground.Pipeline
import IxCCCorrect.GroundCheck
import IxCCGrounding.RootCheckExt
import IxCCGrounding.StrLit
import IxCCGrounding.BigNatRoot
import IxCCGrounding.CsimpQuot

/-!
# Unified Extended Grounding Soundness (`IxCCCorrect.GroundExt`)

Unifies all Square 1 extended grounding checkers in production `IxCC.Ground.Pipeline` with their
semantic soundness theorems over `Ix.Kernel.Model V env` (`IxCCGrounding.{RootCheckExt, StrLit,
BigNatRoot, CsimpQuot}`):

1. **Exact production ↔ grounding equivalence bridges** (`FoTyExtP ↔ FoTyExt`,
   `ExtSchemaP ↔ ExtSchema`, `rootCheckExtPB = rootCheckExt`, `foValExtPB = foValExtB`,
   `foArgsExtPB = foArgsExtB`, `strBasisPB = strBasisB`, `corrStrSPB = corrStrSB`,
   `listCtorsPB = listCtorsB`, `bigNatOkPB = bigNatOkB`).
2. **`groundCheckExt_sound` (+ `groundCheckExtRecheck_sound`, `groundCheckExtFir_sound`)**:
   unifies `Pipeline.groundCheckExt` with `RootCheckExt.rootSoundExt_of_check` across all 7
   `FoTyExt` shapes (`Nat`, `Enum`, `Word`, `Option`, `Prod`, `List`, `ByteArray`).
3. **`groundCheckCsimp_sound`**:
   unifies `Pipeline.groundCheckCsimpQuot` with `CsimpQuot.{csimp_cval_eq, csimp_chain_resolves,
   csimp_evalConst_relV, quotMk_fire_relV, quotLift_fire_relV}` transferred across `selEnv` into
   every `Ix.Kernel.Model V k.acc.env`.
4. **`pins_independent_of_source`**:
   unifies `Pipeline.groundCheck` / `groundCheck_sound` with
   `CsimpQuot.{pins_verified_by_groundCheckWPL, groundCheck_pins_invariant}`, proving that once
   grounding passes, every pinned constant's kernel declaration, type, tower, and bridge theorem
   are directly verified in `env` regardless of how `Src.Pins` were populated (`pinsOfTable` vs
   `Pins.fixed`).

All headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (pinned with
`#guard_msgs in #print axioms`).
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width PrimOp)
open IxCC.Grounding

universe w

/-! ## Section 1: Production ↔ Grounding Equivalence Bridges -/

/-- Convert production `FoTyExtP` to `IxCC.Grounding.FoTyExt`. -/
def FoTyExtP.toGrounding : FoTyExtP → FoTyExt
  | .nat => .nat
  | .enum D => .enum D
  | .word w => .word w
  | .option t => .option t.toGrounding
  | .pair a b => .pair a.toGrounding b.toGrounding
  | .list t => .list t.toGrounding
  | .byteArray => .byteArray
  | .array t => .array t.toGrounding

/-- Convert `IxCC.Grounding.FoTyExt` back to production `FoTyExtP`. -/
def foTyExtToProd : FoTyExt → FoTyExtP
  | .nat => .nat
  | .enum D => .enum D
  | .word w => .word w
  | .option t => .option (foTyExtToProd t)
  | .pair a b => .pair (foTyExtToProd a) (foTyExtToProd b)
  | .list t => .list (foTyExtToProd t)
  | .byteArray => .byteArray
  | .array t => .array (foTyExtToProd t)

theorem foTyExtToProd_toGrounding (t : FoTyExt) : (foTyExtToProd t).toGrounding = t := by
  induction t with
  | nat => rfl
  | enum _ => rfl
  | word _ => rfl
  | option _ ih => simp [foTyExtToProd, FoTyExtP.toGrounding, ih]
  | pair _ _ iha ihb => simp [foTyExtToProd, FoTyExtP.toGrounding, iha, ihb]
  | list _ ih => simp [foTyExtToProd, FoTyExtP.toGrounding, ih]
  | byteArray => rfl
  | array _ ih => simp [foTyExtToProd, FoTyExtP.toGrounding, ih]

/-- Convert production `ExtSchemaP` to `IxCC.Grounding.ExtSchema`. -/
def ExtSchemaP.toGrounding (sch : ExtSchemaP) : ExtSchema where
  word w := ⟨(sch.word w).ind, (sch.word w).ofNat⟩
  opt := ⟨sch.opt.ind, sch.opt.noneCtor, sch.opt.someCtor⟩
  pair := ⟨sch.pair.ind, sch.pair.mkCtor⟩
  list := ⟨sch.list.ind, sch.list.nilCtor, sch.list.consCtor⟩
  byteArray := ⟨sch.byteArray.ind, sch.byteArray.mkCtor, sch.byteArray.arrayInd, sch.byteArray.arrayMkCtor⟩

/-- Convert `IxCC.Grounding.ExtSchema` back to production `ExtSchemaP`. -/
def extSchemaToProd (sch : ExtSchema) : ExtSchemaP where
  word w := ⟨(sch.word w).ind, (sch.word w).ofNat⟩
  opt := ⟨sch.opt.ind, sch.opt.noneCtor, sch.opt.someCtor⟩
  pair := ⟨sch.pair.ind, sch.pair.mkCtor⟩
  list := ⟨sch.list.ind, sch.list.nilCtor, sch.list.consCtor⟩
  byteArray := ⟨sch.byteArray.ind, sch.byteArray.mkCtor, sch.byteArray.arrayInd, sch.byteArray.arrayMkCtor⟩

theorem foTyExtP_kexpr_eq (sch : ExtSchemaP) (κ : CId → KKey) (t : FoTyExtP) :
    t.kexpr sch κ = t.toGrounding.kexpr sch.toGrounding κ := by
  induction t with
  | nat => rfl
  | enum _ => rfl
  | word _ => rfl
  | option _ ih => simp [FoTyExtP.kexpr, FoTyExt.kexpr, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, ih]
  | pair _ _ iha ihb => simp [FoTyExtP.kexpr, FoTyExt.kexpr, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, iha, ihb]
  | list _ ih => simp [FoTyExtP.kexpr, FoTyExt.kexpr, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, ih]
  | byteArray => rfl
  | array _ ih => simp [FoTyExtP.kexpr, FoTyExt.kexpr, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, ih]

theorem extTypeStoredPB_eq (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) (t : FoTyExtP) :
    extTypeStoredPB p env sch κ Sl t = extTypeStoredB p env sch.toGrounding κ Sl t.toGrounding := by
  induction t with
  | nat => rfl
  | enum _ => rfl
  | word _ => rfl
  | option _ ih =>
    simp only [extTypeStoredPB, extTypeStoredB, FoTyExtP.toGrounding, ih]
    rfl
  | pair _ _ iha ihb =>
    simp only [extTypeStoredPB, extTypeStoredB, FoTyExtP.toGrounding, iha, ihb, pairTypeStoredPB]
    rw [levelEval_fn]
    rfl
  | list _ ih =>
    simp only [extTypeStoredPB, extTypeStoredB, FoTyExtP.toGrounding, ih]
    rfl
  | byteArray => rfl
  | array _ ih =>
    simp only [extTypeStoredPB, extTypeStoredB, FoTyExtP.toGrounding, ih]
    rfl

theorem rootCheckExtPB_eq (p : Program) (env : KEnv) (sch : ExtSchemaP) (κ : CId → KKey)
    (Sl : List CId) (ann : Src.Relevance.Ann) (root : CId)
    (args : List FoTyExtP) (res : FoTyExtP) :
    rootCheckExtPB p env sch κ Sl ann root args res =
      rootCheckExt p env sch.toGrounding κ Sl ann root (args.map FoTyExtP.toGrounding) res.toGrounding := by
  unfold rootCheckExtPB rootCheckExt
  have hAll : args.all (extTypeStoredPB p env sch κ Sl) =
      (args.map FoTyExtP.toGrounding).all (extTypeStoredB p env sch.toGrounding κ Sl) := by
    rw [List.all_map]
    induction args with
    | nil => rfl
    | cons a as ih =>
      simp only [List.all_cons, Function.comp_apply, extTypeStoredPB_eq, ih]
  simp only [List.map_map, foTyExtP_kexpr_eq, hAll, extTypeStoredPB_eq]
  rfl

theorem foValExtPB_eq (p : Program) (sch : ExtSchemaP) (κ : CId → KKey)
    (t : FoTyExtP) (v : Value) (e : KExpr) :
    foValExtPB p sch κ t v e = foValExtB p sch.toGrounding κ t.toGrounding v e := by
  fun_induction foValExtPB p sch κ t v e with
  | case1 n e => rfl
  | case2 D c ls e => rfl
  | case3 w c bv b fin s n k n' => rfl
  | case4 t c pα k te =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, foTyExtP_kexpr_eq]
  | case5 t c pα v k te e ih =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, foTyExtP_kexpr_eq, ih]
  | case6 a b c pα pβ va vb k ta tb ea eb iha ihb =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, foTyExtP_kexpr_eq, iha, ihb]
  | case7 t c pα k te =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, foTyExtP_kexpr_eq]
  | case8 t c pα vh vt k te eh et ihh iht =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, foTyExtP_kexpr_eq, ihh, iht]
  | case9 c1 c2 pα vList k1 k2 kU8 eList ih =>
    simp only [foValExtB, FoTyExtP.toGrounding, ExtSchemaP.toGrounding, ih]
  | case10 =>
    unfold foValExtB
    split <;> first
      | rfl
      | (cases ‹FoTyExtP› <;> simp_all [FoTyExtP.toGrounding] <;> rename_i hx <;>
          first
          | exact absurd rfl (hx _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
          | exact absurd rfl (hx _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl)
          | exact absurd rfl (hx _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl)
          | exact absurd rfl (hx _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))

theorem foArgsExtPB_eq (p : Program) (sch : ExtSchemaP) (κ : CId → KKey) :
    ∀ (ts : List FoTyExtP) (xs : List Value) (es : List KExpr),
      foArgsExtPB p sch κ ts xs es =
        foArgsExtB p sch.toGrounding κ (ts.map FoTyExtP.toGrounding) xs es
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | t :: ts, x :: xs, e :: es => by
    simp only [foArgsExtPB, foArgsExtB, List.map_cons, foValExtPB_eq, foArgsExtPB_eq p sch κ ts xs es]

/-- The production result reading `foValExtRPB` decides `FoValExtR` at the grounding schema. -/
theorem foValExtR_of_RPB {p : Program} {sch : ExtSchemaP} {κ : CId → KKey}
    {t : FoTyExtP} {v : Value} {e : KExpr} (h : foValExtRPB p sch κ t v e = true) :
    FoValExtR p sch.toGrounding κ t.toGrounding v e := by
  unfold foValExtRPB at h
  split at h
  · simp only [decide_eq_true_eq] at h
    subst h; exact .nat _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hcs⟩ := h
    unfold enumCtors at hcs
    split at hcs
    · rename_i cs hmatch
      split at hmatch
      · rename_i safe ty cs' hd
        simp only [Option.some.injEq] at hmatch
        subst hmatch
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (of_decide_eq_true hcs)
        exact .enum hd (by rw [List.getElem?_eq_getElem hi, hget])
      · cases hmatch
    · cases hcs
  · rename_i w v' k n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hw⟩ := h
    exact .word (asWord?_lt hw) hw
  · rename_i t' c pα k te
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rw [foTyExtP_kexpr_eq]
    exact .optionNone pα
  · rename_i t' c pα v' k te e'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv⟩ := h
    rw [foTyExtP_kexpr_eq]
    exact .optionSome pα (foValExtR_of_RPB hv)
  · rename_i a b c pα pβ va vb k ta tb ea eb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hva⟩, hvb⟩ := h
    rw [foTyExtP_kexpr_eq, foTyExtP_kexpr_eq]
    exact .pair pα pβ (foValExtR_of_RPB hva) (foValExtR_of_RPB hvb)
  · rename_i t' c pα k te
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rw [foTyExtP_kexpr_eq]
    exact .listNil pα
  · rename_i t' c pα vh vt k te eh et
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hvh⟩, hvt⟩ := h
    rw [foTyExtP_kexpr_eq]
    exact .listCons pα (foValExtR_of_RPB hvh) (foValExtR_of_RPB (t := .list t') hvt)
  · rename_i c1 c2 pα vList k1 k2 kU8 eList
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hL⟩ := h
    exact .byteArray pα (foValExtR_of_RPB (t := .list (.word .w8)) hL)
  · rename_i t' c pα vList k te eList
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hL⟩ := h
    rw [foTyExtP_kexpr_eq]
    exact .array pα (foValExtR_of_RPB (t := .list t') hL)
  · cases h
termination_by sizeOf v

theorem strBasisPB_eq (env : KEnv) : strBasisPB env = strBasisB env := rfl

theorem corrStrSPB_eq (κ : CId → KKey) (lps : List Nat) :
    ∀ (σ : Sig) (t : Term) (e : KExpr), corrStrSPB κ lps σ t e = corrStrSB κ lps σ t e := by
  intro σ t
  induction t generalizing σ with
  | var _ => intro e; rfl
  | sort _ => intro e; cases e <;> rfl
  | const _ _ => intro e; cases e <;> rfl
  | app _ _ _ _ ihf iha =>
    intro e
    cases e with
    | app f' a' => simp only [corrStrSPB, corrStrSB, ihf, iha]
    | _ => rfl
  | lam _ _ _ ihd ihb =>
    intro e
    cases e with
    | lam d' b' _ => simp only [corrStrSPB, corrStrSB, ihd, ihb]
    | _ => rfl
  | pi _ _ _ ihd ihc =>
    intro e
    cases e with
    | forallE d' c' _ => simp only [corrStrSPB, corrStrSB, ihd, ihc]
    | _ => rfl
  | proj _ _ _ ih =>
    intro e
    cases e with
    | proj _ _ x' => simp only [corrStrSPB, corrStrSB, ih]
    | _ => rfl
  | natLit _ =>
    intro e
    cases e with
    | lit l => cases l <;> rfl
    | _ => rfl
  | strLit _ =>
    intro e
    cases e with
    | lit l => cases l <;> rfl
    | _ => rfl
  | letE _ _ _ _ v b _ ihv ihb =>
    intro e
    simp only [corrStrSPB, corrStrSB]
    cases zcopy b e with
    | none => exact ihb _ _
    | some v' =>
      dsimp only
      rw [ihb (some v' :: σ) e]
      apply congrArg (· && corrStrSB κ lps (some v' :: σ) b e)
      by_cases h1 : subAt0B v' e = true
      · simp only [h1, ↓reduceIte]; exact ihv _ _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : cloShapeB b e v' = true
        · simp only [h2, ↓reduceIte]; exact ihv _ _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          cases witSite? b e with
          | none => rfl
          | some p => exact ihv _ _

theorem listCtorsPB_eq (env : KEnv) : listCtorsPB env = listCtorsB env := rfl

theorem bigNatOkPB_eq (p : Program) (ann : Src.Relevance.Ann) (Inst : List (CId × Levels)) :
    bigNatOkPB p ann Inst = bigNatOkB p ann Inst := rfl

/-! ## Section 2: Extended First-Order Root Soundness (`groundCheckExt_sound`, `S1-07`) -/

/-- **What an accepting `groundCheckExt` establishes** on root 0 of `src` at extended ABI
`args → res` (`Nat`, `Enum`, `Word`, `Option`, `Prod`, `List`, `ByteArray`). -/
def GroundOkExt (acc : Src.KernelFront.Accepted) (src : Program) (sch : ExtSchemaP)
    (target : Ixon.Address) (args : List FoTyExtP) (res : FoTyExtP) : Prop :=
  ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List CId)
      (Inst : List (CId × Levels)) (root : CId),
    src.roots.head? = some (target, root) ∧
    keyOf acc target = some (κ root) ∧
    groundCheckWPL src (selEnv src acc.env κ Sl) κ lpsOf ann Sl = true ∧
    noCanonAB src (selEnv src acc.env κ Sl) κ Sl = true ∧
    litDefsB (selEnv src acc.env κ Sl) = true ∧
    instCheckB src (selEnv src acc.env κ Sl) κ lpsOf [root] Inst = true ∧
    headRegimeSBL src (selEnv src acc.env κ Sl) κ lpsOf ann Sl = true ∧
    rootCheckExt src (selEnv src acc.env κ Sl) sch.toGrounding κ Sl ann root
      (args.map FoTyExtP.toGrounding) res.toGrounding = true

/-- Accepting `groundCheckExt` yields `GroundOkExt`. -/
theorem groundCheckExt_ok {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {sch : ExtSchemaP} {args : List FoTyExtP} {res : FoTyExtP} {target : Ixon.Address}
    {extraSeeds : List CId} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExt k src ann sch args res target extraSeeds = .ok sig) :
    sig = (args, res) ∧ GroundOkExt k.acc src sch target args res := by
  unfold groundCheckExt at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hok
        simp only [Except.ok.injEq] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtProdB_sound hok
        subst h7
        rw [rootCheckExtPB_eq] at h1
        refine ⟨h.symm, keyMap k.rd, lpsMap k.acc.env (keyMap k.rd), ann,
          closureOfExt src root extraSeeds, (instWalk src [root] instFuel).getD [], root,
          hr, ?_, h2, h3, h4, h5, h6, h1⟩
        rw [keyOf_eq]
        exact h8
      · cases h
    · cases h

/-- **Unified extended root soundness (`groundCheckExt_sound`, `S1-07`)**: whenever production
`Pipeline.groundCheckExt` accepts `(args, res)` at `target`, in EVERY `Ix.Kernel.Model V k.acc.env`
running `IxCC.Src.run` on any `foArgsExtPB`-checked inputs produces a `foValExtPB`-checked result
denoting the exact kernel application `mkAppN (.const (κ root) []) es`, across all 7 `FoTyExt`
shapes (`Nat`, `Enum`, `Word`, `Option`, `Prod`, `List`, `ByteArray`). -/
theorem groundCheckExt_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {sch : ExtSchemaP} {args : List FoTyExtP} {res : FoTyExtP} {target : Ixon.Address}
    {extraSeeds : List CId} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExt k src ann sch args res target extraSeeds = .ok sig) :
    sig = (args, res) ∧
    ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId)
        (Inst : List (CId × Levels)) (root : CId),
      src.roots.head? = some (target, root) ∧
      keyOf k.acc target = some (κ root) ∧
      ∀ (M : Model V k.acc.env),
        (∀ t ∈ args.map FoTyExtP.toGrounding,
          ExtArgCtorOk src (selEnv src k.acc.env κ Sl) sch.toGrounding κ lpsOf (· ∈ Sl)
            (fun c ls => Ok src ann c ls ∧ (c, ls) ∈ Inst) t) →
        ExtResCanon src (selEnv src k.acc.env κ Sl) sch.toGrounding κ lpsOf (· ∈ Sl)
          res.toGrounding →
        ∀ {fuel : Nat} {xs : List Value} {es : List KExpr} {v : Value} {eo : KExpr},
          foArgsExtPB src sch κ args xs es = true →
          ExtArgsSlotsOk sch.toGrounding κ (args.map FoTyExtP.toGrounding) xs →
          IxCC.Src.run src fuel root xs = .ok v →
          foValExtPB src sch κ res v eo = true →
          ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (X : V),
            Denotes M.cval k.acc.env φ ρ (Expr.mkAppN (.const (κ root) []) es) X →
            Denotes M.cval k.acc.env φ ρ eo X := by
  unfold groundCheckExt at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hok
        simp only [Except.ok.injEq] at h
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := groundOkExtProdB_sound hok
        subst h7
        rw [rootCheckExtPB_eq] at h1
        refine ⟨h.symm, keyMap k.rd, lpsMap k.acc.env (keyMap k.rd),
          closureOfExt src root extraSeeds, (instWalk src [root] instFuel).getD [], root,
          rfl, by rw [keyOf_eq]; exact h8, ?_⟩
        intro M hArgC hResC fuel xs es v eo hA hPS hrun hO φ ρ X hX
        rw [foArgsExtPB_eq] at hA
        rw [foValExtPB_eq] at hO
        exact rootSoundExt_of_check (M := M) h2 h3 h4 h5 h6 h1 hArgC hResC hA hPS hrun hO φ ρ X hX
      · cases h
    · cases h

/-- **`groundCheckExtRecheck` soundness**: lifts `groundCheckExt_ok` to a checked
`Recheck.Artifact`. -/
theorem groundCheckExtRecheck_sound {inp : Recheck.Input} {c : Recheck.Cert} {a : Recheck.Artifact}
    {sch : ExtSchemaP} {args : List FoTyExtP} {res : FoTyExtP} {target : Ixon.Address}
    {extraSeeds : List CId} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtRecheck inp c a sch args res target extraSeeds = .ok sig) :
    sig = (args, res) ∧ GroundOkExt inp.kernel.acc a.src sch target args res :=
  groundCheckExt_ok h

/-- **`groundCheckExtFir` soundness**: establishes `GroundOkExt` on `a.src` together with exact
FIR export arity agreement (`fn.params.length = args.length`). -/
theorem groundCheckExtFir_sound {inp : Recheck.Input} {c : Recheck.Cert} {a : Recheck.Artifact}
    {sch : ExtSchemaP} {args : List FoTyExtP} {res : FoTyExtP} {target : Ixon.Address}
    {extraSeeds : List CId} {sig : List FoTyExtP × FoTyExtP}
    (h : groundCheckExtFir inp c a sch args res target extraSeeds = .ok sig) :
    sig = (args, res) ∧
    GroundOkExt inp.kernel.acc a.src sch target args res ∧
    ∃ fid fn, a.fir.exports.head? = some fid ∧ a.fir.fun? fid = some fn ∧
      fn.params.length = args.length := by
  unfold groundCheckExtFir at h
  split at h
  · cases h
  · rename_i sig0 hrec
    split at h
    · cases h
    · rename_i fid hexp
      split at h
      · cases h
      · rename_i fn hfun
        split at h
        · rename_i har
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨hsig, hok⟩ := groundCheckExtRecheck_sound hrec
          exact ⟨hsig, hok, fid, fn, hexp, hfun, beq_iff_eq.mp har⟩
        · cases h

/-! ## Section 3: `.csimp` + `Quot` Pipeline Soundness (`groundCheckCsimp_sound`) -/

/-- Extract `csimpOkAllB`, `csimpOkClosedB`, and `quotOkAllB` from `groundCheckWPLCsimpQuot`. -/
theorem csimpQuot_parts_of_check {p : Program} {env : KEnv} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {ann : Src.Relevance.Ann} {Sl : List CId}
    (h : groundCheckWPLCsimpQuot p env κ lpsOf ann Sl = true) :
    csimpOkAllB p env κ lpsOf Sl = true ∧
    csimpOkClosedB p ann Sl = true ∧
    quotOkAllB p env κ lpsOf Sl = true := by
  unfold groundCheckWPLCsimpQuot at h
  simp only [Bool.and_eq_true] at h
  have hall := List.all_eq_true.mp h.1
  have hCsimpMem : ("csimpOk", csimpOkAllB p env κ lpsOf Sl) ∈
      checkPartsWPLCsimpQuot p env κ lpsOf ann Sl := by
    have hm0 : ("noCsimp", Sl.all (noCsimpB p)) ∈ checkParts p env κ lpsOf ann Sl :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hmWP : ("noCsimp", Sl.all (noCsimpB p)) ∈ checkPartsWP p env κ lpsOf ann Sl :=
      mem_checkPartsWP hm0 (by decide)
    have hmWPL : ("noCsimp", Sl.all (noCsimpB p)) ∈ checkPartsWPL p env κ lpsOf ann Sl :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWP, by simp⟩)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmWPL, by simp⟩)
  have hQuotMem : ("quotOk", quotOkAllB p env κ lpsOf Sl) ∈
      checkPartsWPLCsimpQuot p env κ lpsOf ann Sl :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hClosedMem : ("csimpOkClosed", csimpOkClosedB p ann Sl) ∈
      checkPartsWPLCsimpQuot p env κ lpsOf ann Sl :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨hall _ hCsimpMem, hall _ hClosedMem, hall _ hQuotMem⟩

/-- **Unified `.csimp` + `Quot` pipeline soundness (`groundCheckCsimp_sound`, `S1-06`, `S1-07`)**:
whenever `Pipeline.groundCheckCsimpQuot` accepts `target`, there exist `κ, lpsOf, Sl, Inst` with
`env' := selEnv src k.acc.env κ Sl` such that:
1. Every `.csimp g us thm` entry in `Sl` satisfies `CsimpGround` and terminates in `< Sl.length + 1`
   steps with `M.cval (κ c) φ = M.cval (κ g) φ'` directly in EVERY `Ix.Kernel.Model V k.acc.env`
   (via `model_selRetype` + `csimp_chain_resolves`), preserving `Ok` (`csimpOkClosed_of_check`).
2. Every `.quot` constant in `Sl` satisfies `QuotDeclOk` (`quotOkB_sound`), and every `Quot.mk`
   instance in `Inst` agrees with every `Quot.lift` instance's `u` universe level
   (`quotInstUniform_of_check`), discharging the preconditions of `quotMk_fire_relV` and
   `quotLift_fire_relV`. -/
theorem groundCheckCsimp_sound {V : Type w} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {src : Program} {ann : Src.Relevance.Ann}
    {target : Ixon.Address} {extraSeeds : List CId} {root : CId}
    (h : IxCC.Correct.groundCheckCsimpQuot k src ann target extraSeeds = .ok root) :
    ∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId) (Inst : List (CId × Levels)),
      src.roots.head? = some (target, root) ∧
      keyOf k.acc target = some (κ root) ∧
      CsimpGround src (selEnv src k.acc.env κ Sl) κ lpsOf Sl ∧
      (∀ c g us thm ls, c ∈ Sl → src.table.resolveOf c = some (.csimp g us thm) →
        Ok src ann c ls → Ok src ann g (us.map (IxCC.Src.evalUniv ls))) ∧
      (∀ c, c ∈ Sl → QuotDeclOk src (selEnv src k.acc.env κ Sl) κ lpsOf c) ∧
      quotInstUniformB src Inst = true ∧
      (∀ (M : Model V k.acc.env) (c : CId) (ls : Levels) (φ : LevelParam → Nat),
        c ∈ Sl → LvAt φ (lpsOf c) ls →
        ∃ (g : CId) (ls' : Levels) (φ' : LevelParam → Nat),
          g ∈ Sl ∧
          (∀ g2 us2 thm2, src.table.resolveOf g ≠ some (.csimp g2 us2 thm2)) ∧
          LvAt φ' (lpsOf g) ls' ∧
          M.cval (κ c) φ = M.cval (κ g) φ') := by
  unfold IxCC.Correct.groundCheckCsimpQuot at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root'⟩ := ar
    rw [hr] at h
    dsimp only at h
    split at h
    · split at h
      · rename_i _ hok
        simp only [Except.ok.injEq] at h
        subst h
        unfold groundOkCsimpQuotB at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hchk, _⟩, _⟩, _⟩, _⟩, hqu⟩, _⟩, haddr⟩, hkey⟩ := hok
        subst haddr
        obtain ⟨hcsimp, hclosed, hquot⟩ := csimpQuot_parts_of_check hchk
        have hCG := csimpOkB_sound hcsimp
        refine ⟨keyMap k.rd, lpsMap k.acc.env (keyMap k.rd), closureOfExt src root' extraSeeds,
          (instWalk src [root'] instFuel).getD [], rfl, by rw [keyOf_eq]; exact hkey, hCG,
          fun c g us thm ls hc hres hokC => csimpOkClosed_of_check hclosed hc hres hokC,
          quotOkB_sound hquot, hqu, ?_⟩
        intro M c ls φ hc hlv
        obtain ⟨M', hM'cval⟩ := model_selRetype M
          (selRetype_selEnv src k.acc.env (keyMap k.rd) (closureOfExt src root' extraSeeds))
        obtain ⟨g, ls', φ', hgSl, hnoC, hlv', heq⟩ := csimp_chain_resolves M' hCG hc hlv
        rw [hM'cval] at heq
        exact ⟨g, ls', φ', hgSl, hnoC, hlv', heq⟩
      · cases h
    · cases h

/-! ## Section 4: Pin-Independence Headline Theorem (`pins_independent_of_source`, `S1-12`) -/

/-- **Pin-independence of production grounding (`pins_independent_of_source`, `S1-12`)**:
1. Whenever `Pipeline.groundCheck` accepts `target`, EVERY pinned constant used by the program
   (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`, `Eq`, `.prim` ops, and every `.word`
   operation's tower constructors, reducing bridge theorem, and operation theorem) has its kernel
   declaration and type directly verified in `selEnv src k.acc.env κ Sl` (`PinsVerifiedWPP`) —
   completely independent of how `src.known.pins` was discovered (`KernelFront.pinsOfTable` vs
   `Pins.fixed`).
2. Moreover, the core `IxCC.Grounding.groundCheck` predicate is syntactically invariant under
   swapping `src.known.pins` to ANY `pins' : IxCC.Src.Pins`. -/
theorem pins_independent_of_source
    {k : Src.KernelFront.Kernel} {src : Program} {checked : Src.Relevance.Checked}
    {ann : Src.Relevance.Ann} {view : View} {target : Ixon.Address} {abi : Abi}
    (h : IxCC.Correct.groundCheck k src checked ann view target = .ok abi) :
    (∃ (κ : CId → KKey) (lpsOf : CId → List Nat) (Sl : List CId),
      PinsVerifiedWPP src (selEnv src k.acc.env κ Sl) κ lpsOf Sl) ∧
    (∀ (pins' : IxCC.Src.Pins) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
      (Sl : List CId),
      IxCC.Grounding.groundCheck { src with known := { src.known with pins := pins' } }
          env κ lpsOf ann Sl =
        IxCC.Grounding.groundCheck src env κ lpsOf ann Sl) := by
  obtain ⟨κ, lpsOf, _, Sl, _, _, _, _, _, _, _, hG, _⟩ := groundCheck_sound h
  exact ⟨⟨κ, lpsOf, Sl, pins_verified_by_groundCheckWPL hG.check⟩,
    fun pins' env κ lpsOf Sl => groundCheck_pins_invariant src pins' env κ lpsOf ann Sl⟩

/-! ## Axiom Pins (`IxCCCorrect.GroundExt`) -/

/-- info: 'IxCC.Correct.groundCheckExt_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExt_ok

/-- info: 'IxCC.Correct.groundCheckExt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExt_sound

/-- info: 'IxCC.Correct.groundCheckExtRecheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExtRecheck_sound

/-- info: 'IxCC.Correct.groundCheckExtFir_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckExtFir_sound

/-- info: 'IxCC.Correct.groundCheckCsimp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.groundCheckCsimp_sound

/-- info: 'IxCC.Correct.pins_independent_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.pins_independent_of_source

end IxCC.Correct
