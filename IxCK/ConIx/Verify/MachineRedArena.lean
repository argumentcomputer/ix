module

public import IxCK.ConIx.Verify.MachineRedLvls
import all IxCK.Kernel.Verify.Level
import all IxCK.Kernel.PropWhen

public section

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (Env Expr Key Level LevelParam Literal BinderMeta ConstantInfo ConstantVal
  RecRule ProjEntry PropWhen EnvExt StoreClosed unfoldDefinition natLitSupported
  strLitSupported natOpStored natOpResult natLitToConstructor rawNatLit?
  piResidual recFireComparands isProofFast isUnitLikeTy natName natZeroName natSuccName
  natPredName natAddName natSubName natMulName natPowName natDivName natModName natGcdName
  natLandName natLorName natXorName natShiftLeftName natShiftRightName natBeqName natBleName
  stringName boolFalseName boolTrueName punitName)
open Ix.Kernel.Rules (Grade FireSem natBinOpNames)

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## 5. Expression Arena Denotation (`ExprDenotes`), `ArenaInv`, & Constructor Soundness -/

/-- A real expression handle in `ConIxArena`: PhaseA `[1 .. totalSize)` or PhaseB scratch `[2 .. exprCount)`. -/
@[expose] def RealExprHandle (a : ConIxArena) (e : ExprId) : Prop :=
  if isScratchHandle e then
    2 ≤ scratchIndex e ∧ scratchIndex e < a.scratchExprs.exprCount.toNat
  else
    1 ≤ e.toNat ∧ e.toNat < a.env.exprs.totalSize.toNat

theorem RealExprHandle.toLive {a : ConIxArena} {e : ExprId} (h : RealExprHandle a e) :
    LiveExprHandle a e := by
  unfold LiveExprHandle; unfold RealExprHandle at h
  cases hs : isScratchHandle e with
  | true => simp only [hs, ↓reduceIte] at h ⊢; exact h.2
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact h.2

theorem ArenaExt.realExpr_mono {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : RealExprHandle a e) : RealExprHandle a' e := by
  unfold RealExprHandle at he ⊢
  cases hs : isScratchHandle e with
  | true =>
    simp only [hs, ↓reduceIte] at he ⊢
    exact ⟨he.1, Nat.lt_of_lt_of_le he.2 h.exprExt.exprCount_le⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at he ⊢
    rw [h.env_eq_get]; exact he

/-- Live `extra0`/`extra1` handle (PhaseA or PhaseB scratch). -/
@[expose] def LiveExtraHandle (a : ConIxArena) (h : UInt32) : Prop :=
  if isScratchHandle h then scratchIndex h < a.scratchExprs.extraCount.toNat
  else h.toNat < a.env.exprs.extra0.size ∧ h.toNat < a.env.exprs.extra1.size

/-- Live `natPool` handle (PhaseA or PhaseB scratch). -/
@[expose] def LiveNatHandle (a : ConIxArena) (h : UInt32) : Prop :=
  if isScratchHandle h then scratchIndex h < a.scratchExprs.natCount.toNat
  else h.toNat < a.env.exprs.natPool.size

/-- Live packed `lvlSlices` descriptor (PhaseA or PhaseB scratch). -/
@[expose] def LiveLvlSlice (a : ConIxArena) (packed : UInt32) : Prop :=
  let rawStart := lvlSliceStart packed
  let len := lvlSliceLen packed
  if Nat.ble 0x02000000 rawStart then
    (rawStart - 0x02000000) + len ≤ a.scratchExprs.lvlSliceCount.toNat
  else
    rawStart + len ≤ a.env.exprs.lvlSlices.size

/-- Live `strOff`/`strBytes` handle with byte length `len` (PhaseA or PhaseB scratch). -/
@[expose] def LiveStrHandle (a : ConIxArena) (h : UInt32) (len : Nat) : Prop :=
  if isScratchHandle h then
    scratchIndex h < a.scratchExprs.strOffCount.toNat ∧
    (a.strOffAt h).toNat + len ≤ a.scratchExprs.strByteCount.toNat
  else
    h.toNat < a.env.exprs.strOff.size ∧
    (a.strOffAt h).toNat + len ≤ a.env.exprs.strBytes.size

theorem ArenaExt.liveExtra_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : LiveExtraHandle a' h := by
  unfold LiveExtraHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.exprExt.extraCount_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.liveNat_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveNatHandle a h) : LiveNatHandle a' h := by
  unfold LiveNatHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact Nat.lt_of_lt_of_le hl hext.exprExt.natCount_le
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.liveLvlSlice_mono {a a' : ConIxArena} (hext : ArenaExt a a') {p : UInt32}
    (hl : LiveLvlSlice a p) : LiveLvlSlice a' p := by
  unfold LiveLvlSlice at hl ⊢
  dsimp only at hl ⊢
  cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
  | true => simp only [hb, ↓reduceIte] at hl ⊢; exact Nat.le_trans hl hext.exprExt.lvlSlice_le
  | false => simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]; exact hl

theorem ArenaExt.extra0At_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : a'.extra0At h = a.extra0At h := by
  unfold ConIxArena.extra0At; unfold LiveExtraHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.extra0_agree _ hl]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.extra1At_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveExtraHandle a h) : a'.extra1At h = a.extra1At h := by
  unfold ConIxArena.extra1At; unfold LiveExtraHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.extra1_agree _ hl]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.natPoolAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32}
    (hl : LiveNatHandle a h) : a'.natPoolAt h = a.natPoolAt h := by
  unfold ConIxArena.natPoolAt; unfold LiveNatHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; exact hext.exprExt.nat_agree _ hl
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.lvlSliceElemAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {p : UInt32}
    (hl : LiveLvlSlice a p) {i : Nat} (hi : i < lvlSliceLen p) :
    a'.lvlSliceElemAt p i = a.lvlSliceElemAt p i := by
  unfold ConIxArena.lvlSliceElemAt; unfold LiveLvlSlice at hl; dsimp only at hl ⊢
  cases hb : Nat.ble 0x02000000 (lvlSliceStart p) with
  | true =>
    simp only [hb, ↓reduceIte] at hl ⊢
    rw [hext.exprExt.lvl_agree _ (by omega)]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [hext.env_eq_get]

theorem ArenaExt.strOffAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32} {len : Nat}
    (hl : LiveStrHandle a h len) : a'.strOffAt h = a.strOffAt h := by
  unfold ConIxArena.strOffAt; unfold LiveStrHandle at hl
  cases hs : isScratchHandle h with
  | true => simp only [hs, ↓reduceIte] at hl ⊢; rw [hext.exprExt.strOff_agree _ hl.1]
  | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢; rw [hext.env_eq_get]

theorem ArenaExt.liveStr_mono {a a' : ConIxArena} (hext : ArenaExt a a') {h : UInt32} {len : Nat}
    (hl : LiveStrHandle a h len) : LiveStrHandle a' h len := by
  have hoff := hext.strOffAt_eq hl
  unfold LiveStrHandle at hl ⊢
  cases hs : isScratchHandle h with
  | true =>
    simp only [hs, ↓reduceIte] at hl ⊢
    exact ⟨Nat.lt_of_lt_of_le hl.1 hext.exprExt.strOff_le,
           by rw [hoff]; exact Nat.le_trans hl.2 hext.exprExt.strByte_le⟩
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    rw [hoff, hext.env_eq_get]; exact hl

theorem ArenaExt.strByteAt_eq {a a' : ConIxArena} (hext : ArenaExt a a') {isScr : Bool} {idx : Nat}
    (hidx : isScr = true → idx < a.scratchExprs.strByteCount.toNat) :
    a'.strByteAt isScr idx = a.strByteAt isScr idx := by
  unfold ConIxArena.strByteAt
  cases isScr with
  | true => simp only [↓reduceIte]; rw [hext.exprExt.strByte_agree idx (hidx rfl)]
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hext.env_eq_get]

theorem ArenaExt.strLitBytesLoop_eq {a a' : ConIxArena} (hext : ArenaExt a a')
    (isScr : Bool) (off len : Nat)
    (hbound : isScr = true → off + len ≤ a.scratchExprs.strByteCount.toNat) :
    ∀ (rem i : Nat) (acc : ByteArray),
      ConIxArena.strLitBytesLoop a' isScr off len rem i acc =
      ConIxArena.strLitBytesLoop a isScr off len rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold ConIxArena.strLitBytesLoop
    cases hb : Nat.ble len i with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hilt : i < len := by
        by_cases h : i < len
        · exact h
        · exfalso; have := (nat_ble_eq_true len i).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
      rw [hext.strByteAt_eq (fun ht => by have := hbound ht; omega)]
      exact hext.strLitBytesLoop_eq isScr off len hbound rem (i + 1) _

theorem ArenaExt.exprHasFVar_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprHasFVar e = a.exprHasFVar e := by
  unfold ConIxArena.exprHasFVar; rw [h.exprInfo_eq he]

theorem ArenaExt.exprHasLP_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprHasLP e = a.exprHasLP e := by
  unfold ConIxArena.exprHasLP; rw [h.exprInfo_eq he]

theorem ArenaExt.exprIsProofFast_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprIsProofFast e = a.exprIsProofFast e := by
  unfold ConIxArena.exprIsProofFast; rw [h.exprInfo_eq he]

theorem ArenaExt.exprPwCode_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprPwCode e = a.exprPwCode e := by
  unfold ConIxArena.exprPwCode; rw [h.exprInfo_eq he]

theorem ArenaExt.exprBVarBound_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprBVarBound e = a.exprBVarBound e := by
  unfold ConIxArena.exprBVarBound; rw [h.exprInfo_eq he]

theorem ArenaExt.exprConstLvlCount_eq {a a' : ConIxArena} (h : ArenaExt a a') {e : ExprId}
    (he : LiveExprHandle a e) : a'.exprConstLvlCount e = a.exprConstLvlCount e := by
  unfold ConIxArena.exprConstLvlCount; rw [h.exprTag_eq he, h.exprArg1_eq he]

/-- Fuel-independent DAG denotation of an `ExprId` in `ConIxArena`. -/
inductive ExprDenotes (a : ConIxArena) : ExprId → Expr .anon → Prop where
  | bvar {e idx : UInt32} :
      RealExprHandle a e → a.exprTag e = etagBVar → a.exprArg0 e = idx →
      ExprDenotes a e (.bvar idx.toNat)
  | fvar {e fid ty : UInt32} {Ty : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagFVar → a.exprArg0 e = fid → a.exprArg1 e = ty →
      ExprDenotes a ty Ty → ExprDenotes a e (.fvar fid.toNat Ty)
  | sort {e u : UInt32} {L : Level} :
      RealExprHandle a e → a.exprTag e = etagSort → a.exprArg0 e = u →
      LvlDenotes a u L → ExprDenotes a e (.sort L)
  | const0 {e cid : UInt32} :
      RealExprHandle a e → a.exprTag e = etagConst0 → a.exprArg0 e = cid →
      ExprDenotes a e (.const (a.env.keyOfCid cid) [])
  | const1 {e cid u : UInt32} {L : Level} :
      RealExprHandle a e → a.exprTag e = etagConst1 → a.exprArg0 e = cid → a.exprArg1 e = u →
      LvlDenotes a u L → ExprDenotes a e (.const (a.env.keyOfCid cid) [L])
  | const {e cid p : UInt32} {us : List Level} :
      RealExprHandle a e → a.exprTag e = etagConst → a.exprArg0 e = cid → a.exprArg1 e = p →
      LiveLvlSlice a p → us.length = lvlSliceLen p →
      (∀ (i : Nat) (hi : i < us.length), LvlDenotes a (a.lvlSliceElemAt p i) us[i]) →
      ExprDenotes a e (.const (a.env.keyOfCid cid) us)
  | app {e f x : UInt32} {F X : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagApp → a.exprArg0 e = f → a.exprArg1 e = x →
      ExprDenotes a f F → ExprDenotes a x X → ExprDenotes a e (.app F X)
  | lam {e dom body : UInt32} {Dom Body : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagLam → a.exprArg0 e = dom → a.exprArg1 e = body →
      ExprDenotes a dom Dom → ExprDenotes a body Body →
      ExprDenotes a e (.lam Dom Body { pw := decodePwCode8 (a.exprPwCode e) })
  | forallE {e dom body : UInt32} {Dom Body : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagForallE → a.exprArg0 e = dom → a.exprArg1 e = body →
      ExprDenotes a dom Dom → ExprDenotes a body Body →
      ExprDenotes a e (.forallE Dom Body { pw := decodePwCode8 (a.exprPwCode e) })
  | letE {e ty ex v b : UInt32} {Ty V B : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagLetE → a.exprArg0 e = ty → a.exprArg1 e = ex →
      LiveExtraHandle a ex → a.extra0At ex = v → a.extra1At ex = b →
      ExprDenotes a ty Ty → ExprDenotes a v V → ExprDenotes a b B →
      ExprDenotes a e (.letE Ty V B { nonDep := false })
  | natImm {e lo hi : UInt32} :
      RealExprHandle a e → a.exprTag e = etagNatImm → a.exprArg0 e = lo → a.exprArg1 e = hi →
      ExprDenotes a e (.lit (.natVal (lo.toNat + (hi.toNat <<< 32))))
  | natBig {e nh : UInt32} :
      RealExprHandle a e → a.exprTag e = etagNatBig → a.exprArg0 e = nh →
      LiveNatHandle a nh → ExprDenotes a e (.lit (.natVal (a.natPoolAt nh)))
  | strLit {e sh len : UInt32} :
      RealExprHandle a e → a.exprTag e = etagStrLit → a.exprArg0 e = sh → a.exprArg1 e = len →
      LiveStrHandle a sh len.toNat → ExprDenotes a e (.lit (.strVal (a.strLitToString e)))
  | proj {e scid ex fidx sub : UInt32} {Sub : Expr .anon} :
      RealExprHandle a e → a.exprTag e = etagProj → a.exprArg0 e = scid → a.exprArg1 e = ex →
      LiveExtraHandle a ex → a.extra0At ex = fidx → a.extra1At ex = sub →
      ExprDenotes a sub Sub → ExprDenotes a e (.proj (a.env.keyOfCid scid) fidx.toNat Sub)

theorem ExprDenotes.real {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : RealExprHandle a e := by
  cases h <;> assumption

theorem ExprDenotes.live {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : LiveExprHandle a e :=
  h.real.toLive

theorem ExprDenotes.det {a : ConIxArena} {e : ExprId} {E₁ E₂ : Expr .anon}
    (h1 : ExprDenotes a e E₁) (h2 : ExprDenotes a e E₂) : E₁ = E₂ := by
  induction h1 generalizing E₂ with
  | bvar _ ht ha0 =>
    cases h2 with
    | bvar _ _ ha0' => rw [← ha0, ha0']
    | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | fvar _ ht ha0 ha1 _ ih =>
    cases h2 with
    | fvar _ _ ha0' ha1' h2' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih h2']
    | bvar _ ht' _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | sort _ ht ha0 hu =>
    cases h2 with
    | sort _ _ ha0' hu' => subst ha0; subst ha0'; rw [hu.det hu']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const0 _ ht ha0 =>
    cases h2 with
    | const0 _ _ ha0' => rw [← ha0, ha0']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const1 _ ht ha0 ha1 hu =>
    cases h2 with
    | const1 _ _ ha0' ha1' hu' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [hu.det hu']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | const _ ht ha0 ha1 _ hlen hus =>
    cases h2 with
    | const _ _ ha0' ha1' _ hlen' hus' =>
      subst ha0; subst ha1; subst ha0'; subst ha1'
      congr 1; apply List.ext_getElem (hlen.trans hlen'.symm)
      intro i hi1 hi2; exact (hus i hi1).det (hus' i hi2)
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | app _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | app _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | lam _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | lam _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | forallE _ ht ha0 ha1 _ _ ih0 ih1 =>
    cases h2 with
    | forallE _ _ ha0' ha1' h20 h21 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; rw [ih0 h20, ih1 h21]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | letE _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
    cases h2 with
    | letE _ _ ha0' ha1' _ hx0' hx1' ht2 hv2 hb2 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; subst hx0; subst hx1; subst hx0'; subst hx1'
      rw [iht ht2, ihv hv2, ihb hb2]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | natImm _ ht ha0 ha1 =>
    cases h2 with
    | natImm _ _ ha0' ha1' => rw [← ha0, ← ha1, ha0', ha1']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | natBig _ ht ha0 _ =>
    cases h2 with
    | natBig _ _ ha0' _ => rw [← ha0, ha0']
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | strLit _ ht' _ _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | strLit _ ht _ _ _ =>
    cases h2 with
    | strLit _ _ _ _ _ => rfl
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _
    | proj _ ht' _ _ _ _ _ _ => rw [ht] at ht'; exact absurd ht' (by decide)
  | proj _ ht ha0 ha1 _ hx0 hx1 _ ih =>
    cases h2 with
    | proj _ _ ha0' ha1' _ hx0' hx1' hs2 =>
      subst ha0; subst ha1; subst ha0'; subst ha1'; subst hx0; subst hx1; subst hx0'; subst hx1'
      rw [ih hs2]
    | bvar _ ht' _ | fvar _ ht' _ _ _ | sort _ ht' _ _ | const0 _ ht' _ | const1 _ ht' _ _ _
    | const _ ht' _ _ _ _ _ | app _ ht' _ _ _ _ | lam _ ht' _ _ _ _ | forallE _ ht' _ _ _ _
    | letE _ ht' _ _ _ _ _ _ _ _ | natImm _ ht' _ _ | natBig _ ht' _ _ | strLit _ ht' _ _ _ =>
      rw [ht] at ht'; exact absurd ht' (by decide)

theorem ExprDenotes.mono {a a' : ConIxArena} (hext : ArenaExt a a') {e : ExprId} {E : Expr .anon}
    (h : ExprDenotes a e E) : ExprDenotes a' e E := by
  induction h with
  | bvar hr ht ha0 =>
    exact .bvar (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0])
  | fvar hr ht ha0 ha1 _ ih =>
    exact .fvar (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih
  | sort hr ht ha0 hu =>
    exact .sort (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (hu.mono hext)
  | const0 hr ht ha0 =>
    rw [← hext.env_eq_get]
    exact .const0 (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0])
  | const1 hr ht ha0 ha1 hu =>
    rw [← hext.env_eq_get]
    exact .const1 (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hu.mono hext)
  | const hr ht ha0 ha1 hsl hlen hus =>
    rw [← hext.env_eq_get]
    refine .const (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveLvlSlice_mono hsl) hlen ?_
    intro i hi
    rw [hext.lvlSliceElemAt_eq hsl (hlen ▸ hi)]
    exact (hus i hi).mono hext
  | app hr ht ha0 ha1 _ _ ih0 ih1 =>
    exact .app (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | lam hr ht ha0 ha1 _ _ ih0 ih1 =>
    rw [← hext.exprPwCode_eq hr.toLive]
    exact .lam (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | forallE hr ht ha0 ha1 _ _ ih0 ih1 =>
    rw [← hext.exprPwCode_eq hr.toLive]
    exact .forallE (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1]) ih0 ih1
  | letE hr ht ha0 ha1 hex hx0 hx1 _ _ _ iht ihv ihb =>
    exact .letE (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveExtra_mono hex) (by rw [hext.extra0At_eq hex, hx0])
      (by rw [hext.extra1At_eq hex, hx1]) iht ihv ihb
  | natImm hr ht ha0 ha1 =>
    exact .natImm (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
  | natBig hr ht ha0 hnat =>
    rw [← hext.natPoolAt_eq hnat]
    exact .natBig (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (hext.liveNat_mono hnat)
  | @strLit e sh len hr ht ha0 ha1 hstr =>
    have hstreq : a'.strLitToString e = a.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [hext.exprArg0_eq hr.toLive, hext.exprArg1_eq hr.toLive, ha0, ha1, hext.strOffAt_eq hstr]
      rw [hext.strLitBytesLoop_eq (isScratchHandle sh) (a.strOffAt sh).toNat len.toNat (fun hs => by
        unfold LiveStrHandle at hstr; rw [hs] at hstr; exact hstr.2)]
    rw [← hstreq]
    exact .strLit (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveStr_mono hstr)
  | proj hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    rw [← hext.env_eq_get]
    exact .proj (hext.realExpr_mono hr) (by rw [hext.exprTag_eq hr.toLive, ht])
      (by rw [hext.exprArg0_eq hr.toLive, ha0]) (by rw [hext.exprArg1_eq hr.toLive, ha1])
      (hext.liveExtra_mono hex) (by rw [hext.extra0At_eq hex, hx0])
      (by rw [hext.extra1At_eq hex, hx1]) ih

/-- Constant-level readout for any `isConstTag` handle. -/
theorem ExprDenotes.const_inv {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hd : ExprDenotes a e E) (hct : isConstTag (a.exprTag e) = true) :
    ∃ us : List Level,
      E = .const (a.env.keyOfCid (a.exprArg0 e)) us ∧
      us.length = a.exprConstLvlCount e ∧
      ∀ (i : Nat) (hi : i < us.length), LvlDenotes a (a.exprConstLvlAt e i) us[i] := by
  cases hd with
  | const0 _ ht ha0 =>
    refine ⟨[], by rw [ha0], ?_, fun i hi => by simp at hi⟩
    unfold ConIxArena.exprConstLvlCount; rw [ht]; rfl
  | const1 _ ht ha0 ha1 hu =>
    refine ⟨[_], by rw [ha0], ?_, fun i hi => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht]; rfl
    · have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      unfold ConIxArena.exprConstLvlAt; rw [ht, ha1]; simpa [show (etagConst1 == etagConst1) = true by decide] using hu
  | const _ ht ha0 ha1 _ hlen hus =>
    refine ⟨_, by rw [ha0], ?_, fun i hi => ?_⟩
    · unfold ConIxArena.exprConstLvlCount; rw [ht, ha1]
      simp only [show (etagConst == etagConst0) = false by decide,
        show (etagConst == etagConst1) = false by decide,
        show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
      exact hlen
    · unfold ConIxArena.exprConstLvlAt; rw [ht, ha1]
      simp only [show (etagConst == etagConst1) = false by decide,
        show (etagConst == etagConst) = true by decide, Bool.false_eq_true, ↓reduceIte]
      exact hus i hi
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _
  | forallE _ ht _ _ _ _ | letE _ ht _ _ _ _ _ _ _ _ | natImm _ ht _ _ | natBig _ ht _ _
  | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hct; exact absurd hct (by decide)

theorem ExprDenotes.nat_inv {a : ConIxArena} {e : ExprId} {E : Expr .anon}
    (hd : ExprDenotes a e E) (hnt : isNatTag (a.exprTag e) = true) :
    E = .lit (.natVal (a.exprNatVal e)) := by
  cases hd with
  | natImm _ ht ha0 ha1 =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0, ha1]
    simp only [show (etagNatImm == etagNatImm) = true by decide, ↓reduceIte]
  | natBig _ ht ha0 _ =>
    unfold ConIxArena.exprNatVal; rw [ht, ha0]
    simp only [show (etagNatBig == etagNatImm) = false by decide,
      show (etagNatBig == etagNatBig) = true by decide, Bool.false_eq_true, ↓reduceIte]
  | bvar _ ht _ | fvar _ ht _ _ _ | sort _ ht _ _ | const0 _ ht _ | const1 _ ht _ _ _
  | const _ ht _ _ _ _ _ | app _ ht _ _ _ _ | lam _ ht _ _ _ _ | forallE _ ht _ _ _ _
  | letE _ ht _ _ _ _ _ _ _ _ | strLit _ ht _ _ _ | proj _ ht _ _ _ _ _ _ =>
    rw [ht] at hnt; exact absurd hnt (by decide)

/-- `strLitEq` soundness: equal UTF-8 byte slices decode to equal `String`s! -/
private theorem strBytesEqLoop_sound (a : ConIxArena) (s1Scr s2Scr : Bool) (o1 o2 len : Nat) :
    ∀ (rem i : Nat), i + rem = len →
      ConIxArena.strBytesEqLoop a s1Scr s2Scr o1 o2 len rem i = true →
      ∀ j, i ≤ j → j < len → a.strByteAt s1Scr (o1 + j) = a.strByteAt s2Scr (o2 + j)
  | 0, i, heq, _, j, hij, hjl => by omega
  | rem + 1, i, heq, hok, j, hij, hjl => by
    unfold ConIxArena.strBytesEqLoop at hok
    have hnf : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hok
    cases hne : (a.strByteAt s1Scr (o1 + i) != a.strByteAt s2Scr (o2 + i)) with
    | true => simp only [hne, ↓reduceIte] at hok; exact Bool.noConfusion hok
    | false =>
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
      have heqi : a.strByteAt s1Scr (o1 + i) = a.strByteAt s2Scr (o2 + i) := by
        cases hbeq : beqU8 (a.strByteAt s1Scr (o1 + i)) (a.strByteAt s2Scr (o2 + i)) with
        | true =>
          unfold beqU8 at hbeq
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hbeq))
        | false =>
          have : (a.strByteAt s1Scr (o1 + i) != a.strByteAt s2Scr (o2 + i)) = true := by
            show (!beqU8 _ _) = true; rw [hbeq]; rfl
          rw [this] at hne; exact Bool.noConfusion hne
      by_cases hji : j = i
      · subst hji; exact heqi
      · exact strBytesEqLoop_sound a s1Scr s2Scr o1 o2 len rem (i + 1) (by omega) hok j (by omega) hjl

private theorem strLitBytesLoop_congr (a : ConIxArena) (s1Scr s2Scr : Bool) (o1 o2 len : Nat)
    (heq : ∀ j < len, a.strByteAt s1Scr (o1 + j) = a.strByteAt s2Scr (o2 + j)) :
    ∀ (rem i : Nat) (acc : ByteArray),
      ConIxArena.strLitBytesLoop a s1Scr o1 len rem i acc =
      ConIxArena.strLitBytesLoop a s2Scr o2 len rem i acc
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    unfold ConIxArena.strLitBytesLoop
    cases hb : Nat.ble len i with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hilt : i < len := by
        by_cases h : i < len
        · exact h
        · exfalso; have := (nat_ble_eq_true len i).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
      rw [heq i hilt]
      exact strLitBytesLoop_congr a s1Scr s2Scr o1 o2 len heq rem (i + 1) _

theorem strLitEq_sound (a : ConIxArena) (e1 e2 : ExprId) {E1 E2 : Expr .anon}
    (h1 : ExprDenotes a e1 E1) (h2 : ExprDenotes a e2 E2)
    (heq : a.strLitEq e1 e2 = true) : E1 = E2 := by
  unfold ConIxArena.strLitEq at heq
  cases htags : (a.exprTag e1 != etagStrLit || a.exprTag e2 != etagStrLit) with
  | true => simp only [htags, ↓reduceIte] at heq; exact Bool.noConfusion heq
  | false =>
    simp only [htags, Bool.false_eq_true, ↓reduceIte] at heq
    have ht1 : a.exprTag e1 = etagStrLit := by
      cases h : (a.exprTag e1 == etagStrLit) with
      | true => exact (beqU32_eq_true _ _).mp h
      | false =>
        have : (a.exprTag e1 != etagStrLit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
        rw [this, Bool.true_or] at htags; exact Bool.noConfusion htags
    have ht2 : a.exprTag e2 = etagStrLit := by
      cases h : (a.exprTag e2 == etagStrLit) with
      | true => exact (beqU32_eq_true _ _).mp h
      | false =>
        have : (a.exprTag e2 != etagStrLit) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
        rw [this, Bool.or_true] at htags; exact Bool.noConfusion htags
    cases hlen : (a.exprArg1 e1 != a.exprArg1 e2) with
    | true => simp only [hlen, ↓reduceIte] at heq; exact Bool.noConfusion heq
    | false =>
      simp only [hlen, Bool.false_eq_true, ↓reduceIte] at heq
      have hlenEq : a.exprArg1 e1 = a.exprArg1 e2 := by
        cases h : (a.exprArg1 e1 == a.exprArg1 e2) with
        | true => exact (beqU32_eq_true _ _).mp h
        | false =>
          have : (a.exprArg1 e1 != a.exprArg1 e2) = true := by show (!beqU32 _ _) = true; exact congrArg (!·) h
          rw [this] at hlen; exact Bool.noConfusion hlen
      have hbytes := strBytesEqLoop_sound a (isScratchHandle (a.exprArg0 e1))
        (isScratchHandle (a.exprArg0 e2)) (a.strOffAt (a.exprArg0 e1)).toNat
        (a.strOffAt (a.exprArg0 e2)).toNat (a.exprArg1 e1).toNat (a.exprArg1 e1).toNat 0
        (Nat.zero_add _) heq
      cases h1 with
      | strLit _ _ _ _ _ =>
        cases h2 with
        | strLit _ _ _ _ _ =>
          congr 2; unfold ConIxArena.strLitToString
          rw [← hlenEq]
          exact congrArg (fun bs => match String.fromUTF8? bs with | some s => s | none => "")
            (strLitBytesLoop_congr a _ _ _ _ (a.exprArg1 e1).toNat
              (fun j hj => hbytes j (Nat.zero_le _) hj) (a.exprArg1 e1).toNat 0 ByteArray.empty)
        | bvar _ ht2' _ | fvar _ ht2' _ _ _ | sort _ ht2' _ _ | const0 _ ht2' _ | const1 _ ht2' _ _ _
        | const _ ht2' _ _ _ _ _ | app _ ht2' _ _ _ _ | lam _ ht2' _ _ _ _ | forallE _ ht2' _ _ _ _
        | letE _ ht2' _ _ _ _ _ _ _ _ | natImm _ ht2' _ _ | natBig _ ht2' _ _ | proj _ ht2' _ _ _ _ _ _ =>
          rw [ht2] at ht2'; exact absurd ht2' (by decide)
      | bvar _ ht1' _ | fvar _ ht1' _ _ _ | sort _ ht1' _ _ | const0 _ ht1' _ | const1 _ ht1' _ _ _
      | const _ ht1' _ _ _ _ _ | app _ ht1' _ _ _ _ | lam _ ht1' _ _ _ _ | forallE _ ht1' _ _ _ _
      | letE _ ht1' _ _ _ _ _ _ _ _ | natImm _ ht1' _ _ | natBig _ ht1' _ _ | proj _ ht1' _ _ _ _ _ _ =>
        rw [ht1] at ht1'; exact absurd ht1' (by decide)

/-! ### Expression Metadata Invariants (`ExprNoLP`, `ProofFastSpec`, `ExprMetaOk`, `ArenaInv`) -/

/-- Semantic level-parameter independence of an expression (justifies `!exprHasLP` O(1) skip). -/
@[expose] def ExprNoLP : Expr .anon → Prop
  | .bvar _ | .lit _ => True
  | .fvar _ ty => ExprNoLP ty
  | .sort u => ∀ φ₁ φ₂, Level.eval φ₁ u = Level.eval φ₂ u
  | .const _ us => ∀ u ∈ us, ∀ φ₁ φ₂, Level.eval φ₁ u = Level.eval φ₂ u
  | .app f x => ExprNoLP f ∧ ExprNoLP x
  | .lam ty b mb | .forallE ty b mb =>
      ExprNoLP ty ∧ ExprNoLP b ∧ (mb.pw = .never ∨ mb.pw = .ifAllZero [])
  | .letE ty v b _ => ExprNoLP ty ∧ ExprNoLP v ∧ ExprNoLP b
  | .proj _ _ s => ExprNoLP s

/-- Structural type-former `Prop` specification matching `isTypeSortPropArena` and `PropRead.typeSortPW`. -/
@[expose] def TypeSortPropSpec (cenv : ConIxEnv) (E : Expr .anon) : Prop :=
  (∃ d b, E = .forallE d b { pw := .ifAllZero [] }) ∨
  (∃ (dcid : ConstId) (dus : List Level),
    E.getAppFn = .const (cenv.keyOfCid dcid) dus ∧
    dcid.toNat < cenv.consts.size ∧
    (cmetaPropFlags (cenv.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) ∧
    cmetaTypeArity (cenv.consts.meta0At dcid) ≠ (0xFFFF : UInt32) ∧
    E.numArgs = (cmetaTypeArity (cenv.consts.meta0At dcid)).toNat ∧
    dus.length = (cmetaNumLvls (cenv.consts.meta0At dcid)).toNat)

/-- Structural `infoIsProofFast` specification (independent of task limit; checked for visibility
by `checkProofFastVisible` at read time). Includes `E.getAppFn = .sort .zero` so `blankHandle`
and any `mkApp` over it satisfy the invariant trivially while `checkProofFastVisible` rejects them. -/
@[expose] def ProofFastSpec (cenv : ConIxEnv) (E : Expr .anon) : Prop :=
  E.getAppFn = .sort .zero ∨
  (∃ (cid : ConstId) (us : List Level),
    E.getAppFn = .const (cenv.keyOfCid cid) us ∧
    cid.toNat < cenv.consts.size ∧
    (cmetaPropFlags (cenv.consts.meta0At cid) &&& pflagAlwaysProp) ≠ (0 : UInt32) ∧
    us.length = (cmetaNumLvls (cenv.consts.meta0At cid)).toNat) ∨
  (∃ (fid : Nat) (dom : Expr .anon),
    E.getAppFn = .fvar fid dom ∧ TypeSortPropSpec cenv dom)

/-- Cached metadata soundness for a denoted expression node. -/
structure ExprMetaOk (a : ConIxArena) (e : ExprId) (E : Expr .anon) : Prop where
  mask      : BVarMaskInv E (a.exprMaskLo e) (a.exprMaskHi e)
  bvb       : a.exprBVarBound e ≠ bvarSat16 → E.bvarBound ≤ (a.exprBVarBound e).toNat
  noFVar    : a.exprHasFVar e = false → E.hasFvar = false
  noLP      : a.exprHasLP e = false → ExprNoLP E
  proofFast : a.exprIsProofFast e = true → ProofFastSpec a.env E

/-- DAG child-closure invariant for real expression nodes in `ConIxArena`. -/
@[expose] def ArenaExprClosed (a : ConIxArena) : Prop :=
  ∀ e : ExprId, RealExprHandle a e →
    (a.exprTag e = etagFVar → RealExprHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagSort → LiveLvlHandle a (a.exprArg0 e)) ∧
    (a.exprTag e = etagConst1 → LiveLvlHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagConst → LiveLvlSlice a (a.exprArg1 e) ∧
      ∀ i < lvlSliceLen (a.exprArg1 e), LiveLvlHandle a (a.lvlSliceElemAt (a.exprArg1 e) i)) ∧
    ((a.exprTag e = etagApp ∨ a.exprTag e = etagLam ∨ a.exprTag e = etagForallE) →
      RealExprHandle a (a.exprArg0 e) ∧ RealExprHandle a (a.exprArg1 e)) ∧
    (a.exprTag e = etagLetE →
      RealExprHandle a (a.exprArg0 e) ∧ LiveExtraHandle a (a.exprArg1 e) ∧
      RealExprHandle a (a.extra0At (a.exprArg1 e)) ∧ RealExprHandle a (a.extra1At (a.exprArg1 e))) ∧
    (a.exprTag e = etagNatBig → LiveNatHandle a (a.exprArg0 e)) ∧
    (a.exprTag e = etagStrLit → LiveStrHandle a (a.exprArg0 e) (a.exprArg1 e).toNat) ∧
    (a.exprTag e = etagProj →
      LiveExtraHandle a (a.exprArg1 e) ∧ RealExprHandle a (a.extra1At (a.exprArg1 e)))

/-- Complete level + expression arena soundness invariant. -/
structure ArenaInv (a : ConIxArena) : Prop where
  lvlInv       : ArenaLvlInv a
  envMax       : a.env.exprs.totalSize.toNat < maxPhaseAHandles
  envNullZero  : a.env.exprs.infoAt (0 : UInt32) = (0 : UInt32)
  scrCountGe2  : 2 ≤ a.scratchExprs.exprCount.toNat
  scrSlot0Zero : a.scratchExprs.infoAt 0 = (0 : UInt32)
  scrSlot1Zero : a.scratchExprs.infoAt 1 = (0 : UInt32)
  sizesOk      : ScratchExprSizesOk a.scratchExprs
  envWF        : a.env.wellFormed
  exprClosed   : ArenaExprClosed a
  metaOk       : ∀ {e E}, ExprDenotes a e E → ExprMetaOk a e E
  substMemoOk  : SubstMemoSoAOk a.scratchExprs

private theorem realExprHandle_of_live_info_ne_zero {a : ConIxArena} (hi : ArenaInv a)
    {e : ExprId} (hl : LiveExprHandle a e) (hne : a.exprInfo e ≠ (0 : UInt32)) :
    RealExprHandle a e := by
  unfold LiveExprHandle at hl; unfold RealExprHandle
  cases hs : isScratchHandle e with
  | true =>
    simp only [hs, ↓reduceIte] at hl ⊢
    refine ⟨?_, hl⟩
    by_cases h0 : scratchIndex e = 0
    · exfalso; apply hne; unfold ConIxArena.exprInfo; simp [hs, h0, hi.scrSlot0Zero]
    · by_cases h1 : scratchIndex e = 1
      · exfalso; apply hne; unfold ConIxArena.exprInfo; simp [hs, h1, hi.scrSlot1Zero]
      · omega
  | false =>
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hl ⊢
    refine ⟨?_, hl⟩
    by_cases h0 : e.toNat = 0
    · exfalso; apply hne
      have he0 : e = (0 : UInt32) := u32_eq_of_toNat_eq h0
      subst he0; unfold ConIxArena.exprInfo; simp [hs, hi.envNullZero]
    · omega

theorem exprDenotes_of_same_slot {a : ConIxArena} {e f : ExprId} {E : Expr .anon}
    (hf : RealExprHandle a f)
    (hi : a.exprInfo f = a.exprInfo e) (h0 : a.exprArg0 f = a.exprArg0 e) (h1 : a.exprArg1 f = a.exprArg1 e)
    (hd : ExprDenotes a e E) : ExprDenotes a f E := by
  have ht : a.exprTag f = a.exprTag e := by unfold ConIxArena.exprTag; rw [hi]
  have hpw : a.exprPwCode f = a.exprPwCode e := by unfold ConIxArena.exprPwCode; rw [hi]
  cases hd with
  | bvar _ ht' ha0' => exact .bvar hf (ht.trans ht') (h0.trans ha0')
  | fvar _ ht' ha0' ha1' hty => exact .fvar hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hty
  | sort _ ht' ha0' hu => exact .sort hf (ht.trans ht') (h0.trans ha0') hu
  | const0 _ ht' ha0' => exact .const0 hf (ht.trans ht') (h0.trans ha0')
  | const1 _ ht' ha0' ha1' hu => exact .const1 hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hu
  | const _ ht' ha0' ha1' hsl hlen hus =>
    exact .const hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hsl hlen hus
  | app _ ht' ha0' ha1' hF hX => exact .app hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hF hX
  | lam _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .lam hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | forallE _ ht' ha0' ha1' hD hB =>
    rw [← hpw]; exact .forallE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hD hB
  | letE _ ht' ha0' ha1' hex hx0 hx1 hT hV hB =>
    exact .letE hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hT hV hB
  | natImm _ ht' ha0' ha1' => exact .natImm hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1')
  | natBig _ ht' ha0' hnat => exact .natBig hf (ht.trans ht') (h0.trans ha0') hnat
  | strLit _ ht' ha0' ha1' hstr =>
    have hs : a.strLitToString f = a.strLitToString e := by
      unfold ConIxArena.strLitToString; rw [h0, h1]
    rw [← hs]; exact .strLit hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hstr
  | proj _ ht' ha0' ha1' hex hx0 hx1 hS =>
    exact .proj hf (ht.trans ht') (h0.trans ha0') (h1.trans ha1') hex hx0 hx1 hS

private theorem exprDenotes_restrict {a a' : ConIxArena} (hext : ArenaExt a a')
    (hlcl : ArenaLvlClosed a) (hecl : ArenaExprClosed a) :
    ∀ {e : ExprId} {E : Expr .anon}, ExprDenotes a' e E → RealExprHandle a e → ExprDenotes a e E := by
  intro e E hd
  induction hd with
  | @bvar e idx _ ht ha0 =>
    intro hr
    exact .bvar hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
  | @fvar e fid ty Ty _ ht ha0 ha1 _ ih =>
    intro hr
    have ht' : a.exprTag e = etagFVar := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = fid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ty := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    exact .fvar hr ht' ha0' ha1' (ih (ha1' ▸ (hecl e hr).1 ht'))
  | @sort e u L _ ht ha0 hu =>
    intro hr
    have ht' : a.exprTag e = etagSort := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = u := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    exact .sort hr ht' ha0' (lvlDenotes_restrict hext hlcl hu (ha0' ▸ (hecl e hr).2.1 ht'))
  | @const0 e cid _ ht ha0 =>
    intro hr
    rw [hext.env_eq_get]
    exact .const0 hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
  | @const1 e cid u L _ ht ha0 ha1 hu =>
    intro hr
    have ht' : a.exprTag e = etagConst1 := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = cid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = u := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    rw [hext.env_eq_get]
    exact .const1 hr ht' ha0' ha1' (lvlDenotes_restrict hext hlcl hu (ha1' ▸ (hecl e hr).2.2.1 ht'))
  | @const e cid p us _ ht ha0 ha1 _ hlen hus =>
    intro hr
    have ht' : a.exprTag e = etagConst := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = cid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = p := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hsl, hlvs⟩ := (hecl e hr).2.2.2.1 ht'
    rw [ha1'] at hsl hlvs
    rw [hext.env_eq_get]
    refine .const hr ht' ha0' ha1' hsl hlen ?_
    intro i hi
    have h1 := hus i hi
    rw [hext.lvlSliceElemAt_eq hsl (hlen ▸ hi)] at h1
    exact lvlDenotes_restrict hext hlcl h1 (hlvs i (hlen ▸ hi))
  | @app e f x F X _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagApp := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = f := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = x := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hf, hx⟩ := (hecl e hr).2.2.2.2.1 (Or.inl ht')
    exact .app hr ht' ha0' ha1' (ih0 (ha0' ▸ hf)) (ih1 (ha1' ▸ hx))
  | @lam e dom body Dom Body _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagLam := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = dom := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = body := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hd, hb⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inl ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .lam hr ht' ha0' ha1' (ih0 (ha0' ▸ hd)) (ih1 (ha1' ▸ hb))
  | @forallE e dom body Dom Body _ ht ha0 ha1 _ _ ih0 ih1 =>
    intro hr
    have ht' : a.exprTag e = etagForallE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = dom := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = body := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hd, hb⟩ := (hecl e hr).2.2.2.2.1 (Or.inr (Or.inr ht'))
    rw [hext.exprPwCode_eq hr.toLive]
    exact .forallE hr ht' ha0' ha1' (ih0 (ha0' ▸ hd)) (ih1 (ha1' ▸ hb))
  | @letE e ty ex v b Ty V B _ ht ha0 ha1 _ hx0 hx1 _ _ _ iht ihv ihb =>
    intro hr
    have ht' : a.exprTag e = etagLetE := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = ty := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hty, hex, hv, hb⟩ := (hecl e hr).2.2.2.2.2.1 ht'
    rw [ha1'] at hex hv hb
    have hx0' : a.extra0At ex = v := by rw [← hext.extra0At_eq hex]; exact hx0
    have hx1' : a.extra1At ex = b := by rw [← hext.extra1At_eq hex]; exact hx1
    exact .letE hr ht' ha0' ha1' hex hx0' hx1'
      (iht (ha0' ▸ hty)) (ihv (hx0' ▸ hv)) (ihb (hx1' ▸ hb))
  | @natImm e lo hi _ ht ha0 ha1 =>
    intro hr
    exact .natImm hr (by rw [← hext.exprTag_eq hr.toLive]; exact ht)
      (by rw [← hext.exprArg0_eq hr.toLive]; exact ha0)
      (by rw [← hext.exprArg1_eq hr.toLive]; exact ha1)
  | @natBig e nh _ ht ha0 _ =>
    intro hr
    have ht' : a.exprTag e = etagNatBig := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = nh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have hnat : LiveNatHandle a nh := ha0' ▸ (hecl e hr).2.2.2.2.2.2.1 ht'
    rw [hext.natPoolAt_eq hnat]
    exact .natBig hr ht' ha0' hnat
  | @strLit e sh len _ ht ha0 ha1 _ =>
    intro hr
    have ht' : a.exprTag e = etagStrLit := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = sh := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = len := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have hstr : LiveStrHandle a sh len.toNat := by
      have := (hecl e hr).2.2.2.2.2.2.2.1 ht'; rwa [ha0', ha1'] at this
    have hstreq : a'.strLitToString e = a.strLitToString e := by
      unfold ConIxArena.strLitToString; dsimp only
      rw [hext.exprArg0_eq hr.toLive, hext.exprArg1_eq hr.toLive, ha0', ha1', hext.strOffAt_eq hstr]
      rw [hext.strLitBytesLoop_eq (isScratchHandle sh) (a.strOffAt sh).toNat len.toNat (fun hs => by
        unfold LiveStrHandle at hstr; rw [hs] at hstr; exact hstr.2)]
    rw [hstreq]
    exact .strLit hr ht' ha0' ha1' hstr
  | @proj e scid ex fidx sub Sub _ ht ha0 ha1 _ hx0 hx1 _ ih =>
    intro hr
    have ht' : a.exprTag e = etagProj := by rw [← hext.exprTag_eq hr.toLive]; exact ht
    have ha0' : a.exprArg0 e = scid := by rw [← hext.exprArg0_eq hr.toLive]; exact ha0
    have ha1' : a.exprArg1 e = ex := by rw [← hext.exprArg1_eq hr.toLive]; exact ha1
    have ⟨hex, hsub⟩ := (hecl e hr).2.2.2.2.2.2.2.2 ht'
    rw [ha1'] at hex hsub
    have hx0' : a.extra0At ex = fidx := by rw [← hext.extra0At_eq hex]; exact hx0
    have hx1' : a.extra1At ex = sub := by rw [← hext.extra1At_eq hex]; exact hx1
    rw [hext.env_eq_get]
    exact .proj hr ht' ha0' ha1' hex hx0' hx1' (ih (hx1' ▸ hsub))

/-- Lifting `ArenaInv` across any `ArenaExt` that preserves `exprCount` (e.g., level allocations,
`allocExtra`, `allocLvlSlice`, `allocNat`, `strOff`/`strBytes` writes). -/
theorem arenaInv_of_same_exprCount {a a' : ConIxArena} (hi : ArenaInv a)
    (hext : ArenaExt a a') (hlvl : ArenaLvlInv a') (hsz : ScratchExprSizesOk a'.scratchExprs)
    (hcnt : a'.scratchExprs.exprCount = a.scratchExprs.exprCount) :
    ArenaInv a' := by
  have hreal_iff : ∀ e, RealExprHandle a' e → RealExprHandle a e := by
    intro e hr; unfold RealExprHandle at hr ⊢
    cases hs : isScratchHandle e with
    | true => simp only [hs, ↓reduceIte] at hr ⊢; rwa [← hcnt]
    | false => simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢; rw [← hext.env_eq_get]; exact hr
  refine ⟨hlvl, by rw [hext.env_eq_get]; exact hi.envMax,
          by rw [hext.env_eq_get]; exact hi.envNullZero,
          by rw [hcnt]; exact hi.scrCountGe2,
          by rw [hext.exprExt.info_agree 0 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot0Zero,
          by rw [hext.exprExt.info_agree 1 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot1Zero,
          hsz, by rw [hext.env_eq_get]; exact hi.envWF, ?_, ?_, hext.exprExt.substMemo_pres hi.substMemoOk⟩
  · intro e hr'
    have hr := hreal_iff e hr'
    have hcl := hi.exprClosed e hr
    have htEq := hext.exprTag_eq hr.toLive
    have ha0Eq := hext.exprArg0_eq hr.toLive
    have ha1Eq := hext.exprArg1_eq hr.toLive
    refine ⟨fun ht => by rw [ha1Eq]; exact hext.realExpr_mono (hcl.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha0Eq]; exact hext.liveLvl_mono (hcl.2.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha1Eq]; exact hext.liveLvl_mono (hcl.2.2.1 (htEq.symm.trans ht)),
            fun ht => by
              have ⟨hsl, hlvs⟩ := hcl.2.2.2.1 (htEq.symm.trans ht)
              rw [ha1Eq]; refine ⟨hext.liveLvlSlice_mono hsl, fun i hii => ?_⟩
              rw [hext.lvlSliceElemAt_eq hsl hii]; exact hext.liveLvl_mono (hlvs i hii),
            fun ht => by
              have ⟨c0, c1⟩ := hcl.2.2.2.2.1 (by rcases ht with h | h | h <;> rw [htEq] at h <;> simp [h])
              rw [ha0Eq, ha1Eq]; exact ⟨hext.realExpr_mono c0, hext.realExpr_mono c1⟩,
            fun ht => by
              have ⟨c0, hex, cx0, cx1⟩ := hcl.2.2.2.2.2.1 (htEq.symm.trans ht)
              rw [ha0Eq, ha1Eq, hext.extra0At_eq hex, hext.extra1At_eq hex]
              exact ⟨hext.realExpr_mono c0, hext.liveExtra_mono hex, hext.realExpr_mono cx0, hext.realExpr_mono cx1⟩,
            fun ht => by rw [ha0Eq]; exact hext.liveNat_mono (hcl.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
            fun ht => by rw [ha0Eq, ha1Eq]; exact hext.liveStr_mono (hcl.2.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
            fun ht => by
              have ⟨hex, cx1⟩ := hcl.2.2.2.2.2.2.2.2 (htEq.symm.trans ht)
              rw [ha1Eq, hext.extra1At_eq hex]
              exact ⟨hext.liveExtra_mono hex, hext.realExpr_mono cx1⟩⟩
  · intro e E hd'
    have hr := hreal_iff e hd'.real
    have hd := exprDenotes_restrict hext hi.lvlInv.closed hi.exprClosed hd' hr
    have hm := hi.metaOk hd
    exact ⟨by rw [hext.exprMaskLo_eq hr.toLive, hext.exprMaskHi_eq hr.toLive]; exact hm.mask,
           by rw [hext.exprBVarBound_eq hr.toLive]; exact hm.bvb,
           by rw [hext.exprHasFVar_eq hr.toLive]; exact hm.noFVar,
           by rw [hext.exprHasLP_eq hr.toLive]; exact hm.noLP,
           by rw [hext.exprIsProofFast_eq hr.toLive, hext.env_eq_get]; exact hm.proofFast⟩

/-- Lifting `ArenaInv` across adding one new scratch expression node `id = mkScratchHandle a.scratchExprs.exprCount`. -/
private theorem arenaInv_extend_one {a a' : ConIxArena} {id : ExprId} {Enew : Expr .anon}
    (hi : ArenaInv a) (hext : ArenaExt a a') (hlvl : ArenaLvlInv a') (hsz : ScratchExprSizesOk a'.scratchExprs)
    (hid : id = mkScratchHandle a.scratchExprs.exprCount.toNat)
    (hcnt : a'.scratchExprs.exprCount.toNat = a.scratchExprs.exprCount.toNat + 1)
    (hden : ExprDenotes a' id Enew)
    (hmeta : ExprMetaOk a' id Enew)
    (hchFVar : a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id))
    (hchSort : a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id))
    (hchC1 : a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id))
    (hchC : a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
      ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i))
    (hchBin : (a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
      RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id))
    (hchLet : a'.exprTag id = etagLetE →
      RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
      RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))
    (hchNat : a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id))
    (hchStr : a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat)
    (hchProj : a'.exprTag id = etagProj →
      LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) :
    ArenaInv a' := by
  have hclt : a.scratchExprs.exprCount.toNat < a.scratchExprs.exprCap.toNat := by
    have := hsz.2.1; rw [hext.exprExt.exprCap_eq] at this; omega
  have hsi : scratchIndex id = a.scratchExprs.exprCount.toNat := by
    rw [hid]; exact scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; omega)
  have hscrId : isScratchHandle id = true := by rw [hid]; exact isScratchHandle_mkScratchHandle _
  have hsame : ∀ e : ExprId, isScratchHandle e = true → scratchIndex e = a.scratchExprs.exprCount.toNat →
      a'.exprInfo e = a'.exprInfo id ∧ a'.exprTag e = a'.exprTag id ∧
      a'.exprArg0 e = a'.exprArg0 id ∧ a'.exprArg1 e = a'.exprArg1 id ∧
      a'.exprMaskLo e = a'.exprMaskLo id ∧ a'.exprMaskHi e = a'.exprMaskHi id ∧
      a'.exprBVarBound e = a'.exprBVarBound id ∧ a'.exprHasFVar e = a'.exprHasFVar id ∧
      a'.exprHasLP e = a'.exprHasLP id ∧ a'.exprIsProofFast e = a'.exprIsProofFast id := by
    intro e hse hie
    have hiEq : a'.exprInfo e = a'.exprInfo id := by
      unfold ConIxArena.exprInfo; simp [hse, hscrId, hie, hsi]
    refine ⟨hiEq, by unfold ConIxArena.exprTag; rw [hiEq],
            by unfold ConIxArena.exprArg0; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprArg1; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprMaskLo; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprMaskHi; simp [hse, hscrId, hie, hsi],
            by unfold ConIxArena.exprBVarBound; rw [hiEq],
            by unfold ConIxArena.exprHasFVar; rw [hiEq],
            by unfold ConIxArena.exprHasLP; rw [hiEq],
            by unfold ConIxArena.exprIsProofFast; rw [hiEq]⟩
  have hrealCases : ∀ e : ExprId, RealExprHandle a' e →
      RealExprHandle a e ∨ (isScratchHandle e = true ∧ scratchIndex e = a.scratchExprs.exprCount.toNat) := by
    intro e hr
    unfold RealExprHandle at hr ⊢
    cases hs : isScratchHandle e with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hr ⊢
      left; rw [← hext.env_eq_get]; exact hr
    | true =>
      simp only [hs, ↓reduceIte] at hr ⊢
      by_cases heq : scratchIndex e = a.scratchExprs.exprCount.toNat
      · exact Or.inr ⟨trivial, heq⟩
      · exact Or.inl ⟨hr.1, by omega⟩
  refine ⟨hlvl, by rw [hext.env_eq_get]; exact hi.envMax,
          by rw [hext.env_eq_get]; exact hi.envNullZero,
          by have := hi.scrCountGe2; omega,
          by rw [hext.exprExt.info_agree 0 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot0Zero,
          by rw [hext.exprExt.info_agree 1 (by have := hi.scrCountGe2; omega)]; exact hi.scrSlot1Zero,
          hsz, by rw [hext.env_eq_get]; exact hi.envWF, ?_, ?_, hext.exprExt.substMemo_pres hi.substMemoOk⟩
  · intro e hr'
    rcases hrealCases e hr' with hr | ⟨hse, hie⟩
    · have hcl := hi.exprClosed e hr
      have htEq := hext.exprTag_eq hr.toLive
      have ha0Eq := hext.exprArg0_eq hr.toLive
      have ha1Eq := hext.exprArg1_eq hr.toLive
      refine ⟨fun ht => by rw [ha1Eq]; exact hext.realExpr_mono (hcl.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha0Eq]; exact hext.liveLvl_mono (hcl.2.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha1Eq]; exact hext.liveLvl_mono (hcl.2.2.1 (htEq.symm.trans ht)),
              fun ht => by
                have ⟨hsl, hlvs⟩ := hcl.2.2.2.1 (htEq.symm.trans ht)
                rw [ha1Eq]; refine ⟨hext.liveLvlSlice_mono hsl, fun i hii => ?_⟩
                rw [hext.lvlSliceElemAt_eq hsl hii]; exact hext.liveLvl_mono (hlvs i hii),
              fun ht => by
                have ⟨c0, c1⟩ := hcl.2.2.2.2.1 (by rcases ht with h | h | h <;> rw [htEq] at h <;> simp [h])
                rw [ha0Eq, ha1Eq]; exact ⟨hext.realExpr_mono c0, hext.realExpr_mono c1⟩,
              fun ht => by
                have ⟨c0, hex, cx0, cx1⟩ := hcl.2.2.2.2.2.1 (htEq.symm.trans ht)
                rw [ha0Eq, ha1Eq, hext.extra0At_eq hex, hext.extra1At_eq hex]
                exact ⟨hext.realExpr_mono c0, hext.liveExtra_mono hex, hext.realExpr_mono cx0, hext.realExpr_mono cx1⟩,
              fun ht => by rw [ha0Eq]; exact hext.liveNat_mono (hcl.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
              fun ht => by rw [ha0Eq, ha1Eq]; exact hext.liveStr_mono (hcl.2.2.2.2.2.2.2.1 (htEq.symm.trans ht)),
              fun ht => by
                have ⟨hex, cx1⟩ := hcl.2.2.2.2.2.2.2.2 (htEq.symm.trans ht)
                rw [ha1Eq, hext.extra1At_eq hex]
                exact ⟨hext.liveExtra_mono hex, hext.realExpr_mono cx1⟩⟩
    · obtain ⟨_, ht, h0, h1, _⟩ := hsame e hse hie
      rw [ht, h0, h1]
      exact ⟨hchFVar, hchSort, hchC1, hchC, hchBin, hchLet, hchNat, hchStr, hchProj⟩
  · intro e E hd'
    rcases hrealCases e hd'.real with hr | ⟨hse, hie⟩
    · have hd := exprDenotes_restrict hext hi.lvlInv.closed hi.exprClosed hd' hr
      have hm := hi.metaOk hd
      exact ⟨by rw [hext.exprMaskLo_eq hr.toLive, hext.exprMaskHi_eq hr.toLive]; exact hm.mask,
             by rw [hext.exprBVarBound_eq hr.toLive]; exact hm.bvb,
             by rw [hext.exprHasFVar_eq hr.toLive]; exact hm.noFVar,
             by rw [hext.exprHasLP_eq hr.toLive]; exact hm.noLP,
             by rw [hext.exprIsProofFast_eq hr.toLive, hext.env_eq_get]; exact hm.proofFast⟩
    · obtain ⟨hiEq, _, h0, h1, hlo, hhi, hbvb, hfv, hlp, hpf⟩ := hsame e hse hie
      have hd'' := exprDenotes_of_same_slot hden.real hiEq.symm h0.symm h1.symm hd'
      obtain rfl := hd''.det hden
      exact ⟨by rw [hlo, hhi]; exact hmeta.mask,
             by rw [hbvb]; exact hmeta.bvb,
             by rw [hfv]; exact hmeta.noFVar,
             by rw [hlp]; exact hmeta.noLP,
             by rw [hpf]; exact hmeta.proofFast⟩

/-! ### Auxiliary Arena Helper Lemmas (`satSucc16`, `satPred16`, `allocNat`, `allocLvlSlice`, `mkScratchExpr2`) -/

private theorem u32_and_0xffff {x : UInt32} (hx : x.toNat < 2 ^ 16) :
    x &&& (0xFFFF : UInt32) = x :=
  u32_and_mask_lt_m (k := 16) (by decide) hx

private theorem u32_and_0xff {x : UInt32} (hx : x.toNat < 2 ^ 8) :
    x &&& (0xFF : UInt32) = x :=
  u32_and_mask_lt_m (k := 8) (by decide) hx

private theorem bvb_lt_2_16 (a : ConIxArena) (e : ExprId) :
    (a.exprBVarBound e).toNat < 2 ^ 16 := by
  unfold ConIxArena.exprBVarBound infoBVarBound
  rw [UInt32.toNat_shiftRight]
  have hlt := UInt32.toNat_lt (a.exprInfo e)
  change (a.exprInfo e).toNat >>> 16 < 2 ^ 16
  rw [Nat.shiftRight_eq_div_pow]; omega

private theorem u32Max_lt_2_16 {x y : UInt32} (hx : x.toNat < 2 ^ 16) (hy : y.toNat < 2 ^ 16) :
    (u32Max x y).toNat < 2 ^ 16 := by
  unfold u32Max; split <;> assumption

private theorem satSucc16_lt_2_16 (n : Nat) : (satSucc16 n).toNat < 2 ^ 16 := by
  unfold satSucc16 bvarSat16
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [↓reduceIte]; decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h : n + 1 < 65535
      · exact h
      · exfalso; have := (nat_ble_eq_true 65535 (n + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satSucc16_ge (n : Nat) (h : satSucc16 n ≠ bvarSat16) :
    n + 1 ≤ (satSucc16 n).toNat := by
  unfold satSucc16 at h ⊢
  cases hb : Nat.ble 65535 (n + 1) with
  | true => simp only [hb, ↓reduceIte] at h; exact absurd rfl h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : n + 1 < 65535 := by
      by_cases h0 : n + 1 < 65535
      · exact h0
      · exfalso; have := (nat_ble_eq_true 65535 (n + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
    rw [u32_ofNat_toNat (by omega)]; omega

private theorem satPred16_lt_2_16 {b : UInt32} (hb : b.toNat < 2 ^ 16) :
    (satPred16 b).toNat < 2 ^ 16 := by
  unfold satPred16
  split
  · decide
  · split
    · decide
    · rename_i hne0
      have hpos : 0 < b.toNat := by
        by_cases h0 : b.toNat = 0
        · exfalso; exact hne0 ((beqU32_eq_true _ _).mpr (u32_eq_of_toNat_eq h0))
        · omega
      rw [u32_sub_toNat (by change 1 ≤ b.toNat; omega)]; change b.toNat - 1 < 2 ^ 16; omega

private theorem satPred16_sound {b : UInt32} {n : Nat}
    (h : b ≠ bvarSat16 → n ≤ b.toNat) (hne : satPred16 b ≠ bvarSat16) :
    n - 1 ≤ (satPred16 b).toNat := by
  unfold satPred16 at hne ⊢
  by_cases hsat : (b == bvarSat16) = true
  · simp only [hsat, ↓reduceIte] at hne; exact absurd rfl hne
  · simp only [hsat, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    have hnsat : b ≠ bvarSat16 := fun heq => hsat ((beqU32_eq_true _ _).mpr heq)
    have hle := h hnsat
    by_cases hz : (b == (0 : UInt32)) = true
    · simp only [hz, ↓reduceIte]
      have hb0 : b = (0 : UInt32) := (beqU32_eq_true _ _).mp hz
      subst hb0; change n - 1 ≤ 0; change n ≤ 0 at hle; omega
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < b.toNat := by
        by_cases h0 : b.toNat = 0
        · exfalso; exact hz ((beqU32_eq_true _ _).mpr (u32_eq_of_toNat_eq h0))
        · omega
      rw [u32_sub_toNat (by change 1 ≤ b.toNat; omega)]; change n - 1 ≤ b.toNat - 1; omega

private theorem u32Max_ne_sat {x y : UInt32} (h : u32Max x y ≠ bvarSat16)
    (hx : x.toNat < 2 ^ 16) (hy : y.toNat < 2 ^ 16) :
    x ≠ bvarSat16 ∧ y ≠ bvarSat16 ∧ x.toNat ≤ (u32Max x y).toNat ∧ y.toNat ≤ (u32Max x y).toNat := by
  have hsat : bvarSat16.toNat = 65535 := by decide
  unfold u32Max at h ⊢
  cases hle : u32Le x y with
  | true =>
    simp only [hle, ↓reduceIte] at h
    simp only [↓reduceIte]
    have hxy := (u32Le_eq_true _ _).mp hle
    have hny : y.toNat ≠ 65535 := fun heq => h (u32_eq_of_toNat_eq (heq.trans hsat.symm))
    exact ⟨fun heq => by subst heq; omega, h, hxy, Nat.le_refl _⟩
  | false =>
    simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnx : x.toNat ≠ 65535 := fun heq => h (u32_eq_of_toNat_eq (heq.trans hsat.symm))
    have hyx : y.toNat ≤ x.toNat := by
      by_cases h0 : x.toNat ≤ y.toNat
      · exfalso; have := (u32Le_eq_true x y).mpr h0; rw [this] at hle; exact Bool.noConfusion hle
      · omega
    exact ⟨h, fun heq => by subst heq; omega, Nat.le_refl _, hyx⟩

private theorem decodePwCode8_lt_oneBase {pw : UInt32} (h : u32Le pwCodeOneBase pw = false) :
    decodePwCode8 pw = .never ∨ decodePwCode8 pw = .ifAllZero [] := by
  have hlt : pw.toNat < 3 := by
    by_cases h0 : pw.toNat < 3
    · exact h0
    · exfalso; have := (u32Le_eq_true pwCodeOneBase pw).mpr (by change 3 ≤ pw.toNat; omega)
      rw [this] at h; exact Bool.noConfusion h
  unfold decodePwCode8
  by_cases h1 : (pw == pwCodeNever) = true
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (pw == pwCodeAlways) = true
    · simp only [h2, ↓reduceIte, or_true]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, h, Bool.false_and]
      have h3 : u32Le pwCodeTwoBase pw = false := by
        cases hb : u32Le pwCodeTwoBase pw with
        | false => rfl
        | true => have := (u32Le_eq_true _ _).mp hb; change 131 ≤ pw.toNat at this; omega
      simp only [h3, Bool.false_and, Bool.false_eq_true, ↓reduceIte, true_or]

private theorem isSentinel32_mkScratchHandle_any (idx : Nat) :
    isSentinel32 (mkScratchHandle idx) = false := by
  unfold isSentinel32 mkScratchHandle scratchFlag32 scratchIdxMask32
  have hlt : ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))).toNat <
      falseSentinel32.toNat := by
    have hf : falseSentinel32.toNat = 0xFFFFFFFC := by decide
    rw [hf]
    have hlt30 : ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))).toNat < 2 ^ 30 := by
      have h1 : (0x20000000 : UInt32).toNat < 2 ^ 30 := by decide
      have h2 : (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32)).toNat < 2 ^ 30 := by
        have := Nat.and_le_right (n := (UInt32.ofNat idx).toNat) (m := (0x1FFFFFFF : UInt32).toNat)
        have hmask : (0x1FFFFFFF : UInt32).toNat = 2 ^ 29 - 1 := by decide
        rw [UInt32.toNat_and]; omega
      rw [UInt32.toNat_or]; exact Nat.or_lt_two_pow h1 h2
    omega
  cases hb : u32Le falseSentinel32 ((0x20000000 : UInt32) ||| (UInt32.ofNat idx &&& (0x1FFFFFFF : UInt32))) with
  | false => rfl
  | true => have := (u32Le_eq_true _ _).mp hb; omega

private theorem lvlDenotes_with_exprs {eb : ConIxEnvBox} {sl : ScratchLevelSoA}
    {se1 se2 : ScratchExprSoA} {u : LevelId} {L : Level}
    (h : LvlDenotes ⟨eb, sl, se1⟩ u L) : LvlDenotes ⟨eb, sl, se2⟩ u L := by
  induction h with
  | zero hl ht => exact .zero hl ht
  | succ hl ht ha _ ih => exact .succ hl ht ha ih
  | max hl ht ha0 ha1 _ _ ih0 ih1 => exact .max hl ht ha0 ha1 ih0 ih1
  | imax hl ht ha0 ha1 _ _ ih0 ih1 => exact .imax hl ht ha0 ha1 ih0 ih1
  | param hl ht ha => exact .param hl ht ha

theorem arenaLvlInv_of_eq {a a' : ConIxArena} (h : ArenaLvlInv a)
    (heb : a'.envBox = a.envBox) (hsl : a'.scratchLvls = a.scratchLvls) :
    ArenaLvlInv a' := by
  rcases a with ⟨eb, sl, se⟩; rcases a' with ⟨eb', sl', se'⟩
  dsimp only at heb hsl; subst heb; subst hsl
  exact ⟨h.envZeroPos, h.envMax, h.envTag0, h.sizesOk, h.closed,
    fun hd => h.flagsSound (lvlDenotes_with_exprs hd)⟩

private theorem packInfo_ne_zero_of_tag (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (ht : etag.toNat < 16) (hne : etag ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := by
  intro hz
  have := congrArg infoTag hz
  rw [infoTag_packInfo _ _ _ _ _ _ _ ht] at this
  exact hne (this.trans (by decide))

private theorem packInfo_ne_zero_of_bvb (etag : UInt32) (hf hl hlp hp : Bool) (pw bvb : UInt32)
    (hb : bvb.toNat < 2 ^ 16) (hne : bvb ≠ (0 : UInt32)) :
    packInfo etag hf hl hlp hp pw bvb ≠ (0 : UInt32) := by
  intro hz
  have := congrArg infoBVarBound hz
  rw [infoBVarBound_packInfo, u32_and_0xffff hb] at this
  exact hne (this.trans (by decide))

/-- Unconditional `ArenaExt` preservation of `mkScratchExpr2` (even on `fallbackSentinel32`). -/
private theorem mkScratchExpr2_ext (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32)
    (hi : ArenaInv a) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch
    (isSentinel32 id = true → ArenaExt a a' ∧ ArenaInv a') := by
  rcases hres : a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch with ⟨a', id⟩
  dsimp only
  intro hsent
  have hAllocSent : ∀ (se : ScratchExprSoA),
      isSentinel32 (se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = true →
      (se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).1 = se := by
    intro se hfs; unfold ScratchExprSoA.allocNode at hfs ⊢
    cases hle : u32Le se.exprCap se.exprCount with
    | true => simp only [↓reduceIte]
    | false =>
      simp only [hle, Bool.false_eq_true, ↓reduceIte] at hfs
      rw [isSentinel32_mkScratchHandle_any] at hfs
      exact Bool.noConfusion hfs
  have hSentEq : a' = a := by
    unfold ConIxArena.mkScratchExpr2 at hres
    dsimp only at hres
    split at hres
    · split at hres
      · cases hres; rfl
      · split at hres
        · split at hres
          · cases hres; rfl
          · have h2 : (a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = id :=
              (Prod.mk.inj hres).2
            have h1 := hAllocSent a.scratchExprs (h2 ▸ hsent)
            rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
        · split at hres
          · rename_i hsb
            have h1 := hAllocSent a.scratchExprs hsb
            rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
          · rename_i hnsb
            exfalso; rcases a with ⟨eb, sl, se⟩; dsimp only at hres hnsb
            cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
            | mk se1 id1 => rw [hal] at hres hnsb; cases hres; exact hnsb hsent
    · split at hres
      · split at hres
        · cases hres; rfl
        · have h2 : (a.scratchExprs.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi).2 = id :=
            (Prod.mk.inj hres).2
          have h1 := hAllocSent a.scratchExprs (h2 ▸ hsent)
          rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
      · split at hres
        · rename_i hsb
          have h1 := hAllocSent a.scratchExprs hsb
          rcases a with ⟨eb, sl, se⟩; dsimp only at hres h1 ⊢
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres h1; cases hres; rw [h1]
        · rename_i hnsb
          exfalso; rcases a with ⟨eb, sl, se⟩; dsimp only at hres hnsb
          cases hal : se.allocNode info a0 a1 (nonZeroHash32 h) mLo mHi with
          | mk se1 id1 => rw [hal] at hres hnsb; cases hres; exact hnsb hsent
  rw [hSentEq]; exact ⟨ArenaExt.refl a, hi⟩

/-- Master `mkScratchExpr2` → `ArenaInv` + `ExprDenotes` builder (covers both hash-cons hit and fresh alloc!). -/
private theorem mkScratchExpr2_arenaInv (a : ConIxArena) (etag a0 a1 info h mLo mHi epoch : UInt32)
    {Enew : Expr .anon} (hi : ArenaInv a) (hne0 : info ≠ (0 : UInt32))
    (hdenMake : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.scratchLvls = a.scratchLvls → RealExprHandle a' id →
      a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      ExprDenotes a' id Enew)
    (hmetaFresh : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.scratchLvls = a.scratchLvls → RealExprHandle a' id →
      a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprMaskLo id = mLo → a'.exprMaskHi id = mHi →
      ExprMetaOk a' id Enew)
    (hchFVar : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagFVar → RealExprHandle a' (a'.exprArg1 id))
    (hchSort : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagSort → LiveLvlHandle a' (a'.exprArg0 id))
    (hchC1 : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagConst1 → LiveLvlHandle a' (a'.exprArg1 id))
    (hchC : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagConst → LiveLvlSlice a' (a'.exprArg1 id) ∧
      ∀ i < lvlSliceLen (a'.exprArg1 id), LiveLvlHandle a' (a'.lvlSliceElemAt (a'.exprArg1 id) i))
    (hchBin : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      (a'.exprTag id = etagApp ∨ a'.exprTag id = etagLam ∨ a'.exprTag id = etagForallE) →
      RealExprHandle a' (a'.exprArg0 id) ∧ RealExprHandle a' (a'.exprArg1 id))
    (hchLet : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagLetE →
      RealExprHandle a' (a'.exprArg0 id) ∧ LiveExtraHandle a' (a'.exprArg1 id) ∧
      RealExprHandle a' (a'.extra0At (a'.exprArg1 id)) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id)))
    (hchNat : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagNatBig → LiveNatHandle a' (a'.exprArg0 id))
    (hchStr : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagStrLit → LiveStrHandle a' (a'.exprArg0 id) (a'.exprArg1 id).toNat)
    (hchProj : ∀ (a' : ConIxArena) (id : ExprId),
      ArenaExt a a' → a'.exprInfo id = info → a'.exprArg0 id = a0 → a'.exprArg1 id = a1 →
      a'.exprTag id = etagProj →
      LiveExtraHandle a' (a'.exprArg1 id) ∧ RealExprHandle a' (a'.extra1At (a'.exprArg1 id))) :
    let (a', id) := a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id Enew) := by
  have hextS := mkScratchExpr2_ext a etag a0 a1 info h mLo mHi epoch hi
  have hsp := mkScratchExpr2_spec a etag a0 a1 info h mLo mHi epoch hi.envMax hi.sizesOk
  rcases hres : a.mkScratchExpr2 etag a0 a1 info h mLo mHi epoch with ⟨a', id⟩
  simp only [hres] at hextS hsp ⊢
  cases hsent : isSentinel32 id with
  | true =>
    obtain ⟨he, hi'⟩ := hextS hsent
    exact ⟨he, hi', fun h => Bool.noConfusion h⟩
  | false =>
    obtain ⟨heb, hsl, hsz', hexExt, hlive, hinfo, ha0, ha1, hdisj⟩ := hsp hsent
    have hext : ArenaExt a a' := ⟨heb, hsl ▸ ScratchLvlExt.refl _, hexExt⟩
    have hlvl' : ArenaLvlInv a' := arenaLvlInv_of_eq hi.lvlInv heb hsl
    rcases hdisj with ⟨rfl, hlive0⟩ | ⟨hlo, hhi, hid, hcnt⟩
    · have hr := realExprHandle_of_live_info_ne_zero hi hlive0 (by rw [hinfo]; exact hne0)
      exact ⟨ArenaExt.refl _, hi, fun _ => hdenMake a' id (ArenaExt.refl _) rfl hr hinfo ha0 ha1⟩
    · have hr : RealExprHandle a' id := by
        unfold RealExprHandle
        rw [hid, isScratchHandle_mkScratchHandle, scratchIndex_mkScratchHandle (by have := hi.sizesOk.1; have := hi.sizesOk.2.1; omega)]
        simp only [↓reduceIte, hcnt]
        exact ⟨hi.scrCountGe2, by omega⟩
      have hden := hdenMake a' id hext hsl hr hinfo ha0 ha1
      have hmeta := hmetaFresh a' id hext hsl hr hinfo ha0 ha1 hlo hhi
      have hi' := arenaInv_extend_one hi hext hlvl' hsz' hid hcnt hden hmeta
        (hchFVar a' id hext hinfo ha0 ha1) (hchSort a' id hext hinfo ha0 ha1)
        (hchC1 a' id hext hinfo ha0 ha1) (hchC a' id hext hinfo ha0 ha1)
        (hchBin a' id hext hinfo ha0 ha1) (hchLet a' id hext hinfo ha0 ha1)
        (hchNat a' id hext hinfo ha0 ha1) (hchStr a' id hext hinfo ha0 ha1)
        (hchProj a' id hext hinfo ha0 ha1)
      exact ⟨hext, hi', fun _ => hden⟩

/-! ### Soundness of All `ConIxArena.mk*` Expression Constructors -/

theorem mkBVar_spec (a : ConIxArena) (idx epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkBVar idx epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.bvar idx.toNat)) := by
  unfold ConIxArena.mkBVar; dsimp only
  have hne0 : packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat) ≠ (0 : UInt32) :=
    packInfo_ne_zero_of_bvb etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)
      (satSucc16_lt_2_16 _) (fun hz => by
        unfold satSucc16 bvarSat16 at hz
        cases hb : Nat.ble 65535 (idx.toNat + 1) with
        | true => simp only [hb, ↓reduceIte] at hz; exact absurd hz (by decide)
        | false =>
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hz
          have hlt : idx.toNat + 1 < 65535 := by
            by_cases h : idx.toNat + 1 < 65535
            · exact h
            · exfalso; have := (nat_ble_eq_true 65535 (idx.toNat + 1)).mpr (by omega); rw [this] at hb; exact Bool.noConfusion hb
          have := congrArg UInt32.toNat hz; rw [u32_ofNat_toNat (by omega)] at this
          change idx.toNat + 1 = 0 at this; omega)
  have htagEq : infoTag (packInfo etagBVar false false false false pwCodeUnknown (satSucc16 idx.toNat)) = etagBVar :=
    infoTag_packInfo _ _ _ _ _ _ _ (by decide)
  refine mkScratchExpr2_arenaInv a etagBVar idx 0 _ (0 : UInt32) _ _ epoch hi hne0
    (fun a' id _ _ hr hinfo ha0 _ => .bvar hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0)
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_bvar idx.toNat,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff (satSucc16_lt_2_16 _)] at hne ⊢
         exact satSucc16_ge idx.toNat hne,
       fun _ => rfl,
       fun _ => trivial,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

theorem mkFVar_spec (a : ConIxArena) (fvarId domTy epoch : UInt32) (isPrf : Bool) {Dom : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom)
    (hprf : isPrf = true → TypeSortPropSpec a.env Dom) :
    let (a', id) := a.mkFVar fvarId domTy epoch isPrf
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.fvar fvarId.toNat Dom)) := by
  unfold ConIxArena.mkFVar; dsimp only
  have hne0 := packInfo_ne_zero_of_tag etagFVar true (infoHasLP (a.exprInfo domTy)) false isPrf pwCodeUnknown 0 (by decide) (by decide)
  have htagEq := infoTag_packInfo etagFVar true (infoHasLP (a.exprInfo domTy)) false isPrf pwCodeUnknown 0 (by decide)
  have hmd := hi.metaOk hdom
  refine mkScratchExpr2_arenaInv a etagFVar fvarId domTy _ (0 : UInt32) 0 0 epoch hi hne0
    (fun a' id hext _ hr hinfo ha0 ha1 =>
      .fvar hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 ha1 (hdom.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_fvar fvarId.toNat Dom,
       fun _ => Nat.zero_le _,
       fun hf => by unfold ConIxArena.exprHasFVar at hf; rw [hinfo, infoHasFVar_packInfo] at hf; exact Bool.noConfusion hf,
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         exact hmd.noLP hlp,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         rw [hext.env_eq_get]
         exact Or.inr (Or.inr ⟨fvarId.toNat, Dom, rfl, hprf hpf⟩)⟩)
    (fun a' id hext _ _ ha1 _ => by rw [ha1]; exact hext.realExpr_mono hdom.real)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

theorem mkSort_spec (a : ConIxArena) (u epoch : UInt32) {L : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u L) :
    let (a', id) := a.mkSort u epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.sort L)) := by
  unfold ConIxArena.mkSort; dsimp only
  have hne0 := packInfo_ne_zero_of_tag etagSort false (a.lvlHasParam u) false false pwCodeUnknown 0 (by decide) (by decide)
  have htagEq := infoTag_packInfo etagSort false (a.lvlHasParam u) false false pwCodeUnknown 0 (by decide)
  refine mkScratchExpr2_arenaInv a etagSort u 0 _ (0 : UInt32) 0 0 epoch hi hne0
    (fun a' id hext _ hr hinfo ha0 _ =>
      .sort hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 (hu.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_sort L,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         exact (hi.lvlInv.flagsSound hu).2.2 hlp,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 _ _ => by rw [ha0]; exact hext.liveLvl_mono hu.live)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))

private theorem cid_lt_size_of_pflag_ne_zero (cs : ConstSoA) (cid mask : UInt32)
    (h : (cmetaPropFlags (cs.meta0At cid) &&& mask) ≠ (0 : UInt32)) :
    cid.toNat < cs.size := by
  by_cases hlt : cid.toNat < cs.size
  · exact hlt
  · exfalso; apply h
    unfold ConstSoA.size at hlt
    unfold ConstSoA.meta0At
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    show (cmetaPropFlags ((0 : UInt32) ||| (0 : UInt32)) &&& mask) = (0 : UInt32)
    unfold cmetaPropFlags
    have : (((((0 : UInt32) ||| (0 : UInt32)) >>> (6 : UInt32)) &&& (0x0F : UInt32))) = (0 : UInt32) := by decide
    rw [this]; exact UInt32.zero_and

theorem mkConst0_spec (a : ConIxArena) (cid epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkConst0 cid epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) [])) := by
  unfold ConIxArena.mkConst0; dsimp only
  refine mkScratchExpr2_arenaInv a etagConst0 cid 0 _ (0 : UInt32) 0 0 epoch hi
    (packInfo_ne_zero_of_tag etagConst0 false false false _ pwCodeUnknown 0 (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 _ => by
      rw [← hext.env_eq_get]
      exact .const0 hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0)
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       (fun _ u hu => nomatch hu),
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hpf
         have h1' := (bneU32_eq_true _ _).mp h1
         have h2' := (beqU32_eq_true _ _).mp h2
         rw [hext.env_eq_get]
         exact Or.inr (Or.inl ⟨cid, [], rfl, cid_lt_size_of_pflag_ne_zero _ _ _ h1', h1',
           by rw [h2']; rfl⟩)⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkConst1_spec (a : ConIxArena) (cid u epoch : UInt32) {L : Level}
    (hi : ArenaInv a) (hu : LvlDenotes a u L) :
    let (a', id) := a.mkConst1 cid u epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) [L])) := by
  unfold ConIxArena.mkConst1; dsimp only
  refine mkScratchExpr2_arenaInv a etagConst1 cid u _ (0 : UInt32) 0 0 epoch hi
    (packInfo_ne_zero_of_tag etagConst1 false (a.lvlHasParam u) false _ pwCodeUnknown 0 (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      rw [← hext.env_eq_get]
      exact .const1 hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hu.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_const _ _,
       fun _ => Nat.zero_le _,
       fun _ => rfl,
       fun hlp x hx => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         simp only [List.mem_singleton] at hx; subst hx
         exact (hi.lvlInv.flagsSound hu).2.2 hlp,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hpf
         have h1' := (bneU32_eq_true _ _).mp h1
         have h2' := (beqU32_eq_true _ _).mp h2
         rw [hext.env_eq_get]
         exact Or.inr (Or.inl ⟨cid, [L], rfl, cid_lt_size_of_pflag_ne_zero _ _ _ h1', h1',
           by rw [h2']; rfl⟩)⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ _ ha1 _ => by rw [ha1]; exact hext.liveLvl_mono hu.live)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

private theorem writeSliceLoop_size (src : Array UInt32) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt32),
      (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).size = dst.size
  | 0, _, _ => rfl
  | rem + 1, i, dst => by
    unfold ScratchExprSoA.writeSliceLoop
    split
    · rfl
    · rw [writeSliceLoop_size src dstBase rem (i + 1), Array.size_setIfInBounds]

private theorem writeSliceLoop_getD (src : Array UInt32) (dstBase : Nat) :
    ∀ (rem i : Nat) (dst : Array UInt32),
      dstBase + i + rem ≤ dst.size → i + rem ≤ src.size →
      (∀ k, k < dstBase → (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).getD k 0 = dst.getD k 0) ∧
      (∀ k, i ≤ k → k < i + rem →
        (ScratchExprSoA.writeSliceLoop src dstBase rem i dst).getD (dstBase + k) 0 = src.getD k 0)
  | 0, i, dst, _, _ => ⟨fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | rem + 1, i, dst, hdst, hsrc => by
    unfold ScratchExprSoA.writeSliceLoop
    have hnf : Nat.ble src.size i = false := by
      cases hb : Nat.ble src.size i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hih := writeSliceLoop_getD src dstBase rem (i + 1)
      (dst.setIfInBounds (dstBase + i) (src.getD i 0 ||| 0))
      (by rw [Array.size_setIfInBounds]; omega) (by omega)
    constructor
    · intro k hk
      rw [hih.1 k hk]
      rw [array_getD_eq_getElem! _ k _ (by rw [Array.size_setIfInBounds]; omega),
          array_getD_eq_getElem! _ k _ (by omega),
          array_setIfInBounds_getElem! dst (dstBase + i) k _ (by omega)]
      simp [show k ≠ dstBase + i by omega]
    · intro k hk1 hk2
      by_cases hki : k = i
      · rw [hki]
        have hkeep : ∀ (r j : Nat) (d : Array UInt32), j > i → dstBase + i < d.size →
            (ScratchExprSoA.writeSliceLoop src dstBase r j d).getD (dstBase + i) 0 = d.getD (dstBase + i) 0 := by
          intro r; induction r with
          | zero => intro _ _ _ _; rfl
          | succ r ih =>
            intro j d hj hd; unfold ScratchExprSoA.writeSliceLoop; split
            · rfl
            · rw [ih (j + 1) _ (by omega) (by rw [Array.size_setIfInBounds]; omega)]
              rw [array_getD_eq_getElem! (d.setIfInBounds (dstBase + j) (src.getD j 0 ||| 0)) (dstBase + i) 0
                    (by rw [Array.size_setIfInBounds]; exact hd),
                  array_setIfInBounds_getElem! d (dstBase + j) (dstBase + i) _ hd,
                  ite_eq_right (fun h => absurd h (by omega)), getElem!_pos d (dstBase + i) hd]
              rfl
        rw [hkeep rem (i + 1) _ (by omega) (by rw [Array.size_setIfInBounds]; omega)]
        rw [array_getD_eq_getElem! _ _ _ (by rw [Array.size_setIfInBounds]; omega),
            array_setIfInBounds_getElem! dst (dstBase + i) (dstBase + i) _ (by omega)]
        simp
      · exact hih.2 k (by omega) (by omega)

private theorem packLvlSlice_decode {start len : Nat} (hs : start < 0x03FFFFFF) (hl : len < 64) :
    lvlSliceStart (packLvlSlice start len) = start ∧
    lvlSliceLen (packLvlSlice start len) = len := by
  unfold packLvlSlice lvlSliceStart lvlSliceLen
  have h1 : Nat.blt start 0x03FFFFFF = true := (nat_blt_eq_true _ _).mpr hs
  have h2 : Nat.blt len 64 = true := (nat_blt_eq_true _ _).mpr hl
  simp only [h1, h2, Bool.and_self, ↓reduceIte]
  have hstartLt : start < 2 ^ 26 := by omega
  have hlenLt : len < 2 ^ 6 := by omega
  constructor
  · have hbv : ((((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start) &&& (0x03FFFFFF : UInt32)) =
        UInt32.ofNat start := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
      have hm : (0x03FFFFFF : UInt32).toBitVec.getLsbD i = decide (i < 26) := by
        rw [u32_testBit_iff_getLsbD]; change Nat.testBit (2 ^ 26 - 1) i = _; rw [Nat.testBit_two_pow_sub_one]
      rw [hm]
      by_cases h26 : i < 26
      · rw [decide_eq_true h26, Bool.and_true, u32_shiftLeft_getLsbD _ _ hi32]
        have h26m : (26 : UInt32).toNat % 32 = 26 := by decide
        rw [h26m, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h26, Bool.and_false]
        rw [u32_testBit_iff_getLsbD, u32_ofNat_toNat (by omega)]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hstartLt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    rw [hbv, u32_ofNat_toNat (by omega)]
  · have hbv : ((((UInt32.ofNat len) <<< (26 : UInt32)) ||| UInt32.ofNat start) >>> (26 : UInt32)) =
        UInt32.ofNat len := by
      apply UInt32.eq_of_toBitVec_eq; apply bv_eq_of_getLsbD_eq; intro i hi32
      rw [u32_testBit_iff_getLsbD, u32_testBit_iff_getLsbD, UInt32.toNat_shiftRight,
          Nat.testBit_shiftRight, UInt32.toNat_or, Nat.testBit_or]
      have h26m : (26 : UInt32).toNat % 32 = 26 := by decide
      rw [h26m]
      by_cases h6 : i < 6
      · have hs0 : Nat.testBit (UInt32.ofNat start).toNat (26 + i) = false := by
          rw [u32_ofNat_toNat (by omega)]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hstartLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hs0, Bool.or_false, ← u32_testBit_iff_getLsbD, u32_shiftLeft_getLsbD _ _ (by omega),
            h26m, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left,
            u32_testBit_iff_getLsbD]
      · have hge : 32 ≤ 26 + i := by omega
        have hl0 : Nat.testBit ((UInt32.ofNat len) <<< (26 : UInt32)).toNat (26 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge))
        have hs0 : Nat.testBit (UInt32.ofNat start).toNat (26 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) hge))
        have hr0 : Nat.testBit (UInt32.ofNat len).toNat i = false := by
          rw [u32_ofNat_toNat (by omega)]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlenLt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hl0, hs0, hr0]; rfl
    rw [hbv, u32_ofNat_toNat (by omega)]

private theorem allocLvlSlice_spec (s : ScratchExprSoA) (us : Array LevelId)
    (hsz : ScratchExprSizesOk s) :
    let (s', p) := s.allocLvlSlice us
    ScratchExprSizesOk s' ∧
    ScratchExprExt s s' ∧
    s'.exprCount = s.exprCount ∧
    (isSentinel32 p = false →
      Nat.ble 0x02000000 (lvlSliceStart p) = true ∧
      lvlSliceStart p - 0x02000000 = s.lvlSliceCount.toNat ∧
      lvlSliceLen p = us.size ∧
      (lvlSliceStart p - 0x02000000) + us.size ≤ s'.lvlSliceCount.toNat ∧
      ∀ i < us.size, (s'.lvlSlices.getD (s.lvlSliceCount.toNat + i) 0 ||| 0) = us.getD i 0) := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  unfold ScratchExprSoA.allocLvlSlice
  dsimp only
  by_cases hc1 : (!Nat.ble (slc.toNat + us.size) slcap.toNat || !Nat.blt us.size 64) = true
  · simp only [hc1, ↓reduceIte]
    exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : (!Nat.blt slc.toNat 0x02000000) = true
    · simp only [hc2, ↓reduceIte]
      exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
      have hfit : slc.toNat + us.size ≤ slcap.toNat := by
        have h1 : Nat.ble (slc.toNat + us.size) slcap.toNat = true := by
          cases hb : Nat.ble (slc.toNat + us.size) slcap.toNat with
          | true => rfl | false => rw [hb] at hc1; simp at hc1
        exact (nat_ble_eq_true _ _).mp h1
      have husLt : us.size < 64 := by
        have h2 : Nat.blt us.size 64 = true := by
          cases hb : Nat.blt us.size 64 with
          | true => rfl | false => rw [hb] at hc1; simp at hc1
        exact (nat_blt_eq_true _ _).mp h2
      have hslcLt : slc.toNat < 0x02000000 := by
        have h3 : Nat.blt slc.toNat 0x02000000 = true := by
          cases hb : Nat.blt slc.toNat 0x02000000 with
          | true => rfl | false => rw [hb] at hc2; simp at hc2
        exact (nat_blt_eq_true _ _).mp h3
      dsimp only [ScratchExprSizesOk] at hsz
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hrest⟩ := hsz
      have hadd : (slc + UInt32.ofNat us.size).toNat = slc.toNat + us.size := by
        rw [UInt32.toNat_add, u32_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
      have hws := writeSliceLoop_getD us slc.toNat us.size 0 sl (by omega) (by omega)
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by dsimp only; rw [hadd]; exact hfit,
               by dsimp only; rw [writeSliceLoop_size, h14], hrest⟩,
              ⟨rfl, Nat.le_refl _, Nat.le_refl _, by dsimp only; rw [hadd]; omega, Nat.le_refl _,
               Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
               fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
               fun i hii => hws.1 i hii, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩,
              trivial, fun hns => ?_⟩
      have horEq : slc.toNat ||| 0x02000000 = slc.toNat + 0x02000000 := by
        have h25 : 0x02000000 = 2 ^ 25 := by decide
        rw [h25]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_or, Nat.testBit_two_pow]
        by_cases hlt25 : i < 25
        · rw [decide_eq_false (by omega), Bool.or_false]
          have hdiv : (slc.toNat + 2 ^ 25) / 2 ^ i = slc.toNat / 2 ^ i + 2 ^ (25 - i) := by
            have hpow : 2 ^ 25 = 2 ^ (25 - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
          have heven : 2 ^ (25 - i) % 2 = 0 := by
            obtain ⟨k, hk⟩ : ∃ k, 25 - i = k + 1 := ⟨25 - i - 1, by omega⟩
            rw [hk, Nat.pow_succ]; omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
          have : (slc.toNat / 2 ^ i + 2 ^ (25 - i)) % 2 = (slc.toNat / 2 ^ i) % 2 := by omega
          rw [Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, this]
        · by_cases heq25 : i = 25
          · subst heq25
            rw [decide_eq_true rfl, Bool.or_true]
            have hdiv : (slc.toNat + 2 ^ 25) / 2 ^ 25 = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos 25), Nat.div_eq_of_lt (by omega)]
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
          · have hgt25 : 25 < i := by omega
            rw [decide_eq_false (by omega), Bool.or_false]
            have hl : Nat.testBit slc.toNat i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : slc.toNat < 2 ^ 25)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            have hr : Nat.testBit (slc.toNat + 2 ^ 25) i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : slc.toNat + 2 ^ 25 < 2 ^ 26)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hl, hr]
      have horLt : (slc.toNat ||| 0x02000000) < 0x03FFFFFF := by
        by_cases h : (slc.toNat ||| 0x02000000) < 0x03FFFFFF
        · exact h
        · exfalso; unfold packLvlSlice at hns
          have hbf : Nat.blt (slc.toNat ||| 0x02000000) 0x03FFFFFF = false := by
            cases hb : Nat.blt (slc.toNat ||| 0x02000000) 0x03FFFFFF with
            | false => rfl | true => exact absurd ((nat_blt_eq_true _ _).mp hb) h
          simp only [hbf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, isSentinel32_fallback] at hns
          exact Bool.noConfusion hns
      have ⟨hdecS, hdecL⟩ := packLvlSlice_decode horLt husLt
      refine ⟨(nat_ble_eq_true _ _).mpr (by omega), by omega, hdecL, by rw [hadd]; omega,
              fun i hii => by rw [hws.2 i (Nat.zero_le _) (by omega), u32_or_zero]⟩

private theorem mkConst_anyLP_false (a : ConIxArena) (us : Array LevelId) :
    ∀ (rem i : Nat), i + rem = us.size →
      ConIxArena.mkConst.anyLP us a rem i = false →
      ∀ j, i ≤ j → j < us.size → a.lvlHasParam (us.getD j 0) = false
  | 0, i, heq, _, j, hj1, hj2 => by omega
  | rem + 1, i, heq, hf, j, hj1, hj2 => by
    unfold ConIxArena.mkConst.anyLP at hf
    have hnf : Nat.ble us.size i = false := by
      cases hb : Nat.ble us.size i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hf
    cases hhp : a.lvlHasParam (us.getD i 0) with
    | true => simp only [hhp, ↓reduceIte] at hf; exact Bool.noConfusion hf
    | false =>
      simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hf
      by_cases hji : j = i
      · subst hji; exact hhp
      · exact mkConst_anyLP_false a us rem (i + 1) (by omega) hf j (by omega) hj2

theorem mkConst_spec (a : ConIxArena) (cid : ConstId) (us : Array LevelId) (epoch : UInt32)
    {Ls : List Level} (hi : ArenaInv a) (hlen : Ls.length = us.size)
    (hus : ∀ (i : Nat) (h : i < Ls.length), LvlDenotes a (us.getD i 0) Ls[i]) :
    let (a', id) := a.mkConst cid us epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.const (a.env.keyOfCid cid) Ls)) := by
  unfold ConIxArena.mkConst
  cases h0 : Nat.beq us.size 0 with
  | true =>
    simp only [↓reduceIte]
    have hsz0 : us.size = 0 := Nat.eq_of_beq_eq_true h0
    have hLs0 : Ls = [] := List.eq_nil_of_length_eq_zero (hlen.trans hsz0)
    subst hLs0; exact mkConst0_spec a cid epoch hi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h1 : Nat.beq us.size 1 with
    | true =>
      simp only [↓reduceIte]
      have hsz1 : us.size = 1 := Nat.eq_of_beq_eq_true h1
      cases Ls with
      | nil => simp at hlen; omega
      | cons L Ls' =>
        cases Ls' with
        | cons _ _ => simp at hlen; omega
        | nil => exact mkConst1_spec a cid (us.getD 0 0) epoch hi (hus 0 (by simp))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsl := allocLvlSlice_spec a.scratchExprs us hi.sizesOk
      rcases a with ⟨eb, sl, se⟩
      rcases hal : se.allocLvlSlice us with ⟨se1, packed⟩
      simp only [hal] at hsl ⊢
      obtain ⟨hsz1, hext1, hcnt1, hslOk⟩ := hsl
      let a1 : ConIxArena := ⟨eb, sl, se1⟩
      have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
      have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
      cases hps : isSentinel32 packed with
      | true =>
        simp only [↓reduceIte]
        exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hps.symm.trans h)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hble, hloc, hplen, hple, hread⟩ := hslOk hps
        have hliveSlice : LiveLvlSlice a1 packed := by
          unfold LiveLvlSlice; dsimp only [a1]; rw [hble]; simp only [↓reduceIte, hplen]; exact hple
        by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
        · let infoC := packInfo etagConst false (ConIxArena.mkConst.anyLP us ⟨eb, sl, se1⟩ us.size 0) false
              (((cmetaPropFlags (ConIxArena.env ⟨eb, sl, se1⟩ |>.consts.meta0At cid) &&& pflagAlwaysProp) != (0 : UInt32)) &&
                Nat.beq us.size (cmetaNumLvls (ConIxArena.env ⟨eb, sl, se1⟩ |>.consts.meta0At cid)).toNat)
              pwCodeUnknown (0 : UInt32)
          let hashC := ConIxArena.mkConst.hashUs us us.size 0 (mixHash32 (17 : UInt32) cid)
          have halN := allocNode_spec se1 infoC cid packed hashC (0 : UInt32) (0 : UInt32) hsz1 hfull
          rcases hn : se1.allocNode infoC cid packed hashC (0 : UInt32) (0 : UInt32) with ⟨se3, id⟩
          simp only [hn] at halN
          change ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, se3⟩ ∧ ArenaInv ⟨eb, sl, se3⟩ ∧
            (isSentinel32 id = false → ExprDenotes ⟨eb, sl, se3⟩ id (.const (ConIxArena.env ⟨eb, sl, se⟩ |>.keyOfCid cid) Ls))
          obtain ⟨hid, hcnt3, hsz3, hext3, hinf3, ha03, ha13, hlo3, hhi3⟩ := halN
          let a3 : ConIxArena := ⟨eb, sl, se3⟩
          have hext13 : ArenaExt a1 a3 := ⟨rfl, ScratchLvlExt.refl _, hext3⟩
          have hext03 : ArenaExt ⟨eb, sl, se⟩ a3 := hextA1.trans hext13
          have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
          have hsi : scratchIndex id = se1.exprCount.toNat :=
            hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
          have hrId : RealExprHandle a3 id := by
            unfold RealExprHandle; simp only [hscrId, ↓reduceIte, hsi]; change 2 ≤ se1.exprCount.toNat ∧ se1.exprCount.toNat < se3.exprCount.toNat
            exact ⟨hi1.scrCountGe2, by omega⟩
          have hinfoId : a3.exprInfo id = infoC := by
            unfold ConIxArena.exprInfo; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact hinf3
          have htagId : a3.exprTag id = etagConst := by
            unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
          have ha0Id : a3.exprArg0 id = cid := by
            unfold ConIxArena.exprArg0; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha03
          have ha1Id : a3.exprArg1 id = packed := by
            unfold ConIxArena.exprArg1; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha13
          have hlvsDen : ∀ (i : Nat) (hii : i < Ls.length),
              LvlDenotes a3 (a3.lvlSliceElemAt packed i) Ls[i] := by
            intro i hii
            rw [hext13.lvlSliceElemAt_eq hliveSlice (by omega)]
            unfold ConIxArena.lvlSliceElemAt; dsimp only [a1]; rw [hble]
            simp only [↓reduceIte, hloc]
            rw [hread i (by omega)]
            exact (hus i hii).mono hext03
          have hden : ExprDenotes a3 id (.const (a3.env.keyOfCid cid) Ls) :=
            .const hrId htagId ha0Id ha1Id (hext13.liveLvlSlice_mono hliveSlice) (hlen.trans hplen.symm) hlvsDen
          have hmeta : ExprMetaOk a3 id (.const (a3.env.keyOfCid cid) Ls) :=
            ⟨by unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
                simp only [hscrId, ↓reduceIte, u32_or_zero]; rw [hlo3, hhi3]
                exact bVarMaskInv_const _ _,
             fun _ => Nat.zero_le _,
             fun _ => rfl,
             fun hlp L hL => by
               unfold ConIxArena.exprHasLP at hlp; rw [hinfoId] at hlp
               dsimp only [infoC] at hlp; rw [infoHasLP_packInfo] at hlp
               obtain ⟨i, hii, rfl⟩ := List.getElem_of_mem hL
               have hno := mkConst_anyLP_false a1 us us.size 0 (Nat.zero_add _) hlp i (Nat.zero_le _) (by omega)
               exact (hi1.lvlInv.flagsSound ((hus i hii).mono hextA1)).2.2 hno,
             fun hpf => by
               unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf
               dsimp only [infoC] at hpf; rw [infoIsProofFast_packInfo] at hpf
               have ⟨hpf1, hpf2⟩ := (Bool.and_eq_true _ _).mp hpf
               have hpf1' := (bneU32_eq_true _ _).mp hpf1
               have hpf2' := Nat.eq_of_beq_eq_true hpf2
               exact Or.inr (Or.inl ⟨cid, Ls, rfl, cid_lt_size_of_pflag_ne_zero _ _ _ hpf1', hpf1',
                 hlen.trans hpf2'⟩)⟩
          have hi3 := arenaInv_extend_one hi1 hext13 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz3 hid hcnt3 hden hmeta
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun _ => by
              rw [ha1Id]; refine ⟨hext13.liveLvlSlice_mono hliveSlice, fun i hii => ?_⟩
              exact (hlvsDen i (by omega)).live)
            (fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
            (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          exact ⟨hext03, hi3, fun _ => hden⟩
        · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
          simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte]
          exact ⟨hextA1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

theorem mkApp_spec (a : ConIxArena) (fn arg epoch : UInt32) {F X : Expr .anon}
    (hi : ArenaInv a) (hf : ExprDenotes a fn F) (hx : ExprDenotes a arg X) :
    let (a', id) := a.mkApp fn arg epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.app F X)) := by
  unfold ConIxArena.mkApp; dsimp only
  have hmf := hi.metaOk hf; have hmx := hi.metaOk hx
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo fn)) (infoBVarBound (a.exprInfo arg))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a fn) (bvb_lt_2_16 a arg)
  refine mkScratchExpr2_arenaInv a etagApp fn arg _ (0 : UInt32) _ _ epoch hi
    (packInfo_ne_zero_of_tag etagApp _ _ _ _ pwCodeUnknown _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 =>
      .app hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hf.mono hext) (hx.mono hext))
    (fun a' id hext _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_app hmf.mask hmx.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a fn) (bvb_lt_2_16 a arg)
         have bf := hmf.bvb h1; have bx := hmx.bvb h2
         simp only [Expr.bvarBound, Nat.max_le]; exact ⟨Nat.le_trans bf h3, Nat.le_trans bx h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmf.noFVar h1, hmx.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hlp
         exact ⟨hmf.noLP h1, hmx.noLP h2⟩,
       fun hpf => by
         unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf
         rw [hext.env_eq_get]; exact hmf.proofFast hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hf.real, hext.realExpr_mono hx.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkLam_spec (a : ConIxArena) (domTy body pwCode epoch : UInt32) {Dom Body : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom) (hbody : ExprDenotes a body Body)
    (hpwLt : pwCode.toNat < 256) :
    let (a', id) := a.mkLam domTy body pwCode epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.lam Dom Body { pw := decodePwCode8 pwCode })) := by
  unfold ConIxArena.mkLam; dsimp only
  have hmd := hi.metaOk hdom; have hmb := hi.metaOk hbody
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo domTy)) (satPred16 (infoBVarBound (a.exprInfo body)))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
  refine mkScratchExpr2_arenaInv a etagLam domTy body _ (0 : UInt32) _ _ epoch hi
    (packInfo_ne_zero_of_tag etagLam _ _ _ false pwCode _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      have hpwEq : a'.exprPwCode id = pwCode := by
        unfold ConIxArena.exprPwCode; rw [hinfo, infoPwCode_packInfo, u32_and_0xff hpwLt]
      rw [← hpwEq]
      exact .lam hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hdom.mono hext) (hbody.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_lam hmd.mask hmb.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
         simp only [Expr.bvarBound, Nat.max_le]
         exact ⟨Nat.le_trans (hmd.bvb h1) h3, Nat.le_trans (satPred16_sound hmb.bvb h2) h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmd.noFVar h1, hmb.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         exact ⟨hmd.noLP h1, hmb.noLP h2, decodePwCode8_lt_oneBase h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hdom.real, hext.realExpr_mono hbody.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

theorem mkForallE_spec (a : ConIxArena) (domTy body pwCode epoch : UInt32) {Dom Body : Expr .anon}
    (hi : ArenaInv a) (hdom : ExprDenotes a domTy Dom) (hbody : ExprDenotes a body Body)
    (hpwLt : pwCode.toNat < 256) :
    let (a', id) := a.mkForallE domTy body pwCode epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.forallE Dom Body { pw := decodePwCode8 pwCode })) := by
  unfold ConIxArena.mkForallE; dsimp only
  have hmd := hi.metaOk hdom; have hmb := hi.metaOk hbody
  have hbvbLt : (u32Max (infoBVarBound (a.exprInfo domTy)) (satPred16 (infoBVarBound (a.exprInfo body)))).toNat < 2 ^ 16 :=
    u32Max_lt_2_16 (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
  refine mkScratchExpr2_arenaInv a etagForallE domTy body _ (0 : UInt32) _ _ epoch hi
    (packInfo_ne_zero_of_tag etagForallE _ _ _ false pwCode _ (by decide) (by decide))
    (fun a' id hext _ hr hinfo ha0 ha1 => by
      have hpwEq : a'.exprPwCode id = pwCode := by
        unfold ConIxArena.exprPwCode; rw [hinfo, infoPwCode_packInfo, u32_and_0xff hpwLt]
      rw [← hpwEq]
      exact .forallE hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1 (hdom.mono hext) (hbody.mono hext))
    (fun a' id _ _ _ hinfo _ _ hlo hhi =>
      ⟨by rw [hlo, hhi]; exact bVarMaskInv_forallE hmd.mask hmb.mask,
       fun hne => by
         unfold ConIxArena.exprBVarBound at hne ⊢
         rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
         have ⟨h1, h2, h3, h4⟩ := u32Max_ne_sat hne (bvb_lt_2_16 a domTy) (satPred16_lt_2_16 (bvb_lt_2_16 a body))
         simp only [Expr.bvarBound, Nat.max_le]
         exact ⟨Nat.le_trans (hmd.bvb h1) h3, Nat.le_trans (satPred16_sound hmb.bvb h2) h4⟩,
       fun hfv => by
         unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfv
         simp [Expr.hasFvar, hmd.noFVar h1, hmb.noFVar h2],
       fun hlp => by
         unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
         have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
         have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
         exact ⟨hmd.noLP h1, hmb.noLP h2, decodePwCode8_lt_oneBase h3⟩,
       fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id hext _ ha0 ha1 _ => by rw [ha0, ha1]; exact ⟨hext.realExpr_mono hdom.real, hext.realExpr_mono hbody.real⟩)
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))

private theorem allocExtra_ext_all (s : ScratchExprSoA) (v0 v1 : UInt32) (hsz : ScratchExprSizesOk s) :
    let (s', h) := s.allocExtra v0 v1
    ScratchExprSizesOk s' ∧ ScratchExprExt s s' ∧ s'.exprCount = s.exprCount ∧
    (isSentinel32 h = false →
      isScratchHandle h = true ∧ scratchIndex h < s'.extraCount.toNat ∧
      s'.extra0.getD (scratchIndex h) 0 = v0 ∧ s'.extra1.getD (scratchIndex h) 0 = v1) := by
  have hsp := allocExtra_spec s v0 v1 hsz
  rcases hal : s.allocExtra v0 v1 with ⟨s', h⟩
  simp only [hal] at hsp ⊢
  cases hsent : isSentinel32 h with
  | true =>
    have heq : s' = s := by
      unfold ScratchExprSoA.allocExtra at hal
      cases hle : u32Le s.extraCap s.extraCount with
      | true => simp only [hle, ↓reduceIte] at hal; cases hal; rfl
      | false =>
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at hal
        exfalso
        have hh : h = mkScratchHandle s.extraCount.toNat := (Prod.mk.inj hal).2.symm
        rw [hh, isSentinel32_mkScratchHandle_any] at hsent; exact Bool.noConfusion hsent
    rw [heq]; exact ⟨hsz, ScratchExprExt.refl _, rfl, fun hc => Bool.noConfusion hc⟩
  | false =>
    obtain ⟨hh, hsz', hext', hx0, hx1⟩ := hsp hsent
    have hcnt : s'.exprCount = s.exprCount ∧ s'.extraCount.toNat = s.extraCount.toNat + 1 := by
      unfold ScratchExprSoA.allocExtra at hal
      cases hle : u32Le s.extraCap s.extraCount with
      | true => simp only [hle, ↓reduceIte] at hal; cases hal; rw [isSentinel32_fallback] at hsent; exact Bool.noConfusion hsent
      | false =>
        simp only [hle, Bool.false_eq_true, ↓reduceIte] at hal
        have hlt : s.extraCount.toNat < s.extraCap.toNat := by
          by_cases h0 : s.extraCount.toNat < s.extraCap.toNat
          · exact h0
          · exfalso; have := (u32Le_eq_true s.extraCap s.extraCount).mpr (by omega); rw [this] at hle; exact Bool.noConfusion hle
        cases hal; refine ⟨rfl, ?_⟩
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := hsz.2.2.2.2.2.2.2.2.1; omega)]
    exact ⟨hsz', hext', hcnt.1, fun _ =>
      ⟨hh ▸ isScratchHandle_mkScratchHandle _,
       by rw [hh, scratchIndex_mkScratchHandle (by have := hsz.2.2.2.2.2.2.2.2.1; have := hsz.2.2.2.2.2.2.2.2.2.1; omega), hcnt.2]; omega,
       hx0, hx1⟩⟩

theorem mkLetE_spec (a : ConIxArena) (ty val body epoch : UInt32) {Ty V B : Expr .anon}
    (hi : ArenaInv a) (hty : ExprDenotes a ty Ty) (hval : ExprDenotes a val V) (hbody : ExprDenotes a body B) :
    let (a', id) := a.mkLetE ty val body epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.letE Ty V B { nonDep := false })) := by
  unfold ConIxArena.mkLetE
  have hax := allocExtra_ext_all a.scratchExprs val body hi.sizesOk
  rcases a with ⟨eb, sl, se⟩
  rcases hal : se.allocExtra val body with ⟨se1, ex⟩
  simp only [hal] at hax ⊢
  obtain ⟨hsz1, hext1, hcnt1, hexOk⟩ := hax
  let a1 : ConIxArena := ⟨eb, sl, se1⟩
  have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
  have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
  cases hsent : isSentinel32 ex with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hsent.symm.trans h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hscrEx, hltEx, hx0, hx1⟩ := hexOk hsent
    have hliveEx : LiveExtraHandle a1 ex := by unfold LiveExtraHandle; simp only [hscrEx, ↓reduceIte]; exact hltEx
    have hx0' : a1.extra0At ex = val := by unfold ConIxArena.extra0At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx0
    have hx1' : a1.extra1At ex = body := by unfold ConIxArena.extra1At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx1
    have hty1 := hty.mono hextA1; have hval1 := hval.mono hextA1; have hbody1 := hbody.mono hextA1
    have hmt := hi1.metaOk hty1; have hmv := hi1.metaOk hval1; have hmb := hi1.metaOk hbody1
    have hbvb1 : (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val))).toNat < 2 ^ 16 :=
      u32Max_lt_2_16 (bvb_lt_2_16 a1 ty) (bvb_lt_2_16 a1 val)
    have hbvbLt : (u32Max (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val)))
        (satPred16 (infoBVarBound (a1.exprInfo body)))).toNat < 2 ^ 16 :=
      u32Max_lt_2_16 hbvb1 (satPred16_lt_2_16 (bvb_lt_2_16 a1 body))
    have hstep := mkScratchExpr2_arenaInv (Enew := .letE Ty V B { nonDep := false })
      a1 etagLetE ty ex
      (packInfo etagLetE
        (infoHasFVar (a1.exprInfo ty) || infoHasFVar (a1.exprInfo val) || infoHasFVar (a1.exprInfo body))
        (infoHasLP (a1.exprInfo ty) || infoHasLP (a1.exprInfo val) || infoHasLP (a1.exprInfo body))
        true false pwCodeUnknown
        (u32Max (u32Max (infoBVarBound (a1.exprInfo ty)) (infoBVarBound (a1.exprInfo val)))
          (satPred16 (infoBVarBound (a1.exprInfo body)))))
      (1 : UInt32)
      (a1.exprMaskLo ty ||| a1.exprMaskLo val ||| (shiftBinderMask32 (a1.exprMaskLo body) (a1.exprMaskHi body)).1)
      (a1.exprMaskHi ty ||| a1.exprMaskHi val ||| (shiftBinderMask32 (a1.exprMaskLo body) (a1.exprMaskHi body)).2)
      epoch hi1
      (packInfo_ne_zero_of_tag etagLetE _ _ true false pwCodeUnknown _ (by decide) (by decide))
      (fun a' id hext _ hr hinfo ha0 ha1 =>
        .letE hr (by unfold ConIxArena.exprTag; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)]) ha0 ha1
          (hext.liveExtra_mono hliveEx) (by rw [hext.extra0At_eq hliveEx, hx0'])
          (by rw [hext.extra1At_eq hliveEx, hx1'])
          (hty1.mono hext) (hval1.mono hext) (hbody1.mono hext))
      (fun a' id _ _ _ hinfo _ _ hlo hhi =>
        ⟨by rw [hlo, hhi]; exact bVarMaskInv_letE hmt.mask hmv.mask hmb.mask,
         fun hne => by
           unfold ConIxArena.exprBVarBound at hne ⊢
           rw [hinfo, infoBVarBound_packInfo, u32_and_0xffff hbvbLt] at hne ⊢
           have ⟨h12, h3, h12le, h3le⟩ := u32Max_ne_sat hne hbvb1 (satPred16_lt_2_16 (bvb_lt_2_16 a1 body))
           have ⟨h1, h2, h1le, h2le⟩ := u32Max_ne_sat h12 (bvb_lt_2_16 a1 ty) (bvb_lt_2_16 a1 val)
           simp only [Expr.bvarBound, Nat.max_le]
           exact ⟨⟨Nat.le_trans (hmt.bvb h1) (Nat.le_trans h1le h12le),
                   Nat.le_trans (hmv.bvb h2) (Nat.le_trans h2le h12le)⟩,
                  Nat.le_trans (satPred16_sound hmb.bvb h3) h3le⟩,
         fun hfv => by
           unfold ConIxArena.exprHasFVar at hfv; rw [hinfo, infoHasFVar_packInfo] at hfv
           have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hfv
           have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           simp [Expr.hasFvar, hmt.noFVar h1, hmv.noFVar h2, hmb.noFVar h3],
         fun hlp => by
           unfold ConIxArena.exprHasLP at hlp; rw [hinfo, infoHasLP_packInfo] at hlp
           have ⟨h12, h3⟩ := Bool.or_eq_false_iff.mp hlp
           have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h12
           exact ⟨hmt.noLP h1, hmv.noLP h2, hmb.noLP h3⟩,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
      (fun a' id hext _ ha0 ha1 _ => by
        rw [ha0, ha1, hext.extra0At_eq hliveEx, hext.extra1At_eq hliveEx, hx0', hx1']
        exact ⟨hext.realExpr_mono hty1.real, hext.liveExtra_mono hliveEx,
               hext.realExpr_mono hval1.real, hext.realExpr_mono hbody1.real⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, infoTag_packInfo _ _ _ _ _ _ _ (by decide)] at ht; exact absurd ht (by decide))
    exact ⟨hextA1.trans hstep.1, hstep.2.1, hstep.2.2⟩

theorem mkProj_spec (a : ConIxArena) (structCid fieldIdx sub epoch : UInt32) {Sub : Expr .anon}
    (hi : ArenaInv a) (hsub : ExprDenotes a sub Sub) :
    let (a', id) := a.mkProj structCid fieldIdx sub epoch
    ArenaExt a a' ∧ ArenaInv a' ∧
    (isSentinel32 id = false → ExprDenotes a' id (.proj (a.env.keyOfCid structCid) fieldIdx.toNat Sub)) := by
  unfold ConIxArena.mkProj
  dsimp only
  let infoP := packInfo etagProj (infoHasFVar (a.exprInfo sub)) (infoHasLP (a.exprInfo sub)) true false
    pwCodeUnknown (infoBVarBound (a.exprInfo sub))
  let locKey := packTagHash58 etagProj.toUInt8 (mix58 (packPair30 structCid sub) fieldIdx.toUInt64)
  let locHit := a.scratchExprs.hc.getSessionRaw locKey epoch
  cases hhit : (locHit != notFound32 && isScratchHandle locHit &&
      Nat.blt (scratchIndex locHit) a.scratchExprs.exprCount.toNat &&
      a.scratchExprs.infoAt (scratchIndex locHit) == infoP &&
      a.scratchExprs.arg0At (scratchIndex locHit) == structCid &&
      a.extra0At (a.scratchExprs.arg1At (scratchIndex locHit)) == fieldIdx &&
      a.extra1At (a.scratchExprs.arg1At (scratchIndex locHit)) == sub) with
  | true =>
    simp only [↓reduceIte]
    have ⟨h123456, hx1B⟩ := (Bool.and_eq_true _ _).mp hhit
    have ⟨h12345, hx0B⟩ := (Bool.and_eq_true _ _).mp h123456
    have ⟨h1234, ha0B⟩ := (Bool.and_eq_true _ _).mp h12345
    have ⟨h123, hinfB⟩ := (Bool.and_eq_true _ _).mp h1234
    have ⟨h12, hltB⟩ := (Bool.and_eq_true _ _).mp h123
    have ⟨_, hscr⟩ := (Bool.and_eq_true _ _).mp h12
    have hlt : scratchIndex locHit < a.scratchExprs.exprCount.toNat := (nat_blt_eq_true _ _).mp hltB
    have hlive : LiveExprHandle a locHit := by unfold LiveExprHandle; simp only [hscr, ↓reduceIte]; exact hlt
    have hinfo : a.exprInfo locHit = infoP := by
      unfold ConIxArena.exprInfo; simp only [hscr, ↓reduceIte, u32_or_zero]; exact (beqU32_eq_true _ _).mp hinfB
    have hne0 : a.exprInfo locHit ≠ (0 : UInt32) := by
      rw [hinfo]; exact packInfo_ne_zero_of_tag etagProj _ _ true false pwCodeUnknown _ (by decide) (by decide)
    have hr : RealExprHandle a locHit := realExprHandle_of_live_info_ne_zero hi hlive hne0
    have htag : a.exprTag locHit = etagProj := by
      unfold ConIxArena.exprTag; rw [hinfo]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
    have ha0 : a.exprArg0 locHit = structCid := by
      unfold ConIxArena.exprArg0; simp only [hscr, ↓reduceIte, u32_or_zero]; exact (beqU32_eq_true _ _).mp ha0B
    have ha1Eq : a.exprArg1 locHit = a.scratchExprs.arg1At (scratchIndex locHit) := by
      unfold ConIxArena.exprArg1; simp only [hscr, ↓reduceIte, u32_or_zero]
    have hliveEx : LiveExtraHandle a (a.exprArg1 locHit) := (hi.exprClosed locHit hr).2.2.2.2.2.2.2.2 htag |>.1
    have hx0 : a.extra0At (a.exprArg1 locHit) = fieldIdx := by rw [ha1Eq]; exact (beqU32_eq_true _ _).mp hx0B
    have hx1 : a.extra1At (a.exprArg1 locHit) = sub := by rw [ha1Eq]; exact (beqU32_eq_true _ _).mp hx1B
    exact ⟨ArenaExt.refl _, hi, fun _ => .proj hr htag ha0 rfl hliveEx hx0 hx1 hsub⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hax := allocExtra_ext_all a.scratchExprs fieldIdx sub hi.sizesOk
    rcases a with ⟨eb, sl, se⟩
    dsimp only [infoP, locKey] at *
    rcases hal : se.allocExtra fieldIdx sub with ⟨se1, ex⟩
    simp only [hal] at hax ⊢
    obtain ⟨hsz1, hext1, hcnt1, hexOk⟩ := hax
    let a1 : ConIxArena := ⟨eb, sl, se1⟩
    have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
    have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
    cases hsent : isSentinel32 ex with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hsent.symm.trans h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hscrEx, hltEx, hx0, hx1⟩ := hexOk hsent
      have hliveEx : LiveExtraHandle a1 ex := by unfold LiveExtraHandle; simp only [hscrEx, ↓reduceIte]; exact hltEx
      have hx0' : a1.extra0At ex = fieldIdx := by unfold ConIxArena.extra0At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx0
      have hx1' : a1.extra1At ex = sub := by unfold ConIxArena.extra1At; simp only [hscrEx, ↓reduceIte, u32_or_zero]; exact hx1
      have hsub1 := hsub.mono hextA1
      have hms := hi1.metaOk hsub1
      have hinfoSubEq : a1.exprInfo sub = (⟨eb, sl, se⟩ : ConIxArena).exprInfo sub := hextA1.exprInfo_eq hsub.live
      have hloSubEq : a1.exprMaskLo sub = (⟨eb, sl, se⟩ : ConIxArena).exprMaskLo sub := hextA1.exprMaskLo_eq hsub.live
      have hhiSubEq : a1.exprMaskHi sub = (⟨eb, sl, se⟩ : ConIxArena).exprMaskHi sub := hextA1.exprMaskHi_eq hsub.live
      by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
      · have halN := allocNode_spec se1 infoP structCid ex (1 : UInt32)
            ((⟨eb, sl, se⟩ : ConIxArena).exprMaskLo sub) ((⟨eb, sl, se⟩ : ConIxArena).exprMaskHi sub) hsz1 hfull
        rcases hn : se1.allocNode infoP structCid ex (1 : UInt32)
            ((⟨eb, sl, se⟩ : ConIxArena).exprMaskLo sub) ((⟨eb, sl, se⟩ : ConIxArena).exprMaskHi sub) with ⟨se2, id⟩
        simp only [hn] at halN ⊢
        obtain ⟨hid, hcnt2, hsz2, hext2, hinf2, ha02, ha12, hlo2, hhi2⟩ := halN
        have hnsId : isSentinel32 id = false := hid ▸ isSentinel32_mkScratchHandle_any _
        simp only [hnsId, Bool.false_eq_true, ↓reduceIte]
        let se3 : ScratchExprSoA := { se2 with hc := se2.hc.insertSession locKey id epoch }
        have hsz3 : ScratchExprSizesOk se3 := hsz2
        have hext23 : ScratchExprExt se2 se3 :=
          ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
           fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
           fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
           fun _ _ => rfl, fun h => h⟩
        have hext13 : ArenaExt a1 ⟨eb, sl, se3⟩ := ⟨rfl, ScratchLvlExt.refl _, hext2.trans hext23⟩
        have hext03 : ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, se3⟩ := hextA1.trans hext13
        let a3 : ConIxArena := ⟨eb, sl, se3⟩
        have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
        have hsi : scratchIndex id = se1.exprCount.toNat :=
          hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
        have hrId : RealExprHandle a3 id := by
          unfold RealExprHandle; simp only [hscrId, ↓reduceIte, hsi]
          change 2 ≤ se1.exprCount.toNat ∧ se1.exprCount.toNat < se2.exprCount.toNat
          exact ⟨hi1.scrCountGe2, by omega⟩
        have hinfoId : a3.exprInfo id = infoP := by
          unfold ConIxArena.exprInfo; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact hinf2
        have htagId : a3.exprTag id = etagProj := by
          unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
        have ha0Id : a3.exprArg0 id = structCid := by
          unfold ConIxArena.exprArg0; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha02
        have ha1Id : a3.exprArg1 id = ex := by
          unfold ConIxArena.exprArg1; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha12
        have hden : ExprDenotes a3 id (.proj (a3.env.keyOfCid structCid) fieldIdx.toNat Sub) :=
          .proj hrId htagId ha0Id ha1Id (hext13.liveExtra_mono hliveEx)
            (by rw [hext13.extra0At_eq hliveEx, hx0'])
            (by rw [hext13.extra1At_eq hliveEx, hx1']) (hsub1.mono hext13)
        have hmeta : ExprMetaOk a3 id (.proj (a3.env.keyOfCid structCid) fieldIdx.toNat Sub) :=
          ⟨by have hl : a3.exprMaskLo id = a1.exprMaskLo sub := by
                conv => lhs; unfold ConIxArena.exprMaskLo
                simp only [hscrId, ↓reduceIte, u32_or_zero]
                change se2.maskLoAt (scratchIndex id) = _; rw [hlo2, ← hloSubEq]
              have hh : a3.exprMaskHi id = a1.exprMaskHi sub := by
                conv => lhs; unfold ConIxArena.exprMaskHi
                simp only [hscrId, ↓reduceIte, u32_or_zero]
                change se2.maskHiAt (scratchIndex id) = _; rw [hhi2, ← hhiSubEq]
              rw [hl, hh]; exact bVarMaskInv_proj hms.mask,
           fun hne => by
             unfold ConIxArena.exprBVarBound at hne ⊢
             have hbvbS : (infoBVarBound (a1.exprInfo sub)).toNat < 2 ^ 16 := bvb_lt_2_16 a1 sub
             rw [hinfoId] at hne ⊢; dsimp only [infoP] at hne ⊢; rw [← hinfoSubEq] at hne ⊢
             rw [infoBVarBound_packInfo, u32_and_0xffff hbvbS] at hne ⊢
             exact hms.bvb hne,
           fun hfv => by
             unfold ConIxArena.exprHasFVar at hfv; rw [hinfoId] at hfv; dsimp only [infoP] at hfv
             rw [← hinfoSubEq, infoHasFVar_packInfo] at hfv; exact hms.noFVar hfv,
           fun hlp => by
             unfold ConIxArena.exprHasLP at hlp; rw [hinfoId] at hlp; dsimp only [infoP] at hlp
             rw [← hinfoSubEq, infoHasLP_packInfo] at hlp; exact hms.noLP hlp,
           fun hpf => by
             unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf; dsimp only [infoP] at hpf
             rw [infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
        have hi3 := arenaInv_extend_one hi1 hext13 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz3 hid hcnt2 hden hmeta
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun _ => by
            rw [ha1Id, hext13.extra1At_eq hliveEx, hx1']
            exact ⟨hext13.liveExtra_mono hliveEx, hext13.realExpr_mono hsub1.real⟩)
        exact ⟨hext03, hi3, fun _ => hden⟩
      · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
        simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte, isSentinel32_fallback]
        exact ⟨hextA1, hi1, fun h => Bool.noConfusion h⟩

private theorem allocNat_spec (s : ScratchExprSoA) (n : Nat) (hsz : ScratchExprSizesOk s) :
    let (s', ph) := s.allocNat n
    ScratchExprSizesOk s' ∧ ScratchExprExt s s' ∧ s'.exprCount = s.exprCount ∧
    (isSentinel32 ph = false →
      isScratchHandle ph = true ∧ scratchIndex ph < s'.natCount.toNat ∧
      s'.natPool.getD (scratchIndex ph) 0 = n) := by
  rcases s with ⟨inf, x0, x1, hs, lo, hi, sl, e0, e1, np, so, sb,
    ec, ecap, rth, slc, slcap, exc, excap, nc, ncap, soc, socap, sbc, sbcap, hc, sm, se⟩
  unfold ScratchExprSoA.allocNat
  cases hle : u32Le ncap nc with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hsz, ScratchExprExt.refl _, trivial, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [ScratchExprSizesOk] at hsz
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hrest⟩ := hsz
    have hlt : nc.toNat < ncap.toNat := by
      by_cases h0 : nc.toNat < ncap.toNat
      · exact h0
      · exfalso; have := (u32Le_eq_true ncap nc).mpr (by omega); rw [this] at hle; exact Bool.noConfusion hle
    have hadd : (nc + (1 : UInt32)).toNat = nc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hsi : scratchIndex (mkScratchHandle nc.toNat) = nc.toNat :=
      scratchIndex_mkScratchHandle (by omega)
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
             by dsimp only; rw [hadd]; omega, by simp [h17], hrest⟩,
            ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by dsimp only; rw [hadd]; omega,
             Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
             fun i hii => by
               dsimp only at hii ⊢
               rw [array_getD_eq_getElem! _ i _ (by simp [h17]; omega),
                   array_getD_eq_getElem! _ i _ (by rw [h17]; omega),
                   array_setIfInBounds_getElem! np nc.toNat i _ (by rw [h17]; omega)]
               simp [Nat.ne_of_lt hii],
             fun _ _ => rfl, fun _ _ => rfl, id⟩,
            trivial, fun _ =>
              ⟨isScratchHandle_mkScratchHandle _, by rw [hsi, hadd]; omega,
               by rw [hsi, array_getD_eq_getElem! _ _ _ (by simp [h17]; omega),
                    array_setIfInBounds_getElem! np nc.toNat nc.toNat _ (by rw [h17]; omega)]; simp⟩⟩

theorem mkNatLit_spec (a : ConIxArena) (n : Nat) (epoch : UInt32) (hi : ArenaInv a) :
    let (a', id) := a.mkNatLit n epoch
    ArenaExt a a' ∧ ArenaInv a' ∧ (isSentinel32 id = false → ExprDenotes a' id (.lit (.natVal n))) := by
  unfold ConIxArena.mkNatLit
  cases hsm : Nat.blt n 0x10000000000000000 with
  | true =>
    simp only [↓reduceIte]
    have hlt64 : n < 2 ^ 64 := (nat_blt_eq_true _ _).mp hsm
    have hrecon : (UInt32.ofNat n).toNat + ((UInt32.ofNat (n >>> 32)).toNat <<< 32) = n := by
      rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : n / 2 ^ 32 < 2 ^ 32), Nat.shiftLeft_eq]
      omega
    have hne0 := packInfo_ne_zero_of_tag etagNatImm false false false false pwCodeUnknown 0 (by decide) (by decide)
    have htagEq := infoTag_packInfo etagNatImm false false false false pwCodeUnknown 0 (by decide)
    refine mkScratchExpr2_arenaInv a etagNatImm (UInt32.ofNat n) (UInt32.ofNat (n >>> 32)) _ (0 : UInt32) 0 0 epoch hi hne0
      (fun a' id _ _ hr hinfo ha0 ha1 => by
        rw [← hrecon]
        exact .natImm hr (by unfold ConIxArena.exprTag; rw [hinfo, htagEq]) ha0 ha1)
      (fun a' id _ _ _ hinfo _ _ hlo hhi =>
        ⟨by rw [hlo, hhi]; exact bVarMaskInv_lit _,
         fun _ => Nat.zero_le _,
         fun _ => rfl,
         fun _ => trivial,
         fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfo, infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩)
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
      (fun a' id _ hinfo _ _ ht => by unfold ConIxArena.exprTag at ht; rw [hinfo, htagEq] at ht; exact absurd ht (by decide))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have han := allocNat_spec a.scratchExprs n hi.sizesOk
    rcases a with ⟨eb, sl, se⟩
    rcases hal : se.allocNat n with ⟨se1, ph⟩
    simp only [hal] at han ⊢
    obtain ⟨hsz1, hext1, hcnt1, hnatOk⟩ := han
    let a1 : ConIxArena := ⟨eb, sl, se1⟩
    have hextA1 : ArenaExt ⟨eb, sl, se⟩ a1 := ⟨rfl, ScratchLvlExt.refl _, hext1⟩
    have hi1 : ArenaInv a1 := arenaInv_of_same_exprCount hi hextA1 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz1 hcnt1
    cases hps : isSentinel32 ph with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hextA1, hi1, fun h => Bool.noConfusion (hps.symm.trans h)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hscrPh, hltPh, hvalPh⟩ := hnatOk hps
      have hliveNat : LiveNatHandle a1 ph := by unfold LiveNatHandle; simp only [hscrPh, ↓reduceIte]; exact hltPh
      by_cases hfull : se1.exprCount.toNat < se1.exprCap.toNat
      · let infoB := packInfo etagNatBig false false false false pwCodeUnknown (0 : UInt32)
        let hashB := mixHash32 (41 : UInt32) (UInt32.ofNat n)
        have halN := allocNode_spec se1 infoB ph (0 : UInt32) hashB (0 : UInt32) (0 : UInt32) hsz1 hfull
        rcases hn : se1.allocNode infoB ph (0 : UInt32) hashB (0 : UInt32) (0 : UInt32) with ⟨se2, id⟩
        simp only [hn] at halN
        change ArenaExt ⟨eb, sl, se⟩ ⟨eb, sl, se2⟩ ∧ ArenaInv ⟨eb, sl, se2⟩ ∧
          (isSentinel32 id = false → ExprDenotes ⟨eb, sl, se2⟩ id (.lit (.natVal n)))
        obtain ⟨hid, hcnt2, hsz2, hext2, hinf2, ha02, ha12, hlo2, hhi2⟩ := halN
        let a2 : ConIxArena := ⟨eb, sl, se2⟩
        have hext12 : ArenaExt a1 a2 := ⟨rfl, ScratchLvlExt.refl _, hext2⟩
        have hext02 : ArenaExt ⟨eb, sl, se⟩ a2 := hextA1.trans hext12
        have hscrId : isScratchHandle id = true := hid ▸ isScratchHandle_mkScratchHandle _
        have hsi : scratchIndex id = se1.exprCount.toNat :=
          hid ▸ scratchIndex_mkScratchHandle (by have := hsz1.1; omega)
        have hrId : RealExprHandle a2 id := by
          unfold RealExprHandle; simp only [hscrId, ↓reduceIte, hsi]
          change 2 ≤ se1.exprCount.toNat ∧ se1.exprCount.toNat < se2.exprCount.toNat
          exact ⟨hi1.scrCountGe2, by omega⟩
        have hinfoId : a2.exprInfo id = infoB := by
          unfold ConIxArena.exprInfo; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact hinf2
        have htagId : a2.exprTag id = etagNatBig := by
          unfold ConIxArena.exprTag; rw [hinfoId]; exact infoTag_packInfo _ _ _ _ _ _ _ (by decide)
        have ha0Id : a2.exprArg0 id = ph := by
          unfold ConIxArena.exprArg0; simp only [hscrId, ↓reduceIte, u32_or_zero]; exact ha02
        have hval2 : a2.natPoolAt ph = n := by
          rw [hext12.natPoolAt_eq hliveNat]; unfold ConIxArena.natPoolAt; simp only [hscrPh, ↓reduceIte]; exact hvalPh
        have hden : ExprDenotes a2 id (.lit (.natVal n)) := by
          rw [← hval2]; exact .natBig hrId htagId ha0Id (hext12.liveNat_mono hliveNat)
        have hmeta : ExprMetaOk a2 id (.lit (.natVal n)) :=
          ⟨by unfold ConIxArena.exprMaskLo ConIxArena.exprMaskHi
              simp only [hscrId, ↓reduceIte, u32_or_zero]; rw [hlo2, hhi2]; exact bVarMaskInv_lit _,
           fun _ => Nat.zero_le _,
           fun _ => rfl,
           fun _ => trivial,
           fun hpf => by unfold ConIxArena.exprIsProofFast at hpf; rw [hinfoId] at hpf; dsimp only [infoB] at hpf; rw [infoIsProofFast_packInfo] at hpf; exact Bool.noConfusion hpf⟩
        have hi2 := arenaInv_extend_one hi1 hext12 (arenaLvlInv_of_eq hi.lvlInv rfl rfl) hsz2 hid hcnt2 hden hmeta
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; rcases ht with h | h | h <;> exact absurd h (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun _ => by rw [ha0Id]; exact hext12.liveNat_mono hliveNat)
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
          (fun ht => by rw [htagId] at ht; exact absurd ht (by decide))
        exact ⟨hext02, hi2, fun _ => hden⟩
      · have hle : u32Le se1.exprCap se1.exprCount = true := (u32Le_eq_true _ _).mpr (by omega)
        simp only [ScratchExprSoA.allocNode, hle, ↓reduceIte]
        exact ⟨hextA1, hi1, fun h => by rw [isSentinel32_fallback] at h; exact Bool.noConfusion h⟩

/-! ### Level-List Equivalence & Stack Push Helpers (`constLvlsIsEquiv`, `wmIotaCheckLvls`, `pushConstLvlsLoop`) -/

private theorem constLvlsIsEquivLoop_sound (e1 e2 : ExprId) (len : Nat) :
    ∀ (rem i : Nat) (st : WmState) {us1 us2 : List Level},
      i + rem = len →
      us1.length = len → us2.length = len →
      WmLvlStateInv st →
      (∀ (j : Nat), j < len → LvlDenotes st.arena (st.arena.exprConstLvlAt e1 j) us1[j]!) →
      (∀ (j : Nat), j < len → LvlDenotes st.arena (st.arena.exprConstLvlAt e2 j) us2[j]!) →
      LiveExprHandle st.arena e1 → LiveExprHandle st.arena e2 →
      let (st', ok) := constLvlsIsEquivLoop e1 e2 len rem i st
      ArenaExt st.arena st'.arena ∧
      st'.arena.scratchExprs = st.arena.scratchExprs ∧
      st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
      st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
      st'.maxReadLim = st.maxReadLim ∧
      WmLvlStateInv st' ∧
      (ok = true → ∀ j, i ≤ j → j < len → LevelEquiv us1[j]! us2[j]!)
  | 0, i, st, _, _, heq, _, _, hst, _, _, _, _ => by
    unfold constLvlsIsEquivLoop; dsimp only
    exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ j hj1 hj2 => by omega⟩
  | rem + 1, i, st, us1, us2, heq, hl1, hl2, hst, hd1, hd2, he1, he2 => by
    unfold constLvlsIsEquivLoop
    have hnf : Nat.ble len i = false := by
      cases hb : Nat.ble len i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < len := by omega
    have hsp := lvlIsEquiv_sound st (st.arena.exprConstLvlAt e1 i) (st.arena.exprConstLvlAt e2 i) 64
      hst (hd1 i hilt) (hd2 i hilt)
    cases hr : lvlIsEquiv st (st.arena.exprConstLvlAt e1 i) (st.arena.exprConstLvlAt e2 i) 64 with
    | mk st1 ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hsp
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hconstLvlEq : ∀ (e : ExprId), LiveExprHandle st.arena e → ∀ j,
            st1.arena.exprConstLvlAt e j = st.arena.exprConstLvlAt e j := by
          intro e he j; unfold ConIxArena.exprConstLvlAt
          rw [hext1.exprTag_eq he, hext1.exprArg1_eq he]
          unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
        have hih := constLvlsIsEquivLoop_sound e1 e2 len rem (i + 1) st1 (us1 := us1) (us2 := us2)
          (by omega) hl1 hl2 hst1
          (fun j hj => by rw [hconstLvlEq e1 he1 j]; exact (hd1 j hj).mono hext1)
          (fun j hj => by rw [hconstLvlEq e2 he2 j]; exact (hd2 j hj).mono hext1)
          (hext1.liveExpr_mono he1) (hext1.liveExpr_mono he2)
        cases hr2 : constLvlsIsEquivLoop e1 e2 len rem (i + 1) st1 with
        | mk st2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih
          refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hwm2.trans hwm1, hep2.trans hep1,
                  htl2.trans htl1, htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hok1 rfl
          · exact hok2 h2t j (by omega) hj2

theorem constLvlsIsEquivLoop_caches (e1 e2 : ExprId) (n : Nat) :
    ∀ (rem j : Nat) (st : WmState),
      WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (constLvlsIsEquivLoop e1 e2 n rem j st)
  | 0, _, _ => rfl
  | rem + 1, j, st => by
    unfold constLvlsIsEquivLoop
    refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
    dsimp only
    have h1 := lvlIsEquiv_caches st (st.arena.exprConstLvlAt e1 j) (st.arena.exprConstLvlAt e2 j) 64
    rcases hr : lvlIsEquiv st (st.arena.exprConstLvlAt e1 j) (st.arena.exprConstLvlAt e2 j) 64 with ⟨st1, ok⟩
    rw [hr] at h1; dsimp only
    refine ite_elim_dc (fun _ => h1) (fun _ => (constLvlsIsEquivLoop_caches e1 e2 n rem (j + 1) st1).trans h1)

theorem constLvlsIsEquiv_caches (st : WmState) (e1 e2 : ExprId) :
    WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (constLvlsIsEquiv st e1 e2) := by
  unfold constLvlsIsEquiv
  refine ite_elim_dc (fun _ => rfl) (fun _ => constLvlsIsEquivLoop_caches e1 e2 _ _ 0 st)

theorem constLvlsIsEquiv_deltaC (st : WmState) (e1 e2 : ExprId) :
    DcEq st.deltaC (constLvlsIsEquiv st e1 e2) :=
  (Prod.mk.inj (Prod.mk.inj (constLvlsIsEquiv_caches st e1 e2)).2).1

theorem wmIotaCheckLvls_caches (cH rH : ExprId) (n off : Nat) :
    ∀ (rem j : Nat) (st : WmState),
      WmCachesEq (st.rawWhnfC, st.deltaC, st.instC) (wmIotaCheckLvls cH rH n off rem j st)
  | 0, _, _ => rfl
  | rem + 1, j, st => by
    unfold wmIotaCheckLvls
    refine ite_elim_dc (fun _ => rfl) (fun _ => ?_)
    dsimp only
    have h1 := lvlIsEquiv_caches st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64
    rcases hr : lvlIsEquiv st (st.arena.exprConstLvlAt cH j) (st.arena.exprConstLvlAt rH (off + j)) 64 with ⟨st1, ok⟩
    rw [hr] at h1; dsimp only
    refine ite_elim_dc (fun _ => h1) (fun _ => (wmIotaCheckLvls_caches cH rH n off rem (j + 1) st1).trans h1)

theorem wmIotaCheckLvls_deltaC (cH rH : ExprId) (n off : Nat) (rem j : Nat) (st : WmState) :
    DcEq st.deltaC (wmIotaCheckLvls cH rH n off rem j st) :=
  (Prod.mk.inj (Prod.mk.inj (wmIotaCheckLvls_caches cH rH n off rem j st)).2).1

theorem levelEquivList_of_getElem! {us1 us2 : List Level} (hlen : us1.length = us2.length)
    (h : ∀ j < us1.length, LevelEquiv us1[j]! us2[j]!) : LevelEquivList us1 us2 := by
  intro φ
  induction us1 generalizing us2 with
  | nil => cases us2 with | nil => trivial | cons _ _ => simp at hlen
  | cons a as ih =>
    cases us2 with
    | nil => simp at hlen
    | cons b bs =>
      refine ⟨h 0 (by simp) φ, ih (by simp at hlen; omega) (fun j hj => h (j + 1) (by simp; omega))⟩

theorem constLvlsIsEquiv_sound (st : WmState) (e1 e2 : ExprId) {k1 k2 : Key .anon} {us1 us2 : List Level}
    (hst : WmLvlStateInv st)
    (h1 : ExprDenotes st.arena e1 (.const k1 us1)) (h2 : ExprDenotes st.arena e2 (.const k2 us2))
    (hct1 : isConstTag (st.arena.exprTag e1) = true) (hct2 : isConstTag (st.arena.exprTag e2) = true) :
    let (st', ok) := constLvlsIsEquiv st e1 e2
    ArenaExt st.arena st'.arena ∧
    st'.arena.scratchExprs = st.arena.scratchExprs ∧
    st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
    st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
    st'.maxReadLim = st.maxReadLim ∧
    WmLvlStateInv st' ∧
    (ok = true → LevelEquivList us1 us2) := by
  obtain ⟨us1', heq1, hl1, hd1⟩ := h1.const_inv hct1
  obtain ⟨us2', heq2, hl2, hd2⟩ := h2.const_inv hct2
  cases heq1; cases heq2
  unfold constLvlsIsEquiv; dsimp only
  cases hneq : Nat.beq (st.arena.exprConstLvlCount e1) (st.arena.exprConstLvlCount e2) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨ArenaExt.refl _, trivial, trivial, trivial, trivial, trivial, trivial, hst, fun h => Bool.noConfusion h⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hlenEq : st.arena.exprConstLvlCount e1 = st.arena.exprConstLvlCount e2 := Nat.eq_of_beq_eq_true hneq
    have hsp := constLvlsIsEquivLoop_sound e1 e2 (st.arena.exprConstLvlCount e1)
      (st.arena.exprConstLvlCount e1) 0 st (us1 := us1) (us2 := us2)
      (Nat.zero_add _) hl1 (hl2.trans hlenEq.symm) hst
      (fun j hj => by rw [getElem!_pos us1 j (by omega)]; exact hd1 j (by omega))
      (fun j hj => by rw [getElem!_pos us2 j (by omega)]; exact hd2 j (by omega))
      h1.live h2.live
    cases hr : constLvlsIsEquivLoop e1 e2 (st.arena.exprConstLvlCount e1) (st.arena.exprConstLvlCount e1) 0 st with
    | mk st' ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hok⟩ := hsp
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun ht =>
        levelEquivList_of_getElem! (by omega) (fun j hj => hok ht j (Nat.zero_le _) (by omega))⟩

theorem wmIotaCheckLvls_sound (cHead recHead : ExprId) (ctorNumLvls lvlOff : Nat) :
    ∀ (rem i : Nat) (st : WmState) {usC usR : List Level},
      i + rem = ctorNumLvls →
      usC.length = ctorNumLvls → lvlOff + ctorNumLvls ≤ usR.length →
      WmLvlStateInv st →
      (∀ (j : Nat), j < ctorNumLvls → LvlDenotes st.arena (st.arena.exprConstLvlAt cHead j) usC[j]!) →
      (∀ (j : Nat), j < ctorNumLvls → LvlDenotes st.arena (st.arena.exprConstLvlAt recHead (lvlOff + j)) usR[lvlOff + j]!) →
      LiveExprHandle st.arena cHead → LiveExprHandle st.arena recHead →
      let (st', ok) := wmIotaCheckLvls cHead recHead ctorNumLvls lvlOff rem i st
      ArenaExt st.arena st'.arena ∧
      st'.arena.scratchExprs = st.arena.scratchExprs ∧
      st'.wm = st.wm ∧ st'.curEpoch = st.curEpoch ∧
      st'.taskLimit = st.taskLimit ∧ st'.taskCaps = st.taskCaps ∧
      st'.maxReadLim = st.maxReadLim ∧
      WmLvlStateInv st' ∧
      (ok = true → ∀ j, i ≤ j → j < ctorNumLvls → LevelEquiv usC[j]! usR[lvlOff + j]!)
  | 0, i, st, _, _, heq, _, _, hst, _, _, _, _ => by
    unfold wmIotaCheckLvls; dsimp only
    exact ⟨ArenaExt.refl _, rfl, rfl, rfl, rfl, rfl, rfl, hst, fun _ j hj1 hj2 => by omega⟩
  | rem + 1, i, st, usC, usR, heq, hlC, hlR, hst, hdC, hdR, hcH, hrH => by
    unfold wmIotaCheckLvls
    have hnf : Nat.ble ctorNumLvls i = false := by
      cases hb : Nat.ble ctorNumLvls i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hilt : i < ctorNumLvls := by omega
    have hsp := lvlIsEquiv_sound st (st.arena.exprConstLvlAt cHead i)
      (st.arena.exprConstLvlAt recHead (lvlOff + i)) 64 hst (hdC i hilt) (hdR i hilt)
    cases hr : lvlIsEquiv st (st.arena.exprConstLvlAt cHead i) (st.arena.exprConstLvlAt recHead (lvlOff + i)) 64 with
    | mk st1 ok =>
      rw [hr] at hsp; dsimp only at hsp ⊢
      obtain ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, hok1⟩ := hsp
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact ⟨hext1, hexpr1, hwm1, hep1, htl1, htc1, hmr1, hst1, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hconstLvlEq : ∀ (e : ExprId), LiveExprHandle st.arena e → ∀ j,
            st1.arena.exprConstLvlAt e j = st.arena.exprConstLvlAt e j := by
          intro e he j; unfold ConIxArena.exprConstLvlAt
          rw [hext1.exprTag_eq he, hext1.exprArg1_eq he]
          unfold ConIxArena.lvlSliceElemAt; rw [hexpr1, hext1.env_eq_get]
        have hih := wmIotaCheckLvls_sound cHead recHead ctorNumLvls lvlOff rem (i + 1) st1
          (usC := usC) (usR := usR) (by omega) hlC hlR hst1
          (fun j hj => by rw [hconstLvlEq cHead hcH j]; exact (hdC j hj).mono hext1)
          (fun j hj => by rw [hconstLvlEq recHead hrH (lvlOff + j)]; exact (hdR j hj).mono hext1)
          (hext1.liveExpr_mono hcH) (hext1.liveExpr_mono hrH)
        cases hr2 : wmIotaCheckLvls cHead recHead ctorNumLvls lvlOff rem (i + 1) st1 with
        | mk st2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hext2, hexpr2, hwm2, hep2, htl2, htc2, hmr2, hst2, hok2⟩ := hih
          refine ⟨hext1.trans hext2, hexpr2.trans hexpr1, hwm2.trans hwm1, hep2.trans hep1,
                  htl2.trans htl1, htc2.trans htc1, hmr2.trans hmr1, hst2, fun h2t j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; exact hok1 rfl
          · exact hok2 h2t j (by omega) hj2

theorem pushConstLvlsLoop_spec (a : ConIxArena) (constExpr : ExprId) (n : Nat) :
    ∀ (rem i : Nat) (wm : WmArea),
      i + rem = n → wm.WellFormed →
      let (wm', ok) := pushConstLvlsLoop a constExpr n rem i wm
      wm'.WellFormed ∧
      wm'.argStack = wm.argStack ∧ wm'.argSp = wm.argSp ∧ wm'.argCap = wm.argCap ∧
      wm'.envExprs = wm.envExprs ∧ wm'.envSp = wm.envSp ∧ wm'.envCap = wm.envCap ∧
      wm'.projStruct = wm.projStruct ∧ wm'.projField = wm.projField ∧ wm'.projArgMark = wm.projArgMark ∧
      wm'.projSp = wm.projSp ∧ wm'.projCap = wm.projCap ∧ wm'.lvlCap = wm.lvlCap ∧
      wm.lvlSp.toNat ≤ wm'.lvlSp.toNat ∧
      (∀ idx : UInt32, idx.toNat < wm.lvlSp.toNat → wm'.lvlAt idx = wm.lvlAt idx) ∧
      (ok = true →
        wm'.lvlSp.toNat = wm.lvlSp.toNat + rem ∧
        ∀ k < rem, wm'.lvlAt (wm.lvlSp + UInt32.ofNat k) = a.exprConstLvlAt constExpr (i + k))
  | 0, i, wm, _, hwm => by
    unfold pushConstLvlsLoop; dsimp only
    exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
           fun _ _ => rfl, fun _ => ⟨by omega, fun _ hk => by omega⟩⟩
  | rem + 1, i, wm, heq, hwm => by
    unfold pushConstLvlsLoop
    have hnf : Nat.ble n i = false := by
      cases hb : Nat.ble n i with
      | false => rfl | true => have := (nat_ble_eq_true _ _).mp hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    have hp := WmArea.pushLvl_spec hwm (a.exprConstLvlAt constExpr i)
    cases hr1 : wm.pushLvl (a.exprConstLvlAt constExpr i) with
    | mk wm1 ok1 =>
      rw [hr1] at hp; dsimp only at hp ⊢
      obtain ⟨hwm1, haS1, haSp1, haC1, heS1, heSp1, heC1, hpSt1, hpFd1, hpMk1, hpSp1, hpC1, hlC1, hf1, ht1⟩ := hp
      cases ok1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [hf1 rfl]
        exact ⟨hwm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
               fun _ _ => rfl, fun h => Bool.noConfusion h⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hlSp1, htop1, hkeep1⟩ := ht1 rfl
        have hih := pushConstLvlsLoop_spec a constExpr n rem (i + 1) wm1 (by omega) hwm1
        cases hr2 : pushConstLvlsLoop a constExpr n rem (i + 1) wm1 with
        | mk wm2 ok2 =>
          rw [hr2] at hih; dsimp only at hih ⊢
          obtain ⟨hwm2, haS2, haSp2, haC2, heS2, heSp2, heC2, hpSt2, hpFd2, hpMk2, hpSp2, hpC2, hlC2, hle2, hkeep2, hok2⟩ := hih
          refine ⟨hwm2, haS2.trans haS1, haSp2.trans haSp1, haC2.trans haC1,
                  heS2.trans heS1, heSp2.trans heSp1, heC2.trans heC1,
                  hpSt2.trans hpSt1, hpFd2.trans hpFd1, hpMk2.trans hpMk1,
                  hpSp2.trans hpSp1, hpC2.trans hpC1, hlC2.trans hlC1,
                  by omega, fun idx hidx => (hkeep2 idx (by omega)).trans (hkeep1 idx hidx), fun h2t => ?_⟩
          obtain ⟨hlSp2, hget2⟩ := hok2 h2t
          refine ⟨by omega, fun k hk => ?_⟩
          cases k with
          | zero =>
            have hadd0 : wm.lvlSp + UInt32.ofNat 0 = wm.lvlSp := by
              apply u32_eq_of_toNat_eq; rw [UInt32.toNat_add]; simp
            rw [hadd0, hkeep2 wm.lvlSp (by omega), htop1, Nat.add_zero]
          | succ k' =>
            have hcapLt := UInt32.toNat_lt wm2.lvlCap
            have hleCap : wm2.lvlSp.toNat ≤ wm2.lvlCap.toNat := hwm2.2.2.2.2.2.2.2.2.1
            have haddEq : wm.lvlSp + UInt32.ofNat (k' + 1) = wm1.lvlSp + UInt32.ofNat k' := by
              apply u32_eq_of_toNat_eq
              rw [UInt32.toNat_add, UInt32.toNat_add, u32_ofNat_toNat (by omega), u32_ofNat_toNat (by omega),
                  hlSp1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [haddEq, hget2 k' (by omega), show i + 1 + k' = i + (k' + 1) by omega]


end Ix.ConIx.Verify
