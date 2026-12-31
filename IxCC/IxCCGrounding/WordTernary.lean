import IxCCGrounding.WordAccel

/-!
# Ternary word operations in the model (`IxCCGrounding.WordTernary`, IxMP lane R, E2)

The four carry components IxMP's word layer names by statement (`addCarryLo`, `addCarryOut`,
`subBorrowLo`, `subBorrowOut`; `Src.Table.statementWordOps`, stage W-b) are word entries of three
arguments, computed by SrcEval's rule F6w through `WordOp.eval3`. The binary machinery of step W
(`NForm`, `spec`, `wordStmtK`, `WordStmt`, `wordAccel_of_eqns`) is about one or two arguments and
stays as it is; this module is its three-argument counterpart, used beside it:

* `NForm3`, a `Nat` formula over three variables; `form_den3`: at literals it denotes the literal of
  its value (`nat_accel`).
* `spec3 w op`: the formula each carry component's stored theorem states, exactly as
  `Src.Table.statementWordEqnType` writes it (`cm := z mod M`, the carry in `1 - (1 - cm)`, …);
  `spec3_val`: below the size it is `WordOp.eval3`'s word.
* `wordStmtK3`, `WordStmt3`: the stored theorem's statement over keys (three binders).
* `wordAccel3_of_eqns`: **the model fact** — at words below the size, the operation's set applied to
  the bridge's towers of its three arguments is the bridge's tower of `eval3`'s word.

The word clause reads `WordStmt ∨ WordStmt3` (`IxCCGrounding.WordFire.WordEntryFacts`) and the check
decides it (`IxCCGrounding.WordCheck.wordStmt3B`).
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels Width WordOp WordResult PrimOp)

universe w

-- `NForm3`, `spec3`, `wordStmtK3` live in production `IxCC.Ground.WordCheck` (transitively
-- imported via `WordAccel`).

section Den

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- **A three-variable formula at literal arguments denotes the literal of its value.** -/
theorem form_den3 (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {ex ey ez : KExpr} {vx vy vz : Nat}
    (hx : Denotes M.cval env φ ρ ex (litSet M φ vx)) (hy : Denotes M.cval env φ ρ ey (litSet M φ vy))
    (hz : Denotes M.cval env φ ρ ez (litSet M φ vz)) :
    ∀ f : NForm3, f.ok = true →
      (∀ o ∈ f.ops, ∃ ci : ConstantInfo .anon, env.find? (primKey o) = some ci ∧
        ci.toConstantVal.levelParams = []) →
      Denotes M.cval env φ ρ (f.toK ex ey ez) (litSet M φ (f.val vx vy vz))
  | .x, _, _ => hx
  | .y, _, _ => hy
  | .z, _, _ => hz
  | .lit n, _, _ => (lit_den M (natFacts M hN φ) ρ n _).mpr rfl
  | .op o a b, hok, hst => by
    simp only [NForm3.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨ho, ha⟩, hb⟩ := hok
    have hF := natFacts M hN φ
    have hda := form_den3 M hacc hN hx hy hz a ha (fun o' h => hst o' (by simp [NForm3.ops, h]))
    have hdb := form_den3 M hacc hN hx hy hz b hb (fun o' h => hst o' (by simp [NForm3.ops, h]))
    obtain ⟨ci, hf, hl⟩ := hst o (by simp [NForm3.ops])
    have hK : Denotes M.cval env φ ρ (.const (primKey o) []) (M.cval (primKey o) φ) :=
      (den_const0 hf hl).mpr rfl
    have hprim : Denotes M.cval env φ ρ (primApp o (a.val vx vy vz) (b.val vx vy vz))
        (app (app (M.cval (primKey o) φ) (litSet M φ (a.val vx vy vz)))
          (litSet M φ (b.val vx vy vz))) := by
      have h21 : ¬ o.arity = 1 := by rw [arity_arith ho]; decide
      simp only [primApp, h21, ↓reduceIte]
      exact .app (.app hK ((lit_den M hF ρ _ _).mpr rfl)) ((lit_den M hF ρ _ _).mpr rfl)
    have hres := hacc o (a.val vx vy vz) (b.val vx vy vz) φ ρ _
      (fun h => absurd (h.symm.trans (arity_arith ho)) (by decide)) hprim
    rw [eval2_arith ho] at hres
    have hX := (lit_den M hF ρ _ _).mp hres
    show Denotes M.cval env φ ρ (.app (.app (.const (primKey o) []) (a.toK ex ey ez)) (b.toK ex ey ez))
      (litSet M φ (NForm.natOp o (a.val vx vy vz) (b.val vx vy vz)))
    rw [← hX]
    exact .app (.app hK hda) hdb

end Den

/-! ## The formula each carry component's theorem states -/

theorem div_of_lt_two {t S : Nat} (h : t < 2 * S) : t / S = if S ≤ t then 1 else 0 := by
  split
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)

theorem mod_of_lt_two {t S : Nat} (h : t < 2 * S) : t % S = if S ≤ t then t - S else t := by
  split
  · rename_i hle
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cin_eq (z : Nat) : 1 - (1 - z) = (if z == 0 then 0 else 1) := by
  by_cases h : z = 0
  · subst h; rfl
  · have : (z == 0) = false := by simp [h]
    rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- **Below the size, a carry component's formula is `WordOp.eval3`'s word.** -/
theorem spec3_val (w : Width) (op : WordOp) {f : NForm3} (hf : spec3 w op = some f) {x y z : Nat}
    (hx : x < w.size) (hy : y < w.size) (hz : z < w.size) :
    op.eval3 w x y z = some (.word w (f.val x y z)) := by
  obtain ⟨b, hb, hcin, hb1⟩ : ∃ b, (if z == 0 then 0 else 1) = b ∧ 1 - (1 - z) = b ∧ b ≤ 1 :=
    ⟨_, rfl, cin_eq z, by split <;> omega⟩
  cases op <;> simp only [spec3, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp only [WordOp.eval3, NForm3.val, NForm.natOp, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Nat.mod_eq_of_lt hz, hcin, hb, Option.some.injEq, WordResult.word.injEq, true_and]
  · rw [div_of_lt_two (S := w.size) (t := x + y + b) (by omega)]
  · rw [mod_of_lt_two (S := w.size) (t := w.size + x - (y + b)) (by omega)]
    split <;> split <;> omega
  · rw [div_of_lt_two (S := w.size) (t := w.size + x - (y + b)) (by omega)]
    split <;> split <;> omega

/-- Every operation of a carry formula is arithmetic. -/
theorem spec3_ok (w : Width) (op : WordOp) {f : NForm3} (hf : spec3 w op = some f) : f.ok = true := by
  cases op <;> simp only [spec3, Option.some.injEq, reduceCtorEq] at hf <;> subst hf <;>
    simp [NForm3.ok, NForm.arith]

/-- A carry formula exists only at a three-argument operation. -/
theorem spec3_arity {w : Width} {op : WordOp} {f : NForm3} (hf : spec3 w op = some f) :
    op.arity = 3 := by
  cases op <;> simp only [spec3, reduceCtorEq] at hf <;> rfl

theorem resultWidth_of_arity3 {w : Width} {op : WordOp} (h : op.arity = 3) : op.resultWidth w = w := by
  cases op <;> simp_all [WordOp.arity, WordOp.resultWidth]

/-! ## The statement over keys -/

/-- **What the model fact reads of a three-argument entry's statement** (decided by the check):
the operation has a carry formula, whose `Nat` operations are stored, and the stored theorem has
`wordStmtK3`'s statement. -/
def WordStmt3 (env : KEnv) (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Prop :=
  op.arity = 3 ∧ ∃ f, spec3 w op = some f ∧ (∀ o ∈ f.ops, KeyStored env (primKey o)) ∧
    ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 : BinderMeta),
      env.find? kThm = some (.thmInfo cv pf) ∧ cv.type = wordStmtK3 kc tk tk' f m1 m2 m3

/-- Below the size, a three-argument entry with its statement returns a word of its own width. -/
theorem eval3_word_of_stmt3 {env : KEnv} {kc kThm : KKey} {w : Width} {op : WordOp}
    {tk tk' : TowKeys} (hst : WordStmt3 env kc kThm w op tk tk') {x y z : Nat}
    (hx : x < w.size) (hy : y < w.size) (hz : z < w.size) {r : WordResult}
    (hr : op.eval3 w x y z = some r) : ∃ n, r = .word w n := by
  obtain ⟨-, f, hf, -⟩ := hst
  rw [spec3_val w op hf hx hy hz] at hr
  exact ⟨_, (Option.some.inj hr).symm⟩

section Accel

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A stored theorem `∀ x y z : Nat, @Eq T a b`, at three literals. -/
theorem thm_inst3 (M : Model V env) (hN : NatBasis env) (hE : EqBasis env) {kThm : KKey}
    {cv : ConstantVal .anon} {pf : KExpr} (hf : env.find? kThm = some (.thmInfo cv pf))
    {u : Level} {T a b : KExpr} {m1 m2 m3 : BinderMeta}
    (ht : cv.type = .forallE natK (.forallE natK (.forallE natK
      (Expr.mkAppN (.const eqName [u]) [T, a, b]) m3) m2) m1)
    (φ : LevelParam → Nat) (x y z : Nat) :
    ∃ v, Denotes M.cval env φ (push (litSet M φ z) (push (litSet M φ y)
          (push (litSet M φ x) (fun _ => empty)))) a v ∧
      Denotes M.cval env φ (push (litSet M φ z) (push (litSet M φ y)
          (push (litSet M φ x) (fun _ => empty)))) b v := by
  have hF := natFacts M hN φ
  obtain ⟨TT, hTT, hm⟩ := mem_key M hf φ (fun _ => empty)
  simp only [ConstantInfo.toConstantVal] at hTT
  rw [ht] at hTT
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF x)
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 (lit_mem M hF y)
  obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF.natD _ _).mpr rfl) hm2 (lit_mem M hF z)
  exact eq_of_inhabited M hE hB3 hm3

/-- **The model fact for a three-argument entry**: at words below the size, the operation's set
applied to the bridge's towers of its arguments is the bridge's tower of `WordOp.eval3`'s word (of
the operation's result width, which is its own). -/
theorem wordAccel3_of_eqns (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hE : EqBasis env) {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (hW : ∃ kB kR kS, BridgeStored env tk w.bits w.size kB kR kS)
    (hW' : ∃ kB kR kS, BridgeStored env tk' (op.resultWidth w).bits (op.resultWidth w).size kB kR kS)
    (hkc : KeyStored env kc) (hst : WordStmt3 env kc kThm w op tk tk') (φ : LevelParam → Nat)
    {x y z : Nat} (hx : x < w.size) (hy : y < w.size) (hz : z < w.size) {n : Nat}
    (hev : op.eval3 w x y z = some (.word w n)) :
    app (app (app (M.cval kc φ) (towV M tk w.bits w.size φ x)) (towV M tk w.bits w.size φ y))
      (towV M tk w.bits w.size φ z) = towV M tk' w.bits w.size φ n := by
  have hF := natFacts M hN φ
  obtain ⟨kB, kR, kS, hB⟩ := hW
  obtain ⟨kB', kR', kS', hB'⟩ := hW'
  obtain ⟨h3, f, hf, hops, cv, pf, m1, m2, m3, hfT, htT⟩ := hst
  rw [resultWidth_of_arity3 h3] at hB'
  have hofN : ∀ a, a < w.size →
      app (M.cval tk.ofNat φ) (litSet M φ a) = towV M tk w.bits w.size φ a := fun a ha => by
    rw [ofNat_tow M hacc hN hE hB φ a, Nat.mod_eq_of_lt ha]
  have hkcD := hkc.den M φ
  have hofD : ∀ ρ, Denotes M.cval env φ ρ (.const tk.ofNat []) (M.cval tk.ofNat φ) :=
    hB.den M (by simp) φ
  have hofD' : ∀ ρ, Denotes M.cval env φ ρ (.const tk'.ofNat []) (M.cval tk'.ofNat φ) :=
    hB'.den M (by simp) φ
  rw [← hofN x hx, ← hofN y hy, ← hofN z hz]
  unfold wordStmtK3 at htT
  obtain ⟨v, hv1, hv2⟩ := thm_inst3 M hN hE hfT htT φ x y z
  let ρ3 : BVarIdx → V := push (litSet M φ z) (push (litSet M φ y) (push (litSet M φ x) (fun _ => empty)))
  have hfd := form_den3 M hacc hN (ρ := ρ3) (ex := .bvar 2) (ey := .bvar 1) (ez := .bvar 0)
    (vx := x) (vy := y) (vz := z) .bvar .bvar .bvar f (spec3_ok w op hf) hops
  have hlhs : Denotes M.cval env φ ρ3
      (.app (.app (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 2)))
        (.app (.const tk.ofNat []) (.bvar 1))) (.app (.const tk.ofNat []) (.bvar 0)))
      (app (app (app (M.cval kc φ) (app (M.cval tk.ofNat φ) (litSet M φ x)))
        (app (M.cval tk.ofNat φ) (litSet M φ y))) (app (M.cval tk.ofNat φ) (litSet M φ z))) :=
    .app (.app (.app (hkcD ρ3) (.app (hofD ρ3) .bvar)) (.app (hofD ρ3) .bvar)) (.app (hofD ρ3) .bvar)
  have he := (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 (.app (hofD' ρ3) hfd))
  have hval := spec3_val w op hf hx hy hz
  rw [hval] at hev
  have hn : f.val x y z = n := WordResult.word.inj (Option.some.inj hev) |>.2
  have hlt : n < w.size := WordOp.eval3_word_lt w op x y z hx hy hz w n (by rw [hval, hn])
  rw [he, hn, ofNat_tow M hacc hN hE hB' φ n, Nat.mod_eq_of_lt hlt]

end Accel

/-! ## Statement-word `.clz64` and `.divWideQ`/`.divWideR` (W2-H.2) -/

/-- `Bool`, `Bool.false`, `Bool.true` stored at `Sort 1` with no level parameters. -/
structure WordBoolBasis (env : KEnv) : Prop where
  bool : ∃ (cv : ConstantVal .anon) (caps : IndCaps .anon),
    env.find? wordBoolKey = some (.indInfo cv caps) ∧ cv.levelParams = [] ∧
    cv.type = .sort (.succ .zero)
  bFalse : ∃ (cv : ConstantVal .anon),
    env.find? boolFalseName = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧
    cv.type = .const wordBoolKey []
  bTrue : ∃ (cv : ConstantVal .anon),
    env.find? boolTrueName = some (.ctorInfo cv 0 0) ∧ cv.levelParams = [] ∧
    cv.type = .const wordBoolKey []

/-- `cond` at `Nat` (universe 1) stored with both branch theorems. -/
structure WordCondNatStored (env : KEnv) (kCond kCT kCF : KKey) : Prop where
  key : ∃ ci : ConstantInfo .anon, env.find? kCond = some ci ∧ ci.toConstantVal.levelParams.length = 1
  thmT : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 : BinderMeta),
    env.find? kCT = some (.thmInfo cv pf) ∧
    cv.type = .forallE natK (.forallE natK (eqK natK
      (wordCondNatK kCond (wordBoolLitK true) (.bvar 1) (.bvar 0)) (.bvar 1)) m2) m1
  thmF : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 : BinderMeta),
    env.find? kCF = some (.thmInfo cv pf) ∧
    cv.type = .forallE natK (.forallE natK (eqK natK
      (wordCondNatK kCond (wordBoolLitK false) (.bvar 1) (.bvar 0)) (.bvar 0)) m2) m1

/-- `Nat.log2 : Nat → Nat` stored with its recurrence equation theorem. -/
structure WordLog2Stored (env : KEnv) (kCond kLog2 kLogThm : KKey) : Prop where
  key : ∃ (ci : ConstantInfo .anon) (m : BinderMeta),
    env.find? kLog2 = some ci ∧ ci.toConstantVal.levelParams = [] ∧
    ci.toConstantVal.type = .forallE natK natK m
  bleKey : KeyStored env (primKey .ble)
  divKey : KeyStored env (primKey .div)
  thm : ∃ (cv : ConstantVal .anon) (pf : KExpr) (m : BinderMeta),
    env.find? kLogThm = some (.thmInfo cv pf) ∧
    cv.type = .forallE natK (eqK natK
      (.app (.const kLog2 []) (.bvar 0))
      (wordCondNatK kCond (wordNatBinK .ble (litE 2) (.bvar 0))
        (.app (.const natSuccName []) (.app (.const kLog2 []) (wordNatBinK .div (.bvar 0) (litE 2))))
        (litE 0))) m

/-- What the model fact reads of a `.clz64` statement-word entry. -/
def WordStmtClz (env : KEnv) (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Prop :=
  w = .w64 ∧ op = .clz64 ∧ tk' = tk ∧
  (∀ o ∈ [PrimOp.mod, .beq, .sub, .ble, .div], KeyStored env (primKey o)) ∧
  WordBoolBasis env ∧
  ∃ (kCond kLog2 kCT kCF kLogThm : KKey),
    WordCondNatStored env kCond kCT kCF ∧
    WordLog2Stored env kCond kLog2 kLogThm ∧
    ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 : BinderMeta),
      env.find? kThm = some (.thmInfo cv pf) ∧
      cv.type = clzWordStmtK kc kCond kLog2 tk tk' m1

/-- What the model fact reads of a proposition-headed `Sort 0` constant applied to 2 or 4 args. -/
def PfHeadOk (env : KEnv) (kP : KKey) (ls : List Level) (nArgs : Nat) : Prop :=
  ∃ (ciP : ConstantInfo .anon) (bs : List (KExpr × BinderMeta)),
    env.find? kP = some ciP ∧
    ls.length = ciP.toConstantVal.levelParams.length ∧
    ciP.toConstantVal.type = piTele bs (.sort .zero) ∧
    bs.length = nArgs ∧
    ∀ bm ∈ bs, bm.2.pw = .never

/-- `kc`'s 4th binder domain is a `Sort 0`-valued 2- or 4-arg spine with graph-regime binders. -/
def DivWideWordPfTy (env : KEnv) (kc : KKey) : Prop :=
  ∃ (ci : ConstantInfo .anon) (A1 A2 A3 C : KExpr) (m1 m2 m3 m4 : BinderMeta)
    (kP : KKey) (ls : List Level) (args : List KExpr),
    env.find? kc = some ci ∧
    ci.toConstantVal.type =
      .forallE A1 (.forallE A2 (.forallE A3
        (.forallE (Expr.mkAppN (.const kP ls) args) C m4) m3) m2) m1 ∧
    (args.length = 2 ∨ args.length = 4) ∧
    PfHeadOk env kP ls args.length

/-- What the model fact reads of a `.divWideQ`/`.divWideR` statement-word entry. -/
def WordStmtDivWide (env : KEnv) (kc kThm : KKey) (w : Width) (op : WordOp) (tk tk' : TowKeys) : Prop :=
  w = .w64 ∧ (op = .divWideQ ∨ op = .divWideR) ∧ tk' = tk ∧
  (∀ o ∈ [PrimOp.mod, .mul, .add, .div], KeyStored env (primKey o)) ∧
  DivWideWordPfTy env kc ∧
  ∃ (cv : ConstantVal .anon) (pf : KExpr) (m1 m2 m3 m4 : BinderMeta),
    env.find? kThm = some (.thmInfo cv pf) ∧
    cv.type = divWideWordStmtK kc w op tk tk' m1 m2 m3 m4

section ClzDivWide

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

private noncomputable def wBoolSet (M : Model V env) (φ : LevelParam → Nat) (b : Bool) : V :=
  M.cval (if b then boolTrueName else boolFalseName) φ

private theorem wordBool_den (M : Model V env) (hB : WordBoolBasis env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes M.cval env φ ρ (.const wordBoolKey []) (M.cval wordBoolKey φ) := by
  obtain ⟨cv, caps, hf, hl, -⟩ := hB.bool
  exact (den_const0 (ci := .indInfo cv caps) hf hl).mpr rfl

private theorem wordBoolLit_den (M : Model V env) (hB : WordBoolBasis env)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) (b : Bool) :
    Denotes M.cval env φ ρ (wordBoolLitK b) (wBoolSet M φ b) := by
  cases b with
  | true =>
    obtain ⟨cv, hf, hl, -⟩ := hB.bTrue
    exact (den_const0 hf hl).mpr rfl
  | false =>
    obtain ⟨cv, hf, hl, -⟩ := hB.bFalse
    exact (den_const0 hf hl).mpr rfl

private theorem wordBoolLit_mem (M : Model V env) (hB : WordBoolBasis env)
    (φ : LevelParam → Nat) (b : Bool) :
    wBoolSet M φ b ∈ˢ M.cval wordBoolKey φ := by
  cases b with
  | true =>
    obtain ⟨cv, hf, -, ht⟩ := hB.bTrue
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, ht] at hT
    rwa [Denotes_functional hT (wordBool_den M hB φ _)] at hm
  | false =>
    obtain ⟨cv, hf, -, ht⟩ := hB.bFalse
    obtain ⟨T, hT, hm⟩ := mem_key M hf φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, ht] at hT
    rwa [Denotes_functional hT (wordBool_den M hB φ _)] at hm

private theorem wordNatCmp_accel (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hB : WordBoolBasis env) {op : PrimOp} (hop : op = .beq ∨ op = .ble)
    (hk : KeyStored env (primKey op)) (φ : LevelParam → Nat) (a b : Nat) :
    app (app (M.cval (primKey op) φ) (litSet M φ a)) (litSet M φ b) =
      wBoolSet M φ (match op with | .beq => a == b | .ble => decide (a ≤ b) | _ => false) := by
  have hF := natFacts M hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  have har : op.arity ≠ 1 := by rcases hop with rfl | rfl <;> decide
  have hprim : Denotes M.cval env φ ρ0 (primApp op a b)
      (app (app (M.cval (primKey op) φ) (litSet M φ a)) (litSet M φ b)) := by
    simp only [primApp, har, ↓reduceIte]
    exact .app (.app (hk.den M φ ρ0) ((lit_den M hF ρ0 a _).mpr rfl))
      ((lit_den M hF ρ0 b _).mpr rfl)
  have hres := hacc op a b φ ρ0 _ (fun h => absurd h har) hprim
  rcases hop with rfl | rfl
  · simp only [PrimOp.eval2, primResultE] at hres
    cases h : (a == b) <;> rw [h] at hres
    · exact Denotes_functional hres (wordBoolLit_den M hB φ ρ0 false)
    · exact Denotes_functional hres (wordBoolLit_den M hB φ ρ0 true)
  · simp only [PrimOp.eval2, primResultE] at hres
    cases h : decide (a ≤ b) <;> rw [h] at hres
    · exact Denotes_functional hres (wordBoolLit_den M hB φ ρ0 false)
    · exact Denotes_functional hres (wordBoolLit_den M hB φ ρ0 true)

private theorem wordNatArith_accel (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    {op : PrimOp} (ha : NForm.arith op = true) (hk : KeyStored env (primKey op))
    (φ : LevelParam → Nat) (a b : Nat) :
    app (app (M.cval (primKey op) φ) (litSet M φ a)) (litSet M φ b) =
      litSet M φ (NForm.natOp op a b) := by
  have hF := natFacts M hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  have hfd := form_den M hacc hN (ρ := ρ0) (ex := litE a) (ey := litE b) (vx := a) (vy := b)
    ((lit_den M hF ρ0 a _).mpr rfl) ((lit_den M hF ρ0 b _).mpr rfl) (.op op .x .y)
    (by simp [NForm.ok, ha]) (fun o ho => by simp [NForm.ops] at ho; subst ho; exact hk)
  exact Denotes_functional (.app (.app (hk.den M φ ρ0) ((lit_den M hF ρ0 a _).mpr rfl))
    ((lit_den M hF ρ0 b _).mpr rfl)) hfd

private theorem wordCondNat_accel (M : Model V env) (hN : NatBasis env) (hB : WordBoolBasis env)
    (hE : EqBasis env) {kCond kCT kCF : KKey} (hC : WordCondNatStored env kCond kCT kCF)
    {ciC : ConstantInfo .anon} (hfC : env.find? kCond = some ciC)
    (φ : LevelParam → Nat) (b : Bool) {x y : V}
    (hx : x ∈ˢ M.cval natName φ) (hy : y ∈ˢ M.cval natName φ) :
    [M.cval natName φ, wBoolSet M φ b, x, y].foldl app
      (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero])) =
      if b then x else y := by
  have hF := natFacts M hN φ
  obtain ⟨ciC', hfC', hlC⟩ := hC.key
  rw [hfC] at hfC'; cases hfC'
  have hK : ∀ ρ, Denotes M.cval env φ ρ (.const kCond [.succ .zero])
      (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero])) := fun ρ =>
    Denotes.const hfC (by simp [hlC])
  let ρ2 : BVarIdx → V := push y (push x (fun _ => empty))
  cases b with
  | true =>
    obtain ⟨cv, pf, m1, m2, hfT, htT⟩ := hC.thmT
    obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, htT] at hTT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT ((hF.natD _ _).mpr rfl) hm hx
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 hy
    obtain ⟨v, hv1, hv2⟩ := eq_of_inhabited M hE hB2 hm2
    have hlhs : Denotes M.cval env φ ρ2
        (wordCondNatK kCond (wordBoolLitK true) (.bvar 1) (.bvar 0))
        ([M.cval natName φ, wBoolSet M φ true, x, y].foldl app
          (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero]))) := by
      simp only [wordCondNatK, Expr.mkAppN, List.foldl_cons, List.foldl_nil]
      exact .app (.app (.app (.app (hK ρ2) ((hF.natD _ _).mpr rfl)) (wordBoolLit_den M hB φ ρ2 true))
        (.bvar (i := 1))) (.bvar (i := 0))
    simpa [ρ2, push] using (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 (.bvar (i := 1)))
  | false =>
    obtain ⟨cv, pf, m1, m2, hfF, htF⟩ := hC.thmF
    obtain ⟨TT, hTT, hm⟩ := mem_key M hfF φ (fun _ => empty)
    simp only [ConstantInfo.toConstantVal, htF] at hTT
    obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT ((hF.natD _ _).mpr rfl) hm hx
    obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 hy
    obtain ⟨v, hv1, hv2⟩ := eq_of_inhabited M hE hB2 hm2
    have hlhs : Denotes M.cval env φ ρ2
        (wordCondNatK kCond (wordBoolLitK false) (.bvar 1) (.bvar 0))
        ([M.cval natName φ, wBoolSet M φ false, x, y].foldl app
          (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero]))) := by
      simp only [wordCondNatK, Expr.mkAppN, List.foldl_cons, List.foldl_nil]
      exact .app (.app (.app (.app (hK ρ2) ((hF.natD _ _).mpr rfl)) (wordBoolLit_den M hB φ ρ2 false))
        (.bvar (i := 1))) (.bvar (i := 0))
    simpa [ρ2, push] using (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 (.bvar (i := 0)))

private theorem wordLog2_accel_of_eqn (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hB : WordBoolBasis env) (hE : EqBasis env) {kCond kLog2 kCT kCF kLogThm : KKey}
    (hC : WordCondNatStored env kCond kCT kCF) (hLog : WordLog2Stored env kCond kLog2 kLogThm)
    (φ : LevelParam → Nat) :
    ∀ n : Nat, app (M.cval kLog2 φ) (litSet M φ n) = litSet M φ (Nat.log2 n) := by
  have hF := natFacts M hN φ
  obtain ⟨ciL, -, hfL, hlL, -⟩ := hLog.key
  obtain ⟨ciC, hfC, hlC⟩ := hC.key
  obtain ⟨cvT, pfT, mT, hfT, htT⟩ := hLog.thm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let ρ1 : BVarIdx → V := push (litSet M φ n) (fun _ => empty)
    obtain ⟨v, hv1, hv2⟩ := thm_inst1 M hN hE hfT (by simpa [eqK] using htT) φ n
    have hlhs : Denotes M.cval env φ ρ1 (.app (.const kLog2 []) (.bvar 0))
        (app (M.cval kLog2 φ) (litSet M φ n)) :=
      .app ((den_const0 hfL hlL).mpr rfl) .bvar
    have hbleD : Denotes M.cval env φ ρ1 (wordNatBinK .ble (litE 2) (.bvar 0))
        (wBoolSet M φ (decide (2 ≤ n))) := by
      rw [← wordNatCmp_accel M hacc hN hB (.inr rfl) hLog.bleKey φ 2 n]
      exact .app (.app (hLog.bleKey.den M φ ρ1) ((lit_den M hF ρ1 2 _).mpr rfl)) .bvar
    have hdivD : Denotes M.cval env φ ρ1 (wordNatBinK .div (.bvar 0) (litE 2))
        (litSet M φ (n / 2)) := by
      have ha := wordNatArith_accel M hacc hN (op := .div) rfl hLog.divKey φ n 2
      simp only [NForm.natOp] at ha
      rw [← ha]
      exact .app (.app (hLog.divKey.den M φ ρ1) .bvar) ((lit_den M hF ρ1 2 _).mpr rfl)
    let branchT : V := app (M.cval natSuccName φ) (app (M.cval kLog2 φ) (litSet M φ (n / 2)))
    have hbrTD : Denotes M.cval env φ ρ1
        (.app (.const natSuccName []) (.app (.const kLog2 []) (wordNatBinK .div (.bvar 0) (litE 2))))
        branchT :=
      .app ((hF.succD _ _).mpr rfl) (.app ((den_const0 hfL hlL).mpr rfl) hdivD)
    have hK : Denotes M.cval env φ ρ1 (.const kCond [.succ .zero])
        (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero])) :=
      Denotes.const hfC (by simp [hlC])
    have hrhs : Denotes M.cval env φ ρ1
        (wordCondNatK kCond (wordNatBinK .ble (litE 2) (.bvar 0))
          (.app (.const natSuccName []) (.app (.const kLog2 []) (wordNatBinK .div (.bvar 0) (litE 2))))
          (litE 0))
        ([M.cval natName φ, wBoolSet M φ (decide (2 ≤ n)), branchT, litSet M φ 0].foldl app
          (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero]))) := by
      simp only [wordCondNatK, Expr.mkAppN, List.foldl_cons, List.foldl_nil]
      exact .app (.app (.app (.app hK ((hF.natD _ _).mpr rfl)) hbleD) hbrTD)
        ((lit_den M hF ρ1 0 _).mpr rfl)
    have heq := (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 hrhs)
    have hbrT_mem : branchT ∈ˢ M.cval natName φ := by
      obtain ⟨ciL', mL, hfL', -, htL'⟩ := hLog.key
      obtain ⟨TL, hTL, hmL⟩ := mem_key M hfL' φ (fun _ => empty)
      rw [htL'] at hTL
      obtain ⟨BL, hBL, hlogm⟩ := app_mem_den_pi hTL ((hF.natD _ _).mpr rfl) hmL (lit_mem M hF (n / 2))
      have hlogn : app (M.cval kLog2 φ) (litSet M φ (n / 2)) ∈ˢ M.cval natName φ := by
        rwa [(hF.natD _ _).mp hBL] at hlogm
      exact hF.succMem _ hlogn
    rw [heq, wordCondNat_accel M hN hB hE hC hfC φ (decide (2 ≤ n)) hbrT_mem (lit_mem M hF 0)]
    have hlog := Nat.log2_def n
    by_cases h2 : 2 ≤ n
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
      simp only [h2, decide_true, ↓reduceIte, branchT, ih (n / 2) hlt]
      rw [hlog, ite_eq_left h2]
      rfl
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hlog, ite_eq_right h2]

/-- **Model acceleration for a `.clz64` statement-word entry.** -/
theorem wordAccelClz_of_eqns (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hE : EqBasis env) {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (hW : ∃ kB kR kS, BridgeStored env tk w.bits w.size kB kR kS)
    (hkc : KeyStored env kc) (hst : WordStmtClz env kc kThm w op tk tk')
    (φ : LevelParam → Nat) {x : Nat} (hx : x < w.size) {n : Nat}
    (hev : op.eval w x 0 = .word w n) :
    app (M.cval kc φ) (towV M tk w.bits w.size φ x) = towV M tk' w.bits w.size φ n := by
  obtain ⟨rfl, rfl, rfl, hops, hB, kCond, kLog2, kCT, kCF, kLogThm, hC, hLog, cv, pf, m1, hfT, htT⟩ := hst
  have hF := natFacts M hN φ
  obtain ⟨kB, kR, kS, hBr⟩ := hW
  obtain ⟨ciC, hfC, hlC⟩ := hC.key
  obtain ⟨ciL, -, hfL, hlL, -⟩ := hLog.key
  have hofD : ∀ ρ, Denotes M.cval env φ ρ (.const tk'.ofNat []) (M.cval tk'.ofNat φ) :=
    hBr.den M (by simp) φ
  have hofX : app (M.cval tk'.ofNat φ) (litSet M φ x) = towV M tk' Width.w64.bits Width.w64.size φ x := by
    rw [ofNat_tow M hacc hN hE hBr φ x, Nat.mod_eq_of_lt hx]
  rw [← hofX]
  unfold clzWordStmtK at htT
  obtain ⟨v, hv1, hv2⟩ := thm_inst1 M hN hE hfT (by simpa [eqK] using htT) φ x
  let ρ1 : BVarIdx → V := push (litSet M φ x) (fun _ => empty)
  have hlhs : Denotes M.cval env φ ρ1 (.app (.const kc []) (.app (.const tk'.ofNat []) (.bvar 0)))
      (app (M.cval kc φ) (app (M.cval tk'.ofNat φ) (litSet M φ x))) :=
    .app (hkc.den M φ ρ1) (.app (hofD ρ1) .bvar)
  have hxm : Denotes M.cval env φ ρ1 (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))) (litSet M φ x) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ1) (i := 0) (a := x) .bvar
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hx] using h
  have hbeqK : KeyStored env (primKey .beq) := hops .beq (by simp)
  have hsubK : KeyStored env (primKey .sub) := hops .sub (by simp)
  have hisZero : Denotes M.cval env φ ρ1
      (wordNatBinK .beq (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))) (litE 0))
      (wBoolSet M φ (x == 0)) := by
    rw [← wordNatCmp_accel M hacc hN hB (.inl rfl) hbeqK φ x 0]
    exact .app (.app (hbeqK.den M φ ρ1) hxm) ((lit_den M hF ρ1 0 _).mpr rfl)
  have hlogD : Denotes M.cval env φ ρ1
      (.app (.const kLog2 []) (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))))
      (litSet M φ (Nat.log2 x)) := by
    rw [← wordLog2_accel_of_eqn M hacc hN hB hE hC hLog φ x]
    exact .app ((den_const0 hfL hlL).mpr rfl) hxm
  have hsubD : Denotes M.cval env φ ρ1
      (wordNatBinK .sub (litE 63) (.app (.const kLog2 []) (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size)))))
      (litSet M φ (63 - Nat.log2 x)) := by
    have ha := wordNatArith_accel M hacc hN (op := .sub) rfl hsubK φ 63 (Nat.log2 x)
    simp only [NForm.natOp] at ha
    rw [← ha]
    exact .app (.app (hsubK.den M φ ρ1) ((lit_den M hF ρ1 63 _).mpr rfl)) hlogD
  have hK : Denotes M.cval env φ ρ1 (.const kCond [.succ .zero])
      (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero])) :=
    Denotes.const hfC (by simp [hlC])
  have hrhs : Denotes M.cval env φ ρ1
      (.app (.const tk'.ofNat []) (wordCondNatK kCond
        (wordNatBinK .beq (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))) (litE 0))
        (litE 64)
        (wordNatBinK .sub (litE 63) (.app (.const kLog2 []) (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size)))))))
      (app (M.cval tk'.ofNat φ)
        ([M.cval natName φ, wBoolSet M φ (x == 0), litSet M φ 64, litSet M φ (63 - Nat.log2 x)].foldl app
          (M.cval kCond (Level.substFn φ ciC.toConstantVal.levelParams [.succ .zero])))) := by
    refine .app (hofD ρ1) ?_
    simp only [wordCondNatK, Expr.mkAppN, List.foldl_cons, List.foldl_nil]
    exact .app (.app (.app (.app hK ((hF.natD _ _).mpr rfl)) hisZero)
      ((lit_den M hF ρ1 64 _).mpr rfl)) hsubD
  have heq := (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 hrhs)
  rw [heq, wordCondNat_accel M hN hB hE hC hfC φ (x == 0) (lit_mem M hF 64) (lit_mem M hF (63 - Nat.log2 x))]
  have hn : (if x == 0 then 64 else 63 - Nat.log2 x) = n := by
    simpa [WordOp.eval] using hev
  have hlt : n < Width.w64.size := by
    have := WordOp.eval_word_lt .w64 .clz64 x 0 (.inr hx) (Width.size_pos .w64) .w64 n hev
    exact this
  rw [show (if (x == 0) = true then litSet M φ 64 else litSet M φ (63 - Nat.log2 x)) = litSet M φ n by
    cases hb : (x == 0) <;> simp [hb] at hn ⊢ <;> rw [hn]]
  rw [ofNat_tow M hacc hN hE hBr φ n, Nat.mod_eq_of_lt hlt]

/-- **Model acceleration for a `.divWideQ`/`.divWideR` statement-word entry.** -/
theorem wordAccelDivWide_of_eqns (M : Model V env) (hacc : NatAccel M) (hN : NatBasis env)
    (hE : EqBasis env) {kc kThm : KKey} {w : Width} {op : WordOp} {tk tk' : TowKeys}
    (hW : ∃ kB kR kS, BridgeStored env tk w.bits w.size kB kR kS)
    (hkc : KeyStored env kc) (hst : WordStmtDivWide env kc kThm w op tk tk')
    (φ : LevelParam → Nat) {hi lo d : Nat}
    (hhi : hi < w.size) (hlo : lo < w.size) (hd : d < w.size) {n : Nat}
    (hev : op.eval3 w hi lo d = some (.word w n)) :
    [towV M tk' w.bits w.size φ hi, towV M tk' w.bits w.size φ lo,
      towV M tk' w.bits w.size φ d, pt].foldl app (M.cval kc φ) =
      towV M tk' w.bits w.size φ n := by
  obtain ⟨rfl, hop, rfl, hops, -, cv, pf, m1, m2, m3, m4, hfT, htT⟩ := hst
  have hlt : hi < d := by
    rcases hop with rfl | rfl <;> simp only [WordOp.eval3] at hev <;> split at hev <;>
      first | assumption | cases hev
  have hF := natFacts M hN φ
  obtain ⟨kB, kR, kS, hBr⟩ := hW
  have hofD : ∀ ρ, Denotes M.cval env φ ρ (.const tk'.ofNat []) (M.cval tk'.ofNat φ) :=
    hBr.den M (by simp) φ
  have hofN : ∀ a, a < Width.w64.size →
      app (M.cval tk'.ofNat φ) (litSet M φ a) = towV M tk' Width.w64.bits Width.w64.size φ a := fun a ha => by
    rw [ofNat_tow M hacc hN hE hBr φ a, Nat.mod_eq_of_lt ha]
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨TT, hTT, hm⟩ := mem_key M hfT φ ρ0
  simp only [ConstantInfo.toConstantVal, htT, divWideWordStmtK] at hTT
  obtain ⟨B1, hB1, hm1⟩ := app_mem_den_pi hTT ((hF.natD _ _).mpr rfl) hm (lit_mem M hF hi)
  obtain ⟨B2, hB2, hm2⟩ := app_mem_den_pi hB1 ((hF.natD _ _).mpr rfl) hm1 (lit_mem M hF lo)
  obtain ⟨B3, hB3, hm3⟩ := app_mem_den_pi hB2 ((hF.natD _ _).mpr rfl) hm2 (lit_mem M hF d)
  let ρ3 : BVarIdx → V := push (litSet M φ d) (push (litSet M φ lo) (push (litSet M φ hi) ρ0))
  have hhiM0 : Denotes M.cval env φ ρ3 (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))) (litSet M φ hi) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ3) (i := 2) (a := hi) (.bvar (i := 2))
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hhi] using h
  have hdM0 : Denotes M.cval env φ ρ3 (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))) (litSet M φ d) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ3) (i := 0) (a := d) (.bvar (i := 0))
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hd] using h
  have hboundD : Denotes M.cval env φ ρ3
      (leApp tk'.le (.app (.const natSuccName []) (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))))
        (wordNatBinK .mod (.bvar 0) (litE (Width.w64.size))))
      (app (app (M.cval tk'.le φ) (litSet M φ (hi + 1))) (litSet M φ d)) :=
    .app (.app (den_le_const M hBr.le ρ3) (.app ((hF.succD _ _).mpr rfl) hhiM0)) hdM0
  have hpt : (pt : V) ∈ˢ app (app (M.cval tk'.le φ) (litSet M φ (hi + 1))) (litSet M φ d) :=
    pt_mem_natLe M hN hBr.le φ hlt
  obtain ⟨B4, hB4, hm4⟩ := app_mem_den_pi hB3 hboundD hm3 hpt
  obtain ⟨v, hv1, hv2⟩ := eq_of_inhabited M hE hB4 hm4
  let ρ4 : BVarIdx → V := push (pt : V) ρ3
  have hlhs : Denotes M.cval env φ ρ4
      (Expr.mkAppN (.const kc [])
        [.app (.const tk'.ofNat []) (.bvar 3),
         .app (.const tk'.ofNat []) (.bvar 2),
         .app (.const tk'.ofNat []) (.bvar 1),
         .bvar 0])
      ([towV M tk' Width.w64.bits Width.w64.size φ hi, towV M tk' Width.w64.bits Width.w64.size φ lo,
        towV M tk' Width.w64.bits Width.w64.size φ d, pt].foldl app (M.cval kc φ)) := by
    simp only [Expr.mkAppN, List.foldl_cons, List.foldl_nil]
    rw [← hofN hi hhi, ← hofN lo hlo, ← hofN d hd]
    exact .app (.app (.app (.app (hkc.den M φ ρ4) (.app (hofD ρ4) (.bvar (i := 3))))
      (.app (hofD ρ4) (.bvar (i := 2)))) (.app (hofD ρ4) (.bvar (i := 1)))) (.bvar (i := 0))
  have hhiM : Denotes M.cval env φ ρ4 (wordNatBinK .mod (.bvar 3) (litE (Width.w64.size))) (litSet M φ hi) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ4) (i := 3) (a := hi) (.bvar (i := 3))
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hhi] using h
  have hloM : Denotes M.cval env φ ρ4 (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))) (litSet M φ lo) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ4) (i := 2) (a := lo) (.bvar (i := 2))
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hlo] using h
  have hdM : Denotes M.cval env φ ρ4 (wordNatBinK .mod (.bvar 1) (litE (Width.w64.size))) (litSet M φ d) := by
    have h := den_modK M hacc hN hBr (φ := φ) (ρ := ρ4) (i := 1) (a := d) (.bvar (i := 1))
    simpa [wordNatBinK, modK, Nat.mod_eq_of_lt hd] using h
  have hmulK : KeyStored env (primKey .mul) := hops .mul (by simp)
  have haddK : KeyStored env (primKey .add) := hops .add (by simp)
  have hdivK : KeyStored env (primKey .div) := hops .div (by simp)
  have hmodK : KeyStored env (primKey .mod) := hops .mod (by simp)
  have hmulD : Denotes M.cval env φ ρ4
      (wordNatBinK .mul (wordNatBinK .mod (.bvar 3) (litE (Width.w64.size))) (litE (Width.w64.size)))
      (litSet M φ (hi * Width.w64.size)) := by
    have ha := wordNatArith_accel M hacc hN (op := .mul) rfl hmulK φ hi (Width.w64.size)
    simp only [NForm.natOp] at ha
    rw [← ha]
    exact .app (.app (hmulK.den M φ ρ4) hhiM) ((lit_den M hF ρ4 (Width.w64.size) _).mpr rfl)
  have hnumD : Denotes M.cval env φ ρ4
      (wordNatBinK .add
        (wordNatBinK .mul (wordNatBinK .mod (.bvar 3) (litE (Width.w64.size))) (litE (Width.w64.size)))
        (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))))
      (litSet M φ (hi * Width.w64.size + lo)) := by
    have ha := wordNatArith_accel M hacc hN (op := .add) rfl haddK φ (hi * Width.w64.size) lo
    simp only [NForm.natOp] at ha
    rw [← ha]
    exact .app (.app (haddK.den M φ ρ4) hmulD) hloM
  have hltN : n < Width.w64.size := WordOp.eval3_word_lt .w64 op hi lo d hhi hlo hd .w64 n hev
  rcases hop with rfl | rfl
  · have hn : (hi * Width.w64.size + lo) / d = n := by
      simp only [WordOp.eval3, hlt, ↓reduceIte, Option.some.injEq, WordResult.word.injEq] at hev
      exact hev.2
    have hrhs : Denotes M.cval env φ ρ4
        (.app (.const tk'.ofNat []) (wordNatBinK .div
          (wordNatBinK .add
            (wordNatBinK .mul (wordNatBinK .mod (.bvar 3) (litE (Width.w64.size))) (litE (Width.w64.size)))
            (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))))
          (wordNatBinK .mod (.bvar 1) (litE (Width.w64.size)))))
        (app (M.cval tk'.ofNat φ) (litSet M φ n)) := by
      refine .app (hofD ρ4) ?_
      have ha := wordNatArith_accel M hacc hN (op := .div) rfl hdivK φ (hi * Width.w64.size + lo) d
      simp only [NForm.natOp] at ha
      rw [← hn, ← ha]
      exact .app (.app (hdivK.den M φ ρ4) hnumD) hdM
    have heq := (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 hrhs)
    rw [heq, ofNat_tow M hacc hN hE hBr φ n, Nat.mod_eq_of_lt hltN]
  · have hn : (hi * Width.w64.size + lo) % d = n := by
      simp only [WordOp.eval3, hlt, ↓reduceIte, Option.some.injEq, WordResult.word.injEq] at hev
      exact hev.2
    have hrhs : Denotes M.cval env φ ρ4
        (.app (.const tk'.ofNat []) (wordNatBinK .mod
          (wordNatBinK .add
            (wordNatBinK .mul (wordNatBinK .mod (.bvar 3) (litE (Width.w64.size))) (litE (Width.w64.size)))
            (wordNatBinK .mod (.bvar 2) (litE (Width.w64.size))))
          (wordNatBinK .mod (.bvar 1) (litE (Width.w64.size)))))
        (app (M.cval tk'.ofNat φ) (litSet M φ n)) := by
      refine .app (hofD ρ4) ?_
      have ha := wordNatArith_accel M hacc hN (op := .mod) rfl hmodK φ (hi * Width.w64.size + lo) d
      simp only [NForm.natOp] at ha
      rw [← hn, ← ha]
      exact .app (.app (hmodK.den M φ ρ4) hnumD) hdM
    have heq := (Denotes_functional hv1 hlhs).symm.trans (Denotes_functional hv2 hrhs)
    rw [heq, ofNat_tow M hacc hN hE hBr φ n, Nat.mod_eq_of_lt hltN]

end ClzDivWide

end IxCC.Grounding
