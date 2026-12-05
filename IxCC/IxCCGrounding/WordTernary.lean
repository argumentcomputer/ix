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

/-- A `Nat` formula over three variables. -/
inductive NForm3 where
  | x | y | z
  | lit (n : Nat)
  | op (o : PrimOp) (a b : NForm3)
  deriving Inhabited

namespace NForm3

/-- The formula as a kernel term, `ex`, `ey`, `ez` for the variables. -/
def toK (ex ey ez : KExpr) : NForm3 → KExpr
  | .x => ex | .y => ey | .z => ez | .lit n => litE n
  | .op o a b => .app (.app (.const (primKey o) []) (a.toK ex ey ez)) (b.toK ex ey ez)

def val (vx vy vz : Nat) : NForm3 → Nat
  | .x => vx | .y => vy | .z => vz | .lit n => n
  | .op o a b => NForm.natOp o (a.val vx vy vz) (b.val vx vy vz)

/-- Every operation arithmetic. -/
def ok : NForm3 → Bool
  | .op o a b => NForm.arith o && a.ok && b.ok
  | _ => true

/-- The operations a formula uses. -/
def ops : NForm3 → List PrimOp
  | .op o a b => o :: (a.ops ++ b.ops)
  | _ => []

end NForm3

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

/-- `Src.Table.statementWordEqnType`'s right-hand side for a carry component as a formula (`x`,
`y`, `z` the theorem's three variables, the carry last); every other operation has none. -/
def spec3 (w : Width) : WordOp → Option NForm3
  | o =>
    let S := NForm3.lit w.size
    let xm := NForm3.op .mod .x S
    let ym := NForm3.op .mod .y S
    let cm := NForm3.op .mod .z S
    let cin := NForm3.op .sub (.lit 1) (.op .sub (.lit 1) cm)
    let sum := NForm3.op .add (.op .add xm ym) cin
    let dif := NForm3.op .sub (.op .add S xm) (.op .add ym cin)
    match o with
    | .addCarryLo => some (.op .mod sum S)
    | .addCarryOut => some (.op .div sum S)
    | .subBorrowLo => some (.op .mod dif S)
    | .subBorrowOut => some (.op .sub (.lit 1) (.op .div dif S))
    | _ => none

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

/-- **A carry component's statement over keys**: `∀ x y z : Nat, kc (ofNat x) (ofNat y) (ofNat z) =
ofNat' (F x y z)`, binder data as stored. -/
def wordStmtK3 (kc : KKey) (tk tk' : TowKeys) (f : NForm3) (m1 m2 m3 : BinderMeta) : KExpr :=
  .forallE natK (.forallE natK (.forallE natK (eqK (.const tk'.ty [])
    (.app (.app (.app (.const kc []) (.app (.const tk.ofNat []) (.bvar 2)))
      (.app (.const tk.ofNat []) (.bvar 1))) (.app (.const tk.ofNat []) (.bvar 0)))
    (.app (.const tk'.ofNat []) (f.toK (.bvar 2) (.bvar 1) (.bvar 0)))) m3) m2) m1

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

end IxCC.Grounding
