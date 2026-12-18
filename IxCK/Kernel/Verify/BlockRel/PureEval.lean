module

public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Checker.Silent
import IxCK.Kernel.Verify.CheckerF

@[expose] public section

/-!
# Kernel-reducible `HashMap`-free / `FEnv`-free twin of `checkBlock`

`checkBlock` (`Inductives/BlockTail.lean`) calls `Std.HashMap`-backed DAG memoizers
(`mentionsAnyConstMemo`, `nestOccMemo`, `replaceFVarsMemo`, `replaceAppsMemo`,
`targetAbsMemo`, `Expr.depth`) and `FEnv` (`mkFEnv`, which indexes via `Std.HashMap`).
Because `Std.HashMap` hashes with `UInt64`/`USize` (opaque to Lean's kernel),
`decide +kernel` cannot reduce `checkBlock` directly.

This module defines `checkBlockPure` over `SilentM md`: the exact same algorithm
with every `*Memo` helper replaced by its proved non-memoized twin and every
`FEnv` replaced by plain `Env` (`Env.find?`, `Expr.constsResolve`, `consBlockRecsBare`),
and proves `checkBlockPure_eq : checkBlockPure ops env block p₀ = checkBlock ops env block p₀`.
-/

namespace Ix.Kernel

namespace PureEval

private theorem mkFEnv_env (env : Env md) : (mkFEnv env).env = env := rfl

private theorem silent_ite_bind {α β : Type} {c : Prop} [Decidable c]
    {a b : SilentM md α} {f : α → SilentM md β} :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

private theorem silent_seqRight_bind {α β γ : Type}
    {x : SilentM md α} {y : SilentM md β} {f : β → SilentM md γ} :
    ((x *> y) >>= f) = (x *> (y >>= f)) := by
  cases x with
  | error u => cases u; rfl
  | ok _ => rfl

private theorem silent_bind_congr {α β : Type}
    {x₁ x₂ : SilentM md α} {f₁ f₂ : α → SilentM md β}
    (hx : x₁ = x₂) (hf : ∀ a, f₁ a = f₂ a) : (x₁ >>= f₁) = (x₂ >>= f₂) := by
  subst hx; cases x₁ with
  | error u => cases u; rfl
  | ok a => exact hf a

private theorem silent_throw_congr {α : Type} (e₁ e₂ : CheckError md) :
    (throw e₁ : SilentM md α) = throw e₂ := rfl

private theorem silent_throw_bind_congr {α β : Type} (e₁ e₂ : CheckError md)
    (f₁ f₂ : α → SilentM md β) :
    ((throw e₁ : SilentM md α) >>= f₁) = ((throw e₂ : SilentM md α) >>= f₂) := rfl

private theorem silent_throw_seqRight_congr {α β : Type} (e₁ e₂ : CheckError md)
    (y₁ y₂ : SilentM md β) :
    ((throw e₁ : SilentM md α) *> y₁) = ((throw e₂ : SilentM md α) *> y₂) := rfl

private theorem silent_seqRight_congr {α β : Type}
    {x₁ x₂ : SilentM md α} {y₁ y₂ : SilentM md β}
    (hx : x₁ = x₂) (hy : y₁ = y₂) : (x₁ *> y₁) = (x₂ *> y₂) := by
  subst hx hy; rfl

private theorem silent_unwrapOr_congr {α : Type} {o₁ o₂ : Option α}
    {e₁ e₂ : CheckError md} (h : o₁ = o₂) :
    (unwrapOr o₁ e₁ : SilentM md α) = unwrapOr o₂ e₂ := by
  subst h; cases o₁ <;> rfl

private theorem silent_ite_congr {α : Type} {c : Prop} [Decidable c]
    {a₁ a₂ b₁ b₂ : SilentM md α} (ha : c → a₁ = a₂) (hb : ¬c → b₁ = b₂) :
    (if c then a₁ else b₁) = (if c then a₂ else b₂) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

private theorem silent_ite_congr2 {α : Type} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    (hc : c₁ ↔ c₂) {a₁ a₂ b₁ b₂ : SilentM md α} (ha : c₁ → a₁ = a₂) (hb : ¬c₁ → b₁ = b₂) :
    (if c₁ then a₁ else b₁) = (if c₂ then a₂ else b₂) := by
  by_cases h : c₁
  · have h2 : c₂ := hc.mp h
    simp only [h, h2, ↓reduceIte]; exact ha h
  · have h2 : ¬c₂ := fun h' => h (hc.mpr h')
    simp only [h, h2, ↓reduceIte]; exact hb h

private theorem silent_dite_congr {α : Type} {c : Prop} [Decidable c]
    {a₁ a₂ : c → SilentM md α} {b₁ b₂ : ¬c → SilentM md α}
    (ha : ∀ h, a₁ h = a₂ h) (hb : ∀ h, b₁ h = b₂ h) :
    (if h : c then a₁ h else b₁ h) = (if h : c then a₂ h else b₂ h) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ha h
  · simp only [h, ↓reduceDIte]; exact hb h

private theorem list_mapM_congr {α β : Type} {f₁ f₂ : α → SilentM md β}
    (hf : ∀ a, f₁ a = f₂ a) : ∀ l : List α, l.mapM f₁ = l.mapM f₂
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons]
    exact silent_bind_congr (hf a) fun _ => silent_bind_congr (list_mapM_congr hf l) fun _ => rfl

private theorem forIn_list_congr {α β : Type} {f₁ f₂ : α → β → SilentM md (ForInStep β)}
    (hf : ∀ a b, f₁ a b = f₂ a b) :
    ∀ (l : List α) (b : β), forIn l b f₁ = forIn l b f₂
  | [], _ => by simp only [List.forIn_nil]
  | a :: l, b => by
    simp only [List.forIn_cons]
    refine silent_bind_congr (hf a b) fun s => ?_
    cases s with
    | done _ => rfl
    | yield b' => exact forIn_list_congr hf l b'

local macro "pstep" : tactic => `(tactic| first
  | with_reducible rfl
  | with_reducible exact silent_throw_congr _ _
  | with_reducible exact silent_throw_bind_congr _ _ _ _
  | with_reducible exact silent_throw_seqRight_congr _ _ _ _
  | with_reducible exact silent_unwrapOr_congr rfl
  | with_reducible (refine silent_ite_congr (fun _ => ?_) (fun _ => ?_))
  | with_reducible (refine silent_dite_congr (fun _ => ?_) (fun _ => ?_))
  | with_reducible (refine silent_bind_congr ?_ (fun _ => ?_))
  | with_reducible (refine silent_seqRight_congr ?_ ?_)
  | with_reducible dsimp only)

/-! ## Pure `Expr.depth` -/

def depthPure : Expr md → Nat
  | .bvar _ | .fvar .. | .sort _ | .const .. | .lit _ => 1
  | .app f a | .lam f a _ | .forallE f a _ => max (depthPure f) (depthPure a) + 1
  | .letE ty v b _ => max (max (depthPure ty) (depthPure v)) (depthPure b) + 1
  | .proj _ _ x => depthPure x + 1

private def DepthMemoInv (memo : Std.HashMap (Expr md) Nat) : Prop :=
  ∀ (k : Expr md) (r : Nat), memo[k]? = some r → r = depthPure k

private theorem DepthMemoInv.insert {memo : Std.HashMap (Expr md) Nat}
    (hm : DepthMemoInv memo) {e : Expr md} {r : Nat} (heq : r = depthPure e) :
    DepthMemoInv (memo.insert e r) := by
  intro k r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm k r' hk

private theorem depthGo_spec :
    ∀ (e : Expr md) (memo : Std.HashMap (Expr md) Nat), DepthMemoInv memo →
      (e.depthGo memo).1 = depthPure e ∧ DepthMemoInv (e.depthGo memo).2
  | .bvar _, _, hm => ⟨rfl, hm⟩
  | .fvar _ _, _, hm => ⟨rfl, hm⟩
  | .sort _, _, hm => ⟨rfl, hm⟩
  | .const _ _, _, hm => ⟨rfl, hm⟩
  | .lit _, _, hm => ⟨rfl, hm⟩
  | .app f a, memo, hm => by
    rw [Expr.depthGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · have ⟨h1, hm1⟩ := depthGo_spec f memo hm
      have ⟨h2, hm2⟩ := depthGo_spec a (f.depthGo memo).2 hm1
      have heq : max (f.depthGo memo).1 (a.depthGo (f.depthGo memo).2).1 + 1 =
          depthPure (Expr.app f a) := by
        simp [depthPure, h1, h2]
      exact ⟨heq, hm2.insert heq⟩
  | .lam ty b m, memo, hm => by
    rw [Expr.depthGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · have ⟨h1, hm1⟩ := depthGo_spec ty memo hm
      have ⟨h2, hm2⟩ := depthGo_spec b (ty.depthGo memo).2 hm1
      have heq : max (ty.depthGo memo).1 (b.depthGo (ty.depthGo memo).2).1 + 1 =
          depthPure (Expr.lam ty b m) := by
        simp [depthPure, h1, h2]
      exact ⟨heq, hm2.insert heq⟩
  | .forallE ty b m, memo, hm => by
    rw [Expr.depthGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · have ⟨h1, hm1⟩ := depthGo_spec ty memo hm
      have ⟨h2, hm2⟩ := depthGo_spec b (ty.depthGo memo).2 hm1
      have heq : max (ty.depthGo memo).1 (b.depthGo (ty.depthGo memo).2).1 + 1 =
          depthPure (Expr.forallE ty b m) := by
        simp [depthPure, h1, h2]
      exact ⟨heq, hm2.insert heq⟩
  | .letE ty v b l, memo, hm => by
    rw [Expr.depthGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · have ⟨h1, hm1⟩ := depthGo_spec ty memo hm
      have ⟨h2, hm2⟩ := depthGo_spec v (ty.depthGo memo).2 hm1
      have ⟨h3, hm3⟩ := depthGo_spec b (v.depthGo (ty.depthGo memo).2).2 hm2
      have heq : max (max (ty.depthGo memo).1 (v.depthGo (ty.depthGo memo).2).1)
            (b.depthGo (v.depthGo (ty.depthGo memo).2).2).1 + 1 =
          depthPure (Expr.letE ty v b l) := by
        simp [depthPure, h1, h2, h3]
      exact ⟨heq, hm3.insert heq⟩
  | .proj s i x, memo, hm => by
    rw [Expr.depthGo]
    split
    · rename_i r hr; exact ⟨hm _ _ hr, hm⟩
    · have ⟨h1, hm1⟩ := depthGo_spec x memo hm
      have heq : (x.depthGo memo).1 + 1 = depthPure (Expr.proj s i x) := by
        simp [depthPure, h1]
      exact ⟨heq, hm1.insert heq⟩

theorem depthPure_eq (e : Expr md) : depthPure e = e.depth :=
  ((depthGo_spec e {} (fun _ _ h => by simp at h)).1).symm

def whnfWalkFuelPure (e : Expr md) : Nat := depthPure e + fuelSlack

theorem whnfWalkFuelPure_eq (e : Expr md) : whnfWalkFuelPure e = whnfWalkFuel e := by
  simp [whnfWalkFuelPure, whnfWalkFuel, depthPure_eq]

/-! ## Pure `blockRawRec` -/

def piDomsMentionAnyPure (names : List (Key md)) : Expr md → Bool
  | .forallE ty b _ => ty.mentionsAnyConst names || piDomsMentionAnyPure names b
  | _ => false

theorem piDomsMentionAnyPure_eq (names : List (Key md)) :
    ∀ e : Expr md, piDomsMentionAnyPure names e = e.piDomsMentionAny names
  | .forallE ty b _ => by
    simp [piDomsMentionAnyPure, Expr.piDomsMentionAny, Expr.mentionsAnyConstMemo_eq,
      piDomsMentionAnyPure_eq names b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

def blockRawRecPure (p : BlockParts md) : Bool :=
  p.members.any fun ms => ms.ctors.any fun c => piDomsMentionAnyPure p.memberNames c.1.type

theorem blockRawRecPure_eq (p : BlockParts md) : blockRawRecPure p = blockRawRec p := by
  simp only [blockRawRecPure, blockRawRec, piDomsMentionAnyPure_eq]

/-! ## Pure `NestedAux` -/

def auxNestedOccPure? (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (e : Expr md) : Option (List Level × List (Expr md) × List (Key md)) :=
  match e.getAppFn with
  | .const I us =>
    if blockNames.contains I || I == quotName then none
    else
      match find? I with
      | some (.indInfo _ caps) =>
        let args := e.getAppArgs
        if !caps.all.isEmpty && args.length == caps.nparams &&
            args.any (fun x => x.mentionsAnyConst blockNames) then
          some (us, args, caps.all)
        else none
      | _ => none
  | _ => none

theorem auxNestedOccPure?_eq (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) (e : Expr md) :
    auxNestedOccPure? find? blockNames e = auxNestedOcc? find? blockNames e := by
  unfold auxNestedOccPure? auxNestedOcc?
  cases e.getAppFn with
  | const I us =>
    dsimp only
    cases (blockNames.contains I || I == quotName) with
    | true => rfl
    | false =>
      cases find? I with
      | none => rfl
      | some ci =>
        cases ci with
        | indInfo _ caps => simp only [Expr.mentionsAnyConstMemo_eq]
        | _ => rfl
  | _ => rfl

def auxNestedScanPure (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Expr md → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | _, none => none
  | .app g a, some acc =>
    if (Expr.app g a).mentionsAnyConst blockNames then
      match auxNestedOccPure? find? blockNames (.app g a) with
      | some (us, ps, allMembers) =>
        if ps.all (·.looseBVarsBounded 0) then
          some (auxAddMembers ps us allMembers acc)
        else none
      | none =>
        auxNestedScanPure find? blockNames a (auxNestedScanPure find? blockNames g (some acc))
    else some acc
  | .lam t b _, some acc =>
    if (Expr.lam t b default).mentionsAnyConst blockNames then
      auxNestedScanPure find? blockNames b (auxNestedScanPure find? blockNames t (some acc))
    else some acc
  | .forallE t b _, some acc =>
    if (Expr.forallE t b default).mentionsAnyConst blockNames then
      auxNestedScanPure find? blockNames b (auxNestedScanPure find? blockNames t (some acc))
    else some acc
  | .letE t v b _, some acc =>
    if (Expr.letE t v b default).mentionsAnyConst blockNames then
      auxNestedScanPure find? blockNames b
        (auxNestedScanPure find? blockNames v (auxNestedScanPure find? blockNames t (some acc)))
    else some acc
  | .proj s i x, some acc =>
    if (Expr.proj s i x).mentionsAnyConst blockNames then
      auxNestedScanPure find? blockNames x (some acc)
    else some acc
  | .bvar _, some acc | .fvar _ _, some acc | .sort _, some acc
  | .const _ _, some acc | .lit _, some acc => some acc

theorem auxNestedScanPure_eq (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) :
    ∀ (e : Expr md) (o : Option (List (AuxClassEntry md))),
      auxNestedScanPure find? blockNames e o = auxNestedScan find? blockNames e o
  | e, none => by cases e <;> rfl
  | .app g a, some acc => by
    simp only [auxNestedScanPure, auxNestedScan, Expr.mentionsAnyConstMemo_eq, auxNestedOccPure?_eq]
    cases (Expr.app g a).mentionsAnyConst blockNames with
    | false => rfl
    | true =>
      cases auxNestedOcc? find? blockNames (.app g a) with
      | some _ => rfl
      | none =>
        dsimp only
        rw [auxNestedScanPure_eq find? blockNames g, auxNestedScanPure_eq find? blockNames a]
  | .lam t b _, some acc => by
    simp only [auxNestedScanPure, auxNestedScan, Expr.mentionsAnyConstMemo_eq]
    cases (Expr.lam t b default).mentionsAnyConst blockNames with
    | false => rfl
    | true =>
      rw [auxNestedScanPure_eq find? blockNames t, auxNestedScanPure_eq find? blockNames b]
  | .forallE t b _, some acc => by
    simp only [auxNestedScanPure, auxNestedScan, Expr.mentionsAnyConstMemo_eq]
    cases (Expr.forallE t b default).mentionsAnyConst blockNames with
    | false => rfl
    | true =>
      rw [auxNestedScanPure_eq find? blockNames t, auxNestedScanPure_eq find? blockNames b]
  | .letE t v b _, some acc => by
    simp only [auxNestedScanPure, auxNestedScan, Expr.mentionsAnyConstMemo_eq]
    cases (Expr.letE t v b default).mentionsAnyConst blockNames with
    | false => rfl
    | true =>
      rw [auxNestedScanPure_eq find? blockNames t, auxNestedScanPure_eq find? blockNames v,
        auxNestedScanPure_eq find? blockNames b]
  | .proj s i x, some acc => by
    simp only [auxNestedScanPure, auxNestedScan, Expr.mentionsAnyConstMemo_eq]
    cases (Expr.proj s i x).mentionsAnyConst blockNames with
    | false => rfl
    | true =>
      exact auxNestedScanPure_eq find? blockNames x (some acc)
  | .bvar _, some _ | .fvar _ _, some _ | .sort _, some _
  | .const _ _, some _ | .lit _, some _ => rfl

def auxNestedScanListPure (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    List (Expr md) → Option (List (AuxClassEntry md)) → Option (List (AuxClassEntry md))
  | [], o => o
  | x :: xs, o =>
    auxNestedScanListPure find? blockNames xs (auxNestedScanPure find? blockNames x o)

theorem auxNestedScanListPure_eq (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) :
    ∀ (xs : List (Expr md)) (o : Option (List (AuxClassEntry md))),
      auxNestedScanListPure find? blockNames xs o = auxNestedScanList find? blockNames xs o
  | [], _ => rfl
  | x :: xs, o => by
    simp only [auxNestedScanListPure, auxNestedScanList, auxNestedScanPure_eq,
      auxNestedScanListPure_eq find? blockNames xs]

def auxNestedWalkPure (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md)) :
    Nat → Nat → List (AuxClassEntry md) → Option (List (AuxClassEntry md))
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    match acc[i]? with
    | none => some acc
    | some e =>
      match auxEntryCtorBodies find? e with
      | none => none
      | some bodies =>
        match auxNestedScanListPure find? blockNames bodies (some acc) with
        | none => none
        | some acc' => auxNestedWalkPure find? blockNames fuel (i + 1) acc'

theorem auxNestedWalkPure_eq (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) :
    ∀ (fuel i : Nat) (acc : List (AuxClassEntry md)),
      auxNestedWalkPure find? blockNames fuel i acc = auxNestedWalk find? blockNames fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    simp only [auxNestedWalkPure, auxNestedWalk, auxNestedScanListPure_eq]
    cases acc[i]? with
    | none => rfl
    | some e =>
      dsimp only
      cases auxEntryCtorBodies find? e with
      | none => rfl
      | some bodies =>
        dsimp only
        cases auxNestedScanList find? blockNames bodies (some acc) with
        | none => rfl
        | some acc' => exact auxNestedWalkPure_eq find? blockNames fuel (i + 1) acc'

def computeAuxClassesPure (find? : Key md → Option (ConstantInfo md)) (blockNames : List (Key md))
    (nP : Nat) (params : List (Expr md)) (rawCtors : List (ConstantVal md × Nat))
    (maxEntries : Nat) : SilentM md (List (AuxClassEntry md)) := do
  unless params.length == nP do throw (.internal "")
  let bodies ← unwrapOr (rawCtors.mapM fun c => instPisWith params c.1.type) (.invalid "")
  let seed ← unwrapOr (auxNestedScanListPure find? blockNames bodies (some [])) (.invalid "")
  unwrapOr (auxNestedWalkPure find? blockNames (maxEntries + 1) 0 seed) (.invalid "")

theorem computeAuxClassesPure_eq (find? : Key md → Option (ConstantInfo md))
    (blockNames : List (Key md)) (nP : Nat) (params : List (Expr md))
    (rawCtors : List (ConstantVal md × Nat)) (maxEntries : Nat) :
    computeAuxClassesPure find? blockNames nP params rawCtors maxEntries =
      computeAuxClasses find? blockNames nP params rawCtors maxEntries := by
  unfold computeAuxClassesPure computeAuxClasses
  repeat' pstep
  · exact silent_unwrapOr_congr (auxNestedScanListPure_eq _ _ _ _)
  · exact silent_unwrapOr_congr (auxNestedWalkPure_eq _ _ _ _ _)

/-! ## Pure `Positivity` -/

def nestHoleImgPure (ctx : NestCtx md) : List (NestHole md) → Nat → Option (Expr md)
  | [], i =>
    if ctx.nP ≤ i ∧ i < ctx.hiAt 0 then
      some (Expr.mkAppN (.const (ctx.names.getD (i - ctx.nP) default) (ctx.lps.map .param))
        ctx.params)
    else none
  | h :: prog, i =>
    if i = ctx.hiAt prog.length then
      some (Expr.mkAppN (.const h.key.cname h.key.lvls)
        (h.key.ds.map (·.replaceFVars (nestHoleImgPure ctx prog))))
    else nestHoleImgPure ctx prog i

theorem nestHoleImgPure_eq (ctx : NestCtx md) :
    ∀ prog, nestHoleImgPure ctx prog = nestHoleImg ctx prog
  | [] => rfl
  | h :: prog => by
    funext i
    simp only [nestHoleImgPure, nestHoleImg, Expr.replaceFVarsMemo_eq, nestHoleImgPure_eq ctx prog]

def nestCanonCrestPure (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    Option (Expr md) :=
  (instPisWith (nestPhs n) cty).map (·.replaceApps (nestCanonSub names us n) 0 n)

theorem nestCanonCrestPure_eq (names : List (Key md)) (us : List Level) (n : Nat) (cty : Expr md) :
    nestCanonCrestPure names us n cty = nestCanonCrest names us n cty := by
  simp only [nestCanonCrestPure, nestCanonCrest, Expr.replaceAppsMemo_eq]

def nestCrestPure (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) : Option (Expr md) :=
  (nestCanonCrestPure names us ds.length cty).map (·.replaceFVars (nestKeyMap ds holes))

theorem nestCrestPure_eq (names : List (Key md)) (us : List Level) (ds holes : List (Expr md))
    (cty : Expr md) :
    nestCrestPure names us ds holes cty = nestCrest names us ds holes cty := by
  simp only [nestCrestPure, nestCrest, nestCanonCrestPure_eq, Expr.replaceFVarsMemo_eq]

def piDomsOccPure (names : List (Key md)) (lo hi : Nat) : Nat → Expr md → Bool
  | 0, _ => false
  | n + 1, .forallE d b _ => d.nestOcc names lo hi || piDomsOccPure names lo hi n b
  | _ + 1, _ => false

theorem piDomsOccPure_eq (names : List (Key md)) (lo hi : Nat) :
    ∀ (n : Nat) (e : Expr md), piDomsOccPure names lo hi n e = e.piDomsOcc names lo hi n
  | 0, _ => rfl
  | n + 1, .forallE d b _ => by
    simp [piDomsOccPure, Expr.piDomsOcc, Expr.nestOccMemo_eq, piDomsOccPure_eq names lo hi n b]
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .app _ _
  | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _ | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

def nestRootCanonPure (ctx : NestCtx md) (cv : ConstantVal md) : Option (Expr md) :=
  nestCanonCrestPure ctx.names (ctx.lps.map .param) ctx.nP
    (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param))

def nestUniformOkPure (ctx : NestCtx md) (cv : ConstantVal md) : Bool :=
  !piDomsOccPure ctx.names ctx.nP (ctx.hiAt 0) ctx.nP cv.type &&
    match nestRootCanonPure ctx cv with
    | some crest => !crest.nestOcc ctx.names 0 0
    | none => false

theorem nestUniformOkPure_eq (ctx : NestCtx md) (cv : ConstantVal md) :
    nestUniformOkPure ctx cv = nestUniformOk ctx cv := by
  simp only [nestUniformOkPure, nestUniformOk, nestRootCanonPure, nestRootCanon,
    piDomsOccPure_eq, nestCanonCrestPure_eq, Expr.nestOccMemo_eq]
  cases nestCanonCrest ctx.names (ctx.lps.map .param) ctx.nP
      (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)) <;> rfl

def nestUniformPure (ctx : NestCtx md) (ctorss : List (List (ConstantVal md × Nat))) :
    SilentM md Unit :=
  match ctorss.findSome? (·.find? (!nestUniformOkPure ctx ·.1)) with
  | some _ => throw (.invalid "")
  | none => pure ()

theorem nestUniformPure_eq (ctx : NestCtx md) (ctorss : List (List (ConstantVal md × Nat))) :
    nestUniformPure ctx ctorss = nestUniform ctx ctorss := by
  simp only [nestUniformPure, nestUniform, nestUniformOkPure_eq]
  cases ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) <;> rfl

def nestInstTypePure (ctx : NestCtx md) (hi : Nat) (key : NestKey md) :
    SilentM md (Nat × Expr md) := do
  let cvC ← unwrapOr (match ctx.find? key.cname with
      | some (.indInfo cv _) => some cv
      | _ => none) (.internal "")
  unless key.lvls.length = cvC.levelParams.length do throw (.invalid "")
  unless (cvC.type.stripPis key.ds.length).isSome do throw (.invalid "")
  let ty ← unwrapOr (instPisWith key.ds
      (cvC.type.instantiateLevelParams cvC.levelParams key.lvls)) (.invalid "")
  let s ← unwrapOr (match ty.piBinders.2 with | .sort s => some s | _ => none) (.invalid "")
  if ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP hi) then throw (.invalid "")
  unless ← liftFueled "level comparison" (Level.isEquiv s ctx.sort) do throw (.invalid "")
  pure (ty.piBinders.1.length, ty)

theorem nestInstTypePure_eq (ctx : NestCtx md) (hi : Nat) (key : NestKey md) :
    nestInstTypePure ctx hi key = nestInstType ctx hi key := by
  unfold nestInstTypePure nestInstType
  simp only [Expr.nestOccMemo_eq]
  repeat' pstep

def nestCtorNfPure (ctx : NestCtx md) (prog : List (NestHole md)) (hi : Nat) (us : List Level)
    (ds : List (Expr md)) (cv : ConstantVal md) (nds : List (Expr md × BinderMeta))
    (cur : Expr md) : NestCtorNf md :=
  ⟨cv.name, us, ds.map (·.replaceFVars (nestHoleImgPure ctx prog)),
    (closeTelescope nds hi cur).replaceFVars (nestHoleImgPure ctx prog)⟩

theorem nestCtorNfPure_eq (ctx : NestCtx md) (prog : List (NestHole md)) (hi : Nat)
    (us : List Level) (ds : List (Expr md)) (cv : ConstantVal md)
    (nds : List (Expr md × BinderMeta)) (cur : Expr md) :
    nestCtorNfPure ctx prog hi us ds cv nds cur = nestCtorNf ctx prog hi us ds cv nds cur := by
  simp only [nestCtorNfPure, nestCtorNf, Expr.replaceFVarsMemo_eq, nestHoleImgPure_eq]

def nestCtorsPure (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (rec : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    List (ConstantVal md × Nat) → NestState md →
      SilentM md (List (List NestFieldKind × Expr md) × NestState md)
  | [], st => pure ([], st)
  | (cv, nF) :: cs, st => do
    let crest ← unwrapOr
      (nestCrestPure names us ds holes (cv.type.instantiateLevelParams cv.levelParams us))
      (.invalid "")
    let ty ← ops.inferType env hi crest
    let _ ← ops.ensureSort env hi ty
    let (ks, nds, cur, st) ← nestFields (rec crest) prog hi (.invalid "") nF 0 crest st
    if (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) then
      throw (.invalid "")
    unless nestResHead cur && cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP hi) do
      throw (.invalid "")
    unless nds.all (fun b => b.1.memberFree ctx.names) &&
        cur.getAppArgs.all (fun x => x.memberFree ctx.names) do
      throw (.invalid "")
    let st := { st with ctorNfs := st.ctorNfs.push (nestCtorNfPure ctx prog hi us ds cv nds cur) }
    let (os, st) ← nestCtorsPure ctx ops env rec prog hi us ds names holes cs st
    pure ((ks, closeTelescope nds hi cur) :: os, st)

theorem nestFields_congr {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ p d kb e st, rec₁ p d kb e st = rec₂ p d kb e st)
    (prog : List (NestHole md)) (base : Nat) (e₁ e₂ : CheckError md) :
    ∀ (nF j : Nat) (cur : Expr md) (st : NestState md),
      nestFields rec₁ prog base e₁ nF j cur st = nestFields rec₂ prog base e₂ nF j cur st
  | 0, _, _, _ => rfl
  | nF + 1, j, cur, st => by
    unfold nestFields
    cases cur with
    | forallE a b bm =>
      refine silent_bind_congr (hrec prog (base + j) 0 a st) fun ⟨k, nd, st'⟩ => ?_
      exact silent_bind_congr (nestFields_congr hrec prog base e₁ e₂ nF (j + 1) _ st') fun _ => rfl
    | _ => rfl

theorem nestCtorsPure_eq (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    {rec₁ rec₂ : Expr md → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ crest p d kb e st, rec₁ crest p d kb e st = rec₂ crest p d kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md))
    (names : List (Key md)) (holes : List (Expr md)) :
    ∀ cs st,
      nestCtorsPure ctx ops env rec₁ prog hi us ds names holes cs st =
        nestCtors ctx ops env rec₂ prog hi us ds names holes cs st
  | [], _ => rfl
  | (cv, nF) :: cs, st => by
    unfold nestCtorsPure nestCtors
    simp only [Expr.nestOccMemo_eq, nestCtorNfPure_eq]
    refine silent_bind_congr (silent_unwrapOr_congr (nestCrestPure_eq _ _ _ _ _)) fun crest => ?_
    refine silent_bind_congr rfl fun ty => ?_
    refine silent_bind_congr rfl fun _ => ?_
    refine silent_bind_congr (nestFields_congr (hrec crest) _ _ _ _ _ _ _ _) fun q => ?_
    rcases q with ⟨ks, nds, cur, st'⟩
    repeat' pstep
    exact nestCtorsPure_eq ctx ops env hrec prog hi us ds names holes cs _

def nestGrowGroupPure (ctx : NestCtx md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List (Key md × Expr md) → SilentM md (List (Key md × Expr md))
  | [], grp => pure grp
  | c :: cs, grp => do
    let (_, cty) ← nestInstTypePure ctx hi ⟨c, us, ds⟩
    nestGrowGroupPure ctx hi us ds cs (grp ++ [(c, cty)])

theorem nestGrowGroupPure_eq (ctx : NestCtx md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    ∀ cs grp, nestGrowGroupPure ctx hi us ds cs grp = nestGrowGroup ctx hi us ds cs grp
  | [], _ => rfl
  | c :: cs, grp => by
    unfold nestGrowGroupPure nestGrowGroup
    refine silent_bind_congr (nestInstTypePure_eq ctx hi ⟨c, us, ds⟩) fun ⟨_, cty⟩ => ?_
    exact nestGrowGroupPure_eq ctx hi us ds cs _

def nestFramePure (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List (Key md × Expr md)) (st : NestState md) : SilentM md (NestState md) := do
  let _ ← ops.inferType env hi (Expr.mkAppN (.const (grp.headD default).1 us) ds)
  let prog' := (grp.mapIdx fun _ (c, _) =>
    ({ key := ⟨c, us, ds⟩, base := hi } : NestHole md)).reverse ++ prog
  let ctors ← nestGroupCtors ctx nPc (grp.map (·.1))
  let (_, st) ← nestCtorsPure ctx ops env (fun _ => rec) prog' (hi + grp.length) us ds
    (grp.map (·.1)) (grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty) ctors st
  pure st

theorem nestFramePure_eq (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ p d kb e st, rec₁ p d kb e st = rec₂ p d kb e st)
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List (Key md × Expr md)) (st : NestState md) :
    nestFramePure ctx ops env rec₁ prog hi us ds nPc grp st =
      nestFrame ctx ops env rec₂ prog hi us ds nPc grp st := by
  unfold nestFramePure nestFrame
  refine silent_bind_congr rfl fun _ => ?_
  refine silent_bind_congr rfl fun ctors => ?_
  exact silent_bind_congr
    (nestCtorsPure_eq ctx ops env (fun _ => hrec) _ _ _ _ _ _ ctors st) fun _ => rfl

def nestContNewPure (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) : SilentM md (NestFieldKind × NestState md) := do
  let wp := nestWalkStack ctx prog ds
  let grp ← nestGrowGroupPure ctx (ctx.hiAt wp.length) us ds (nestFrameMates ctx n) [(n, cty)]
  let act := st.active
  let st := { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : NestKey md)) ++ act }
  let st ← nestFramePure ctx ops env rec wp (ctx.hiAt wp.length) us ds nPc grp st
  return (.nested (kb != 0),
    { st with active := act,
              keys := if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then
                nestAcceptGroup us ds grp st.keys else st.keys })

theorem nestContNewPure_eq (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ p d kb e st, rec₁ p d kb e st = rec₂ p d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContNewPure ctx ops env rec₁ prog kb n us ds nPc cty st =
      nestContNew ctx ops env rec₂ prog kb n us ds nPc cty st := by
  unfold nestContNewPure nestContNew
  refine silent_bind_congr (nestGrowGroupPure_eq _ _ _ _ _ _) fun grp => ?_
  exact silent_bind_congr (nestFramePure_eq ctx ops env hrec _ _ _ _ _ grp _) fun _ => rfl

def nestContKeyPure (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) : SilentM md (NestFieldKind × NestState md) :=
  if st.active.contains ⟨n, us, ds⟩ then throw (.invalid "")
  else if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩ then
    pure (.nested (kb != 0), st)
  else nestContNewPure ctx ops env rec prog kb n us ds nPc cty st

theorem nestContKeyPure_eq (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ p d kb e st, rec₁ p d kb e st = rec₂ p d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContKeyPure ctx ops env rec₁ prog kb n us ds nPc cty st =
      nestContKey ctx ops env rec₂ prog kb n us ds nPc cty st := by
  unfold nestContKeyPure nestContKey
  repeat' pstep
  exact nestContNewPure_eq ctx ops env hrec prog kb n us ds nPc cty st

def nestContPure (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) : SilentM md (NestFieldKind × NestState md) := do
  let q ← unwrapOr (nestContainer ctx n) nestNonValid
  if args.length < q.1 ||
      !(args.drop q.1).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) then
    throw nestNonValid
  if n == quotName then throw nestNonValid
  unless (args.take q.1).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) do
    throw (.invalid "")
  let ni ← nestInstTypePure ctx (ctx.hiAt prog.length) ⟨n, us, args.take q.1⟩
  unless args.length == q.1 + ni.1 do throw (.invalid "")
  nestContKeyPure ctx ops env rec prog kb n us (args.take q.1) q.1 ni.2 st

theorem nestContPure_eq (ctx : NestCtx md) (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    {rec₁ rec₂ : List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)}
    (hrec : ∀ p d kb e st, rec₁ p d kb e st = rec₂ p d kb e st)
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) :
    nestContPure ctx ops env rec₁ prog kb n us args st =
      nestCont ctx ops env rec₂ prog kb n us args st := by
  unfold nestContPure nestCont
  simp only [Expr.nestOccMemo_eq]
  repeat' pstep
  · exact nestInstTypePure_eq ctx _ _
  · exact nestContKeyPure_eq ctx ops env hrec prog kb n us _ _ _ st

def nestPosPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    Nat → List (NestHole md) → Nat → Nat → Expr md → NestState md →
      SilentM md (NestFieldKind × Expr md × NestState md)
  | 0, _, _, _, _, _ => throw (.notImplemented "")
  | fuel + 1, prog, dep, kb, e, st => do
    let hi := ctx.hiAt prog.length
    let w ← ops.whnf env dep e
    if !w.nestOcc ctx.names ctx.nP hi then
      return (.ordinary, (if e.nestOcc ctx.names ctx.nP hi then w else e), st)
    match w with
    | .forallE a b bm =>
      if a.nestOcc ctx.names ctx.nP hi then throw (.invalid "")
      let (k, nb, st) ←
        nestPosPure ops env ctx fuel prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) st
      pure (k, .forallE a (nb.abstract1 dep) bm, st)
    | _ =>
      let args := w.getAppArgs
      match w.getAppFn with
      | .fvar i _ =>
        match nestHoleAt ctx prog i with
        | some h =>
          if args.all (fun x => !x.nestOcc ctx.names ctx.nP hi) &&
              args.length + h.key.ds.length == nestArity ctx h.key.cname then
            return (if i < ctx.hiAt 0 then
                (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
              else .inProgress, w, st)
          else throw nestNonValid
        | none => throw nestNonValid
      | .const n us =>
        if ctx.names.contains n then throw nestNonValid
        let (k, st) ← nestContPure ctx ops env (nestPosPure ops env ctx fuel) prog kb n us args st
        pure (k, w, st)
      | _ => throw nestNonValid

theorem nestPosPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    ∀ fuel prog dep kb e st,
      nestPosPure ops env ctx fuel prog dep kb e st = nestPos ops env ctx fuel prog dep kb e st
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, prog, dep, kb, e, st => by
    unfold nestPosPure nestPos
    refine silent_bind_congr rfl fun w => ?_
    simp only [Expr.nestOccMemo_eq]
    refine silent_ite_congr (fun _ => rfl) fun _ => ?_
    cases w with
    | forallE a b bm =>
      repeat' pstep
      exact nestPosPure_eq ops env ctx fuel prog (dep + 1) (kb + 1) _ st
    | _ =>
      dsimp only
      cases _hfn : Expr.getAppFn _ with
      | fvar i _ =>
        dsimp only
        cases nestHoleAt ctx prog i with
        | none => rfl
        | some h => rfl
      | const n us =>
        dsimp only
        repeat' pstep
        exact nestContPure_eq ctx ops env (nestPosPure_eq ops env ctx fuel) prog kb n us _ st
      | _ => rfl

def nestRootPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md)
    (holes : List (Expr md)) :
    List (List (ConstantVal md × Nat)) → NestState md →
      SilentM md (List (List (List NestFieldKind × Expr md)) × NestState md)
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtorsPure ctx ops env
      (fun crest => nestPosPure ops env ctx (whnfWalkFuelPure crest)) []
      (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRootPure ops env ctx holes css st
    pure (o :: os, st)

theorem nestRootPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md)
    (holes : List (Expr md)) :
    ∀ css st, nestRootPure ops env ctx holes css st = nestRoot ops env ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    unfold nestRootPure nestRoot
    refine silent_bind_congr (nestCtorsPure_eq ctx ops env (fun crest p d kb e s => by
      rw [whnfWalkFuelPure_eq]; exact nestPosPure_eq ops env ctx _ p d kb e s)
      _ _ _ _ _ _ cs st) fun ⟨o, st'⟩ => ?_
    exact silent_bind_congr (nestRootPure_eq ops env ctx holes css st') fun _ => rfl

def nestSeedOfPure (ctx : NestCtx md) (holes : List (Expr md)) (I : Key md) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) : NestKey md × Nat :=
  (⟨I, us, ds.map fun x =>
      (x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars
        (nestKeyMap ctx.params holes)⟩,
    nPc)

theorem nestSeedOfPure_eq (ctx : NestCtx md) (holes : List (Expr md)) (I : Key md)
    (us : List Level) (ds : List (Expr md)) (nPc : Nat) :
    nestSeedOfPure ctx holes I us ds nPc = nestSeedOf ctx holes I us ds nPc := by
  simp only [nestSeedOfPure, nestSeedOf, Expr.replaceFVarsMemo_eq, Expr.replaceAppsMemo_eq]

def nestSeedsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    List (NestKey md × Nat) → NestState md → SilentM md (NestState md)
  | [], st => pure st
  | (key, nPc) :: ks, st => do
    unless key.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) &&
        key.ds.all (fun x => x.memberFree ctx.names) do
      throw (.invalid "")
    let F := key.ds.foldl (fun a d => max a (whnfWalkFuelPure d)) fuelSlack
    let (_, cty) ← nestInstTypePure ctx (ctx.hiAt 0) key
    let (_, st) ← nestContKeyPure ctx ops env (nestPosPure ops env ctx F) [] 0 key.cname key.lvls
      key.ds nPc cty st
    nestSeedsPure ops env ctx ks st

theorem nestSeedsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    ∀ ks st, nestSeedsPure ops env ctx ks st = nestSeeds ops env ctx ks st
  | [], _ => rfl
  | (key, nPc) :: ks, st => by
    unfold nestSeedsPure nestSeeds
    simp only [whnfWalkFuelPure_eq]
    repeat' pstep
    · exact nestInstTypePure_eq ctx _ key
    · exact nestContKeyPure_eq ctx ops env (nestPosPure_eq ops env ctx _) [] 0 key.cname key.lvls
        key.ds nPc _ st
    · exact nestSeedsPure_eq ops env ctx ks _

def checkAbsCtorSortsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    List (ConstantVal md × Nat) → List (List NestFieldKind × Expr md) → SilentM md Unit
  | c :: cs, o :: os => do
    unless o.2.allLevelParamsDefined ctx.lps do throw (.internal "")
    let xq ← unwrapOr (openPisAtFvars c.2 o.2 (ctx.hiAt 0)) (.internal "")
    let _ ← checkStructFieldSortsI ops env (Level.isZero ctx.sort) false
      ctx.sort (ctx.hiAt 0) xq.1 [] c.2
    checkAbsCtorSortsPure ops env ctx cs os
  | _, _ => pure ()

theorem checkAbsCtorSortsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (ctx : NestCtx md) :
    ∀ cs os, checkAbsCtorSortsPure ops env ctx cs os = checkAbsCtorSorts ops env ctx cs os
  | c :: cs, o :: os => by
    unfold checkAbsCtorSortsPure checkAbsCtorSorts
    rw [Level.isEquiv_zero_beq_true]
    repeat' pstep
    exact checkAbsCtorSortsPure_eq ops env ctx cs os
  | [], _ | _ :: _, [] => rfl

def checkAbsCtorSortsAllPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (ctx : NestCtx md) :
    List (List (ConstantVal md × Nat)) → List (List (List NestFieldKind × Expr md)) → SilentM md Unit
  | cs :: css, os :: oss => do
    checkAbsCtorSortsPure ops env ctx cs os
    checkAbsCtorSortsAllPure ops env ctx css oss
  | _, _ => pure ()

theorem checkAbsCtorSortsAllPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (ctx : NestCtx md) :
    ∀ css oss, checkAbsCtorSortsAllPure ops env ctx css oss = checkAbsCtorSortsAll ops env ctx css oss
  | cs :: css, os :: oss => by
    unfold checkAbsCtorSortsAllPure checkAbsCtorSortsAll
    refine silent_bind_congr (checkAbsCtorSortsPure_eq ops env ctx cs os) fun _ => ?_
    exact checkAbsCtorSortsAllPure_eq ops env ctx css oss
  | [], _ | _ :: _, [] => rfl

def checkBlockPositivityPure (ops : (CheckerOps md) (SilentM md)) (env₁ : Env md)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    SilentM md (List (List (List NestFieldKind)) × List (List (Expr md)) × NestState md) := do
  let (ctx, holes) ← blockNestCtx p.toBlockShape cvTas find?
  nestUniformPure ctx (p.members.map (·.ctors))
  nestUniformPure ctx ctorsAs
  let (outs, st) ← nestRootPure ops env₁ ctx holes ctorsAs {}
  checkAbsCtorSortsAllPure ops env₁ ctx ctorsAs outs
  pure (outs.map (·.map (·.1)), outs.map (·.map (·.2)), st)

theorem checkBlockPositivityPure_eq (ops : (CheckerOps md) (SilentM md)) (env₁ : Env md)
    (find? : Key md → Option (ConstantInfo md)) (p : BlockParts md)
    (cvTas : List (ConstantVal md)) (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockPositivityPure ops env₁ find? p cvTas ctorsAs =
      checkBlockPositivity ops env₁ find? p cvTas ctorsAs := by
  unfold checkBlockPositivityPure checkBlockPositivity
  refine silent_bind_congr rfl fun ⟨ctx, holes⟩ => ?_
  refine silent_bind_congr (nestUniformPure_eq ctx _) fun _ => ?_
  refine silent_bind_congr (nestUniformPure_eq ctx _) fun _ => ?_
  refine silent_bind_congr (nestRootPure_eq ops env₁ ctx holes ctorsAs {}) fun ⟨outs, st⟩ => ?_
  exact silent_bind_congr (checkAbsCtorSortsAllPure_eq ops env₁ ctx ctorsAs outs) fun _ => rfl

/-! ## Pure `RecCheck` & `GenRec` (plain `Env`, zero `FEnv`, zero `*Memo`) -/

def targetCanonParamsPure (params : List (Expr md)) (e : Expr md) : Expr md :=
  e.replaceFVars fun i => if i < params.length then params[i]? else none

theorem targetCanonParamsPure_eq (params : List (Expr md)) (e : Expr md) :
    targetCanonParamsPure params e = targetCanonParams params e := by
  simp only [targetCanonParamsPure, targetCanonParams, Expr.replaceFVarsMemo_eq]

def targetCtorsOfPure (env : Env md) (I : Key md) : Option (Nat × List (ConstantVal md × Nat)) :=
  match env.find? I with
  | some (.indInfo _ caps) =>
    match caps.ctors.mapM fun n => (env.find? n).bind (nestCtorEntry I) with
    | none => none
    | some cs =>
      match cs with
      | [] => some (caps.nparams, [])
      | (_, nPc, _) :: _ => some (nPc, cs.map fun c => (c.1, c.2.2))
  | _ => none

theorem targetCtorsOfPure_eq (env : Env md) (I : Key md) :
    targetCtorsOfPure env I = targetCtorsOf (mkFEnv env) I := by
  unfold targetCtorsOfPure targetCtorsOf
  simp only [mkFEnv_find?]
  cases env.find? I with
  | none => rfl
  | some ci =>
    cases ci with
    | indInfo _ caps =>
      dsimp only
      cases caps.ctors.mapM (fun n => (env.find? n).bind (nestCtorEntry I)) with
      | none => rfl
      | some cs => cases cs <;> rfl
    | _ => rfl

def targetParamsDefEqPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (dep : Nat) : List (Expr md) → List (Expr md) → SilentM md Bool
  | [], [] => pure true
  | x :: xs, y :: ys => do
    let holes := targetHoles formerTys dep
    let ax := targetAbs p.memberNames (p.lps.map .param) holes x
    let ay := targetAbs p.memberNames (p.lps.map .param) holes y
    if ← ops.isDefEq env (dep + p.k) ax ay then
      targetParamsDefEqPure ops env p formerTys dep xs ys
    else pure false
  | _, _ => pure false

theorem targetParamsDefEqPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockShape md) (formerTys : List (Expr md)) (dep : Nat) :
    ∀ xs ys, targetParamsDefEqPure ops env p formerTys dep xs ys =
      targetParamsDefEq ops env p formerTys dep xs ys
  | [], [] => rfl
  | x :: xs, y :: ys => by
    unfold targetParamsDefEqPure targetParamsDefEq
    simp only [targetAbsMemo_eq]
    refine silent_bind_congr rfl fun b => ?_
    cases b
    · rfl
    · exact targetParamsDefEqPure_eq ops env p formerTys dep xs ys
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

def targetClassMatchPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (pfvs : List (Expr md)) (lvls₁ : List Level)
    (ds₁ : List (Expr md)) (lvls₂ : List Level) (ds₂ : List (Expr md)) : SilentM md Bool := do
  if ← targetLevelsEquiv lvls₁ lvls₂ then
    targetParamsDefEqPure ops env p formerTys pfvs.length ds₁ (ds₂.map (targetCanonParamsPure pfvs))
  else pure false

theorem targetClassMatchPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockShape md) (formerTys pfvs : List (Expr md)) (lvls₁ : List Level)
    (ds₁ : List (Expr md)) (lvls₂ : List Level) (ds₂ : List (Expr md)) :
    targetClassMatchPure ops env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ =
      targetClassMatch ops env p formerTys pfvs lvls₁ ds₁ lvls₂ ds₂ := by
  unfold targetClassMatchPure targetClassMatch
  refine silent_bind_congr rfl fun b => ?_
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rw [show targetCanonParamsPure pfvs = targetCanonParams pfvs from
      funext (targetCanonParamsPure_eq pfvs)]
    exact targetParamsDefEqPure_eq ops env p formerTys pfvs.length ds₁ _

def targetMajorNfsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (pfvs : List (Expr md)) (lvls : List Level)
    (ds : List (Expr md)) (ctors : List (ConstantVal md × Nat)) :
    List (NestCtorNf md) → SilentM md (List (NestCtorNf md))
  | [] => pure []
  | e :: es => do
    let hit ← if ctors.any (·.1.name == e.ctor) then
        targetClassMatchPure ops env p formerTys pfvs lvls ds e.lvls e.ds
      else pure false
    let rest ← targetMajorNfsPure ops env p formerTys pfvs lvls ds ctors es
    pure (if hit then e :: rest else rest)

theorem targetMajorNfsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockShape md) (formerTys pfvs : List (Expr md)) (lvls : List Level)
    (ds : List (Expr md)) (ctors : List (ConstantVal md × Nat)) :
    ∀ es, targetMajorNfsPure ops env p formerTys pfvs lvls ds ctors es =
      targetMajorNfs ops env p formerTys pfvs lvls ds ctors es
  | [] => rfl
  | e :: es => by
    unfold targetMajorNfsPure targetMajorNfs
    repeat' pstep
    · exact targetClassMatchPure_eq ..
    · exact targetMajorNfsPure_eq ops env p formerTys pfvs lvls ds ctors es
    · exact targetMajorNfsPure_eq ops env p formerTys pfvs lvls ds ctors es

def targetOutsideInstPure (env : Env md) (I : Key md) (us : List Level) (ds : List (Expr md)) :
    SilentM md (Nat × Level) := do
  let cvI ← unwrapOr (match env.find? I with
      | some (.indInfo cv _) => some cv
      | _ => none) (.invalid "")
  unless us.length = cvI.levelParams.length do throw (.invalid "")
  unless (cvI.type.stripPis ds.length).isSome do throw (.invalid "")
  let ty ← unwrapOr (instPisWith ds (cvI.type.instantiateLevelParams cvI.levelParams us)) (.invalid "")
  let s ← unwrapOr (match ty.piBinders.2 with | .sort s => some s | _ => none) (.invalid "")
  pure (ty.piBinders.1.length, s)

theorem targetOutsideInstPure_eq (env : Env md) (I : Key md) (us : List Level) (ds : List (Expr md)) :
    targetOutsideInstPure env I us ds = targetOutsideInst (mkFEnv env) I us ds := by
  unfold targetOutsideInstPure targetOutsideInst
  rw [mkFEnv_find?]
  repeat' pstep

def targetMajorOfPure (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md))
    (mty : Expr md) : SilentM md (TargetMajor md) := do
  let args := mty.getAppArgs
  match mty.getAppFn with
  | .const I us =>
    match p.memberNames.findIdx? (· == I) with
    | some t => do
      let ms ← unwrapOr p.members[t]? (.internal "")
      let ctorsA ← unwrapOr ctorsAs[t]? (.internal "")
      unless us == p.lps.map .param && args.take p.nP == fvs.take p.nP do throw (.invalid "")
      pure { ind := I, lvls := us, ds := fvs.take p.nP, nPc := p.nP, nIdx := ms.nIdx,
             ctors := ctorsA, member := some t, pfvs := pfvs }
    | none => do
      if I == quotName then throw (.invalid "")
      let some (nPc, ctors) := targetCtorsOfPure env I | throw (.invalid "")
      let ds := args.take nPc
      unless ds.length == nPc && ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ p.nP) do
        throw (.invalid "")
      unless ds.any (fun x => x.nestOcc p.memberNames 0 0) do throw (.invalid "")
      let (nIdx, sI) ← targetOutsideInstPure env I us ds
      unless ← liftFueled "level comparison" (Level.isEquiv sI p.resSort) do throw (.invalid "")
      pure { ind := I, lvls := us, ds := ds, nPc := nPc, nIdx := nIdx, ctors := ctors,
             member := none, pfvs := pfvs }
  | _ => throw (.invalid "")

theorem targetMajorOfPure_eq (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs fvs : List (Expr md)) (mty : Expr md) :
    targetMajorOfPure env p ctorsAs pfvs fvs mty =
      targetMajorOf (mkFEnv env) p ctorsAs pfvs fvs mty := by
  unfold targetMajorOfPure targetMajorOf
  cases mty.getAppFn with
  | const I us =>
    dsimp only
    cases p.memberNames.findIdx? (· == I) with
    | some t =>
      dsimp only
      repeat' pstep
    | none =>
      dsimp only
      repeat' pstep
      rw [targetCtorsOfPure_eq]
      cases targetCtorsOf (mkFEnv env) I with
      | none => rfl
      | some q =>
        rcases q with ⟨nPc, ctors⟩
        dsimp only
        simp only [Expr.nestOccMemo_eq]
        repeat' pstep
        exact targetOutsideInstPure_eq env I us _
  | _ => rfl

def targetK53Pure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md)
    (tele : List (Expr md × BinderMeta)) (majDom f : Expr md) : SilentM md Bool :=
  match f.stripPis tele.length with
  | none => pure false
  | some (teleW, leafW) =>
    if teleW.map (fun b => (b.1.eraseFvarTypes, b.2)) !=
        tele.map (fun b => (b.1.eraseFvarTypes, b.2)) then pure false
    else
      match leafW.getAppFn, majDom.getAppFn with
      | .const I' us', .const I _ =>
        if I' == I && leafW.getAppArgs.length == majDom.getAppArgs.length &&
            (leafW.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes
              == (majDom.getAppArgs.drop Mc.nPc).map Expr.eraseFvarTypes &&
            (Expr.mkAppN (.const I' us') (leafW.getAppArgs.take Mc.nPc)).nestOcc
              p.memberNames 0 0 then
          targetClassMatchPure ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
            (leafW.getAppArgs.take Mc.nPc)
        else pure false
      | _, _ => pure false

theorem targetK53Pure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Mc : TargetMajor md) (tele : List (Expr md × BinderMeta))
    (majDom f : Expr md) :
    targetK53Pure ops env p formerTys Mc tele majDom f =
      targetK53 ops env p formerTys Mc tele majDom f := by
  unfold targetK53Pure targetK53
  cases f.stripPis tele.length with
  | none => rfl
  | some q =>
    rcases q with ⟨teleW, leafW⟩
    dsimp only
    refine silent_ite_congr (fun _ => rfl) fun _ => ?_
    cases leafW.getAppFn <;> cases majDom.getAppFn <;> try rfl
    dsimp only
    simp only [Expr.nestOccMemo_eq]
    exact silent_ite_congr (fun _ => targetClassMatchPure_eq ..) (fun _ => rfl)

def classFieldsOfPure (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (C : Key md) (ihs : List (Nat × Nat)) :
    Nat → List (Expr md) → SilentM md (List ClassField)
  | _, [] => pure []
  | i, fv :: fvs => do
    let dom := fv.fvarTypeD
    let (tele, leaf) := dom.piBinders
    let hits := ihs.filter (·.1 == i)
    let kind ← if !dom.nestOcc p.memberNames 0 0 then
        if !hits.isEmpty then throw (.invalid "")
        pure .ordinary
      else
        match leaf.getAppFn with
        | .const I us =>
          let t ← unwrapOr
            (auxTargetClassIdx? p.memberNames (p.lps.map .param) p.nP params auxList I us
              leaf.getAppArgs) (.invalid "")
          unless hits == [(i, t)] do throw (.invalid "")
          pure (.recursive t tele.length)
        | _ => throw (.invalid "")
    let rest ← classFieldsOfPure p params auxList C ihs (i + 1) fvs
    pure (kind :: rest)

theorem classFieldsOfPure_eq (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (C : Key md) (ihs : List (Nat × Nat)) :
    ∀ i fvs, classFieldsOfPure p params auxList C ihs i fvs =
      classFieldsOf p params auxList C ihs i fvs
  | _, [] => rfl
  | i, fv :: fvs => by
    unfold classFieldsOfPure classFieldsOf
    simp only [Expr.nestOccMemo_eq]
    refine silent_ite_congr ?_ ?_
    · intro _
      repeat' pstep
      exact classFieldsOfPure_eq p params auxList C ihs (i + 1) fvs
    · intro _
      cases fv.fvarTypeD.piBinders.2.getAppFn with
      | const I us =>
        dsimp only
        repeat' pstep
        exact classFieldsOfPure_eq p params auxList C ihs (i + 1) fvs
      | _ => rfl

def classFieldsAgreePure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (C : Key md) (E : List (NestCtorNf md)) : Nat → List ClassField → SilentM md Unit
  | _, [] => pure ()
  | i, .ordinary :: ks => classFieldsAgreePure ops env p formerTys Ms fvs C E (i + 1) ks
  | i, .recursive t _ :: ks => do
    let fv := fvs.getD i default
    let (tele, majDom) := fv.fvarTypeD.piBinders
    let Mc := Ms.getD t default
    unless classLeafAt Mc majDom do throw (.invalid "")
    for e in E do
      let ws ← unwrapOr (targetPiDomsWith fvs e.ty) (.internal "")
      unless ← targetK53Pure ops env p formerTys Mc tele majDom (ws.getD i default) do
        throw (.invalid "")
    classFieldsAgreePure ops env p formerTys Ms fvs C E (i + 1) ks

theorem classFieldsAgreePure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockShape md) (formerTys : List (Expr md)) (Ms : List (TargetMajor md))
    (fvs : List (Expr md)) (C : Key md) (E : List (NestCtorNf md)) :
    ∀ i ks, classFieldsAgreePure ops env p formerTys Ms fvs C E i ks =
      classFieldsAgree ops env p formerTys Ms fvs C E i ks
  | _, [] => rfl
  | i, .ordinary :: ks => classFieldsAgreePure_eq ops env p formerTys Ms fvs C E (i + 1) ks
  | i, .recursive t u :: ks => by
    unfold classFieldsAgreePure classFieldsAgree
    repeat' pstep
    · refine forIn_list_congr (fun e _ => ?_) E PUnit.unit
      repeat' pstep
      exact targetK53Pure_eq ..
    · exact classFieldsAgreePure_eq ops env p formerTys Ms fvs C E (i + 1) ks

def classCtorOfPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) : SilentM md (ClassCtor md) := do
  let (_, ihs) ← classMinorSlot rd c cA.1.name
  let M := Ms.getD c default
  let E := M.nfs.filter (·.ctor == cA.1.name)
  let e0 ← unwrapOr E.head? (.invalid "")
  let (fvs, _) ← unwrapOr (openPisAtFvars cA.2 e0.ty (p.nP + p.k)) (.internal "")
  let kinds ← classFieldsOfPure p params auxList cA.1.name ihs 0 fvs
  let nRec := (kinds.filter fun | .recursive .. => true | .ordinary => false).length
  unless ihs.length == nRec do throw (.invalid "")
  classFieldsAgreePure ops env p formerTys Ms fvs cA.1.name E 0 kinds
  let tyD ← unwrapOr (instPisWith M.ds (targetCtorAt M cA.1)) (.internal "")
  pure ⟨cA.1, cA.2, kinds, tyD, e0.ty⟩

theorem classCtorOfPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) :
    classCtorOfPure ops env p params auxList formerTys rd Ms c cA =
      classCtorOf ops env p params auxList formerTys rd Ms c cA := by
  unfold classCtorOfPure classCtorOf
  repeat' pstep
  · exact classFieldsOfPure_eq ..
  · refine silent_ite_congr2 ?_ (fun _ => ?_) (fun _ => rfl)
    · exact Iff.rfl
    · repeat' pstep
      exact classFieldsAgreePure_eq ..

def classCtorsOfPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) : List (ConstantVal md × Nat) → SilentM md (List (ClassCtor md))
  | [] => pure []
  | cA :: cs => do
    let x ← classCtorOfPure ops env p params auxList formerTys rd Ms c cA
    let xs ← classCtorsOfPure ops env p params auxList formerTys rd Ms c cs
    pure (x :: xs)

theorem classCtorsOfPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) (c : Nat) :
    ∀ cs, classCtorsOfPure ops env p params auxList formerTys rd Ms c cs =
      classCtorsOf ops env p params auxList formerTys rd Ms c cs
  | [] => rfl
  | cA :: cs => by
    unfold classCtorsOfPure classCtorsOf
    refine silent_bind_congr (classCtorOfPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classCtorsOfPure_eq ops env p params auxList formerTys rd Ms c cs)
      fun _ => rfl

def classesCtorsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    Nat → List (TargetMajor md) → SilentM md (List (List (ClassCtor md)))
  | _, [] => pure []
  | c, M :: rest => do
    let xs ← classCtorsOfPure ops env p params auxList formerTys rd Ms c M.ctors
    let xss ← classesCtorsPure ops env p params auxList formerTys rd Ms (c + 1) rest
    pure (xs :: xss)

theorem classesCtorsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    ∀ c rest, classesCtorsPure ops env p params auxList formerTys rd Ms c rest =
      classesCtors ops env p params auxList formerTys rd Ms c rest
  | _, [] => rfl
  | c, M :: rest => by
    unfold classesCtorsPure classesCtors
    refine silent_bind_congr (classCtorsOfPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classesCtorsPure_eq ops env p params auxList formerTys rd Ms (c + 1) rest)
      fun _ => rfl

def classMajorsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    List (ClassKey md) → SilentM md (List (TargetMajor md))
  | [] => pure []
  | key :: keys => do
    let M ← targetMajorOfPure env p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds)
    targetMajorPins ops env p.nP M
    let Ms ← classMajorsPure ops env p ctorsAs pfvs keys
    pure (M :: Ms)

theorem classMajorsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys, classMajorsPure ops env p ctorsAs pfvs keys =
      classMajors ops (mkFEnv env) p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    unfold classMajorsPure classMajors
    refine silent_bind_congr (targetMajorOfPure_eq env p ctorsAs pfvs pfvs _) fun M => ?_
    refine silent_bind_congr rfl fun _ => ?_
    exact silent_bind_congr (classMajorsPure_eq ops env p ctorsAs pfvs keys) fun _ => rfl

def classesNfsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    List (TargetMajor md) → SilentM md (List (TargetMajor md))
  | [] => pure []
  | M :: Ms => do
    let es ← targetMajorNfsPure ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl
    let rest ← classesNfsPure ops env p formerTys tbl Ms
    pure ({ M with nfs := es } :: rest)

theorem classesNfsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    ∀ Ms, classesNfsPure ops env p formerTys tbl Ms = classesNfs ops env p formerTys tbl Ms
  | [] => rfl
  | M :: Ms => by
    unfold classesNfsPure classesNfs
    refine silent_bind_congr (targetMajorNfsPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classesNfsPure_eq ops env p formerTys tbl Ms) fun _ => rfl

def classFormerTyPure (env : Env md) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    SilentM md (Expr md) :=
  match M.member with
  | some t => pure (cvTas.getD t default).type
  | none => match env.find? M.ind with
    | some (.indInfo cv _) => pure (cv.type.instantiateLevelParams cv.levelParams M.lvls)
    | _ => throw (.internal "")

theorem classFormerTyPure_eq (env : Env md) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    classFormerTyPure env cvTas M = classFormerTy (mkFEnv env) cvTas M := by
  unfold classFormerTyPure classFormerTy
  cases M.member with
  | some _ => rfl
  | none =>
    dsimp only
    rw [mkFEnv_find?]
    cases env.find? M.ind with
    | none => rfl
    | some ci => cases ci <;> rfl

def classRecTyOkPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (g : ClassGen md)
    (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) : SilentM md (ConstantVal md) := do
  let ci := g.cls.getD c default
  unless rc.tgt == ci.member.getD k do throw (.invalid "")
  unless rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx do throw (.invalid "")
  let gty ← unwrapOr (classGenRecTy g c) (.internal "")
  let cvG ← checkConstantVal ops env { rc.cvR with type := gty }
  unless cvG.type == gty || exprEqPW gty cvG.type do throw (.invalid "")
  unless ← ops.isDefEq env 0 cvRi.type cvG.type do throw (.invalid "")
  pure cvG

theorem classRecTyOkPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (g : ClassGen md)
    (k : Nat) (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) :
    classRecTyOkPure ops env g k rc cvRi c = classRecTyOk ops (mkFEnv env) g k rc cvRi c := by
  unfold classRecTyOkPure classRecTyOk
  simp only [mkFEnv_env]
  repeat' pstep
  exact (checkConstantValF_eq ops env _).symm

def classRecTysOkPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (g : ClassGen md)
    (k : Nat) :
    List (RecShape md) → List (ConstantVal md) → List Nat → SilentM md (List (ConstantVal md))
  | rc :: rcs, cvRi :: cvs, c :: cs => do
    let x ← classRecTyOkPure ops env g k rc cvRi c
    let xs ← classRecTysOkPure ops env g k rcs cvs cs
    pure (x :: xs)
  | [], [], [] => pure []
  | _, _, _ => throw (.internal "")

theorem classRecTysOkPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (g : ClassGen md)
    (k : Nat) :
    ∀ rcs cvs cs, classRecTysOkPure ops env g k rcs cvs cs =
      classRecTysOk ops (mkFEnv env) g k rcs cvs cs
  | rc :: rcs, cvRi :: cvs, c :: cs => by
    unfold classRecTysOkPure classRecTysOk
    refine silent_bind_congr (classRecTyOkPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classRecTysOkPure_eq ops env g k rcs cvs cs) fun _ => rfl
  | [], [], [] => rfl
  | [], [], _ :: _ | [], _ :: _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl

def classRuleOkPure (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) : SilentM md (Expr md) := do
  unless gen.looseBVarsBounded 0 && !gen.hasFvar do throw (.internal "")
  let genA ← ops.annotate envR 0 gen
  unless genA.allLevelParamsDefined cvR.levelParams do throw (.internal "")
  unless genA.constsResolve envR do throw (.invalid "")
  let _ ← ops.inferType envR 0 genA
  let (rbs, _) ← unwrapOr (genA.stripLams n) (.internal "")
  unless rbs.all (fun b => b.1.constsResolve envT) do throw (.invalid "")
  unless rbs.all (fun b => b.2.pw == pw) do throw (.internal "")
  unless genA == gen || exprEqPW gen genA do throw (.internal "")
  pure genA

theorem classRuleOkPure_eq (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) :
    classRuleOkPure ops envT envR cvR pw n gen =
      classRuleOk ops .plain (mkFEnv envT) (mkFEnv envR) cvR pw n gen := by
  unfold classRuleOkPure classRuleOk
  simp only [StructWalkers.plain, constsResolveF_eq, mkFEnv_env]
  repeat' pstep

def classRulesOkPure (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) : List (ClassCtor md) → SilentM md (List (Expr md))
  | [] => pure []
  | x :: xs => do
    let gen ← unwrapOr (classGenRule g recOf (cvR.levelParams.map .param) c x) (.invalid "")
    let r ← classRuleOkPure ops envT envR cvR pw (g.nP + g.slots.length + x.nF) gen
    let rs ← classRulesOkPure ops envT envR g recOf cvR pw c xs
    pure (r :: rs)

theorem classRulesOkPure_eq (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) :
    ∀ xs, classRulesOkPure ops envT envR g recOf cvR pw c xs =
      classRulesOk ops .plain (mkFEnv envT) (mkFEnv envR) g recOf cvR pw c xs
  | [] => rfl
  | x :: xs => by
    unfold classRulesOkPure classRulesOk
    refine silent_bind_congr (silent_unwrapOr_congr rfl) fun gen => ?_
    refine silent_bind_congr (classRuleOkPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classRulesOkPure_eq ops envT envR g recOf cvR pw c xs) fun _ => rfl

def classRecsRulesOkPure (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    List (ConstantVal md) → List Nat →
      SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)))
  | cvG :: cvs, c :: cs => do
    let rhss ← classRulesOkPure ops envT envR g recOf cvG pw c (g.ctors.getD c [])
    let xs ← classRecsRulesOkPure ops envT envR g recOf pw cvs cs
    pure ((cvG, g.cls.getD c default, rhss) :: xs)
  | _, _ => pure []

theorem classRecsRulesOkPure_eq (ops : (CheckerOps md) (SilentM md)) (envT envR : Env md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    ∀ cvs cs, classRecsRulesOkPure ops envT envR g recOf pw cvs cs =
      classRecsRulesOk ops .plain (mkFEnv envT) (mkFEnv envR) g recOf pw cvs cs
  | cvG :: cvs, c :: cs => by
    unfold classRecsRulesOkPure classRecsRulesOk
    refine silent_bind_congr (classRulesOkPure_eq ..) fun _ => ?_
    exact silent_bind_congr (classRecsRulesOkPure_eq ops envT envR g recOf pw cvs cs) fun _ => rfl
  | [], _ | _ :: _, [] => rfl

def classStreamRecsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) :
    List (RecShape md) → SilentM md (List (ConstantVal md))
  | [] => pure []
  | rc :: rcs => do
    let cv ← checkConstantVal ops env rc.cvR
    let cvs ← classStreamRecsPure ops env rcs
    pure (cv :: cvs)

theorem classStreamRecsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) :
    ∀ rcs, classStreamRecsPure ops env rcs = classStreamRecs ops (mkFEnv env) rcs
  | [] => rfl
  | rc :: rcs => by
    unfold classStreamRecsPure classStreamRecs
    refine silent_bind_congr (checkConstantValF_eq ops env rc.cvR).symm fun _ => ?_
    exact silent_bind_congr (classStreamRecsPure_eq ops env rcs) fun _ => rfl

def classKeyCanonPure (params : List (Expr md)) (k : ClassKey md) : ClassKey md :=
  { k with ds := k.ds.map (targetCanonParamsPure params) }

theorem classKeyCanonPure_eq (params : List (Expr md)) (k : ClassKey md) :
    classKeyCanonPure params k = classKeyCanon params k := by
  unfold classKeyCanonPure classKeyCanon
  rw [show targetCanonParamsPure params = targetCanonParams params from
    funext (targetCanonParamsPure_eq params)]

def classNPcOfPure (p : BlockShape md) (env : Env md) (I : Key md) : Nat :=
  if p.memberNames.contains I then p.nP else
    match env.find? I with
    | some (.indInfo _ caps) => caps.nparams
    | _ => 0

theorem classNPcOfPure_eq (p : BlockShape md) (env : Env md) :
    classNPcOfPure p env = classNPcOf p (mkFEnv env) := by
  funext I
  unfold classNPcOfPure classNPcOf
  rw [mkFEnv_find?]
  cases p.memberNames.contains I with
  | true => rfl
  | false =>
    cases env.find? I with
    | none => rfl
    | some ci => cases ci <;> rfl

def classSeedsPure (ctx : NestCtx md) (holes : List (Expr md)) (Ms : List (TargetMajor md)) :
    List (NestKey md × Nat) :=
  Ms.filterMap fun M =>
    if M.member.isNone then some (nestSeedOfPure ctx holes M.ind M.lvls M.ds M.nPc) else none

theorem classSeedsPure_eq (ctx : NestCtx md) (holes : List (Expr md)) (Ms : List (TargetMajor md)) :
    classSeedsPure ctx holes Ms = classSeeds ctx holes Ms := by
  simp only [classSeedsPure, classSeeds, nestSeedOfPure_eq]

def classKeyOfPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (nP : Nat)
    (params : List (Expr md)) (k : ClassKey md) : SilentM md (ClassKey md) := do
  let k := classKeyCanonPure params k
  unless k.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) do throw (.invalid "")
  let ds ← k.ds.mapM (ops.annotate env nP)
  pure { k with ds := ds }

theorem classKeyOfPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (nP : Nat)
    (params : List (Expr md)) (k : ClassKey md) :
    classKeyOfPure ops env nP params k = classKeyOf ops env nP params k := by
  unfold classKeyOfPure classKeyOf
  rw [classKeyCanonPure_eq]
  repeat' pstep

def checkBlockClassesPure (ops : (CheckerOps md) (SilentM md)) (env₁ : Env md)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    SilentM md (ClassRead md × List (TargetMajor md) × List (AuxClassEntry md)) := do
  let rd ← unwrapOr (classRead p.nP (classNPcOfPure p env₁) p.recs) (.invalid "")
  let keys ← rd.classes.mapM (classKeyOfPure ops env₁ p.nP params)
  let Ms ← classMajorsPure ops env₁ p ctorsAs params keys
  unless (Ms.take p.k).map (·.member) == (List.range p.k).map some do throw (.invalid "")
  let outMs := Ms.drop p.k
  unless outMs.all (·.member.isNone) do throw (.invalid "")
  let auxList ← computeAuxClassesPure env₁.find? p.memberNames p.nP params p.allCtors p.recs.length
  let gotAux : List (AuxClassEntry md) := outMs.map fun M => ⟨M.ind, M.lvls, M.ds⟩
  checkAuxClassesMatch auxList gotAux
  unless auxMatesAgree auxList gotAux do throw (.invalid "")
  unless p.recs.length == Ms.length && rd.recCls == List.range Ms.length do throw (.invalid "")
  pure (rd, Ms, auxList)

theorem checkBlockClassesPure_eq (ops : (CheckerOps md) (SilentM md)) (env₁ : Env md)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockClassesPure ops env₁ p params ctorsAs =
      checkBlockClasses ops (mkFEnv env₁) env₁ p params ctorsAs := by
  unfold checkBlockClassesPure checkBlockClasses
  rw [classNPcOfPure_eq]
  repeat' pstep
  · exact list_mapM_congr (classKeyOfPure_eq ops env₁ p.nP params) _
  · exact classMajorsPure_eq ops env₁ p ctorsAs params _
  · rw [← mkFEnv_find?_fun env₁]; exact computeAuxClassesPure_eq ..

def classEnvR (p : BlockShape md) (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) (env : Env md) : Env md :=
  consBlockRecsBare p 0 ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)) env

private theorem consBlockRecsBareF_mkFEnv (p : BlockShape md) :
    ∀ (m : Nat) (rs : List (ConstantVal md × Nat)) (env : Env md),
      consBlockRecsBareF p m rs (mkFEnv env) = mkFEnv (consBlockRecsBare p m rs env)
  | _, [], _ => rfl
  | m, (cv, nIdx) :: rest, env => by
    simp only [consBlockRecsBareF, consBlockRecsBare, push_mkFEnv,
      consBlockRecsBareF_mkFEnv p (m + 1) rest]

theorem classFeR_mkFEnv (p : BlockShape md) (Ms : List (TargetMajor md))
    (cvGs : List (ConstantVal md)) (recCls : List Nat) (env : Env md) :
    classFeR p Ms cvGs recCls (mkFEnv env) = mkFEnv (classEnvR p Ms cvGs recCls env) :=
  consBlockRecsBareF_mkFEnv p 0 _ env

def genRecCheckPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (nestedBit : Bool) (singleCtorSubsingleton : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (auxList : List (AuxClassEntry md)) (cvTas : List (ConstantVal md))
    (block : List (ConstantInfo md)) :
    SilentM md (List (ConstantVal md × TargetMajor md × List (Expr md)) × Env md ×
      List (ConstantVal md)) := do
  targetRecPins p block
  let cvRis ← classStreamRecsPure ops env p.recs
  unless 0 < p.k do throw (.invalid "")
  let elimZero := blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty)
    singleCtorSubsingleton
  unless p.large == !elimZero do throw (.invalid "")
  let formerTys := cvTas.map (·.type)
  let Ms ← classesNfsPure ops env p formerTys tbl Ms
  let ctors ← classesCtorsPure ops env p params auxList formerTys rd Ms 0 Ms
  unless (rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum do
    throw (.invalid "")
  let formerTysC ← Ms.mapM (classFormerTyPure env cvTas)
  let elim := structElimLevel p.elim p.large
  let g0 : ClassGen md := ⟨p.nP, params, Ms, formerTysC, rd.slots, ctors, elim, []⟩
  let pre ← unwrapOr g0.prefixBinders (.internal "")
  let g := { g0 with pre := pre }
  let cvGs ← classRecTysOkPure ops env g p.k p.recs cvRis rd.recCls
  let envR := classEnvR p Ms cvGs rd.recCls env
  let out ← classRecsRulesOkPure ops env envR g (classRecOf rd.recCls cvGs)
    (Level.zeronessOf elim) cvGs rd.recCls
  pure (out, envR, cvRis)

theorem genRecCheckPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p : BlockShape md)
    (nestedBit singleCtorSubsingleton : Bool) (params : List (Expr md))
    (tbl : List (NestCtorNf md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (auxList : List (AuxClassEntry md)) (cvTas : List (ConstantVal md))
    (block : List (ConstantInfo md)) :
    (genRecCheckPure ops env p nestedBit singleCtorSubsingleton params tbl rd Ms auxList cvTas block
      >>= fun r => pure (r.1, mkFEnv r.2.1, r.2.2)) =
      genRecCheck (ShadowOps.ofOps ops) (mkFEnv env) p nestedBit singleCtorSubsingleton params tbl
        rd Ms auxList cvTas block := by
  unfold genRecCheckPure genRecCheck ShadowOps.ofOps
  simp only [bind_assoc, pure_bind, silent_ite_bind, mkFEnv_env]
  repeat' pstep
  · exact classStreamRecsPure_eq ops env p.recs
  · exact classesNfsPure_eq ..
  · exact classesCtorsPure_eq ..
  · exact list_mapM_congr (classFormerTyPure_eq env cvTas) _
  · exact classRecTysOkPure_eq ..
  · rw [classFeR_mkFEnv]; exact classRecsRulesOkPure_eq ..
  · rw [classFeR_mkFEnv]
  · cases p.large <;> rfl

/-! ## Pure `StreamRecs` -/

def streamRuleAgreePure (ops : (CheckerOps md) (SilentM md)) (envR : Env md)
    (lps : List LevelParam) (s g : Expr md) : SilentM md Unit := do
  if exprEqGeran s g then pure ()
  else do
    unless s.looseBVarsBounded 0 && !s.hasFvar do throw (.invalid "")
    unless s.allLevelParamsDefined lps do throw (.invalid "")
    let sA ← ops.annotate envR 0 s
    unless sA.allLevelParamsDefined lps do throw (.invalid "")
    unless sA.constsResolve envR do throw (.invalid "")
    let st ← ops.inferType envR 0 sA
    let gt ← ops.inferType envR 0 g
    unless ← ops.isDefEq envR 0 st gt do throw (.invalid "")
    unless ← ops.isDefEq envR 0 sA g do throw (.invalid "")

theorem streamRuleAgreePure_eq (ops : (CheckerOps md) (SilentM md)) (envR : Env md)
    (recName ctorName : Key md) (lps : List LevelParam) (s g : Expr md) :
    streamRuleAgreePure ops envR lps s g =
      streamRuleAgree ops (mkFEnv envR) recName ctorName lps s g := by
  unfold streamRuleAgreePure streamRuleAgree
  simp only [constsResolveF_eq, mkFEnv_env]
  repeat' pstep

def streamRulesCheckPure (ops : (CheckerOps md) (SilentM md)) (envR : Env md) (recName : Key md)
    (lps : List LevelParam) (rP : Nat) : List (RecRule md) → List (Expr md) → SilentM md Unit
  | r :: rs, g :: gs => do
    streamRuleBinds recName rP r
    streamRuleAgreePure ops envR lps r.rhs g
    streamRulesCheckPure ops envR recName lps rP rs gs
  | [], [] => pure ()
  | _, _ => throw (.internal "")

theorem streamRulesCheckPure_eq (ops : (CheckerOps md) (SilentM md)) (envR : Env md)
    (recName : Key md) (lps : List LevelParam) (rP : Nat) :
    ∀ rs gs, streamRulesCheckPure ops envR recName lps rP rs gs =
      streamRulesCheck ops (mkFEnv envR) recName lps rP rs gs
  | r :: rs, g :: gs => by
    unfold streamRulesCheckPure streamRulesCheck
    refine silent_bind_congr rfl fun _ => ?_
    refine silent_bind_congr (streamRuleAgreePure_eq ..) fun _ => ?_
    exact streamRulesCheckPure_eq ops envR recName lps rP rs gs
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl

def streamRecCheckPure (ops : (CheckerOps md) (SilentM md)) (envR : Env md) (p : BlockShape md)
    (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) : SilentM md Unit := do
  streamRulesShape rc.cvR.name rc.rules g.2.1.ctors
  streamRecKCheck p auxCount rc g.2.1
  streamRulesCheckPure ops envR g.1.name g.1.levelParams rc.rP rc.rules g.2.2

theorem streamRecCheckPure_eq (ops : (CheckerOps md) (SilentM md)) (envR : Env md)
    (p : BlockShape md) (auxCount : Nat) (rc : RecShape md)
    (g : ConstantVal md × TargetMajor md × List (Expr md)) :
    streamRecCheckPure ops envR p auxCount rc g =
      streamRecCheck ops (mkFEnv envR) p auxCount rc g := by
  unfold streamRecCheckPure streamRecCheck
  refine silent_bind_congr rfl fun _ => ?_
  refine silent_bind_congr rfl fun _ => ?_
  exact streamRulesCheckPure_eq ..

def streamRecsCheckPure (ops : (CheckerOps md) (SilentM md)) (envR : Env md) (p : BlockShape md)
    (auxCount : Nat) :
    List (RecShape md) → List (ConstantVal md × TargetMajor md × List (Expr md)) → SilentM md Unit
  | rc :: rcs, g :: gs => do
    streamRecCheckPure ops envR p auxCount rc g
    streamRecsCheckPure ops envR p auxCount rcs gs
  | [], [] => pure ()
  | _, _ => throw (.internal "")

theorem streamRecsCheckPure_eq (ops : (CheckerOps md) (SilentM md)) (envR : Env md)
    (p : BlockShape md) (auxCount : Nat) :
    ∀ rcs gs, streamRecsCheckPure ops envR p auxCount rcs gs =
      streamRecsCheck ops (mkFEnv envR) p auxCount rcs gs
  | rc :: rcs, g :: gs => by
    unfold streamRecsCheckPure streamRecsCheck
    refine silent_bind_congr (streamRecCheckPure_eq ..) fun _ => ?_
    exact streamRecsCheckPure_eq ops envR p auxCount rcs gs
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl

/-! ## Pure `BlockTail` (`checkBlockPure`) -/

def withSortPure (p : BlockShape md) (s : Level) : BlockShape md :=
  { p with resSort := s, isProp := Level.isZero s }

theorem withSortPure_eq (p : BlockShape md) (s : Level) :
    withSortPure p s = p.withSort s := by
  simp only [withSortPure, BlockShape.withSort, Level.isEquiv_zero_beq_true]

def checkBlockIndsPure (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockParts md) (isRec : Bool) :
    SilentM md (Env md × List (ConstantVal md) × BlockShape md) :=
  match p.members with
  | [] => throw (.internal "")
  | ms0 :: rest => do
    let (cvTa0, s0) ← checkBlockTele ops env p.nP ms0
    let cvs ← checkBlockTeles ops env p.nP rest
    checkBlockAgree ops env p.nP cvTa0 s0 cvs
    let p₁ := withSortPure p.toBlockShape s0
    let cvTas := cvTa0 :: cvs.map (·.1)
    pure (consBlockInds p₁ isRec cvTas 0 env, cvTas, p₁)

theorem checkBlockIndsPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p : BlockParts md) (isRec : Bool) :
    checkBlockIndsPure ops env p isRec = checkBlockInds ops env p isRec := by
  unfold checkBlockIndsPure checkBlockInds
  cases p.members with
  | nil => rfl
  | cons ms0 rest =>
    refine silent_bind_congr rfl fun ⟨cvTa0, s0⟩ => ?_
    refine silent_bind_congr rfl fun cvs => ?_
    refine silent_bind_congr rfl fun _ => ?_
    rw [withSortPure_eq]

def checkBlockPassPure (ops : (CheckerOps md) (SilentM md)) (env : Env md) (p₀ : BlockParts md)
    (isRec : Bool) : SilentM md (BlockPass md (Env md)) := do
  let (env₁, cvTas, p₁) ← checkBlockIndsPure ops env p₀ isRec
  let pC := p₀.complete p₁
  let (ctorsAs, sortsss, singleCtorSub) ← checkBlockCtors ops env env₁ pC.toBlockShape
    (pC.members.zip cvTas)
  let (ctx, holes) ← blockNestCtx pC.toBlockShape cvTas env₁.find?
  let (rd, Ms, auxList) ← checkBlockClassesPure ops env₁ pC.toBlockShape ctx.params ctorsAs
  let (kinds, nfs, pos) ← checkBlockPositivityPure ops env₁ env₁.find? pC cvTas ctorsAs
  let st ← nestSeedsPure ops env₁ ctx (classSeedsPure ctx holes Ms) pos
  pure ⟨env₁, cvTas, pC, ctorsAs, sortsss, singleCtorSub, kinds, nfs, ctx.params, rd, Ms, auxList,
    st.ctorNfs⟩

theorem checkBlockPassPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (p₀ : BlockParts md) (isRec : Bool) :
    checkBlockPassPure ops env p₀ isRec = checkBlockPass ops env p₀ isRec := by
  unfold checkBlockPassPure checkBlockPass
  refine silent_bind_congr (checkBlockIndsPure_eq ..) fun ⟨env₁, cvTas, p₁⟩ => ?_
  refine silent_bind_congr rfl fun ⟨ctorsAs, sortsss, singleCtorSub⟩ => ?_
  refine silent_bind_congr rfl fun ⟨ctx, holes⟩ => ?_
  refine silent_bind_congr (checkBlockClassesPure_eq ..) fun ⟨rd, Ms, auxList⟩ => ?_
  refine silent_bind_congr (checkBlockPositivityPure_eq ..) fun ⟨kinds, nfs, pos⟩ => ?_
  rw [classSeedsPure_eq]
  exact silent_bind_congr (nestSeedsPure_eq ..) fun _ => rfl

def checkBlockTailPure (ops : (CheckerOps md) (SilentM md)) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) : SilentM md (Env md) := do
  let p := q.p
  let _isorts ← checkBlockIdxSorts ops q.env₁ p.toBlockShape (p.members.zip q.cvTas)
  let env₂ := consBlockCtors p.nP q.ctorsAs q.env₁
  let (out, envR, _cvRis) ← genRecCheckPure ops env₂ p.toBlockShape
    (blockNestedBit p.toBlockShape q.kinds) q.singleCtorSub q.params q.tbl.toList
    q.rd q.cls q.auxList q.cvTas block
  streamRecsCheckPure ops envR p.toBlockShape q.auxList.length p.recs out
  let env₃ := consBlockRecsT env₂.find? (·.constsResolve env₂) p.toBlockShape 0 out env₂
  checkBlockTables p.toBlockShape (p.members.zip (q.ctorsAs.zip q.sortsss)) env₃

theorem checkBlockTailPure_eq (ops : (CheckerOps md) (SilentM md)) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) :
    checkBlockTailPure ops block q = checkBlockTail ops block q := by
  unfold checkBlockTailPure checkBlockTail checkBlockRec
  refine silent_bind_congr rfl fun _ => ?_
  dsimp only
  have hgen := genRecCheckPure_eq ops (consBlockCtors q.p.nP q.ctorsAs q.env₁)
    q.p.toBlockShape (blockNestedBit q.p.toBlockShape q.kinds) q.singleCtorSub q.params
    q.tbl.toList q.rd q.cls q.auxList q.cvTas block
  rw [← hgen, bind_assoc]
  refine silent_bind_congr rfl fun ⟨out, envR, cvRis⟩ => ?_
  simp only [pure_bind]
  refine silent_bind_congr (streamRecsCheckPure_eq ..) fun _ => rfl

end PureEval

/-- Kernel-reducible `isZero`-based twin of `blockShape?` (avoids `Level.isEquiv` / `leqCore`). -/
def blockShapePure? (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockShape md) :=
  match blockSplit block with
  | some (cvTs, cs, rs) =>
    match cvTs, rs with
    | cvT0 :: _, (cvR0, _, _, _) :: _ =>
      let lps := cvT0.levelParams
      let names := cvTs.map (·.name)
      let k := cvTs.length
      match blockMemberCounts? nPd k cs.length names rs 0 cvTs with
      | none => none
      | some nIdxs =>
        let nP := nPd
        if (cvTs.all fun c => reservedBasisNames.contains c.name == false) &&
            (rs.all fun r => reservedBasisNames.contains r.1.name == false) &&
            (cvTs.all fun c => c.levelParams == lps) &&
            cs.all (fun c => c.2.1 == nP && c.1.levelParams == lps &&
              reservedBasisNames.contains c.1.name == false) then
          let s : Level := match cvT0.type.stripPis (nP + nIdxs.headD 0) with
            | some (_, .sort s) => s
            | _ => .zero
          let isProp := Level.isZero s
          let ctors : List (ConstantVal md × Nat) :=
            cs.map fun (c : ConstantVal md × Nat × Nat) => (c.1, c.2.2)
          let groups := blockGroups names lps nP k ctors
          let members := ((cvTs.zip nIdxs).zip groups).map
            fun (a : (ConstantVal md × Nat) × List (ConstantVal md × Nat)) =>
              (⟨a.1.1, a.1.2, a.2⟩ : MemberShape md)
          let recsL := rs.map
            fun (r : ConstantVal md × Nat × Nat × List (RecRule md)) =>
              (⟨r.1, r.2.2.1, r.2.1, recTargetOf names r.2.1 r.1.type, r.2.2.2⟩ : RecShape md)
          let large? : Option LevelParam :=
            match cvR0.levelParams with
            | elim :: relps => if relps == lps && !lps.contains elim then some elim else none
            | [] => none
          match large? with
          | some elim => some ⟨members, recsL, nP, elim, s, true, isProp⟩
          | none => some ⟨members, recsL, nP, 0, s, false, isProp⟩
        else none
    | _, _ => none
  | none => none

/-- Kernel-reducible twin of `blockParts?`. -/
def blockPartsPure? (nPd : Nat) (block : List (ConstantInfo md)) : Option (BlockParts md) :=
  (blockShapePure? nPd block).map BlockParts.mk

theorem blockShapePure?_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockShapePure? nPd block = blockShape? nPd block := by
  unfold blockShapePure? blockShape?
  cases blockSplit block with
  | none => rfl
  | some q =>
    rcases q with ⟨cvTs, cs, rs⟩
    cases cvTs with
    | nil => rfl
    | cons cvT0 tail =>
      cases rs with
      | nil => rfl
      | cons r0 tail₁ =>
        rcases r0 with ⟨cvR0, a, b, c⟩
        dsimp only
        cases blockMemberCounts? nPd (cvT0 :: tail).length cs.length
            ((cvT0 :: tail).map (·.name)) ((cvR0, a, b, c) :: tail₁) 0 (cvT0 :: tail) with
        | none => rfl
        | some nIdxs =>
          dsimp only
          split
          · cases cvR0.levelParams with
            | nil =>
              cases Expr.stripPis (nPd + nIdxs.headD 0) cvT0.type with
              | none => simp only [Level.isEquiv_zero_beq_true]
              | some p =>
                rcases p with ⟨_, b2⟩
                cases b2 <;> simp only [Level.isEquiv_zero_beq_true]
            | cons elim relps =>
              dsimp only
              cases hlp : (relps == cvT0.levelParams && !cvT0.levelParams.contains elim) with
              | true =>
                simp only [↓reduceIte]
                cases Expr.stripPis (nPd + nIdxs.headD 0) cvT0.type with
                | none => simp only [Level.isEquiv_zero_beq_true]
                | some p =>
                  rcases p with ⟨_, b2⟩
                  cases b2 <;> simp only [Level.isEquiv_zero_beq_true]
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases Expr.stripPis (nPd + nIdxs.headD 0) cvT0.type with
                | none => simp only [Level.isEquiv_zero_beq_true]
                | some p =>
                  rcases p with ⟨_, b2⟩
                  cases b2 <;> simp only [Level.isEquiv_zero_beq_true]
          · rfl

theorem blockPartsPure?_eq (nPd : Nat) (block : List (ConstantInfo md)) :
    blockPartsPure? nPd block = blockParts? nPd block := by
  simp only [blockPartsPure?, blockParts?, blockShapePure?_eq]

/-- **Kernel-reducible `HashMap`-free / `FEnv`-free twin of `checkBlock`** over `SilentM`. -/
def checkBlockPure (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) : SilentM md (Env md) := do
  unless (p₀.allCtors.map (·.1.name)).Nodup ∧ p₀.memberNames.Nodup do
    throw (.invalid "")
  unless !p₀.memberNames.contains boolTrueName && !p₀.memberNames.contains boolFalseName do
    throw (.invalid "")
  let q ← PureEval.checkBlockPassPure ops env p₀ (PureEval.blockRawRecPure p₀)
  PureEval.checkBlockTailPure ops block q

/-- Exact functional equality between `checkBlockPure` and `checkBlock` on `SilentM`. -/
theorem checkBlockPure_eq (ops : (CheckerOps md) (SilentM md)) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) :
    checkBlockPure ops env block p₀ = checkBlock ops env block p₀ := by
  unfold checkBlockPure checkBlock
  refine PureEval.silent_ite_congr ?_ (fun _ => rfl)
  intro _
  refine PureEval.silent_ite_congr ?_ (fun _ => rfl)
  intro _
  rw [PureEval.blockRawRecPure_eq]
  refine PureEval.silent_bind_congr (PureEval.checkBlockPassPure_eq ..) fun q => ?_
  exact PureEval.checkBlockTailPure_eq ops block q

end Ix.Kernel
