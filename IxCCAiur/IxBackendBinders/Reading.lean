import IxBackendBinders.SharingLookup
import IxBackendBinders.Literal
import IxVM_A_Refinement.Ingress.ConvertExpr
import IxVM_A_Refinement.Endpoint.ApplicationReading
import IxCCAiur.IxVM.ApplicationReading
import IxCCAiur.IxVM.LevelReading

/-! # Reading every expression in a definition record

A successful reader lookup sees an earlier sharing entry exactly as it
was read in its own prefix. Induction on that prefix handles shared DAGs
without requiring all entries to be convertible.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Ix.Cert.BackendAgreement.Binders

open Ix.Kernel Ix.Kernel.Reader IxVM.Consistency
open IxCCAiur.IxVM Wire IxonWire WireLift

variable {e e' : Ix.Kernel.Expr .anon}

private theorem never (m m' : BinderMeta) :
    ({ m with pw := .never } : BinderMeta) = { m' with pw := .never } := by
  exact congrArg (BinderMeta.mk .never) (Subsingleton.elim m.display m'.display)

/-- Readout of the indexed wire expression before binder metadata is
supplied. The same context governs each occurrence under a binder. -/
inductive Decodes (ctx : ConvCtx) (sh : List WExpr) : Nat → WExpr → Ix.Kernel.Expr .anon → Prop where
  | leaf {cap e x} (h : ApplicationReading.Reads ctx e x) : Decodes ctx sh cap e x
  | recur {cap i us k ls} (key : idxKeyLookup ctx.recurKeysTree i = some k)
      (levels : resolveUnivIdxsTree ctx.univsTree us = some ls) :
      Decodes ctx sh cap (.recur i us) (.const k ls)
  | nat {cap i n} (value : ∀ x, convNatLit? ctx i = some x → x = .lit (.natVal n)) :
      Decodes ctx sh cap (.nat i) (.lit (.natVal n))
  | str {cap i s} (value : ∀ x, convStrLit? ctx i = some x → x = .lit (.strVal s)) :
      Decodes ctx sh cap (.str i) (.lit (.strVal s))
  | var {cap} (i : Nat) : Decodes ctx sh cap (.var i) (.bvar i)
  | prj {cap i j k w x} (key : idxKeyLookup ctx.refKeysTree i = some k) :
      Decodes ctx sh cap w x → Decodes ctx sh cap (.prj i (.prjTail j w)) (.proj k j x)
  | app {cap f a x y} : Decodes ctx sh cap f x → Decodes ctx sh cap a y → Decodes ctx sh cap (.app f a) (.app x y)
  | lam {cap t b x y} : Decodes ctx sh cap t x → Decodes ctx sh cap b y →
      Decodes ctx sh cap (.lam t b) (.lam x y .leanNever)
  | all {cap t b x y} : Decodes ctx sh cap t x → Decodes ctx sh cap b y →
      Decodes ctx sh cap (.all t b) (.forallE x y .leanNever)
  | letE {cap hdr t v b x y z} : Decodes ctx sh cap t x → Decodes ctx sh cap v y →
      Decodes ctx sh cap b z →
      Decodes ctx sh cap (.letE hdr (.letTail t (.letTail v b)))
        (.letE x y z { nonDep := wLetHdrNonDep hdr })
  | share {cap i w x} (lt : i < cap) (slot : sh[i]? = some w)
      (sub : Decodes ctx sh i w x) : Decodes ctx sh cap (.share i) x

def RootDecodes (ctx : ConvCtx) (c : Ixon.Constant) :=
  Decodes ctx (ofIxonConstant c).sharing c.sharing.size

open Ix.Cert.BackendAgreement.Sharing

variable {sh : List WExpr} {cap : Nat} {blocks : IdxBinderTree} {remap : Bool} {levels : Nat}
variable {ctx : ConvCtx} {wire : WExpr}

private theorem Decodes.plain {slots : IdxShareSlotTree} {fuel}
    (h : Decodes ctx sh cap wire e)
    (run : SlotHistory ctx blocks remap levels sh cap slots) (ok : convPlainSlotFuel slots ctx fuel wire = some e') :
    e' = e := by
  induction h generalizing slots fuel e' with
  | share lt slot _ ih =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      obtain ⟨prior, prev, eq⟩ := History.lookup run lt slot
      rw [convPlainSlotFuel, eq] at ok
      split at ok
      · rename_i read
        cases ok
        exact ih prev (fromPlain read)
      all_goals contradiction
  | leaf leaf => exact leaf.plain ok
  | var _ | lam | all =>
    cases fuel <;> simp only [convPlainSlotFuel] at ok <;> cases ok <;> rfl
  | recur key levels =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [convPlainSlotFuel, convPlainSlotColdFuel, key, levels] at ok
        cases ok; rfl
  | nat value | str value =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [convPlainSlotFuel, convPlainSlotColdFuel] at ok
        exact value _ ok
  | letE _ _ _ t v b =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [convPlainSlotFuel, convPlainSlotColdFuel] at ok
        split at ok
        · contradiction
        rename_i hty
        split at ok
        · contradiction
        rename_i hval
        split at ok
        · rename_i hbod
          cases ok
          rw [t run hty, v run hval, b run hbod]
        · contradiction
  | prj key _ ih =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [convPlainSlotFuel, convPlainSlotColdFuel, key] at ok
        split at ok
        · rename_i inner
          cases ok
          rw [ih run inner]
        · contradiction
  | app _ _ f a =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [convPlainSlotFuel] at ok
      split at ok
      · contradiction
      split at ok
      · cases ok
        exact congrArg₂ _ (f run ‹_›) (a run ‹_›)
      · contradiction

private theorem Decodes.tree {tree : IdxExprTree} {fuel}
    (h : Decodes ctx sh cap wire e)
    (run : PlainHistory ctx sh cap tree) (ok : wExprToKernelExprTreeFuel tree ctx fuel wire = some e') :
    e' = e := by
  induction h generalizing tree fuel e' with
  | share lt slot _ ih =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      obtain ⟨prior, prev, get⟩ := History.lookup run lt slot
      rw [wExprToKernelExprTreeFuel] at ok
      exact ih prev (get _ ok)
  | leaf leaf => exact leaf.tree ok
  | var _ =>
    cases fuel <;> simp only [wExprToKernelExprTreeFuel] at ok <;> cases ok ; rfl
  | recur key levels =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel, key, levels] at ok
      cases ok; rfl
  | nat value | str value =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel] at ok
      exact value _ ok
  | letE _ _ _ t v b =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel] at ok
      split at ok
      · contradiction
      rename_i hty
      split at ok
      · contradiction
      rename_i hval
      split at ok
      · rename_i hbod
        cases ok
        rw [t run hty, v run hval, b run hbod]
      · contradiction
  | prj key _ ih =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel, key] at ok
      split at ok
      · rename_i inner
        cases ok
        rw [ih run inner]
      · contradiction
  | app _ _ f a | lam _ _ f a | all _ _ f a =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      simp only [wExprToKernelExprTreeFuel] at ok
      split at ok
      · contradiction
      rename_i first
      split at ok
      · rename_i second
        cases ok
        rw [f run first, a run second]
      · contradiction

private theorem Decodes.annotated {slots : IdxShareSlotTree} {fuel nodes rest}
    (h : Decodes ctx sh cap wire e)
    (run : SlotHistory ctx blocks remap levels sh cap slots)
    (ok : annotateWExprSlotFuel ⟨slots,ctx,remap,levels⟩ fuel wire nodes = .ok e' rest) :
    e'.resetMeta = e.resetMeta := by
  induction h generalizing slots fuel e' nodes rest with
  | @share cap i w x lt slot sub ih =>
    cases fuel with
    | zero => cases ok
    | succ _ =>
      obtain ⟨prior, prev, get⟩ := History.lookup run lt slot
      have all : ConvRefs.ShareSlotAll (fun y => y.resetMeta = x.resetMeta)
          (idxShareSlotLookup slots i) := by
        rw [get]
        exact Sharing.variants (fun _ h => congrArg Ix.Kernel.Expr.resetMeta (sub.plain prev h))
          (fun _ _ h => ih prev h)
      simp only [annotateWExprSlotFuel] at ok
      cases h : idxShareSlotLookup slots i <;> rw [h] at ok all
      · cases ok
      · cases ok; exact all
      · exact ConvRefs.annotShareV0Slot_refsIn (P := fun y => y.resetMeta = x.resetMeta) all ok
      · exact ConvRefs.annotShareMultiSlot_refsIn (P := fun y => y.resetMeta = x.resetMeta) all ok
  | leaf leaf => exact congrArg Ix.Kernel.Expr.resetMeta (leaf.annotated ok).1
  | var _ =>
    cases fuel <;> simp only [annotateWExprSlotFuel] at ok <;> cases ok ; rfl
  | recur key levels =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel, key, levels] at ok
        cases ok; rfl
  | nat value | str value =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel] at ok
        split at ok
        · rename_i found
          cases ok
          exact congrArg Ix.Kernel.Expr.resetMeta (value _ found)
        · contradiction
  | letE _ _ _ t v b =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel] at ok
        split at ok
        · contradiction
        rename_i hty
        split at ok
        · contradiction
        rename_i hval
        split at ok
        · contradiction
        rename_i hbod
        cases ok
        simp only [Ix.Kernel.Expr.resetMeta, t run hty, v run hval, b run hbod]
  | prj key _ ih =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotColdFuel, key] at ok
        split at ok
        · contradiction
        rename_i inner
        cases ok
        simp only [Ix.Kernel.Expr.resetMeta, ih run inner]
  | app _ _ f a =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotAppFuel] at ok
        split at ok
        · contradiction
        rename_i first
        split at ok
        · contradiction
        rename_i second
        cases ok
        exact congrArg₂ _ (f run first) (a run second)
  | lam _ _ t b | all _ _ t b =>
    cases fuel with
    | zero => cases ok
    | succ fuel =>
      cases fuel with
      | zero => cases ok
      | succ _ =>
        simp only [annotateWExprSlotFuel, annotateWExprSlotBinderFuel] at ok
        split at ok
        · contradiction
        split at ok
        · contradiction
        split at ok
        · contradiction
        rename_i first
        split at ok
        · contradiction
        rename_i second
        cases ok
        simp only [Ix.Kernel.Expr.resetMeta, t run first, b run second]
        exact congrArg _ (never _ _)

private theorem Decodes.fallback
    (h : Decodes ctx sh sh.length wire e) (small : sh.length < 4 ^ 16)
    (ok : (convertRootUnannotFallback ctx sh wire).toExpr? = some e') :
    e'.resetMeta = e.resetMeta := by
  have run := Sharing.plain ctx small
  unfold convertRootUnannotFallback at ok
  cases sh <;> dsimp only at ok <;> split at ok <;> cases ok
  all_goals exact congrArg Ix.Kernel.Expr.resetMeta (h.tree run ‹_›)

theorem Decodes.root {r : RootConvCtx} {i}
    (h : Decodes r.actx.conv sh sh.length wire e)
    (small : sh.length < 4 ^ 16) (sharing : r.sharing = sh)
    (run : SlotHistory r.actx.conv blocks r.actx.remapLarge r.actx.indLvls sh sh.length r.actx.slots)
    (ok : (convertRootSlotCtx r i wire).toExpr? = some e') :
    e'.resetMeta = e.resetMeta := by
  subst sh
  unfold convertRootSlotCtx at ok
  repeat' split at ok
  all_goals first
    | exact h.fallback small ok
    | (cases ok; exact h.annotated run ‹_›)
    | (cases ok; exact congrArg Ix.Kernel.Expr.resetMeta (h.plain run ‹_›))

variable {c : Ixon.Constant} {t : RoleTable} {rt : WRoleTable}
    {s : ByteList} {pc : ParsedWConst}

abbrev Self := Nat → Option (ReadM (CName .anon))

def SelfKeysMatch (ctx : ConvCtx) (self : Self) : Prop :=
  ∀ i k, self i = some (.ok k) → idxKeyLookup ctx.recurKeysTree i = some k

def Dependency (t : RoleTable) (c : Ixon.Constant) (self : Self) (k : Key .anon) : Prop :=
  (∃ (i : Nat), ∃ a, c.refs[i]? = some a ∧ k = keyOf t a) ∨
    ∃ i, self i = some (.ok k)

/-- Includes slots unused by the theorem type. -/
def TablesWith (t : RoleTable) (c : Ixon.Constant) (ctx : ConvCtx)
    (param : Nat → LevelParam) : Prop :=
  (∀ (i : Nat) x, c.refs[i]? = some x →
      idxKeyLookup ctx.refKeysTree i = some (keyOf t x)) ∧
  (∀ (i : UInt64) u, (c.univs[i.toNat]?).map (convUniv param) = some u →
      idxLevelLookup ctx.univsTree i.toNat = some u)

abbrev Tables (t : RoleTable) (c : Ixon.Constant) (ctx : ConvCtx) := TablesWith t c ctx id

private theorem levelAt {param : Nat → LevelParam} {ecx : ECx .anon} {i : UInt64} {u : Ix.Kernel.Level}
    (table : TablesWith t c ctx param) (levels : ecx.univs = c.univs.map (convUniv param))
    (ok : ecx.level i = .ok u) : idxLevelLookup ctx.univsTree i.toNat = some u := by
  simp only [ECx.level, levels, Array.getElem?_map] at ok
  split at ok
  · cases ok; exact table.2 i _ (by assumption)
  cases ok

private theorem levelsAt {param : Nat → LevelParam} {ecx : ECx .anon} {is : List UInt64}
    {us : List Ix.Kernel.Level} (table : TablesWith t c ctx param)
    (levels : ecx.univs = c.univs.map (convUniv param))
    (ok : is.mapM ecx.level = .ok us) :
    resolveUnivIdxsTree ctx.univsTree (natListOfUInt64List is) = some us := by
  induction is generalizing us with
  | nil => cases ok; rfl
  | cons i rest ih =>
    rw [List.mapM_cons] at ok
    cases one : ecx.level i with
    | error => rw [one] at ok; cases ok
    | ok u =>
      rw [one] at ok
      cases more : rest.mapM ecx.level with
      | error => rw [more] at ok; cases ok
      | ok tail =>
        rw [more] at ok
        cases ok
        rw [natListOfUInt64List, resolveUnivIdxsTree, levelAt table levels one, ih more]

private theorem read_bind {α β} {x : ReadM α} {k : α → ReadM β} {r : β}
    (h : (x >>= k) = .ok r) : ∃ v, x = .ok v ∧ k v = .ok r := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem header (nonDep : Bool) (mode : Ixon.LetMode) :
    wLetHdrNonDep ((if nonDep then 1 else 0) + 2 * mode.toCode.toNat) = nonDep := by
  cases mode with
  | borrow => cases nonDep <;> rfl
  | value m => cases nonDep <;> cases m <;> rfl

private theorem readPrefix {src : Ixon.Expr} {param : Nat → LevelParam}
    {blob : _root_.Address → Option ByteArray}
    {self : Nat → Option (ReadM (CName .anon))}
    (checked : t.check = .ok ())
    (read : let ecx := (exprReader t blob c param self).ecx
      convExpr ecx (IxVM.Refinement.Ingress.buildShareTbl ecx (c.sharing.toList.take cap)) src = .ok e)
    (table : TablesWith t c ctx param) (selfKeys : SelfKeysMatch ctx self)
    (literals : Ix.Cert.BackendAgreement.Literal.Aligned c ctx blob) :
    e.RefsIn (Dependency t c self) ∧ Decodes ctx (ofIxonConstant c).sharing cap (ofIxonExpr src) e := by
  dsimp only at read
  induction cap using Nat.strong_induction_on generalizing src e with
  | h cap prefixIH =>
  induction src generalizing e with
  | ref i us =>
    let mr := exprReader t blob c param self
    rw [convExpr] at read
    cases dep : c.refs[i.toNat]? with
    | none =>
      simp only [exprReader, ECx.keyAt, MemberReader.mk'_ecx_src, dep] at read
      cases read
    | some a =>
      have key : mr.ecx.keyAt i = .ok (keyOf t a) := by
        simp only [mr, exprReader, ECx.keyAt, MemberReader.mk'_ecx_src, MemberReader.mk'_ecx_cx, dep]
        exact readCtx_keyAt checked blob a
      rw [show (exprReader t blob c param self).ecx.keyAt i = _ from key] at read
      cases values : (exprReader t blob c param self).ecx.levels us with
      | error => rw [values] at read; cases read
      | ok vs =>
        rw [values] at read
        cases read
        rw [ofIxonExpr]
        exact ⟨.inl ⟨i.toNat, _, dep, rfl⟩, .leaf (.ref (table.1 _ _ dep) (levelsAt table rfl values))⟩
  | sort i =>
    rw [convExpr] at read
    cases level : (exprReader t blob c param self).ecx.level i with
    | error => rw [level] at read; cases read
    | ok u =>
      rw [level] at read
      cases read
      rw [ofIxonExpr]
      exact ⟨trivial, .leaf (.sort (levelAt table rfl level))⟩
  | recur i us =>
    rw [convExpr] at read
    let ecx := (exprReader t blob c param self).ecx
    have fs : ecx.self = self := rfl
    rw [show (exprReader t blob c param self).ecx.self = self from fs] at read
    split at read
    · rename_i lookup found
      obtain ⟨_, key, read⟩ := read_bind read
      obtain ⟨_, ls, read⟩ := read_bind read
      cases read
      rw [key] at found
      rw [ofIxonExpr]
      refine ⟨.inr ⟨_, found⟩, .recur (selfKeys _ _ found) ?_⟩
      exact levelsAt (ecx := ecx) (is := us.toList) table rfl ls
    · cases read
  | nat i =>
    rw [convExpr] at read
    obtain ⟨_, value, read⟩ := read_bind read
    cases read
    rw [ofIxonExpr]
    exact ⟨trivial, .nat (fun _ => literals.nat (t := t) (self := self) value)⟩
  | str i =>
    rw [convExpr] at read
    obtain ⟨_, got, read⟩ := read_bind read
    split at read
    · rename_i value
      cases read
      rw [ofIxonExpr]
      exact ⟨trivial, .str (fun _ => literals.str (t := t) (self := self) got value)⟩
    · cases read
  | share i =>
    rw [convExpr] at read
    split at read
    · rename_i value found
      have valid := (Array.getElem?_eq_some_iff.mp found).1
      rw [IxVM.Refinement.Ingress.buildShareTbl_size, List.length_take] at valid
      have lt : i.toNat < cap := by omega
      have slot := List.getElem?_eq_getElem (l := c.sharing.toList)
        (show i.toNat < c.sharing.toList.length by omega)
      rw [IxVM.Refinement.Ingress.buildShareTbl_take_getElem? _ _ lt slot] at found
      cases Option.some.inj found
      obtain ⟨deps, dec⟩ := prefixIH i.toNat lt read
      rw [ofIxonExpr]
      refine ⟨deps, .share lt ?_ dec⟩
      simp only [ofIxonConstant, List.getElem?_map, slot, Option.map_some]
    · cases read
  | letE nonDep mode _ _ _ t v b =>
    rw [convExpr] at read
    obtain ⟨_, ht, read⟩ := read_bind read
    obtain ⟨_, hv, read⟩ := read_bind read
    obtain ⟨_, hb, read⟩ := read_bind read
    cases read
    obtain ⟨dt, rt⟩ := t ht
    obtain ⟨dv, rv⟩ := v hv
    obtain ⟨db, rb⟩ := b hb
    rw [ofIxonExpr]
    refine ⟨⟨dt, dv, db⟩, ?_⟩
    simpa only [header] using Decodes.letE
      (hdr := (if nonDep then 1 else 0) + 2 * mode.toCode.toNat) rt rv rb
  | var i =>
    simp only [convExpr, Ix.Kernel.Expr.mkBvar_eq] at read
    cases read
    rw [ofIxonExpr]
    exact ⟨trivial, .var _⟩
  | prj i j _ ih =>
    simp only [convExpr] at read
    obtain ⟨_, hk, read⟩ := read_bind read
    obtain ⟨_, he, read⟩ := read_bind read
    cases read
    obtain ⟨deps, dec⟩ := ih he
    cases dep : c.refs[i.toNat]? with
    | none =>
      simp only [exprReader, ECx.keyAt, MemberReader.mk'_ecx_src, dep] at hk
      cases hk
    | some a =>
      simp only [exprReader, ECx.keyAt, MemberReader.mk'_ecx_src, MemberReader.mk'_ecx_cx, dep] at hk
      cases Except.ok.inj (hk.symm.trans (readCtx_keyAt checked blob a))
      rw [ofIxonExpr]
      exact ⟨deps, .prj (table.1 _ _ dep) dec⟩
  | app _ _ f a | lam _ _ f a | all _ _ f a =>
    simp only [convExpr] at read
    obtain ⟨_, hf, read⟩ := read_bind read
    obtain ⟨_, ha, read⟩ := read_bind read
    cases read
    obtain ⟨keysF, decF⟩ := f hf
    obtain ⟨keysA, decA⟩ := a ha
    rw [ofIxonExpr]
    refine ⟨⟨keysF, keysA⟩, ?_⟩
    first | exact .app decF decA | exact .lam decF decA | exact .all decF decA

theorem readRootWith {src : Ixon.Expr} {param : Nat → LevelParam}
    {blob : _root_.Address → Option ByteArray}
    {self : Nat → Option (ReadM (CName .anon))}
    (checked : t.check = .ok ())
    (read : (exprReader t blob c param self).read src = .ok e)
    (table : TablesWith t c ctx param) (selfKeys : SelfKeysMatch ctx self)
    (literals : Ix.Cert.BackendAgreement.Literal.Aligned c ctx blob) :
    e.RefsIn (Dependency t c self) ∧ RootDecodes ctx c (ofIxonExpr src) e := by
  apply readPrefix (blob := blob) (self := self) checked _ table selfKeys literals
  rw [MemberReader.read] at read
  have tbl := (IxVM.Refinement.Ingress.memberReader_mk'_eq (readCtx t blob) c param self).2
  rw [show (exprReader t blob c param self).tbl = _ from tbl] at read
  dsimp only
  rw [show c.sharing.size = c.sharing.toList.length from Array.length_toList.symm, List.take_length]
  exact read

theorem readRoot {src : Ixon.Expr}
    {blob : _root_.Address → Option ByteArray}
    {self : Nat → Option (ReadM (CName .anon))}
    (checked : t.check = .ok ())
    (read : (exprReader t blob c id self).read src = .ok e)
    (table : Tables t c ctx) (selfKeys : SelfKeysMatch ctx self)
    (literals : Ix.Cert.BackendAgreement.Literal.Aligned c ctx blob)
    (univs : ctx.univsTree = buildIdxLevelTree (mapWUnivs (ofIxonConstant c).univs))
    (parse : parseWConstantWithRefs s = some pc) (bytes : ByteListOk s)
    (projected : ofIxonConstant c = pc.c) :
    e.RefsIn (Dependency t c self) ∧ RootDecodes ctx c (ofIxonExpr src) e := by
  exact readRootWith checked read ⟨table.1, fun _ _ h => by
    rw [univs]; exact LevelReading.lookup bytes parse projected h⟩ selfKeys literals

def RootTables (r : RootConvCtx) (c : Ixon.Constant) :=
  r = mkRootConvCtx r.actx.conv (ofIxonConstant c).binders false 0 (ofIxonConstant c).sharing

theorem RootDecodes.exact {r : RootConvCtx} {i}
    (h : RootDecodes r.actx.conv c wire e) (table : RootTables r c)
    (small : (ofIxonConstant c).sharing.length < 4 ^ 16)
    (ok : (convertRootSlotCtx r i wire).toExpr? = some e') :
    e'.resetMeta = e.resetMeta := by
  let wc := ofIxonConstant c
  have size : wc.sharing.length = c.sharing.size := by simp [wc, ofIxonConstant]
  unfold RootDecodes at h
  rw [← size] at h
  have slots := Sharing.slots r.actx.conv (buildBinderTables wc.binders).sharedTree false 0 small
  rw [show r = _ from table] at ok
  refine Decodes.root (r := mkRootConvCtx r.actx.conv wc.binders false 0 wc.sharing) (blocks := (buildBinderTables wc.binders).sharedTree) h small rfl ?_ ok
  change SlotHistory r.actx.conv _ false 0 wc.sharing wc.sharing.length
    (match wc.sharing with
    | [] => .empty
    | _ :: _ => buildShareSlotTreeAux r.actx.conv (buildBinderTables wc.binders).sharedTree
        false 0 0 0 .q0 emptyShareSlot4 .empty wc.sharing)
  change SlotHistory r.actx.conv _ false 0 wc.sharing wc.sharing.length _ at slots
  cases eq : wc.sharing <;> rw [eq] at slots <;> exact slots

end Ix.Cert.BackendAgreement.Binders
