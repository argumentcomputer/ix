module
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import all Init.Util
import all Ix.Common
import all Ix.Environment
import all IxCK.Kernel.Key
public import Ix.Ixon
public import Ix.Compile.Parallel
public import Ix.LeanIngress
public import Ix.Compile.ExactKey
public import Ix.RoleEvidence
public import Ix.Address.Admission
public import Ix.GraphM
public import Ix.KernelCheck.CachedEntryAnon
public import IxCK.Kernel.Admission
public import IxCK.Kernel.Verify.Rename.Basic

public section

/-!
# Live R56 certification checks (`Ix.CompileM.LiveChecks`)

Pure, total definitions executed live inside `Ix.CompileM.compileAndFinalize`
(re-exported by `Ix.CompileCertified`), split out into a narrow-import module so
they elaborate in parallel with the compiler front end, typing, and annotator.
-/

namespace Ix.CompileM

/-- Whether `lc'` preserves the serialized bytes and decoded record of `lc`.
Identical uncached windows compare backing buffers directly without re-parsing;
all other representations compare both `rawBytes` and `get?`. -/
@[expose] def lazyConstantPreserved (lc lc' : Ixon.LazyConstant) : Bool :=
  if lc.off == lc'.off && lc.len == lc'.len &&
     lc.cache.isNone && lc'.cache.isNone &&
     lc.buf == lc'.buf then
    true
  else
    lc.rawBytes == lc'.rawBytes && lc.get? == lc'.get?

private theorem byteArray_beq_eq_ix (a b : ByteArray) :
    ByteArray.beq a b = (a == b) := by
  rcases a with ⟨ad⟩; rcases b with ⟨bd⟩; rfl

@[expose, inline] def optByteArrayBeq (x : Option ByteArray) (b : ByteArray) : Bool :=
  match x with
  | some a => ByteArray.beq a b
  | none => false

private theorem optByteArrayBeq_eq (x : Option ByteArray) (b : ByteArray) :
    optByteArrayBeq x b = (x == some b) := by
  cases x with
  | none => rfl
  | some a => exact byteArray_beq_eq_ix a b

/-- Zero-copy `lazyConstantPreserved`: uses `withPtrEq` + `ByteArray.beq` (`lean_sarray_dec_eq`)
instead of `instBEqByteArray_ix.beq` (which unpacked `.data` into boxed `Array UInt8` copies!)
(`lazyConstantPreserved_eq_fast`). -/
@[expose] def lazyConstantPreservedFast (lc lc' : Ixon.LazyConstant) : Bool :=
  if lc.off == lc'.off && lc.len == lc'.len &&
     lc.cache.isNone && lc'.cache.isNone &&
     withPtrEq lc.buf lc'.buf (fun _ => ByteArray.beq lc.buf lc'.buf)
       (fun h => by rw [h]; exact beq_self_eq_true lc'.buf.data) then
    true
  else
    ByteArray.beq lc.rawBytes lc'.rawBytes && lc.get? == lc'.get?

@[csimp] theorem lazyConstantPreserved_eq_fast :
    @lazyConstantPreserved = @lazyConstantPreservedFast := by
  funext lc lc'
  unfold lazyConstantPreserved lazyConstantPreservedFast
  show (if lc.off == lc'.off && lc.len == lc'.len &&
      lc.cache.isNone && lc'.cache.isNone &&
      lc.buf == lc'.buf then true
    else lc.rawBytes == lc'.rawBytes && lc.get? == lc'.get?) =
    (if lc.off == lc'.off && lc.len == lc'.len &&
      lc.cache.isNone && lc'.cache.isNone &&
      ByteArray.beq lc.buf lc'.buf then true
    else ByteArray.beq lc.rawBytes lc'.rawBytes && lc.get? == lc'.get?)
  simp only [byteArray_beq_eq_ix]

/-- Whether `artifact` preserves every constant (address, raw bytes, and decoded
record), blob, reducibility hint, root (`main`), assumption set, and existing
role binding of `ixe`. Applies to both finalized and `--anon`-stripped
artifacts. -/
@[expose] def finalizedExtendsAnon (ixe artifact : Ixon.Env) : Bool :=
  (ixe.consts.toList.all fun (a, lc) =>
    match artifact.consts.get? a with
    | some lc' => lazyConstantPreserved lc lc'
    | none => false) &&
  (ixe.blobs.toList.all fun (a, b) => artifact.blobs.get? a == some b) &&
  (ixe.anonHints.toList.all fun (a, h) => artifact.anonHints.get? a == some h) &&
  (artifact.main == ixe.main) &&
  (ixe.assumptions.toList.all fun a => artifact.assumptions.contains a) &&
  (artifact.assumptions.toList.all fun a => ixe.assumptions.contains a) &&
  (match ixe.roleBinding with
   | none => true
   | some b => artifact.roleBinding == some b)

private theorem task_get_spawn_cc {α : Type} (fn : Unit → α) (prio : Task.Priority) :
    (Task.spawn fn prio).get = fn () := rfl

private theorem array_all_flatten_cc {α : Type} (p : α → Bool) (xss : Array (Array α)) :
    xss.flatten.all p = xss.all (fun xs => xs.all p) := by
  cases h : xss.all (fun xs => xs.all p) with
  | true =>
    rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro x hx
    rw [Array.mem_flatten] at hx
    obtain ⟨xs, hxs, hx⟩ := hx
    exact (Array.all_eq_true_iff_forall_mem.mp (h xs hxs)) x hx
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hall : xss.all (fun xs => xs.all p) = true := by
      rw [Array.all_eq_true_iff_forall_mem]
      intro xs hxs
      rw [Array.all_eq_true_iff_forall_mem]
      intro x hx
      exact (Array.all_eq_true_iff_forall_mem.mp ht) x (Array.mem_flatten.mpr ⟨xs, hxs, hx⟩)
    rw [hall] at h; cases h

/-- Parallel `xs.toList.all p` evaluated on `width` contiguous chunks. -/
@[expose] def parAll {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) : Bool :=
  let width := max 1 width
  let n := xs.size
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  let tasks := (Array.range chunks).map fun c =>
    Task.spawn fun _ => (xs.extract (c * size) ((c + 1) * size)).all p
  tasks.all (·.get)

private theorem parAll_eq_array {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) :
    parAll width p xs = xs.all p := by
  unfold parAll
  dsimp only
  have hw : 0 < max 1 width := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 width)
  have hcover := Ix.Compile.Parallel.chunks_cover xs.size (max 1 width) hw
  have hflat := Ix.Compile.Parallel.slices_flatten xs ((xs.size + max 1 width - 1) / max 1 width)
    (if ((xs.size + max 1 width - 1) / max 1 width == 0) = true then 0
     else (xs.size + (xs.size + max 1 width - 1) / max 1 width - 1) / ((xs.size + max 1 width - 1) / max 1 width))
  rw [Array.extract_eq_self_of_le hcover] at hflat
  conv => rhs; rw [← hflat, array_all_flatten_cc]
  simp only [Array.all_map, Function.comp_def, task_get_spawn_cc]

private theorem parAll_eq_toList {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) :
    parAll width p xs = xs.toList.all p := by
  rw [parAll_eq_array]
  cases h : xs.toList.all p with
  | true =>
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    exact List.all_eq_true.mp h x (Array.mem_toList_iff.mpr hx)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hl : xs.toList.all p = true := List.all_eq_true.mpr fun x hx =>
      (Array.all_eq_true_iff_forall_mem.mp ht) x (Array.mem_toList_iff.mp hx)
    rw [hl] at h; cases h

private theorem parAll_hashMap_eq_toList {α β : Type} [BEq α] [Hashable α]
    (width : Nat) (p : α × β → Bool) (m : Std.HashMap α β) :
    parAll width p m.toArray = m.toList.all p := by
  rw [parAll_eq_toList, ← Std.HashMap.toArray_toList, List.toList_toArray]

/-- Parallel `finalizedExtendsAnon` (`finalizedExtendsAnon_eq_par`). -/
@[expose] def finalizedExtendsAnonPar (ixe artifact : Ixon.Env) : Bool :=
  let constsTask := Task.spawn fun _ =>
    parAll 256 (fun (a, lc) =>
      match artifact.consts.get? a with
      | some lc' => lazyConstantPreserved lc lc'
      | none => false) ixe.consts.toArray
  let blobsTask := Task.spawn fun _ =>
    parAll 64 (fun (a, b) => optByteArrayBeq (artifact.blobs.get? a) b) ixe.blobs.toArray
  let hintsTask := Task.spawn fun _ =>
    parAll 64 (fun (a, h) => artifact.anonHints.get? a == some h) ixe.anonHints.toArray
  let rest :=
    (artifact.main == ixe.main) &&
    (ixe.assumptions.toList.all fun a => artifact.assumptions.contains a) &&
    (artifact.assumptions.toList.all fun a => ixe.assumptions.contains a) &&
    (match ixe.roleBinding with
     | none => true
     | some b => artifact.roleBinding == some b)
  constsTask.get && blobsTask.get && hintsTask.get && rest

@[csimp] theorem finalizedExtendsAnon_eq_par : @finalizedExtendsAnon = @finalizedExtendsAnonPar := by
  funext ixe artifact
  unfold finalizedExtendsAnon finalizedExtendsAnonPar
  simp only [task_get_spawn_cc, parAll_hashMap_eq_toList, optByteArrayBeq_eq, Bool.and_assoc]

/-- Whether `artifact` extends `ixe` while preserving every constant, blob,
reducibility hint, root (`main`), assumption set, existing role binding, and
every published entry's exact name and address in `named` (without altering
published addresses). For `--anon`-stripped artifacts, use
`finalizedExtendsAnon`. -/
@[expose] def finalizedExtends (ixe artifact : Ixon.Env) : Bool :=
  finalizedExtendsAnon ixe artifact &&
  (ixe.named.toList.all fun (n, d) =>
    match artifact.named.getKey? n, artifact.named.get? n with
    | some k, some d' => Ix.Name.beqRaw k n && d'.addr == d.addr
    | _, _ => false)

/-- Parallel `finalizedExtends` (`finalizedExtends_eq_par`). -/
@[expose] def finalizedExtendsPar (ixe artifact : Ixon.Env) : Bool :=
  let namedTask := Task.spawn fun _ =>
    parAll 64 (fun (n, d) =>
      match artifact.named.getKey? n, artifact.named.get? n with
      | some k, some d' => Ix.Name.beqRaw k n && d'.addr == d.addr
      | _, _ => false) ixe.named.toArray
  finalizedExtendsAnon ixe artifact && namedTask.get

@[csimp] theorem finalizedExtends_eq_par : @finalizedExtends = @finalizedExtendsPar := by
  funext ixe artifact
  unfold finalizedExtends finalizedExtendsPar
  simp only [task_get_spawn_cc, parAll_hashMap_eq_toList]

/-! ## Live R56 certification checks (`module`-visible mirror of `Ix.Cert.*`)

`Ix.CompileCertified` is a `module` file (required by all CLI callers), whereas
`Ix.Cert.CompileCorrect` and `Ix.Cert.RoleClosure` are non-`module` proof files.
These pure, total definitions execute the exact same boolean/except checks live
inside `compileAndFinalize`, and `Ix.Cert.CompileWritten` proves their exact
equality with `Ix.Cert.artifactCheck`, `Ix.Cert.RoleClosure.roleEvidenceCheck`,
`Ix.Cert.aliasFiberAuditCheck`, and `Ix.Cert.finalizeExtendsCheck`. -/

namespace LiveChecks

open Ix.Kernel Ix.Kernel.Reader

@[expose] def recordAt (ixe : Ixon.Env) (a : Address) : Option Ixon.Constant :=
  (ixe.consts.get? a).bind (·.get?)

@[expose] def ownerOf (a : Address) (c : Ixon.Constant) : Address :=
  match c.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => a

@[expose] def keyRoles {md : Ix.Kernel.Mode} (ks : List (Ix.Kernel.Key md)) : List Ix.Kernel.Role :=
  ks.filterMap fun
    | .role r => some r
    | _ => none

@[expose] def groundRoles (r : Ix.Kernel.Role) : List Ix.Kernel.Role :=
  let k : Ix.Kernel.Key .anon := Ix.Kernel.roleKey r
  if Ix.Kernel.natOpNames.contains k || Ix.Kernel.natDivModNames.contains k then
    keyRoles (Ix.Kernel.natOpDeps k)
  else []

@[expose] def literalRoles (c : Ixon.Constant) : List Ix.Kernel.Role :=
  let kinds := Ix.Kernel.Reader.literalKinds c
  keyRoles (if kinds.2 then (Ix.Kernel.Reader.strLitSupportNames : List (Ix.Kernel.Key .anon))
    else if kinds.1 then Ix.Kernel.Reader.natLitSupportNames else [])

@[expose] def storedRecords (ixe : Ixon.Env) : Array (Address × Ixon.Constant) :=
  ixe.consts.toArray.filterMap fun (a, lc) => lc.get?.map (a, ·)

@[expose] def artifactRecIndex (ixe : Ixon.Env) : Ix.Kernel.Reader.RecIndex :=
  Ix.Kernel.Reader.buildIndex (recordAt ixe) (storedRecords ixe)

@[expose] def projAtOf (ixe : Ixon.Env) : Std.HashMap (Ix.Kernel.ConstRef Address) Address :=
  ixe.consts.fold (init := {}) fun m a lc =>
    match lc.get? with
    | some c =>
      match c.info with
      | .dPrj p => m.insert (.member p.block p.idx.toNat) a
      | _ => m
    | none => m

@[expose] def nameEq : Ix.Name → Ix.Name → Bool
  | .anonymous h, .anonymous h' => h == h'
  | .str p s h, .str p' s' h' => h == h' && s == s' && nameEq p p'
  | .num p i h, .num p' i' h' => h == h' && i == i' && nameEq p p'
  | _, _ => false

@[expose] def refsOf (ci : Ix.ConstantInfo) : Ix.Set Ix.Name :=
  (Ix.GraphM.run { consts := {} } .init (Ix.graphConst ci)).1

@[expose] def hasStrLit : Ix.Expr → Bool
  | .lit (.strVal _) _ => true
  | .app f a _ => hasStrLit f || hasStrLit a
  | .lam _ t b _ _ | .forallE _ t b _ _ => hasStrLit t || hasStrLit b
  | .letE _ t v b _ _ => hasStrLit t || hasStrLit v || hasStrLit b
  | .mdata _ e _ | .proj _ _ e _ => hasStrLit e
  | _ => false

@[expose] def hasStrLitGo (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey) :
    Bool × Std.HashSet Ix.Compile.ExactKey.ExprKey :=
  match e with
  | .lit (.strVal _) _ => (true, seen)
  | .app f a _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo f seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo a r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .lam _ t b _ _ | .forallE _ t b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo b r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .letE _ t v b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo v r1.2
        if r2.1 then (true, r2.2)
        else
          let r3 := hasStrLitGo b r2.2
          if r3.1 then (true, r3.2) else (false, r3.2.insert ⟨e⟩)
  | .mdata _ x _ | .proj _ _ x _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo x seen
      if r1.1 then (true, r1.2) else (false, r1.2.insert ⟨e⟩)
  | _ => (false, seen)

private theorem hasStrLitGo_spec (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey)
    (hseen : ∀ x, seen.contains ⟨x⟩ = true → hasStrLit x = false) :
    (hasStrLitGo e seen).1 = hasStrLit e ∧
    (∀ x, (hasStrLitGo e seen).2.contains ⟨x⟩ = true → hasStrLit x = false) := by
  induction e generalizing seen with
  | lit l _ => cases l <;> exact ⟨rfl, hseen⟩
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ => exact ⟨rfl, hseen⟩
  | app f a h ihf iha =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hf1, hf2⟩ := ihf seen hseen
      split
      · rename_i h1
        have hfTrue : hasStrLit f = true := hf1.symm.trans h1
        exact ⟨by rw [hasStrLit, hfTrue]; rfl, hf2⟩
      · rename_i h1
        have hfFalse : hasStrLit f = false := Bool.eq_false_iff.mpr (hf1 ▸ h1)
        have ⟨ha1, ha2⟩ := iha (hasStrLitGo f seen).2 hf2
        split
        · rename_i h2
          have haTrue : hasStrLit a = true := ha1.symm.trans h2
          exact ⟨by rw [hasStrLit, hfFalse, haTrue]; rfl, ha2⟩
        · rename_i h2
          have haFalse : hasStrLit a = false := Bool.eq_false_iff.mpr (ha1 ▸ h2)
          have heFalse : hasStrLit (.app f a h) = false := by rw [hasStrLit, hfFalse, haFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact ha2 x hold
  | lam n t b bi h iht ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasStrLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasStrLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hb1, hb2⟩ := ihb (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          have hbTrue : hasStrLit b = true := hb1.symm.trans h2
          exact ⟨by rw [hasStrLit, htFalse, hbTrue]; rfl, hb2⟩
        · rename_i h2
          have hbFalse : hasStrLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h2)
          have heFalse : hasStrLit (.lam n t b bi h) = false := by rw [hasStrLit, htFalse, hbFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | forallE n t b bi h iht ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasStrLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasStrLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hb1, hb2⟩ := ihb (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          have hbTrue : hasStrLit b = true := hb1.symm.trans h2
          exact ⟨by rw [hasStrLit, htFalse, hbTrue]; rfl, hb2⟩
        · rename_i h2
          have hbFalse : hasStrLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h2)
          have heFalse : hasStrLit (.forallE n t b bi h) = false := by rw [hasStrLit, htFalse, hbFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | letE n t v b nd h iht ihv ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasStrLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasStrLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hv1, hv2⟩ := ihv (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          have hvTrue : hasStrLit v = true := hv1.symm.trans h2
          exact ⟨by rw [hasStrLit, htFalse, hvTrue]; rfl, hv2⟩
        · rename_i h2
          have hvFalse : hasStrLit v = false := Bool.eq_false_iff.mpr (hv1 ▸ h2)
          have ⟨hb1, hb2⟩ := ihb (hasStrLitGo v (hasStrLitGo t seen).2).2 hv2
          split
          · rename_i h3
            have hbTrue : hasStrLit b = true := hb1.symm.trans h3
            exact ⟨by rw [hasStrLit, htFalse, hvFalse, hbTrue]; rfl, hb2⟩
          · rename_i h3
            have hbFalse : hasStrLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h3)
            have heFalse : hasStrLit (.letE n t v b nd h) = false := by
              rw [hasStrLit, htFalse, hvFalse, hbFalse]; rfl
            refine ⟨heFalse.symm, fun x hx => ?_⟩
            rw [Std.HashSet.contains_insert] at hx
            rcases (Bool.or_eq_true _ _).mp hx with heq | hold
            · cases (eq_of_beq heq); exact heFalse
            · exact hb2 x hold
  | mdata md x h ihx =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        have hxTrue : hasStrLit x = true := hx1.symm.trans h1
        exact ⟨by rw [hasStrLit, hxTrue], hx2⟩
      · rename_i h1
        have hxFalse : hasStrLit x = false := Bool.eq_false_iff.mpr (hx1 ▸ h1)
        have heFalse : hasStrLit (.mdata md x h) = false := by rw [hasStrLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases (Bool.or_eq_true _ _).mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold
  | proj n i x h ihx =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        have hxTrue : hasStrLit x = true := hx1.symm.trans h1
        exact ⟨by rw [hasStrLit, hxTrue], hx2⟩
      · rename_i h1
        have hxFalse : hasStrLit x = false := Bool.eq_false_iff.mpr (hx1 ▸ h1)
        have heFalse : hasStrLit (.proj n i x h) = false := by rw [hasStrLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases (Bool.or_eq_true _ _).mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold

@[expose] def hasStrLitFast (e : Ix.Expr) : Bool :=
  (hasStrLitGo e {}).1

@[csimp] theorem hasStrLit_eq_fast : @hasStrLit = @hasStrLitFast := by
  funext e
  exact ((hasStrLitGo_spec e {} (by intro x hx; simp at hx)).1).symm

@[expose] def hasNatLit : Ix.Expr → Bool
  | .lit (.natVal _) _ => true
  | .app f a _ => hasNatLit f || hasNatLit a
  | .lam _ t b _ _ | .forallE _ t b _ _ => hasNatLit t || hasNatLit b
  | .letE _ t v b _ _ => hasNatLit t || hasNatLit v || hasNatLit b
  | .mdata _ e _ | .proj _ _ e _ => hasNatLit e
  | _ => false

@[expose] def hasNatLitGo (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey) :
    Bool × Std.HashSet Ix.Compile.ExactKey.ExprKey :=
  match e with
  | .lit (.natVal _) _ => (true, seen)
  | .app f a _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo f seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo a r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .lam _ t b _ _ | .forallE _ t b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo b r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .letE _ t v b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo v r1.2
        if r2.1 then (true, r2.2)
        else
          let r3 := hasNatLitGo b r2.2
          if r3.1 then (true, r3.2) else (false, r3.2.insert ⟨e⟩)
  | .mdata _ x _ | .proj _ _ x _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo x seen
      if r1.1 then (true, r1.2) else (false, r1.2.insert ⟨e⟩)
  | _ => (false, seen)

private theorem hasNatLitGo_spec (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey)
    (hseen : ∀ x, seen.contains ⟨x⟩ = true → hasNatLit x = false) :
    (hasNatLitGo e seen).1 = hasNatLit e ∧
    (∀ x, (hasNatLitGo e seen).2.contains ⟨x⟩ = true → hasNatLit x = false) := by
  induction e generalizing seen with
  | lit l _ => cases l <;> exact ⟨rfl, hseen⟩
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ => exact ⟨rfl, hseen⟩
  | app f a h ihf iha =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hf1, hf2⟩ := ihf seen hseen
      split
      · rename_i h1
        have hfTrue : hasNatLit f = true := hf1.symm.trans h1
        exact ⟨by rw [hasNatLit, hfTrue]; rfl, hf2⟩
      · rename_i h1
        have hfFalse : hasNatLit f = false := Bool.eq_false_iff.mpr (hf1 ▸ h1)
        have ⟨ha1, ha2⟩ := iha (hasNatLitGo f seen).2 hf2
        split
        · rename_i h2
          have haTrue : hasNatLit a = true := ha1.symm.trans h2
          exact ⟨by rw [hasNatLit, hfFalse, haTrue]; rfl, ha2⟩
        · rename_i h2
          have haFalse : hasNatLit a = false := Bool.eq_false_iff.mpr (ha1 ▸ h2)
          have heFalse : hasNatLit (.app f a h) = false := by rw [hasNatLit, hfFalse, haFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact ha2 x hold
  | lam n t b bi h iht ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasNatLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasNatLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hb1, hb2⟩ := ihb (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          have hbTrue : hasNatLit b = true := hb1.symm.trans h2
          exact ⟨by rw [hasNatLit, htFalse, hbTrue]; rfl, hb2⟩
        · rename_i h2
          have hbFalse : hasNatLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h2)
          have heFalse : hasNatLit (.lam n t b bi h) = false := by rw [hasNatLit, htFalse, hbFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | forallE n t b bi h iht ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasNatLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasNatLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hb1, hb2⟩ := ihb (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          have hbTrue : hasNatLit b = true := hb1.symm.trans h2
          exact ⟨by rw [hasNatLit, htFalse, hbTrue]; rfl, hb2⟩
        · rename_i h2
          have hbFalse : hasNatLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h2)
          have heFalse : hasNatLit (.forallE n t b bi h) = false := by rw [hasNatLit, htFalse, hbFalse]; rfl
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases (Bool.or_eq_true _ _).mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | letE n t v b nd h iht ihv ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        have htTrue : hasNatLit t = true := ht1.symm.trans h1
        exact ⟨by rw [hasNatLit, htTrue]; rfl, ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := Bool.eq_false_iff.mpr (ht1 ▸ h1)
        have ⟨hv1, hv2⟩ := ihv (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          have hvTrue : hasNatLit v = true := hv1.symm.trans h2
          exact ⟨by rw [hasNatLit, htFalse, hvTrue]; rfl, hv2⟩
        · rename_i h2
          have hvFalse : hasNatLit v = false := Bool.eq_false_iff.mpr (hv1 ▸ h2)
          have ⟨hb1, hb2⟩ := ihb (hasNatLitGo v (hasNatLitGo t seen).2).2 hv2
          split
          · rename_i h3
            have hbTrue : hasNatLit b = true := hb1.symm.trans h3
            exact ⟨by rw [hasNatLit, htFalse, hvFalse, hbTrue]; rfl, hb2⟩
          · rename_i h3
            have hbFalse : hasNatLit b = false := Bool.eq_false_iff.mpr (hb1 ▸ h3)
            have heFalse : hasNatLit (.letE n t v b nd h) = false := by
              rw [hasNatLit, htFalse, hvFalse, hbFalse]; rfl
            refine ⟨heFalse.symm, fun x hx => ?_⟩
            rw [Std.HashSet.contains_insert] at hx
            rcases (Bool.or_eq_true _ _).mp hx with heq | hold
            · cases (eq_of_beq heq); exact heFalse
            · exact hb2 x hold
  | mdata md x h ihx =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        have hxTrue : hasNatLit x = true := hx1.symm.trans h1
        exact ⟨by rw [hasNatLit, hxTrue], hx2⟩
      · rename_i h1
        have hxFalse : hasNatLit x = false := Bool.eq_false_iff.mpr (hx1 ▸ h1)
        have heFalse : hasNatLit (.mdata md x h) = false := by rw [hasNatLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases (Bool.or_eq_true _ _).mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold
  | proj n i x h ihx =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        have hxTrue : hasNatLit x = true := hx1.symm.trans h1
        exact ⟨by rw [hasNatLit, hxTrue], hx2⟩
      · rename_i h1
        have hxFalse : hasNatLit x = false := Bool.eq_false_iff.mpr (hx1 ▸ h1)
        have heFalse : hasNatLit (.proj n i x h) = false := by rw [hasNatLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases (Bool.or_eq_true _ _).mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold

@[expose] def hasNatLitFast (e : Ix.Expr) : Bool :=
  (hasNatLitGo e {}).1

@[csimp] theorem hasNatLit_eq_fast : @hasNatLit = @hasNatLitFast := by
  funext e
  exact ((hasNatLitGo_spec e {} (by intro x hx; simp at hx)).1).symm

@[expose] def termsOf : Ix.ConstantInfo → List Ix.Expr
  | .defnInfo v => [v.cnst.type, v.value]
  | .thmInfo v => [v.cnst.type, v.value]
  | .opaqueInfo v => [v.cnst.type, v.value]
  | .recInfo v => v.cnst.type :: v.rules.toList.map (·.rhs)
  | ci => [ci.getCnst.type]

@[expose] def supportNames (keys : List (Ix.Kernel.Key .source)) : Array Ix.Name :=
  keys.toArray.map fun k => Ix.Name.fromLeanName (Ix.RoleEvidence.toLeanName k)

@[expose] def literalSupport (ci : Ix.ConstantInfo) : Array Ix.Name :=
  if (termsOf ci).any hasStrLit then supportNames Ix.Kernel.Reader.strLitSupportNames
  else if (termsOf ci).any hasNatLit then supportNames Ix.Kernel.Reader.natLitSupportNames
  else #[]

@[expose] def recursorsByBlock (env : Ix.Environment) : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name)) :=
  env.consts.fold (init := {}) fun m n ci =>
    match ci with
    | .recInfo rv =>
      match rv.all[0]? with
      | some first => m.insert first ((m.getD first #[]).push (first, n))
      | none => m
    | _ => m

@[expose] def dependencies (recursors : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name)))
    (ci : Ix.ConstantInfo) : Array Ix.Name :=
  (refsOf ci).toArray ++ literalSupport ci ++
    match ci with
    | .inductInfo v =>
      v.all ++ match v.all[0]? with
        | some first => ((recursors.getD first #[]).filter (nameEq ·.1 first)).map (·.2)
        | none => #[]
    | .recInfo rv => rv.all
    | _ => #[]

@[expose] def closureStep (env : Ix.Environment) (recursors : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name))) :
    Ix.Set Ix.Name × List Ix.Name → (Ix.Set Ix.Name × List Ix.Name) ⊕ Ix.Set Ix.Name
  | (seen, []) => .inr seen
  | (seen, n :: todo) =>
    if seen.contains n then .inl (seen, todo)
    else match env.consts.get? n with
      | none => .inl (seen, todo)
      | some ci => .inl (seen.insert n, (dependencies recursors ci).toList ++ todo)

@[expose] def closure (env : Ix.Environment) (roots : List Ix.Name) : Ix.Environment :=
  let seen := Id.run (repeatM (fun s => pure (closureStep env (recursorsByBlock env) s)) (∅, roots))
  { consts := env.consts.filter fun n _ => seen.contains n }

private local instance : EquivBEq Ix.Name where
  symm {a b} h := by
    have e : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h)
    show (b.getHash == a.getHash) = true
    exact beq_iff_eq.mpr e.symm
  trans {a b c} h1 h2 := by
    have e1 : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h1)
    have e2 : b.getHash = c.getHash := eq_of_beq (show (b.getHash == c.getHash) = true from h2)
    show (a.getHash == c.getHash) = true
    exact beq_iff_eq.mpr (e1.trans e2)
  rfl {a} := beq_self_eq_true a.getHash

private local instance : LawfulHashable Ix.Name where
  hash_eq a b h := by
    have e : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h)
    show hash a.getHash = hash b.getHash
    rw [e]

private theorem foldl_insert_map_get? {α β γ : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (f : β → γ) (l : List (α × β)) (m0 : Std.HashMap α γ) (m1 : Std.HashMap α β)
    (h0 : ∀ k, m0.get? k = (m1.get? k).map f) :
    ∀ k, (l.foldl (fun m p => m.insert p.1 (f p.2)) m0).get? k =
         ((l.foldl (fun m p => m.insert p.1 p.2) m1).get? k).map f := by
  induction l generalizing m0 m1 with
  | nil => exact h0
  | cons p l ih =>
    apply ih
    intro k
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h0 k

private theorem foldl_insert_get?_of_not_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (l : List (α × β)) (k : α) (hnot : ∀ p ∈ l, (p.1 == k) = false) :
    ∀ (m0 : Std.HashMap α β), (l.foldl (fun acc p => acc.insert p.1 p.2) m0).get? k = m0.get? k := by
  induction l with
  | nil => intro m0; rfl
  | cons p l ih =>
    intro m0
    rw [List.foldl_cons, ih (fun q hq => hnot q (List.mem_cons_of_mem _ hq))]
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
      hnot p List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]

private theorem foldl_insert_get?_of_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (l : List (α × β)) (hpw : l.Pairwise (fun a b => (a.1 == b.1) = false))
    {k k' : α} {v : β} (hbeq : (k' == k) = true) (hmem : (k', v) ∈ l) :
    ∀ (m0 : Std.HashMap α β), (l.foldl (fun acc p => acc.insert p.1 p.2) m0).get? k = some v := by
  induction l with
  | nil => cases hmem
  | cons p l ih =>
    intro m0
    rw [List.pairwise_cons] at hpw
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hnot : ∀ q ∈ l, (q.1 == k) = false := by
        intro q hq
        have hpk : (k' == q.1) = false := hpw.1 q hq
        cases hqk : (q.1 == k) with
        | false => rfl
        | true =>
          have hkq : (k' == q.1) = true := BEq.trans hbeq (BEq.symm hqk)
          rw [hkq] at hpk; cases hpk
      rw [foldl_insert_get?_of_not_mem l k hnot]
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq, ↓reduceIte]
    · exact ih hpw.2 htail _

private theorem foldl_insert_toList_get? {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (k : α) :
    (m.toList.foldl (fun acc p => acc.insert p.1 p.2) ({} : Std.HashMap α β)).get? k = m.get? k := by
  cases h : m.get? k with
  | none =>
    have hm : m[k]? = none := by rwa [← Std.HashMap.get?_eq_getElem?]
    have hnot : ∀ p ∈ m.toList, (p.1 == k) = false := by
      intro p hp
      cases hpk : (p.1 == k) with
      | false => rfl
      | true =>
        have hsome : m[k]? = some p.2 :=
          Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr ⟨p.1, BEq.symm hpk, hp⟩
        rw [hm] at hsome; cases hsome
    rw [foldl_insert_get?_of_not_mem m.toList k hnot]
    simp [Std.HashMap.get?_eq_getElem?]
  | some v =>
    have hm : m[k]? = some v := by rwa [← Std.HashMap.get?_eq_getElem?]
    obtain ⟨k', hbeq, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hm
    exact foldl_insert_get?_of_mem m.toList Std.HashMap.distinct_keys_toList (BEq.symm hbeq) hmem {}

@[expose] def closureStepCached (depsMap : Ix.Map Ix.Name (Array Ix.Name)) :
    Ix.Set Ix.Name × List Ix.Name → (Ix.Set Ix.Name × List Ix.Name) ⊕ Ix.Set Ix.Name
  | (seen, []) => .inr seen
  | (seen, n :: todo) =>
    if seen.contains n then .inl (seen, todo)
    else match depsMap.get? n with
      | none => .inl (seen, todo)
      | some ds => .inl (seen.insert n, ds.toList ++ todo)

/-- Parallel `closure`: precomputes `dependencies recursors ci` across 64 parallel tasks,
then executes the exact worklist traversal against the precomputed adjacency table (`closure_eq_par`). -/
@[expose] def closurePar (env : Ix.Environment) (roots : List Ix.Name) : Ix.Environment :=
  let recursors := recursorsByBlock env
  let pairs := Ix.Compile.Parallel.map 64 (fun (n, ci) => (n, dependencies recursors ci)) env.consts.toArray
  let depsMap : Ix.Map Ix.Name (Array Ix.Name) :=
    pairs.foldl (init := Std.HashMap.emptyWithCapacity env.consts.size) fun m (n, ds) => m.insert n ds
  let seen := Id.run (repeatM (fun s => pure (closureStepCached depsMap s)) (∅, roots))
  { consts := env.consts.filter fun n _ => seen.contains n }

@[csimp] theorem closure_eq_par : @closure = @closurePar := by
  funext env roots
  unfold closure closurePar
  dsimp only
  rw [Ix.Compile.Parallel.map_eq]
  have hdeps : ∀ n,
      ((env.consts.toArray.map fun (n, ci) => (n, dependencies (recursorsByBlock env) ci)).foldl
        (init := Std.HashMap.emptyWithCapacity env.consts.size)
        fun m (n, ds) => m.insert n ds).get? n =
      (env.consts.get? n).map (dependencies (recursorsByBlock env)) := by
    intro n
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : env.consts.toArray.toList = env.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Ix.Name) (β := Array Ix.Name) env.consts.size).get? k =
        (({} : Std.HashMap Ix.Name Ix.ConstantInfo).get? k).map (dependencies (recursorsByBlock env)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (dependencies (recursorsByBlock env)) env.consts.toList _ {} h0 n,
      foldl_insert_toList_get? env.consts n]
  have hstep : closureStep env (recursorsByBlock env) =
      closureStepCached
        ((env.consts.toArray.map fun (n, ci) => (n, dependencies (recursorsByBlock env) ci)).foldl
          (init := Std.HashMap.emptyWithCapacity env.consts.size)
          fun m (n, ds) => m.insert n ds) := by
    funext s
    rcases s with ⟨seen, todo⟩
    cases todo with
    | nil => rfl
    | cons n rest =>
      unfold closureStep closureStepCached
      dsimp only
      split
      · rfl
      · rw [hdeps n]
        cases env.consts.get? n <;> rfl
  rw [hstep]

/-! ### `publishedRolesBound`, `publishedAgree`, `evidenceCheck`, `artifactCheck` -/

@[expose] def publishedRolesBound (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) : Bool :=
  ixe.named.toList.all fun p =>
    let n := Ix.LeanIngress.ingressName p.1
    Ix.Kernel.Role.all.all fun r => if n = r.leanName then t.addressOf? r == some p.2.addr else true

private def sortedLt {α : Type} (f : α → Nat) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (f a < f b) && sortedLt f (b :: rest)

private theorem mem_gt_of_sortedLt {α : Type} (f : α → Nat) :
    ∀ (a : α) (l : List α), sortedLt f (a :: l) = true → ∀ b ∈ l, f a < f b
  | _, [], _, _, hb => nomatch hb
  | a, c :: rest, h, b, hb => by
    simp only [sortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact h.1
    · exact Nat.lt_trans h.1 (mem_gt_of_sortedLt f c rest h.2 b hrest)

private theorem nodup_of_sortedLt {α : Type} (f : α → Nat) :
    ∀ (l : List α), sortedLt f l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    rw [List.nodup_cons]
    refine ⟨fun ha => Nat.lt_irrefl (f a) (mem_gt_of_sortedLt f a rest h a ha), ?_⟩
    cases rest with
    | nil => exact List.nodup_nil
    | cons b rs =>
      simp only [sortedLt, Bool.and_eq_true] at h
      exact nodup_of_sortedLt f (b :: rs) h.2

private theorem role_byLeanName_spec (n : Ix.Kernel.Name) :
    (∀ r, Ix.Kernel.Role.byLeanName[n]? = some r → n = r.leanName ∧ r ∈ Ix.Kernel.Role.all) ∧
    (∀ r ∈ Ix.Kernel.Role.all, n = r.leanName → Ix.Kernel.Role.byLeanName[n]? = some r) := by
  have hfold : ∀ (l : List Ix.Kernel.Role) (m : Std.HashMap Ix.Kernel.Name Ix.Kernel.Role),
      (∀ k r, m[k]? = some r → k = r.leanName ∧ r ∈ Ix.Kernel.Role.all) →
      (∀ r ∈ l, r ∈ Ix.Kernel.Role.all) →
      l.Nodup →
      (∀ k r, (l.foldl (fun acc x => acc.insert x.leanName x) m)[k]? = some r →
        k = r.leanName ∧ r ∈ Ix.Kernel.Role.all) ∧
      (∀ r ∈ l, (l.foldl (fun acc x => acc.insert x.leanName x) m)[r.leanName]? = some r) := by
    intro l
    induction l with
    | nil =>
      intro m hm _ _
      exact ⟨hm, fun _ hr => by cases hr⟩
    | cons r rs ih =>
      intro m hm hsub hnd
      rw [List.nodup_cons] at hnd
      have hm' : ∀ k r0, (m.insert r.leanName r)[k]? = some r0 →
          k = r0.leanName ∧ r0 ∈ Ix.Kernel.Role.all := by
        intro k r0 hg
        rw [Std.HashMap.getElem?_insert] at hg
        split at hg
        · rename_i heq
          cases Option.some.inj hg
          exact ⟨(eq_of_beq heq).symm, hsub r List.mem_cons_self⟩
        · exact hm k r0 hg
      have ⟨h1, h2⟩ := ih (m.insert r.leanName r) hm' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
      refine ⟨h1, fun r0 hr0 => ?_⟩
      rcases List.mem_cons.mp hr0 with rfl | htail
      · have hkeep : ∀ (xs : List Ix.Kernel.Role) (acc : Std.HashMap Ix.Kernel.Name Ix.Kernel.Role),
            (∀ x ∈ xs, x ≠ r0) →
            (xs.foldl (fun a x => a.insert x.leanName x) acc)[r0.leanName]? = acc[r0.leanName]? := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons x xs' ihx =>
            intro acc hneq
            rw [List.foldl_cons, ihx _ (fun y hy => hneq y (List.mem_cons_of_mem _ hy))]
            rw [Std.HashMap.getElem?_insert]
            have hneN : x.leanName ≠ r0.leanName := fun h => hneq x List.mem_cons_self (Ix.Kernel.Role.leanName_inj.mp h)
            have hbf : (x.leanName == r0.leanName) = false := beq_false_of_ne hneN
            simp [hbf]
        rw [List.foldl_cons, hkeep rs _ (fun x hx h => hnd.1 (h ▸ hx)), Std.HashMap.getElem?_insert]
        simp
      · exact h2 r0 htail
  have hndAll : Ix.Kernel.Role.all.Nodup :=
    nodup_of_sortedLt Ix.Kernel.Role.ctorIdx Ix.Kernel.Role.all (by decide)
  have ⟨h1, h2⟩ := hfold Ix.Kernel.Role.all {} (by intro k r hg; simp at hg) (fun _ hr => hr) hndAll
  refine ⟨fun r hr => h1 n r hr, fun r hr hnr => ?_⟩
  rw [hnr]
  exact h2 r hr

@[expose] def publishedRolesBoundPar (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) : Bool :=
  parAll 64 (fun p =>
    let n := Ix.LeanIngress.ingressName p.1
    match Ix.Kernel.Role.byLeanName[n]? with
    | some r => t.addressOf? r == some p.2.addr
    | none => true)
    ixe.named.toArray

@[csimp] theorem publishedRolesBound_eq_par : @publishedRolesBound = @publishedRolesBoundPar := by
  funext t ixe
  unfold publishedRolesBound publishedRolesBoundPar
  rw [parAll_hashMap_eq_toList]
  congr 1; funext p
  dsimp only
  have ⟨h1, h2⟩ := role_byLeanName_spec (Ix.LeanIngress.ingressName p.1)
  cases h : Ix.Kernel.Role.byLeanName[Ix.LeanIngress.ingressName p.1]? with
  | none =>
    dsimp only
    rw [List.all_eq_true]
    intro r hr
    by_cases heq : Ix.LeanIngress.ingressName p.1 = r.leanName
    · have hs := h2 r hr heq
      rw [h] at hs; cases hs
    · simp [heq]
  | some r0 =>
    dsimp only
    have ⟨hn, hr0⟩ := h1 r0 h
    cases hb : (t.addressOf? r0 == some p.2.addr) with
    | true =>
      rw [List.all_eq_true]
      intro r hr
      by_cases heq : Ix.LeanIngress.ingressName p.1 = r.leanName
      · have hrr : r0 = r := Ix.Kernel.Role.leanName_inj.mp (hn.symm.trans heq)
        subst hrr
        simp [heq, hb]
      · simp [heq]
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hall
      have hspec := List.all_eq_true.mp hall r0 hr0
      simp [hn, hb] at hspec

@[expose] def publishedAgree (ixe : Ixon.Env) : Bool :=
  let addrs := Ix.LeanIngress.sourceAddrs ixe
  ixe.named.toList.all fun (m, d) => addrs[Ix.LeanIngress.ingressName m]? == some d.addr

@[expose] def publishedAgreePar (ixe : Ixon.Env) : Bool :=
  let addrs := Ix.LeanIngress.sourceAddrsFast ixe
  parAll 64 (fun (m, d) => addrs[Ix.LeanIngress.ingressName m]? == some d.addr) ixe.named.toArray

@[csimp] theorem publishedAgree_eq_par : @publishedAgree = @publishedAgreePar := by
  funext ixe
  unfold publishedAgree publishedAgreePar
  dsimp only
  rw [parAll_hashMap_eq_toList]
  congr 1; funext p
  rw [Ix.LeanIngress.sourceAddrsFast_getElem?]

@[expose] def tableOf (t : RoleTable) (r : Role) : List (Evidence Address) :=
  match t.evidence.toList.find? (·.1 == r) with
  | some (_, es) => es.toList
  | none => []

@[expose] def proofAddrs (t : RoleTable) (r : Role) : List Address :=
  (tableOf t r).filterMap fun
    | .proof a => some a
    | .defeq => none

@[expose] def bundleRecord (b : Ix.RoleEvidence.Bundle) (a : Address) : Option Ixon.Constant :=
  (b.records.find? (·.1 == a)).map (·.2)

@[expose] def opRoles : List Role :=
  [.natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle,
   .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight]

@[expose] def renameKey (ρ : Ix.LeanIngress.FiberMap)
    (f : Ix.Kernel.Mode.Id .source → Ix.Kernel.Mode.Id .anon) (k : Ix.Kernel.Key .source) :
    Ix.Kernel.Key .anon :=
  (Ix.LeanIngress.Key.subst ρ k).map f

@[expose] def tableB (b : Ix.RoleEvidence.Bundle) (c : Ixon.Constant) (univs : Array CLevel) :
    Array (Except String (Ix.Kernel.Expr .source)) :=
  c.sharing.foldl (fun t e => t.push (b.conv c univs t e)) (Array.mkEmpty c.sharing.size)

@[expose] def typeOf (b : Ix.RoleEvidence.Bundle) (c : Ixon.Constant) :
    Except String (Ix.Kernel.Expr .source) :=
  match c.info with
  | .defn d =>
    b.conv c (c.univs.map (Ix.Kernel.Reader.convUniv id))
      (tableB b c (c.univs.map (Ix.Kernel.Reader.convUniv id))) d.typ
  | _ => .error "not a definition record"

@[expose] def expectedOf (b : Ix.RoleEvidence.Bundle) (t : RoleTable) (r : Role) :
    Option (List (Evidence (Key .source × Ix.Kernel.Expr .source))) :=
  (tableOf t r).mapM fun
    | .defeq => some .defeq
    | .proof a => do
      let c ← bundleRecord b a
      let n ← b.names[a]?
      let p ← (b.proofOf c).toOption
      pure (.proof (Ix.RoleEvidence.ofLeanName n, p))

@[expose] def fallbackStore (preA : Prelude .anon) : Store :=
  let fm := recordMap (preA.records ++ preA.evidence)
  fun a => fm[a]?

@[expose] def fullStore (ixe : Ixon.Env) (preA : Prelude .anon) : Store :=
  let fb := fallbackStore preA
  fun a => recordAt ixe a <|> fb a

@[expose] def firstBlob (blobs : List (Address × ByteArray)) (x : Address) : Option ByteArray :=
  (blobs.find? (·.1 == x)).map (·.2)

@[expose] def recordSuccs (ixe : Ixon.Env) (a : Address) : List Address :=
  match recordAt ixe a with
  | some c =>
    (if ownerOf a c = a then [] else [ownerOf a c]) ++
      c.refs.toList.filter (ixe.consts.contains ·)
  | none => []

@[expose] def reachStep (ixe : Ixon.Env) (s : Std.HashSet Address) (frontier : List Address) :
    Std.HashSet Address × List Address :=
  frontier.foldl (fun acc a =>
    (recordSuccs ixe a).foldl (fun (acc : Std.HashSet Address × List Address) x =>
      if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) acc) (s, [])

@[expose] def reachLoop (ixe : Ixon.Env) : Nat → Std.HashSet Address → List Address → Std.HashSet Address
  | 0, s, _ => s
  | fuel + 1, s, frontier =>
    if frontier.isEmpty then s
    else
      let (s', frontier') := reachStep ixe s frontier
      reachLoop ixe fuel s' frontier'

@[expose] def reachSeeds (ixe : Ixon.Env) (t : RoleTable) (r : Role) (a : Address) : List Address :=
  a :: (groundRoles r).filterMap fun s => do
    let g ← t.addressOf? s
    if ixe.consts.contains g then some g else none

@[expose] def reachOf (ixe : Ixon.Env) (t : RoleTable) (r : Role) (a : Address) : Std.HashSet Address :=
  let seeds := reachSeeds ixe t r a
  reachLoop ixe (ixe.consts.size + 1) (seeds.foldl (·.insert ·) {}) seeds

@[expose] def citedOk (full fb : Store) (roles : Bindings .anon) (bound : List (Role × Address))
    (inReach : Address → Bool) (rename : Key .source → Key .anon) (x : Address) (n : Lean.Name) : Bool :=
  match resolve full x with
  | none => false
  | some R =>
    decide (keyOfAddress full roles x = some (rename (Ix.RoleEvidence.ofLeanName n))) &&
      bound.all (fun e => !decide (resolve full e.2 = some R) || decide (e.2 = x)) &&
      (inReach x || decide (resolve fb x = some R))

@[expose] def blobOk (ixe : Ixon.Env) (fbBlobs : List (Address × ByteArray)) (x : Address) (bs : ByteArray) : Bool :=
  (match ixe.blobs.get? x with
    | none => true
    | some bs' => decide (bs' = bs)) &&
    decide (firstBlob fbBlobs x = some bs)

@[expose] def recordOk (ixe : Ixon.Env) (b : Ix.RoleEvidence.Bundle) (full fb : Store)
    (roles : Bindings .anon) (bound : List (Role × Address)) (fbBlobs : List (Address × ByteArray))
    (inReach : Address → Bool) (rename : Key .source → Key .anon) (a : Address) : Bool :=
  match bundleRecord b a with
  | none => false
  | some c =>
    match c.info with
    | .defn d =>
      decide (d.kind = .thm) && (fb a == some c) &&
        (match recordAt ixe a with
          | none => true
          | some c' => c' == c) &&
        (match b.proofOf c, typeOf b c with
          | .ok p, .ok _ =>
            match Ix.Kernel.Frontend.lamBody p with
            | .proj _ _ (.bvar 0) => false
            | _ => true
          | _, _ => false) &&
        c.refs.toList.all (fun x =>
          (match b.names[x]? with
            | some n => citedOk full fb roles bound inReach rename x n
            | none => true) &&
          (match b.blobs[x]? with
            | some bs => blobOk ixe fbBlobs x bs
            | none => true))
    | _ => false

@[expose] def evidenceCheckB (ixe : Ixon.Env) (t : RoleTable) (b : Ix.RoleEvidence.Bundle)
    (tA : RoleTable) (preA : Prelude .anon) : Bool :=
  let fb := fallbackStore preA
  let full := fullStore ixe preA
  let roles : Bindings .anon := bindingsOf full tA
  let bound := tA.bound.toList
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let src := Ix.LeanIngress.sourceAddrs ixe
  let ba := Ix.LeanIngress.bundleAddrs b
  let f : Mode.Id .source → Mode.Id .anon := fun n =>
    match src[n]? with
    | some a => a
    | none => (ba[n]?).getD default
  let rename := renameKey ρ f
  let ev := Ix.RoleEvidence.quotientEvidence ()
  Role.all.all (fun r => decide (t.addressOf? r = tA.addressOf? r)) &&
    opRoles.all (fun r =>
      decide (expectedOf b tA r = some (ev.of r)) &&
        (match tA.addressOf? r with
          | some a => decide (fb a = none) &&
            (if (recordAt ixe a).isSome then
              let reach := reachOf ixe t r a
              let inReach := fun x => reach.contains x && (recordAt ixe x).isSome
              (proofAddrs tA r).all (recordOk ixe b full fb roles bound preA.blobs inReach rename)
            else true)
          | none => true)) &&
    (preA.records ++ preA.evidence).toList.all (fun (a, _) =>
      match recordAt ixe a, fb a with
      | some c', some c => c' == c
      | _, _ => true)

@[expose] def evidenceCheckOf (bundle : Except String Ix.RoleEvidence.Bundle)
    (binding : Except String Ix.Kernel.Admission.Binding) (t : RoleTable) (ixe : Ixon.Env) :
    Except String Unit :=
  match bundle, binding with
  | .ok b, .ok bd =>
    match Ix.Kernel.Admission.admitBinding Address.admissionHash bd with
    | .ok tA =>
      match preludeFor tA with
      | .ok preA =>
        if evidenceCheckB ixe t b tA preA then .ok ()
        else .error "evidence check: the quotient bundle does not agree with the role table's evidence on the artifact"
      | .error e => .error e
    | .error _ => .error "evidence check: the default binding does not admit"
  | .error e, _ => .error e
  | _, .error e => .error e

@[expose] def evidenceCheck (t : RoleTable) (ixe : Ixon.Env) : Except String Unit :=
  evidenceCheckOf (Ix.RoleEvidence.quotientBundle ()) Ix.Kernel.Admission.defaultBinding t ixe

@[expose] def artifactCheck (t : RoleTable) (ixe : Ixon.Env) : Except String Unit :=
  if publishedRolesBound t ixe then
    if publishedAgree ixe then evidenceCheck t ixe
    else .error "artifact check: two published names with one ingress name are at different addresses"
  else
    .error "artifact check: a published role name is not at its role's address in the role table"

/-! ### `roleEvidenceCheck` -/

@[expose] def hintOfString (s : String) : Option ReducibilityHint :=
  if s = "opaque" then some .opaque
  else if s = "abbrev" then some .abbrev
  else ReducibilityHint.regular <$> s.toNat?

@[expose] def hintLookup (records : Array (Address × Ixon.Constant)) (hints : Array (Address × ReducibilityHint)) :
    ConstRef Address → Option ReducibilityHint :=
  let projAt : Std.HashMap (ConstRef Address) Address := records.foldl (init := {}) fun m (a, c) =>
    match c.info with
    | .dPrj p => m.insert (.member p.block p.idx.toNat) a
    | _ => m
  let hintAt : Std.HashMap Address ReducibilityHint := hints.foldl (init := {}) fun m (a, h) => m.insert a h
  fun r => hintAt[(projAt[r]?).getD r.block]?

@[expose] def prepareClosure (t : RoleTable) (pre : Prelude .anon) (records : Array (Address × Ixon.Constant))
    (blobs : List (Address × ByteArray)) (hints : Array (Address × ReducibilityHint)) :
    Except String (Evidences .anon × List (Declaration .anon)) :=
  match Admission.readStream Address.admissionHash t pre records.toList blobs (hintLookup records hints) with
  | .ok (ev, decls) => .ok (ev, (Frontend.preparePrelude pre.ix decls).toList)
  | .error e => .error s!"the role closure does not read: {e}"

@[expose] def definesAll (ds : List (Declaration .anon)) : Bool :=
  (natDivModNames : List (Key .anon)).all fun k => ds.any fun
    | .defnDecl cv _ _ => cv.name == k
    | _ => false

@[expose] def closureCheck (prepared : Except String (Evidences .anon × List (Declaration .anon))) : Bool :=
  match prepared with
  | .ok (ev, ds) => definesAll ds && (Ix.KernelCheck.CachedEntryAnon.checkDeclsVerifiedAnon ev ds.toArray).isOk
  | .error _ => false

@[expose] def closureRecords : Except String (Array (Address × Ixon.Constant)) :=
  decodeCommitted "closure" RoleData.closure

@[expose] def closureBlobs : Except String (List (Address × ByteArray)) :=
  RoleData.closureBlobs.toList.mapM fun (hex, bytes) => do
    let some a := addressOfHex hex | throw s!"closure blob: bad address {hex}"
    let some b := bytesOfHex bytes | throw s!"closure blob: bad bytes at {hex}"
    pure (a, b)

@[expose] def closureHints : Except String (Array (Address × ReducibilityHint)) :=
  RoleData.closureHints.mapM fun (hex, s) => do
    let some a := addressOfHex hex | throw s!"closure hint: bad address {hex}"
    let some h := hintOfString s | throw s!"closure hint: bad hint {s} at {hex}"
    pure (a, h)

@[expose] def preparedDefault : Except String (Evidences .anon × List (Declaration .anon)) := do
  let t ← defaultTable
  let pre ← preludeFor t
  prepareClosure t pre (← closureRecords) (← closureBlobs) (← closureHints)

@[expose] def fallbackHashed : Bool :=
  (RoleData.prelude ++ RoleData.evidence).all fun row =>
    (bytesOfHex row.2).map Address.admissionHash == addressOfHex row.1

@[expose] def admitsOf (bd : Except String Admission.Binding) : Bool :=
  match bd with
  | .ok binding => (Admission.admitBinding Address.admissionHash binding).isOk
  | .error _ => false

@[expose] def defaultAdmits : Bool := admitsOf Admission.defaultBinding

@[expose] def noId : Mode.Id .source → Bool := fun _ => false

@[expose] def exprOk (e : Ix.Kernel.Expr .source) : Bool := (Ix.LeanIngress.Expr.goodBGo noId {} e).1

@[expose] def cvalOk (cv : Ix.Kernel.ConstantVal .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId cv.name && exprOk cv.type

@[expose] def ruleOk (r : RecRule .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId r.ctor && exprOk r.rhs &&
    match r.fire with
    | .nested _ pins => pins.all exprOk
    | _ => true

@[expose] def blockOk (b : Ix.Kernel.Frontend.InModel.BlockRec .source) : Bool :=
  b.types.all (fun t => cvalOk t.cv && t.ctors.all (Ix.LeanIngress.Key.goodB noId)) &&
    b.ctors.all (fun c => cvalOk c.cv) && b.recs.all (fun r => cvalOk r.cv && r.rules.all ruleOk)

@[expose] def ownerOk (o : Ix.Kernel.Frontend.ProjRecOwner .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId o.T && Ix.LeanIngress.Key.goodB noId o.ctor &&
    Ix.LeanIngress.Key.goodB noId o.recName && exprOk o.recType

@[expose] def eraseId : Mode.Id .source → Mode.Id .anon := fun _ => default

@[expose] def fieldAgreeB {α β : Type} [BEq β] (mS : Std.HashMap (Key .source) α) (mA : Std.HashMap (Key .anon) β)
    (ok : α → Bool) (erase : α → β) : Bool :=
  mS.toList.all (fun p => Ix.LeanIngress.Key.goodB noId p.1 && ok p.2 && mA[p.1.map eraseId]? == some (erase p.2)) &&
    mA.toList.all (fun q => mS.toList.any fun p => p.1.map eraseId == q.1)

@[expose] def indTypeRecMapKeys {md md' : Mode} (f : md.Id → md'.Id)
    (t : Ix.Kernel.Frontend.InModel.IndTypeRec md) : Ix.Kernel.Frontend.InModel.IndTypeRec md' :=
  ⟨t.cv.mapKeys f, t.nP, t.nIdx, t.ctors.map (Key.map f), t.isRec, t.isReflexive, t.numNested⟩

@[expose] def indCtorRecMapKeys {md md' : Mode} (f : md.Id → md'.Id)
    (c : Ix.Kernel.Frontend.InModel.IndCtorRec md) : Ix.Kernel.Frontend.InModel.IndCtorRec md' :=
  ⟨c.cv.mapKeys f, c.nP, c.nF⟩

@[expose] def indRecRecMapKeys {md md' : Mode} (f : md.Id → md'.Id)
    (r : Ix.Kernel.Frontend.InModel.IndRecRec md) : Ix.Kernel.Frontend.InModel.IndRecRec md' :=
  ⟨r.cv.mapKeys f, r.nP, r.nM, r.nm, r.nI, r.rules.map (RecRule.mapKeys f)⟩

@[expose] def blockRecMapKeys {md md' : Mode} (f : md.Id → md'.Id)
    (b : Ix.Kernel.Frontend.InModel.BlockRec md) : Ix.Kernel.Frontend.InModel.BlockRec md' :=
  ⟨b.types.map (indTypeRecMapKeys f), b.ctors.map (indCtorRecMapKeys f),
   b.recs.map (indRecRecMapKeys f)⟩

@[expose] def projRecOwnerMapKeys {md md' : Mode} (f : md.Id → md'.Id)
    (o : Ix.Kernel.Frontend.ProjRecOwner md) : Ix.Kernel.Frontend.ProjRecOwner md' :=
  ⟨o.T.map f, o.lps, o.nP, o.ctor.map f, o.nF, o.recName.map f, o.recLps, o.recType.mapKeys f,
   o.numMotives, o.numMinors⟩

@[expose] def stateAgreeB (stS : State .source) (stA : State .anon) : Bool :=
  fieldAgreeB stS.constTypes stA.constTypes (fun v => exprOk v.2) (fun v => (v.1, v.2.mapKeys eraseId)) &&
    fieldAgreeB stS.heights stA.heights (fun _ => true) id &&
    fieldAgreeB stS.indBlocks stA.indBlocks blockOk (blockRecMapKeys eraseId) &&
    fieldAgreeB stS.projOwners stA.projOwners ownerOk (projRecOwnerMapKeys eraseId) &&
    fieldAgreeB stS.projLevels stA.projLevels (fun _ => true) id &&
    fieldAgreeB stS.defValues stA.defValues (fun v => exprOk v.2) (fun v => (v.1, v.2.mapKeys eraseId))

@[expose] def preludeAgreeB (preS : Prelude .source) (preA : Prelude .anon) : Bool :=
  Ix.LeanIngress.declsGoodB noId preS.ix.decls &&
    preA.ix.decls == preS.ix.decls.map (Ix.Kernel.Declaration.mapKeys eraseId) &&
    stateAgreeB preS.state preA.state

@[expose] def preludeAgreesOf (tbl : Except String RoleTable) : Bool :=
  match tbl with
  | .ok t =>
    match preludeFor (md := .source) t, preludeFor (md := .anon) t with
    | .ok preS, .ok preA => preludeAgreeB preS preA
    | _, _ => false
  | .error _ => false

@[expose] def preludeAgrees : Bool := preludeAgreesOf defaultTable

@[expose] def roleEvidenceCheck : Bool :=
  closureCheck preparedDefault && fallbackHashed && defaultAdmits && preludeAgrees

/-! ### `aliasFiberAuditCheck` and `finalizeExtendsCheck` -/

@[expose] def pairAllowedB (allowed : List (Ix.Name × Ix.Name)) (n₁ n₂ : Ix.Name) : Bool :=
  allowed.any fun p => decide (p.1 = n₁ ∧ p.2 = n₂) || decide (p.1 = n₂ ∧ p.2 = n₁)

@[expose] def optAddrEqB : Option Address → Option Address → Bool
  | some a₁, some a₂ => a₁.hash.data == a₂.hash.data
  | _, _ => false

@[expose] def checkStep (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

@[expose] def aliasFiberAuditCheck (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) : Except String Unit := do
  let entries := sub.consts.toList
  checkStep (entries.all fun p₁ =>
      entries.all fun p₂ =>
        decide (p₁.1 = p₂.1) ||
        !optAddrEqB ((ixe.named.get? p₁.1).map (·.addr)) ((ixe.named.get? p₂.1).map (·.addr)) ||
        pairAllowedB allowed p₁.1 p₂.1)
    "alias-fiber audit: unrecorded alias-fiber collapse in compiled artifact"
  checkStep (allowed.all fun p =>
      !decide (p.1 = p.2) &&
      entries.any (fun e => decide (e.1 = p.1)) &&
      entries.any (fun e => decide (e.1 = p.2)) &&
      optAddrEqB ((ixe.named.get? p.1).map (·.addr)) ((ixe.named.get? p.2).map (·.addr)))
    "alias-fiber audit: audit entry does not witness an active alias-fiber collapse"

@[expose] def finalizeExtendsCheck (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) : Except String Unit := do
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match ixeFinal.consts.get? a with
      | some lc' => lc'.rawBytes.data == lc.rawBytes.data && (lc'.get? == lc.get?)
      | none => false)
    "finalize check: an original constant record changed or disappeared"
  checkStep (ixe.named.toList.all fun (_, d) =>
      !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr)
    "finalize check: a published address absent from original consts was added"
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match lc.get? with
      | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
      | none => true)
    "finalize check: an original projection record's block is missing from original consts"
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
      | none => true)
    "finalize check: an original record references a newly added constant"
  checkStep (ixeFinal.consts.toList.all fun (p, lc) =>
      if ixe.consts.contains p then true
      else match lc.get? with
        | some c => !ixe.consts.contains (ownerOf p c)
        | none => true)
    "finalize check: a newly added projection targets an original block"
  checkStep (Ix.Kernel.Role.all.all fun s =>
      match t.addressOf? s with
      | some b =>
        if ixeFinal.consts.contains b && !ixe.consts.contains b then
          (Ix.Kernel.Role.all.all fun r =>
            if (groundRoles r).contains s then
              match t.addressOf? r with
              | some p =>
                !ixe.consts.contains p &&
                match recordAt ixeFinal p with
                | some c => !ixe.consts.contains (ownerOf p c)
                | none => true
              | none => true
            else true) &&
          (ixe.consts.toList.all fun (_, lc) =>
            match lc.get? with
            | some c => !(literalRoles c).contains s
            | none => true)
        else true
      | none => true)
    "finalize check: a newly added role record introduces a new ground edge from original consts"
  let idxOld := artifactRecIndex ixe
  let idxNew := artifactRecIndex ixeFinal
  checkStep (idxNew.blocks.toList.all fun (a, shapeNew) =>
      if ixe.consts.contains a then
        shapeNew.recs.toList.all fun r =>
          r.block == a ||
          (ixe.consts.contains r.block &&
            match idxOld.blocks[a]? with
            | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: a newly added recursor attaches to an original inductive block"
  checkStep (idxOld.blocks.toList.all fun (a, shapeOld) =>
      if ixe.consts.contains a then
        shapeOld.recs.toList.all fun r =>
          r.block == a ||
          (ixeFinal.consts.contains r.block &&
            match idxNew.blocks[a]? with
            | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: an original recursor edge disappeared"
  checkStep (ixe.blobs.toList.all fun (a, bs) =>
      match ixeFinal.blobs.get? a with
      | some bs' => bs'.data == bs.data
      | none => false)
    "finalize check: an original blob changed or disappeared"
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
      | none => true)
    "finalize check: an original record references a newly added blob"
  checkStep (ixe.consts.toList.all fun (a, _) =>
      ixeFinal.anonHints.get? a == ixe.anonHints.get? a)
    "finalize check: an original record's reducibility hint changed"
  let pOld := projAtOf ixe
  let pNew := projAtOf ixeFinal
  checkStep (pOld.toList.all fun (r, aOld) =>
      if ixe.consts.contains r.block then
        (pNew.get? r == some aOld) &&
        (ixeFinal.anonHints.get? aOld == ixe.anonHints.get? aOld)
      else true)
    "finalize check: an original definition projection hint changed"
  checkStep (pNew.toList.all fun (r, _) =>
      if ixe.consts.contains r.block then pOld.contains r else true)
    "finalize check: a newly added definition projection attaches to an original block"
  checkStep (ixe.named.toList.all fun (n, d) =>
      match ixeFinal.named.get? n with
      | some d' => d'.addr == d.addr
      | none => false)
    "finalize check: an original published name changed address or disappeared"
  let saOld := Ix.LeanIngress.sourceAddrs ixe
  let saNew := Ix.LeanIngress.sourceAddrs ixeFinal
  let faOld := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let faNew := Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
  checkStep (saOld.toList.all fun (x, a) =>
      (saNew[x]? == some a) &&
      (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x)))
    "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
  checkStep (publishedRolesBound t ixeFinal)
    "finalize check: finalized artifact violates PublishedRolesBound"
  match Ix.RoleEvidence.quotientBundle () with
  | .error _ => pure ()
  | .ok b => do
    checkStep (Ix.LeanIngress.bundleDisjointB ixeFinal b)
      "finalize check: finalized artifact is not disjoint from the quotient bundle"
    pure ()

@[expose] def projAtDecStep (m : Std.HashMap (Ix.Kernel.ConstRef Address) Address)
    (x : Address × Ixon.LazyConstant × Option Ixon.Constant) :
    Std.HashMap (Ix.Kernel.ConstRef Address) Address :=
  match x.2.2 with
  | some c =>
    match c.info with
    | .dPrj p => m.insert (.member p.block p.idx.toNat) x.1
    | _ => m
  | none => m

private theorem foldl_projAt_eq (m : Std.HashMap Address Ixon.LazyConstant) :
    m.fold (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) (fun acc a lc =>
      match lc.get? with
      | some c =>
        match c.info with
        | .dPrj p => acc.insert (.member p.block p.idx.toNat) a
        | _ => acc
      | none => acc) =
    (m.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
      (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep := by
  rw [Std.HashMap.fold_eq_foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have htoList : m.toArray.toList = m.toList := by
    rw [← Std.HashMap.toArray_toList, List.toList_toArray]
  rw [htoList]
  rfl

private theorem storedRecords_eq_dec (ixe : Ixon.Env) :
    storedRecords ixe =
      (ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).filterMap fun (a, _, c?) =>
        c?.map (a, ·) := by
  unfold storedRecords
  rw [← Array.toList_inj, Array.toList_filterMap, Array.toList_filterMap, Array.toList_map,
    List.filterMap_map]
  rfl

private theorem parAll_map_dec_eq_toList (width : Nat) (m : Std.HashMap Address Ixon.LazyConstant)
    (p : Address × Ixon.LazyConstant × Option Ixon.Constant → Bool) :
    parAll width p (m.toArray.map fun (a, lc) => (a, lc, lc.get?)) =
      (m.toList.all fun (a, lc) => p (a, lc, lc.get?)) := by
  rw [parAll_eq_toList, Array.toList_map, List.all_map]
  have htoList : m.toArray.toList = m.toList := by
    rw [← Std.HashMap.toArray_toList, List.toList_toArray]
  rw [htoList]
  rfl

/-- Reuse `lc.get?` from `ixeDecMap` when `lc'` has the exact same uncached `(buf, off, len)`
as `lc` (checked in O(1) via `withPtrEq lc'.buf lc.buf` for all unchanged constants in `ixeFinal`). -/
@[expose, inline] def decodeReuse
    (ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant))
    (a : Address) (lc' : Ixon.LazyConstant) : Option Ixon.Constant :=
  match ixeDecMap.get? a with
  | some (lc, c?) =>
    if lc'.cache.isNone && lc.cache.isNone &&
       lc'.off == lc.off && lc'.len == lc.len &&
       withPtrEq lc'.buf lc.buf (fun _ => ByteArray.beq lc'.buf lc.buf)
         (fun h => by rw [h]; exact beq_self_eq_true lc.buf.data) then
      c?
    else lc'.get?
  | none => lc'.get?

private theorem decodeReuse_eq
    (ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant))
    (hMap : ∀ a lc c?, ixeDecMap.get? a = some (lc, c?) → c? = lc.get?)
    (a : Address) (lc' : Ixon.LazyConstant) :
    decodeReuse ixeDecMap a lc' = lc'.get? := by
  unfold decodeReuse
  cases h : ixeDecMap.get? a with
  | none => rfl
  | some p =>
    rcases p with ⟨lc, c?⟩
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨hc1, hc2⟩, hoff⟩, hlen⟩, hbuf⟩ := hcond
      have hcn1 : lc'.cache = none := by cases h1 : lc'.cache <;> simp_all
      have hcn2 : lc.cache = none := by cases h2 : lc.cache <;> simp_all
      have hbufEq : lc'.buf = lc.buf := ByteArray.ext (eq_of_beq (show (lc'.buf.data == lc.buf.data) = true from hbuf))
      have hlcEq : lc' = lc := by
        cases lc'; cases lc
        dsimp only at hcn1 hcn2 hoff hlen hbufEq
        subst hcn1 hcn2 hoff hlen hbufEq
        rfl
      rw [hMap a lc c? h, hlcEq]
    · rfl

/-- Parallel decode-once `finalizeExtendsCheck`: decodes each `LazyConstant` of `ixe` once on
256 tasks, reuses decoded `Option Ixon.Constant` for pointer-identical constants in `ixeFinal`,
uses `ByteArray.beq` (`lean_sarray_dec_eq`), and runs independent sub-checks concurrently
(`finalizeExtendsCheck_eq_par`). -/
@[expose] def finalizeExtendsCheckPar (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) :
    Except String Unit := do
  let saOldTask := Task.spawn fun _ => Ix.LeanIngress.sourceAddrsFast ixe
  let saNewTask := Task.spawn fun _ => Ix.LeanIngress.sourceAddrsFast ixeFinal
  let faOldTask := Task.spawn fun _ => Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let faNewTask := Task.spawn fun _ => Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
  let pubRolesTask := Task.spawn fun _ => publishedRolesBound t ixeFinal
  let ixeDec := Ix.Compile.Parallel.map 256 (fun (a, lc) => (a, lc, lc.get?)) ixe.consts.toArray
  let ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    ixeDec.foldl (init := Std.HashMap.emptyWithCapacity ixe.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  let finDec := Ix.Compile.Parallel.map 256 (fun (a, lc') =>
    (a, lc', decodeReuse ixeDecMap a lc')) ixeFinal.consts.toArray
  let finDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    finDec.foldl (init := Std.HashMap.emptyWithCapacity ixeFinal.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  let recOldTask := Task.spawn fun _ =>
    Ix.Kernel.Reader.buildIndex (recordAt ixe) (ixeDec.filterMap fun (a, _, c?) => c?.map (a, ·))
  let recNewTask := Task.spawn fun _ =>
    Ix.Kernel.Reader.buildIndex (recordAt ixeFinal) (finDec.filterMap fun (a, _, c?) => c?.map (a, ·))
  let pOldTask := Task.spawn fun _ =>
    ixeDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep
  let pNewTask := Task.spawn fun _ =>
    finDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep
  checkStep (parAll 256 (fun (a, lc, c?) =>
      match finDecMap.get? a with
      | some (lc', c'?) => ByteArray.beq lc'.rawBytes lc.rawBytes && (c'? == c?)
      | none => false) ixeDec)
    "finalize check: an original constant record changed or disappeared"
  checkStep (parAll 64 (fun (_, d) =>
      !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr) ixe.named.toArray)
    "finalize check: a published address absent from original consts was added"
  checkStep (parAll 64 (fun (a, _, c?) =>
      match c? with
      | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
      | none => true) ixeDec)
    "finalize check: an original projection record's block is missing from original consts"
  checkStep (parAll 64 (fun (_, _, c?) =>
      match c? with
      | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
      | none => true) ixeDec)
    "finalize check: an original record references a newly added constant"
  checkStep (parAll 64 (fun (p, _, c?) =>
      if ixe.consts.contains p then true
      else match c? with
        | some c => !ixe.consts.contains (ownerOf p c)
        | none => true) finDec)
    "finalize check: a newly added projection targets an original block"
  checkStep (Ix.Kernel.Role.all.all fun s =>
      match t.addressOf? s with
      | some b =>
        if ixeFinal.consts.contains b && !ixe.consts.contains b then
          (Ix.Kernel.Role.all.all fun r =>
            if (groundRoles r).contains s then
              match t.addressOf? r with
              | some p =>
                !ixe.consts.contains p &&
                match recordAt ixeFinal p with
                | some c => !ixe.consts.contains (ownerOf p c)
                | none => true
              | none => true
            else true) &&
          (parAll 64 (fun (_, _, c?) =>
            match c? with
            | some c => !(literalRoles c).contains s
            | none => true) ixeDec)
        else true
      | none => true)
    "finalize check: a newly added role record introduces a new ground edge from original consts"
  let idxOld := recOldTask.get
  let idxNew := recNewTask.get
  checkStep (parAll 64 (fun (a, shapeNew) =>
      if ixe.consts.contains a then
        shapeNew.recs.toList.all fun r =>
          r.block == a ||
          (ixe.consts.contains r.block &&
            match idxOld.blocks[a]? with
            | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true) idxNew.blocks.toArray)
    "finalize check: a newly added recursor attaches to an original inductive block"
  checkStep (parAll 64 (fun (a, shapeOld) =>
      if ixe.consts.contains a then
        shapeOld.recs.toList.all fun r =>
          r.block == a ||
          (ixeFinal.consts.contains r.block &&
            match idxNew.blocks[a]? with
            | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true) idxOld.blocks.toArray)
    "finalize check: an original recursor edge disappeared"
  checkStep (parAll 64 (fun (a, bs) =>
      match ixeFinal.blobs.get? a with
      | some bs' => ByteArray.beq bs' bs
      | none => false) ixe.blobs.toArray)
    "finalize check: an original blob changed or disappeared"
  checkStep (parAll 64 (fun (_, _, c?) =>
      match c? with
      | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
      | none => true) ixeDec)
    "finalize check: an original record references a newly added blob"
  checkStep (parAll 64 (fun (a, _) =>
      ixeFinal.anonHints.get? a == ixe.anonHints.get? a) ixe.consts.toArray)
    "finalize check: an original record's reducibility hint changed"
  let pOld := pOldTask.get
  let pNew := pNewTask.get
  checkStep (parAll 64 (fun (r, aOld) =>
      if ixe.consts.contains r.block then
        (pNew.get? r == some aOld) &&
        (ixeFinal.anonHints.get? aOld == ixe.anonHints.get? aOld)
      else true) pOld.toArray)
    "finalize check: an original definition projection hint changed"
  checkStep (parAll 64 (fun (r, _) =>
      if ixe.consts.contains r.block then pOld.contains r else true) pNew.toArray)
    "finalize check: a newly added definition projection attaches to an original block"
  checkStep (parAll 64 (fun (n, d) =>
      match ixeFinal.named.get? n with
      | some d' => d'.addr == d.addr
      | none => false) ixe.named.toArray)
    "finalize check: an original published name changed address or disappeared"
  let saOld := saOldTask.get
  let saNew := saNewTask.get
  let faOld := faOldTask.get
  let faNew := faNewTask.get
  checkStep (parAll 64 (fun (x, a) =>
      (saNew[x]? == some a) &&
      (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x))) saOld.toArray)
    "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
  checkStep pubRolesTask.get
    "finalize check: finalized artifact violates PublishedRolesBound"
  match Ix.RoleEvidence.quotientBundle () with
  | .error _ => pure ()
  | .ok b => do
    checkStep (Ix.LeanIngress.bundleDisjointBWithSrc saNew b)
      "finalize check: finalized artifact is not disjoint from the quotient bundle"
    pure ()

private theorem checkStep_bind_congr {b1 b2 : Bool} {msg : String} {r1 r2 : Except String Unit}
    (hb : b1 = b2) (hr : r1 = r2) :
    (do checkStep b1 msg; r1) = (do checkStep b2 msg; r2) := by
  subst hb; subst hr; rfl

private theorem checkStep4_congr {a1 b1 a2 b2 a3 b3 a4 b4 : Bool} {m1 m2 m3 m4 : String}
    {r1 r2 : Except String Unit}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (hr : r1 = r2) :
    (do checkStep a1 m1; checkStep a2 m2; checkStep a3 m3; checkStep a4 m4; r1) =
    (do checkStep b1 m1; checkStep b2 m2; checkStep b3 m3; checkStep b4 m4; r2) := by
  subst h1; subst h2; subst h3; subst h4; subst hr; rfl

private theorem finalizeExtendsCheck_eq_par_core (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env)
    (ixeDec : Array (Address × Ixon.LazyConstant × Option Ixon.Constant))
    (hixeDec : ixeDec = ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?))
    (finDec : Array (Address × Ixon.LazyConstant × Option Ixon.Constant))
    (hfinDec : finDec = ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?))
    (finDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant))
    (hfinMap : ∀ a, finDecMap.get? a = (ixeFinal.consts.get? a).map fun lc => (lc, lc.get?))
    (idxOld idxNew : Ix.Kernel.Reader.RecIndex)
    (hidxOld : idxOld = artifactRecIndex ixe) (hidxNew : idxNew = artifactRecIndex ixeFinal)
    (pOld pNew : Std.HashMap (Ix.Kernel.ConstRef Address) Address)
    (hpOld : pOld = projAtOf ixe) (hpNew : pNew = projAtOf ixeFinal)
    (saOld saNew : Std.HashMap Ix.Kernel.Name Address)
    (hsaOld : ∀ x : Ix.Kernel.Name, saOld[x]? = (Ix.LeanIngress.sourceAddrs ixe)[x]?)
    (hsaNew : ∀ x : Ix.Kernel.Name, saNew[x]? = (Ix.LeanIngress.sourceAddrs ixeFinal)[x]?) :
    finalizeExtendsCheck t ixe ixeFinal =
    (let faOld := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
     let faNew := Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
     do
     checkStep (parAll 256 (fun (a, lc, c?) =>
         match finDecMap.get? a with
         | some (lc', c'?) => ByteArray.beq lc'.rawBytes lc.rawBytes && (c'? == c?)
         | none => false) ixeDec)
       "finalize check: an original constant record changed or disappeared"
     checkStep (parAll 64 (fun (_, d) =>
         !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr) ixe.named.toArray)
       "finalize check: a published address absent from original consts was added"
     checkStep (parAll 64 (fun (a, _, c?) =>
         match c? with
         | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
         | none => true) ixeDec)
       "finalize check: an original projection record's block is missing from original consts"
     checkStep (parAll 64 (fun (_, _, c?) =>
         match c? with
         | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
         | none => true) ixeDec)
       "finalize check: an original record references a newly added constant"
     checkStep (parAll 64 (fun (p, _, c?) =>
         if ixe.consts.contains p then true
         else match c? with
           | some c => !ixe.consts.contains (ownerOf p c)
           | none => true) finDec)
       "finalize check: a newly added projection targets an original block"
     checkStep (Ix.Kernel.Role.all.all fun s =>
         match t.addressOf? s with
         | some b =>
           if ixeFinal.consts.contains b && !ixe.consts.contains b then
             (Ix.Kernel.Role.all.all fun r =>
               if (groundRoles r).contains s then
                 match t.addressOf? r with
                 | some p =>
                   !ixe.consts.contains p &&
                   match recordAt ixeFinal p with
                   | some c => !ixe.consts.contains (ownerOf p c)
                   | none => true
                 | none => true
               else true) &&
             (parAll 64 (fun (_, _, c?) =>
               match c? with
               | some c => !(literalRoles c).contains s
               | none => true) ixeDec)
           else true
         | none => true)
       "finalize check: a newly added role record introduces a new ground edge from original consts"
     checkStep (parAll 64 (fun (a, shapeNew) =>
         if ixe.consts.contains a then
           shapeNew.recs.toList.all fun r =>
             r.block == a ||
             (ixe.consts.contains r.block &&
               match idxOld.blocks[a]? with
               | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
               | none => false)
         else true) idxNew.blocks.toArray)
       "finalize check: a newly added recursor attaches to an original inductive block"
     checkStep (parAll 64 (fun (a, shapeOld) =>
         if ixe.consts.contains a then
           shapeOld.recs.toList.all fun r =>
             r.block == a ||
             (ixeFinal.consts.contains r.block &&
               match idxNew.blocks[a]? with
               | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
               | none => false)
         else true) idxOld.blocks.toArray)
       "finalize check: an original recursor edge disappeared"
     checkStep (parAll 64 (fun (a, bs) =>
         match ixeFinal.blobs.get? a with
         | some bs' => ByteArray.beq bs' bs
         | none => false) ixe.blobs.toArray)
       "finalize check: an original blob changed or disappeared"
     checkStep (parAll 64 (fun (_, _, c?) =>
         match c? with
         | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
         | none => true) ixeDec)
       "finalize check: an original record references a newly added blob"
     checkStep (parAll 64 (fun (a, _) =>
         ixeFinal.anonHints.get? a == ixe.anonHints.get? a) ixe.consts.toArray)
       "finalize check: an original record's reducibility hint changed"
     checkStep (parAll 64 (fun (r, aOld) =>
         if ixe.consts.contains r.block then
           (pNew.get? r == some aOld) &&
           (ixeFinal.anonHints.get? aOld == ixe.anonHints.get? aOld)
         else true) pOld.toArray)
       "finalize check: an original definition projection hint changed"
     checkStep (parAll 64 (fun (r, _) =>
         if ixe.consts.contains r.block then pOld.contains r else true) pNew.toArray)
       "finalize check: a newly added definition projection attaches to an original block"
     checkStep (parAll 64 (fun (n, d) =>
         match ixeFinal.named.get? n with
         | some d' => d'.addr == d.addr
         | none => false) ixe.named.toArray)
       "finalize check: an original published name changed address or disappeared"
     checkStep (parAll 64 (fun (x, a) =>
         (saNew[x]? == some a) &&
         (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x))) saOld.toArray)
       "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
     checkStep (publishedRolesBound t ixeFinal)
       "finalize check: finalized artifact violates PublishedRolesBound"
     match Ix.RoleEvidence.quotientBundle () with
     | .error _ => pure ()
     | .ok b => do
       checkStep (Ix.LeanIngress.bundleDisjointBWithSrc saNew b)
         "finalize check: finalized artifact is not disjoint from the quotient bundle"
       pure ()) := by
  subst hixeDec hfinDec hidxOld hidxNew hpOld hpNew
  unfold finalizeExtendsCheck
  dsimp only
  have h1 :
      (ixe.consts.toList.all fun (a, lc) =>
        match ixeFinal.consts.get? a with
        | some lc' => lc'.rawBytes.data == lc.rawBytes.data && (lc'.get? == lc.get?)
        | none => false) =
      parAll 256 (fun (a, lc, c?) =>
        match finDecMap.get? a with
        | some (lc', c'?) => ByteArray.beq lc'.rawBytes lc.rawBytes && (c'? == c?)
        | none => false) (ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)) := by
    rw [parAll_map_dec_eq_toList]
    congr 1; funext p; rcases p with ⟨a, lc⟩
    dsimp only
    rw [hfinMap a]
    cases ixeFinal.consts.get? a <;> rfl
  have hsa :
      ((Ix.LeanIngress.sourceAddrs ixe).toList.all fun (x, a) =>
        ((Ix.LeanIngress.sourceAddrs ixeFinal)[x]? == some a) &&
        (Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) ==
         Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x))) =
      parAll 64 (fun (x, a) =>
        (saNew[x]? == some a) &&
        (Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) ==
         Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x)))
        saOld.toArray := by
    rw [parAll_hashMap_eq_toList]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h p hp
      have hg : saOld[p.1]? = some p.2 := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hp' : p ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ((hsaOld p.1).symm.trans hg)
      simpa [hsaNew] using h p hp'
    · intro h p hp
      have hg : (Ix.LeanIngress.sourceAddrs ixe)[p.1]? = some p.2 :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hp' : p ∈ saOld.toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ((hsaOld p.1).trans hg)
      simpa [hsaNew] using h p hp'
  have hbd : ∀ b,
      Ix.LeanIngress.bundleDisjointB ixeFinal b =
      Ix.LeanIngress.bundleDisjointBWithSrc saNew b :=
    fun b => (Ix.LeanIngress.bundleDisjointBWithSrc_eq ixeFinal saNew b hsaNew).symm
  refine checkStep4_congr h1
    (by rw [parAll_hashMap_eq_toList])
    (by rw [parAll_map_dec_eq_toList])
    (by rw [parAll_map_dec_eq_toList]) ?_
  refine checkStep4_congr
    (by rw [parAll_map_dec_eq_toList])
    (by congr 1; funext s; cases t.addressOf? s <;> simp [parAll_map_dec_eq_toList])
    (by rw [parAll_hashMap_eq_toList])
    (by rw [parAll_hashMap_eq_toList]) ?_
  refine checkStep4_congr
    (by rw [parAll_hashMap_eq_toList]; rfl)
    (by rw [parAll_map_dec_eq_toList])
    (by rw [parAll_hashMap_eq_toList])
    (by rw [parAll_hashMap_eq_toList]) ?_
  refine checkStep4_congr
    (by rw [parAll_hashMap_eq_toList])
    (by rw [parAll_hashMap_eq_toList])
    hsa
    rfl ?_
  generalize Ix.RoleEvidence.quotientBundle () = qb
  cases qb with
  | error _ => rfl
  | ok b => exact checkStep_bind_congr (hbd b) rfl

@[csimp] theorem finalizeExtendsCheck_eq_par :
    @finalizeExtendsCheck = @finalizeExtendsCheckPar := by
  funext t ixe ixeFinal
  let ixeDec := Ix.Compile.Parallel.map 256 (fun (a, lc) => (a, lc, lc.get?)) ixe.consts.toArray
  let ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    ixeDec.foldl (init := Std.HashMap.emptyWithCapacity ixe.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  let finDec := Ix.Compile.Parallel.map 256 (fun (a, lc') =>
    (a, lc', decodeReuse ixeDecMap a lc')) ixeFinal.consts.toArray
  let finDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    finDec.foldl (init := Std.HashMap.emptyWithCapacity ixeFinal.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  have hixeDec : ixeDec = ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?) :=
    Ix.Compile.Parallel.map_eq 256 (fun (a, lc) => (a, lc, lc.get?)) ixe.consts.toArray
  have hixeMap : ∀ a,
      ixeDecMap.get? a = (ixe.consts.get? a).map (fun lc => (lc, lc.get?)) := by
    intro a
    dsimp only [ixeDecMap]
    rw [hixeDec, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : ixe.consts.toArray.toList = ixe.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Address)
        (β := Ixon.LazyConstant × Option Ixon.Constant) ixe.consts.size).get? k =
        (({} : Std.HashMap Address Ixon.LazyConstant).get? k).map (fun lc => (lc, lc.get?)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (fun lc : Ixon.LazyConstant => (lc, lc.get?)) ixe.consts.toList _ {} h0 a,
      foldl_insert_toList_get? ixe.consts a]
  have hixeMapSpec : ∀ a lc c?, ixeDecMap.get? a = some (lc, c?) → c? = lc.get? := by
    intro a lc c? h
    rw [hixeMap a] at h
    cases hg : ixe.consts.get? a with
    | none => rw [hg] at h; cases h
    | some lc0 =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, h.2]
  have hfinDec :
      finDec = ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?) := by
    dsimp only [finDec]
    rw [Ix.Compile.Parallel.map_eq]
    congr 1; funext p; rcases p with ⟨a, lc'⟩
    dsimp only
    rw [decodeReuse_eq _ hixeMapSpec]
  have hfinMap : ∀ a,
      finDecMap.get? a = (ixeFinal.consts.get? a).map (fun lc => (lc, lc.get?)) := by
    intro a
    dsimp only [finDecMap]
    rw [hfinDec, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : ixeFinal.consts.toArray.toList = ixeFinal.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Address)
        (β := Ixon.LazyConstant × Option Ixon.Constant) ixeFinal.consts.size).get? k =
        (({} : Std.HashMap Address Ixon.LazyConstant).get? k).map (fun lc => (lc, lc.get?)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (fun lc : Ixon.LazyConstant => (lc, lc.get?)) ixeFinal.consts.toList _ {} h0 a,
      foldl_insert_toList_get? ixeFinal.consts a]
  have hidxOld :
      Ix.Kernel.Reader.buildIndex (recordAt ixe)
        (ixeDec.filterMap fun (a, _, c?) => c?.map (a, ·)) =
      artifactRecIndex ixe := by
    rw [hixeDec]; unfold artifactRecIndex; rw [storedRecords_eq_dec]
  have hidxNew :
      Ix.Kernel.Reader.buildIndex (recordAt ixeFinal)
        (finDec.filterMap fun (a, _, c?) => c?.map (a, ·)) =
      artifactRecIndex ixeFinal := by
    rw [hfinDec]; unfold artifactRecIndex; rw [storedRecords_eq_dec]
  have hpOld :
      ixeDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep =
      projAtOf ixe := by
    rw [hixeDec]; exact (foldl_projAt_eq ixe.consts).symm
  have hpNew :
      finDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep =
      projAtOf ixeFinal := by
    rw [hfinDec]; exact (foldl_projAt_eq ixeFinal.consts).symm
  exact finalizeExtendsCheck_eq_par_core t ixe ixeFinal
    ixeDec hixeDec finDec hfinDec finDecMap hfinMap _ _ hidxOld hidxNew _ _ hpOld hpNew
    _ _ (Ix.LeanIngress.sourceAddrsFast_getElem? ixe) (Ix.LeanIngress.sourceAddrsFast_getElem? ixeFinal)

/-- Safe/logical declarations accepted by the logical-tier quotient checker
(`checkSourceCollapsedBundledAt`): excludes `partial` (`*_unsafe_rec`) and
`unsafe` (`*.ctorIdx._impl`, `getObjTagNat`, `unsafeCast`) runtime auxiliaries
pulled in by `collectSelectedDeps`. Any safe declaration referencing an unsafe
or partial constant still pulls that dependency into `LiveChecks.closure` and
fails closed in `checkSourceCollapsedBundledAt`. -/
@[expose] def isLogicalDecl : Lean.ConstantInfo → Bool
  | .defnInfo v => v.safety == .safe
  | .opaqueInfo v => !v.isUnsafe
  | .axiomInfo v => !v.isUnsafe
  | .inductInfo v => !v.isUnsafe
  | .ctorInfo v => !v.isUnsafe
  | .recInfo v => !v.isUnsafe
  | .thmInfo _ => true
  | .quotInfo _ => true

@[expose] def logicalRoots (prepared : List (Lean.Name × Lean.ConstantInfo)) : List Ix.Name :=
  prepared.filterMap fun (n, ci) =>
    if isLogicalDecl ci then some (Ix.Name.fromLeanName n) else none

@[expose] def logicalRootsPar (prepared : List (Lean.Name × Lean.ConstantInfo)) : List Ix.Name :=
  let arr := prepared.toArray
  let width := 64
  let n := arr.size
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  let tasks := (Array.range chunks).map fun c =>
    Task.spawn fun _ =>
      (arr.extract (c * size) ((c + 1) * size)).filterMap fun (nm, ci) =>
        if isLogicalDecl ci then some (Ix.Name.fromLeanName nm) else none
  (tasks.map (·.get)).flatten.toList

@[csimp] theorem logicalRoots_eq_par : @logicalRoots = @logicalRootsPar := by
  funext prepared
  unfold logicalRoots logicalRootsPar
  dsimp only
  simp only [Array.map_map, Function.comp_def, task_get_spawn_cc]
  have hcover := Ix.Compile.Parallel.chunks_cover prepared.toArray.size 64 (by decide)
  have hflat := Ix.Compile.Parallel.slices_flatten prepared.toArray
    ((prepared.toArray.size + 64 - 1) / 64)
    (if ((prepared.toArray.size + 64 - 1) / 64 == 0) = true then 0
     else (prepared.toArray.size + (prepared.toArray.size + 64 - 1) / 64 - 1) /
       ((prepared.toArray.size + 64 - 1) / 64))
  rw [Array.extract_eq_self_of_le hcover] at hflat
  have hf := congrArg (fun (xs : Array (Lean.Name × Lean.ConstantInfo)) =>
    xs.toList.filterMap fun (nm, ci) =>
      if isLogicalDecl ci then some (Ix.Name.fromLeanName nm) else none) hflat
  rw [Array.toList_flatten, List.filterMap_flatten, List.map_map] at hf
  rw [List.toList_toArray] at hf
  rw [← hf, Array.toList_flatten, Array.toList_map, Array.toList_map, List.map_map, List.map_map]
  congr 1
  congr 1
  funext c
  simp [Function.comp_def]

/-! ### Live decoded round-trip equality (`Ixon.deEnvWithCircuitMeta`) -/

@[expose] def envWireEqB (a b : Ixon.Env) : Bool :=
  a.consts.size == b.consts.size &&
  a.consts.toList.all (fun (k, lc) =>
    match b.consts.get? k with
    | some lc' => lazyConstantPreserved lc lc'
    | none => false) &&
  a.blobs.size == b.blobs.size &&
  a.blobs.toList.all (fun (k, v) => b.blobs.get? k == some v) &&
  a.anonHints.size == b.anonHints.size &&
  a.anonHints.toList.all (fun (k, v) => b.anonHints.get? k == some v) &&
  a.names.size == b.names.size &&
  a.names.toList.all (fun (k, n) =>
    match b.names.get? k with
    | some n' => Ix.Name.beqRaw n n'
    | none => false) &&
  a.named.size == b.named.size &&
  a.named.toList.all (fun (k, d) =>
    match b.named.getKey? k, b.named.get? k with
    | some k', some d' => Ix.Name.beqRaw k' k && d' == d
    | _, _ => false) &&
  a.comms.size == b.comms.size &&
  a.comms.toList.all (fun (k, v) => b.comms.get? k == some v) &&
  a.main == b.main &&
  a.assumptions.size == b.assumptions.size &&
  a.assumptions.toList.all (fun x => b.assumptions.contains x) &&
  a.roleBinding == b.roleBinding &&
  a.envelopeVersion == b.envelopeVersion

@[inline] def envWireEqBPar32 (a b : Ixon.Env) : Bool :=
  Ixon.envWireEqBPar a b 32

private theorem envWireEqB_eq_spec (a b : Ixon.Env) :
    envWireEqB a b = Ixon.envWireEqBSpec a b := rfl

/-- Parallel `envWireEqB` wired to `Ixon.envWireEqBPar` (`Ix/Ixon.lean`, proved via `Ixon.envWireEqBPar_eq`). -/
@[csimp] theorem envWireEqB_eq_par : @envWireEqB = @envWireEqBPar32 := by
  funext a b
  rw [envWireEqB_eq_spec a b, envWireEqBPar32, ← Ixon.envWireEqBPar_eq a b 32]

@[expose] def checkDecodedRoundTrip (artifact : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bytes : ByteArray) : Except String Unit := do
  let (decoded, cm?') ← Ixon.deEnvWithCircuitMeta bytes
  unless envWireEqB artifact decoded do
    throw "live cert check: deEnvWithCircuitMeta env mismatch after serialization"
  unless cm?' == cm? do
    throw "live cert check: deEnvWithCircuitMeta §7 circuit_meta mismatch after serialization"

@[inline] def checkDecodedRoundTripPar32 (artifact : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bytes : ByteArray) : Except String Unit :=
  Ixon.checkDecodedRoundTripPar artifact cm? bytes 32

private theorem checkDecodedRoundTrip_eq_spec (art : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bs : ByteArray) :
    checkDecodedRoundTrip art cm? bs = Ixon.checkDecodedRoundTripSpec art cm? bs := rfl

/-- Parallel decoded round-trip check (`Ixon.checkDecodedRoundTripPar`: parallel `envWireEqBPar`
+ 2-phase bucket-sliced `Ixon.parallelDropEnv`), proved via `Ixon.checkDecodedRoundTripPar_eq`. -/
@[csimp] theorem checkDecodedRoundTrip_eq_par :
    @checkDecodedRoundTrip = @checkDecodedRoundTripPar32 := by
  funext art cm? bs
  rw [checkDecodedRoundTrip_eq_spec art cm? bs, checkDecodedRoundTripPar32,
    ← Ixon.checkDecodedRoundTripPar_eq art cm? bs 32]

end LiveChecks

end Ix.CompileM

end
